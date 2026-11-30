/*
 * University Timetable Allocator - GTK4 GUI  (v3)
 * -----------------------------------------------
 * Features
 *   - Add / remove classes (manual slot or leave on Auto)
 *   - Classes have a batch (student group) and can be a Lab session
 *   - Merge Sort         : orders the timetable by day -> time -> room     O(n log n)
 *   - Greedy Allocation  : biggest class first, best-fit room of the right
 *                          type, least busy day and slot first             O(n * D * S * R)
 *   - Backtracking       : exact fallback when greedy leaves classes out   O((D*S*R)^n) worst case
 *   - Compare Strategies : runs greedy and backtracking on the same input
 *                          and reports placed count, checks, time, balance
 *   - Clash Detection    : room, faculty, batch double-booking, room over
 *                          capacity, wrong room type. Bucketed by (day, slot)
 *   - O(1) slot checks with occupancy tables (memory traded for time)
 *   - Save / Load (timetable.dat, reads old v2 files), Export CSV
 *   - Live search + day filter, List view and Week Grid view
 *   - Shortcuts: Ctrl+N add, Ctrl+S save, Ctrl+O load, Ctrl+F search
 *
 * Build:
 *   gcc gui.c -o timetable $(pkg-config --cflags --libs gtk4)
 */

#include <gtk/gtk.h>
#include <ctype.h>
#include <stdarg.h>
#include <stdlib.h>
#include <string.h>

#if !GLIB_CHECK_VERSION(2, 74, 0)
#define G_APPLICATION_DEFAULT_FLAGS G_APPLICATION_FLAGS_NONE
#endif

/* ------------------------------------------------------------------ */
/* Constants and data model                                            */
/* ------------------------------------------------------------------ */

#define MAX_CLASSES 100
#define NUM_DAYS    6
#define NUM_SLOTS   8          /* 09:00 - 17:00, one-hour slots */
#define FIRST_HOUR  9
#define NUM_ROOMS   5
#define NAME_LEN    64

#define BT_LIMIT    5000000L   /* safety cap on backtracking checks */

#define SAVE_FILE      "timetable.dat"
#define CSV_FILE       "timetable.csv"
#define SAVE_HEADER    "TIMETABLE v3"
#define SAVE_HEADER_V2 "TIMETABLE v2"

enum {
    CLASH_NONE     = 0,
    CLASH_ROOM     = 1 << 0,
    CLASH_FACULTY  = 1 << 1,
    CLASH_CAPACITY = 1 << 2,
    CLASH_BATCH    = 1 << 3,
    CLASH_ROOMTYPE = 1 << 4
};

typedef struct {
    int  id;
    char course[NAME_LEN];
    char faculty[NAME_LEN];
    char batch[NAME_LEN];   /* "" = no batch given */
    int  students;
    int  is_lab;
    int  day;    /* -1 = unassigned */
    int  slot;   /* -1 = unassigned */
    int  room;   /* -1 = unassigned */
    int  clash;  /* CLASH_* bit flags, recomputed on every refresh */
} Class;

typedef struct {
    const char *name;
    int         capacity;
    int         is_lab;
} Room;

static const char *DAYS[NUM_DAYS] = { "Mon", "Tue", "Wed", "Thu", "Fri", "Sat" };

static const Room ROOMS[NUM_ROOMS] = {
    { "LT-101",  120, 0 },
    { "LT-102",   90, 0 },
    { "CR-201",   60, 0 },
    { "CR-202",   45, 0 },
    { "LAB-301",  30, 1 },
};

static Class classes[MAX_CLASSES];
static int   class_count = 0;
static int   next_id     = 1;

/* Per-class key ids (index of the first class with the same normalised
 * faculty / batch). Rebuilt by build_keys() before any clash work.     */
static int fac_id[MAX_CLASSES];
static int batch_id[MAX_CLASSES];   /* -1 = no batch */

/* ------------------------------------------------------------------ */
/* Widgets that need updating                                          */
/* ------------------------------------------------------------------ */

static GtkWidget *window;
static GtkWidget *list_scroll;
static GtkWidget *week_scroll;
static GtkWidget *search_entry;
static GtkWidget *day_filter;
static GtkWidget *shown_label;
static GtkWidget *status_label;
static GtkWidget *stat_total;
static GtkWidget *stat_scheduled;
static GtkWidget *stat_unassigned;
static GtkWidget *stat_clashes;

typedef enum { STATUS_INFO, STATUS_OK, STATUS_WARN, STATUS_ERROR } StatusKind;

static void refresh_display(void);
static void set_status(StatusKind kind, const char *fmt, ...) G_GNUC_PRINTF(2, 3);

/* ------------------------------------------------------------------ */
/* Small helpers                                                       */
/* ------------------------------------------------------------------ */

static gboolean is_scheduled(const Class *c)
{
    return c->day >= 0 && c->slot >= 0 && c->room >= 0;
}

static void slot_text(int slot, char *buf, size_t n)
{
    g_snprintf(buf, n, "%02d:00–%02d:00", FIRST_HOUR + slot, FIRST_HOUR + slot + 1);
}

/* "Dr. Sharma", "dr sharma" and "DR.SHARMA" all become "drsharma" */
static void norm_key(const char *src, char *dst)
{
    int k = 0;
    for (const char *p = src; *p && k < NAME_LEN - 1; p++)
        if (isalnum((unsigned char)*p))
            dst[k++] = (char)tolower((unsigned char)*p);
    dst[k] = '\0';
}

/* Map every class to a small integer id for faculty and batch: O(n^2 * L),
 * fine for n <= 100, and it makes every later comparison O(1). */
static void build_keys(void)
{
    static char fk[MAX_CLASSES][NAME_LEN], bk[MAX_CLASSES][NAME_LEN];
    for (int i = 0; i < class_count; i++) {
        norm_key(classes[i].faculty, fk[i]);
        norm_key(classes[i].batch, bk[i]);
    }
    for (int i = 0; i < class_count; i++) {
        fac_id[i] = i;
        for (int j = 0; j < i; j++)
            if (strcmp(fk[i], fk[j]) == 0) { fac_id[i] = fac_id[j]; break; }

        batch_id[i] = -1;
        if (bk[i][0] == '\0') continue;
        batch_id[i] = i;
        for (int j = 0; j < i; j++)
            if (bk[j][0] && strcmp(bk[i], bk[j]) == 0) { batch_id[i] = batch_id[j]; break; }
    }
}

static gboolean room_fits(const Class *c, int r)
{
    return ROOMS[r].capacity >= c->students && ROOMS[r].is_lab == c->is_lab;
}

static int max_capacity(int is_lab)
{
    int best = 0;
    for (int r = 0; r < NUM_ROOMS; r++)
        if (ROOMS[r].is_lab == is_lab && ROOMS[r].capacity > best) best = ROOMS[r].capacity;
    return best;
}

/* Copy user text into a fixed buffer, stripping tabs/newlines so the
 * save file format can never be broken by user input. */
static void copy_clean(char *dst, const char *src)
{
    char *tmp = g_strdup(src);
    g_strdelimit(tmp, "\t\r\n", ' ');
    g_strstrip(tmp);
    g_strlcpy(dst, tmp, NAME_LEN);
    g_free(tmp);
}

static void set_status(StatusKind kind, const char *fmt, ...)
{
    va_list ap;
    va_start(ap, fmt);
    char *msg = g_strdup_vprintf(fmt, ap);
    va_end(ap);

    gtk_label_set_text(GTK_LABEL(status_label), msg);
    g_free(msg);

    gtk_widget_remove_css_class(status_label, "status-ok");
    gtk_widget_remove_css_class(status_label, "status-warn");
    gtk_widget_remove_css_class(status_label, "status-error");
    if (kind == STATUS_OK)    gtk_widget_add_css_class(status_label, "status-ok");
    if (kind == STATUS_WARN)  gtk_widget_add_css_class(status_label, "status-warn");
    if (kind == STATUS_ERROR) gtk_widget_add_css_class(status_label, "status-error");
}

/* ------------------------------------------------------------------ */
/* Merge sort (generic, stable)                                        */
/* ------------------------------------------------------------------ */

typedef int (*CompareFn)(const void *, const void *);

static void merge_sort_rec(char *base, char *tmp, size_t lo, size_t hi,
                           size_t size, CompareFn cmp)
{
    if (hi - lo < 2)
        return;

    size_t mid = lo + (hi - lo) / 2;
    merge_sort_rec(base, tmp, lo, mid, size, cmp);
    merge_sort_rec(base, tmp, mid, hi, size, cmp);

    size_t i = lo, j = mid, k = lo;
    while (i < mid && j < hi) {
        if (cmp(base + i * size, base + j * size) <= 0)
            memcpy(tmp + k++ * size, base + i++ * size, size);
        else
            memcpy(tmp + k++ * size, base + j++ * size, size);
    }
    while (i < mid) memcpy(tmp + k++ * size, base + i++ * size, size);
    while (j < hi)  memcpy(tmp + k++ * size, base + j++ * size, size);

    memcpy(base + lo * size, tmp + lo * size, (hi - lo) * size);
}

static void merge_sort(void *base, size_t n, size_t size, CompareFn cmp)
{
    if (n < 2)
        return;
    char *tmp = g_malloc(n * size);
    merge_sort_rec(base, tmp, 0, n, size, cmp);
    g_free(tmp);
}

/* Scheduled first (day, time, room), unassigned last, ties by course name */
static int cmp_schedule(const void *a, const void *b)
{
    const Class *x = a, *y = b;
    int sx = is_scheduled(x), sy = is_scheduled(y);

    if (sx != sy) return sy - sx;
    if (sx) {
        if (x->day  != y->day)  return x->day  - y->day;
        if (x->slot != y->slot) return x->slot - y->slot;
        if (x->room != y->room) return x->room - y->room;
    }
    return g_ascii_strcasecmp(x->course, y->course);
}

/* For allocation: sorts class indices by students, biggest first */
static int cmp_idx_students_desc(const void *a, const void *b)
{
    int x = *(const int *)a, y = *(const int *)b;
    return classes[y].students - classes[x].students;
}

/* Insertion sort of a small index array by key[] ascending (stable).
 * Used for room / day / slot orders: k <= 8, so O(k^2) is cheaper than
 * the overhead of merge sort. */
static void order_by_key(int *order, int k, const int *key)
{
    for (int i = 0; i < k; i++) order[i] = i;
    for (int i = 1; i < k; i++) {
        int v = order[i], j = i - 1;
        while (j >= 0 && key[order[j]] > key[v]) {
            order[j + 1] = order[j];
            j--;
        }
        order[j + 1] = v;
    }
}

/* ------------------------------------------------------------------ */
/* Clash detection: bucket classes by (day, slot), then only compare   */
/* classes inside the same bucket. Worst case O(n^2), typically ~O(n). */
/* ------------------------------------------------------------------ */

static int bucket[NUM_DAYS][NUM_SLOTS][MAX_CLASSES];
static int bucket_n[NUM_DAYS][NUM_SLOTS];

static void fill_buckets(void)
{
    memset(bucket_n, 0, sizeof bucket_n);
    for (int i = 0; i < class_count; i++) {
        const Class *c = &classes[i];
        if (!is_scheduled(c)) continue;
        bucket[c->day][c->slot][bucket_n[c->day][c->slot]++] = i;
    }
}

/* Recomputes clash flags for every class; returns how many are affected */
static int compute_clashes(void)
{
    build_keys();
    fill_buckets();

    for (int i = 0; i < class_count; i++) {
        Class *c = &classes[i];
        c->clash = CLASH_NONE;
        if (!is_scheduled(c)) continue;
        if (c->students > ROOMS[c->room].capacity) c->clash |= CLASH_CAPACITY;
        if (c->is_lab != ROOMS[c->room].is_lab)    c->clash |= CLASH_ROOMTYPE;
    }

    for (int d = 0; d < NUM_DAYS; d++)
        for (int s = 0; s < NUM_SLOTS; s++)
            for (int x = 0; x < bucket_n[d][s]; x++)
                for (int y = x + 1; y < bucket_n[d][s]; y++) {
                    int i = bucket[d][s][x], j = bucket[d][s][y];
                    Class *a = &classes[i], *b = &classes[j];
                    if (a->room == b->room) {
                        a->clash |= CLASH_ROOM;
                        b->clash |= CLASH_ROOM;
                    }
                    if (fac_id[i] == fac_id[j]) {
                        a->clash |= CLASH_FACULTY;
                        b->clash |= CLASH_FACULTY;
                    }
                    if (batch_id[i] >= 0 && batch_id[i] == batch_id[j]) {
                        a->clash |= CLASH_BATCH;
                        b->clash |= CLASH_BATCH;
                    }
                }

    int count = 0;
    for (int i = 0; i < class_count; i++)
        if (classes[i].clash) count++;
    return count;
}

/* ------------------------------------------------------------------ */
/* Occupancy tables: O(1) "is this slot free?" checks                  */
/* ------------------------------------------------------------------ */

typedef struct {
    unsigned char room[NUM_DAYS][NUM_SLOTS][NUM_ROOMS];
    unsigned char fac[MAX_CLASSES][NUM_DAYS][NUM_SLOTS];
    unsigned char batch[MAX_CLASSES][NUM_DAYS][NUM_SLOTS];
    int day_load[NUM_DAYS];
    int slot_load[NUM_DAYS][NUM_SLOTS];
} Occupancy;

static gboolean can_place(const Occupancy *o, int i, int d, int s, int r)
{
    if (o->room[d][s][r]) return FALSE;
    if (o->fac[fac_id[i]][d][s]) return FALSE;
    if (batch_id[i] >= 0 && o->batch[batch_id[i]][d][s]) return FALSE;
    return TRUE;
}

static void occ_mark(Occupancy *o, int i, int d, int s, int r, int delta)
{
    o->room[d][s][r]            += delta;
    o->fac[fac_id[i]][d][s]     += delta;
    if (batch_id[i] >= 0)
        o->batch[batch_id[i]][d][s] += delta;
    o->day_load[d]              += delta;
    o->slot_load[d][s]          += delta;
}

/* Build tables from every class that is already scheduled */
static void occ_build(Occupancy *o)
{
    memset(o, 0, sizeof *o);
    for (int i = 0; i < class_count; i++) {
        const Class *c = &classes[i];
        if (is_scheduled(c)) occ_mark(o, i, c->day, c->slot, c->room, +1);
    }
}

/* Rooms sorted smallest capacity first: best-fit order */
static void best_fit_rooms(int *room_order)
{
    int cap[NUM_ROOMS];
    for (int r = 0; r < NUM_ROOMS; r++) cap[r] = ROOMS[r].capacity;
    order_by_key(room_order, NUM_ROOMS, cap);
}

/* ------------------------------------------------------------------ */
/* Strategy 1: Greedy                                                  */
/* ------------------------------------------------------------------ */

/* Places pend[0..n-1] (already sorted biggest first). Writes the chosen
 * day/slot/room (or -1) into out_*. Returns how many were placed.    */
static int run_greedy(const int *pend, int n, Occupancy *o,
                      int *out_d, int *out_s, int *out_r, long *checks)
{
    int room_order[NUM_ROOMS];
    best_fit_rooms(room_order);

    int placed = 0;
    for (int p = 0; p < n; p++) {
        int i = pend[p];
        out_d[p] = out_s[p] = out_r[p] = -1;

        /* Greedy choice: least busy day first, so the week stays balanced */
        int day_order[NUM_DAYS];
        order_by_key(day_order, NUM_DAYS, o->day_load);

        gboolean done = FALSE;
        for (int di = 0; di < NUM_DAYS && !done; di++) {
            int d = day_order[di];

            /* ...and inside that day, the emptiest slot first */
            int slot_order[NUM_SLOTS];
            order_by_key(slot_order, NUM_SLOTS, o->slot_load[d]);

            for (int si = 0; si < NUM_SLOTS && !done; si++) {
                int s = slot_order[si];
                for (int ri = 0; ri < NUM_ROOMS && !done; ri++) {
                    int r = room_order[ri];
                    if (!room_fits(&classes[i], r)) continue;
                    (*checks)++;
                    if (!can_place(o, i, d, s, r)) continue;
                    occ_mark(o, i, d, s, r, +1);
                    out_d[p] = d; out_s[p] = s; out_r[p] = r;
                    done = TRUE;
                }
            }
        }
        if (done) placed++;
    }
    return placed;
}

/* ------------------------------------------------------------------ */
/* Strategy 2: Backtracking (exact, with a safety cap)                 */
/* ------------------------------------------------------------------ */

typedef struct {
    const int *pend;
    int        n;
    Occupancy *o;
    int       *out_d, *out_s, *out_r;
    int        room_order[NUM_ROOMS];
    long       checks;
    gboolean   aborted;
} BtCtx;

static gboolean bt_solve(BtCtx *ctx, int k)
{
    if (k == ctx->n) return TRUE;                 /* every class placed */
    if (ctx->checks > BT_LIMIT) { ctx->aborted = TRUE; return FALSE; }

    int i = ctx->pend[k];
    for (int d = 0; d < NUM_DAYS; d++)
        for (int s = 0; s < NUM_SLOTS; s++)
            for (int ri = 0; ri < NUM_ROOMS; ri++) {
                int r = ctx->room_order[ri];
                if (!room_fits(&classes[i], r)) continue;
                ctx->checks++;
                if (!can_place(ctx->o, i, d, s, r)) continue;

                occ_mark(ctx->o, i, d, s, r, +1);          /* choose  */
                ctx->out_d[k] = d; ctx->out_s[k] = s; ctx->out_r[k] = r;
                if (bt_solve(ctx, k + 1)) return TRUE;     /* explore */
                occ_mark(ctx->o, i, d, s, r, -1);          /* undo    */
                if (ctx->aborted) return FALSE;
            }
    ctx->out_d[k] = ctx->out_s[k] = ctx->out_r[k] = -1;
    return FALSE;                                  /* dead end: backtrack */
}

/* Returns TRUE if every class in pend[] got a slot */
static gboolean run_backtracking(const int *pend, int n, Occupancy *o,
                                 int *out_d, int *out_s, int *out_r,
                                 long *checks, gboolean *aborted)
{
    BtCtx ctx = { pend, n, o, out_d, out_s, out_r, { 0 }, 0, FALSE };
    best_fit_rooms(ctx.room_order);
    for (int p = 0; p < n; p++) out_d[p] = out_s[p] = out_r[p] = -1;

    gboolean ok = bt_solve(&ctx, 0);
    *checks  = ctx.checks;
    *aborted = ctx.aborted;
    return ok;
}

/* Collects unassigned classes (as indices), sorted biggest first.
 * Classes too big for any room of their type are left out (impossible). */
static int collect_pending(int *pend, int *impossible)
{
    int n = 0;
    *impossible = 0;
    for (int i = 0; i < class_count; i++) {
        if (is_scheduled(&classes[i])) continue;
        if (classes[i].students > max_capacity(classes[i].is_lab)) { (*impossible)++; continue; }
        pend[n++] = i;
    }
    merge_sort(pend, (size_t)n, sizeof(int), cmp_idx_students_desc);
    return n;
}

static int busiest_day(const Occupancy *o)
{
    int m = 0;
    for (int d = 0; d < NUM_DAYS; d++) if (o->day_load[d] > m) m = o->day_load[d];
    return m;
}

/* ------------------------------------------------------------------ */
/* Dialog helpers                                                      */
/* ------------------------------------------------------------------ */

static gboolean on_dialog_key(GtkEventControllerKey *ctrl, guint keyval,
                              guint keycode, GdkModifierType state, gpointer win)
{
    (void)ctrl; (void)keycode; (void)state;
    if (keyval == GDK_KEY_Escape) {
        gtk_window_destroy(GTK_WINDOW(win));
        return TRUE;
    }
    return FALSE;
}

static GtkWidget *make_dialog(const char *title, GtkWidget **body_out)
{
    GtkWidget *dlg = gtk_window_new();
    gtk_window_set_title(GTK_WINDOW(dlg), title);
    gtk_window_set_transient_for(GTK_WINDOW(dlg), GTK_WINDOW(window));
    gtk_window_set_modal(GTK_WINDOW(dlg), TRUE);
    gtk_window_set_resizable(GTK_WINDOW(dlg), FALSE);
    gtk_widget_add_css_class(dlg, "dialog-window");

    GtkEventController *keys = gtk_event_controller_key_new();
    g_signal_connect(keys, "key-pressed", G_CALLBACK(on_dialog_key), dlg);
    gtk_widget_add_controller(dlg, keys);

    GtkWidget *body = gtk_box_new(GTK_ORIENTATION_VERTICAL, 14);
    gtk_widget_add_css_class(body, "dialog-body");
    gtk_window_set_child(GTK_WINDOW(dlg), body);

    GtkWidget *heading = gtk_label_new(title);
    gtk_widget_add_css_class(heading, "dialog-title");
    gtk_label_set_xalign(GTK_LABEL(heading), 0.0f);
    gtk_box_append(GTK_BOX(body), heading);

    *body_out = body;
    return dlg;
}

static GtkWidget *make_dialog_buttons(GtkWidget *body)
{
    GtkWidget *row = gtk_box_new(GTK_ORIENTATION_HORIZONTAL, 8);
    gtk_widget_set_halign(row, GTK_ALIGN_END);
    gtk_widget_set_margin_top(row, 6);
    gtk_box_append(GTK_BOX(body), row);
    return row;
}

static void close_window_cb(GtkButton *b, gpointer win)
{
    (void)b;
    gtk_window_destroy(GTK_WINDOW(win));
}

static void show_message(const char *title, const char *text)
{
    GtkWidget *body;
    GtkWidget *dlg = make_dialog(title, &body);
    gtk_window_set_default_size(GTK_WINDOW(dlg), 560, -1);

    GtkWidget *scroll = gtk_scrolled_window_new();
    gtk_scrolled_window_set_policy(GTK_SCROLLED_WINDOW(scroll),
                                   GTK_POLICY_NEVER, GTK_POLICY_AUTOMATIC);
    gtk_scrolled_window_set_propagate_natural_height(GTK_SCROLLED_WINDOW(scroll), TRUE);
    gtk_scrolled_window_set_max_content_height(GTK_SCROLLED_WINDOW(scroll), 380);
    gtk_box_append(GTK_BOX(body), scroll);

    GtkWidget *label = gtk_label_new(text);
    gtk_label_set_wrap(GTK_LABEL(label), TRUE);
    gtk_label_set_xalign(GTK_LABEL(label), 0.0f);
    gtk_label_set_selectable(GTK_LABEL(label), TRUE);
    gtk_label_set_max_width_chars(GTK_LABEL(label), 64);
    gtk_widget_add_css_class(label, "dialog-text");
    gtk_scrolled_window_set_child(GTK_SCROLLED_WINDOW(scroll), label);

    GtkWidget *buttons = make_dialog_buttons(body);
    GtkWidget *ok = gtk_button_new_with_label("Close");
    gtk_widget_add_css_class(ok, "action-button");
    g_signal_connect(ok, "clicked", G_CALLBACK(close_window_cb), dlg);
    gtk_box_append(GTK_BOX(buttons), ok);

    gtk_window_present(GTK_WINDOW(dlg));
    gtk_widget_grab_focus(ok);
}

typedef struct { void (*fn)(void); } ConfirmAction;

static void on_confirm_yes(GtkButton *b, gpointer win)
{
    ConfirmAction *act = g_object_get_data(G_OBJECT(b), "action");
    void (*fn)(void) = act ? act->fn : NULL;
    gtk_window_destroy(GTK_WINDOW(win));
    if (fn) fn();
}

static void show_confirm(const char *title, const char *text,
                         const char *yes_label, void (*fn)(void))
{
    GtkWidget *body;
    GtkWidget *dlg = make_dialog(title, &body);

    GtkWidget *label = gtk_label_new(text);
    gtk_label_set_wrap(GTK_LABEL(label), TRUE);
    gtk_label_set_xalign(GTK_LABEL(label), 0.0f);
    gtk_label_set_max_width_chars(GTK_LABEL(label), 48);
    gtk_widget_add_css_class(label, "dialog-text");
    gtk_box_append(GTK_BOX(body), label);

    GtkWidget *buttons = make_dialog_buttons(body);
    GtkWidget *cancel = gtk_button_new_with_label("Cancel");
    gtk_widget_add_css_class(cancel, "file-button");
    g_signal_connect(cancel, "clicked", G_CALLBACK(close_window_cb), dlg);
    gtk_box_append(GTK_BOX(buttons), cancel);

    GtkWidget *yes = gtk_button_new_with_label(yes_label);
    gtk_widget_add_css_class(yes, "danger-action");
    ConfirmAction *act = g_new0(ConfirmAction, 1);
    act->fn = fn;
    g_object_set_data_full(G_OBJECT(yes), "action", act, g_free);
    g_signal_connect(yes, "clicked", G_CALLBACK(on_confirm_yes), dlg);
    gtk_box_append(GTK_BOX(buttons), yes);

    gtk_window_present(GTK_WINDOW(dlg));
    gtk_widget_grab_focus(cancel);
}

/* ------------------------------------------------------------------ */
/* Add class dialog                                                    */
/* ------------------------------------------------------------------ */

typedef struct {
    GtkWidget *win;
    GtkWidget *course;
    GtkWidget *faculty;
    GtkWidget *batch;
    GtkWidget *students;
    GtkWidget *is_lab;
    GtkWidget *day;
    GtkWidget *slot;
    GtkWidget *room;
    GtkWidget *error;
} AddDialog;

static void on_add_confirm(GtkWidget *w, gpointer data)
{
    (void)w;
    AddDialog *d = data;

    char course[NAME_LEN], faculty[NAME_LEN], batch[NAME_LEN];
    copy_clean(course,  gtk_editable_get_text(GTK_EDITABLE(d->course)));
    copy_clean(faculty, gtk_editable_get_text(GTK_EDITABLE(d->faculty)));
    copy_clean(batch,   gtk_editable_get_text(GTK_EDITABLE(d->batch)));
    int students = gtk_spin_button_get_value_as_int(GTK_SPIN_BUTTON(d->students));
    int is_lab   = gtk_check_button_get_active(GTK_CHECK_BUTTON(d->is_lab)) ? 1 : 0;
    int day  = (int)gtk_drop_down_get_selected(GTK_DROP_DOWN(d->day))  - 1;
    int slot = (int)gtk_drop_down_get_selected(GTK_DROP_DOWN(d->slot)) - 1;
    int room = (int)gtk_drop_down_get_selected(GTK_DROP_DOWN(d->room)) - 1;

    if (course[0] == '\0' || faculty[0] == '\0') {
        gtk_label_set_text(GTK_LABEL(d->error), "Course name and faculty are both required.");
        gtk_widget_grab_focus(course[0] == '\0' ? d->course : d->faculty);
        return;
    }
    if (class_count >= MAX_CLASSES) {
        gtk_label_set_text(GTK_LABEL(d->error), "Timetable is full (100 classes max).");
        return;
    }

    int cap = max_capacity(is_lab);
    if (students > cap) {
        char *msg = g_strdup_printf("No %s seats %d students — the biggest one holds %d. "
                                    "Split the class into two batches.",
                                    is_lab ? "lab" : "lecture room", students, cap);
        gtk_label_set_text(GTK_LABEL(d->error), msg);
        g_free(msg);
        gtk_widget_grab_focus(d->students);
        return;
    }

    int autos = (day < 0) + (slot < 0) + (room < 0);
    if (autos != 0 && autos != 3) {
        gtk_label_set_text(GTK_LABEL(d->error),
            "Pick day, time and room — or leave all three on Auto.");
        return;
    }

    Class *c = &classes[class_count++];
    memset(c, 0, sizeof *c);
    c->id = next_id++;
    g_strlcpy(c->course, course, NAME_LEN);
    g_strlcpy(c->faculty, faculty, NAME_LEN);
    g_strlcpy(c->batch, batch, NAME_LEN);
    c->students = students;
    c->is_lab   = is_lab;
    c->day  = (autos == 3) ? -1 : day;
    c->slot = (autos == 3) ? -1 : slot;
    c->room = (autos == 3) ? -1 : room;

    gtk_window_destroy(GTK_WINDOW(d->win));
    refresh_display();

    if (!is_scheduled(c))
        set_status(STATUS_INFO, "Added \"%s\" — run Greedy Allocation to give it a slot.", c->course);
    else if (c->clash)
        set_status(STATUS_WARN, "Added \"%s\", but it clashes with the timetable. Check the red rows.", c->course);
    else
        set_status(STATUS_OK, "Added \"%s\" on %s in %s.", c->course, DAYS[c->day], ROOMS[c->room].name);
}

static GtkWidget *form_label(const char *text)
{
    GtkWidget *l = gtk_label_new(text);
    gtk_label_set_xalign(GTK_LABEL(l), 0.0f);
    gtk_widget_add_css_class(l, "form-label");
    return l;
}

static void show_add_dialog(GtkWidget *w, gpointer data)
{
    (void)w; (void)data;

    if (class_count >= MAX_CLASSES) {
        set_status(STATUS_ERROR, "Timetable is full (100 classes max). Remove a class first.");
        return;
    }

    AddDialog *d = g_new0(AddDialog, 1);
    GtkWidget *body;
    d->win = make_dialog("Add a class", &body);
    g_object_set_data_full(G_OBJECT(d->win), "add-dialog", d, g_free);

    GtkWidget *form = gtk_grid_new();
    gtk_grid_set_row_spacing(GTK_GRID(form), 10);
    gtk_grid_set_column_spacing(GTK_GRID(form), 14);
    gtk_box_append(GTK_BOX(body), form);

    d->course = gtk_entry_new();
    gtk_entry_set_placeholder_text(GTK_ENTRY(d->course), "e.g. Data Structures");
    gtk_entry_set_max_length(GTK_ENTRY(d->course), NAME_LEN - 1);
    gtk_widget_set_hexpand(d->course, TRUE);

    d->faculty = gtk_entry_new();
    gtk_entry_set_placeholder_text(GTK_ENTRY(d->faculty), "e.g. Dr. Sharma");
    gtk_entry_set_max_length(GTK_ENTRY(d->faculty), NAME_LEN - 1);

    d->batch = gtk_entry_new();
    gtk_entry_set_placeholder_text(GTK_ENTRY(d->batch), "optional, e.g. CSE-AIML-B1");
    gtk_entry_set_max_length(GTK_ENTRY(d->batch), NAME_LEN - 1);

    d->students = gtk_spin_button_new_with_range(1, 200, 1);
    gtk_spin_button_set_value(GTK_SPIN_BUTTON(d->students), 40);

    d->is_lab = gtk_check_button_new_with_label("Lab session (needs a lab room)");

    const char *day_items[NUM_DAYS + 2];
    day_items[0] = "Auto (Greedy)";
    for (int i = 0; i < NUM_DAYS; i++) day_items[i + 1] = DAYS[i];
    day_items[NUM_DAYS + 1] = NULL;
    d->day = gtk_drop_down_new_from_strings(day_items);

    char **slot_items = g_new0(char *, NUM_SLOTS + 2);
    slot_items[0] = g_strdup("Auto");
    for (int i = 0; i < NUM_SLOTS; i++) {
        char buf[32];
        slot_text(i, buf, sizeof buf);
        slot_items[i + 1] = g_strdup(buf);
    }
    d->slot = gtk_drop_down_new_from_strings((const char *const *)slot_items);
    g_strfreev(slot_items);

    char **room_items = g_new0(char *, NUM_ROOMS + 2);
    room_items[0] = g_strdup("Auto");
    for (int i = 0; i < NUM_ROOMS; i++)
        room_items[i + 1] = g_strdup_printf("%s  (%d seats%s)", ROOMS[i].name,
                                            ROOMS[i].capacity, ROOMS[i].is_lab ? ", lab" : "");
    d->room = gtk_drop_down_new_from_strings((const char *const *)room_items);
    g_strfreev(room_items);

    int row = 0;
    gtk_grid_attach(GTK_GRID(form), form_label("Course"),   0, row, 1, 1);
    gtk_grid_attach(GTK_GRID(form), d->course,              1, row++, 1, 1);
    gtk_grid_attach(GTK_GRID(form), form_label("Faculty"),  0, row, 1, 1);
    gtk_grid_attach(GTK_GRID(form), d->faculty,             1, row++, 1, 1);
    gtk_grid_attach(GTK_GRID(form), form_label("Batch"),    0, row, 1, 1);
    gtk_grid_attach(GTK_GRID(form), d->batch,               1, row++, 1, 1);
    gtk_grid_attach(GTK_GRID(form), form_label("Students"), 0, row, 1, 1);
    gtk_grid_attach(GTK_GRID(form), d->students,            1, row++, 1, 1);
    gtk_grid_attach(GTK_GRID(form), d->is_lab,              1, row++, 1, 1);
    gtk_grid_attach(GTK_GRID(form), form_label("Day"),      0, row, 1, 1);
    gtk_grid_attach(GTK_GRID(form), d->day,                 1, row++, 1, 1);
    gtk_grid_attach(GTK_GRID(form), form_label("Time"),     0, row, 1, 1);
    gtk_grid_attach(GTK_GRID(form), d->slot,                1, row++, 1, 1);
    gtk_grid_attach(GTK_GRID(form), form_label("Room"),     0, row, 1, 1);
    gtk_grid_attach(GTK_GRID(form), d->room,                1, row++, 1, 1);

    GtkWidget *hint = gtk_label_new("Leave Day, Time and Room on Auto to let the allocator place it. "
                                    "Classes in the same batch never share a slot.");
    gtk_label_set_wrap(GTK_LABEL(hint), TRUE);
    gtk_label_set_xalign(GTK_LABEL(hint), 0.0f);
    gtk_label_set_max_width_chars(GTK_LABEL(hint), 46);
    gtk_widget_add_css_class(hint, "form-hint");
    gtk_box_append(GTK_BOX(body), hint);

    d->error = gtk_label_new("");
    gtk_label_set_xalign(GTK_LABEL(d->error), 0.0f);
    gtk_label_set_wrap(GTK_LABEL(d->error), TRUE);
    gtk_label_set_max_width_chars(GTK_LABEL(d->error), 46);
    gtk_widget_add_css_class(d->error, "form-error");
    gtk_box_append(GTK_BOX(body), d->error);

    GtkWidget *buttons = make_dialog_buttons(body);
    GtkWidget *cancel = gtk_button_new_with_label("Cancel");
    gtk_widget_add_css_class(cancel, "file-button");
    g_signal_connect(cancel, "clicked", G_CALLBACK(close_window_cb), d->win);
    gtk_box_append(GTK_BOX(buttons), cancel);

    GtkWidget *add = gtk_button_new_with_label("Add Class");
    gtk_widget_add_css_class(add, "action-button");
    g_signal_connect(add, "clicked", G_CALLBACK(on_add_confirm), d);
    gtk_box_append(GTK_BOX(buttons), add);

    /* Enter in a text field = Add */
    g_signal_connect(d->course,  "activate", G_CALLBACK(on_add_confirm), d);
    g_signal_connect(d->faculty, "activate", G_CALLBACK(on_add_confirm), d);
    g_signal_connect(d->batch,   "activate", G_CALLBACK(on_add_confirm), d);

    gtk_window_present(GTK_WINDOW(d->win));
    gtk_widget_grab_focus(d->course);
}

/* ------------------------------------------------------------------ */
/* Actions                                                             */
/* ------------------------------------------------------------------ */

static void sort_classes(GtkWidget *w, gpointer data)
{
    (void)w; (void)data;
    if (class_count < 2) {
        set_status(STATUS_INFO, "Add at least two classes to sort.");
        return;
    }
    merge_sort(classes, (size_t)class_count, sizeof(Class), cmp_schedule);
    refresh_display();
    set_status(STATUS_OK, "Sorted %d classes by day → time → room using Merge Sort (O(n log n)).",
               class_count);
}

static void commit_placements(const int *pend, int n, const int *d, const int *s, const int *r)
{
    for (int p = 0; p < n; p++) {
        Class *c = &classes[pend[p]];
        c->day = d[p]; c->slot = s[p]; c->room = r[p];
    }
}

/* Greedy first; if it leaves classes out, try exact backtracking */
static void automatic_allocation(GtkWidget *w, gpointer data)
{
    (void)w; (void)data;

    build_keys();
    int pend[MAX_CLASSES], impossible;
    int n = collect_pending(pend, &impossible);

    if (n == 0) {
        if (impossible)
            set_status(STATUS_WARN, "%d class%s too big for every room of %s type.",
                       impossible, impossible == 1 ? " is" : "es are", impossible == 1 ? "its" : "their");
        else
            set_status(STATUS_INFO, class_count ? "Every class already has a slot."
                                                : "Nothing to allocate yet. Add some classes first.");
        return;
    }

    int gd[MAX_CLASSES], gs[MAX_CLASSES], gr[MAX_CLASSES];
    Occupancy *occ = g_new(Occupancy, 1);
    occ_build(occ);
    long g_checks = 0;
    int placed = run_greedy(pend, n, occ, gd, gs, gr, &g_checks);

    if (placed == n) {
        commit_placements(pend, n, gd, gs, gr);
        refresh_display();
        if (impossible)
            set_status(STATUS_WARN, "Greedy placed all %d that fit. %d class%s too big for every "
                       "room of the right type — split %s into smaller batches.",
                       n, impossible, impossible == 1 ? " is" : "es are", impossible == 1 ? "it" : "them");
        else
            set_status(STATUS_OK, "Greedy placed all %d class%s with no clashes (%ld slot checks).",
                       n, n == 1 ? "" : "es", g_checks);
    } else {
        /* Greedy got stuck: start again from the original state and search exactly */
        int bd[MAX_CLASSES], bs[MAX_CLASSES], br[MAX_CLASSES];
        long b_checks = 0;
        gboolean aborted = FALSE;
        occ_build(occ);
        gboolean ok = run_backtracking(pend, n, occ, bd, bs, br, &b_checks, &aborted);

        if (ok) {
            commit_placements(pend, n, bd, bs, br);
            refresh_display();
            set_status(STATUS_OK, "Greedy placed %d of %d, so Backtracking took over and placed all %d "
                       "(%ld checks).", placed, n, n, b_checks);
        } else {
            commit_placements(pend, n, gd, gs, gr);   /* keep greedy's partial answer */
            refresh_display();
            set_status(STATUS_WARN, "Placed %d of %d. Backtracking %s, so no clash-free slot exists "
                       "for the rest%s.", placed, n,
                       aborted ? "hit its search limit" : "proved it",
                       impossible ? " (plus some classes too big for any room)" : "");
        }
    }
    g_free(occ);
}

/* Run both strategies on the same input without changing the timetable */
static void compare_strategies(GtkWidget *w, gpointer data)
{
    (void)w; (void)data;

    build_keys();
    int pend[MAX_CLASSES], impossible;
    int n = collect_pending(pend, &impossible);
    if (n == 0) {
        set_status(STATUS_INFO, "Nothing to compare: there are no unassigned classes. "
                   "Load the demo data or add classes on Auto.");
        return;
    }

    int d[MAX_CLASSES], s[MAX_CLASSES], r[MAX_CLASSES];
    Occupancy *occ = g_new(Occupancy, 1);

    occ_build(occ);
    long g_checks = 0;
    gint64 t0 = g_get_monotonic_time();
    int g_placed = run_greedy(pend, n, occ, d, s, r, &g_checks);
    gint64 g_us = g_get_monotonic_time() - t0;
    int g_busy = busiest_day(occ);

    occ_build(occ);
    long b_checks = 0;
    gboolean aborted = FALSE;
    t0 = g_get_monotonic_time();
    gboolean ok = run_backtracking(pend, n, occ, d, s, r, &b_checks, &aborted);
    gint64 b_us = g_get_monotonic_time() - t0;
    int b_placed = 0;
    for (int p = 0; p < n; p++) if (d[p] >= 0) b_placed++;
    int b_busy = ok ? busiest_day(occ) : -1;
    g_free(occ);

    int ideal = (n + NUM_DAYS - 1) / NUM_DAYS;
    GString *rep = g_string_new(NULL);
    g_string_append_printf(rep, "Input: %d unassigned class%s (ideal spread ≈ %d per day).\n\n",
                           n, n == 1 ? "" : "es", ideal);
    g_string_append_printf(rep,
        "GREEDY  (biggest first, best-fit room, least busy day/slot)\n"
        "   Placed: %d / %d\n   Slot checks: %ld\n   Time: %" G_GINT64_FORMAT " µs\n"
        "   Busiest day: %d classes\n\n",
        g_placed, n, g_checks, g_us, g_busy);
    g_string_append_printf(rep,
        "BACKTRACKING  (try every slot, undo on dead ends)\n"
        "   Placed: %s\n   Slot checks: %ld\n   Time: %" G_GINT64_FORMAT " µs\n",
        ok ? "all" : aborted ? "stopped at search limit" : "none — no valid timetable exists",
        b_checks, b_us);
    if (ok) g_string_append_printf(rep, "   Busiest day: %d classes\n", b_busy);
    (void)b_placed;

    g_string_append(rep, "\nVerdict: ");
    if (g_placed == n && ok)
        g_string_append(rep, "both find a clash-free timetable. Greedy is the better pick here: "
                             "it is fast (polynomial) and spreads the week, while backtracking "
                             "packs early days because it takes the first valid slot.");
    else if (ok)
        g_string_append(rep, "greedy got stuck but backtracking found a complete timetable. "
                             "Greedy is fast but not optimal; backtracking is exact but exponential "
                             "in the worst case.");
    else
        g_string_append(rep, "neither strategy can place everything, so the constraints are too tight "
                             "(add rooms or slots, or split big classes).");

    show_message("Greedy vs Backtracking", rep->str);
    set_status(STATUS_INFO, "Compared strategies on %d classes. Timetable unchanged.", n);
    g_string_free(rep, TRUE);
}

static void detect_conflicts(GtkWidget *w, gpointer data)
{
    (void)w; (void)data;

    compute_clashes();          /* also fills the (day, slot) buckets */
    GString *report = g_string_new(NULL);
    int issues = 0;
    char slot_buf[32];

    for (int i = 0; i < class_count; i++) {
        const Class *a = &classes[i];
        if (!is_scheduled(a)) continue;
        if (a->students > ROOMS[a->room].capacity) {
            g_string_append_printf(report, "•  Over capacity: %s has %d students but %s seats %d.\n",
                                   a->course, a->students, ROOMS[a->room].name, ROOMS[a->room].capacity);
            issues++;
        }
        if (a->is_lab != ROOMS[a->room].is_lab) {
            g_string_append_printf(report, "•  Wrong room type: %s is a %s but %s is a %s.\n",
                                   a->course, a->is_lab ? "lab" : "lecture", ROOMS[a->room].name,
                                   ROOMS[a->room].is_lab ? "lab" : "lecture room");
            issues++;
        }
    }

    for (int d = 0; d < NUM_DAYS; d++)
        for (int s = 0; s < NUM_SLOTS; s++)
            for (int x = 0; x < bucket_n[d][s]; x++)
                for (int y = x + 1; y < bucket_n[d][s]; y++) {
                    int i = bucket[d][s][x], j = bucket[d][s][y];
                    const Class *a = &classes[i], *b = &classes[j];
                    slot_text(s, slot_buf, sizeof slot_buf);
                    if (a->room == b->room) {
                        g_string_append_printf(report, "•  Room clash: %s is double-booked on %s %s (%s vs %s).\n",
                                               ROOMS[a->room].name, DAYS[d], slot_buf, a->course, b->course);
                        issues++;
                    }
                    if (fac_id[i] == fac_id[j]) {
                        g_string_append_printf(report, "•  Faculty clash: %s teaches %s and %s at %s %s.\n",
                                               a->faculty, a->course, b->course, DAYS[d], slot_buf);
                        issues++;
                    }
                    if (batch_id[i] >= 0 && batch_id[i] == batch_id[j]) {
                        g_string_append_printf(report, "•  Batch clash: %s has %s and %s at %s %s.\n",
                                               a->batch, a->course, b->course, DAYS[d], slot_buf);
                        issues++;
                    }
                }

    refresh_display();

    if (issues == 0) {
        set_status(STATUS_OK, "No clashes found. Your timetable is conflict-free.");
    } else {
        set_status(STATUS_ERROR, "Found %d clash%s. Affected classes are highlighted in red.",
                   issues, issues == 1 ? "" : "es");
        show_message("Clash report", report->str);
    }
    g_string_free(report, TRUE);
}

static void do_clear_all(void)
{
    int n = class_count;
    class_count = 0;
    next_id = 1;
    refresh_display();
    set_status(STATUS_INFO, "Removed all %d classes.", n);
}

static void clear_all(GtkWidget *w, gpointer data)
{
    (void)w; (void)data;
    if (class_count == 0) {
        set_status(STATUS_INFO, "The timetable is already empty.");
        return;
    }
    char *msg = g_strdup_printf("This removes all %d classes. Anything you haven't saved will be lost.",
                                class_count);
    show_confirm("Clear the timetable?", msg, "Clear All", do_clear_all);
    g_free(msg);
}

static void load_demo(GtkWidget *w, gpointer data)
{
    (void)w; (void)data;
    static const struct { const char *course, *faculty, *batch; int students, lab; } demo[] = {
        { "Data Structures",                 "Dr. Sharma", "CSE-B1",   72, 0 },
        { "Design & Analysis of Algorithms", "Dr. Mehta",  "CSE-B1",   60, 0 },
        { "Operating Systems",               "Dr. Iyer",   "CSE-B2",   85, 0 },
        { "Computer Networks",               "Dr. Kapoor", "CSE-B2",   40, 0 },
        { "Database Management Systems",     "Dr Sharma",  "CSE-B2",   55, 0 },
        { "Machine Learning",                "Dr. Rao",    "AIML-B1", 110, 0 },
        { "Linear Algebra",                  "Dr. Verma",  "AIML-B1",  95, 0 },
        { "Python Programming Lab",          "Ms. Nair",   "CSE-B1",   28, 1 },
        { "Technical Communication",         "Ms. Joshi",  "CSE-B1",   35, 0 },
        { "Discrete Mathematics",            "Dr. Verma",  "CSE-B2",   65, 0 },
        { "AI Lab",                          "Dr. Rao",    "AIML-B1",  30, 1 },
        { "Environmental Studies",           "Dr. Bhatt",  "",        120, 0 },
    };

    int added = 0;
    for (size_t i = 0; i < G_N_ELEMENTS(demo) && class_count < MAX_CLASSES; i++) {
        Class *c = &classes[class_count++];
        memset(c, 0, sizeof *c);
        c->id = next_id++;
        g_strlcpy(c->course, demo[i].course, NAME_LEN);
        g_strlcpy(c->faculty, demo[i].faculty, NAME_LEN);
        g_strlcpy(c->batch, demo[i].batch, NAME_LEN);
        c->students = demo[i].students;
        c->is_lab = demo[i].lab;
        c->day = c->slot = c->room = -1;
        added++;
    }
    refresh_display();
    set_status(STATUS_INFO, "Loaded %d demo classes. Try ✦ Auto Allocate or ⚖ Compare next.", added);
}

static gboolean delete_idle(gpointer data)
{
    int id = GPOINTER_TO_INT(data);
    for (int i = 0; i < class_count; i++) {
        if (classes[i].id != id) continue;
        char name[NAME_LEN];
        g_strlcpy(name, classes[i].course, NAME_LEN);
        memmove(&classes[i], &classes[i + 1], (size_t)(class_count - i - 1) * sizeof(Class));
        class_count--;
        refresh_display();
        set_status(STATUS_INFO, "Removed \"%s\".", name);
        break;
    }
    return G_SOURCE_REMOVE;
}

static void on_delete_clicked(GtkButton *b, gpointer data)
{
    (void)b;
    /* Rebuild on idle so we don't destroy the button inside its own signal */
    g_idle_add(delete_idle, data);
}

/* ------------------------------------------------------------------ */
/* File I/O                                                            */
/* ------------------------------------------------------------------ */

static void save_timetable(GtkWidget *w, gpointer data)
{
    (void)w; (void)data;

    GString *out = g_string_new(SAVE_HEADER "\n");
    for (int i = 0; i < class_count; i++) {
        const Class *c = &classes[i];
        g_string_append_printf(out, "%s\t%s\t%s\t%d\t%d\t%d\t%d\t%d\n",
                               c->course, c->faculty, c->batch, c->students, c->is_lab,
                               c->day, c->slot, c->room);
    }

    GError *err = NULL;
    if (g_file_set_contents(SAVE_FILE, out->str, (gssize)out->len, &err)) {
        set_status(STATUS_OK, "Saved %d classes to %s.", class_count, SAVE_FILE);
    } else {
        set_status(STATUS_ERROR, "Couldn't save: %s", err->message);
        g_error_free(err);
    }
    g_string_free(out, TRUE);
}

static void load_timetable(GtkWidget *w, gpointer data)
{
    (void)w; (void)data;

    char *text = NULL;
    GError *err = NULL;
    if (!g_file_get_contents(SAVE_FILE, &text, NULL, &err)) {
        set_status(STATUS_ERROR, "Couldn't open %s: %s", SAVE_FILE, err->message);
        g_error_free(err);
        return;
    }

    char **lines = g_strsplit(text, "\n", -1);
    g_free(text);

    int version = 0;
    if (lines[0]) {
        g_strstrip(lines[0]);
        if (strcmp(lines[0], SAVE_HEADER) == 0)    version = 3;
        if (strcmp(lines[0], SAVE_HEADER_V2) == 0) version = 2;
    }
    if (version == 0) {
        set_status(STATUS_ERROR, "%s isn't a timetable file saved by this app.", SAVE_FILE);
        g_strfreev(lines);
        return;
    }
    guint fields = (version == 3) ? 8 : 6;

    /* Parse into a temp buffer so a bad file never wipes the current data */
    Class *loaded = g_new0(Class, MAX_CLASSES);
    int n = 0, skipped = 0;
    for (int i = 1; lines[i] && n < MAX_CLASSES; i++) {
        char *line = g_strchomp(lines[i]);
        if (line[0] == '\0') continue;

        char **f = g_strsplit(line, "\t", (gint)fields);
        if (g_strv_length(f) != fields) { skipped++; g_strfreev(f); continue; }

        Class c = { 0 };
        copy_clean(c.course, f[0]);
        copy_clean(c.faculty, f[1]);
        int k = 2;
        if (version == 3) copy_clean(c.batch, f[k++]);
        c.students = atoi(f[k++]);
        if (version == 3) c.is_lab = atoi(f[k++]) ? 1 : 0;
        c.day  = atoi(f[k++]);
        c.slot = atoi(f[k++]);
        c.room = atoi(f[k++]);
        g_strfreev(f);

        if (c.course[0] == '\0' || c.faculty[0] == '\0' || c.students <= 0) { skipped++; continue; }
        if (c.day < 0 || c.day >= NUM_DAYS || c.slot < 0 || c.slot >= NUM_SLOTS ||
            c.room < 0 || c.room >= NUM_ROOMS)
            c.day = c.slot = c.room = -1;   /* invalid placement -> unassigned */

        /* old v2 files had no lab flag: treat classes sitting in a lab as labs */
        if (version == 2 && c.room >= 0) c.is_lab = ROOMS[c.room].is_lab;

        loaded[n++] = c;
    }
    g_strfreev(lines);

    next_id = 1;
    for (int i = 0; i < n; i++) loaded[i].id = next_id++;
    memcpy(classes, loaded, (size_t)n * sizeof(Class));
    class_count = n;
    g_free(loaded);

    refresh_display();
    if (skipped)
        set_status(STATUS_WARN, "Loaded %d classes from %s (skipped %d damaged line%s).",
                   n, SAVE_FILE, skipped, skipped == 1 ? "" : "s");
    else
        set_status(STATUS_OK, "Loaded %d classes from %s%s.", n, SAVE_FILE,
                   version == 2 ? " (old format, batches empty)" : "");
}

static void csv_field(GString *out, const char *s, gboolean last)
{
    g_string_append_c(out, '"');
    for (const char *p = s; *p; p++) {
        if (*p == '"') g_string_append_c(out, '"');
        g_string_append_c(out, *p);
    }
    g_string_append_c(out, '"');
    g_string_append_c(out, last ? '\n' : ',');
}

static void export_csv(GtkWidget *w, gpointer data)
{
    (void)w; (void)data;

    compute_clashes();
    GString *out = g_string_new("Course,Faculty,Batch,Type,Students,Day,Time,Room,Room Capacity,Status\n");
    char buf[64];

    for (int i = 0; i < class_count; i++) {
        const Class *c = &classes[i];
        gboolean s = is_scheduled(c);

        csv_field(out, c->course, FALSE);
        csv_field(out, c->faculty, FALSE);
        csv_field(out, c->batch, FALSE);
        csv_field(out, c->is_lab ? "Lab" : "Lecture", FALSE);
        g_snprintf(buf, sizeof buf, "%d", c->students);
        csv_field(out, buf, FALSE);
        csv_field(out, s ? DAYS[c->day] : "", FALSE);
        if (s) slot_text(c->slot, buf, sizeof buf); else buf[0] = '\0';
        csv_field(out, buf, FALSE);
        csv_field(out, s ? ROOMS[c->room].name : "", FALSE);
        if (s) g_snprintf(buf, sizeof buf, "%d", ROOMS[c->room].capacity); else buf[0] = '\0';
        csv_field(out, buf, FALSE);
        csv_field(out, !s ? "Unassigned" : c->clash ? "Clash" : "OK", TRUE);
    }

    GError *err = NULL;
    if (g_file_set_contents(CSV_FILE, out->str, (gssize)out->len, &err)) {
        set_status(STATUS_OK, "Exported %d classes to %s — opens in Excel / Sheets.", class_count, CSV_FILE);
    } else {
        set_status(STATUS_ERROR, "Couldn't export CSV: %s", err->message);
        g_error_free(err);
    }
    g_string_free(out, TRUE);
}

/* ------------------------------------------------------------------ */
/* Rendering: list view + week grid                                    */
/* ------------------------------------------------------------------ */

static gboolean class_matches(const Class *c, const char *needle, guint dfilter)
{
    if (dfilter >= 1 && dfilter <= NUM_DAYS) {
        if (!is_scheduled(c) || c->day != (int)dfilter - 1) return FALSE;
    } else if (dfilter == NUM_DAYS + 1) {
        if (is_scheduled(c)) return FALSE;
    }

    if (needle && *needle) {
        char *course  = g_utf8_casefold(c->course, -1);
        char *faculty = g_utf8_casefold(c->faculty, -1);
        char *batch   = g_utf8_casefold(c->batch, -1);
        gboolean hit = strstr(course, needle) || strstr(faculty, needle) || strstr(batch, needle);
        g_free(course);
        g_free(faculty);
        g_free(batch);
        if (!hit) return FALSE;
    }
    return TRUE;
}

static GtkWidget *table_cell(GtkWidget *child, const char *extra_class, gboolean expand)
{
    GtkWidget *box = gtk_box_new(GTK_ORIENTATION_HORIZONTAL, 0);
    gtk_widget_add_css_class(box, "cell");
    if (extra_class) gtk_widget_add_css_class(box, extra_class);
    gtk_widget_set_hexpand(box, expand);
    gtk_widget_set_valign(child, GTK_ALIGN_CENTER);
    gtk_widget_set_hexpand(child, expand);
    gtk_box_append(GTK_BOX(box), child);
    return box;
}

static GtkWidget *text_cell(const char *text, const char *extra_class, gboolean expand)
{
    GtkWidget *l = gtk_label_new(text);
    gtk_label_set_xalign(GTK_LABEL(l), 0.0f);
    if (expand) {
        gtk_label_set_ellipsize(GTK_LABEL(l), PANGO_ELLIPSIZE_END);
        gtk_label_set_max_width_chars(GTK_LABEL(l), 34);
        gtk_widget_set_tooltip_text(l, text);
    }
    return table_cell(l, extra_class, expand);
}

static GtkWidget *empty_state(const char *icon, const char *title, const char *hint)
{
    GtkWidget *box = gtk_box_new(GTK_ORIENTATION_VERTICAL, 6);
    gtk_widget_set_valign(box, GTK_ALIGN_CENTER);
    gtk_widget_set_halign(box, GTK_ALIGN_CENTER);
    gtk_widget_set_vexpand(box, TRUE);
    gtk_widget_add_css_class(box, "empty-state");

    GtkWidget *i = gtk_label_new(icon);
    gtk_widget_add_css_class(i, "empty-icon");
    GtkWidget *t = gtk_label_new(title);
    gtk_widget_add_css_class(t, "empty-title");
    GtkWidget *h = gtk_label_new(hint);
    gtk_widget_add_css_class(h, "empty-hint");

    gtk_box_append(GTK_BOX(box), i);
    gtk_box_append(GTK_BOX(box), t);
    gtk_box_append(GTK_BOX(box), h);
    return box;
}

static GtkWidget *build_list_view(const char *needle, guint dfilter, int *shown_out)
{
    int shown = 0;
    for (int i = 0; i < class_count; i++)
        if (class_matches(&classes[i], needle, dfilter)) shown++;
    *shown_out = shown;

    if (class_count == 0)
        return empty_state("🗓", "No classes yet",
                           "Click ＋ Add Class, or load the demo data to try things out.");
    if (shown == 0)
        return empty_state("🔍", "Nothing matches", "Try a different search or day filter.");

    GtkWidget *grid = gtk_grid_new();
    gtk_widget_add_css_class(grid, "schedule-table");

    static const char *headers[] = { "#", "COURSE", "FACULTY", "BATCH", "STUDENTS", "DAY",
                                     "TIME", "ROOM", "STATUS", "" };
    for (int col = 0; col < (int)G_N_ELEMENTS(headers); col++)
        gtk_grid_attach(GTK_GRID(grid), text_cell(headers[col], "cell-head", col == 1), col, 0, 1, 1);

    int row = 1;
    char buf[96];
    for (int i = 0; i < class_count; i++) {
        const Class *c = &classes[i];
        if (!class_matches(c, needle, dfilter)) continue;

        gboolean s = is_scheduled(c);
        const char *row_class = c->clash ? "row-clash" : !s ? "row-unassigned"
                              : (row % 2 == 0) ? "row-alt" : NULL;
        int col = 0;

        g_snprintf(buf, sizeof buf, "%d", row);
        gtk_grid_attach(GTK_GRID(grid), text_cell(buf, row_class, FALSE), col++, row, 1, 1);

        g_snprintf(buf, sizeof buf, "%s%s", c->course, c->is_lab ? "  · Lab" : "");
        GtkWidget *course_cell = text_cell(buf, row_class, TRUE);
        gtk_widget_add_css_class(course_cell, "cell-strong");
        gtk_grid_attach(GTK_GRID(grid), course_cell, col++, row, 1, 1);

        gtk_grid_attach(GTK_GRID(grid), text_cell(c->faculty, row_class, FALSE), col++, row, 1, 1);
        gtk_grid_attach(GTK_GRID(grid), text_cell(c->batch[0] ? c->batch : "—", row_class, FALSE), col++, row, 1, 1);

        g_snprintf(buf, sizeof buf, "%d", c->students);
        gtk_grid_attach(GTK_GRID(grid), text_cell(buf, row_class, FALSE), col++, row, 1, 1);

        gtk_grid_attach(GTK_GRID(grid), text_cell(s ? DAYS[c->day] : "—", row_class, FALSE), col++, row, 1, 1);

        if (s) slot_text(c->slot, buf, sizeof buf); else g_strlcpy(buf, "—", sizeof buf);
        gtk_grid_attach(GTK_GRID(grid), text_cell(buf, row_class, FALSE), col++, row, 1, 1);

        if (s) g_snprintf(buf, sizeof buf, "%s (%d)", ROOMS[c->room].name, ROOMS[c->room].capacity);
        else   g_strlcpy(buf, "—", sizeof buf);
        gtk_grid_attach(GTK_GRID(grid), text_cell(buf, row_class, FALSE), col++, row, 1, 1);

        /* Status badge */
        const char *badge_text, *badge_class;
        if (!s) {
            badge_text = "Unassigned"; badge_class = "badge-warn";
        } else if (c->clash) {
            GString *t = g_string_new(NULL);
            if (c->clash & CLASH_ROOM)     g_string_append(t, "Room ");
            if (c->clash & CLASH_FACULTY)  g_string_append(t, "Faculty ");
            if (c->clash & CLASH_BATCH)    g_string_append(t, "Batch ");
            if (c->clash & CLASH_CAPACITY) g_string_append(t, "Capacity ");
            if (c->clash & CLASH_ROOMTYPE) g_string_append(t, "Room-type ");
            g_string_append(t, "clash");
            g_strlcpy(buf, t->str, sizeof buf);
            g_string_free(t, TRUE);
            badge_text = buf; badge_class = "badge-error";
        } else {
            badge_text = "Scheduled"; badge_class = "badge-ok";
        }
        GtkWidget *badge = gtk_label_new(badge_text);
        gtk_widget_add_css_class(badge, "badge");
        gtk_widget_add_css_class(badge, badge_class);
        gtk_widget_set_halign(badge, GTK_ALIGN_START);
        gtk_grid_attach(GTK_GRID(grid), table_cell(badge, row_class, FALSE), col++, row, 1, 1);

        /* Delete button */
        GtkWidget *del = gtk_button_new_with_label("✕");
        gtk_widget_add_css_class(del, "row-delete");
        gtk_widget_set_tooltip_text(del, "Remove this class");
        g_signal_connect(del, "clicked", G_CALLBACK(on_delete_clicked), GINT_TO_POINTER(c->id));
        gtk_grid_attach(GTK_GRID(grid), table_cell(del, row_class, FALSE), col++, row, 1, 1);

        row++;
    }
    return grid;
}

static GtkWidget *build_week_view(const char *needle, guint dfilter)
{
    GtkWidget *outer = gtk_box_new(GTK_ORIENTATION_VERTICAL, 10);
    gtk_widget_add_css_class(outer, "week-wrap");

    int unassigned = 0;
    for (int i = 0; i < class_count; i++)
        if (!is_scheduled(&classes[i]) && class_matches(&classes[i], needle, dfilter)) unassigned++;
    if (unassigned) {
        char *t = g_strdup_printf("⚠  %d class%s not on the grid yet — run ✦ Auto Allocate.",
                                  unassigned, unassigned == 1 ? " is" : "es are");
        GtkWidget *note = gtk_label_new(t);
        g_free(t);
        gtk_label_set_xalign(GTK_LABEL(note), 0.0f);
        gtk_widget_add_css_class(note, "week-note");
        gtk_box_append(GTK_BOX(outer), note);
    }

    GtkWidget *grid = gtk_grid_new();
    gtk_grid_set_row_spacing(GTK_GRID(grid), 6);
    gtk_grid_set_column_spacing(GTK_GRID(grid), 6);
    gtk_box_append(GTK_BOX(outer), grid);

    GtkWidget *corner = gtk_label_new("TIME");
    gtk_widget_add_css_class(corner, "week-head");
    gtk_grid_attach(GTK_GRID(grid), corner, 0, 0, 1, 1);

    for (int d = 0; d < NUM_DAYS; d++) {
        GtkWidget *h = gtk_label_new(DAYS[d]);
        gtk_widget_add_css_class(h, "week-head");
        gtk_widget_set_hexpand(h, TRUE);
        gtk_grid_attach(GTK_GRID(grid), h, d + 1, 0, 1, 1);
    }

    char buf[64];
    for (int s = 0; s < NUM_SLOTS; s++) {
        slot_text(s, buf, sizeof buf);
        GtkWidget *t = gtk_label_new(buf);
        gtk_widget_add_css_class(t, "week-time");
        gtk_label_set_xalign(GTK_LABEL(t), 0.0f);
        gtk_grid_attach(GTK_GRID(grid), t, 0, s + 1, 1, 1);

        for (int d = 0; d < NUM_DAYS; d++) {
            GtkWidget *cell = gtk_box_new(GTK_ORIENTATION_VERTICAL, 4);
            gtk_widget_add_css_class(cell, "week-cell");
            gtk_widget_set_hexpand(cell, TRUE);

            for (int i = 0; i < class_count; i++) {
                const Class *c = &classes[i];
                if (!is_scheduled(c) || c->day != d || c->slot != s) continue;
                if (!class_matches(c, needle, dfilter)) continue;

                char *txt = g_strdup_printf("%s\n%s · %s", c->course, ROOMS[c->room].name,
                                            c->batch[0] ? c->batch : c->faculty);
                GtkWidget *chip = gtk_label_new(txt);
                g_free(txt);
                gtk_label_set_xalign(GTK_LABEL(chip), 0.0f);
                gtk_label_set_ellipsize(GTK_LABEL(chip), PANGO_ELLIPSIZE_END);
                gtk_label_set_max_width_chars(GTK_LABEL(chip), 18);
                gtk_widget_add_css_class(chip, "chip");
                if (c->is_lab) gtk_widget_add_css_class(chip, "chip-lab");
                if (c->clash)  gtk_widget_add_css_class(chip, "chip-clash");

                char *tip = g_strdup_printf("%s%s\n%s · batch %s\n%d students in %s (%d seats)",
                                            c->course, c->is_lab ? " (Lab)" : "", c->faculty,
                                            c->batch[0] ? c->batch : "—", c->students,
                                            ROOMS[c->room].name, ROOMS[c->room].capacity);
                gtk_widget_set_tooltip_text(chip, tip);
                g_free(tip);
                gtk_box_append(GTK_BOX(cell), chip);
            }
            gtk_grid_attach(GTK_GRID(grid), cell, d + 1, s + 1, 1, 1);
        }
    }
    return outer;
}

static void refresh_display(void)
{
    int clashes = compute_clashes();
    int scheduled = 0;
    for (int i = 0; i < class_count; i++)
        if (is_scheduled(&classes[i])) scheduled++;

    char buf[64];
    g_snprintf(buf, sizeof buf, "%d / %d", class_count, MAX_CLASSES);
    gtk_label_set_text(GTK_LABEL(stat_total), buf);
    g_snprintf(buf, sizeof buf, "%d", scheduled);
    gtk_label_set_text(GTK_LABEL(stat_scheduled), buf);
    g_snprintf(buf, sizeof buf, "%d", class_count - scheduled);
    gtk_label_set_text(GTK_LABEL(stat_unassigned), buf);
    g_snprintf(buf, sizeof buf, "%d", clashes);
    gtk_label_set_text(GTK_LABEL(stat_clashes), buf);

    char *query = g_strdup(gtk_editable_get_text(GTK_EDITABLE(search_entry)));
    char *needle = g_utf8_casefold(g_strstrip(query), -1);
    guint dfilter = gtk_drop_down_get_selected(GTK_DROP_DOWN(day_filter));

    int shown = 0;
    gtk_scrolled_window_set_child(GTK_SCROLLED_WINDOW(list_scroll),
                                  build_list_view(needle, dfilter, &shown));
    gtk_scrolled_window_set_child(GTK_SCROLLED_WINDOW(week_scroll),
                                  build_week_view(needle, dfilter));

    g_snprintf(buf, sizeof buf, "Showing %d of %d", shown, class_count);
    gtk_label_set_text(GTK_LABEL(shown_label), buf);

    g_free(needle);
    g_free(query);
}

static void on_search_changed(GtkEditable *e, gpointer data)
{
    (void)e; (void)data;
    refresh_display();
}

static void on_filter_changed(GObject *o, GParamSpec *p, gpointer data)
{
    (void)o; (void)p; (void)data;
    refresh_display();
}

/* ------------------------------------------------------------------ */
/* Keyboard shortcuts                                                  */
/* ------------------------------------------------------------------ */

static gboolean sc_add(GtkWidget *w, GVariant *a, gpointer d)    { (void)w; (void)a; (void)d; show_add_dialog(NULL, NULL); return TRUE; }
static gboolean sc_save(GtkWidget *w, GVariant *a, gpointer d)   { (void)w; (void)a; (void)d; save_timetable(NULL, NULL);  return TRUE; }
static gboolean sc_load(GtkWidget *w, GVariant *a, gpointer d)   { (void)w; (void)a; (void)d; load_timetable(NULL, NULL);  return TRUE; }
static gboolean sc_search(GtkWidget *w, GVariant *a, gpointer d) { (void)w; (void)a; (void)d; gtk_widget_grab_focus(search_entry); return TRUE; }

static void add_shortcut(GtkEventController *ctrl, const char *accel, GtkShortcutFunc fn)
{
    gtk_shortcut_controller_add_shortcut(GTK_SHORTCUT_CONTROLLER(ctrl),
        gtk_shortcut_new(gtk_shortcut_trigger_parse_string(accel),
                         gtk_callback_action_new(fn, NULL, NULL)));
}

/* ------------------------------------------------------------------ */
/* Styling                                                             */
/* ------------------------------------------------------------------ */

static const char *APP_CSS =
    "window.app-window { background-color: #f3f5fa; color: #1e2433; }"

    /* Sidebar */
    ".sidebar { background-image: linear-gradient(180deg, #1e1b4b, #312e81);"
    "  color: #e0e7ff; padding: 26px 18px; min-width: 220px; }"
    ".brand-icon { font-size: 30px; }"
    ".brand-title { font-size: 20px; font-weight: 800; color: #ffffff; }"
    ".brand-subtitle { font-size: 12px; color: #a5b4fc; }"
    ".side-heading { font-size: 10px; font-weight: 800; letter-spacing: 1.5px;"
    "  color: #a5b4fc; margin-top: 20px; margin-bottom: 4px; }"
    ".side-item { font-size: 12px; color: #e0e7ff; padding: 7px 10px; border-radius: 8px;"
    "  background-color: rgba(255,255,255,0.07); }"
    ".side-cap { font-size: 11px; font-weight: 700; color: #c7d2fe; }"
    ".side-note { font-size: 11px; color: #a5b4fc; }"

    /* Content */
    ".content-area { padding: 24px 28px; }"
    ".hero { background-image: linear-gradient(120deg, #4f46e5, #7c3aed); border-radius: 18px;"
    "  padding: 22px 26px; box-shadow: 0 8px 24px rgba(79,70,229,0.25); }"
    ".hero-title { font-size: 26px; font-weight: 800; color: #ffffff; }"
    ".hero-subtitle { font-size: 14px; color: #e0e7ff; }"
    ".section-title { font-size: 11px; font-weight: 800; letter-spacing: 1.5px; color: #6b7280; }"

    /* Stat cards */
    ".stat-card { background-color: #ffffff; border-radius: 14px; padding: 14px 18px;"
    "  border: 1px solid #e5e7eb; box-shadow: 0 2px 6px rgba(15,23,42,0.05); }"
    ".stat-value { font-size: 26px; font-weight: 800; color: #111827; }"
    ".stat-caption { font-size: 10px; font-weight: 800; letter-spacing: 1px; color: #6b7280; }"
    ".accent-indigo .stat-value { color: #4f46e5; }"
    ".accent-green  .stat-value { color: #059669; }"
    ".accent-amber  .stat-value { color: #d97706; }"
    ".accent-red    .stat-value { color: #dc2626; }"

    /* Buttons */
    "button.action-button { background-image: none; background-color: #4f46e5; color: #ffffff;"
    "  border-radius: 10px; padding: 8px 16px; font-weight: 700; border: none; box-shadow: none; }"
    "button.action-button:hover { background-color: #4338ca; }"
    "button.action-button:active { background-color: #3730a3; }"
    "button.file-button { background-image: none; background-color: #ffffff; color: #374151;"
    "  border: 1px solid #d1d5db; border-radius: 10px; padding: 6px 14px; font-weight: 600; box-shadow: none; }"
    "button.file-button:hover { background-color: #f3f4f6; }"
    "button.danger-button { color: #b91c1c; border-color: #fecaca; }"
    "button.danger-button:hover { background-color: #fef2f2; }"
    "button.danger-action { background-image: none; background-color: #dc2626; color: #ffffff;"
    "  border-radius: 10px; padding: 6px 16px; font-weight: 700; border: none; box-shadow: none; }"
    "button.danger-action:hover { background-color: #b91c1c; }"

    /* Search + filter */
    ".search-label { font-weight: 700; color: #374151; }"
    "entry.search-entry { border-radius: 10px; padding: 4px 10px; background-color: #ffffff;"
    "  color: #111827; border: 1px solid #d1d5db; min-height: 34px; box-shadow: none; }"
    "entry.search-entry:focus-within { border-color: #6366f1; }"
    ".day-filter > button { background-image: none; background-color: #ffffff; color: #374151;"
    "  border: 1px solid #d1d5db; border-radius: 10px; box-shadow: none; }"
    ".shown-label { font-size: 12px; color: #6b7280; }"

    /* View switcher */
    "stackswitcher button { background-image: none; background-color: #e5e7eb; color: #374151;"
    "  border: none; box-shadow: none; padding: 4px 14px; font-weight: 700; font-size: 12px; }"
    "stackswitcher button:checked { background-color: #4f46e5; color: #ffffff; }"
    "stackswitcher button:first-child { border-radius: 8px 0 0 8px; }"
    "stackswitcher button:last-child { border-radius: 0 8px 8px 0; }"

    /* Table */
    ".table-panel { background-color: #ffffff; border-radius: 14px; border: 1px solid #e5e7eb; }"
    ".cell { padding: 9px 12px; border-bottom: 1px solid #f1f2f6; color: #1f2937; font-size: 13px; }"
    ".cell-head { background-color: #f9fafb; border-bottom: 1px solid #e5e7eb; color: #6b7280;"
    "  font-size: 10px; font-weight: 800; letter-spacing: 1px; }"
    ".cell-strong { font-weight: 700; }"
    ".row-alt { background-color: #fafbff; }"
    ".row-clash { background-color: #fef2f2; }"
    ".row-unassigned { background-color: #fffbeb; }"
    ".badge { border-radius: 999px; padding: 2px 10px; font-size: 11px; font-weight: 700; }"
    ".badge-ok { background-color: #d1fae5; color: #065f46; }"
    ".badge-warn { background-color: #fef3c7; color: #92400e; }"
    ".badge-error { background-color: #fee2e2; color: #991b1b; }"
    "button.row-delete { background-image: none; background-color: transparent; border: none;"
    "  box-shadow: none; color: #9ca3af; min-width: 26px; min-height: 26px; padding: 0; border-radius: 8px; }"
    "button.row-delete:hover { background-color: #fee2e2; color: #dc2626; }"

    /* Empty state */
    ".empty-state { padding: 50px; }"
    ".empty-icon { font-size: 40px; }"
    ".empty-title { font-size: 16px; font-weight: 800; color: #374151; }"
    ".empty-hint { font-size: 13px; color: #9ca3af; }"

    /* Week grid */
    ".week-wrap { padding: 12px; }"
    ".week-note { background-color: #fffbeb; color: #92400e; border-radius: 10px; padding: 8px 12px;"
    "  font-size: 12px; font-weight: 600; }"
    ".week-head { font-weight: 800; font-size: 11px; letter-spacing: 1px; color: #4b5563;"
    "  padding: 8px; background-color: #f3f4f6; border-radius: 8px; }"
    ".week-time { font-size: 11px; font-weight: 700; color: #6b7280; padding: 8px; }"
    ".week-cell { background-color: #fafbff; border: 1px solid #eef0f6; border-radius: 10px;"
    "  padding: 4px; min-height: 58px; min-width: 130px; }"
    ".chip { background-color: #e0e7ff; color: #3730a3; border-radius: 8px; padding: 4px 8px;"
    "  font-size: 11px; font-weight: 600; }"
    ".chip-lab { background-color: #dcfce7; color: #166534; }"
    ".chip-clash { background-color: #fee2e2; color: #991b1b; }"

    /* Status bar */
    ".status-bar { padding: 9px 14px; border-radius: 10px; background-color: #eef2ff;"
    "  color: #3730a3; font-size: 12px; font-weight: 600; }"
    ".status-ok { background-color: #ecfdf5; color: #065f46; }"
    ".status-warn { background-color: #fffbeb; color: #92400e; }"
    ".status-error { background-color: #fef2f2; color: #991b1b; }"

    /* Dialogs */
    "window.dialog-window { background-color: #ffffff; color: #111827; }"
    ".dialog-body { padding: 22px 24px; }"
    ".dialog-title { font-size: 18px; font-weight: 800; }"
    ".dialog-text { font-size: 13px; color: #374151; }"
    ".form-label { font-weight: 600; color: #374151; }"
    ".form-hint { font-size: 12px; color: #6b7280; }"
    ".form-error { color: #dc2626; font-size: 12px; font-weight: 600; }"
    ".dialog-window entry, .dialog-window spinbutton, .dialog-window dropdown > button {"
    "  background-image: none; background-color: #ffffff; color: #111827;"
    "  border: 1px solid #d1d5db; border-radius: 8px; box-shadow: none; }";

static void load_css(void)
{
    GtkCssProvider *provider = gtk_css_provider_new();
#if GTK_CHECK_VERSION(4, 12, 0)
    gtk_css_provider_load_from_string(provider, APP_CSS);
#else
    gtk_css_provider_load_from_data(provider, APP_CSS, -1);
#endif
    gtk_style_context_add_provider_for_display(gdk_display_get_default(),
                                               GTK_STYLE_PROVIDER(provider),
                                               GTK_STYLE_PROVIDER_PRIORITY_APPLICATION);
    g_object_unref(provider);
}

/* ------------------------------------------------------------------ */
/* Widget builders                                                     */
/* ------------------------------------------------------------------ */

static GtkWidget *make_stat_card(const char *value, const char *caption,
                                 const char *accent, GtkWidget **value_out)
{
    GtkWidget *card = gtk_box_new(GTK_ORIENTATION_VERTICAL, 2);
    gtk_widget_add_css_class(card, "stat-card");
    if (accent) gtk_widget_add_css_class(card, accent);
    gtk_widget_set_hexpand(card, TRUE);

    GtkWidget *v = gtk_label_new(value);
    gtk_widget_add_css_class(v, "stat-value");
    gtk_label_set_xalign(GTK_LABEL(v), 0.0f);

    GtkWidget *c = gtk_label_new(caption);
    gtk_widget_add_css_class(c, "stat-caption");
    gtk_label_set_xalign(GTK_LABEL(c), 0.0f);

    gtk_box_append(GTK_BOX(card), v);
    gtk_box_append(GTK_BOX(card), c);
    if (value_out) *value_out = v;
    return card;
}

static GtkWidget *make_button(const char *label, GCallback cb)
{
    GtkWidget *b = gtk_button_new_with_label(label);
    gtk_widget_add_css_class(b, "action-button");
    g_signal_connect(b, "clicked", cb, NULL);
    return b;
}

static GtkWidget *make_file_button(const char *label, const char *tooltip, GCallback cb)
{
    GtkWidget *b = gtk_button_new_with_label(label);
    gtk_widget_add_css_class(b, "file-button");
    if (tooltip) gtk_widget_set_tooltip_text(b, tooltip);
    g_signal_connect(b, "clicked", cb, NULL);
    return b;
}

static GtkWidget *section_title(const char *text)
{
    GtkWidget *l = gtk_label_new(text);
    gtk_widget_add_css_class(l, "section-title");
    gtk_label_set_xalign(GTK_LABEL(l), 0.0f);
    return l;
}

static GtkWidget *side_label(const char *text, const char *css)
{
    GtkWidget *l = gtk_label_new(text);
    gtk_label_set_xalign(GTK_LABEL(l), 0.0f);
    gtk_label_set_wrap(GTK_LABEL(l), TRUE);
    gtk_widget_add_css_class(l, css);
    return l;
}

static GtkWidget *build_sidebar(void)
{
    GtkWidget *side = gtk_box_new(GTK_ORIENTATION_VERTICAL, 6);
    gtk_widget_add_css_class(side, "sidebar");

    GtkWidget *brand = gtk_box_new(GTK_ORIENTATION_HORIZONTAL, 10);
    GtkWidget *icon = gtk_label_new("🗓");
    gtk_widget_add_css_class(icon, "brand-icon");
    GtkWidget *names = gtk_box_new(GTK_ORIENTATION_VERTICAL, 0);
    gtk_widget_set_valign(names, GTK_ALIGN_CENTER);
    gtk_box_append(GTK_BOX(names), side_label("Timetable", "brand-title"));
    gtk_box_append(GTK_BOX(names), side_label("Allocator", "brand-subtitle"));
    gtk_box_append(GTK_BOX(brand), icon);
    gtk_box_append(GTK_BOX(brand), names);
    gtk_box_append(GTK_BOX(side), brand);

    gtk_box_append(GTK_BOX(side), side_label("ROOMS", "side-heading"));
    for (int i = 0; i < NUM_ROOMS; i++) {
        GtkWidget *row = gtk_box_new(GTK_ORIENTATION_HORIZONTAL, 6);
        gtk_widget_add_css_class(row, "side-item");
        char nm[48];
        g_snprintf(nm, sizeof nm, "%s%s", ROOMS[i].name, ROOMS[i].is_lab ? "  · lab" : "");
        GtkWidget *name = gtk_label_new(nm);
        gtk_label_set_xalign(GTK_LABEL(name), 0.0f);
        gtk_widget_set_hexpand(name, TRUE);
        char buf[32];
        g_snprintf(buf, sizeof buf, "%d seats", ROOMS[i].capacity);
        GtkWidget *cap = gtk_label_new(buf);
        gtk_widget_add_css_class(cap, "side-cap");
        gtk_box_append(GTK_BOX(row), name);
        gtk_box_append(GTK_BOX(row), cap);
        gtk_box_append(GTK_BOX(side), row);
    }

    gtk_box_append(GTK_BOX(side), side_label("ALGORITHMS", "side-heading"));
    gtk_box_append(GTK_BOX(side), side_label("Merge Sort · O(n log n)", "side-item"));
    gtk_box_append(GTK_BOX(side), side_label("Greedy best-fit · O(n·D·S·R)", "side-item"));
    gtk_box_append(GTK_BOX(side), side_label("Backtracking fallback · exact", "side-item"));
    gtk_box_append(GTK_BOX(side), side_label("Bucketed clash scan · ~O(n)", "side-item"));
    gtk_box_append(GTK_BOX(side), side_label("O(1) occupancy tables", "side-item"));

    GtkWidget *spacer = gtk_box_new(GTK_ORIENTATION_VERTICAL, 0);
    gtk_widget_set_vexpand(spacer, TRUE);
    gtk_box_append(GTK_BOX(side), spacer);

    gtk_box_append(GTK_BOX(side), side_label("SHORTCUTS", "side-heading"));
    gtk_box_append(GTK_BOX(side), side_label("Ctrl+N  add class\nCtrl+S  save · Ctrl+O  load\nCtrl+F  search",
                                             "side-note"));
    return side;
}

/* ------------------------------------------------------------------ */
/* Main window                                                         */
/* ------------------------------------------------------------------ */

static void activate(GtkApplication *app, gpointer user_data)
{
    (void)user_data;
    load_css();

    window = gtk_application_window_new(app);
    gtk_window_set_title(GTK_WINDOW(window), "University Timetable Allocator");
    gtk_window_set_default_size(GTK_WINDOW(window), 1320, 860);
    gtk_widget_add_css_class(window, "app-window");

    GtkEventController *shortcuts = gtk_shortcut_controller_new();
    gtk_shortcut_controller_set_scope(GTK_SHORTCUT_CONTROLLER(shortcuts), GTK_SHORTCUT_SCOPE_GLOBAL);
    add_shortcut(shortcuts, "<Control>n", sc_add);
    add_shortcut(shortcuts, "<Control>s", sc_save);
    add_shortcut(shortcuts, "<Control>o", sc_load);
    add_shortcut(shortcuts, "<Control>f", sc_search);
    gtk_widget_add_controller(window, shortcuts);

    GtkWidget *root = gtk_box_new(GTK_ORIENTATION_HORIZONTAL, 0);
    gtk_window_set_child(GTK_WINDOW(window), root);
    gtk_box_append(GTK_BOX(root), build_sidebar());

    GtkWidget *content = gtk_box_new(GTK_ORIENTATION_VERTICAL, 14);
    gtk_widget_add_css_class(content, "content-area");
    gtk_widget_set_hexpand(content, TRUE);
    gtk_widget_set_vexpand(content, TRUE);
    gtk_box_append(GTK_BOX(root), content);

    /* Hero */
    GtkWidget *hero = gtk_box_new(GTK_ORIENTATION_VERTICAL, 6);
    gtk_widget_add_css_class(hero, "hero");
    GtkWidget *title = gtk_label_new("University Timetable Dashboard");
    gtk_widget_add_css_class(title, "hero-title");
    gtk_label_set_xalign(GTK_LABEL(title), 0.0f);
    GtkWidget *subtitle = gtk_label_new(
        "Plan classes, allocate rooms and keep your campus schedule conflict-free.");
    gtk_widget_add_css_class(subtitle, "hero-subtitle");
    gtk_label_set_xalign(GTK_LABEL(subtitle), 0.0f);
    gtk_box_append(GTK_BOX(hero), title);
    gtk_box_append(GTK_BOX(hero), subtitle);
    gtk_box_append(GTK_BOX(content), hero);

    /* Overview — live stats */
    gtk_box_append(GTK_BOX(content), section_title("OVERVIEW"));
    GtkWidget *stats_row = gtk_box_new(GTK_ORIENTATION_HORIZONTAL, 12);
    gtk_box_append(GTK_BOX(content), stats_row);
    gtk_box_append(GTK_BOX(stats_row), make_stat_card("0 / 100", "TOTAL CLASSES", "accent-indigo", &stat_total));
    gtk_box_append(GTK_BOX(stats_row), make_stat_card("0", "SCHEDULED", "accent-green", &stat_scheduled));
    gtk_box_append(GTK_BOX(stats_row), make_stat_card("0", "UNASSIGNED", "accent-amber", &stat_unassigned));
    gtk_box_append(GTK_BOX(stats_row), make_stat_card("0", "CLASHES", "accent-red", &stat_clashes));
    gtk_box_append(GTK_BOX(stats_row), make_stat_card("6 × 8", "DAYS × SLOTS", NULL, NULL));
    gtk_box_append(GTK_BOX(stats_row), make_stat_card("5", "ROOMS", NULL, NULL));

    /* Quick actions + file buttons on one row */
    gtk_box_append(GTK_BOX(content), section_title("QUICK ACTIONS"));
    GtkWidget *toolbar = gtk_box_new(GTK_ORIENTATION_HORIZONTAL, 8);
    gtk_box_append(GTK_BOX(content), toolbar);
    gtk_box_append(GTK_BOX(toolbar), make_button("＋ Add Class",         G_CALLBACK(show_add_dialog)));
    gtk_box_append(GTK_BOX(toolbar), make_button("⇅ Sort (Merge Sort)",  G_CALLBACK(sort_classes)));
    gtk_box_append(GTK_BOX(toolbar), make_button("✦ Auto Allocate",      G_CALLBACK(automatic_allocation)));
    gtk_box_append(GTK_BOX(toolbar), make_button("⚖ Compare",            G_CALLBACK(compare_strategies)));
    gtk_box_append(GTK_BOX(toolbar), make_button("⚠ Detect Clashes",     G_CALLBACK(detect_conflicts)));

    GtkWidget *gap = gtk_box_new(GTK_ORIENTATION_HORIZONTAL, 0);
    gtk_widget_set_hexpand(gap, TRUE);
    gtk_box_append(GTK_BOX(toolbar), gap);

    gtk_box_append(GTK_BOX(toolbar), make_file_button("Save", "Save to " SAVE_FILE " (Ctrl+S)", G_CALLBACK(save_timetable)));
    gtk_box_append(GTK_BOX(toolbar), make_file_button("Load", "Load from " SAVE_FILE " (Ctrl+O)", G_CALLBACK(load_timetable)));
    gtk_box_append(GTK_BOX(toolbar), make_file_button("Export CSV", "Write " CSV_FILE, G_CALLBACK(export_csv)));
    gtk_box_append(GTK_BOX(toolbar), make_file_button("Demo Data", "Add 12 sample CSE classes with batches and labs", G_CALLBACK(load_demo)));
    GtkWidget *clear = make_file_button("Clear All", "Remove every class", G_CALLBACK(clear_all));
    gtk_widget_add_css_class(clear, "danger-button");
    gtk_box_append(GTK_BOX(toolbar), clear);

    /* Search + day filter */
    GtkWidget *search_row = gtk_box_new(GTK_ORIENTATION_HORIZONTAL, 10);
    gtk_box_append(GTK_BOX(content), search_row);
    GtkWidget *search_label = gtk_label_new("Search");
    gtk_widget_add_css_class(search_label, "search-label");
    gtk_box_append(GTK_BOX(search_row), search_label);

    search_entry = gtk_entry_new();
    gtk_entry_set_placeholder_text(GTK_ENTRY(search_entry), "Search by course, faculty or batch...");
    gtk_widget_add_css_class(search_entry, "search-entry");
    gtk_widget_set_hexpand(search_entry, TRUE);
    gtk_box_append(GTK_BOX(search_row), search_entry);
    g_signal_connect(search_entry, "changed", G_CALLBACK(on_search_changed), NULL);

    const char *filter_items[NUM_DAYS + 3];
    filter_items[0] = "All days";
    for (int i = 0; i < NUM_DAYS; i++) filter_items[i + 1] = DAYS[i];
    filter_items[NUM_DAYS + 1] = "Unassigned";
    filter_items[NUM_DAYS + 2] = NULL;
    day_filter = gtk_drop_down_new_from_strings(filter_items);
    gtk_widget_add_css_class(day_filter, "day-filter");
    gtk_box_append(GTK_BOX(search_row), day_filter);
    g_signal_connect(day_filter, "notify::selected", G_CALLBACK(on_filter_changed), NULL);

    shown_label = gtk_label_new("");
    gtk_widget_add_css_class(shown_label, "shown-label");
    gtk_box_append(GTK_BOX(search_row), shown_label);

    /* Schedule header with view switcher */
    GtkWidget *table_head = gtk_box_new(GTK_ORIENTATION_HORIZONTAL, 10);
    gtk_box_append(GTK_BOX(content), table_head);
    GtkWidget *table_title = section_title("WEEKLY CLASS SCHEDULE");
    gtk_widget_set_hexpand(table_title, TRUE);
    gtk_widget_set_valign(table_title, GTK_ALIGN_CENTER);
    gtk_box_append(GTK_BOX(table_head), table_title);

    GtkWidget *stack = gtk_stack_new();
    gtk_stack_set_transition_type(GTK_STACK(stack), GTK_STACK_TRANSITION_TYPE_CROSSFADE);
    GtkWidget *switcher = gtk_stack_switcher_new();
    gtk_stack_switcher_set_stack(GTK_STACK_SWITCHER(switcher), GTK_STACK(stack));
    gtk_box_append(GTK_BOX(table_head), switcher);

    GtkWidget *table_panel = gtk_box_new(GTK_ORIENTATION_VERTICAL, 0);
    gtk_widget_add_css_class(table_panel, "table-panel");
    gtk_widget_set_vexpand(table_panel, TRUE);
    gtk_widget_set_overflow(table_panel, GTK_OVERFLOW_HIDDEN);
    gtk_box_append(GTK_BOX(content), table_panel);
    gtk_box_append(GTK_BOX(table_panel), stack);
    gtk_widget_set_vexpand(stack, TRUE);

    list_scroll = gtk_scrolled_window_new();
    gtk_scrolled_window_set_policy(GTK_SCROLLED_WINDOW(list_scroll),
                                   GTK_POLICY_AUTOMATIC, GTK_POLICY_AUTOMATIC);
    gtk_stack_add_titled(GTK_STACK(stack), list_scroll, "list", "List");

    week_scroll = gtk_scrolled_window_new();
    gtk_scrolled_window_set_policy(GTK_SCROLLED_WINDOW(week_scroll),
                                   GTK_POLICY_AUTOMATIC, GTK_POLICY_AUTOMATIC);
    gtk_stack_add_titled(GTK_STACK(stack), week_scroll, "week", "Week Grid");

    /* Status bar */
    status_label = gtk_label_new("");
    gtk_widget_add_css_class(status_label, "status-bar");
    gtk_label_set_xalign(GTK_LABEL(status_label), 0.0f);
    gtk_label_set_ellipsize(GTK_LABEL(status_label), PANGO_ELLIPSIZE_END);
    gtk_box_append(GTK_BOX(content), status_label);

    refresh_display();
    set_status(STATUS_INFO, "Ready. Add your first class (Ctrl+N) or load the demo data to get started.");
    gtk_window_present(GTK_WINDOW(window));
}

/* ------------------------------------------------------------------ */
/* Program entry point                                                 */
/* ------------------------------------------------------------------ */

int main(int argc, char **argv)
{
    GtkApplication *app = gtk_application_new("com.student.timetableallocator",
                                              G_APPLICATION_DEFAULT_FLAGS);
    g_signal_connect(app, "activate", G_CALLBACK(activate), NULL);
    int status = g_application_run(G_APPLICATION(app), argc, argv);
    g_object_unref(app);
    return status;
}