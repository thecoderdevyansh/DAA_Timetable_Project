#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#include <ctype.h>

#define MAX 100
#define DATA_FILE "timetable.dat"
#define CSV_FILE "timetable.csv"

typedef struct {
    char course[50];
    char faculty[50];
    char room[20];
    int day;
    int slot;
} Class;

Class timetable[MAX];
int count = 0;

const char *days[] = {
    "", "Monday", "Tuesday", "Wednesday",
    "Thursday", "Friday", "Saturday"
};

const char *rooms[] = {
    "R101", "R102", "R103", "R104", "R105"
};

/* ---------- INPUT FUNCTIONS ---------- */

void readLine(const char *prompt, char *buffer, int size) {
    printf("%s", prompt);

    if (fgets(buffer, size, stdin) == NULL) {
        buffer[0] = '\0';
        return;
    }

    buffer[strcspn(buffer, "\n")] = '\0';
}

int readInt(const char *prompt) {
    char input[50];
    char *end;
    long value;

    while (1) {
        readLine(prompt, input, sizeof(input));
        value = strtol(input, &end, 10);

        while (isspace((unsigned char)*end)) {
            end++;
        }

        if (end != input && *end == '\0' &&
            value >= -2147483647L && value <= 2147483647L) {
            return (int)value;
        }

        printf("Please enter a valid number.\n");
    }
}

/* ---------- DISPLAY ---------- */

void printClass(Class c, int number) {
    printf("%-4d | %-25s | %-18s | %-7s | %-10s | Slot %d\n",
           number, c.course, c.faculty, c.room,
           days[c.day], c.slot);
}

void displayTimetable(void) {
    if (count == 0) {
        printf("\nNo classes available.\n");
        return;
    }

    printf("\n================ UNIVERSITY TIMETABLE ================\n");
    printf("No.  | Course                    | Faculty            | Room    | Day        | Time\n");
    printf("--------------------------------------------------------------------------\n");

    for (int i = 0; i < count; i++) {
        printClass(timetable[i], i + 1);
    }

    printf("--------------------------------------------------------------------------\n");
    printf("Total classes: %d\n", count);
}

/* ---------- CONFLICT DETECTION ---------- */

/* ignoreIndex is used when updating an existing class.
   Pass -1 when checking a new class. */

int hasConflict(Class c, int ignoreIndex) {
    for (int i = 0; i < count; i++) {
        if (i == ignoreIndex) {
            continue;
        }

        if (timetable[i].day == c.day &&
            timetable[i].slot == c.slot) {

            if (strcmp(timetable[i].faculty, c.faculty) == 0) {
                printf("Faculty clash with %s!\n", timetable[i].course);
                return 1;
            }

            if (strcmp(timetable[i].room, c.room) == 0) {
                printf("Room clash with %s!\n", timetable[i].course);
                return 1;
            }
        }
    }

    return 0;
}

/* ---------- ADD CLASS ---------- */

int getClassDetails(Class *c) {
    readLine("Enter course name: ", c->course, sizeof(c->course));
    readLine("Enter faculty name: ", c->faculty, sizeof(c->faculty));
    readLine("Enter room number: ", c->room, sizeof(c->room));

    c->day = readInt("Select day (1=Mon to 6=Sat): ");
    c->slot = readInt("Enter time slot (1 to 6): ");

    if (strlen(c->course) == 0 ||
        strlen(c->faculty) == 0 ||
        strlen(c->room) == 0) {
        printf("Fields cannot be empty.\n");
        return 0;
    }

    if (c->day < 1 || c->day > 6 ||
        c->slot < 1 || c->slot > 6) {
        printf("Invalid day or time slot.\n");
        return 0;
    }

    return 1;
}

void addClass(void) {
    if (count >= MAX) {
        printf("Timetable is full!\n");
        return;
    }

    Class c;

    printf("\n--- ADD NEW CLASS ---\n");

    if (!getClassDetails(&c)) {
        return;
    }

    if (hasConflict(c, -1)) {
        printf("Class not added because of a clash.\n");
        return;
    }

    timetable[count++] = c;
    printf("Class added successfully!\n");
}

/* ---------- SEARCH COURSE: LINEAR SEARCH ---------- */

void searchCourse(void) {
    char name[50];
    int found = 0;

    if (count == 0) {
        printf("No classes available to search.\n");
        return;
    }

    readLine("Enter course name to search: ", name, sizeof(name));

    for (int i = 0; i < count; i++) {
        if (strcmp(timetable[i].course, name) == 0) {
            printf("\nCourse found:\n");
            printClass(timetable[i], i + 1);
            found = 1;
        }
    }

    if (!found) {
        printf("Course not found.\n");
    }
}

/* ---------- MERGE SORT ---------- */

void merge(Class arr[], Class temp[], int left, int mid, int right) {
    int i = left;
    int j = mid + 1;
    int k = left;

    while (i <= mid && j <= right) {
        if (arr[i].day < arr[j].day ||
            (arr[i].day == arr[j].day &&
             arr[i].slot <= arr[j].slot)) {
            temp[k++] = arr[i++];
        } else {
            temp[k++] = arr[j++];
        }
    }

    while (i <= mid) {
        temp[k++] = arr[i++];
    }

    while (j <= right) {
        temp[k++] = arr[j++];
    }

    for (i = left; i <= right; i++) {
        arr[i] = temp[i];
    }
}

void mergeSort(Class arr[], Class temp[], int left, int right) {
    if (left < right) {
        int mid = left + (right - left) / 2;

        mergeSort(arr, temp, left, mid);
        mergeSort(arr, temp, mid + 1, right);

        merge(arr, temp, left, mid, right);
    }
}

void sortTimetable(void) {
    if (count < 2) {
        printf("Not enough classes to sort.\n");
        return;
    }

    Class temp[MAX];

    mergeSort(timetable, temp, 0, count - 1);

    printf("Timetable sorted using Merge Sort!\n");
}

/* ---------- DELETE CLASS ---------- */

void deleteClass(void) {
    if (count == 0) {
        printf("No classes available to delete.\n");
        return;
    }

    displayTimetable();

    int position = readInt("Enter class number to delete: ");

    if (position < 1 || position > count) {
        printf("Invalid class number.\n");
        return;
    }

    for (int i = position - 1; i < count - 1; i++) {
        timetable[i] = timetable[i + 1];
    }

    count--;
    printf("Class deleted successfully!\n");
}

/* ---------- UPDATE CLASS ---------- */

void updateClass(void) {
    if (count == 0) {
        printf("No classes available to update.\n");
        return;
    }

    displayTimetable();

    int position = readInt("Enter class number to update: ");

    if (position < 1 || position > count) {
        printf("Invalid class number.\n");
        return;
    }

    Class updated;

    printf("\nEnter the new details:\n");

    if (!getClassDetails(&updated)) {
        return;
    }

    if (hasConflict(updated, position - 1)) {
        printf("Update cancelled because of a clash.\n");
        return;
    }

    timetable[position - 1] = updated;
    printf("Class updated successfully!\n");
}

/* ---------- GREEDY AUTOMATIC ALLOCATION ---------- */

void automaticAllocation(void) {
    if (count >= MAX) {
        printf("Timetable is full!\n");
        return;
    }

    Class c = {0};

    printf("\n--- AUTOMATIC TIMETABLE ALLOCATION ---\n");

    readLine("Enter course name: ", c.course, sizeof(c.course));
    readLine("Enter faculty name: ", c.faculty, sizeof(c.faculty));

    if (strlen(c.course) == 0 || strlen(c.faculty) == 0) {
        printf("Course and faculty cannot be empty.\n");
        return;
    }

    /* Greedy strategy:
       Choose the first available day, slot and room. */

    for (int day = 1; day <= 6; day++) {
        for (int slot = 1; slot <= 6; slot++) {
            for (int r = 0; r < 5; r++) {
                strcpy(c.room, rooms[r]);
                c.day = day;
                c.slot = slot;

                if (!hasConflict(c, -1)) {
                    timetable[count++] = c;

                    printf("\nAutomatic allocation successful!\n");
                    printClass(c, count);
                    return;
                }
            }
        }
    }

    printf("No available room and time slot found.\n");
}

/* ---------- SAVE DATA ---------- */

void saveTimetable(void) {
    FILE *file = fopen(DATA_FILE, "wb");

    if (file == NULL) {
        printf("Unable to save timetable.\n");
        return;
    }

    fwrite(&count, sizeof(int), 1, file);
    fwrite(timetable, sizeof(Class), count, file);

    fclose(file);

    printf("Timetable saved successfully in %s\n", DATA_FILE);
}

/* ---------- LOAD DATA ---------- */

void loadTimetable(void) {
    FILE *file = fopen(DATA_FILE, "rb");

    if (file == NULL) {
        printf("No saved timetable file found.\n");
        return;
    }

    int savedCount;

    if (fread(&savedCount, sizeof(int), 1, file) != 1 ||
        savedCount < 0 || savedCount > MAX) {
        printf("Invalid timetable file.\n");
        fclose(file);
        return;
    }

    if (fread(timetable, sizeof(Class), savedCount, file) !=
        (size_t)savedCount) {
        printf("Could not read timetable data.\n");
        fclose(file);
        return;
    }

    count = savedCount;
    fclose(file);

    printf("Timetable loaded successfully!\n");
}

/* ---------- CSV EXPORT ---------- */

void writeCSVField(FILE *file, const char *value) {
    fputc('"', file);

    while (*value) {
        if (*value == '"') {
            fputc('"', file);
        }

        fputc(*value, file);
        value++;
    }

    fputc('"', file);
}

void exportCSV(void) {
    FILE *file = fopen(CSV_FILE, "w");

    if (file == NULL) {
        printf("Unable to create CSV file.\n");
        return;
    }

    fprintf(file, "Course,Faculty,Room,Day,Slot\n");

    for (int i = 0; i < count; i++) {
        writeCSVField(file, timetable[i].course);
        fprintf(file, ",");

        writeCSVField(file, timetable[i].faculty);
        fprintf(file, ",");

        writeCSVField(file, timetable[i].room);
        fprintf(file, ",");

        writeCSVField(file, days[timetable[i].day]);
        fprintf(file, ",%d\n", timetable[i].slot);
    }

    fclose(file);

    printf("CSV exported successfully as %s\n", CSV_FILE);
}

/* ---------- MAIN MENU ---------- */

int main(void) {
    int choice;

    do {
        printf("\n");
        printf("====================================================\n");
        printf("       UNIVERSITY TIMETABLE ALLOCATION ENGINE\n");
        printf("====================================================\n");

        printf("1.  Add New Class\n");
        printf("2.  Display Timetable\n");
        printf("3.  Search Course\n");
        printf("4.  Sort Timetable (Merge Sort)\n");
        printf("5.  Delete Class\n");
        printf("6.  Update Class\n");
        printf("7.  Automatic Timetable Generation (Greedy)\n");
        printf("8.  Detect Scheduling Conflicts\n");
        printf("9.  Save Timetable\n");
        printf("10. Load Timetable\n");
        printf("11. Export Timetable to CSV\n");
        printf("12. Exit\n");

        printf("====================================================\n");

        choice = readInt("Enter your choice: ");

        switch (choice) {
            case 1:
                addClass();
                break;

            case 2:
                displayTimetable();
                break;

            case 3:
                searchCourse();
                break;

            case 4:
                sortTimetable();
                break;

            case 5:
                deleteClass();
                break;

            case 6:
                updateClass();
                break;

            case 7:
                automaticAllocation();
                break;

            case 8:
                if (count == 0) {
                    printf("No classes available.\n");
                } else {
                    printf("Checking timetable conflicts...\n");
                    int conflicts = 0;

                    for (int i = 0; i < count; i++) {
                        for (int j = i + 1; j < count; j++) {
                            if (timetable[i].day == timetable[j].day &&
                                timetable[i].slot == timetable[j].slot &&
                                (strcmp(timetable[i].faculty,
                                        timetable[j].faculty) == 0 ||
                                 strcmp(timetable[i].room,
                                        timetable[j].room) == 0)) {
                                printf("Conflict: %s and %s\n",
                                       timetable[i].course,
                                       timetable[j].course);
                                conflicts++;
                            }
                        }
                    }

                    if (conflicts == 0) {
                        printf("No scheduling conflicts found!\n");
                    }
                }
                break;

            case 9:
                saveTimetable();
                break;

            case 10:
                loadTimetable();
                break;

            case 11:
                exportCSV();
                break;

            case 12:
                printf("Thank you for using the Timetable Engine!\n");
                break;

            default:
                printf("Invalid choice. Try again.\n");
        }

    } while (choice != 12);

    return 0;
}