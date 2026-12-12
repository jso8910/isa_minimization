/* Minimal newlib board support. The loader zeroes BSS. */
#include <stdint.h>
#include <sys/stat.h>
#include <errno.h>
#include <stddef.h>
#define UART (*(volatile unsigned char *)0xffff0000)
#define STATUS (*(volatile unsigned *)0xffff0004)
extern char end;
void *_sbrk(ptrdiff_t n) {
    static uintptr_t heap = (uintptr_t)&end;
    uintptr_t old = heap;
    if (heap+n >= 0xe00000 || heap+n < (uintptr_t)&end) {
        errno = ENOMEM;
        return (void *)-1;
    }
    heap += n;
    return (void *)old;
}
int _write(int fd, const char *p, int n) {
    (void)fd;
    for(int i=0; i<n; ++i) UART = p[i];
    return n;
}
int _read(int fd, char *p, int n) { (void)fd; (void)p; (void)n; return 0; }
void _exit(int status) { STATUS = status; for (;;) {} }
int _close(int fd) { return -1; }
int _fstat(int fd, struct stat *st) { st->st_mode=S_IFCHR; return 0; }
int _isatty(int fd) { return 1; }
int _lseek(int fd,int pos,int whence) { return 0; }
int _getpid(void) { return 1; }
int _kill(int pid, int sig) { return -1; }
void _init(void) {}
void _fini(void) {}
void initialise_board(void) {}
void start_trigger(void) {}
void stop_trigger(void) {}
