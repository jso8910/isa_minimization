#include <errno.h>
#include <stddef.h>
#include <stdint.h>
#include <sys/stat.h>
#include <sys/types.h>

#define UART (*(volatile uint32_t *)0x10000000u)
#define EXIT (*(volatile uint32_t *)0x10000004u)

extern char _heap_start[], _heap_end[];

/* The independent simulator and the RTL board use the same MMIO contract. */
void _exit(int status) {
    EXIT = (uint32_t)status;
    for (;;) {}
}

ssize_t _write(int fd, const void *buf, size_t len) {
    if (fd != 1 && fd != 2) {
        errno = EBADF;
        return -1;
    }
    const unsigned char *bytes = buf;
    for (size_t i = 0; i < len; ++i)
        UART = bytes[i];
    return (ssize_t)len;
}

void *_sbrk(ptrdiff_t n) {
    static char *end;
    if (!end) end = _heap_start;
    if (n > _heap_end - end || n < _heap_start - end) {
        errno = ENOMEM;
        return (void *)-1;
    }
    char *prior = end;
    end += n;
    return prior;
}
int _close(int fd) { (void)fd; return -1; }
int _isatty(int fd) { return fd >= 0 && fd <= 2; }
off_t _lseek(int fd, off_t off, int whence) {
    (void)fd; (void)off; (void)whence; errno = ESPIPE; return -1;
}
int _fstat(int fd, struct stat *stat) {
    if (!_isatty(fd)) { errno = EBADF; return -1; }
    stat->st_mode = S_IFCHR;
    return 0;
}
ssize_t _read(int fd, void *buf, size_t len) {
    (void)fd; (void)buf; (void)len;
    return 0;
}
int _kill(int pid, int sig) { (void)pid; (void)sig; errno = EINVAL; return -1; }
int _getpid(void) { return 1; }

/* Embench timing hooks are empty. The simulator counts whole-image cycles. */
void initialise_board(void) {}
void start_trigger(void) {}
void stop_trigger(void) {}
