int main(void) {
    __asm__ volatile(
        "mov r0, #5\n\t"
        "mov r1, #7\n\t"
        "mul r4, r0, r1\n\t"
        "mov r4, #0\n\t"
        : : : "r0", "r1", "r4", "cc");
    return 7;
}
