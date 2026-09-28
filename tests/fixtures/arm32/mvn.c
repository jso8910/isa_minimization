int main(void) {
    int input = 7, result;
    __asm__ volatile("mvn %0, %1" : "=r"(result) : "r"(input));
    return result;
}
