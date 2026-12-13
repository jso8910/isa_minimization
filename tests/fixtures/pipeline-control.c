/* Volatile inputs keep the loads and multiplication in the compiled image. */
static volatile unsigned input[5] = {3, 9, 2, 7, 4};
static volatile unsigned output;

int main(void) {
    unsigned acc = 0;
    for (unsigned i = 0; i < 4; i++) {
        unsigned a = input[i];
        unsigned b = input[i + 1];
        if (a & 1)
            acc += a * b;
        else
            acc -= a;
    }
    output = acc;
    return output != 71;
}
