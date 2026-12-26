namespace BabelJsProgram;
static partial class Program {
// Sample 07: Structured while + for loops with continue (preserving step) and break
static double collatzSteps(double start) {
    double n = start;
    double steps = 0d;
    while (n > 1d) {
        if (n % 2d == 0d) {
            n = n / 2d;
        } else {
            n = 3d * n + 1d;
        }
        steps = steps + 1d;
    }
    return steps;
}

static double main() {
    double c27 = collatzSteps(27d);
    double sumOdd = 0d;
    for (double i = 0d; i < 20d; i = i + 1d) {
        if (i % 2d == 0d) {
            continue;
        }
        if (i > 15d) {
            break;
        }
        sumOdd = sumOdd + i;
    }
    console.log(c27);
    console.log(sumOdd);
    return c27 + sumOdd;
}
}
