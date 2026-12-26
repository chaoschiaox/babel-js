namespace BabelJsProgram;
static partial class Program {
// Sample 04: Recursion (Fibonacci & Euclid GCD) + small-helper inlining
static double square(double x) {
    return x * x;
}

static double fib(double n) {
    if (n <= 1d) {
        return n;
    }
    return fib(n - 1d) + fib(n - 2d);
}

static double gcd(double a, double b) {
    if (b == 0d) {
        return a;
    }
    return gcd(b, a % b);
}

static double main() {
    double f10 = fib(10d);
    double g = gcd(1071d, 462d);
    double sq = square(6d);
    console.log(f10);
    console.log(g);
    console.log(sq);
    return f10 + g + sq;
}
}
