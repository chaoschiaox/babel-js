namespace BabelJsProgram;
static partial class Program {
// Builds: parenthesized or plain comparison arguments are unambiguous. Prints false, false.
static bool both(bool p, bool q) { return p && q; }
static double twice(double x) { return x * 2d; }
static double main() {
    double a = 1d; double b = 2d; double c = 3d; double d = 4d;
    console.log(both(a < b, (c > (d))));  console.log(both(a < b, c > d));
    return 0d;
}
}
