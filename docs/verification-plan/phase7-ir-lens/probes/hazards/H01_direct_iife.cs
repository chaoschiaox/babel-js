namespace BabelJsProgram;
static partial class Program {
// Expect CS0149: a parenthesized lambda cannot be invoked directly, so `(lambda)(args)` needs the `Js.Fn(lambda)(args)` cluster.
static bool both(bool p, bool q) { return p && q; }
static double twice(double x) { return x * 2d; }
static double main() {
    double a = 1d; double b = 2d; double c = 3d; double d = 4d;
    double r = (double (double x) => x * 2d)(21d); console.log(r);
    return 0d;
}
}
