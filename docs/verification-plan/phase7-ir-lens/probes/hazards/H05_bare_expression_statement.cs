namespace BabelJsProgram;
static partial class Program {
// Expect CS0201: only calls, assignments and `new` may be statements, hence the `Js.Eval(e);` cluster.
static bool both(bool p, bool q) { return p && q; }
static double twice(double x) { return x * 2d; }
static double main() {
    double a = 1d; double b = 2d; double c = 3d; double d = 4d;
    a + b;
    return 0d;
}
}
