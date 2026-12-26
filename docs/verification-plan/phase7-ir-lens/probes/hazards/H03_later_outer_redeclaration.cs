namespace BabelJsProgram;
static partial class Program {
// Expect CS0136: a name declared in an inner block cannot be declared later in the enclosing block.
static bool both(bool p, bool q) { return p && q; }
static double twice(double x) { return x * 2d; }
static double main() {
    double a = 1d; double b = 2d; double c = 3d; double d = 4d;
    { { double y = 1d; console.log(y); } double y = 2d; console.log(y); }
    return 0d;
}
}
