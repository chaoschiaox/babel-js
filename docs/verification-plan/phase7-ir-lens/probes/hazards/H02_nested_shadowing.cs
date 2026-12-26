namespace BabelJsProgram;
static partial class Program {
// Expect CS0136: JavaScript allows an inner block to shadow an outer local, C# does not.
static bool both(bool p, bool q) { return p && q; }
static double twice(double x) { return x * 2d; }
static double main() {
    double a = 1d; double b = 2d; double c = 3d; double d = 4d;
    { double y = 1d; { double y = 2d; console.log(y); } console.log(y); }
    return 0d;
}
}
