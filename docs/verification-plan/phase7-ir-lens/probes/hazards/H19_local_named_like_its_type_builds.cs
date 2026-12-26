namespace BabelJsProgram;
static partial class Program {
// Builds: a local may carry the name of its own type. Prints 7.
sealed class Point : JsRec { public double x; };
static double main() {
    Point Point = new Point { x = 7d };
    console.log(Point.x);
    return 0d;
}
}
