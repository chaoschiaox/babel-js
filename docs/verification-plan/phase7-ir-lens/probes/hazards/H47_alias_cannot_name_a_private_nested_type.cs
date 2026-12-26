namespace BabelJsProgram;
using JsFn_p = System.Func<BabelJsProgram.Program.Point, double>;
static partial class Program {
// Must not build: a using alias cannot name a nested type that is private, which is what a nested type is by default.
// The lens therefore writes `public` in front of every record, class and interface declaration.
sealed class Point : JsRec { public double x; public double y; };
static double norm1(Point p) { return p.x + p.y; }
static double main() {
    JsFn_p f = norm1;
    console.log(f(new Point { x = 1d, y = 2d }));
    return 0d;
}
}
