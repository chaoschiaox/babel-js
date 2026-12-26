using meters = double;
namespace BabelJsProgram;
static partial class Program {
// Builds with warning CS8981, twice: a type name or alias name made of lower-case ASCII letters only "may become reserved
// for the language". The meaning does not change. The dialect pins the language version, so its build file disables the warning.
interface JsT_meters : JsAlias<double> { };
public sealed class point : JsRec { public double x; public double y; };
static double main() {
    meters d = 3d;
    point p = new point { x = d, y = 4d };
    console.log(p.x + p.y);
    return 0d;
}
}
