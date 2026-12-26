using Meters = double;
using Km = double;
using Origin = BabelJsProgram.Program.Point;
using Pred = System.Func<double, bool>;
using Nums = BabelJs.JsArr<double>;
namespace BabelJsProgram;
using JsFn_x = System.Func<double, bool>;
using JsFn_q = System.Func<BabelJsProgram.Program.Point, double>;
using JsFn_g_x = System.Func<System.Func<double, double>, double>;
using JsFn_m = System.Func<Meters, Meters>;
using JsFn_x__2 = System.Func<double, double>;
static partial class Program {
// Type-alias probe: plain aliases and nested function types (owner decisions Q27 and Q28)
interface JsT_Meters : JsAlias<double> { };
interface JsT_Km /* kilometres */ : JsAlias<Meters> { }; // an alias of an alias
public sealed class Point : JsRec { public double x; public double y; };
interface JsT_Origin : JsAlias<Point> { };
interface JsT_Pred : JsAlias<JsFn_x> { };
interface JsT_Nums : JsAlias<JsArr<double>> { };

static Meters twice(Meters m) {
    return m * 2d;
}

static double count(Nums xs, Pred keep) {
    double n = 0d;
    for (double i = 0d; i < xs.length(); i = i + 1d) {
        if (keep(xs[i])) {
            n = n + 1d;
        }
    }
    return n;
}

static double applyTo(Point p, JsFn_q f) {
    return f(p);
}

static double compose(JsFn_g_x f) {
    return f(double (double x) => x + 1d); // a function type inside a function type
}

static JsFn_m scale(Km k) {
    return Meters (Meters m) => m * k;
}

static double main() {
    Meters d = 21d;
    console.log(twice(d));
    Nums xs = new JsArr<double> {3d, -1d, 4d, -1d, 5d};
    Pred positive = bool (double x) => x > 0d;
    console.log(count(xs, positive));
    Origin o = new Point { x = 3d, y = 4d };
    console.log(applyTo(o, double (Point q) => q.x * q.y));
    console.log(compose(double (JsFn_x__2 g) => g(41d)));
    JsFn_m toKm = scale(1000d);
    console.log(toKm(2d));
    return 0d;
}
}
