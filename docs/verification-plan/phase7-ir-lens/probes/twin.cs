namespace BabelJsProgram;
using JsFn_x = System.Func<double, double>;
static partial class Program {
// Twin probe: forms outside the eight samples that the current frontend already accepts
static double twice(double x) {
    return x * 2d;
}
static void lits() {
    double d1 = 1e3d;
    double d2 = 1.5d;
    double d3 = -0.0d;
    double d4 = 12345678901234567890d;
    double d5 = Js.Num("1e999");
    double d6 = 0.1d + 0.2d;
    console.log(d1);
    console.log(d2);
    console.log(1d / d3);
    console.log(d4);
    console.log(d5);
    console.log(d6);
    console.log(5d / 0d);
    console.log(7d % -3d);
    console.log(-7d % 3d);
    console.log(NaN == NaN);
    console.log(-Infinity);
}
static void strs() {
    string s = Js.Str(@"'it\'s'") + Js.Str(@"""\x41\u{42}\u0043""");
    console.log(s);
    console.log(s.length());
    console.log("q\"\\\u0041");
    console.log("a\tb\"c\\d\u0041".length());
    console.log("\0\b\f\v\'\r\n".length());
}
static double loopCapture() {
    JsArr<Func<double>> fs = new JsArr<Func<double>> {};
    for (double JsIt_i = 0d; JsIt_i < 3d; JsIt_i = JsIt_i + 1d) { double i = JsIt_i; try {
        fs.push(double () => i);
    } finally { JsIt_i = i; } }
    return fs[0d]() + fs[1d]() * 10d + fs[2d]() * 100d;
}
static double misc() {
    double r = Js.Fn(double (double x) => x * 2d)(21d);
    double k = Js.Const(5d);
    var q = new JsArr<double> {1d, 2d};
    var g = Js.Const(double (double x) => x + 1d);
    JsFn_x f = twice;
    Js.Eval(k + 1d);
    return r + k + q[1d] + g(1d) + f(4d);
}
static double ops() {
    bool t = !(1d < 2d);
    double u = ~Js.I(5d);
    double w = -(u + 1d);
    console.log(t);
    console.log(!t);
    console.log(t || u != w);
    console.log(u >= w);
    return u + w + ~Js.I(~Js.I(7.9d));
}
static double main() {
    lits();
    strs();
    console.log(loopCapture());
    console.log(misc());
    console.log(ops());
    return 0d;
}
}
