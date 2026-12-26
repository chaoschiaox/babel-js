namespace BabelJsProgram;
using JsFn_x = System.Func<double, double>;
static partial class Program {
// Sample 03: First-class closures with mutable captured cells & immutable captures
static Func<double> makeCounter(double start, double step) {
    double count = start;
    return double () => {
        count = count + step;
        return count;
    };
}

static JsFn_x makeAdder(double offset) {
    return double (double x) => x + offset;
}

static double main() {
    Func<double> c1 = makeCounter(10d, 3d);
    Func<double> c2 = makeCounter(100d, 10d);
    JsFn_x add7 = makeAdder(7d);
    double v1 = c1();
    double v2 = c1();
    double v3 = c2();
    double v4 = add7(v2);
    console.log(v1);
    console.log(v2);
    console.log(v3);
    console.log(v4);
    return v1 + v2 + v3 + v4;
}
}
