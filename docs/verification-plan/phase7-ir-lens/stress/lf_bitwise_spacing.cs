namespace BabelJsProgram;
static partial class Program {
static double rotl32(double x, double r) {
    return Js.I((Js.I(x)<<r)) | (Js.I(x)  >>>  (32d - r));
}
static double main() {
    double a = Js.I((rotl32(1d, 31d))) /* bits */ | 0d;
    double b = Js.I(a)
        ^ 255d;
    JsArr<double> xs = new JsArr<double> { 1d ,2d,  3d };
    xs.push( a );
    console.log(a);
    console.log(b);
    console.log(xs.length());
    return Js.I(b) >>> /* shift */ 0d;
}
}
