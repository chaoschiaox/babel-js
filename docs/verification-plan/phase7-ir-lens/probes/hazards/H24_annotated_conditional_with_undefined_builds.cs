namespace BabelJsProgram;
static partial class Program {
// Builds: with an annotated binding the conditional is target-typed and both branches convert. Prints true, then 1.
static double main() {
    bool c = true;
    JsOptU<double> x = c ? 1d : undefined;
    JsOptU<double> y = c ? undefined : 1d;
    console.log(y == undefined);
    if (x != undefined) { console.log(x.Value); }
    return 0d;
}
}
