namespace BabelJsProgram;
static partial class Program {
// Expect CS0173: `var` gives no target type, so a conditional over a number and `undefined` has no type. Such a binding must be annotated.
static double main() {
    bool c = true;
    var x = c ? 1d : undefined;
    return 0d;
}
}
