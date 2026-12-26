using Maybe = BabelJs.JsOptU<double>;
namespace BabelJsProgram;
static partial class Program {
// Must not build: `Maybe | null` would be an optional of an optional in C#, while JavaScript flattens the union to
// `number | null | undefined`. The lens refuses a marked type whose base is itself marked, directly or through an alias.
interface JsT_Maybe : JsAlias<JsOptU<double>> { };
static double main() {
    JsOptN<Maybe> x = undefined;
    return 0d;
}
}
