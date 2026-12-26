using Maybe = BabelJs.JsOptU<double>;
namespace BabelJsProgram;
static partial class Program {
// Builds: an alias of a marked type is that marked type. The test, the narrowed read and the implicit conversions
// from a plain value and from `undefined` all work through the alias.
interface JsT_Maybe : JsAlias<JsOptU<double>> { };
static Maybe first(JsArr<double> xs) {
    if (xs.length() == 0d) {
        return undefined;
    }
    return xs[0d];
}
static double main() {
    Maybe head = first(new JsArr<double> {3d, 4d});
    if (head != undefined) {
        console.log(head.Value);
    }
    Maybe none = first(new JsArr<double> {});
    console.log(none == undefined);
    return 0d;
}
}
