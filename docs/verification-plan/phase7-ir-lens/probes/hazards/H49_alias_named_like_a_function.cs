using Size = double;
namespace BabelJsProgram;
static partial class Program {
// Builds: a method does not hide a using alias of the same name in a type position, because type lookup considers types only.
// JavaScript keeps types and values apart in the same way, so `type Size = number;` next to `function Size()` needs no rule.
interface JsT_Size : JsAlias<double> { };
static Size Size(Size a) { return a + 1d; }
static double main() {
    Size s = Size(41d);
    console.log(s);
    return 0d;
}
}
