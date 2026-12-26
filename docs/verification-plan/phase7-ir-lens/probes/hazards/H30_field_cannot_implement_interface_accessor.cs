namespace BabelJsProgram;
static partial class Program {
// Expect CS0535: a field does not implement an interface property, so an accessor signature needs an accessor.
interface Named { string label { get; } }
class Item : object, Named { public string label = "item"; }
static double main() { Named n = new Item(); console.log(n.label); return 0d; }
}
