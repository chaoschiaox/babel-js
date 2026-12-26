namespace BabelJsProgram;
static partial class Program {
// Expect CS1503: a class with the right members but no `implements` is not the interface. TypeScript compares shapes and accepts it.
interface Named { string label(); }
class Item { public virtual string label() { return "item"; } }
static string show(Named n) { return n.label(); }
static double main() { console.log(show(new Item())); return 0d; }
}
