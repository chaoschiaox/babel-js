namespace BabelJsProgram;
static partial class Program {
// Builds (warning CS0108): an interface that repeats a member it inherits hides it; one method implements both. Prints item, twice.
interface Named { string label(); }
interface Tagged : Named { string label(); }
class Item : object, Tagged { public virtual string label() { return "item"; } }
static double main() {
    Tagged t = new Item();
    Named n = t;
    console.log(t.label());
    console.log(n.label());
    return 0d;
}
}
