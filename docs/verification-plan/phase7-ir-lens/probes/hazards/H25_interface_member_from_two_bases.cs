namespace BabelJsProgram;
static partial class Program {
// Expect CS0121: an interface that inherits one member name from two interfaces cannot be called through.
interface Named { string label(); }
interface Tagged { string label(); }
interface Both : Named, Tagged { }
class Item : object, Both { public virtual string label() { return "item"; } }
static double main() {
    Both b = new Item();
    console.log(b.label());
    return 0d;
}
}
