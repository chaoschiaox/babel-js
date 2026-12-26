namespace BabelJsProgram;
static partial class Program {
// Must not build: a private member is neither virtual nor abstract, so the lens writes no `virtual` on a `#name` method
// and refuses `abstract` in front of one, as TypeScript does.
public abstract class Shape { private abstract double Z23area(); }
static double main() {
    return 0d;
}
}
