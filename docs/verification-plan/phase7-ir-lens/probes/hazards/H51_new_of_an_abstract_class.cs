namespace BabelJsProgram;
static partial class Program {
// Must not build: an abstract class has no instances of its own.
public abstract class Shape { public abstract double area(); }
static double main() {
    Shape s = new Shape();
    return 0d;
}
}
