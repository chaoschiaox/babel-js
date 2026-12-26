namespace BabelJsProgram;
static partial class Program {
// Must not build: a class that is not abstract implements every abstract member it inherits.
public abstract class Shape { public abstract double area(); }
public class Dot : Shape { }
static double main() {
    return 0d;
}
}
