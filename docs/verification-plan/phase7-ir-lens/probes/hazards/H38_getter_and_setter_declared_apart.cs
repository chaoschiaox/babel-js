namespace BabelJsProgram;
static partial class Program {
// Expect CS0102: C# declares a property once, so a getter and a setter cannot be two declarations.
class Temp {
    public double c = 0d;
    public virtual double f { get { return this.c; } }
    public virtual double g() { return 1d; }
    public virtual double f { set { this.c = @value; } }
}
static double main() { return new Temp().g(); }
}
