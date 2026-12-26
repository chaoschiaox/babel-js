namespace BabelJsProgram;
static partial class Program {
// Builds: C# runs the derived field initializers before the base constructor body. Prints 7.
// In JavaScript the derived field is not yet defined at that point and the call reads undefined (not run here).
class Base { public double seen = 0d; public Base() { this.seen = this.peek(); } public virtual double peek() { return 0d; } }
class Derived : Base { public double extra = 7d; public override double peek() { return this.extra; } }
static double main() {
    Derived d = new Derived();
    console.log(d.seen);
    return 0d;
}
}
