namespace BabelJsProgram;
static partial class Program {
// Builds: a static field written through a derived class is the base class's one field. Prints 5.
// In JavaScript `B.n = 5` creates an own property of `B` and `A.n` stays 0 (ECMA-262 OrdinarySet; not run here).
class A { public static double n = 0d; }
class B : A { }
static double main() {
    B.n = 5d;
    console.log(A.n);
    return 0d;
}
}
