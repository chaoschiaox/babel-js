namespace BabelJsProgram;
static partial class Program {
// Builds: U+0085 ends a C# line comment but not a JavaScript one, so the text after it is compiled. Prints 5.
static double main() {
    double nel = 0d; // comment nel = 5d;
    console.log(nel);
    return 0d;
}
}
