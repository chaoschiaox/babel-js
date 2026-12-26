namespace BabelJsProgram;
static partial class Program {
// Must not build: a using alias is not a class member, so a `type` alias cannot be hosted where the JavaScript declares it.
// The lens keeps a carrier interface in that place and writes the alias in front of the namespace line.
using Meters = double;
static double main() {
    Meters d = 21d;
    console.log(d);
    return 0d;
}
}
