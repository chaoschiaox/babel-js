namespace BabelJsProgram;
static partial class Program {
// Sample 02: Pure backward-liveness Dead Code Elimination & variable shadowing
static double main() {
    double liveSeed = 12d + 8d;
    double dead1 = 999d * 999d;
    double dead2 = dead1 + 12345d;
    double acc = liveSeed * 2d;
    if (acc > 10d) {
        double innerDead = 777d;
        double innerLive = acc + 5d;
        acc = innerLive;
    } else {
        acc = 0d;
    }
    console.log(acc);
    return acc;
}
}
