using JsFn_x = System.Func<double, double>;
using JsFn_f = System.Func<JsFn_x, double>;
namespace BabelJsProgram;
static partial class Program {
// Expect CS0246: a using alias cannot name another using alias of the same scope. The lens therefore spells a nested
// function type out in the alias target, and puts `type` aliases in front of the namespace line (owner decisions Q27, Q28).
static double apply(JsFn_f g, JsFn_x h) { return g(h); }
static double main() {
    console.log(apply(double (JsFn_x k) => k(1d), double (double x) => x + 1d));
    return 0d;
}
}
