namespace BabelJsProgram;
using JsFn_x = System.Func<double, double>;
static partial class Program {
/* file header
   spanning two lines */
static Func<double> /* fn name next */ makeCounter(double /* first */ start, double step) { // trailing 1
	double /* cell */ count = start; /* after stmt */
	return double () => {

		count = count /* lhs */ + /* rhs */ step;   
		return count;
	};
}

/// doc-style comment
static JsFn_x makeAdder(double offset) {
    return double (double x) => x + offset;
}

static double main() {
    Func<double> c1 = makeCounter(10d, 3d);
    Func<double> c2 = makeCounter( 100d , 10d );
    JsFn_x add7 = makeAdder(7d);
    double v1 = c1();
    double v2 = c1();
    double v3 = c2();
    double v4 = add7(v2);
    console.log(v1);
    console.log(v2);
    console.log(v3);
    console.log(v4);
    return v1 + v2 + v3 + v4;
} // end of main
// last line without a newline
}