namespace BabelJsProgram;
static partial class Program {
// Sample 05: Heap arrays, push, in-place bubble sort, and binary search
static double binarySearch(JsArr<double> arr, double target) {
    double lo = 0d;
    double hi = arr.length() - 1d;
    while (lo <= hi) {
        double mid = (Js.I((lo + hi)) >> 1d);
        double v = arr[mid];
        if (v == target) {
            return mid;
        }
        if (v < target) {
            lo = mid + 1d;
        } else {
            hi = mid - 1d;
        }
    }
    return -1d;
}

static double main() {
    JsArr<double> data = new JsArr<double> {42d, 7d, 19d, 3d, 88d, 15d};
    data.push(25d);
    double n = data.length();
    for (double i = 0d; i < n; i = i + 1d) {
        for (double j = 0d; j + 1d < n - i; j = j + 1d) {
            if (data[j] > data[j + 1d]) {
                double tmp = data[j];
                data[j] = data[j + 1d];
                data[j + 1d] = tmp;
            }
        }
    }
    double idx19 = binarySearch(data, 19d);
    double idx25 = binarySearch(data, 25d);
    double idxMissing = binarySearch(data, 100d);
    console.log(data[0d]);
    console.log(data[n - 1d]);
    console.log(idx19);
    console.log(idx25);
    console.log(idxMissing);
    return data[0d] + data[n - 1d] + idx19 * 10d + idx25 * 100d + idxMissing;
}
}
