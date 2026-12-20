// Example 2: Dead code elimination
// Demonstrates removal of unused variables

function processData() {
    let a = 10 + 20;      // Used - kept
    let unused = 999;     // Unused - eliminated
    let b = 5;            // Used - kept
    let result = a + b;   // Result: 35
    return result;
}

// Expected output: 35
// DCE removes: unused = 999
