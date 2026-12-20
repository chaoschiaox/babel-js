// Example 1: Simple arithmetic
// This demonstrates constant folding optimization

function calculateSum() {
    let x = 2 + 3;        // Will be folded to 5
    let y = 4 + 5;        // Will be folded to 9
    let z = x + y;        // Result: 14
    return z;
}

// Expected output: 14
