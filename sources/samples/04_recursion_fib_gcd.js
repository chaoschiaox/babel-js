// Sample 04: Recursion (Fibonacci & Euclid GCD) + small-helper inlining
function square(x: number): number {
    return x * x;
}

function fib(n: number): number {
    if (n <= 1) {
        return n;
    }
    return fib(n - 1) + fib(n - 2);
}

function gcd(a: number, b: number): number {
    if (b === 0) {
        return a;
    }
    return gcd(b, a % b);
}

function main(): number {
    let f10: number = fib(10);
    let g: number = gcd(1071, 462);
    let sq: number = square(6);
    console.log(f10);
    console.log(g);
    console.log(sq);
    return f10 + g + sq;
}
