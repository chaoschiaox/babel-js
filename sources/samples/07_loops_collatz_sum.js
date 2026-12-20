// Sample 07: Structured while + for loops with continue (preserving step) and break
function collatzSteps(start: number): number {
    let n: number = start;
    let steps: number = 0;
    while (n > 1) {
        if (n % 2 === 0) {
            n = n / 2;
        } else {
            n = 3 * n + 1;
        }
        steps = steps + 1;
    }
    return steps;
}

function main(): number {
    let c27: number = collatzSteps(27);
    let sumOdd: number = 0;
    for (let i: number = 0; i < 20; i = i + 1) {
        if (i % 2 === 0) {
            continue;
        }
        if (i > 15) {
            break;
        }
        sumOdd = sumOdd + i;
    }
    console.log(c27);
    console.log(sumOdd);
    return c27 + sumOdd;
}
