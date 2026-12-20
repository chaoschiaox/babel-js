// Sample 01: Constant folding, ternary branching, and IEEE-754 -0.0 preservation
function main(): number {
    let a: number = (2 + 3) * (4 + 6);
    let b: number = a === 50 ? 100 - 15 : 0;
    let negZero: number = -0.0;
    let keepNegZero: number = negZero + -0.0;
    let becomesPosZero: number = negZero + 0.0;
    let checkNegInf: boolean = (1 / keepNegZero) === (-1 / 0);
    let checkPosInf: boolean = (1 / becomesPosZero) === (1 / 0);
    console.log(a);
    console.log(b);
    console.log(checkNegInf);
    console.log(checkPosInf);
    return a + b + (checkNegInf && checkPosInf ? 7 : 0);
}
