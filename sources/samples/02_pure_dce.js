// Sample 02: Pure backward-liveness Dead Code Elimination & variable shadowing
function main(): number {
    let liveSeed: number = 12 + 8;
    let dead1: number = 999 * 999;
    let dead2: number = dead1 + 12345;
    let acc: number = liveSeed * 2;
    if (acc > 10) {
        let innerDead: number = 777;
        let innerLive: number = acc + 5;
        acc = innerLive;
    } else {
        acc = 0;
    }
    console.log(acc);
    return acc;
}
