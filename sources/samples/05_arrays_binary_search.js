// Sample 05: Heap arrays, push, in-place bubble sort, and binary search
function binarySearch(arr: Array<number>, target: number): number {
    let lo: number = 0;
    let hi: number = arr.length - 1;
    while (lo <= hi) {
        let mid: number = ((lo + hi) >> 1);
        let v: number = arr[mid];
        if (v === target) {
            return mid;
        }
        if (v < target) {
            lo = mid + 1;
        } else {
            hi = mid - 1;
        }
    }
    return -1;
}

function main(): number {
    let data: Array<number> = [42, 7, 19, 3, 88, 15];
    data.push(25);
    let n: number = data.length;
    for (let i: number = 0; i < n; i = i + 1) {
        for (let j: number = 0; j + 1 < n - i; j = j + 1) {
            if (data[j] > data[j + 1]) {
                let tmp: number = data[j];
                data[j] = data[j + 1];
                data[j + 1] = tmp;
            }
        }
    }
    let idx19: number = binarySearch(data, 19);
    let idx25: number = binarySearch(data, 25);
    let idxMissing: number = binarySearch(data, 100);
    console.log(data[0]);
    console.log(data[n - 1]);
    console.log(idx19);
    console.log(idx25);
    console.log(idxMissing);
    return data[0] + data[n - 1] + idx19 * 10 + idx25 * 100 + idxMissing;
}
