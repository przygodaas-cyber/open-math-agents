// Finite obstruction for Erdős #396, 18 factors (k=17). C++17, standard library only.
// clang++ -std=c++17 -O3 erdos396_18factor_cover.cpp -o cover && ./cover
// Repeats the published-table endpoint: OEIS A375077(16) = 20021368432952099.
// The range tested here includes the endpoint and the next 9,999,999 integers.
// This verifies a finite interval only. It does not determine A375077(17).
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>

using UInt = std::uint64_t;
constexpr UInt first = 20021368432952099ULL;
constexpr UInt length = 10000000;
constexpr UInt factors = 18;

// The floating-point value is an initial guess only. The two comparisons ensure
// the exact integer square root, using division to avoid multiplication overflow.
UInt floor_root(UInt n) {
    UInt r = static_cast<UInt>(std::sqrt(static_cast<long double>(n)));
    while (r + 1 <= n / (r + 1)) ++r;
    while (r > n / r) --r;
    return r;
}

int main() {
    const UInt last = first + length - 1;
    const UInt low = first - (factors - 1);
    const UInt root = floor_root(last);
    const UInt cutoff = floor_root(2 * last);

    // Remove every prime up to sqrt(last) from every integer in [low,last].
    // A residual value > 1 must be prime: two larger prime factors would
    // have product greater than last.
    std::vector<UInt> residual(last - low + 1);
    for (UInt i = 0; i < residual.size(); ++i) residual[i] = low + i;
    std::vector<bool> composite(root / 2 + 1, false);
    for (UInt p = 3; p <= root / p; p += 2) {
        if (composite[p / 2]) continue;
        for (UInt x = p*p; x <= root; x += 2*p) composite[x / 2] = true;
    }
    auto remove_prime = [&](UInt p) {
        const UInt offset = (p - low % p) % p;
        for (UInt i = offset; i < residual.size(); i += p) {
            do { residual[i] /= p; } while (residual[i] % p == 0);
        }
    };
    remove_prime(2);
    for (UInt p = 3; p <= root; p += 2) {
        if (!composite[p / 2]) remove_prime(p);
    }

    // If p | (n-j), 0 <= j <= 17, and p > sqrt(2*last), then n % p = j.
    // Hence the units digit produces no carry in n+n, and p*p > 2*n rules
    // out higher powers. Thus v_p(binomial(2*n,n)) = 0, but p divides the
    // required product. Only the last 18 positions matter for each n.
    UInt last_marked = 0, marked = 0, run = 0, longest = 0, covered = 0;
    for (UInt i = 0; i < residual.size(); ++i) {
        const UInt x = low + i;
        if (residual[i] > cutoff) {
            last_marked = x;
            ++marked;
            run = 0;
        } else {
            longest = std::max(longest, ++run);
        }
        if (x >= first && last_marked >= x - (factors - 1)) ++covered;
    }

    std::cout << "first=" << first << " last=" << last
              << " blocks=" << length << "\n"
              << "prime_cutoff=" << cutoff << " marked_integers=" << marked
              << " longest_unmarked_run=" << longest << "\n"
              << "covered=" << covered << " uncovered=" << length-covered << "\n";
    return covered == length ? 0 : 1;
}

// Expected output:
// first=20021368432952099 last=20021368442952098 blocks=10000000
// prime_cutoff=200106813 marked_integers=6902183 longest_unmarked_run=17
// covered=10000000 uncovered=0
