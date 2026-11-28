// Diagnostic for the 18-factor case of Erdos #396, over the fixed range 18..10,000,000.
// Find the least failing prime of each n and the largest such least prime in the range.
// clang++ -std=c++17 -O3 erdos396_18factor_cutoff.cpp -o cutoff && ./cutoff
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>

using UInt = std::uint64_t;
constexpr UInt width = 18;
constexpr UInt last = 10000000;

std::vector<unsigned> trial_primes() {
    // Enough primes to factor any integer <= last by trial division. Including
    // primes up to 97 also makes the fast first screen available.
    std::vector<unsigned> primes;
    for (unsigned p = 2; UInt(p)*p <= last; ++p) {
        bool is_prime = true;
        for (unsigned q : primes) {
            if (UInt(q)*q > p) break;
            if (p % q == 0) { is_prime = false; break; }
        }
        if (is_prime) primes.push_back(p);
    }
    return primes;
}

int ones(UInt value) {
    int count = 0;
    while (value) {
        value &= value-1;
        ++count;
    }
    return count;
}

int valuation_margin(UInt n, UInt p) {
    // v_p(central binomial) - v_p(n*(n-1)*...*(n-17)).
    // For p=2, v_2(t!)=t-popcount(t) gives the following exact shortcut.
    if (p == 2) return 2*ones(n) - ones(n-width) - int(width);

    // For p^i=d, the contribution to the binomial valuation is a carry (0 or 1).
    // The contribution to the block product is the count of multiples of d in it.
    int margin = 0;
    for (UInt d = p; d <= 2*n; ) {
        const bool carry = n % d >= (d+1)/2;
        const UInt multiples = n/d - (n-width)/d;
        margin += static_cast<int>(carry) - static_cast<int>(multiples);
        if (d > 2*n/p) break;
        d *= p;
    }
    return margin;
}

UInt least_obstruction(UInt n, const std::vector<unsigned>& primes) {
    constexpr unsigned quick_cutoff = 97;
    for (unsigned p : primes) {
        if (p > quick_cutoff) break;
        if (valuation_margin(n,p) < 0) return p;
    }

    // Only a prime dividing at least one block term could have a negative margin.
    std::vector<UInt> remaining_primes;
    for (UInt j = 0; j < width; ++j) {
        UInt remainder = n-j;
        for (unsigned p : primes) {
            if (UInt(p)*p > remainder) break;
            if (remainder % p != 0) continue;
            if (p > quick_cutoff) remaining_primes.push_back(p);
            do { remainder /= p; } while (remainder % p == 0);
        }
        if (remainder > quick_cutoff) remaining_primes.push_back(remainder);
    }
    std::sort(remaining_primes.begin(), remaining_primes.end());
    remaining_primes.erase(std::unique(remaining_primes.begin(), remaining_primes.end()),
                           remaining_primes.end());
    for (UInt p : remaining_primes) {
        if (valuation_margin(n,p) < 0) return p;
    }
    return 0;
}

int main() {
    const auto primes = trial_primes();
    UInt largest = 0;
    std::vector<UInt> extremizers;
    for (UInt n = width; n <= last; ++n) {
        const UInt p = least_obstruction(n, primes);
        if (p == 0) {
            std::cerr << "full divisibility witness at n=" << n << "\n";
            return 1;
        }
        if (p > largest) {
            largest = p;
            extremizers.clear();
            std::cout << "record n=" << n << " least_obstruction=" << p << "\n";
        }
        if (p == largest) extremizers.push_back(n);
    }
    std::cout << "first=" << width << " last=" << last << " sharp_cutoff=" << largest
              << " extremizers=" << extremizers.size() << "\n";
    for (UInt n : extremizers) {
        std::cout << "n=" << n << " deficit="
                  << -valuation_margin(n,largest) << "\n";
    }
}

// Expected final three lines:
// first=18 last=10000000 sharp_cutoff=38177 extremizers=2
// n=9162491 deficit=1
// n=9162494 deficit=1
