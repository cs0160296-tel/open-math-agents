#include <algorithm>
#include <array>
#include <cstdint>
#include <limits>
#include <vector>

// FLINT's deterministic primality test for a native word.
extern "C" int n_is_prime(unsigned long n);

using Word = std::uint64_t;
using Wide = __uint128_t;
constexpr Word trial_bound = 10000;
constexpr Word block_width = 6000;
constexpr Word padding = 19;

bool has_carry(Wide n, Word prime) {
    const Wide twice = 2 * n;
    for (Wide power = prime; power <= twice;) {
        if (2 * (n % power) >= power) return true;
        if (power > twice / prime) break;
        power *= prime;
    }
    return false;
}

std::vector<Word> primes() {
    std::vector<Word> small_primes;
    std::array<bool, trial_bound + 1> composite{};
    for (Word p = 2; p <= trial_bound; ++p) {
        if (composite[p]) continue;
        small_primes.push_back(p);
        for (Word multiple = p * p; multiple <= trial_bound; multiple += p) {
            composite[multiple] = true;
        }
    }

    return small_primes;
}

extern "C" std::size_t candidate_roots(Word lo, Word* output) {
    static const auto small_primes = primes();
    constexpr std::array<Word, 7> square_roots{1, 5, 7, 11, 13, 17, 19};
    // Admissible roots and split offsets have odd square roots, so their
    // sum and difference always belong to the even part of the segment.
    const Word base = (lo & ~Word{1}) - (padding + 1);
    constexpr Word segment_size = block_width / 2 + padding + 2;
    constexpr Word untested = std::numeric_limits<Word>::max();
    std::array<Word, segment_size> remainder, obstruction;
    if (lo < 30 || lo >= (Word{1} << 60)) return 0;
    for (Word k = 0; k < segment_size; ++k) {
        Word value = base + 2*k;
        while (value % 2 == 0) value /= 2;
        remainder[k] = value;
    }
    for (Word p : small_primes) {
        if (p == 2) continue;
        Word first = (p - base % p) % p;
        if (first % 2 != 0) first += p;
        for (Word k = first / 2; k < segment_size; k += p) {
            do remainder[k] /= p; while (remainder[k] % p == 0);
        }
    }
    obstruction.fill(untested);
    const auto rejecting_prime = [&](Word even_value, Wide n) {
        const Word k = (even_value - base) / 2;
        if (obstruction[k] == untested) {
            const Word value = remainder[k];
            obstruction[k] = value > 3 && n_is_prime(value) ? value : 0;
        }
        const Word prime = obstruction[k];
        return prime != 0 && !has_carry(n, prime);
    };

    std::size_t count = 0;
    for (Word x = lo; x < lo + block_width; ++x) {
        if (x % 2 == 0 || x % 3 == 0) continue;
        const Wide n = (Wide{x} * x + 23) / 24;
        bool rejected = false;
        for (Word s : square_roots) {
            if (rejecting_prime(x - s, n) || rejecting_prime(x + s, n)) {
                rejected = true;
                break;
            }
        }
        if (!rejected) output[count++] = x;
    }
    return count;
}
