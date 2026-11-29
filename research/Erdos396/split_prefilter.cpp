#include <algorithm>
#include <array>
#include <cstdint>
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
    constexpr Word segment_size = block_width + 2 * padding;
    std::array<Word, segment_size> remainder, obstruction;
    if (lo < 30 || lo >= (Word{1} << 60)) return 0;
    const Word base = lo - padding;
    for (Word k = 0; k < segment_size; ++k) remainder[k] = base + k;
    for (Word p : small_primes) {
        const Word first_offset = (p - base % p) % p;
        for (Word k = first_offset; k < segment_size; k += p) {
            do remainder[k] /= p; while (remainder[k] % p == 0);
        }
    }
    for (Word k = 0; k < segment_size; ++k) {
        const Word product = remainder[k];
        obstruction[k] = product > 3 && n_is_prime(product) ? product : 0;
    }

    std::size_t count = 0;
    for (Word x = lo; x < lo + block_width; ++x) {
        if (x % 2 == 0 || x % 3 == 0) continue;
        const Wide n = (Wide{x} * x + 23) / 24;
        bool rejected = false;
        for (Word s : square_roots) {
            const Word left_prime = obstruction[x - base - s];
            const Word right_prime = obstruction[x - base + s];
            if ((left_prime && !has_carry(n, left_prime)) ||
                (right_prime && !has_carry(n, right_prime))) {
                rejected = true;
                break;
            }
        }
        if (!rejected) output[count++] = x;
    }
    return count;
}
