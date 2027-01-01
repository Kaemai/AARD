// Direct check of the original matrices. No normalization or rank recursion.
// Compile with a C++17 compiler and no additional libraries.
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <utility>

using Count = std::int64_t;
using Tape = std::array<int, 12>;

Count power(Count a, int n) {
    Count result = 1;
    while (n-- > 0) result *= a;
    return result;
}

struct Field {
    int q;
    int mul[5][5]{}, sub[5][5]{}, inv[5]{};

    // The extension field uses the basis (1, x) with x²+x+1=0.
    int product(int a, int b) const {
        if (q != 4) return a * b % q;
        int z = ((b & 1) ? a : 0) ^ ((b & 2) ? a << 1 : 0);
        return (z & 4) ? z ^ 7 : z;
    }

    explicit Field(int size) : q(size) {
        if (q < 2 || q > 5) throw std::invalid_argument("Expected 2, 3, 4 or 5");
        for (int i = 0; i < q; ++i) {
            for (int j = 0; j < q; ++j) {
                sub[i][j] = q == 4 ? (i ^ j) : (i + q - j) % q;
                mul[i][j] = product(i, j);
                if (mul[i][j] == 1) inv[i] = j;
            }
            if (i && !inv[i]) throw std::logic_error("Missing inverse");
        }
    }

    int roots() const {
        int count = 0;
        for (int i = 0; i < q; ++i)
            if (sub[0][mul[i][i]] == 1) ++count;
        return count;
    }

    bool full(int width, int free, const Tape& tape) const {
        int matrix[6][6]{};
        for (int i = 0; i < width; ++i) {
            const int index = free + 4 * (i / 2) + i % 2;
            for (int j = 0; j < width; ++j)
                if (index >= j) matrix[i][j] = tape[index - j];
        }
        for (int j = 0; j < width; ++j) {
            int r = j;
            while (r < width && !matrix[r][j]) ++r;
            if (r == width) return false;
            if (r != j) std::swap(matrix[r], matrix[j]);
            const int scale = inv[matrix[j][j]];
            for (int i = j + 1; i < width; ++i) {
                const int b = mul[scale][matrix[i][j]];
                if (!b) continue;
                for (int h = j + 1; h < width; ++h)
                    matrix[i][h] = sub[matrix[i][h]][mul[b][matrix[j][h]]];
            }
        }
        return true;
    }
};

int main() {
    std::cout << "q roots five six_one tapes10 six_two tapes11\n";
    for (const Count q : {2, 3, 4, 5}) {
        Field field(static_cast<int>(q));
        Count five = 0, six = 0, one = 0;
        Tape tape{1};
        const Count total = power(q, 10);
        for (Count z = 0; z < total; ++z) {
            Count k = z;
            for (int j = 1; j <= 10; ++j) {
                tape[j] = static_cast<int>(k % q);
                k /= q;
            }
            five += field.full(5, 2, tape);
            one += field.full(6, 1, tape);
            for (tape[11] = 0; tape[11] < q; ++tape[11])
                six += field.full(6, 2, tape);
        }
        const Count expected5 = total - power(q, 9) - power(q, 8)
                                 + 3 * power(q, 6) - 2 * power(q, 5);
        const Count extra = (q % 2 == 0)
            ? 2 * power(q, 3) * power(q - 1, 2)
            : (q - 1) * ((q - 1) * (q - 2) + field.roots()) * q * q;
        const Count expected6 = q * q * (power(q, 9) - power(q, 8) - power(q, 7)
                                          + 2 * power(q, 5) - power(q, 3) + extra);
        if (five != expected5 || one != expected5 || six != expected6)
            throw std::logic_error("The direct count differs from the formula");
        std::cout << q << " " << field.roots() << " " << five << " " << one << " "
                  << total << " " << six << " " << total * q << std::endl;
    }
}
