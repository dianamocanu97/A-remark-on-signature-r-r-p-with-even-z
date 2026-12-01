"""Compare the independent sieve/gcd output with the pinned list and direct ranks."""
import ast
import csv
import sys
from pathlib import Path

rows_path = Path(sys.argv[1])
list_path = Path(__file__).resolve().parents[1] / "complete_set_r.txt"
published = ast.literal_eval("[" + list_path.read_text().split("[", 1)[1])
with rows_path.open(newline="") as source:
    degrees = {int(row["prime"]): int(row["degree_gcd"])
               for row in csv.DictReader(source, delimiter="\t")}
accepted = [r for r, degree in degrees.items() if degree == 0]
assert accepted == published and len(accepted) == len(set(accepted)) == 3160
assert len(degrees) == 3602
expected_prefixes = {149: 15, 500: 30, 1000: 51, 2000: 98, 5000: 215,
                     10000: 412, 20000: 736, 30000: 1066, 50000: 1682, 100000: 3160}
for bound, expected_count in expected_prefixes.items():
    assert sum(r <= bound for r in accepted) == expected_count

def direct_rank(r, positive_bits):
    n = (r - 1) // 2
    pivots = {}
    for a in range(1, n + 1):
        row = 0
        for b in range(1, n + 1):
            if positive_bits:
                sign = a * b % r <= n
            else:
                sign = a == 1 or a * b % r > n
            row |= int(sign) << (b - 1)
        while row:
            column = row.bit_length() - 1
            if column not in pivots:
                pivots[column] = row
                break
            row ^= pivots[column]
    return len(pivots)

small = [r for r in degrees if r <= 500]
for r in small:
    assert direct_rank(r, False) == (r - 1) // 2 - degrees[r]
magma_range = [r for r in degrees if r <= 1000]
for r in magma_range:
    assert direct_rank(r, True) == (r - 1) // 2 - degrees[r]
print(f"Published entries matched in order: {len(accepted)}; first {accepted[0]}, last {accepted[-1]}.")
print(f"Standard circular generators through 500: {len(small)} ranks agreed.")
print(f"Companion script's alternate matrix through 1000: {len(magma_range)} ranks agreed.")
