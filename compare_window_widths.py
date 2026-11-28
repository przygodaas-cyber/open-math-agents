"""Audit the #183882 mask's 12-point windows in Z/1143Z."""
from math import gcd

modulus = 1143
point_count = 12
subgroup = set()
power = 1
while power not in subgroup:
    subgroup.add(power)
    power = (power * 80) % modulus
mask = subgroup | {7 * x % modulus for x in subgroup} | {381, 508, 762}
assert len(mask) == 87
assert all((2 * b - a) % modulus not in mask for a in mask for b in mask if a != b)

# For each unit, invert its stride so all candidate windows are ordinary cyclic intervals.
# A shortest window starts at an occupied position. Test all starts, including wraparound.
unit_minimum = modulus + 1
for stride in range(1, modulus):
    if gcd(stride, modulus) != 1:
        continue
    inverse = pow(stride, -1, modulus)
    points = sorted(x * inverse % modulus for x in mask)
    doubled = points + [x + modulus for x in points]
    width = min(doubled[i + point_count - 1] - x + 1 for i, x in enumerate(points))
    unit_minimum = min(unit_minimum, width)

witness = [i for i in range(36) if (493 + 9 * i) % modulus in mask]
assert unit_minimum == 64
assert witness == [0, 2, 3, 7, 8, 10, 22, 23, 26, 27, 33, 35]
assert all(2*b-a not in witness for a in witness for b in witness if a != b)
print(f"Shortest unit-stride 12-point window: {unit_minimum}.")
print(f"Nonunit stride 9, start 493, 12 occupied positions in length 36: {witness}")
