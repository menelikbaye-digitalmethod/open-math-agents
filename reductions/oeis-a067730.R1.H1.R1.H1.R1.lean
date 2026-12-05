import OMAReductions.R_oeis_a067730_R1_H1_R1

-- Reduction oeis-a067730.R1.H1.R1.H1.R1 of step oeis-a067730.R1.H1.R1.H1
-- Credit: @loopstudioapp

/-!
# A067730, square regime: the two Pell equations

The step concerns even `n = 2^k m > 470` with `m` an odd square and one of `n - 1`, `n + 1`
a square. Proved below, with no hypothesis:

* if `k` is even then `n` itself is a square, and a square above `1` has no square neighbour,
  so this case is empty;
* if `k = 2 j + 1` then `n = 2 y^2` with `y = 2^j w` (where `m = w^2`), and `2 n = 4 y^2`.

So the step is exactly the conjecture on the two Pell families `n = 2 y^2`:

* `H1`: `n + 1 = s^2`, that is `s^2 - 2 y^2 = 1`;
* `H2`: `n - 1 = s^2`, that is `s^2 - 2 y^2 = -1`.
-/

namespace OMA.R_oeis_a067730_R1_H1_R1_H1_R1

open ArithmeticFunction

/-- The step on the Pell family `s^2 = 2 y^2 + 1` (here `n = 2 y^2`, `n + 1 = s^2`). -/
def H1 : Prop := ∀ y s : ℕ, 470 < 2 * y ^ 2 → 4 ≤ (2 * y ^ 2 - 1).primeFactors.card →
    s ^ 2 = 2 * y ^ 2 + 1 →
    sigma 1 (2 * y ^ 2 - 1) + sigma 1 (s ^ 2) ≠ sigma 1 (4 * y ^ 2)

/-- The step on the Pell family `s^2 + 1 = 2 y^2` (here `n = 2 y^2`, `n - 1 = s^2`). -/
def H2 : Prop := ∀ y s : ℕ, 470 < 2 * y ^ 2 → 4 ≤ (s ^ 2).primeFactors.card →
    s ^ 2 + 1 = 2 * y ^ 2 →
    sigma 1 (s ^ 2) + sigma 1 (2 * y ^ 2 + 1) ≠ sigma 1 (4 * y ^ 2)

/-- A square larger than one has no square neighbour. -/
lemma no_square_neighbour (u t : ℕ) (hu : 2 ≤ u) :
    t * t ≠ u * u - 1 ∧ t * t ≠ u * u + 1 := by
  constructor
  · intro h
    have h1 : 1 ≤ u * u := by nlinarith
    have h2 : t * t + 1 = u * u := by omega
    rcases Nat.lt_or_ge t u with htu | htu
    · have : t + 1 ≤ u := htu
      nlinarith
    · nlinarith
  · intro h
    rcases Nat.lt_or_ge u t with htu | htu
    · have : u + 1 ≤ t := htu
      nlinarith
    · nlinarith

theorem main : H1 → H2 → OMA.R_oeis_a067730_R1_H1_R1.H1 := by
  intro h1 h2 n k m hn _ hω _ hnm hsq hnb
  obtain ⟨w, hw⟩ := hsq
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
  · -- `k = j + j`: `n` is the square of `u = 2^j w`, impossible
    exfalso
    have hu : n = (2 ^ j * w) * (2 ^ j * w) := by
      rw [hnm, hj, hw, pow_add]; ring
    have hu2 : 2 ≤ 2 ^ j * w := by
      by_contra hlt
      push_neg at hlt
      have : (2 ^ j * w) * (2 ^ j * w) ≤ 1 * 1 := Nat.mul_le_mul (by omega) (by omega)
      omega
    rcases hnb with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact (no_square_neighbour (2 ^ j * w) t hu2).1 (by rw [← ht, hu])
    · exact (no_square_neighbour (2 ^ j * w) t hu2).2 (by rw [← ht, hu])
  · -- `k = 2 j + 1`: `n = 2 y^2` with `y = 2^j w`
    set y := 2 ^ j * w with hy
    have hn2 : n = 2 * y ^ 2 := by
      rw [hnm, hj, hw, hy]; ring
    have h2n : 2 * n = 4 * y ^ 2 := by rw [hn2]; ring
    rw [h2n]
    rcases hnb with ⟨s, hs⟩ | ⟨s, hs⟩
    · -- `n - 1 = s^2`
      have hs2 : s ^ 2 + 1 = 2 * y ^ 2 := by rw [sq, ← hs, ← hn2]; omega
      have hp : n + 1 = 2 * y ^ 2 + 1 := by rw [hn2]
      rw [hs, ← sq, hp]
      refine h2 y s (by rw [← hn2]; exact hn) ?_ hs2
      rw [sq, ← hs]; exact hω
    · -- `n + 1 = s^2`
      have hs2 : s ^ 2 = 2 * y ^ 2 + 1 := by rw [sq, ← hs, hn2]
      have hm1 : n - 1 = 2 * y ^ 2 - 1 := by rw [hn2]
      rw [hs, ← sq, hm1]
      refine h1 y s (by rw [← hn2]; exact hn) ?_ hs2
      rw [← hm1]; exact hω

end OMA.R_oeis_a067730_R1_H1_R1_H1_R1
