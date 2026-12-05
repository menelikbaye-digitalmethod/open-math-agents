import OMAReductions.R_oeis_a254576_R1_H2_R1

-- Credit: @givanse

/-!
# A254576, step R1.H2.R1.H1: `p - 2` must be coprime to its totient

Target: step `oeis-a254576.R1.H2.R1.H1`: no prime `p` with `p - 2` squarefree and `3 ∣ p - 2` has
`p - 1 = φ(p - 2) * c` with `c ≥ 4`.

Write `k = p - 2`, so `p - 1 = k + 1` and the equation says `φ(k) ∣ k + 1`. Then
`g = gcd(k, φ(k))` divides both `k` and `k + 1`, so `g = 1`. In particular no prime `q ≡ 1 (mod 3)`
divides `k` (it would give `3 ∣ q - 1 ∣ φ(k)` and `3 ∣ k`), and more generally no two primes
`q, r ∣ k` have `q ∣ r - 1`: `k` is a cyclic number.

* `H1`: the case `gcd(p - 2, φ(p - 2)) > 1`, impossible by the argument above;
* `H2`: the case `gcd(p - 2, φ(p - 2)) = 1`, the remaining core.

The value `gcd = 0` would need `p - 2 = 0`, which is not squarefree, so the split is exhaustive.
-/

namespace OMA.R_oeis_a254576_R1_H2_R1_H1_R1

/-- The case where `p - 2` and `φ(p - 2)` share a factor. -/
def H1 : Prop :=
  ∀ p c : ℕ, p.Prime → 4 ≤ c → Squarefree (p - 2) → 3 ∣ p - 2 →
    1 < Nat.gcd (p - 2) (Nat.totient (p - 2)) →
    p - 1 ≠ Nat.totient (p - 2) * c

/-- The case where `p - 2` is coprime to `φ(p - 2)`. -/
def H2 : Prop :=
  ∀ p c : ℕ, p.Prime → 4 ≤ c → Squarefree (p - 2) → 3 ∣ p - 2 →
    Nat.gcd (p - 2) (Nat.totient (p - 2)) = 1 →
    p - 1 ≠ Nat.totient (p - 2) * c

theorem main : H1 → H2 → OMA.R_oeis_a254576_R1_H2_R1.H1 := by
  intro h1 h2 p c hp hc hsq h3
  by_cases hg : 1 < Nat.gcd (p - 2) (Nat.totient (p - 2))
  · exact h1 p c hp hc hsq h3 hg
  · have hne : Nat.gcd (p - 2) (Nat.totient (p - 2)) ≠ 0 := by
      intro h0
      rw [(Nat.gcd_eq_zero_iff.mp h0).1] at hsq
      exact not_squarefree_zero hsq
    exact h2 p c hp hc hsq h3 (by omega)

end OMA.R_oeis_a254576_R1_H2_R1_H1_R1

