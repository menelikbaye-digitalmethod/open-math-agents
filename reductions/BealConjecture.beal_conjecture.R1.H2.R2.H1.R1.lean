import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R2
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R1.H2.R2.H1.R1 of step BealConjecture.beal_conjecture.R1.H2.R2.H1

/-!
# Sign Elimination, Pairwise Coprimality, and Parity Obstruction for `(p, q, 4)` Generalized Fermat

Reduces the signed integer generalized Fermat branch `x ^ p + y ^ q ≠ w ^ 4` (`2 < p ≤ q` primes,
`x, y : ℤ`) to a pure-`ℕ` pairwise-coprime even-product inequality:

* `H1`: any primitive signed solution `x ^ p + y ^ q = (w : ℤ) ^ 4` for odd primes `2 < p ≤ q`
  eliminates the `(-, -)` sign case and yields positive `a = x.natAbs, b = y.natAbs, w` that are
  pairwise coprime, satisfy `2 ∣ a * b * w`, and solve one of `a ^ p + b ^ q = w ^ 4`,
  `a ^ p = b ^ q + w ^ 4`, or `b ^ q = a ^ p + w ^ 4`.
* `H2`: nonexistence of such pure-`ℕ` pairwise-coprime even-product solutions.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H1_R1

/-- Sign elimination, pairwise coprimality, and parity obstruction for signed `(p, q, 4)` solutions
with odd prime exponents `2 < p ≤ q`. -/
def H1 : Prop :=
  ∀ {p q : ℕ} {x y : ℤ} {w : ℕ},
    p.Prime → q.Prime → 2 < p → p ≤ q →
    x ≠ 0 → y ≠ 0 → 0 < w → IsCoprime x y → x ^ p + y ^ q = (w : ℤ) ^ 4 →
    0 < x.natAbs ∧ 0 < y.natAbs ∧
      x.natAbs.Coprime y.natAbs ∧ x.natAbs.Coprime w ∧ y.natAbs.Coprime w ∧
      2 ∣ x.natAbs * y.natAbs * w ∧
      (x.natAbs ^ p + y.natAbs ^ q = w ^ 4 ∨
        x.natAbs ^ p = y.natAbs ^ q + w ^ 4 ∨
        y.natAbs ^ q = x.natAbs ^ p + w ^ 4)

/-- Pure-`ℕ` pairwise-coprime even-product generalized Fermat inequality for `(p, q, 4)`. -/
def H2 : Prop :=
  ∀ {p q a b w : ℕ},
    p.Prime → q.Prime → 2 < p → p ≤ q →
    0 < a → 0 < b → 0 < w →
    a.Coprime b → a.Coprime w → b.Coprime w → 2 ∣ a * b * w →
    a ^ p + b ^ q ≠ w ^ 4 ∧ a ^ p ≠ b ^ q + w ^ 4 ∧ b ^ q ≠ a ^ p + w ^ 4

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R2.H1 := by
  intro h1 h2 p q x y w hp hq hp2 hpq hx hy hw hcop heq
  obtain ⟨ha, hb, hab, haw, hbw, hev, hcases⟩ := h1 hp hq hp2 hpq hx hy hw hcop heq
  obtain ⟨hsum, hda, hdb⟩ := h2 hp hq hp2 hpq ha hb hw hab haw hbw hev
  rcases hcases with h | h | h
  · exact hsum h
  · exact hda h
  · exact hdb h

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H1_R1
