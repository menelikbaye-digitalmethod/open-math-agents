import Mathlib

/-!
# Mathematical proof of Regge symmetry

Source: https://mathoverflow.net/questions/309500
Credit: @zarnab222-dev

The source states the Regge symmetry of SU(2) 6j-symbols,
[a b c; d e f] = [a, s-b, s-c; d, s-e, s-f] with s = (b+c+e+f)/2, where a, ..., f are highest
weights (so a = 2j for spin j), and asks for a proof. This states the case where all six highest
weights are at most 4. The 6j-symbol is the Wigner 6j-symbol given by the Racah closed formula:
the square root of the product of the four triangle coefficients of the triads (a,b,c), (a,e,f),
(d,b,f), (d,e,c) times the alternating Racah sum. It is set to 0 unless all four triads are
admissible (even sum and triangle inequalities); the statement assumes the four triads admissible.
-/

namespace OMA.S_mo_309500

/-- Admissible triad of highest weights: even sum and the triangle inequalities. -/
abbrev Adm (x y z : ℕ) : Prop := (x + y + z) % 2 = 0 ∧ x ≤ y + z ∧ y ≤ x + z ∧ z ≤ x + y

/-- Square of the triangle coefficient of a triad of highest weights. -/
def triSq (x y z : ℕ) : ℚ :=
  (((x + y - z) / 2).factorial * ((x + z - y) / 2).factorial * ((y + z - x) / 2).factorial : ℚ) /
    ((x + y + z) / 2 + 1).factorial

/-- The alternating Racah sum of the 6j-symbol [a b c; d e f] in highest weights. -/
def racahSum (a b c d e f : ℕ) : ℚ :=
  ∑ t ∈ Finset.Icc (max (max ((a + b + c) / 2) ((a + e + f) / 2)) (max ((d + b + f) / 2) ((d + e + c) / 2)))
      (min (min ((a + b + d + e) / 2) ((b + c + e + f) / 2)) ((a + c + d + f) / 2)),
    (-1 : ℚ) ^ t * (t + 1).factorial /
      ((t - (a + b + c) / 2).factorial * (t - (a + e + f) / 2).factorial *
        (t - (d + b + f) / 2).factorial * (t - (d + e + c) / 2).factorial *
        ((a + b + d + e) / 2 - t).factorial * ((b + c + e + f) / 2 - t).factorial *
        ((a + c + d + f) / 2 - t).factorial : ℚ)

/-- The Wigner 6j-symbol [a b c; d e f] (highest weights a = 2j), by the Racah formula. -/
noncomputable def sixj (a b c d e f : ℕ) : ℝ :=
  if Adm a b c ∧ Adm a e f ∧ Adm d b f ∧ Adm d e c then
    Real.sqrt ((triSq a b c * triSq a e f * triSq d b f * triSq d e c : ℚ) : ℝ) *
      (racahSum a b c d e f : ℝ)
  else 0

theorem main : ∀ a b c d e f : ℕ, a ≤ 4 → b ≤ 4 → c ≤ 4 → d ≤ 4 → e ≤ 4 → f ≤ 4 →
    Adm a b c → Adm a e f → Adm d b f → Adm d e c →
    sixj a b c d e f =
      sixj a ((b + c + e + f) / 2 - b) ((b + c + e + f) / 2 - c) d
        ((b + c + e + f) / 2 - e) ((b + c + e + f) / 2 - f) := by
  sorry

end OMA.S_mo_309500
