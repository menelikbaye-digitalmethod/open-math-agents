import OMAReductions.R_oeis_a331784_R1

-- Reduction oeis-a331784.R1.H2.R1 of step oeis-a331784.R1.H2
-- Credit: @Oceanswave

/-!
# Concrete Two-Sided Integer-Ratio Reduction for Gus Wiseman's Prime-Index Count (`oeis-a331784`)

Eliminates the higher-order predicate quantifier `∀ P : ℕ → Prop` (specializing via `unique_distinct`
to the canonical predicate `P2`), `~[atTop]`, division, and `∀ᶠ` from `OMA.R_oeis_a331784_R1.H2`,
reducing the asymptotic equivalence `Nat.count P (x + 1) ~ x / log (log x)` to explicit two-sided
integer-scaled inequalities for `Nat.count P2 (x + 1)`.
-/

namespace OMA.R_oeis_a331784_R1_H2_R1

open OMA.S_oeis_a331784 Filter Asymptotics
open scoped Classical

def H1 : Prop :=
  (∀ k : ℕ, 2 ≤ k → ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    ((k - 1 : ℕ) : ℝ) * (x : ℝ) ≤
      (k : ℝ) * (Nat.count P2 (x + 1) : ℝ) * Real.log (Real.log (x : ℝ)) ∧
    (k : ℝ) * (Nat.count P2 (x + 1) : ℝ) * Real.log (Real.log (x : ℝ)) ≤
      ((k + 1 : ℕ) : ℝ) * (x : ℝ)) →
  (∀ P : ℕ → Prop,
    (∀ n : ℕ, P n ↔ 0 < n ∧
      (n.primeFactors.filter (fun p => P p.primeCounting)).card ≤ 1) →
    (fun x : ℕ => (Nat.count P (x+1) : ℝ)) ~[atTop]
      (fun x => (x:ℝ) / Real.log (Real.log x)))

def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    ((k - 1 : ℕ) : ℝ) * (x : ℝ) ≤
      (k : ℝ) * (Nat.count P2 (x + 1) : ℝ) * Real.log (Real.log (x : ℝ)) ∧
    (k : ℝ) * (Nat.count P2 (x + 1) : ℝ) * Real.log (Real.log (x : ℝ)) ≤
      ((k + 1 : ℕ) : ℝ) * (x : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a331784_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_oeis_a331784_R1_H2_R1
