import Mathlib
/-! # Extensions of Euler–Maclaurin formula
https://mathoverflow.net/questions/451322

The target is the ordinary real sum, not a sum with a pole omitted or a prescribed
finite part. We use the natural domains, since Lean's Gamma, log and reciprocal
are totalized. `Compatible` describes arbitrary fillings of undefined summands.
The last clause concerns exact detection from finitely many point evaluations
(which may also be off the summation lattice), given only continuity.
-/
namespace OMA.S_mo_451322
open Finset

def Compatible (s : Finset ℤ) (D : ℤ → Prop) (v : ℤ → ℝ) (t : ℝ) : Prop :=
 ∃ g : ℤ → ℝ, (∀ i ∈ s, D i → g i = v i) ∧ ∑ i ∈ s, g i = t

def gammaDom (i : ℤ) : Prop := ∀ n : ℕ, (i : ℝ) ≠ -(n : ℝ)

theorem main : (∀ (s : Finset ℤ) (D : ℤ → Prop) (v : ℤ → ℝ),
 (∃! t, Compatible s D v t) ↔ ∀ i ∈ s, D i) ∧
 (∀ (s : Finset ℤ) (D : ℤ → Prop) (v : ℤ → ℝ),
 (∃ i ∈ s, ¬ D i) → ∀ t, Compatible s D v t) ∧
 (∀ (a b : ℤ) (f : ℝ → ℝ), Continuous f → let s := Icc a b;
 ((∃! t, Compatible s gammaDom (fun i => Real.Gamma i) t) ↔ (b < a ∨ 0 < a)) ∧
 ((∃! t, Compatible s (fun i => gammaDom i ∧ 0 < Real.Gamma i) (fun i => Real.log (Real.Gamma i)) t) ↔ (b < a ∨ 0 < a)) ∧
 ((∃! t, Compatible s (fun i => 0 < f i) (fun i => Real.log (f i)) t) ↔ ∀ i ∈ s, 0 < f i) ∧
 ((∃! t, Compatible s (fun i => f i ≠ 0) (fun i => 1 / (f i)^2) t) ↔ ∀ i ∈ s, f i ≠ 0)) ∧
 (∀ (a b : ℤ) (q : Finset ℝ) (k : ℤ), k ∈ Icc a b → (k : ℝ) ∉ q →
 ∃ g : ℝ → ℝ, Continuous g ∧ (∀ x ∈ q, g x = 1) ∧ (∀ x, 0 ≤ g x) ∧ g k = 0) := by sorry
end OMA.S_mo_451322
