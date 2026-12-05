import Mathlib

/-!
# Uniform bound for rare events

Source: https://mathoverflow.net/questions/281871 (CC BY-SA 4.0).

Given a probability space `(Ω, P)`, a family `F` of measurable subsets of `Ω` each of measure at
least `ε > 0`, and `n` i.i.d. draws from `P` (modelled by `Measure.pi (fun _ : Fin n => P)`),
we state two uniform lower bounds on the probability that every `A ∈ F` contains at least one
sampled point:
1. Finite-family union bound: `1 - (F.card : ℝ) * (1 - ε) ^ n ≤ Pⁿ({x | ∀ A ∈ F, ∃ i, x i ∈ A})`.
2. Bounded VC-dimension `ε`-net bound (Haussler-Welzl): if `F` is countable and has VC dimension
   at most `d`, then
   `1 - 2 * (∑ i ∈ Finset.Iic d, ((2 * n).choose i : ℝ)) * (2 : ℝ) ^ (-(n : ℝ) * ε / 2) ≤`
   `Pⁿ({x | ∀ A ∈ F, ∃ i, x i ∈ A})`.
   Unlike the uniform CLT / VC inequality (which requires `n = Ω(d / ε²)`), this bound gives
   sample complexity `O((d / ε) log(1 / ε))` in the rare-event regime.
-/

namespace OMA.S_mo_281871

open MeasureTheory Finset

/-- A family `F` of subsets of `Ω` shatters a finite set `S : Finset Ω` if every subset `T ⊆ S`
is realized as the intersection of `S` with some `A ∈ F`. -/
def Shatters {Ω : Type*} (F : Set (Set Ω)) (S : Finset Ω) : Prop :=
  ∀ T ⊆ S, ∃ A ∈ F, ∀ x ∈ S, x ∈ A ↔ x ∈ T

/-- `F` has Vapnik-Chervonenkis dimension at most `d` if every finite set shattered by `F` has
cardinality at most `d`. -/
def VCDimLe {Ω : Type*} (F : Set (Set Ω)) (d : ℕ) : Prop :=
  ∀ S : Finset Ω, Shatters F S → S.card ≤ d

/-- Uniform hitting probability bounds for i.i.d. draws from a probability space `(Ω, P)`:
(1) finite-family bound, and (2) Haussler-Welzl `ε`-net bound for countable families of bounded
VC dimension. -/
theorem main :
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Finset (Set Ω)) (ε : ℝ), 0 < ε →
      (∀ A ∈ F, MeasurableSet A ∧ ε ≤ P.real A) →
      ∀ n : ℕ,
        1 - (F.card : ℝ) * (1 - ε) ^ n ≤
          (Measure.pi (fun _ : Fin n => P)).real {x | ∀ A ∈ F, ∃ i : Fin n, x i ∈ A}) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Set (Set Ω)) (d : ℕ) (ε : ℝ), 0 < ε →
      F.Countable → VCDimLe F d →
      (∀ A ∈ F, MeasurableSet A ∧ ε ≤ P.real A) →
      ∀ n : ℕ,
        1 - 2 * (∑ i ∈ Finset.Iic d, ((2 * n).choose i : ℝ)) * (2 : ℝ) ^ (-(n : ℝ) * ε / 2) ≤
          (Measure.pi (fun _ : Fin n => P)).real {x | ∀ A ∈ F, ∃ i : Fin n, x i ∈ A}) := by
  sorry

end OMA.S_mo_281871
