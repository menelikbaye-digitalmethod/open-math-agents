import Mathlib

/-!
# Strong failure of regularity in independent sparse bipartite graphs

Source: https://mathoverflow.net/questions/492338
Credit: @laurilehtinen

A uniform word independently selects one of q symbols on each candidate edge.
The zero symbol includes that edge, so its inclusion probability is 1/q.
The other direction uses arbitrary independent Bernoulli edges on a probability space.
-/

namespace OMA.S_mo_492338

open Finset
open scoped Classical

abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev Sample (n q : ℕ) := Edge n → Fin q

noncomputable def graph {n q : ℕ} (f : Sample n q) : Finset (Edge n) :=
  univ.filter (fun z => (f z).val = 0)

noncomputable def density {n : ℕ} (E : Finset (Edge n)) (X Y : Finset (Fin n)) : ℝ :=
  ((E ∩ (X ×ˢ Y)).card : ℝ) / (X.card * (Y.card : ℝ))

def regular {n : ℕ} (E : Finset (Edge n)) (ε : ℝ) (X Y : Finset (Fin n)) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ A ⊆ X, ∀ B ⊆ Y,
    (A.card : ℝ) = α*X.card → (B.card : ℝ) = (1-α)*Y.card →
      (1-ε)*density E X Y < density E A B ∧ density E A B < (1+ε)*density E X Y

def everywhereBad {n : ℕ} (E : Finset (Edge n)) (m : ℕ) (ε : ℝ) : Prop :=
  ∀ k : ℕ, m ≤ k → k ≤ n → ∀ X Y : Finset (Fin n), X.card = k → Y.card = k →
    density E univ univ * ((m:ℝ)/n) ≤ density E X Y → ¬ regular E ε X Y

noncomputable def probability {n q : ℕ} (P : Sample n q → Prop) : ℝ :=
  ((univ.filter P).card : ℝ) / Fintype.card (Sample n q)

/-- Probability of the event in the question with the additional requirement of a present edge. -/
noncomputable def failureProbability (t : ℕ) (ε : ℝ) : ℝ :=
  probability (fun f : Sample (t^4) (t^6) =>
    (graph f).Nonempty ∧ everywhereBad (graph f) (t^3) ε)

def negativeResult : Prop :=
    (∀ t : ℕ, 2 ≤ t → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      1 - 1/(t:ℝ) - 1/(t:ℝ)^2 ≤ failureProbability t ε) ∧
    (∀ ε : ℕ → ℝ, (∀ᶠ t in Filter.atTop, 0 < ε t ∧ ε t ≤ 1) →
      Filter.Tendsto (fun t => failureProbability t (ε t)) Filter.atTop (nhds 1))

noncomputable def sampleGraph {Ω : Type*} {n : ℕ} (E : Edge n → Set Ω) (ω : Ω) : Finset (Edge n) :=
  univ.filter (fun e => ω ∈ E e)

noncomputable def tailBound (n : ℕ) (ε p : ℝ) : ℝ :=
  2*(4:ℝ)^n * Real.exp (-2*(ε*p/100)^4*(n:ℝ)^2)


/-- Upper bound for independent edges on any probability space, for every allowed test pair. -/
def independentUpper : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {n m : ℕ}, 0 < n → 4*m ≤ n → ∀ (E : Edge n → Set Ω), (∀ e, MeasurableSet (E e)) →
    ProbabilityTheory.iIndepSet E μ → ∀ ε p : ℝ, 0 < ε → ε ≤ 1 → 0 < p → p ≤ 1 →
    (∀ e, μ.real (E e) = p) → μ.real {ω | everywhereBad (sampleGraph E ω) m ε} ≤ tailBound n ε p

/-- Each of the two proposed edge densities satisfies the requested stronger estimate. -/
def namedRates : Prop := ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
  (∀ᶠ n : ℕ in Filter.atTop, tailBound n ε ((n:ℝ)^(-(1/100):ℝ)) ≤
    Real.exp (-(ε^2)*(n:ℝ))/(n:ℝ)^2) ∧
  (∀ᶠ n : ℕ in Filter.atTop, tailBound n ε (1/Real.log (n:ℝ)) ≤
    Real.exp (-(ε^2)*(n:ℝ))/(n:ℝ)^2)

theorem main : negativeResult ∧ independentUpper ∧ namedRates := by
  sorry

end OMA.S_mo_492338
