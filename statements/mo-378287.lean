import Mathlib

/-!
# Is this limit zero?

Source: https://mathoverflow.net/questions/378287
-/

open AddCircle MeasureTheory Filter
open scoped Topology

namespace OMA.S_mo_378287

abbrev UnitTorus := AddCircle (1 : ℝ)

noncomputable def circleL1 (f : C(UnitTorus, ℂ)) : ℝ :=
  letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  ‖ContinuousMap.toLp 1 (haarAddCircle : Measure UnitTorus) ℂ f‖

noncomputable def frequencySum (A : Finset ℕ) : C(UnitTorus, ℂ) :=
  ∑ a ∈ A, fourier (a : ℤ)

noncomputable def primeBlock (n a : ℕ) : C(UnitTorus, ℂ) :=
  ∑ i ∈ Finset.range n, fourier ((a : ℤ) * (Nat.nth Nat.Prime i : ℤ))

abbrev PositiveSets (m : ℕ) := {A : Finset ℕ // A.card = m ∧ 0 ∉ A}

noncomputable def ratio (n : ℕ) (A : Finset ℕ) : ℝ :=
  circleL1 (∑ a ∈ A, primeBlock n a) / ((n : ℝ) * circleL1 (frequencySum A))

noncomputable def upperRatio (n m : ℕ) : ℝ :=
  ⨆ A : PositiveSets m, ratio n A.val

/-- Integration uses the normalized Haar measure on the circle of
period one, which induces Lebesgue integration over a period.
The terms at index zero are immaterial to either limit. -/
theorem main :
    (∀ m : ℕ, 0 < m → Tendsto (fun n => upperRatio n m) atTop (𝓝 0)) ∧
      ∃ f : ℕ → ℕ, (∀ n, 0 < f n) ∧ Tendsto f atTop atTop ∧
        Tendsto (fun n => upperRatio n (f n)) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_378287
