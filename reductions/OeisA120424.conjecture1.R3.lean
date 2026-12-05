import FormalConjectures.OEIS.«120424»
import Mathlib.Analysis.SpecialFunctions.Log.Basic

-- Credit: @perturbedmuffin

/-!
For an odd pair of transformed values `(x,y)`, put `z=(y-x)/(x+2*y)`.
A one-step return sends `z` to `-z/2` and preserves `x+2*y`.
A three-step return sends `z` to `(2-z)/(16+z)` and multiplies the height
by `(16+z)/6`. Averaging this logarithmic multiplier over fair words
provides a reference gain. Two deterministic estimates compare the
observed unconditional drift and conditional drift to that reference.
-/

namespace OMA.R_OeisA120424_conjecture1_R3

open OeisA120424 (a f)
open Filter Finset
open scoped Topology

/-- The normalized differences after all length-n words in the return maps,
retaining multiplicities and starting from the real reference state z = 0. -/
private noncomputable def modelStates : ℕ → List ℝ
  | 0 => [0]
  | n + 1 =>
    (modelStates n).map (fun z => -z / 2) ++
    (modelStates n).map (fun z => (2 - z) / (16 + z))

private noncomputable def modelMean (n : ℕ) : ℝ :=
  ((modelStates n).map (fun z => Real.log ((16 + z) / 6))).sum / (2 : ℝ) ^ n

private noncomputable def height (n : ℕ) : ℝ := (f (a n) : ℝ) + 2 * (f (a (n + 1)) : ℝ)

/-- The gain of the update producing a(k). The two initial terms use no update. -/
private noncomputable def gain : ℕ → ℝ
  | 0 | 1 => 0
  | n + 2 => Real.log (height (n + 1)) - Real.log (height n)

private def oddIndices (n : ℕ) : Finset ℕ := (range n).filter (fun k => a k % 2 ≠ 0)

private noncomputable def conditionalGain (n : ℕ) : ℝ :=
  (∑ k ∈ oddIndices n, gain k) / ((oddIndices n).card : ℝ)

private noncomputable def drift (n : ℕ) : ℝ :=
  (Real.log (height (n - 2)) - Real.log (height 0)) / (n : ℝ)

/-- The fair-word model has a positive limiting logarithmic gain. Both
return maps contract on the real interval of normalized differences. -/
def H1 : Prop := ∃ γ : ℝ, 0 < γ ∧ Tendsto modelMean atTop (𝓝 γ)

/-- Growth of the actual height per update agrees with the fair return
model, which makes one three-step return per four updates on average. -/
def H2 : Prop := ∀ γ : ℝ, Tendsto modelMean atTop (𝓝 γ) →
  Tendsto drift atTop (𝓝 (γ / 4))

/-- Each three-step return has two odd updates. The logarithmic gain
conditioned on odd updates agrees with half the reference gain. -/
def H3 : Prop := ∀ γ : ℝ, Tendsto modelMean atTop (𝓝 γ) →
  Tendsto conditionalGain atTop (𝓝 (γ / 2))

private theorem gain_of_even (k : ℕ) (hk : a k % 2 = 0) : gain k = 0 := by
  rcases k with _ | _ | n
  · rfl
  · rfl
  change a (n + 2) % 2 = 0 at hk
  have hhalf : 2 * f (a (n + 2)) = a (n + 2) := by
    simp only [f, if_pos hk]
    omega
  have hc : 2 * (f (a (n + 2)) : ℝ) = (a (n + 2) : ℝ) := by exact_mod_cast hhalf
  have hs : (a (n + 2) : ℝ) = (f (a (n + 1)) : ℝ) + (f (a n) : ℝ) := by
    rw [a, Nat.cast_add]
  have hheight : height (n + 1) = height n := by
    unfold height
    rw [hc, hs]
    ring
  change Real.log (height (n + 1)) - Real.log (height n) = 0
  rw [hheight, sub_self]

private theorem sum_gain (n : ℕ) :
    ∑ k ∈ range n, gain k = Real.log (height (n - 2)) - Real.log (height 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    rcases n with _ | _ | n
    · simp [gain]
    · simp [gain]
    change Real.log (height n) - Real.log (height 0) +
      (Real.log (height (n + 1)) - Real.log (height n)) =
      Real.log (height (n + 1)) - Real.log (height 0)
    ring

private theorem sum_odd_gain (n : ℕ) :
    ∑ k ∈ oddIndices n, gain k = Real.log (height (n - 2)) - Real.log (height 0) := by
  rw [oddIndices, sum_filter, ← sum_gain]
  apply sum_congr rfl
  intro k _
  by_cases hk : a k % 2 = 0
  · simp [hk, gain_of_even k hk]
  · simp [hk]

theorem main : H1 → H2 → H3 → type_of% @OeisA120424.conjecture1 := by
  rintro ⟨γ, hγ, hmodel⟩ hgrowth hmean
  have hcond : Tendsto conditionalGain atTop (𝓝 (γ / 2)) := hmean γ hmodel
  have hhalf : 0 < γ / 2 := by positivity
  have hquot := (hgrowth γ hmodel).div hcond hhalf.ne'
  have hratio : (γ / 4) / (γ / 2) = 1 / 2 := by field_simp <;> norm_num
  rw [hratio] at hquot
  have hcount : Tendsto (fun n : ℕ => ((oddIndices n).card : ℝ) / n) atTop
      (𝓝 (1 / 2 : ℝ)) := by
    refine hquot.congr' ?_
    filter_upwards [hcond.eventually_ne hhalf.ne'] with n hn
    let t := ∑ k ∈ oddIndices n, gain k
    let c := ((oddIndices n).card : ℝ)
    change t / c ≠ 0 at hn
    have hc : c ≠ 0 := fun h => hn (by simp [h])
    have ht : t ≠ 0 := fun h => hn (by simp [h])
    have hnc : (n : ℝ) ≠ 0 := by
      intro h
      have hnz : n = 0 := by exact_mod_cast h
      exact hc (by simp [c, hnz, oddIndices])
    change drift n / (t / c) = c / (n : ℝ)
    rw [drift, ← sum_odd_gain]
    change (t / (n : ℝ)) / (t / c) = c / (n : ℝ)
    field_simp
  have heven := (tendsto_const_nhds (x := (1 : ℝ))).sub hcount
  have htarget : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [htarget] at heven
  refine heven.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hcard : ((range n).filter (fun k => a k % 2 = 0)).card + (oddIndices n).card = n := by
    rw [oddIndices, card_filter_add_card_filter_not, card_range]
  have hcast := congrArg (fun k : ℕ => (k : ℝ)) hcard
  push_cast at hcast
  change 1 - ((oddIndices n).card : ℝ) / (n : ℝ) =
    (((range n).filter (fun k => a k % 2 = 0)).card : ℝ) / (n : ℝ)
  field_simp
  linarith

end OMA.R_OeisA120424_conjecture1_R3
