import OMAStatements.S_mo_444265
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_444265.main := by
  classical
  intro f
  constructor
  · intro h n x
    simpa using h n x (fun _ => 1) (fun _ => zero_le_one)
  intro h n x c hc
  have hnat (m : Fin n → ℕ) :
      0 ≤ ∑ i, ∑ j, (m i : ℝ) * m j * f (x i - x j) := by
    let T := (i : Fin n) × Fin (m i)
    let e := Fintype.equivFin T
    have hh := h _ (fun a => x (e.symm a).1)
    have ht : 0 ≤ ∑ a : T, ∑ b : T, f (x a.1 - x b.1) := by
      simpa only [← e.symm.sum_comp] using hh
    simpa [T, Fintype.sum_sigma, Finset.mul_sum, mul_assoc] using ht
  let w (t : ℝ) (i : Fin n) := (⌊c i * t⌋₊ : ℝ) / t
  have hw (i) : Tendsto (fun t => w t i) atTop (𝓝 (c i)) :=
    tendsto_nat_floor_mul_div_atTop (hc i)
  apply ge_of_tendsto (x := atTop) (f := fun t => ∑ i, ∑ j, w t i * w t j * f (x i - x j))
  · exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      ((hw i).mul (hw j)).mul_const _
  · apply Eventually.of_forall
    intro t
    have ht := div_nonneg (hnat (fun i => ⌊c i * t⌋₊)) (sq_nonneg t)
    simp only [Finset.sum_div] at ht
    convert ht using 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp [w]
    ring
