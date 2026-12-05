import OMAStatements.S_mo_317267
import Mathlib
open OMA.S_mo_317267 UpperHalfPlane Filter Asymptotics
open scoped MatrixGroups Manifold
private lemma bound {a b : ℝ} (h : a ≤ b) : (fun z : ℍ => Real.exp (a*z.im)) =O[atImInfty] (fun z => Real.exp (b*z.im)) := by
  apply isBigO_of_le
  intro z
  simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h z.im_pos.le))
private lemma regsum {ι : Type*} (s : Finset ι) (g : ι → ℍ → ℂ) (h : ∀ i, Regular (g i)) : Regular (fun z => ∑ i ∈ s, g i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro a; simp; exact ⟨mdifferentiable_const, 0, isBigO_zero _ _⟩
  | @insert i s hi ih =>
    intro a
    simp only [Finset.sum_insert hi]
    obtain ⟨hd,b,hb⟩ := h i a
    obtain ⟨hd',c,hc⟩ := ih a
    exact ⟨hd.add hd', max b c, (hb.trans (bound (le_max_left _ _))).add (hc.trans (bound (le_max_right _ _)))⟩
theorem OMA.solution : type_of% @OMA.S_mo_317267.main := by
  intro M N _ _ hd
  classical
  let r (i : Image M N) : G := Classical.choose i.property
  have hr (i : Image M N) : r i ∈ CongruenceSubgroup.Gamma M ∧ red N (r i) = i.val := Classical.choose_spec i.property
  refine ⟨r, hr, ?_⟩
  intro f hf
  constructor
  · apply regsum
    intro i a
    simpa only [mul_smul] using hf.1 (r i * a)
  · intro a ha z
    let j : Image M N := ⟨red N a, ⟨a, ha, rfl⟩⟩
    calc
      _ = ∑ i : Image M N, f (r (i*j) • z) := by
        apply Finset.sum_congr rfl
        intro i _
        have hk : r i * a * (r (i*j))⁻¹ ∈ CongruenceSubgroup.Gamma N := by
          change red N _ = 1
          simp [map_mul, hr, j]
        simpa only [← mul_smul, inv_mul_cancel_right] using hf.2 _ hk (r (i*j) • z)
      _ = _ := Equiv.sum_comp (Equiv.mulRight j) (fun i => f (r i • z))
