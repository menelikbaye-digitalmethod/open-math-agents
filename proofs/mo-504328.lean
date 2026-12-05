import OMAStatements.S_mo_504328
import Mathlib

/-!
Yes. For unit u and x, the pair (u, -x) is at distance |u + x| and has deficit 1 - |u - x|/2,
so modulus(|u + x|) <= 1 - |u - x|/2. By strict convexity the only unit pairs at distance 2 are
(a, -a), so modulus(2) = 1. If |u_n + x| -> 2, continuity of the modulus at 2 gives
modulus(|u_n + x|) -> 1, hence |u_n - x| <= 2 (1 - modulus(|u_n + x|)) -> 0.
-/

open Filter Topology

namespace OMA.Cool8_504328

open OMA.S_mo_504328

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma bdd (ε : ℝ) : BddBelow (deficits X ε) := by
  refine ⟨0, ?_⟩
  rintro d ⟨a, b, ha, hb, -, rfl⟩
  have : ‖a + b‖ ≤ 2 := (norm_add_le a b).trans (by rw [ha, hb]; norm_num)
  linarith

lemma mod_le (u x : X) (hu : ‖u‖ = 1) (hx : ‖x‖ = 1) :
    modulus X ‖u + x‖ ≤ 1 - ‖u - x‖ / 2 :=
  csInf_le (bdd _) ⟨u, -x, hu, by rw [norm_neg, hx], by rw [sub_neg_eq_add],
    by rw [← sub_eq_add_neg]⟩

lemma mod_two [StrictConvexSpace ℝ X] (x : X) (hx : ‖x‖ = 1) : modulus X 2 = 1 := by
  apply le_antisymm
  · have h := csInf_le (bdd (X := X) 2) ⟨x, -x, hx, by rw [norm_neg, hx],
      by rw [sub_neg_eq_add, ← two_smul ℝ x, norm_smul, hx]; norm_num, rfl⟩
    simpa [modulus] using h
  · apply le_csInf (⟨_, x, -x, hx, by rw [norm_neg, hx],
      by rw [sub_neg_eq_add, ← two_smul ℝ x, norm_smul, hx]; norm_num, rfl⟩ :
        (deficits X 2).Nonempty)
    rintro d ⟨a, b, ha, hb, hab, rfl⟩
    have h1 : a = -b := by
      apply eq_of_norm_eq_of_norm_add_eq
      · rw [norm_neg, ha, hb]
      · rw [← sub_eq_add_neg, hab, norm_neg, ha, hb]; norm_num
    rw [h1, neg_add_cancel, norm_zero]
    norm_num

end OMA.Cool8_504328

open OMA.Cool8_504328 OMA.S_mo_504328 in
theorem OMA.solution : type_of% @OMA.S_mo_504328.main := by
  intro X _ _ _ _ hcont x hx u hu hlim
  have hmem : ∀ n, ‖u n + x‖ ∈ Set.Icc (0 : ℝ) 2 := fun n =>
    ⟨norm_nonneg _, (norm_add_le _ _).trans (by rw [hu n, hx]; norm_num)⟩
  have h2 : (2 : ℝ) ∈ Set.Icc (0 : ℝ) 2 := ⟨by norm_num, le_rfl⟩
  have hw : Tendsto (fun n => ‖u n + x‖) atTop (𝓝[Set.Icc 0 2] 2) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hmem⟩
  have hm : Tendsto (fun n => modulus X ‖u n + x‖) atTop (𝓝 (modulus X 2)) :=
    (hcont 2 h2).tendsto.comp hw
  rw [mod_two x hx] at hm
  have hup : Tendsto (fun n => 2 * (1 - modulus X ‖u n + x‖)) atTop (𝓝 0) := by
    have := (hm.const_sub 1).const_mul 2
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun n => norm_nonneg _) (fun n => ?_)
  have := mod_le (u n) x (hu n) hx
  simp only
  linarith
