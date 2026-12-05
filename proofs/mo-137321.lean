import OMAStatements.S_mo_137321
import Mathlib

open Matrix

theorem OMA.mulVec_mono_137321 {m n : ℕ} (U : Matrix (Fin n) (Fin m) ℝ)
    (hU : ∀ i j, 0 ≤ U i j) (y z : Fin m → ℝ) (h : ∀ j, y j ≤ z j) (i : Fin n) :
    (U *ᵥ y) i ≤ (U *ᵥ z) i := by
  simp only [mulVec, dotProduct]
  exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (h j) (hU i j))

theorem OMA.solution : type_of% @OMA.S_mo_137321.main := by
  intro m n A b
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    unfold OMA.S_mo_137321.search
    rw [decide_eq_true_iff]
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨_, hw⟩
    · rintro ⟨x, hx⟩
      have hmem : (fun i => (x i : ℝ)) ∈ OMA.S_mo_137321.realPoints A b := by
        intro i
        have h1 := hx i
        have h2 : ((A *ᵥ x) i : ℝ) = (A.map (Int.cast : ℤ → ℝ) *ᵥ (fun i => (x i : ℝ))) i := by
          simp [mulVec, dotProduct]
        rw [← h2]
        exact_mod_cast h1
      have hb : ∀ i, -(B : ℤ) ≤ x i ∧ x i ≤ B := by
        intro i
        have := hB _ hmem i
        rw [abs_le] at this
        constructor
        · exact_mod_cast this.1
        · exact_mod_cast this.2
      refine ⟨fun i => ⟨(x i + B).toNat, by have := hb i; omega⟩, ?_⟩
      have : OMA.S_mo_137321.latticePoint B (fun i => ⟨(x i + B).toNat, by have := hb i; omega⟩) = x := by
        funext i
        simp only [OMA.S_mo_137321.latticePoint]
        have := hb i
        omega
      rw [this]
      exact hx
  · intro hbdd
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
    refine ⟨⌈C⌉₊, fun x hx i => ?_⟩
    have h1 : |x i| ≤ ‖x‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm x i
    exact h1.trans ((hC x hx).trans (Nat.le_ceil C))
  · intro B U V hUV hU1 hV1 hb x hx i
    set A' := A.map (Int.cast : ℤ → ℝ)
    have hxU : U *ᵥ (A' *ᵥ x) = x := by
      rw [mulVec_mulVec, hU1, one_mulVec]
    have hxV : V *ᵥ (A' *ᵥ x) = -x := by
      rw [mulVec_mulVec, hV1, neg_mulVec, one_mulVec]
    have h1 := OMA.mulVec_mono_137321 U (fun i j => (hUV i j).1) _ _ hx i
    have h2 := OMA.mulVec_mono_137321 V (fun i j => (hUV i j).2) _ _ hx i
    rw [hxU] at h1
    rw [hxV] at h2
    rw [abs_le]
    have := hb i
    simp only [Pi.neg_apply] at h2
    constructor <;> linarith [this.1, this.2]
