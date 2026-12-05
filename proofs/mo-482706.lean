import OMAStatements.S_mo_482706
import Mathlib

open OMA.S_mo_482706

theorem OMA.solution : type_of% @OMA.S_mo_482706.main := by
  classical
  intro n hn
  rintro ⟨rep, hrep⟩
  let f : ℕ → ℂ := fun k => ((k : ℂ) + 1) * (n : ℂ)
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hi : Function.Injective f := by
    intro k l h
    change ((k : ℂ) + 1) * (n : ℂ) = ((l : ℂ) + 1) * (n : ℂ) at h
    have h' := mul_right_cancel₀ hn' h
    exact_mod_cast (add_right_cancel h' : (k : ℂ) = (l : ℂ))
  have hs : Set.range f ⊆ Set.range (fun r => (rep r).trace) := by
    rintro _ ⟨k, rfl⟩
    let c : ℂ := (k : ℂ) + 1
    have hc : c ≠ 0 := by
      dsimp [c]
      exact_mod_cast (Nat.succ_ne_zero k)
    have hu : IsUnit (c • (1 : Mat n)) := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_smul, Matrix.det_one, mul_one]
      exact pow_ne_zero _ hc
    obtain ⟨r, b, hb, _, he⟩ := hrep _ hu
    refine ⟨r, ?_⟩
    have ht := congrArg Matrix.trace he
    rw [Matrix.trace_conj hb, Matrix.trace_smul, Matrix.trace_one] at ht
    simpa [f, c, smul_eq_mul] using ht
  exact (Set.finite_range _).not_infinite ((Set.infinite_range_of_injective hi).mono hs)
