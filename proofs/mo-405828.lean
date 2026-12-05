import OMAStatements.S_mo_405828
import Mathlib

open OMA.S_mo_405828

theorem OMA.solution : type_of% @OMA.S_mo_405828.main := by
  intro L _ _ _ _ n hn σ hσ
  let φ : Lˣ →* ℚˣ := Units.map (Algebra.norm ℚ : L →* ℚ)
  let e : Lˣ ⧸ normOne L ≃* φ.range := QuotientGroup.quotientKerEquivRange φ
  have hpos : 0 < Module.finrank ℚ L := Module.finrank_pos
  have hn1 : 1 ≤ 2 * n := by omega
  have : Countable φ.range := by
    have : Countable ℚˣ := Function.Injective.countable (Units.val_injective (α := ℚ))
    infer_instance
  let u : ℕ → ℚˣ := fun k => (Units.mk0 (2 : ℚ) (by norm_num)) ^ k
  let f : ℕ → φ.range := fun k => ⟨φ (Units.map (algebraMap ℚ L).toMonoidHom (u k)),
    ⟨_, rfl⟩⟩
  have hf : ∀ k, ((f k : ℚˣ) : ℚ) = (2 : ℚ) ^ (k * (2 * n)) := by
    intro k
    show Algebra.norm ℚ (algebraMap ℚ L ((u k : ℚˣ) : ℚ)) = _
    rw [Algebra.norm_algebraMap, hn]
    simp [u, pow_mul]
  have hinj : Function.Injective f := by
    intro a b hab
    have h := congrArg (fun x : φ.range => ((x : ℚˣ) : ℚ)) hab
    simp only [hf] at h
    have := Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h : 2 ^ (a * (2 * n)) = 2 ^ (b * (2 * n)))
    exact Nat.eq_of_mul_eq_mul_right (by omega) this
  have : Infinite φ.range := Infinite.of_injective f hinj
  have : Countable (Lˣ ⧸ normOne L) := Function.Injective.countable e.injective
  have : Infinite (Lˣ ⧸ normOne L) := Infinite.of_injective e.symm e.symm.injective
  exact Cardinal.mk_eq_aleph0 _
