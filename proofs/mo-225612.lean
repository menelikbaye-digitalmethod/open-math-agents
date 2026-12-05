import OMAStatements.S_mo_225612
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_225612.main := by
  intro P _ hprime
  let M : ℤ := ∏ p ∈ P, (p : ℤ)
  have hM : M ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    exact_mod_cast (hprime p hp).ne_zero
  let f : ℤ → (Polynomial ℤ →ₐ[ℤ] ℤ) := fun k => Polynomial.aeval (M * k)
  have hf : Function.Injective f := by
    intro i j hij
    apply mul_right_injective₀ hM
    simpa [f] using congrArg (fun s : Polynomial ℤ →ₐ[ℤ] ℤ => s Polynomial.X) hij
  apply Set.Infinite.mono _ (Set.infinite_range_of_injective hf)
  rintro _ ⟨k, rfl⟩
  intro p hp
  simp only [f, Polynomial.aeval_X]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (M * k) p).2
  have hd : (p : ℤ) ∣ M := Finset.dvd_prod_of_mem (fun q : ℕ => (q : ℤ)) hp
  exact dvd_mul_of_dvd_left hd k
