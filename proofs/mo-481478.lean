import OMAStatements.S_mo_481478
import Mathlib

open OMA.S_mo_481478 Filter

theorem OMA.solution : type_of% @OMA.S_mo_481478.main := by
  let I : Ideal entire :=
    { carrier := {g | ∀ᶠ j in atTop, g.1 (2 ^ j) = 0}
      add_mem' := fun {a b} ha hb => ha.mp (hb.mono fun j h1 h2 => by
        show (a : ℂ → ℂ) (2 ^ j) + (b : ℂ → ℂ) (2 ^ j) = 0
        rw [h1, h2, add_zero])
      zero_mem' := Eventually.of_forall fun _ => rfl
      smul_mem' := fun c _ hx => hx.mono fun _ h => mul_eq_zero_of_right (c.1 _) h }
  refine ⟨I, fun ⟨S, hS⟩ => ?_⟩
  have hall : ∀ᶠ j in atTop, ∀ g ∈ S, g.1 (2 ^ j) = 0 :=
    (Filter.eventually_all_finset S).mpr fun g hg => show g ∈ I by
      rw [← hS]; exact Submodule.subset_span hg
  obtain ⟨K, hK⟩ := hall.exists
  have hle : I ≤ RingHom.ker ((Pi.evalRingHom (fun _ => ℂ) (2 ^ K)).comp entire.subtype) := by
    rw [← hS, Submodule.span_le]
    exact fun g hg => hK g hg
  let f : entire := ⟨fun z => Complex.sin (Real.pi * z / 2 ^ (K + 1)), by
    show Differentiable ℂ fun z : ℂ => Complex.sin (Real.pi * z / 2 ^ (K + 1))
    fun_prop⟩
  have hfI : f ∈ I := eventually_atTop.mpr ⟨K + 1, fun j hj => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    change Complex.sin (Real.pi * 2 ^ (K + 1 + d) / 2 ^ (K + 1)) = 0
    have h2 : (2 : ℂ) ^ (K + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [show (Real.pi : ℂ) * 2 ^ (K + 1 + d) / 2 ^ (K + 1) = ((2 ^ d : ℕ) : ℂ) * Real.pi by
      rw [pow_add]; push_cast; field_simp]
    exact Complex.sin_nat_mul_pi _⟩
  have h0 : f.1 (2 ^ K) = 0 := hle hfI
  have h1 : f.1 (2 ^ K) = 1 := by
    change Complex.sin (Real.pi * 2 ^ K / 2 ^ (K + 1)) = 1
    have h2 : (2 : ℂ) ^ K ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [show (Real.pi : ℂ) * 2 ^ K / 2 ^ (K + 1) = Real.pi / 2 by rw [pow_succ]; field_simp]
    exact Complex.sin_pi_div_two
  exact one_ne_zero (h1.symm.trans h0)
