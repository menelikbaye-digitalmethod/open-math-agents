import OMAStatements.S_mo_507795
import Mathlib
open scoped TensorProduct
private abbrev A := MonoidAlgebra ℂ (Multiplicative ℕ)
 theorem OMA.solution : type_of% @OMA.S_mo_507795.main := by
  intro h
  obtain ⟨S, hS, _⟩ := h
  let x : A := MonoidAlgebra.single (Multiplicative.ofAdd 1) 1
  have hx : x * S x = 1 := by
    have hh := hS x
    simp [x] at hh
    exact hh
  have hz := congrArg (fun p : A => p.coeff (Multiplicative.ofAdd 0)) hx
  change (MonoidAlgebra.single (Multiplicative.ofAdd 1) (1 : ℂ) * S x).coeff _ = _ at hz
  rw [MonoidAlgebra.coeff_single_mul_of_forall_mul_ne] at hz
  · simp at hz
  · intro d hd
    change 1 + d.toAdd = 0 at hd
    omega
