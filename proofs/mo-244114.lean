import OMAStatements.S_mo_244114
import Mathlib

open Polynomial Ideal OMA.S_mo_244114

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_244114.main) := by
  intro h
  let x : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0
  let y : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 1
  let I : Ideal (MvPolynomial (Fin 2) ℂ) := span {x + y, x * y}
  have hr : I.IsRadical := h ℂ 2 le_rfl I fun i a => by
    let c : ℂ := a (if i = 0 then 1 else 0)
    have hm : I.map (specialize i a) = span ({X + C c, C c * X} : Set ℂ[X]) := by
      rw [show I = span {x + y, x * y} from rfl, map_span, Set.image_pair]
      fin_cases i <;> simp [x, y, specialize, c, mul_comm X, add_comm _ X]
    rw [hm]
    by_cases hc : c = 0
    · simpa [hc, span_insert_zero, Set.pair_comm] using
        (isPrime_span_singleton_of_prime (prime_X (R := ℂ))).isRadical
    · have h1 : C (c * c) ∈ span ({X + C c, C c * X} : Set ℂ[X]) := by
        rw [map_mul, show C c * C c = C c * (X + C c) - C c * X by ring]
        exact Submodule.sub_mem _ (mul_mem_left _ _ (subset_span (by simp))) (subset_span (by simp))
      rw [eq_top_of_isUnit_mem _ h1 (isUnit_C.2 (mul_ne_zero hc hc).isUnit)]
      exact fun _ _ => Submodule.mem_top
  have hx0 : x ∈ I := hr ⟨2, by
    rw [show x ^ 2 = x * (x + y) - x * y by ring]
    exact I.sub_mem (I.mul_mem_left _ (subset_span (by simp))) (subset_span (by simp))⟩
  let ψ : MvPolynomial (Fin 2) ℂ →+* DualNumber ℂ :=
    (MvPolynomial.aeval ![DualNumber.eps, -DualNumber.eps]).toRingHom
  have hker : I ≤ RingHom.ker ψ := span_le.2 (by
    simp [Set.pair_subset_iff, ψ, x, y, DualNumber.eps_mul_eps])
  have h0 : (DualNumber.eps : DualNumber ℂ) = 0 := by simpa [ψ, x] using hker hx0
  exact one_ne_zero (by simpa using congr_arg TrivSqZeroExt.snd h0 : (1 : ℂ) = 0)
