import OMAStatements.S_mo_93851
import Mathlib
open OMA.S_mo_93851
 theorem OMA.solution : type_of% @OMA.S_mo_93851.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y z w hy hx hz hw
    simp_all
  · intro y z w hy hz hw
    simpa [mul_eq_zero, pow_eq_zero_iff] using And.intro hy (And.intro hz hw)
  · rintro ⟨F, hF⟩
    have hy : (MvPolynomial.X (1 : Fin 4) : R) ∈ J := Ideal.subset_span (by simp)
    have hq : Ideal.Quotient.mk J (MvPolynomial.X (1 : Fin 4)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hy
    have he := hF (MvPolynomial.X (1 : Fin 4))
    have hz := hF 0
    simp only [map_zero] at hz
    rw [hq, hz] at he
    have hx : (Polynomial.X : Polynomial ℂ) ∈ K := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      simpa [restrict] using he.symm
    have hd : (Polynomial.X : Polynomial ℂ)^2 ∣ Polynomial.X := Ideal.mem_span_singleton.mp hx
    have hn := Polynomial.natDegree_le_of_dvd hd (Polynomial.X_ne_zero (R := ℂ))
    norm_num at hn
