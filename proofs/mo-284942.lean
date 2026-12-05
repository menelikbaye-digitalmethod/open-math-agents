import OMAStatements.S_mo_284942
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_284942.main := by
  intro A _ h
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  obtain ⟨M, hM, hPM⟩ := Ideal.exists_le_maximal P hP.ne_top
  have := hM.isPrime
  have hJ := h M
  have hdisj : Disjoint (M.primeCompl : Set A) (P : Set A) :=
    Set.disjoint_left.mpr fun x hx hxP => hx (hPM hxP)
  have hQ := IsLocalization.isPrime_of_isPrime_disjoint M.primeCompl (Localization.AtPrime M) P hP hdisj
  have h1 := (isJacobsonRing_iff_prime_eq.mp hJ) _ hQ
  have h2 := IsLocalRing.jacobson_eq_maximalIdeal _ hQ.ne_top
  have h3 := IsLocalization.under_map_of_isPrime_disjoint M.primeCompl (Localization.AtPrime M) hP hdisj
  have h4 : Ideal.map (algebraMap A (Localization.AtPrime M)) P = IsLocalRing.maximalIdeal _ := h1.symm.trans h2
  have h5 : P = M := by
    rw [← h3, h4]
    exact IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime M) M
  rw [h5]
  exact Ideal.jacobson_eq_self_of_isMaximal
