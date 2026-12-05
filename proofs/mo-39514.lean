import OMAStatements.S_mo_39514
import Mathlib

open OMA.S_mo_39514

theorem OMA.prodlt39514 : ∀ s : Multiset ℂ, s ≠ 0 → (∀ x ∈ s, ‖x‖ < 1) → ‖s.prod‖ < 1 := by
  intro s
  induction s using Multiset.induction_on with
  | empty => intro h; exact absurd rfl h
  | cons a s ih =>
    intro _ hs
    rw [Multiset.prod_cons, norm_mul]
    have ha := hs a (Multiset.mem_cons_self a s)
    by_cases h0 : s = 0
    · subst h0
      simpa using ha
    · have := ih h0 fun x hx => hs x (Multiset.mem_cons_of_mem hx)
      have hn : 0 ≤ ‖a‖ := norm_nonneg _
      nlinarith [norm_nonneg s.prod]

theorem OMA.det39514 (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (ω : ℂ) (hA : ∀ i, A i i ≠ 0) :
    (Lrel ω A).det = (1 - ω) ^ n := by
  have h1 : (Dm A - ω • Em A).det = ∏ i, A i i := by
    rw [Matrix.det_of_isLowerTriangular]
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp [Dm, Em]
    · intro i j hij
      have hij' : i < j := by simpa using hij
      simp [Dm, Em, Matrix.diagonal_apply_ne _ (ne_of_lt hij'), not_lt_of_gt hij']
  have h2 : ((1 - ω) • Dm A + ω • Fm A).det = ∏ i, ((1 - ω) * A i i) := by
    rw [Matrix.det_of_isUpperTriangular]
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp [Dm, Fm]
    · intro i j hij
      have hij' : j < i := by simpa using hij
      simp [Dm, Fm, Matrix.diagonal_apply_ne _ (ne_of_gt hij'), not_lt_of_gt hij']
  have hP : (∏ i, A i i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hA i
  unfold Lrel
  rw [Matrix.det_mul, Matrix.det_nonsing_inv, h1, h2, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Ring.inverse_eq_inv']
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_39514.main := by
  intro n A ω hA
  have hdet := OMA.det39514 n A ω hA
  refine ⟨hdet, fun hn hroots => ?_⟩
  set L := Lrel ω A
  have hdeg : L.charpoly.degree ≠ 0 := by
    rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin]
    exact_mod_cast (show n ≠ 0 by omega)
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root L.charpoly hdeg
  have hne : L.charpoly.roots ≠ 0 := by
    intro h
    have : μ ∈ L.charpoly.roots := (Polynomial.mem_roots (Matrix.charpoly_monic L).ne_zero).mpr hμ
    rw [h] at this
    exact absurd this (Multiset.notMem_zero μ)
  have hlt := OMA.prodlt39514 _ hne hroots
  rw [← Matrix.det_eq_prod_roots_charpoly, hdet, norm_pow] at hlt
  have h1 : ‖1 - ω‖ < 1 := (pow_lt_one_iff_of_nonneg (norm_nonneg _) (by omega)).mp hlt
  rwa [norm_sub_rev] at h1
