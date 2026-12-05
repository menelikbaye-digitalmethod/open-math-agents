import OMAStatements.S_mo_211574
import Mathlib

-- Credit: counterexample from the comment by Daryl Cooper under
-- https://mathoverflow.net/questions/211574
-- (M = <x^2 y, x y^2>, M_k = <x^2 y, x y^2 + (x+y)^3 / k>); here V(M) is nonempty
-- but every V(M_k) is empty.

namespace MO211574
open OMA.S_mo_211574 MvPolynomial Filter

noncomputable def c (k : ℕ) : ℂ := ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)

noncomputable def p : Fin 2 → MvPolynomial (Fin (1 + 1)) ℂ :=
  ![X 0 ^ 2 * X 1, X 0 * X 1 ^ 2]

noncomputable def q (k : ℕ) : Fin 2 → MvPolynomial (Fin (1 + 1)) ℂ :=
  ![X 0 ^ 2 * X 1, X 0 * X 1 ^ 2 + C (c k) * (X 0 + X 1) ^ 3]

lemma c_tendsto : Tendsto c atTop (nhds 0) := by
  have h := (Complex.continuous_ofReal.tendsto 0).comp
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [Complex.ofReal_zero] at h
  show Tendsto (fun k : ℕ => ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)) atTop (nhds 0)
  exact h

lemma hX0 : (X 0 : MvPolynomial (Fin (1 + 1)) ℂ).IsHomogeneous 1 := isHomogeneous_X ℂ 0
lemma hX1 : (X 1 : MvPolynomial (Fin (1 + 1)) ℂ).IsHomogeneous 1 := isHomogeneous_X ℂ 1

lemma t1 : (X 0 ^ 2 * X 1 : MvPolynomial (Fin (1 + 1)) ℂ).IsHomogeneous 3 :=
  (hX0.pow 2).mul hX1

lemma t2 : (X 0 * X 1 ^ 2 : MvPolynomial (Fin (1 + 1)) ℂ).IsHomogeneous 3 :=
  hX0.mul (hX1.pow 2)

lemma t3 (a : ℂ) : (C a * (X 0 + X 1) ^ 3 : MvPolynomial (Fin (1 + 1)) ℂ).IsHomogeneous 3 :=
  (isHomogeneous_C _ a).mul ((hX0.add hX1).pow 3)

lemma hp : ∀ i, (p i).IsHomogeneous 3 := Fin.forall_fin_two.mpr ⟨t1, t2⟩

lemma hq : ∀ k i, (q k i).IsHomogeneous 3 := fun k =>
  Fin.forall_fin_two.mpr ⟨t1, by
    show (X 0 * X 1 ^ 2 + C (c k) * (X 0 + X 1) ^ 3 : MvPolynomial (Fin (1 + 1)) ℂ).IsHomogeneous 3
    exact t2.add (t3 _)⟩

lemma linind : LinearIndependent ℂ p := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have e1 := congrArg (MvPolynomial.eval ![(1 : ℂ), 1]) hg
  have e2 := congrArg (MvPolynomial.eval ![(1 : ℂ), 2]) hg
  simp [Fin.sum_univ_two, p, MvPolynomial.smul_eval] at e1 e2
  have h0 : g 0 = 0 := by linear_combination 2 * e1 - e2 / 2
  have h1 : g 1 = 0 := by linear_combination (e2 - 2 * e1) / 2
  fin_cases i
  · exact h0
  · exact h1

lemma conv : ∀ i m, Tendsto (fun k => (q k i).coeff m) atTop (nhds ((p i).coeff m)) := by
  intro i m
  fin_cases i
  · show Tendsto (fun k => (q k 0).coeff m) atTop (nhds ((p 0).coeff m))
    exact tendsto_const_nhds
  · show Tendsto (fun k => (q k 1).coeff m) atTop (nhds ((p 1).coeff m))
    have key := (tendsto_const_nhds (x := (X 0 * X 1 ^ 2 : MvPolynomial (Fin (1 + 1)) ℂ).coeff m)).add
      (c_tendsto.mul_const (((X 0 + X 1) ^ 3 : MvPolynomial (Fin (1 + 1)) ℂ).coeff m))
    simpa [q, p, coeff_add, coeff_C_mul] using key

lemma exP : ∃ P : Projectivization ℂ (Fin (1 + 1) → ℂ), P ∈ zeroSet p := by
  have hv : (![0, 1] : Fin (1 + 1) → ℂ) ≠ 0 := fun h => by
    have := congrFun h 1
    simp at this
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ (![0, 1] : Fin (1 + 1) → ℂ) hv
  refine ⟨Projectivization.mk ℂ ![0, 1] hv, ?_⟩
  show ∀ i, MvPolynomial.eval (Projectivization.mk ℂ ![0, 1] hv).rep (p i) = 0
  rw [← ha]
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;> simp [p]

lemma no_zero (k : ℕ) (Q : Projectivization ℂ (Fin (1 + 1) → ℂ))
    (hQ : Q ∈ zeroSet (q k)) : False := by
  have hQ' : ∀ i, MvPolynomial.eval Q.rep (q k i) = 0 := hQ
  have e0 : Q.rep 0 ^ 2 * Q.rep 1 = 0 := by simpa [q] using hQ' 0
  have e1 : Q.rep 0 * Q.rep 1 ^ 2 + c k * (Q.rep 0 + Q.rep 1) ^ 3 = 0 := by
    simpa [q] using hQ' 1
  have hc : c k ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have key : Q.rep 0 = 0 ∧ Q.rep 1 = 0 := by
    rcases mul_eq_zero.mp e0 with h | h
    · have h0 : Q.rep 0 = 0 := (pow_eq_zero_iff two_ne_zero).mp h
      rw [h0] at e1
      have : c k * Q.rep 1 ^ 3 = 0 := by linear_combination e1
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' hc
      · exact ⟨h0, (pow_eq_zero_iff (by norm_num : (3 : ℕ) ≠ 0)).mp h'⟩
    · rw [h] at e1
      have : c k * Q.rep 0 ^ 3 = 0 := by linear_combination e1
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' hc
      · exact ⟨(pow_eq_zero_iff (by norm_num : (3 : ℕ) ≠ 0)).mp h', h⟩
  apply Q.rep_nonzero
  funext j
  fin_cases j <;> first | exact key.1 | exact key.2 | simp [key.1, key.2]

theorem disproof : ¬ (type_of% @OMA.S_mo_211574.main) := by
  intro h
  obtain ⟨K, hK⟩ := h 1 3 2 p q hp hq linind conv 1 one_pos
  obtain ⟨P, hP⟩ := exP
  obtain ⟨Q, hQ, _⟩ := (hK (K + 1) (Nat.lt_succ_self K)).1 P hP
  exact no_zero _ Q hQ

end MO211574

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_211574.main) := MO211574.disproof
