import OMAStatements.S_mo_74165
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MvPolynomial OMA.S_mo_74165

private abbrev R := MvPolynomial (Fin 2) ℝ

private lemma irreducible_cubic :
    Irreducible (X 1 * (X 0 ^ 2 + X 2 ^ 2 + X 1 ^ 2 - 1) + X 0 ^ 2 - X 2 ^ 2 :
      MvPolynomial (Fin 3) ℝ) := by
  let z : R := X 0
  let y : R := X 1
  let a : R := z + 1
  let q : R := y ^ 2 + z * (z + 1)
  let c : R := (z - 1) * q
  let F : Polynomial R := Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X +
    Polynomial.C c
  let e := MvPolynomial.finSuccEquiv ℝ 1
  have prime_minus : Prime (z - 1) := by
    apply (MulEquiv.prime_iff e).mp
    simpa [e, z, MvPolynomial.finSuccEquiv_X_zero] using Polynomial.prime_X_sub_C (1 : MvPolynomial (Fin 1) ℝ)
  have prime_plus : Prime a := by
    apply (MulEquiv.prime_iff e).mp
    have hp := Polynomial.prime_X_sub_C (-1 : MvPolynomial (Fin 1) ℝ)
    simpa [e, a, z, MvPolynomial.finSuccEquiv_X_zero, sub_eq_add_neg] using hp
  have hlead : ¬ (z - 1) ∣ a := by
    rintro ⟨g, h⟩
    have hh := congrArg (eval ![1, 0]) h
    norm_num [a, z] at hh
  have hprim : ¬ a ∣ c := by
    rintro ⟨g, h⟩
    have hh := congrArg (eval ![-1, 1]) h
    norm_num [a, c, q, z, y] at hh
  have hconst : ¬ (z - 1) ^ 2 ∣ c := by
    rintro ⟨g, h⟩
    have hq : q = (z - 1) * g := mul_left_cancel₀ prime_minus.ne_zero <| by
      simpa [c, pow_two, mul_assoc] using h
    have hh := congrArg (eval ![1, 0]) hq
    norm_num [q, z, y] at hh
  have hdeg : F.natDegree = 2 := Polynomial.natDegree_quadratic prime_plus.ne_zero
  have hirr : Irreducible F := by
    apply Polynomial.irreducible_of_eisenstein_criterion (P := Ideal.span {z - 1})
    · exact Ideal.span_singleton_prime prime_minus.ne_zero |>.mpr prime_minus
    · rw [show F.leadingCoeff = a from Polynomial.leadingCoeff_quadratic prime_plus.ne_zero,
        Ideal.mem_span_singleton]
      exact hlead
    · intro k hk
      have hk' : k < 2 := hdeg ▸ Polynomial.coe_lt_degree.mp hk
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · rw [show F.coeff 0 = c by simp [F], Ideal.mem_span_singleton]
        exact dvd_mul_right _ _
      · simp [F, Polynomial.coeff_C_mul]
    · exact Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
    · rw [show F.coeff 0 = c by simp [F], Ideal.span_singleton_pow,
        Ideal.mem_span_singleton]
      exact hconst
    · rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
      intro r hr
      have hd := (Polynomial.C_dvd_iff_dvd_coeff _ _).mp hr
      have ha : r ∣ a := by simpa [F, Polynomial.coeff_C_mul] using hd 2
      have hc : r ∣ c := by simpa [F, Polynomial.coeff_C_mul] using hd 0
      obtain ⟨s, hs⟩ := ha
      rcases prime_plus.irreducible.isUnit_or_isUnit hs with hu | hu
      · exact hu
      · have har : a ∣ r := (hu.dvd_mul_right).mp (hs ▸ dvd_rfl)
        exact False.elim (hprim (dvd_trans har hc))
  apply (MulEquiv.irreducible_iff (MvPolynomial.finSuccEquiv ℝ 2)).mp
  convert hirr using 1
  simp only [map_sub, map_add, map_mul, map_pow, map_one, MvPolynomial.finSuccEquiv_X_zero]
  rw [show (1 : Fin 3) = Fin.succ (0 : Fin 2) by decide,
    show (2 : Fin 3) = Fin.succ (1 : Fin 2) by decide]
  simp only [MvPolynomial.finSuccEquiv_X_succ, F, a, z, y, c, q, map_add, map_mul, map_sub,
    map_pow, map_one, map_zero]
  ring

private lemma circle_zeros {v : Point} (hv : v ∈ Sphere 0 1) :
    v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
  simpa [Sphere, Fin.sum_univ_three, Matrix.cons_val_two] using hv

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_74165.main) := by
  intro h
  let f : MvPolynomial (Fin 3) ℝ :=
    X 1 * (X 0 ^ 2 + X 2 ^ 2 + X 1 ^ 2 - 1) + X 0 ^ 2 - X 2 ^ 2
  let p : Point := ![0, 1, 0]
  let b : Point := ![0, -1, 0]
  let c₁ := Circle 0 1 ![1, 0, -1]
  let c₂ := Circle 0 1 ![1, 0, 1]
  let c := Circle ![0, 1 / 2, 0] (1 / 2) ![0, 0, 1]
  have hnot : ¬ c ⊆ Sphere 0 1 := by
    intro hsubset
    have hzero : (0 : Point) ∈ c := by norm_num [c, Circle, Sphere, Fin.sum_univ_three, Matrix.cons_val_two]
    have := circle_zeros (hsubset hzero)
    norm_num [Matrix.cons_val_two] at this
  have hne₁ : c₁ ≠ c := fun he => hnot (he ▸ fun _ hx => hx.1)
  have hne₂ : c₂ ≠ c := fun he => hnot (he ▸ fun _ hx => hx.1)
  have hne : c₁ ≠ c₂ := by
    intro he
    let v : Point := ![2 / 3, 1 / 3, 2 / 3]
    have h₁ : v ∈ c₁ := by
      norm_num [c₁, v, Circle, Sphere, Fin.sum_univ_three, Matrix.cons_val_two]
    have h₂ : v ∈ c₂ := he ▸ h₁
    have heq := h₂.2
    norm_num [v, Fin.sum_univ_three, Matrix.cons_val_two] at heq
  have hnontriv : (({c₁, c₂, c} : Set (Set Point)) \ {c}).Nontrivial :=
    ⟨c₁, by simp [hne₁], c₂, by simp [hne₂], hne⟩
  have hb : b ≠ p := by
    intro he
    have := congrFun he 1
    norm_num [b, p] at this
  have hnorm1 : (![1, 0, -1] : Point) ≠ 0 := by
    intro he
    have := congrFun he 0
    norm_num [Matrix.cons_val_two] at this
  have hnorm2 : (![1, 0, 1] : Point) ≠ 0 := by
    intro he
    have := congrFun he 0
    norm_num [Matrix.cons_val_two] at this
  have hnorm3 : (![0, 0, 1] : Point) ≠ 0 := by
    intro he
    have := congrFun he 2
    norm_num [Matrix.cons_val_two] at this
  have he := h f irreducible_cubic p b 0 1 {c₁, c₂, c} c hb zero_lt_one
    (by simp) hnontriv ?_ ?_ hnot 1
  · norm_num [f, p, Derivation.leibniz, smul_eq_mul, pderiv_X_of_ne, pderiv_X_self,
      pderiv_pow, MvPolynomial.eval_X, Matrix.cons_val_two] at he
  · intro s hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl
    · refine ⟨⟨0, 1, _, zero_lt_one, hnorm1, rfl⟩, ?_, ?_⟩
      · norm_num [c₁, p, Circle, Sphere, Fin.sum_univ_three, Matrix.cons_val_two]
      · intro v hv
        have hplane : v 0 - v 2 = 0 := by
          simpa [c₁, Circle, Fin.sum_univ_three, Matrix.cons_val_two, sub_eq_add_neg] using hv.2
        have hsphere := circle_zeros hv.1
        simp only [f, map_mul, map_sub, map_add, map_pow, map_one, eval_X]
        rw [show v 0 = v 2 by linarith] at hsphere ⊢
        rw [show v 2 ^ 2 + v 2 ^ 2 + v 1 ^ 2 - 1 = 0 by linarith]
        ring
    · refine ⟨⟨0, 1, _, zero_lt_one, hnorm2, rfl⟩, ?_, ?_⟩
      · norm_num [c₂, p, Circle, Sphere, Fin.sum_univ_three, Matrix.cons_val_two]
      · intro v hv
        have hplane : v 0 + v 2 = 0 := by simpa [c₂, Circle, Fin.sum_univ_three, Matrix.cons_val_two] using hv.2
        have hsphere := circle_zeros hv.1
        simp only [f, map_mul, map_sub, map_add, map_pow, map_one, eval_X]
        rw [show v 0 = -v 2 by linarith] at hsphere ⊢
        rw [show (-v 2) ^ 2 + v 2 ^ 2 + v 1 ^ 2 - 1 = 0 by linarith]
        ring
    · refine ⟨⟨_, 1 / 2, _, by norm_num, hnorm3, rfl⟩, ?_, ?_⟩
      · norm_num [c, p, Circle, Sphere, Fin.sum_univ_three, Matrix.cons_val_two]
      · intro v hv
        have hplane : v 2 = 0 := by simpa [c, Circle, Fin.sum_univ_three, Matrix.cons_val_two] using hv.2
        have hsphere : v 0 ^ 2 + (v 1 - 1 / 2) ^ 2 + v 2 ^ 2 = (1 / 2) ^ 2 := by
          simpa [c, Sphere, Fin.sum_univ_three, Matrix.cons_val_two] using hv.1
        simp only [f, map_mul, map_sub, map_add, map_pow, map_one, eval_X]
        rw [hplane] at hsphere ⊢
        have hx : v 0 ^ 2 = v 1 - v 1 ^ 2 := by nlinarith
        rw [hx]
        ring
  · intro s hs
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with ⟨rfl | rfl | hc, hn⟩
    · exact ⟨by norm_num [c₁, b, Circle, Sphere, Fin.sum_univ_three, Matrix.cons_val_two], fun _ hx => hx.1⟩
    · exact ⟨by norm_num [c₂, b, Circle, Sphere, Fin.sum_univ_three, Matrix.cons_val_two], fun _ hx => hx.1⟩
    · exact False.elim (hn hc)
