import OMAStatements.S_mo_406662
import Mathlib

-- Proof: S(V_0) = k[u, l] with u = X 0 - X 1, l = X 0 + X 1 + X 2; the 3-cycle acts by u -> u - l, (0 1) by
-- u -> -u. Monic division by N = u^3 - l^2 u gives the translation invariants k[l][N]; the sign leaves k[l][N^2].
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_406662
open OMA.S_mo_406662

section core
open Polynomial
variable {R : Type} [CommRing R] [IsDomain R] [CharP R 3]

lemma two_ne : (2 : R) ≠ 0 := by
  intro h
  have := (CharP.cast_eq_zero_iff R 3 2).mp (by exact_mod_cast h)
  norm_num at this

lemma three_eq : (3 : R[X]) = 0 := by
  exact_mod_cast CharP.cast_eq_zero R[X] 3

lemma coeff_comp_negX (q : R[X]) (n : ℕ) :
    (q.comp (-X)).coeff n = (-1) ^ n * q.coeff n := by
  refine Polynomial.induction_on' q ?_ ?_
  · intro p q hp hq
    rw [add_comp, coeff_add, coeff_add, hp, hq, mul_add]
  · intro m a
    have h1 : (monomial m a).comp (-X : R[X]) = C (a * (-1) ^ m) * X ^ m := by
      rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, X_pow_comp, neg_pow, map_mul, map_pow,
        map_neg, map_one]
      ring
    rw [h1, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : n = m
    · subst h; simp [mul_comm]
    · simp [h, Ne.symm h]

lemma monicN (t : R) : (X ^ 3 - C t ^ 2 * X : R[X]).Monic := by
  monicity!

lemma natDegN (t : R) : (X ^ 3 - C t ^ 2 * X : R[X]).natDegree = 3 := by
  compute_degree!

lemma Ncomp_shift (t : R) :
    (X ^ 3 - C t ^ 2 * X : R[X]).comp (X - C t) = X ^ 3 - C t ^ 2 * X := by
  simp only [sub_comp, pow_comp, X_comp, mul_comp, C_comp]
  linear_combination (-(X ^ 2) * C t + X * C t ^ 2) * (three_eq (R := R))

lemma Ncomp_neg (t : R) : (X ^ 3 - C t ^ 2 * X : R[X]).comp (-X) = -(X ^ 3 - C t ^ 2 * X) := by
  simp only [sub_comp, pow_comp, X_comp, mul_comp, C_comp]
  ring

lemma comp_eq_zero_of {s M : R[X]} (hM : 0 < M.natDegree) (h : s.comp M = 0) : s = 0 := by
  rcases comp_eq_zero_iff.mp h with h | ⟨_, h⟩
  · exact h
  · exfalso
    rw [h, natDegree_C] at hM
    exact lt_irrefl 0 hM

lemma small_inv (t : R) (ht : t ≠ 0) (r : R[X]) (hr : r.degree < 3)
    (h : r.comp (X - C t) = r) : r = C (r.coeff 0) := by
  have hn : r.natDegree < 3 := by
    by_cases h0 : r = 0
    · simp [h0]
    · exact (natDegree_lt_iff_degree_lt h0).mpr hr
  have hr' := r.as_sum_range' 3 hn
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hr'
  have key : r.comp (X - C t) - r =
      C (r.coeff 2 * t ^ 2 - r.coeff 1 * t) + C (-(2 * r.coeff 2 * t)) * X := by
    conv_lhs => rw [hr']
    simp only [← C_mul_X_pow_eq_monomial, sub_comp, add_comp, mul_comp, C_comp, X_pow_comp,
      map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
    ring
  rw [h, sub_self] at key
  have e1 := congrArg (fun p => Polynomial.coeff p 1) key
  have e0 := congrArg (fun p => Polynomial.coeff p 0) key
  simp only [coeff_add, coeff_C_succ, coeff_C_mul, coeff_X_one, coeff_C_zero, coeff_X_zero,
    coeff_zero, zero_add, mul_one, mul_zero, add_zero] at e1 e0
  have hc : r.coeff 2 = 0 := by
    have h2 : (2 : R) * r.coeff 2 * t = 0 := by linear_combination e1
    rcases mul_eq_zero.mp h2 with h2 | h2
    · rcases mul_eq_zero.mp h2 with h2 | h2
      · exact absurd h2 two_ne
      · exact h2
    · exact absurd h2 ht
  have hb : r.coeff 1 = 0 := by
    have h2 : r.coeff 1 * t = 0 := by linear_combination e0 + t ^ 2 * hc
    rcases mul_eq_zero.mp h2 with h2 | h2
    · exact h2
    · exact absurd h2 ht
  conv_lhs => rw [hr']
  rw [hb, hc]
  simp

lemma inv_mem (t : R) (ht : t ≠ 0) : ∀ p : R[X], p.comp (X - C t) = p →
    ∃ q : R[X], p = q.comp (X ^ 3 - C t ^ 2 * X) := by
  intro p
  induction' hn : p.natDegree using Nat.strong_induction_on with n ih generalizing p
  intro hp
  have hN := monicN t
  have hNd : (X ^ 3 - C t ^ 2 * X : R[X]).degree = 3 := by
    rw [degree_eq_natDegree hN.ne_zero, natDegN]
    rfl
  have hdec := modByMonic_add_div p (X ^ 3 - C t ^ 2 * X)
  have hrdeg : (p %ₘ (X ^ 3 - C t ^ 2 * X)).degree < 3 := by
    rw [← hNd]
    exact degree_modByMonic_lt p hN
  have hcdeg : ((p %ₘ (X ^ 3 - C t ^ 2 * X)).comp (X - C t)).degree <
      (X ^ 3 - C t ^ 2 * X : R[X]).degree := by
    rw [hNd]
    by_cases h0 : p %ₘ (X ^ 3 - C t ^ 2 * X) = 0
    · rw [h0, zero_comp, degree_zero]
      exact WithBot.bot_lt_coe 3
    · have h1 : (p %ₘ (X ^ 3 - C t ^ 2 * X)).natDegree < 3 :=
        (natDegree_lt_iff_degree_lt h0).mpr hrdeg
      refine lt_of_le_of_lt degree_le_natDegree ?_
      rw [natDegree_comp, natDegree_X_sub_C, mul_one]
      exact_mod_cast h1
  have hinv : (p %ₘ (X ^ 3 - C t ^ 2 * X)).comp (X - C t) +
      (X ^ 3 - C t ^ 2 * X) * (p /ₘ (X ^ 3 - C t ^ 2 * X)).comp (X - C t) = p := by
    have := congrArg (fun s => s.comp (X - C t)) hdec
    simp only [add_comp, mul_comp, Ncomp_shift, hp] at this
    exact this
  obtain ⟨hq, hr⟩ := div_modByMonic_unique _ _ hN ⟨hinv, hcdeg⟩
  have hr2 := small_inv t ht _ hrdeg hr.symm
  by_cases hq0 : p /ₘ (X ^ 3 - C t ^ 2 * X) = 0
  · refine ⟨C ((p %ₘ (X ^ 3 - C t ^ 2 * X)).coeff 0), ?_⟩
    rw [C_comp, ← hr2]
    calc p = p %ₘ (X ^ 3 - C t ^ 2 * X) + (X ^ 3 - C t ^ 2 * X) * (p /ₘ (X ^ 3 - C t ^ 2 * X)) :=
          hdec.symm
      _ = p %ₘ (X ^ 3 - C t ^ 2 * X) := by rw [hq0, mul_zero, add_zero]
  · have h3 : ¬ p.degree < 3 := fun h =>
      hq0 ((divByMonic_eq_zero_iff hN).mpr (by rw [hNd]; exact h))
    have h3' : 3 ≤ p.natDegree := le_natDegree_of_coe_le_degree (not_lt.mp h3)
    have hlt : (p /ₘ (X ^ 3 - C t ^ 2 * X)).natDegree < n := by
      rw [natDegree_divByMonic _ hN, natDegN, ← hn]
      omega
    obtain ⟨q1, hq1⟩ := ih _ hlt _ rfl hq.symm
    refine ⟨C ((p %ₘ (X ^ 3 - C t ^ 2 * X)).coeff 0) + X * q1, ?_⟩
    rw [add_comp, mul_comp, X_comp, C_comp, ← hq1, ← hr2]
    exact hdec.symm

lemma even_of (q : R[X]) (h : q.comp (-X) = q) : ∃ q2 : R[X], q = q2.comp (X ^ 2) := by
  have hodd : ∀ n, ¬ 2 ∣ n → q.coeff n = 0 := by
    intro n hn
    have h1 := coeff_comp_negX q n
    rw [h] at h1
    have hodd : Odd n := Nat.odd_iff.mpr (by omega)
    rw [hodd.neg_one_pow] at h1
    have h2 : (2 : R) * q.coeff n = 0 := by linear_combination h1
    rcases mul_eq_zero.mp h2 with h2 | h2
    · exact absurd h2 two_ne
    · exact h2
  refine ⟨contract 2 q, ?_⟩
  have hx : (contract 2 q).comp (X ^ 2) = expand R 2 (contract 2 q) := by
    rw [coe_expand]
    rfl
  ext n
  rw [hx, coeff_expand two_pos]
  split_ifs with h2
  · rw [coeff_contract two_ne_zero, Nat.div_mul_cancel h2]
  · exact hodd n h2

lemma sign_step (t : R) (q : R[X])
    (h : (q.comp (X ^ 3 - C t ^ 2 * X)).comp (-X) = q.comp (X ^ 3 - C t ^ 2 * X)) :
    ∃ q2 : R[X], q.comp (X ^ 3 - C t ^ 2 * X) = q2.comp ((X ^ 3 - C t ^ 2 * X) ^ 2) := by
  rw [comp_assoc, Ncomp_neg] at h
  have h' : (q.comp (-X) - q).comp (X ^ 3 - C t ^ 2 * X) = 0 := by
    rw [sub_comp, comp_assoc, neg_comp, X_comp, h, sub_self]
  have h'' := comp_eq_zero_of (by rw [natDegN]; norm_num) h'
  obtain ⟨q2, hq2⟩ := even_of q (sub_eq_zero.mp h'')
  refine ⟨q2, ?_⟩
  rw [hq2, comp_assoc, pow_comp, X_comp]

end core

open Polynomial in
lemma comp_mem {k : Type} [Field k] (M q : Polynomial (MvPolynomial (Fin 1) k)) :
    q.comp M ∈ Algebra.adjoin k
      ({Polynomial.C (MvPolynomial.X 0), M} : Set (Polynomial (MvPolynomial (Fin 1) k))) := by
  have hC : ∀ a : MvPolynomial (Fin 1) k, (Polynomial.C a : Polynomial (MvPolynomial (Fin 1) k)) ∈
      Algebra.adjoin k ({Polynomial.C (MvPolynomial.X 0), M} :
        Set (Polynomial (MvPolynomial (Fin 1) k))) := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C c =>
      have : (Polynomial.C (MvPolynomial.C c) : Polynomial (MvPolynomial (Fin 1) k)) =
          algebraMap k _ c := by
        simp [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
      rw [this]
      exact Subalgebra.algebraMap_mem _ c
    | add a b ha hb =>
      rw [C_add]
      exact add_mem ha hb
    | mul_X a i ha =>
      rw [C_mul]
      refine mul_mem ha ?_
      have : i = 0 := Subsingleton.elim i 0
      subst this
      exact Algebra.subset_adjoin (Set.mem_insert _ _)
  refine Polynomial.induction_on' q ?_ ?_
  · intro p q hp hq
    rw [add_comp]
    exact add_mem hp hq
  · intro n a
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, X_pow_comp]
    exact mul_mem (hC a) (pow_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))) n)

open MvPolynomial in
lemma perm_inv {k : Type} [Field k] (g : MvPolynomial (Fin 3) k)
    (hsw : ∀ x y : Fin 3, x ≠ y → rename (Equiv.swap x y) g = g) (σ : Equiv.Perm (Fin 3)) :
    rename σ g = g := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul f x y hxy ih =>
    rw [Equiv.Perm.coe_mul, ← rename_rename, ih, hsw x y hxy]

open MvPolynomial in
theorem solution : ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 3],
    ∃ g1 g6 : MvPolynomial (Fin 3) k, g1.IsHomogeneous 1 ∧ g6.IsHomogeneous 6 ∧
      AlgebraicIndependent k ![g1, g6] ∧
      ∀ f : MvPolynomial (Fin 3) k,
        (f ∈ SV0 k ∧ ∀ σ : Equiv.Perm (Fin 3), rename σ f = f) ↔
          f ∈ Algebra.adjoin k {g1, g6} := by
  intro k _ _ _
  have h3 : (3 : MvPolynomial (Fin 3) k) = 0 := by
    exact_mod_cast CharP.cast_eq_zero (MvPolynomial (Fin 3) k) 3
  set g1 : MvPolynomial (Fin 3) k := X 0 + X 1 + X 2 with hg1
  set g6 : MvPolynomial (Fin 3) k := ((X 0 - X 1) * (X 1 - X 2) * (X 0 - X 2)) ^ 2 with hg6
  set θ : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 3) k :=
    aeval ![X 0 - X 1, X 0 + X 1 + X 2] with hθ
  set κ : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 2) k := aeval ![X 0, 0, X 1 - X 0] with hκ
  have hκθ : κ.comp θ = AlgHom.id k _ := by
    ext i
    fin_cases i <;> simp [hθ, hκ]
  have hθinj : Function.Injective θ := by
    refine Function.LeftInverse.injective (g := κ) (fun x => ?_)
    rw [← AlgHom.comp_apply, hκθ, AlgHom.id_apply]
  set e := finSuccEquiv k 1 with he
  set t : MvPolynomial (Fin 1) k := X 0 with htdef
  have ht : t ≠ 0 := X_ne_zero 0
  have he0 : e (X 0) = Polynomial.X := finSuccEquiv_X_zero
  have he1 : e (X 1) = Polynomial.C t := by
    show finSuccEquiv k 1 (X (Fin.succ 0)) = _
    exact finSuccEquiv_X_succ
  set M2 : MvPolynomial (Fin 2) k := (X 0 ^ 3 - X 1 ^ 2 * X 0) ^ 2 with hM2
  have heM2 : e M2 = (Polynomial.X ^ 3 - Polynomial.C t ^ 2 * Polynomial.X) ^ 2 := by
    simp [hM2, he0, he1]
  have hθ1 : θ (X 1) = g1 := by simp [hθ, hg1]
  have hθM2 : θ M2 = g6 := by
    simp only [hθ, hM2, hg6, map_pow, map_sub, map_mul, aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons]
    linear_combination
      (2 * ((X 0 - X 1) ^ 3 - (X 0 + X 1 + X 2) ^ 2 * (X 0 - X 1)) *
          (-(X 0) ^ 2 * X 1 - X 0 ^ 2 * X 2 + X 0 * X 1 ^ 2 + X 1 ^ 2 * X 2) -
        3 * (-(X 0) ^ 2 * X 1 - X 0 ^ 2 * X 2 + X 0 * X 1 ^ 2 + X 1 ^ 2 * X 2) ^ 2) * h3
  have g1mem : g1 ∈ SV0 k := by
    have : g1 = (X 0 - X 1) - (X 1 - X 2) := by
      rw [hg1]
      linear_combination (X 1 : MvPolynomial (Fin 3) k) * h3
    rw [this]
    exact sub_mem (Algebra.subset_adjoin (Set.mem_insert _ _))
      (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have g6mem : g6 ∈ SV0 k := by
    have ha : (X 0 - X 1 : MvPolynomial (Fin 3) k) ∈ SV0 k :=
      Algebra.subset_adjoin (Set.mem_insert _ _)
    have hb : (X 1 - X 2 : MvPolynomial (Fin 3) k) ∈ SV0 k :=
      Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hc : (X 0 - X 2 : MvPolynomial (Fin 3) k) ∈ SV0 k := by
      rw [show (X 0 - X 2 : MvPolynomial (Fin 3) k) = (X 0 - X 1) + (X 1 - X 2) by ring]
      exact add_mem ha hb
    rw [hg6]
    exact pow_mem (mul_mem (mul_mem ha hb) hc) 2
  have g1inv : ∀ σ : Equiv.Perm (Fin 3), rename σ g1 = g1 := by
    refine perm_inv g1 ?_
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [hg1, Equiv.swap_apply_def] <;> ring
  have g6inv : ∀ σ : Equiv.Perm (Fin 3), rename σ g6 = g6 := by
    refine perm_inv g6 ?_
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [hg6, Equiv.swap_apply_def] <;> ring
  refine ⟨g1, g6, ?_, ?_, ?_, ?_⟩
  · rw [hg1]
    exact ((isHomogeneous_X k 0).add (isHomogeneous_X k 1)).add (isHomogeneous_X k 2)
  · have h := (((isHomogeneous_X k (0 : Fin 3)).sub (isHomogeneous_X k 1)).mul
      ((isHomogeneous_X k 1).sub (isHomogeneous_X k 2))).mul
        ((isHomogeneous_X k 0).sub (isHomogeneous_X k 2)) |>.pow 2
    rw [hg6]
    simpa using h
  · rw [algebraicIndependent_iff_injective_aeval]
    have hcomp : aeval ![g1, g6] = θ.comp (aeval ![X 1, M2]) := by
      ext i
      fin_cases i
      · simp [hθ1]
      · simp [hθM2]
    rw [hcomp, AlgHom.coe_comp]
    refine hθinj.comp ?_
    have hβ : (e.toAlgHom.comp (aeval ![X 1, M2])) =
        ((Polynomial.aeval ((Polynomial.X ^ 3 - Polynomial.C t ^ 2 * Polynomial.X) ^ 2)).restrictScalars k).comp
          (e.toAlgHom.comp (rename (Equiv.swap (0 : Fin 2) 1))) := by
      ext i
      fin_cases i
      · simp [he1, Equiv.swap_apply_def]
      · simp [he0, heM2, Equiv.swap_apply_def]
    refine Function.Injective.of_comp (f := e) ?_
    have hinj : Function.Injective (e.toAlgHom.comp (aeval ![X 1, M2])) := by
      rw [hβ, AlgHom.coe_comp, AlgHom.coe_comp]
      refine Function.Injective.comp ?_ (Function.Injective.comp ?_ ?_)
      · intro a b hab
        have hab' : (a - b).comp ((Polynomial.X ^ 3 - Polynomial.C t ^ 2 * Polynomial.X) ^ 2) = 0 := by
          rw [Polynomial.sub_comp, Polynomial.comp_eq_aeval, Polynomial.comp_eq_aeval]
          simpa [sub_eq_zero] using hab
        exact sub_eq_zero.mp (comp_eq_zero_of (by rw [Polynomial.natDegree_pow, natDegN]; norm_num) hab')
      · exact e.injective
      · exact rename_injective _ (Equiv.injective _)
    exact hinj
  · intro f
    constructor
    · rintro ⟨hf, hinv⟩
      have hSV : SV0 k ≤ θ.range := by
        refine Algebra.adjoin_le ?_
        rintro x (rfl | rfl)
        · exact (AlgHom.mem_range θ).mpr ⟨X 0, by simp [hθ]⟩
        · refine (AlgHom.mem_range θ).mpr ⟨X 0 - X 1, ?_⟩
          simp only [hθ, map_sub, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons]
          linear_combination (-(X 1) : MvPolynomial (Fin 3) k) * h3
      obtain ⟨F, rfl⟩ := (AlgHom.mem_range θ).mp (hSV hf)
      set τs : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k := aeval ![-X 0, X 1] with hτs
      set τc : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k :=
        aeval ![X 0 - X 1, X 1] with hτc
      have s0 : (Equiv.swap (0 : Fin 3) 1) 0 = 1 := by decide
      have s1 : (Equiv.swap (0 : Fin 3) 1) 1 = 0 := by decide
      have s2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
      have c0 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) 0 = 1 := by decide
      have c1 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
      have c2 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) 2 = 0 := by decide
      have hs_comm : (rename (Equiv.swap (0 : Fin 3) 1)).comp θ = θ.comp τs := by
        refine MvPolynomial.algHom_ext (fun i => ?_)
        fin_cases i
        · simp only [AlgHom.comp_apply, hθ, hτs, aeval_X, rename_X, map_sub, map_add, map_neg,
            Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, s0, s1, s2]
          ring
        · simp only [AlgHom.comp_apply, hθ, hτs, aeval_X, rename_X, map_sub, map_add, map_neg,
            Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, s0, s1, s2]
          ring
      have hc_comm : (rename (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2)).comp θ =
          θ.comp τc := by
        refine MvPolynomial.algHom_ext (fun i => ?_)
        fin_cases i
        · simp only [AlgHom.comp_apply, hθ, hτc, aeval_X, rename_X, map_sub, map_add, map_neg,
            Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, c0, c1, c2]
          linear_combination (X 1 : MvPolynomial (Fin 3) k) * h3
        · simp only [AlgHom.comp_apply, hθ, hτc, aeval_X, rename_X, map_sub, map_add, map_neg,
            Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, c0, c1, c2]
          ring
      have hFs : τs F = F := hθinj (by
        rw [← AlgHom.comp_apply, ← hs_comm, AlgHom.comp_apply]
        exact hinv _)
      have hFc : τc F = F := hθinj (by
        rw [← AlgHom.comp_apply, ← hc_comm, AlgHom.comp_apply]
        exact hinv _)
      have hes : e (τs F) = (e F).comp (-Polynomial.X) := by
        have H : e.toAlgHom.comp τs =
            ((Polynomial.aeval (-Polynomial.X)).restrictScalars k).comp e.toAlgHom := by
          ext i
          fin_cases i
          · simp [hτs, he0]
          · simp [hτs, he1]
        have := congrArg (fun φ => φ F) H
        simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at this
        rw [Polynomial.comp_eq_aeval]
        exact this
      have hec : e (τc F) = (e F).comp (Polynomial.X - Polynomial.C t) := by
        have H : e.toAlgHom.comp τc =
            ((Polynomial.aeval (Polynomial.X - Polynomial.C t)).restrictScalars k).comp
              e.toAlgHom := by
          ext i
          fin_cases i
          · simp [hτc, he0, he1]
          · simp [hτc, he1]
        have := congrArg (fun φ => φ F) H
        simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at this
        rw [Polynomial.comp_eq_aeval]
        exact this
      have hps : (e F).comp (-Polynomial.X) = e F := by rw [← hes, hFs]
      have hpc : (e F).comp (Polynomial.X - Polynomial.C t) = e F := by rw [← hec, hFc]
      obtain ⟨q, hq⟩ := inv_mem t ht (e F) hpc
      obtain ⟨q2, hq2⟩ := sign_step t q (by rw [← hq]; exact hps)
      have hpmem : e F ∈ Algebra.adjoin k
          ({Polynomial.C t, (Polynomial.X ^ 3 - Polynomial.C t ^ 2 * Polynomial.X) ^ 2} :
            Set (Polynomial (MvPolynomial (Fin 1) k))) := by
        rw [hq, hq2]
        exact comp_mem _ _
      have hFmem : F ∈ Algebra.adjoin k ({X 1, M2} : Set (MvPolynomial (Fin 2) k)) := by
        have hmap := AlgHom.map_adjoin e.toAlgHom ({X 1, M2} : Set (MvPolynomial (Fin 2) k))
        rw [Set.image_pair] at hmap
        have hx1 : e.toAlgHom (X 1) = Polynomial.C t := he1
        have hx2 : e.toAlgHom M2 = (Polynomial.X ^ 3 - Polynomial.C t ^ 2 * Polynomial.X) ^ 2 := heM2
        rw [hx1, hx2] at hmap
        rw [← hmap] at hpmem
        obtain ⟨G, hG, hGe⟩ := Subalgebra.mem_map.mp hpmem
        have hGF : G = F := e.injective hGe
        rw [← hGF]
        exact hG
      have hfin : θ F ∈ (Algebra.adjoin k ({X 1, M2} : Set (MvPolynomial (Fin 2) k))).map θ :=
        Subalgebra.mem_map.mpr ⟨F, hFmem, rfl⟩
      rw [AlgHom.map_adjoin, Set.image_pair, hθ1, hθM2] at hfin
      exact hfin
    · intro hf
      constructor
      · refine Algebra.adjoin_le ?_ hf
        rintro x (rfl | rfl)
        · exact g1mem
        · exact g6mem
      · intro σ
        have hle : Algebra.adjoin k {g1, g6} ≤ AlgHom.equalizer (rename σ) (AlgHom.id k _) := by
          refine Algebra.adjoin_le ?_
          rintro x (rfl | rfl)
          · exact g1inv σ
          · exact g6inv σ
        exact hle hf

end OMA.P_mo_406662

theorem OMA.solution : type_of% @OMA.S_mo_406662.main := OMA.P_mo_406662.solution
