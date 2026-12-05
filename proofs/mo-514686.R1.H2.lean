import OMAReductions.R_mo_514686_R1
import Mathlib

/-! The product over all choices of quadratic roots is a rational polynomial in the center.
It is invariant under rotation of the center by a primitive root of unity. The sum of the
positive growth exponents of its factors bounds its degree. -/

open scoped BigOperators
open Finset Polynomial

namespace OMA.Mo514686H2

private noncomputable def branch {R : Type*} [CommRing R] {n : ℕ}
    (x : R) (s : Fin n → R) (b : Fin n → Bool) : R :=
  ∏ j, (x + if b j then -s j else s j)

private noncomputable def branchProduct {R : Type*} [CommRing R] {n : ℕ}
    (x : R) (s : Fin n → R) : R :=
  ∏ b : Fin n → Bool, ((2 : R) ^ n - branch x s b)

private lemma map_branchProduct {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (f : R →+* S) (x : R) (s : Fin n → R) :
    f (branchProduct x s) = branchProduct (f x) (f ∘ s) := by
  simp only [branchProduct, branch, map_prod, map_sub, map_pow, map_ofNat, map_add,
    Function.comp_apply]
  congr 1
  funext b
  congr 1
  apply Fintype.prod_congr
  intro j
  cases b j <;> simp

private lemma branchProduct_perm {R : Type*} [CommRing R] {n : ℕ}
    (x : R) (s : Fin n → R) (e : Equiv.Perm (Fin n)) :
    branchProduct x (s ∘ e) = branchProduct x s := by
  unfold branchProduct
  apply Fintype.prod_equiv (Equiv.piCongrLeft' (fun _ : Fin n => Bool) e)
  intro b
  congr 1
  unfold branch
  apply Fintype.prod_equiv e
  intro j
  simp [Equiv.piCongrLeft']

private lemma branchProduct_negAt {R : Type*} [CommRing R] {n : ℕ}
    (x : R) (s : Fin n → R) (i : Fin n) :
    branchProduct x (fun j => (if j = i then -1 else 1) * s j) = branchProduct x s := by
  unfold branchProduct
  apply Fintype.prod_equiv
    (Equiv.piCongrRight (fun j : Fin n => if j = i then Equiv.boolNot else Equiv.refl Bool))
  intro b
  congr 1
  apply Fintype.prod_congr
  intro j
  by_cases h : j = i
  · subst j
    cases hb : b i <;> simp [Equiv.piCongrRight, Equiv.boolNot, hb]
  · cases hb : b j <;> simp [Equiv.piCongrRight, h, hb]

private lemma coeff_diagonal {R : Type*} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) (a : Fin n → R) (d : Fin n →₀ ℕ) :
    (MvPolynomial.aeval (fun j => MvPolynomial.C (a j) * MvPolynomial.X j) p).coeff d =
      p.coeff d * d.prod (fun j k => a j ^ k) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial e r =>
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    simp only [mul_pow, Finsupp.prod_mul, ← map_pow, ← map_finsuppProd]
    rw [← mul_assoc, ← map_mul, ← MvPolynomial.monomial_eq]
    by_cases h : e = d <;> simp [MvPolynomial.coeff_monomial, h]
  | add p q hp hq => simp only [map_add, MvPolynomial.coeff_add, hp, hq, add_mul]

private noncomputable def raw (n : ℕ) : MvPolynomial (Fin n) ℚ[X] :=
  branchProduct (MvPolynomial.C X) MvPolynomial.X

private lemma raw_support_even {n : ℕ} (d : Fin n →₀ ℕ) (hd : d ∈ (raw n).support)
    (i : Fin n) : 2 ∣ d i := by
  let a : Fin n → ℚ[X] := fun j => if j = i then -1 else 1
  let f : MvPolynomial (Fin n) ℚ[X] →ₐ[ℚ[X]] MvPolynomial (Fin n) ℚ[X] :=
    MvPolynomial.aeval (fun j => MvPolynomial.C (a j) * MvPolynomial.X j)
  have hC : f (MvPolynomial.C X) = MvPolynomial.C X := MvPolynomial.aeval_C _ _
  have hX : f ∘ MvPolynomial.X = fun j => MvPolynomial.C (a j) * MvPolynomial.X j :=
    funext (MvPolynomial.aeval_X _)
  have hF : f (raw n) = raw n := by
    calc
      f (raw n) = branchProduct (f (MvPolynomial.C X)) (f ∘ MvPolynomial.X) :=
        map_branchProduct f.toRingHom _ _
      _ = raw n := by
        rw [hC, hX]
        simpa only [raw, a, apply_ite, map_neg, map_one] using
          branchProduct_negAt (MvPolynomial.C (X : ℚ[X])) MvPolynomial.X i
  have h := coeff_diagonal (raw n) a d
  change (f (raw n)).coeff d = _ at h
  have hprod : d.prod (fun j k => a j ^ k) = a i ^ d i :=
    Finsupp.prod_eq_single i (fun j _ hj => by simp [a, hj]) (by simp)
  rw [hF, hprod] at h
  have hne : (raw n).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  have hp : (-1 : ℚ[X]) ^ d i = 1 := by
    apply mul_left_cancel₀ hne
    simpa only [a, if_pos rfl, mul_one] using h.symm
  by_contra hn
  have ho : Odd (d i) := by
    obtain ⟨k, hk⟩ : ∃ k, d i = 2 * k + 1 := ⟨d i / 2, by omega⟩
    exact ⟨k, hk⟩
  rw [ho.neg_one_pow] at hp
  have h0 := congrArg (fun p : ℚ[X] => p.coeff 0) hp
  norm_num at h0

private lemma exists_expand_two {n : ℕ} (F : MvPolynomial (Fin n) ℚ[X])
    (heven : ∀ d ∈ F.support, ∀ i, 2 ∣ d i) :
    ∃ G : MvPolynomial (Fin n) ℚ[X], MvPolynomial.expand 2 G = F := by
  classical
  refine ⟨∑ d ∈ F.support, MvPolynomial.monomial (d.mapRange (· / 2) (by decide)) (F.coeff d), ?_⟩
  rw [map_sum]
  refine Eq.trans ?_ F.as_sum.symm
  apply Finset.sum_congr rfl
  intro d hd
  rw [MvPolynomial.expand_monomial]
  apply congrArg (fun t => MvPolynomial.monomial t (F.coeff d))
  ext i
  simpa [nsmul_eq_mul] using Nat.mul_div_cancel' (heven d hd i)

private lemma exists_symmetric_square (n : ℕ) :
    ∃ G : MvPolynomial (Fin n) ℚ[X], G.IsSymmetric ∧ MvPolynomial.expand 2 G = raw n := by
  obtain ⟨G, hg⟩ := exists_expand_two (raw n) raw_support_even
  refine ⟨G, ?_, hg⟩
  intro e
  apply MvPolynomial.expand_injective (by decide : 0 < 2)
  rw [← MvPolynomial.rename_expand, hg]
  have hC : MvPolynomial.rename e (MvPolynomial.C (X : ℚ[X])) = MvPolynomial.C X :=
    MvPolynomial.rename_C _ _
  have hX : (MvPolynomial.rename (R := ℚ[X]) e) ∘ MvPolynomial.X = MvPolynomial.X ∘ e :=
    funext (MvPolynomial.rename_X _)
  calc
    MvPolynomial.rename e (raw n) =
        branchProduct (MvPolynomial.rename e (MvPolynomial.C X))
          ((MvPolynomial.rename e) ∘ MvPolynomial.X) :=
      map_branchProduct (MvPolynomial.rename (R := ℚ[X]) e).toRingHom
        (MvPolynomial.C (X : ℚ[X])) MvPolynomial.X
    _ = raw n := by
      rw [hC, hX]
      exact branchProduct_perm (MvPolynomial.C (X : ℚ[X])) MvPolynomial.X e

private noncomputable def specialize {n : ℕ} (x : ℂ) (z : Fin n → ℂ) :
    MvPolynomial (Fin n) ℚ[X] →+* ℂ :=
  MvPolynomial.eval₂Hom (aeval x).toRingHom z

@[local simp] private lemma specialize_C {n : ℕ} (x : ℂ) (z : Fin n → ℂ) (p : ℚ[X]) :
    specialize x z (MvPolynomial.C p) = aeval x p :=
  MvPolynomial.eval₂Hom_C _ _ _

@[local simp] private lemma specialize_X {n : ℕ} (x : ℂ) (z : Fin n → ℂ) (j : Fin n) :
    specialize x z (MvPolynomial.X j) = z j :=
  MvPolynomial.eval₂Hom_X' _ _ _

private lemma specialize_aeval {n : ℕ} (x : ℂ) (z : Fin n → ℂ)
    (f : Fin n → MvPolynomial (Fin n) ℚ[X]) (p : MvPolynomial (Fin n) ℚ[X]) :
    specialize x z (MvPolynomial.aeval f p) =
      specialize x (fun j => specialize x z (f j)) p := by
  rw [MvPolynomial.aeval_eq_eval₂Hom, ← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom]
  have hc : (specialize x z).comp (algebraMap ℚ[X] (MvPolynomial (Fin n) ℚ[X])) =
      (aeval x).toRingHom := by
    apply RingHom.ext
    intro r
    simp [MvPolynomial.algebraMap_eq]
  rw [hc]
  rfl

private lemma esymm_rootsOfUnity {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (hn : 0 < n) (k : ℕ) (hk : k ≤ n) :
    ((univ : Finset (Fin n)).val.map (fun j : Fin n => ζ ^ (j : ℕ))).esymm k =
      (-1) ^ k * ((X ^ n - C 1 : ℂ[X]).coeff (n - k)) := by
  let z : Fin n → ℂ := fun j => ζ ^ (j : ℕ)
  change ((univ : Finset (Fin n)).val.map z).esymm k = _
  have hc : ((univ : Finset (Fin n)).val.map z).card = n := by simp
  have hp : (X ^ n - C 1 : ℂ[X]) = ∏ j : Fin n, (X - C (z j)) := by
    rw [Fin.prod_univ_eq_prod_range (fun j => X - C (ζ ^ j))]
    simpa using X_pow_sub_C_eq_prod hζ hn (one_pow n : (1 : ℂ) ^ n = 1)
  have h := ((univ : Finset (Fin n)).val.map z).prod_X_sub_C_coeff
    (k := n - k) (by rw [hc]; omega)
  rw [hc, Nat.sub_sub_self hk, Multiset.map_map] at h
  change (∏ j : Fin n, (X - C (z j))).coeff (n - k) =
    (-1) ^ k * ((univ : Finset (Fin n)).val.map z).esymm k at h
  rw [← hp] at h
  change _ = _ * (X ^ n - C 1 : ℂ[X]).coeff (n - k)
  rw [h, ← mul_assoc, ← mul_pow]
  norm_num

/-- The product over all choices of signs is a rational polynomial in the center
of the quadratic pairs when their constant terms run through the roots of unity. -/
private lemma exists_branch_polynomial {n : ℕ} (hn : 0 < n) :
    ∃ Q : ℚ[X], ∀ (ζ : ℂ), IsPrimitiveRoot ζ n → ∀ (x : ℂ) (s : Fin n → ℂ),
      (∀ j, s j ^ 2 = x ^ 2 - ζ ^ (j : ℕ)) → aeval x Q = branchProduct x s := by
  obtain ⟨G, hG, hsq⟩ := exists_symmetric_square n
  let shift (j : Fin n) : MvPolynomial (Fin n) ℚ[X] := MvPolynomial.C (X ^ 2) - MvPolynomial.X j
  let T := MvPolynomial.aeval shift G
  have hT : T.IsSymmetric := by
    intro e
    change (MvPolynomial.rename e) (MvPolynomial.aeval shift G) = T
    rw [MvPolynomial.comp_aeval_apply]
    have he (j : Fin n) : MvPolynomial.rename e (shift j) = shift (e j) := by
      simp only [shift, map_sub, MvPolynomial.rename_C, MvPolynomial.rename_X]
    simp_rw [he]
    change MvPolynomial.aeval (shift ∘ e) G = T
    rw [← MvPolynomial.aeval_rename, hG e]
  obtain ⟨H, hH⟩ := MvPolynomial.esymmAlgHom_surjective (σ := Fin n) (R := ℚ[X])
    (show Fintype.card (Fin n) ≤ n by simp) ⟨T, hT⟩
  let v (i : Fin n) : MvPolynomial (Fin n) ℚ[X] := MvPolynomial.esymm (Fin n) ℚ[X] (i.val + 1)
  have hHv : MvPolynomial.aeval v H = T := by
    rw [← MvPolynomial.esymmAlgHom_apply, hH]
  let c (i : Fin n) : ℚ[X] :=
    C ((-1) ^ (i.val + 1) * (X ^ n - C 1 : ℚ[X]).coeff (n - (i.val + 1)))
  refine ⟨MvPolynomial.aeval c H, fun ζ hζ x s hs => ?_⟩
  let z : Fin n → ℂ := fun j => ζ ^ (j : ℕ)
  have hcoeff (i : Fin n) : aeval x (c i) = specialize x z (v i) := by
    have hsym : specialize x z (v i) = ((univ : Finset (Fin n)).val.map z).esymm (i.val + 1) := by
      rw [← MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin n) ℂ (i.val + 1) z]
      simp only [v, MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.aeval_X, specialize_X]
    rw [hsym, esymm_rootsOfUnity hζ hn (i.val + 1) i.isLt]
    have hpmap : (X ^ n - C 1 : ℚ[X]).map (algebraMap ℚ ℂ) = X ^ n - C 1 := by simp
    have hc' := congrArg (fun p : ℂ[X] => p.coeff (n - (i.val + 1))) hpmap
    change ((X ^ n - C 1 : ℚ[X]).map (algebraMap ℚ ℂ)).coeff _ = _ at hc'
    rw [coeff_map] at hc'
    simp only [c, aeval_C, map_mul, map_pow, map_neg, map_one]
    exact congrArg (fun a => (-1 : ℂ) ^ (i.val + 1) * a) hc'
  calc
    aeval x (MvPolynomial.aeval c H) =
        specialize x (fun i => aeval x (c i)) H := by
      rw [MvPolynomial.aeval_eq_eval₂Hom]
      change (aeval x).toRingHom ((MvPolynomial.eval₂Hom _ _) H) = _
      rw [← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom]
      rfl
    _ = specialize x z T := by
      rw [← hHv, specialize_aeval]
      simp_rw [hcoeff]
    _ = specialize x (fun j => s j ^ 2) G := by
      rw [show T = MvPolynomial.aeval shift G from rfl, specialize_aeval]
      simp only [shift, map_sub, specialize_X, specialize_C, map_pow, aeval_X]
      simp_rw [hs]
      rfl
    _ = branchProduct x s := by
      have he : specialize x s (MvPolynomial.expand 2 G) =
          specialize x (fun j => s j ^ 2) G :=
        MvPolynomial.eval₂_expand 2 (aeval x).toRingHom s G
      rw [← he]
      rw [hsq, raw, map_branchProduct]
      rw [show (specialize x s) ∘ MvPolynomial.X = s from funext (specialize_X x s)]
      simp only [specialize_C, aeval_X]

private lemma exists_square_roots {n : ℕ} (ζ x : ℂ) :
    ∃ s : Fin n → ℂ, ∀ j, s j ^ 2 = x ^ 2 - ζ ^ (j : ℕ) := by
  choose s hs using fun j : Fin n =>
    IsAlgClosed.exists_pow_nat_eq (x ^ 2 - ζ ^ (j : ℕ)) (n := 2) (by decide)
  exact ⟨s, hs⟩

private lemma branchProduct_scale {n : ℕ} (ζ x : ℂ) (hζ : ζ ^ n = 1) (s : Fin n → ℂ) :
    branchProduct (ζ * x) (fun j => ζ * s j) = branchProduct x s := by
  unfold branchProduct
  apply Fintype.prod_congr
  intro b
  congr 1
  unfold branch
  have hh (j : Fin n) : ζ * x + (if b j then -(ζ * s j) else ζ * s j) =
      ζ * (x + (if b j then -s j else s j)) := by
    cases b j <;> simp [mul_add]
  simp_rw [hh]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, hζ, one_mul]

private lemma branch_polynomial_rotation {n : ℕ} (hn : 2 < n) (Q : ℚ[X])
    (hQ : ∀ (ζ : ℂ), IsPrimitiveRoot ζ n → ∀ (x : ℂ) (s : Fin n → ℂ),
      (∀ j, s j ^ 2 = x ^ 2 - ζ ^ (j : ℕ)) → aeval x Q = branchProduct x s)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (x : ℂ) :
    aeval (ζ * x) Q = aeval x Q := by
  have : NeZero n := ⟨by omega⟩
  let e := Equiv.addRight (2 : Fin n)
  have he (j : Fin n) : ζ ^ (e j : ℕ) = ζ ^ 2 * ζ ^ (j : ℕ) := by
    change ζ ^ ((j + (2 : Fin n) : Fin n) : ℕ) = _
    have htwo : ((2 : Fin n) : ℕ) = 2 := by
      change ((2 : ℕ) % n) = 2
      exact Nat.mod_eq_of_lt hn
    rw [Fin.val_add, htwo, ← pow_eq_pow_mod _ hζ.pow_eq_one, pow_add, mul_comm]
  obtain ⟨s, hs⟩ := exists_square_roots (n := n) ζ x
  let t (j : Fin n) := ζ * s (e.symm j)
  have ht (j : Fin n) : t j ^ 2 = (ζ * x) ^ 2 - ζ ^ (j : ℕ) := by
    have hej := he (e.symm j)
    rw [e.apply_symm_apply j] at hej
    simp only [t, mul_pow, hs, mul_sub, hej]
  have hte : t ∘ e = fun j => ζ * s j := by
    funext j
    simp [t]
  rw [hQ ζ hζ _ t ht, hQ ζ hζ _ s hs, ← branchProduct_perm (ζ * x) t e, hte]
  exact branchProduct_scale ζ x hζ.pow_eq_one s

private lemma branch_polynomial_expand {n : ℕ} (hn : 2 < n) (Q : ℚ[X])
    (hQ : ∀ (ζ : ℂ), IsPrimitiveRoot ζ n → ∀ (x : ℂ) (s : Fin n → ℂ),
      (∀ j, s j ^ 2 = x ^ 2 - ζ ^ (j : ℕ)) → aeval x Q = branchProduct x s) :
    expand ℚ n (contract n Q) = Q := by
  let ζ := Complex.exp (2 * ↑Real.pi * Complex.I / ↑n)
  have hn0 : n ≠ 0 := by omega
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn0
  let Qc := Q.map (algebraMap ℚ ℂ)
  have hfix : Qc.comp (C ζ * X) = Qc := by
    apply Polynomial.funext
    intro x
    simp only [eval_comp, eval_mul, eval_C, eval_X]
    simp only [Qc, ← eval₂_eq_eval_map, ← aeval_def]
    exact branch_polynomial_rotation hn Q hQ hζ x
  have hdiv (k : ℕ) (hk : Q.coeff k ≠ 0) : n ∣ k := by
    have hc := congrArg (fun p : ℂ[X] => p.coeff k) hfix
    change (Qc.comp (C ζ * X)).coeff k = Qc.coeff k at hc
    rw [comp_C_mul_X_coeff] at hc
    have hne : Qc.coeff k ≠ 0 := by simpa [Qc] using hk
    apply (hζ.pow_eq_one_iff_dvd k).mp
    exact mul_left_cancel₀ hne (hc.trans (mul_one _).symm)
  ext k
  rw [coeff_expand (by omega : 0 < n)]
  by_cases hk : n ∣ k
  · rw [if_pos hk, coeff_contract hn0, Nat.div_mul_cancel hk]
  · rw [if_neg hk]
    exact (not_ne_iff.mp (mt (hdiv k) hk)).symm

private def positiveSet {n : ℕ} (b : Fin n → Bool) : Finset (Fin n) :=
  univ.filter (fun j => b j = true)

private def choicesEquiv (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun := positiveSet
  invFun := fun s j => decide (j ∈ s)
  left_inv b := by
    funext j
    cases hb : b j <;> simp [positiveSet, hb]
  right_inv s := by
    ext j
    simp [positiveSet]

private def branchExponent {n : ℕ} (b : Fin n → Bool) : ℕ :=
  (positiveSet b).card - (n - (positiveSet b).card)

private lemma sum_branch_by_card (n : ℕ) (f : ℕ → ℕ) :
    (∑ b : Fin n → Bool, f (positiveSet b).card) =
      ∑ k ∈ range (n + 1), n.choose k * f k := by
  classical
  calc
    (∑ b : Fin n → Bool, f (positiveSet b).card) =
      ∑ s : Finset (Fin n), f s.card :=
        Fintype.sum_equiv (choicesEquiv n) _ _ (fun _ => rfl)
    _ = ∑ k ∈ range (n + 1), ∑ s : Finset (Fin n) with s.card = k, f s.card := by
      symm
      exact sum_fiberwise_of_maps_to
        (fun s _ => mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ s))) _
    _ = ∑ k ∈ range (n + 1), n.choose k * f k := by
      apply sum_congr rfl
      intro k _
      calc
        (∑ s : Finset (Fin n) with s.card = k, f s.card) =
            ∑ _s : Finset (Fin n) with _s.card = k, f k := by
          apply sum_congr rfl
          intro s hs
          rw [(mem_filter.mp hs).2]
        _ = n.choose k * f k := by
          have hp : (univ.filter fun s : Finset (Fin n) => s.card = k) =
              (univ : Finset (Fin n)).powersetCard k := by
            ext s
            simp
          rw [hp, sum_const, smul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]

private lemma weighted_binomial (N j : ℕ) (h : N + 1 - (j + 1) ≤ j + 1) :
    (↑((N + 1).choose (j + 1) * ((j + 1) - (N + 1 - (j + 1)))) : ℤ) =
      ((N : ℤ) + 1) * ((N.choose j : ℤ) - (N.choose (j + 1) : ℤ)) := by
  have ha : (↑((N + 1) * N.choose j) : ℤ) = ↑((N + 1).choose (j + 1) * (j + 1)) :=
    congrArg Int.ofNat (Nat.add_one_mul_choose_eq N j)
  have hb : (↑(N.choose (j + 1) * (N + 1)) : ℤ) =
      ↑((N + 1).choose (j + 1) * (N + 1 - (j + 1))) :=
    congrArg Int.ofNat (Nat.choose_mul_succ_eq N (j + 1))
  have h' : N - j ≤ j + 1 := by omega
  simp only [Nat.add_sub_add_right, Nat.cast_sub h', Nat.cast_mul, Nat.cast_add, Nat.cast_one] at *
  linear_combination -ha + hb

/-- On the upper half of the binomial distribution, the degree contributions
telescope to a single central binomial coefficient. -/
private lemma sum_branchExponent (m : ℕ) :
    (∑ b : Fin (2 * m + 1) → Bool, branchExponent b) =
      (2 * m + 1) * (2 * m).choose m := by
  let n := 2 * m + 1
  let f (k : ℕ) := n.choose k * (k - (n - k))
  change (∑ b : Fin n → Bool, ((positiveSet b).card - (n - (positiveSet b).card))) = _
  rw [sum_branch_by_card n (fun k => k - (n - k))]
  change (∑ k ∈ range (n + 1), f k) = n * (2 * m).choose m
  rw [← sum_range_add_sum_Ico _ (show m + 1 ≤ n + 1 by dsimp [n]; omega)]
  have hzero : ∑ k ∈ range (m + 1), f k = 0 := by
    apply sum_eq_zero
    intro k hk
    have := mem_range.mp hk
    have hz : k - (n - k) = 0 := by dsimp [n]; omega
    simp [f, hz]
  rw [hzero, zero_add, ← sum_Ico_add' f m n 1]
  apply Int.ofNat_inj.mp
  push_cast only [Nat.cast_sum, Nat.cast_mul]
  let g (j : ℕ) : ℤ := -((2 * m).choose j : ℤ)
  calc
    (∑ j ∈ Ico m n, (f (j + 1) : ℤ)) =
        ∑ j ∈ Ico m n, (n : ℤ) * (g (j + 1) - g j) := by
      apply sum_congr rfl
      intro j hj
      have hm := (mem_Ico.mp hj).1
      have h := weighted_binomial (2 * m) j (by omega)
      simpa only [f, g, n, Nat.cast_add, Nat.cast_one, sub_neg_eq_add, add_comm,
        ← sub_eq_add_neg] using h
    _ = (n : ℤ) * (2 * m).choose m := by
      rw [← mul_sum, sum_Ico_sub g (show m ≤ n by dsimp [n]; omega)]
      simp [g, n]

private lemma exists_bounded_square_roots {n : ℕ} (hn : 0 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (x : ℝ) (hx : 1 ≤ x) :
    ∃ s : Fin n → ℂ, (∀ j, s j ^ 2 = (x : ℂ) ^ 2 - ζ ^ (j : ℕ)) ∧
      (∀ j, ‖(x : ℂ) - s j‖ ≤ 3 * x) ∧ (∀ j, ‖(x : ℂ) + s j‖ ≤ x⁻¹) := by
  have hx0 : 0 < x := by linarith
  have hz : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one hn.ne'
  obtain ⟨a, ha⟩ := exists_square_roots (n := n) ζ (x : ℂ)
  let s (j : Fin n) : ℂ := if x ≤ ‖(x : ℂ) - a j‖ then a j else -a j
  have hs (j : Fin n) : s j ^ 2 = (x : ℂ) ^ 2 - ζ ^ (j : ℕ) := by
    unfold s
    split_ifs <;> simp [ha]
  have hlarge (j : Fin n) : x ≤ ‖(x : ℂ) - s j‖ := by
    unfold s
    split_ifs with h
    · exact h
    · rw [sub_neg_eq_add]
      have hsum : ‖((x : ℂ) - a j) + ((x : ℂ) + a j)‖ = 2 * x := by
        rw [show (x : ℂ) - a j + ((x : ℂ) + a j) = (↑(2 * x) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have := norm_add_le ((x : ℂ) - a j) ((x : ℂ) + a j)
      rw [hsum] at this
      linarith
  have hsmall (j : Fin n) : ‖(x : ℂ) + s j‖ ≤ x⁻¹ := by
    have hprod : ‖(x : ℂ) + s j‖ * ‖(x : ℂ) - s j‖ = 1 := by
      rw [← norm_mul, show ((x : ℂ) + s j) * ((x : ℂ) - s j) = ζ ^ (j : ℕ) by
        calc
          _ = (x : ℂ) ^ 2 - s j ^ 2 := by ring
          _ = _ := by rw [hs]; ring,
        norm_pow, hz, one_pow]
    have h := mul_le_mul_of_nonneg_left (hlarge j) (norm_nonneg ((x : ℂ) + s j))
    rw [hprod] at h
    rw [← one_div]
    exact (le_div_iff₀ hx0).2 h
  refine ⟨s, hs, fun j => ?_, hsmall⟩
  have hnorm : ‖(2 : ℂ) * (x : ℂ)‖ = 2 * x := by
    simp [Real.norm_of_nonneg hx0.le]
  calc
    ‖(x : ℂ) - s j‖ = ‖(2 : ℂ) * (x : ℂ) - ((x : ℂ) + s j)‖ := by
      rw [show (2 : ℂ) * (x : ℂ) - ((x : ℂ) + s j) = (x : ℂ) - s j by ring]
    _ ≤ ‖(2 : ℂ) * (x : ℂ)‖ + ‖(x : ℂ) + s j‖ := norm_sub_le _ _
    _ ≤ 3 * x := by
      rw [hnorm]
      linarith [hsmall j, inv_le_one_of_one_le₀ hx]

private lemma norm_branch_le {n : ℕ} (x : ℝ) (hx : 1 ≤ x) (s : Fin n → ℂ)
    (hlarge : ∀ j, ‖(x : ℂ) - s j‖ ≤ 3 * x) (hsmall : ∀ j, ‖(x : ℂ) + s j‖ ≤ x⁻¹)
    (b : Fin n → Bool) :
    ‖branch (x : ℂ) s b‖ ≤ (3 : ℝ) ^ n * x ^ branchExponent b := by
  let k := (positiveSet b).card
  have hk : k ≤ n := by simpa using card_le_univ (positiveSet b)
  have hx0 : 0 < x := by linarith
  have hc : #(univ.filter fun j : Fin n => ¬b j = true) = n - k := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun j => b j = true)
    rw [card_univ, Fintype.card_fin] at h
    change k + _ = n at h
    omega
  calc
    ‖branch (x : ℂ) s b‖ = ∏ j, ‖(x : ℂ) + (if b j then -s j else s j)‖ := by
      rw [branch, norm_prod]
    _ ≤ ∏ j, if b j = true then 3 * x else x⁻¹ := by
      apply prod_le_prod (fun j _ => norm_nonneg _)
      intro j _
      cases hb : b j
      · simpa only [hb, Bool.false_eq_true, if_false] using hsmall j
      · simpa only [hb, if_true, sub_eq_add_neg] using hlarge j
    _ = (3 * x) ^ k * (x⁻¹) ^ (n - k) := by
      rw [prod_ite, prod_const, prod_const, hc]
      rfl
    _ = (3 : ℝ) ^ k * x ^ ((k : ℤ) - ((n - k : ℕ) : ℤ)) := by
      rw [mul_pow, mul_assoc, sub_eq_add_neg, zpow_add₀ hx0.ne', zpow_neg, zpow_natCast,
        zpow_natCast, inv_pow]
    _ ≤ (3 : ℝ) ^ n * x ^ branchExponent b := by
      have hh : (k : ℤ) - ((n - k : ℕ) : ℤ) ≤ (branchExponent b : ℤ) := by
        change (k : ℤ) - ((n - k : ℕ) : ℤ) ≤ ((k - (n - k) : ℕ) : ℤ)
        omega
      exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hk)
        (by simpa only [zpow_natCast] using zpow_le_zpow_right₀ hx hh)
        (by positivity) (by positivity)

private lemma norm_branchProduct_le {n : ℕ} (x : ℝ) (hx : 1 ≤ x) (s : Fin n → ℂ)
    (hlarge : ∀ j, ‖(x : ℂ) - s j‖ ≤ 3 * x) (hsmall : ∀ j, ‖(x : ℂ) + s j‖ ≤ x⁻¹) :
    ‖branchProduct (x : ℂ) s‖ ≤
      ((2 : ℝ) ^ n + 3 ^ n) ^ Fintype.card (Fin n → Bool) *
        x ^ (∑ b : Fin n → Bool, branchExponent b) := by
  have hfactor (b : Fin n → Bool) : ‖(2 : ℂ) ^ n - branch (x : ℂ) s b‖ ≤
      ((2 : ℝ) ^ n + 3 ^ n) * x ^ branchExponent b := by
    calc
      _ ≤ ‖(2 : ℂ) ^ n‖ + ‖branch (x : ℂ) s b‖ := norm_sub_le _ _
      _ ≤ (2 : ℝ) ^ n + 3 ^ n * x ^ branchExponent b := by
        simpa [norm_pow] using add_le_add_left (norm_branch_le x hx s hlarge hsmall b) ((2 : ℝ) ^ n)
      _ ≤ _ := by
        rw [add_mul]
        exact add_le_add (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hx)) le_rfl
  rw [branchProduct, norm_prod]
  calc
    _ ≤ ∏ b : Fin n → Bool, (((2 : ℝ) ^ n + 3 ^ n) * x ^ branchExponent b) :=
      prod_le_prod (fun _ _ => norm_nonneg _) (fun b _ => hfactor b)
    _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, prod_pow_eq_pow_sum]

private lemma degree_bound_of_growth (Q : ℚ[X]) (K : ℝ) (D : ℕ)
    (h : ∀ x : ℝ, 1 ≤ x → ‖aeval (x : ℂ) Q‖ ≤ K * x ^ D) : Q.natDegree ≤ D := by
  let P := Q.map (algebraMap ℚ ℝ)
  by_contra! hdeg
  have hp : (X ^ D : ℝ[X]).natDegree < P.natDegree := by
    simpa [P] using hdeg
  have ht := abs_div_tendsto_atTop_atTop_of_degree_gt P (X ^ D)
    (degree_lt_degree hp) (pow_ne_zero _ X_ne_zero)
  obtain ⟨x, hbig, hx⟩ :=
    ((Filter.tendsto_atTop.mp ht (K + 1)).and (Filter.eventually_ge_atTop (1 : ℝ))).exists
  have hxD : 0 < x ^ D := pow_pos (by linarith) _
  have hxQ := h x hx
  have he : (↑(P.eval x) : ℂ) = aeval (x : ℂ) Q :=
    (Polynomial.ofReal_eval (K := ℂ) P x).trans (Polynomial.aeval_map_algebraMap ℝ (x : ℂ) Q)
  rw [← he, Complex.norm_real, Real.norm_eq_abs] at hxQ
  rw [eval_pow, eval_X, abs_div, abs_of_pos hxD] at hbig
  have hsmall := (div_le_iff₀ hxD).2 hxQ
  linarith

private lemma branch_polynomial_nonzero {n : ℕ} (hn : 0 < n) (Q : ℚ[X])
    (hQ : ∀ (ζ : ℂ), IsPrimitiveRoot ζ n → ∀ (x : ℂ) (s : Fin n → ℂ),
      (∀ j, s j ^ 2 = x ^ 2 - ζ ^ (j : ℕ)) → aeval x Q = branchProduct x s) : Q ≠ 0 := by
  let ζ := Complex.exp (2 * ↑Real.pi * Complex.I / ↑n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
  have hz : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one hn.ne'
  obtain ⟨s, hs⟩ := exists_square_roots (n := n) ζ 0
  have hnorm (j : Fin n) : ‖s j‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : 2 ≠ 0)).mp
    rw [← norm_pow, hs]
    simp [norm_pow, hz]
  have hne : branchProduct (0 : ℂ) s ≠ 0 := by
    rw [branchProduct, prod_ne_zero_iff]
    intro b _ hzero
    have hc : ‖branch (0 : ℂ) s b‖ = 1 := by
      rw [branch, norm_prod]
      have hterm (j : Fin n) : ‖(0 : ℂ) + (if b j then -s j else s j)‖ = 1 := by
        cases b j <;> simp [hnorm]
      simp_rw [hterm]
      simp
    have hh := congrArg (fun z : ℂ => ‖z‖) (sub_eq_zero.mp hzero)
    rw [norm_pow, hc] at hh
    have htwo : 1 < (2 : ℝ) ^ n := one_lt_pow₀ (by norm_num) hn.ne'
    exact htwo.ne' (by simpa using hh)
  intro hzero
  apply hne
  rw [← hQ ζ hζ 0 s hs, hzero, map_zero]

private lemma branch_polynomial_root {n : ℕ} (Q : ℚ[X])
    (hQ : ∀ (ζ : ℂ), IsPrimitiveRoot ζ n → ∀ (x : ℂ) (s : Fin n → ℂ),
      (∀ j, s j ^ 2 = x ^ 2 - ζ ^ (j : ℕ)) → aeval x Q = branchProduct x s)
    (x ζ : ℂ) (hζ : IsPrimitiveRoot ζ n) (w : Fin n → ℂ)
    (hw : ∀ j, (w j) ^ 2 - 2 * x * w j + ζ ^ (j : ℕ) = 0)
    (hp : (∏ j, w j) = 2 ^ n) : aeval x Q = 0 := by
  let s (j : Fin n) := w j - x
  have hs (j : Fin n) : s j ^ 2 = x ^ 2 - ζ ^ (j : ℕ) := by
    change (w j - x) ^ 2 = _
    linear_combination hw j
  rw [hQ ζ hζ x s hs, branchProduct]
  apply Finset.prod_eq_zero (i := fun _ => false) (mem_univ _)
  simp [branch, s, hp]

private theorem prove : OMA.R_mo_514686_R1.H2 := by
  intro n hnodd hn
  have hn2 : 2 < n := by obtain ⟨m, hm⟩ := hnodd; omega
  have hnpos : 0 < n := by omega
  let d := (n - 1).choose ((n - 1) / 2)
  obtain ⟨Q, hQ⟩ := exists_branch_polynomial hnpos
  have hsum : (∑ b : Fin n → Bool, branchExponent b) = n * d := by
    obtain ⟨m, hm⟩ := hnodd
    subst n
    have hd : 2 * m / 2 = m := by omega
    simpa only [d, Nat.add_sub_cancel, hd] using sum_branchExponent m
  have hdegQ : Q.natDegree ≤ n * d := by
    apply degree_bound_of_growth Q (((2 : ℝ) ^ n + 3 ^ n) ^ Fintype.card (Fin n → Bool))
    intro x hx
    let ζ := Complex.exp (2 * ↑Real.pi * Complex.I / ↑n)
    have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hnpos.ne'
    obtain ⟨s, hs, hl, hs'⟩ := exists_bounded_square_roots hnpos hζ x hx
    rw [hQ ζ hζ (x : ℂ) s hs, ← hsum]
    exact norm_branchProduct_le x hx s hl hs'
  let R := contract n Q
  have hExp : expand ℚ n R = Q := branch_polynomial_expand hn2 Q hQ
  have hR : R ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hExp
    exact branch_polynomial_nonzero hnpos Q hQ hExp.symm
  have hdegR : R.natDegree ≤ d := by
    rw [← hExp, natDegree_expand, mul_comm n d] at hdegQ
    exact Nat.le_of_mul_le_mul_right hdegQ hnpos
  let M := C R.leadingCoeff⁻¹ * R
  have hc : R.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hR)
  have hM : M.Monic := by
    rw [Monic, show M = C R.leadingCoeff⁻¹ * R from rfl, leadingCoeff_mul, leadingCoeff_C,
      inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hR)]
  have hdegM : M.natDegree = R.natDegree := natDegree_C_mul hc
  let P := X ^ (d - R.natDegree) * M
  refine ⟨P, (monic_X_pow _).mul hM, ?_, ?_⟩
  · change (X ^ (d - R.natDegree) * M).natDegree = d
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hM.ne_zero, natDegree_X_pow, hdegM]
    exact Nat.sub_add_cancel hdegR
  · intro u ζ hζ w hw hp
    have hroot := branch_polynomial_root Q hQ (u : ℂ) ζ hζ w hw hp
    have hRroot : aeval ((u : ℂ) ^ n) R = 0 := by
      rw [← hExp, expand_eq_comp_X_pow, aeval_def, eval₂_comp, eval₂_pow, eval₂_X] at hroot
      exact hroot
    have hu : aeval (u ^ n) R = 0 := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_zero]
      change algebraMap ℝ ℂ (aeval (u ^ n) R) = 0
      rw [← aeval_algebraMap_apply ℂ]
      simpa using hRroot
    simp [P, M, hu]

end OMA.Mo514686H2

theorem OMA.solution : OMA.R_mo_514686_R1.H2 := OMA.Mo514686H2.prove
