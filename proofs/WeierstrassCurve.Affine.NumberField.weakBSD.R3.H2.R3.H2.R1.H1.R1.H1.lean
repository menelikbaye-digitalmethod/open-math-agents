import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H1_R1
import Mathlib

/-!
# Quadratic base change of the L-function of y^2 = x^3 + a x + b, up to finitely many Euler factors

Proves H1 of WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R3.H2.R1.H1.R1.

* `QuadBC`: over a finite field of odd order q, the count over the quadratic extension is
  N * (2q + 2 - N). On points over an algebraic closure, 1 - Frobenius is onto: the abscissa of
  P - Frob P gives a monic equation of degree 2q+1 in x(P), and only finitely many target
  abscissas have all solutions rational, so the image is a cofinite subgroup of an infinite group.
* `QuadAF`: finitely supported Dirichlet factors, grouping of an Euler product along a map with
  finite fibres.
* `QuadPrimes`: primes in a quadratic extension of number fields (two of the same norm, or one of
  squared norm) at places where 2 and d are units.
* `QuadLocal`: local factors at good places, and assembly.

## Reused material (Apache License, Version 2.0, http://www.apache.org/licenses/LICENSE-2.0)

* `BSDLocalModelTransport` is copied unchanged from the merged proof
  proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H1.lean of this repository; its header
  credits board note 487074 by paulogeyer and Silverman, The Arithmetic of Elliptic Curves, VII.1.3(b).
* `residueFieldEquivAdicCompletionIntegers` and its two lemmas come from EllipticCurves
  (MichaelStollBayreuth/EllipticCurves, commit c4c72f486112), and `BSDResearch.local_card_eq_norm`,
  `local_card_northcott` from carterleffen's BSDResearch, both copied unchanged from the merged proof
  proofs/WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R3.H2.R1.H1.R1.H2.lean (thijsmissiaen).
* `isMinimal_of_isUnit_disc` is adapted from weakBSD.R3.H2.R2.H2.R1.H1 (minimumnz, strickvl),
  `card_point_map_equiv` from weakBSD.R3.H1.R2.H3.
-/

namespace QuadBC

open Polynomial WeierstrassCurve
open scoped Classical

section Lang

variable {k : Type*} [Field k] [Fintype k] {L : Type*} [Field L] [Algebra k L]

/-- The cubic. -/
noncomputable def cub (a b : L) : L[X] := X ^ 3 + C a * X + C b

/-- Abscissa equation for `P - Frob P`. -/
noncomputable def pp (q : ℕ) (a b c : L) : L[X] :=
  cub a b + 2 * cub a b ^ ((q + 1) / 2) + cub a b ^ q
    - (X + X ^ q) * (X - X ^ q) ^ 2 - C c * (X - X ^ q) ^ 2

/-- Lower order part of `pp`. -/
noncomputable def rr (q : ℕ) (a b c : L) : L[X] :=
  C a * X + C b + 2 * cub a b ^ ((q + 1) / 2) + C a * X ^ q + C b + X ^ (q + 2)
    - C c * (X - X ^ q) ^ 2

lemma cub_pow (a b : k) :
    cub (algebraMap k L a) (algebraMap k L b) ^ (Fintype.card k) =
      (X ^ Fintype.card k) ^ 3 + C (algebraMap k L a) * X ^ Fintype.card k
        + C (algebraMap k L b) := by
  have h := FiniteField.coe_frobeniusAlgHom k L[X]
  have e : ∀ p : L[X], p ^ Fintype.card k = FiniteField.frobeniusAlgHom k L[X] p := fun p ↦ by
    rw [h]
  have hc : ∀ z : k, C (algebraMap k L z) = algebraMap k L[X] z := fun z ↦ rfl
  rw [e, cub, hc, hc, map_add, map_add, map_mul, map_pow, AlgHom.commutes, AlgHom.commutes, h]

lemma pp_eq (a b : k) (c : L) :
    pp (Fintype.card k) (algebraMap k L a) (algebraMap k L b) c =
      X ^ (2 * Fintype.card k + 1) + rr (Fintype.card k) (algebraMap k L a) (algebraMap k L b) c := by
  rw [pp, rr, cub_pow]
  rw [show (X : L[X]) ^ (2 * Fintype.card k + 1) = (X ^ Fintype.card k) ^ 2 * X by ring,
    show (X : L[X]) ^ (Fintype.card k + 2) = (X ^ Fintype.card k) * X ^ 2 by ring]
  generalize (X : L[X]) ^ Fintype.card k = Y
  generalize (cub (algebraMap k L a) (algebraMap k L b)) ^ ((Fintype.card k + 1) / 2) = g
  rw [cub]
  ring

lemma rr_deg (q : ℕ) (hq : 3 ≤ q) (a b c : L) : (rr q a b c).degree < (2 * q + 1 : ℕ) := by
  have hm : 3 * ((q + 1) / 2) ≤ 2 * q := by omega
  have hf : (cub a b).natDegree ≤ 3 := by unfold cub; compute_degree
  have h1 : (cub a b ^ ((q + 1) / 2)).natDegree ≤ 2 * q :=
    (natDegree_pow_le_of_le _ hf).trans (by rw [mul_comm]; exact hm)
  have hX : ∀ n, n ≤ 2 * q → ((X : L[X]) ^ n).natDegree ≤ 2 * q := fun n hn ↦
    (natDegree_X_pow_le n).trans hn
  have h2 : ((2 : L[X]) * cub a b ^ ((q + 1) / 2)).natDegree ≤ 2 * q := by
    rw [show (2 : L[X]) = C 2 from (map_ofNat C 2).symm]
    exact (natDegree_C_mul_le _ _).trans h1
  have h3 : ((X - X ^ q : L[X]) ^ 2).natDegree ≤ 2 * q := by
    refine natDegree_pow_le_of_le 2 ((natDegree_sub_le _ _).trans ?_)
    rw [natDegree_X, natDegree_X_pow]; omega
  have hC : ∀ c : L, (C c).natDegree ≤ 2 * q := fun c ↦ by rw [natDegree_C]; omega
  have hCX : (C a * X).natDegree ≤ 2 * q := (natDegree_C_mul_le _ _).trans (by rw [natDegree_X]; omega)
  have hCXq : (C a * X ^ q).natDegree ≤ 2 * q := (natDegree_C_mul_le _ _).trans (hX _ (by omega))
  have h4 : (rr q a b c).natDegree ≤ 2 * q := by
    unfold rr
    refine (natDegree_sub_le _ _).trans (max_le ?_ ((natDegree_C_mul_le _ _).trans h3))
    refine (natDegree_add_le _ _).trans (max_le ?_ (hX _ (by omega)))
    refine (natDegree_add_le _ _).trans (max_le ?_ (hC _))
    refine (natDegree_add_le _ _).trans (max_le ?_ hCXq)
    refine (natDegree_add_le _ _).trans (max_le ?_ h2)
    exact (natDegree_add_le _ _).trans (max_le hCX (hC _))
  calc (rr q a b c).degree ≤ (2 * q : ℕ) := natDegree_le_iff_degree_le.mp h4
    _ < _ := by exact_mod_cast Nat.lt_succ_self _

lemma bad_finite [IsAlgClosed L] (hq : 3 ≤ Fintype.card k) (a b : k) :
    {c : L | ∀ x, (pp (Fintype.card k) (algebraMap k L a) (algebraMap k L b) c).eval x = 0 →
      x ^ Fintype.card k = x}.Finite := by
  set q := Fintype.card k with hqdef
  set p : L → L[X] := fun c ↦ pp q (algebraMap k L a) (algebraMap k L b) c
  have hmon : ∀ c, (p c).Monic := fun c ↦ by
    simp only [p, q, pp_eq]; exact monic_X_pow_add (rr_deg _ hq _ _ _)
  have hdeg : ∀ c, (p c).natDegree = 2 * q + 1 := fun c ↦ by
    simp only [p, q, pp_eq]
    exact natDegree_eq_of_degree_eq_some
      (by rw [degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact rr_deg _ hq _ _ _),
        degree_X_pow])
  have hD : (X - X ^ q : L[X]) ≠ 0 := by
    have := FiniteField.X_pow_card_sub_X_ne_zero L (p := q) (by omega)
    intro h; apply this; rw [← neg_sub, h, neg_zero]
  set K0 : Finset L := (X - X ^ q : L[X]).roots.toFinset
  have hK0 : ∀ x : L, x ^ q = x → x ∈ K0 := fun x hx ↦ by
    simp [K0, mem_roots hD, hx]
  refine Set.Finite.of_injOn (f := fun c ↦ (p c).roots)
    (t := {s | s ≤ (2 * q + 1) • K0.val}) ?_ ?_ ?_
  · intro c hc
    change (p c).roots ≤ _
    rw [Multiset.le_iff_count]
    intro x
    rw [Multiset.count_nsmul]
    by_cases hx : x ∈ (p c).roots
    · have hx' := hK0 x (hc x (isRoot_of_mem_roots hx))
      have h1 : 1 ≤ K0.val.count x := Multiset.one_le_count_iff_mem.mpr hx'
      have h2 : (p c).roots.count x ≤ 2 * q + 1 :=
        (Multiset.count_le_card _ _).trans ((card_roots' _).trans (hdeg c).le)
      exact h2.trans (Nat.le_mul_of_pos_right _ h1)
    · rw [Multiset.count_eq_zero_of_notMem hx]; exact Nat.zero_le _
  · intro c _ c' _ h
    have e : p c = p c' := by
      rw [(IsAlgClosed.splits (p c)).eq_prod_roots_of_monic (hmon c),
        (IsAlgClosed.splits (p c')).eq_prod_roots_of_monic (hmon c')]
      simp only at h
      rw [h]
    have e2 : C (c - c') * (X - X ^ q : L[X]) ^ 2 = 0 := by
      have : p c' - p c = 0 := by rw [e, sub_self]
      rw [← this]; simp only [p, pp, C_sub]; ring
    rcases mul_eq_zero.mp e2 with h0 | h0
    · exact sub_eq_zero.mp (C_eq_zero.mp h0)
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h0) hD
  · refine Set.Finite.subset (((2 * q + 1) • K0.val).powerset.toFinset.finite_toSet) ?_
    intro s hs
    simpa using! hs

/-- Short Weierstrass curve. -/
abbrev sw {R : Type*} [CommRing R] (a b : R) : WeierstrassCurve R := ⟨0, 0, 0, a, b⟩

lemma sw_eq {R : Type*} [CommRing R] (a b x y : R) :
    (sw a b).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  rw [Affine.equation_iff]; simp [sw]

lemma swb_eq (a b : k) (x y : L) :
    ((sw a b)⁄L).toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 + algebraMap k L a * x + algebraMap k L b := by
  rw [Affine.equation_iff]; simp [sw, WeierstrassCurve.baseChange]

lemma swb_neg (a b : k) (x y : L) : ((sw a b)⁄L).toAffine.negY x y = -y := by
  simp [Affine.negY, sw, WeierstrassCurve.baseChange]

instance swb_ell (a b : k) [(sw a b).IsElliptic] : ((sw a b)⁄L).IsElliptic := by
  unfold WeierstrassCurve.baseChange; infer_instance

/-- Frobenius on points. -/
noncomputable abbrev Fr (L : Type*) [Field L] [Algebra k L] (a b : k) :
    ((sw a b)⁄L).toAffine.Point →+ ((sw a b)⁄L).toAffine.Point :=
  Affine.Point.map (W' := (sw a b).toAffine) (FiniteField.frobeniusAlgHom k L)

lemma Fr_some (a b : k) {x y : L} (h : ((sw a b)⁄L).toAffine.Nonsingular x y) :
    ∃ h', Fr L a b (.some x y h) = .some (x ^ Fintype.card k) (y ^ Fintype.card k) h' :=
  ⟨_, rfl⟩

/-- Abscissa. -/
noncomputable def xc (a b : k) : ((sw a b)⁄L).toAffine.Point → L
  | .zero => 0
  | .some x _ _ => x

lemma xc_fiber (a b : k) (P Q : ((sw a b)⁄L).toAffine.Point) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (h : xc a b P = xc a b Q) : P = Q ∨ P = -Q := by
  rcases P with _ | ⟨x, y, hp⟩
  · exact absurd rfl hP
  rcases Q with _ | ⟨x', y', hp'⟩
  · exact absurd rfl hQ
  change x = x' at h
  subst h
  rcases Affine.Y_eq_of_X_eq hp.1 hp'.1 rfl with h | h
  · left; subst h; rfl
  · right; subst h; rfl

lemma lang [IsAlgClosed L] (hq : 3 ≤ Fintype.card k) (hodd : Odd (Fintype.card k))
    (a b : k) [(sw a b).IsElliptic] (Q : ((sw a b)⁄L).toAffine.Point) :
    ∃ P, P - Fr L a b P = Q := by
  let G := ((sw a b)⁄L).toAffine.Point
  set q := Fintype.card k
  let H : AddSubgroup G := (AddMonoidHom.id G - Fr L a b).range
  have hxs : Function.Surjective (xc (L := L) a b) := by
    intro x
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq
      (x ^ 3 + algebraMap k L a * x + algebraMap k L b) (n := 2) two_pos
    exact ⟨.some x y (((sw a b)⁄L).toAffine.equation_iff_nonsingular.mp ((swb_eq a b x y).mpr hy)), rfl⟩
  have : Infinite L := IsAlgClosed.instInfinite
  have hinf : Infinite G := Infinite.of_surjective _ hxs
  -- points outside the image have a bad abscissa
  have hgood : ∀ Q : G, Q ∉ H → xc a b Q ∈ {c : L | ∀ x,
      (pp (Fintype.card k) (algebraMap k L a) (algebraMap k L b) c).eval x = 0 →
      x ^ Fintype.card k = x} := by
    intro Q hQ
    by_contra hb
    simp only [Set.mem_ofPred_eq, not_forall] at hb
    obtain ⟨x, hx, hxq⟩ := hb
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq
      (x ^ 3 + algebraMap k L a * x + algebraMap k L b) (n := 2) two_pos
    have hns : ((sw a b)⁄L).toAffine.Nonsingular x y :=
      ((sw a b)⁄L).toAffine.equation_iff_nonsingular.mp ((swb_eq a b x y).mpr hy)
    let P : G := .some x y hns
    have hmem : P - Fr L a b P ∈ H := ⟨P, rfl⟩
    have hmem' : -(P - Fr L a b P) ∈ H := H.neg_mem hmem
    have hne : x ≠ x ^ q := fun h ↦ hxq h.symm
    have hval : P - Fr L a b P ≠ 0 ∧ xc a b (P - Fr L a b P) = xc a b Q := by
      obtain ⟨h', e⟩ := Fr_some a b hns
      rw [sub_eq_add_neg, show Fr L a b P = _ from e, Affine.Point.neg_some,
        show P = .some x y hns from rfl, Affine.Point.add_of_X_ne hne]
      refine ⟨Affine.Point.some_ne_zero _, ?_⟩
      change Affine.addX _ _ _ _ = _
      rw [Affine.slope_of_X_ne hne, swb_neg]
      have hd : x - x ^ q ≠ 0 := sub_ne_zero.mpr hne
      have hz : (x ^ 3 + algebraMap k L a * x + algebraMap k L b) ^ ((q + 1) / 2) = y * y ^ q := by
        rw [← hy, ← pow_mul, ← pow_succ']
        congr 1
        obtain ⟨m, hm⟩ := hodd
        omega
      have hz2 : (x ^ 3 + algebraMap k L a * x + algebraMap k L b) ^ q = (y ^ q) ^ 2 := by
        rw [← hy, ← pow_mul, ← pow_mul, mul_comm]
      simp only [pp, cub, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat] at hx
      rw [hz, hz2, ← hy] at hx
      simp only [Affine.addX, sw, WeierstrassCurve.baseChange, map_a₁, map_a₂, map_zero]
      change ((y - -y ^ q) / (x - x ^ q)) ^ 2 + 0 * ((y - -y ^ q) / (x - x ^ q)) - 0 - x - x ^ q = _
      rw [div_pow, zero_mul, add_zero, sub_zero, sub_sub, sub_eq_iff_eq_add, div_eq_iff (pow_ne_zero 2 hd)]
      linear_combination hx
    by_cases hQ0 : Q = 0
    · exact hQ (hQ0 ▸ H.zero_mem)
    rcases xc_fiber a b _ _ hval.1 hQ0 hval.2 with h | h
    · exact hQ (h ▸ hmem)
    · rw [h, neg_neg] at hmem'
      exact hQ hmem'
  have hfin : {Q : G | Q ∉ H}.Finite := by
    refine ((bad_finite (L := L) hq a b).preimage' (f := xc a b) ?_).subset hgood
    intro c _
    by_cases hz : ∃ P : G, P ≠ 0 ∧ xc a b P = c
    · obtain ⟨P1, h1, h2⟩ := hz
      refine Set.Finite.subset (s := {0, P1, -P1}) (by simp) ?_
      intro P hP
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hP
      by_cases h0 : P = 0
      · simp [h0]
      · rcases xc_fiber a b P P1 h0 h1 (hP.trans h2.symm) with h | h <;> simp [h]
    · push Not at hz
      refine Set.Finite.subset (s := {0}) (by simp) ?_
      intro P hP
      by_contra h0
      exact hz P h0 hP
  have hall : ∀ g : G, g ∈ H := by
    intro g
    by_contra hg
    have hHfin : (H : Set G).Finite := by
      refine Set.Finite.of_injOn (f := fun h ↦ g + h) (t := {Q : G | Q ∉ H}) ?_ ?_ hfin
      · intro h hh hm
        exact hg (by simpa using H.sub_mem hm hh)
      · intro x _ y _ h
        exact add_left_cancel h
    have : (Set.univ : Set G).Finite := by
      refine (hHfin.union hfin).subset ?_
      intro x _
      by_cases h : x ∈ H
      · exact Or.inl h
      · exact Or.inr h
    exact Set.infinite_univ this
  obtain ⟨P, hP⟩ := hall Q
  exact ⟨P, hP⟩

end Lang

section Count

variable {k : Type*} [Field k] [Fintype k] {k' : Type*} [Field k'] [Fintype k'] [Algebra k k']

lemma mem_of_pow (L : Type*) [Field L] [Algebra k' L] (x : L) (hx : x ^ Fintype.card k' = x) :
    ∃ z : k', algebraMap k' L z = x := by
  have hD : (X ^ Fintype.card k' - X : L[X]) ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero L Fintype.one_lt_card
  have hsub : Finset.univ.image (algebraMap k' L) ⊆ (X ^ Fintype.card k' - X : L[X]).roots.toFinset := by
    intro y hy
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hy
    rw [Multiset.mem_toFinset, mem_roots hD, IsRoot.def, eval_sub, eval_pow, eval_X, ← map_pow,
      FiniteField.pow_card, sub_self]
  have hc : (X ^ Fintype.card k' - X : L[X]).roots.toFinset.card ≤
      (Finset.univ.image (algebraMap k' L)).card := by
    rw [Finset.card_image_of_injective _ (algebraMap k' L).injective, Finset.card_univ]
    refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
    rw [FiniteField.X_pow_card_sub_X_natDegree_eq L Fintype.one_lt_card]
  have hx' : x ∈ (X ^ Fintype.card k' - X : L[X]).roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hD, IsRoot.def, eval_sub, eval_pow, eval_X, hx, sub_self]
  rw [← Finset.eq_of_subset_of_card_le hsub hc] at hx'
  obtain ⟨z, -, h⟩ := Finset.mem_image.mp hx'
  exact ⟨z, h⟩

lemma lang2 (hcard : Fintype.card k' = Fintype.card k ^ 2)
    (hq : 3 ≤ Fintype.card k) (hodd : Odd (Fintype.card k))
    (a b : k) [(sw a b).IsElliptic] (Q : ((sw a b)⁄k').toAffine.Point) (hQ : Fr k' a b Q = -Q) :
    ∃ P, P - Fr k' a b P = Q := by
  let L := AlgebraicClosure k'
  let ι : ((sw a b)⁄k').toAffine.Point →+ ((sw a b)⁄L).toAffine.Point :=
    Affine.Point.map (W' := (sw a b).toAffine) (IsScalarTower.toAlgHom k k' L)
  have hcomm : ∀ P, ι (Fr k' a b P) = Fr L a b (ι P) := by
    intro P
    rcases P with _ | ⟨x, y, h⟩
    · rfl
    · simp only [ι, Fr, Affine.Point.map_some, Affine.Point.some.injEq]
      exact ⟨map_pow _ _ _, map_pow _ _ _⟩
  obtain ⟨P, hP⟩ := lang (L := L) hq hodd a b (ι Q)
  have hPP : Fr L a b (Fr L a b P) = P := by
    have h1 : Fr L a b P - Fr L a b (Fr L a b P) = -ι Q := by
      rw [← map_sub, hP, ← hcomm, hQ, map_neg]
    have : P - Fr L a b (Fr L a b P) = 0 := by
      have := congrArg₂ (· + ·) hP h1
      simpa using this
    exact (sub_eq_zero.mp this).symm
  have hlift : ∃ P', ι P' = P := by
    rcases P with _ | ⟨x, y, h⟩
    · exact ⟨0, rfl⟩
    · simp only [Fr, Affine.Point.map_some, Affine.Point.some.injEq] at hPP
      have e : ∀ z : L, (FiniteField.frobeniusAlgHom k L) ((FiniteField.frobeniusAlgHom k L) z) = z →
          z ^ Fintype.card k' = z := by
        intro z hz
        rw [hcard, pow_two, pow_mul]
        exact hz
      obtain ⟨x', hx'⟩ := mem_of_pow L x (e x hPP.1)
      obtain ⟨y', hy'⟩ := mem_of_pow L y (e y hPP.2)
      have hi := (IsScalarTower.toAlgHom k k' L).injective
      subst hx' hy'
      exact ⟨.some x' y' (((sw a b).toAffine.baseChange_nonsingular hi x' y').mp h), rfl⟩
  obtain ⟨P', rfl⟩ := hlift
  refine ⟨P', Affine.Point.map_injective (W' := (sw a b).toAffine) (IsScalarTower.toAlgHom k k' L) ?_⟩
  change ι _ = ι _
  rw [map_sub, hcomm, hP]

lemma card_pt (a b : k) [(sw a b).IsElliptic] :
    Nat.card (sw a b).toAffine.Point =
      1 + ∑ x : k, Nat.card {y : k // y ^ 2 = x ^ 3 + a * x + b} := by
  have e : Option (Σ x : k, {y : k // y ^ 2 = x ^ 3 + a * x + b}) ≃ (sw a b).toAffine.Point :=
    { toFun := fun o ↦ match o with
        | none => .zero
        | some ⟨x, y⟩ => .some x y.1 ((sw a b).toAffine.equation_iff_nonsingular.mp ((sw_eq a b x y).mpr y.2))
      invFun := fun P ↦ match P with
        | .zero => none
        | .some x y h => some ⟨x, y, (sw_eq a b x y).mp h.1⟩
      left_inv := by rintro (_ | ⟨x, y⟩) <;> rfl
      right_inv := by rintro (_ | ⟨x, y, h⟩) <;> rfl }
  rw [← Nat.card_congr e, Finite.card_option, Nat.card_sigma, add_comm]

lemma card_neg (a b : k) [(sw a b).IsElliptic] :
    Nat.card {P : ((sw a b)⁄k').toAffine.Point // Fr k' a b P = -P} =
      1 + ∑ x : k, Nat.card {y : k' // y ^ 2 = algebraMap k k' (x ^ 3 + a * x + b) ∧
        y ^ Fintype.card k = -y} := by
  have fx : ∀ x : k, algebraMap k k' x ^ Fintype.card k = algebraMap k k' x := fun x ↦ by
    rw [← map_pow, FiniteField.pow_card]
  let F : Option (Σ x : k, {y : k' // y ^ 2 = algebraMap k k' (x ^ 3 + a * x + b) ∧
        y ^ Fintype.card k = -y}) → {P : ((sw a b)⁄k').toAffine.Point // Fr k' a b P = -P} :=
    fun o ↦ match o with
      | none => ⟨0, rfl⟩
      | some ⟨x, y⟩ => ⟨.some (algebraMap k k' x) y.1
          (((sw a b)⁄k').toAffine.equation_iff_nonsingular.mp
            ((swb_eq a b _ _).mpr (by rw [y.2.1]; simp))), by
          rw [Fr, Affine.Point.map_some, Affine.Point.neg_some, Affine.Point.some.injEq]
          exact ⟨fx x, by rw [swb_neg]; exact y.2.2⟩⟩
  have hF : Function.Bijective F := by
    constructor
    · rintro (_ | ⟨x, y⟩) (_ | ⟨x', y'⟩) h
      · rfl
      · exact absurd (congrArg Subtype.val h).symm (Affine.Point.some_ne_zero _)
      · exact absurd (congrArg Subtype.val h) (Affine.Point.some_ne_zero _)
      · simp only [F, Subtype.mk.injEq, Affine.Point.some.injEq] at h
        obtain ⟨h1, h3⟩ := h
        obtain rfl := (algebraMap k k').injective h1
        obtain rfl := Subtype.ext h3
        rfl
    · rintro ⟨_ | ⟨x, y, h⟩, hP⟩
      · exact ⟨none, rfl⟩
      · rw [Fr, Affine.Point.map_some, Affine.Point.neg_some, Affine.Point.some.injEq, swb_neg] at hP
        obtain ⟨x', rfl⟩ := mem_of_pow (k' := k) k' x hP.1
        exact ⟨some ⟨x', y, by have := (swb_eq a b _ _).mp h.1; rw [this]; simp, hP.2⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective F hF), Finite.card_option, Nat.card_sigma, add_comm]

lemma card_fix (a b : k) :
    Nat.card {P : ((sw a b)⁄k').toAffine.Point // Fr k' a b P = P} = Nat.card (sw a b).toAffine.Point := by
  have hi := (algebraMap k k').injective
  let F : (sw a b).toAffine.Point → {P : ((sw a b)⁄k').toAffine.Point // Fr k' a b P = P} :=
    fun P ↦ match P with
      | .zero => ⟨0, rfl⟩
      | .some x y h => ⟨.some (algebraMap k k' x) (algebraMap k k' y)
          (show ((sw a b)⁄k').toAffine.Nonsingular (algebraMap k k' x) (algebraMap k k' y) from
            ((sw a b).toAffine.map_nonsingular hi x y).mpr h), by
          rw [Fr, Affine.Point.map_some, Affine.Point.some.injEq]
          exact ⟨(FiniteField.frobeniusAlgHom k k').commutes x,
            (FiniteField.frobeniusAlgHom k k').commutes y⟩⟩
  have hF : Function.Bijective F := by
    constructor
    · rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) e
      · rfl
      · exact absurd (congrArg Subtype.val e).symm (Affine.Point.some_ne_zero _)
      · exact absurd (congrArg Subtype.val e) (Affine.Point.some_ne_zero _)
      · replace e := Affine.Point.some.inj (congrArg Subtype.val e)
        obtain rfl := hi e.1
        obtain rfl := hi e.2
        rfl
    · rintro ⟨_ | ⟨x, y, h⟩, hP⟩
      · exact ⟨.zero, rfl⟩
      · rw [Fr, Affine.Point.map_some, Affine.Point.some.injEq] at hP
        obtain ⟨x', rfl⟩ := mem_of_pow (k' := k) k' x hP.1
        obtain ⟨y', rfl⟩ := mem_of_pow (k' := k) k' y hP.2
        exact ⟨.some x' y' (((sw a b).toAffine.map_nonsingular hi x' y').mp h), rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective F hF)).symm

lemma pair_card {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (s : K) (hs0 : s ≠ 0) (p : K → Prop)
    (hp : ∀ y, p y ↔ y = s ∨ y = -s) : Nat.card {y : K // p y} = 2 := by
  have e : {y : K // p y} ≃ ({s, -s} : Set K) := Equiv.subtypeEquivRight fun y ↦ by simp [hp]
  rw [Nat.card_congr e, Nat.card_coe_set_eq, Set.ncard_pair]
  intro h
  have : 2 * s = 0 := by linear_combination h
  exact (mul_ne_zero h2 hs0) this

lemma two_fibers (hcard : Fintype.card k' = Fintype.card k ^ 2) (h2 : (2 : k) ≠ 0)
    (hodd : Odd (Fintype.card k)) (c : k) :
    Nat.card {y : k // y ^ 2 = c} + Nat.card {y : k' // y ^ 2 = algebraMap k k' c ∧
        y ^ Fintype.card k = -y} = 2 := by
  have hi := (algebraMap k k').injective
  have h2' : (2 : k') ≠ 0 := by
    intro h; apply h2; apply hi; rw [map_ofNat, map_zero, h]
  have fx : ∀ x : k, algebraMap k k' x ^ Fintype.card k = algebraMap k k' x := fun x ↦ by
    rw [← map_pow, FiniteField.pow_card]
  have hq0 : Fintype.card k ≠ 0 := Fintype.card_ne_zero
  by_cases hc : c = 0
  · subst hc
    have e1 : Nat.card {y : k // y ^ 2 = 0} = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun x y ↦ Subtype.ext (by rw [pow_eq_zero_iff two_ne_zero |>.mp x.2, pow_eq_zero_iff two_ne_zero |>.mp y.2])⟩, ⟨⟨0, by simp⟩⟩⟩
    have e2 : Nat.card {y : k' // y ^ 2 = algebraMap k k' 0 ∧ y ^ Fintype.card k = -y} = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      refine ⟨⟨fun x y ↦ Subtype.ext ?_⟩, ⟨⟨0, by simp [hq0]⟩⟩⟩
      have hx := x.2.1; have hy := y.2.1
      replace hx := hx.trans (map_zero _)
      replace hy := hy.trans (map_zero _)
      exact ((pow_eq_zero_iff two_ne_zero).mp hx).trans ((pow_eq_zero_iff two_ne_zero).mp hy).symm
    rw [e1, e2]
  by_cases hs : ∃ s : k, s ^ 2 = c
  · obtain ⟨s, rfl⟩ := hs
    have hs0 : s ≠ 0 := by rintro rfl; simp at hc
    have e1 : Nat.card {y : k // y ^ 2 = s ^ 2} = 2 :=
      pair_card h2 s hs0 _ fun y ↦ sq_eq_sq_iff_eq_or_eq_neg
    have e2 : IsEmpty {y : k' // y ^ 2 = algebraMap k k' (s ^ 2) ∧ y ^ Fintype.card k = -y} := by
      refine ⟨fun ⟨y, hy, hy'⟩ ↦ ?_⟩
      rw [map_pow, sq_eq_sq_iff_eq_or_eq_neg] at hy
      have hf : y ^ Fintype.card k = y := by
        rcases hy with rfl | rfl
        · exact fx s
        · rw [← map_neg]; exact fx (-s)
      have : 2 * y = 0 := by linear_combination hy' - hf
      have hy0 : y = 0 := (mul_eq_zero.mp this).resolve_left h2'
      rcases hy with h | h
      · exact hs0 (hi (by rw [← h, hy0, map_zero]))
      · exact hs0 (hi (by rw [map_zero]; linear_combination h - hy0))
    rw [e1, Nat.card_of_isEmpty]
  · have e1 : IsEmpty {y : k // y ^ 2 = c} := ⟨fun y ↦ hs ⟨y.1, y.2⟩⟩
    have hr : ringChar k ≠ 2 := by
      intro h
      apply h2
      have := ringChar.Nat.cast_ringChar (R := k)
      rw [h] at this
      exact_mod_cast this
    have hr' : ringChar k' ≠ 2 := by
      intro h
      apply h2'
      have := ringChar.Nat.cast_ringChar (R := k')
      rw [h] at this
      exact_mod_cast this
    obtain ⟨m, hm⟩ := hodd
    have hpm : c ^ (Fintype.card k / 2) = -1 := by
      rcases FiniteField.pow_dichotomy hr hc with h | h
      · obtain ⟨r, hr⟩ := (FiniteField.isSquare_iff hr hc).mpr h
        exact absurd ⟨r, by rw [hr]; ring⟩ hs
      · exact h
    have hdiv : Fintype.card k / 2 = m := by omega
    rw [hdiv] at hpm
    have hc' : algebraMap k k' c ≠ 0 := fun h ↦ hc (hi (by rw [h, map_zero]))
    have hsq : IsSquare (algebraMap k k' c) := by
      rw [FiniteField.isSquare_iff hr' hc']
      have : Fintype.card k' / 2 = m * (2 * (m + 1)) := by
        rw [hcard, hm]
        have : (2 * m + 1) ^ 2 = 2 * (m * (2 * (m + 1))) + 1 := by ring
        omega
      rw [this, ← map_pow, pow_mul, hpm, pow_mul]
      simp
    obtain ⟨s, hs'⟩ := hsq
    have hs0 : s ≠ 0 := by rintro rfl; exact hc' (by rw [hs', mul_zero])
    have e2 : Nat.card {y : k' // y ^ 2 = algebraMap k k' c ∧ y ^ Fintype.card k = -y} = 2 := by
      have hodd' : Odd (Fintype.card k) := ⟨m, hm⟩
      have hspow : s ^ Fintype.card k = -s := by
        rw [hm, pow_succ, pow_mul, pow_two, ← hs', ← map_pow, hpm]
        simp
      refine pair_card h2' s hs0 _ fun y ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have := h.1
        rwa [hs', ← pow_two, sq_eq_sq_iff_eq_or_eq_neg] at this
      · rcases h with h | h
        · subst h; exact ⟨by rw [hs', pow_two], hspow⟩
        · subst h
          exact ⟨by rw [hs']; ring, by rw [hodd'.neg_pow, hspow]⟩
    rw [e2, Nat.card_of_isEmpty]

theorem card_quad (hcard : Fintype.card k' = Fintype.card k ^ 2) (h2 : (2 : k) ≠ 0)
    (hq : 3 ≤ Fintype.card k) (hodd : Odd (Fintype.card k))
    (a b : k) [(sw a b).IsElliptic] :
    (Nat.card ((sw a b)⁄k').toAffine.Point : ℤ) = Nat.card (sw a b).toAffine.Point *
      (2 * Fintype.card k + 2 - Nat.card (sw a b).toAffine.Point) := by
  let ψ : ((sw a b)⁄k').toAffine.Point →+ ((sw a b)⁄k').toAffine.Point :=
    AddMonoidHom.id _ - Fr k' a b
  have hψ : ∀ P, ψ P = P - Fr k' a b P := fun P ↦ rfl
  have h1 := ψ.ker.card_mul_index
  rw [AddSubgroup.index_ker] at h1
  have h3 : Nat.card ψ.ker = Nat.card (sw a b).toAffine.Point := by
    rw [← card_fix (k' := k') a b]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun P ↦ ?_)
    rw [AddMonoidHom.mem_ker, hψ, sub_eq_zero, eq_comm]
  have hFF : ∀ P, Fr k' a b (Fr k' a b P) = P := by
    intro P
    rcases P with _ | ⟨x, y, h⟩
    · rfl
    · simp only [Fr, Affine.Point.map_some, Affine.Point.some.injEq]
      have e : ∀ z : k', (FiniteField.frobeniusAlgHom k k') ((FiniteField.frobeniusAlgHom k k') z) = z := by
        intro z
        change (z ^ Fintype.card k) ^ Fintype.card k = z
        rw [← pow_mul, ← pow_two, ← hcard, FiniteField.pow_card]
      exact ⟨e x, e y⟩
  have h4 : Nat.card ψ.range = Nat.card {P : ((sw a b)⁄k').toAffine.Point // Fr k' a b P = -P} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun Q ↦ ⟨?_, fun hQ ↦ ?_⟩)
    · rintro ⟨P, rfl⟩
      rw [hψ, map_sub, hFF, neg_sub]
    · obtain ⟨P, hP⟩ := lang2 hcard hq hodd a b Q hQ
      exact ⟨P, hP⟩
  rw [h3, h4] at h1
  have h5 : Nat.card (sw a b).toAffine.Point +
      Nat.card {P : ((sw a b)⁄k').toAffine.Point // Fr k' a b P = -P} = 2 * Fintype.card k + 2 := by
    rw [card_pt, card_neg]
    have : ∑ x : k, (Nat.card {y : k // y ^ 2 = x ^ 3 + a * x + b} +
        Nat.card {y : k' // y ^ 2 = algebraMap k k' (x ^ 3 + a * x + b) ∧
        y ^ Fintype.card k = -y}) = ∑ x : k, 2 :=
      Finset.sum_congr rfl fun x _ ↦ two_fibers hcard h2 hodd _
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    omega
  have h1' := congrArg (fun n : ℕ ↦ (n : ℤ)) h1
  have h5' := congrArg (fun n : ℕ ↦ (n : ℤ)) h5
  push_cast at h5' h1'
  rw [← h5', ← h1']
  ring

/-- Twisting by a nonsquare gives complementary counts; by a square, equal counts. -/
lemma card_twist_sq (c a b : k) (hc : c ≠ 0) :
    Nat.card (sw ((c ^ 2) ^ 2 * a) ((c ^ 2) ^ 3 * b)).toAffine.Point =
      Nat.card (sw a b).toAffine.Point := by
  let u : kˣ := (Units.mk0 c hc)⁻¹
  have hi := fun (x y : k) ↦ x
  let F : (sw a b).toAffine.Point ≃ (sw ((c ^ 2) ^ 2 * a) ((c ^ 2) ^ 3 * b)).toAffine.Point :=
    { toFun := fun P ↦ match P with
        | .zero => .zero
        | .some x y h => .some (c ^ 2 * x) (c ^ 3 * y) (by
            rw [Affine.nonsingular_iff'] at h ⊢
            refine ⟨?_, ?_⟩
            · have := (sw_eq a b x y).mp h.1
              rw [sw_eq]; linear_combination c ^ 6 * this
            · have := h.2
              simp only [sw, zero_mul, mul_zero, add_zero, zero_sub] at this ⊢
              rcases this with h' | h'
              · left
                have : -(3 * (c ^ 2 * x) ^ 2 + (c ^ 2) ^ 2 * a) = c ^ 4 * (-(3 * x ^ 2 + a)) := by ring
                rw [this]; exact mul_ne_zero (pow_ne_zero _ hc) h'
              · right
                rw [show 2 * (c ^ 3 * y) = c ^ 3 * (2 * y) by ring]
                exact mul_ne_zero (pow_ne_zero _ hc) h')
      invFun := fun P ↦ match P with
        | .zero => .zero
        | .some x y h => .some (x / c ^ 2) (y / c ^ 3) (by
            rw [Affine.nonsingular_iff'] at h ⊢
            refine ⟨?_, ?_⟩
            · have := (sw_eq _ _ x y).mp h.1
              rw [sw_eq]; field_simp; linear_combination this
            · have := h.2
              simp only [sw, zero_mul, mul_zero, add_zero, zero_sub] at this ⊢
              rcases this with h' | h'
              · left
                have : -(3 * (x / c ^ 2) ^ 2 + a) = (-(3 * x ^ 2 + (c ^ 2) ^ 2 * a)) / c ^ 4 := by
                  field_simp
                rw [this]; exact div_ne_zero h' (pow_ne_zero _ hc)
              · right
                rw [show 2 * (y / c ^ 3) = (2 * y) / c ^ 3 by ring]
                exact div_ne_zero h' (pow_ne_zero _ hc))
      left_inv := by
        rintro (_ | ⟨x, y, h⟩)
        · rfl
        · simp only [Affine.Point.some.injEq]
          constructor <;> field_simp
      right_inv := by
        rintro (_ | ⟨x, y, h⟩)
        · rfl
        · simp only [Affine.Point.some.injEq]
          constructor <;> field_simp }
  exact (Nat.card_congr F).symm

lemma sum_sqrts (h2 : (2 : k) ≠ 0) (a b : k) [(sw a b).IsElliptic] :
    (Nat.card (sw a b).toAffine.Point : ℤ) =
      Fintype.card k + 1 + ∑ x : k, quadraticChar k (x ^ 3 + a * x + b) := by
  have hr : ringChar k ≠ 2 := by
    intro h
    apply h2
    have := ringChar.Nat.cast_ringChar (R := k)
    rw [h] at this
    exact_mod_cast this
  rw [card_pt]
  push_cast
  have : ∀ x : k, (Nat.card {y : k // y ^ 2 = x ^ 3 + a * x + b} : ℤ) =
      quadraticChar k (x ^ 3 + a * x + b) + 1 := by
    intro x
    rw [← quadraticChar_card_sqrts hr, ← Set.ncard_eq_toFinset_card']
    rfl
  rw [Finset.sum_congr rfl fun x _ ↦ this x, Finset.sum_add_distrib]
  simp
  ring

lemma card_twist_nonsq (h2 : (2 : k) ≠ 0) (d a b : k) (hd : ¬ IsSquare d) [(sw a b).IsElliptic]
    [(sw (d ^ 2 * a) (d ^ 3 * b)).IsElliptic] :
    (Nat.card (sw (d ^ 2 * a) (d ^ 3 * b)).toAffine.Point : ℤ) =
      2 * Fintype.card k + 2 - Nat.card (sw a b).toAffine.Point := by
  have hd0 : d ≠ 0 := by rintro rfl; exact hd (IsSquare.zero)
  rw [sum_sqrts h2, sum_sqrts h2]
  have e : ∑ x : k, quadraticChar k (x ^ 3 + d ^ 2 * a * x + d ^ 3 * b) =
      ∑ x : k, quadraticChar k ((d * x) ^ 3 + d ^ 2 * a * (d * x) + d ^ 3 * b) :=
    (Fintype.sum_equiv (Equiv.mulLeft₀ d hd0) _ _ fun x ↦ rfl).symm
  have e2 : ∀ x : k, quadraticChar k ((d * x) ^ 3 + d ^ 2 * a * (d * x) + d ^ 3 * b) =
      - quadraticChar k (x ^ 3 + a * x + b) := by
    intro x
    rw [show (d * x) ^ 3 + d ^ 2 * a * (d * x) + d ^ 3 * b = d ^ 2 * (d * (x ^ 3 + a * x + b)) by ring,
      map_mul, map_mul, quadraticChar_sq_one' hd0, quadraticChar_neg_one_iff_not_isSquare.mpr hd]
    ring
  rw [e, Finset.sum_congr rfl fun x _ ↦ e2 x, Finset.sum_neg_distrib]
  ring

end Count

end QuadBC

namespace QuadAF

open ArithmeticFunction Filter
open scoped Classical

/-- Finite support and nonzero value at `s = 1`. -/
def Fin1 (U : ArithmeticFunction ℤ) : Prop :=
  ∃ S : Finset ℕ, 0 ∉ S ∧ (∀ n ∉ S, U n = 0) ∧ (∑ n ∈ S, (U n : ℚ) / n) ≠ 0

lemma Fin1.one : Fin1 1 := by
  refine ⟨{1}, by simp, fun n hn ↦ one_apply_ne (by simpa using hn), by simp⟩

lemma Fin1.mul {U V : ArithmeticFunction ℤ} (hU : Fin1 U) (hV : Fin1 V) : Fin1 (U * V) := by
  obtain ⟨S, hS0, hS, hS1⟩ := hU
  obtain ⟨T, hT0, hT, hT1⟩ := hV
  let R : Finset ℕ := (S ×ˢ T).image fun p ↦ p.1 * p.2
  have hR0 : 0 ∉ R := by
    intro h
    obtain ⟨⟨a, b⟩, hp, h0⟩ := Finset.mem_image.mp h
    rw [Finset.mem_product] at hp
    rcases Nat.mul_eq_zero.mp h0 with h0 | h0
    · exact hS0 (h0 ▸ hp.1)
    · exact hT0 (h0 ▸ hp.2)
  refine ⟨R, hR0, ?_, ?_⟩
  · intro n hn
    rw [mul_apply]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    by_cases h1 : p.1 ∈ S
    · by_cases h2 : p.2 ∈ T
      · exact absurd (Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr ⟨h1, h2⟩,
          (Nat.mem_divisorsAntidiagonal.mp hp).1⟩) hn
      · rw [hT _ h2, mul_zero]
    · rw [hS _ h1, zero_mul]
  · have key : (∑ n ∈ R, ((U * V) n : ℚ) / n) =
        (∑ n ∈ S, (U n : ℚ) / n) * ∑ n ∈ T, (V n : ℚ) / n := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      rw [← Finset.sum_fiberwise_of_maps_to (s := S ×ˢ T) (t := R) (g := fun p ↦ p.1 * p.2)
        (fun p hp ↦ Finset.mem_image_of_mem _ hp)]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn0 : n ≠ 0 := fun h ↦ hR0 (h ▸ hn)
      rw [mul_apply, Int.cast_sum, Finset.sum_div]
      symm
      have hsub : (S ×ˢ T).filter (fun p ↦ p.1 * p.2 = n) ⊆ n.divisorsAntidiagonal := by
        intro p hp
        exact Nat.mem_divisorsAntidiagonal.mpr ⟨(Finset.mem_filter.mp hp).2, hn0⟩
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [← (Finset.mem_filter.mp hp).2]
        push_cast
        rw [div_mul_div_comm]
      · intro p hp hp'
        have hp2 := (Nat.mem_divisorsAntidiagonal.mp hp).1
        by_cases h1 : p.1 ∈ S
        · by_cases h2 : p.2 ∈ T
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, hp2⟩) hp'
          · rw [hT _ h2]; simp
        · rw [hS _ h1]; simp
    rw [key]
    exact mul_ne_zero hS1 hT1

lemma Fin1.prod {ι : Type*} (s : Finset ι) (f : ι → ArithmeticFunction ℤ) (h : ∀ i ∈ s, Fin1 (f i)) :
    Fin1 (∏ i ∈ s, f i) :=
  Finset.prod_induction f Fin1 (fun _ _ ↦ Fin1.mul) Fin1.one h

lemma Fin1.poly {q : ℕ} (hq : 1 < q) (p : Polynomial ℤ)
    (hp : ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i : ℚ) / (q : ℚ) ^ i ≠ 0) :
    Fin1 (ofPowerSeries q (p : PowerSeries ℤ)) := by
  refine ⟨(Finset.range (p.natDegree + 1)).image (q ^ ·), ?_, ?_, ?_⟩
  · simp [show q ≠ 0 by omega]
  · intro n hn
    rw [ofPowerSeries_apply hq]
    by_cases h : ∃ i, q ^ i = n
    · obtain ⟨i, rfl⟩ := h
      rw [(Nat.pow_right_injective hq).extend_apply, Polynomial.coeff_coe]
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      by_contra hi
      exact hn (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩)
    · rw [Function.extend_apply' _ _ _ h]; rfl
  · rw [Finset.sum_image (fun i _ j _ h ↦ Nat.pow_right_injective hq h)]
    simp_rw [ofPowerSeries_apply_pow hq, Polynomial.coeff_coe]
    push_cast
    exact hp

/-- The shape used in the statement. -/
lemma Fin1.shift {U : ArithmeticFunction ℤ} (hU : Fin1 U) :
    ∃ S : Finset ℕ, (∀ n ∉ S, U (n + 1) = 0) ∧ (∑ n ∈ S, (U (n + 1) : ℚ) / (n + 1)) ≠ 0 := by
  obtain ⟨S, h0, hS, h1⟩ := hU
  refine ⟨S.image Nat.pred, ?_, ?_⟩
  · intro n hn
    apply hS
    intro h
    exact hn (Finset.mem_image.mpr ⟨n + 1, h, rfl⟩)
  · have hpos : ∀ n ∈ S, n ≠ 0 := fun n hn h ↦ h0 (h ▸ hn)
    rw [Finset.sum_image (fun i hi j hj h ↦ Nat.pred_inj
      (Nat.pos_of_ne_zero (hpos i hi)) (Nat.pos_of_ne_zero (hpos j hj)) h)]
    convert h1 using 1
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hpos n hn)
    simp

lemma mul_congr_right {U F G : ArithmeticFunction ℤ} (n : ℕ) (h : ∀ k ≤ n, F k = G k) :
    (U * F) n = (U * G) n := by
  rw [mul_apply, mul_apply]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [h _ (Nat.divisor_le (Nat.snd_mem_divisors_of_mem_antidiagonal hp))]

lemma mul_congr' {E U F G : ArithmeticFunction ℤ} (n : ℕ) (h' : ∀ k ≤ n, E k = U k)
    (h : ∀ k ≤ n, F k = G k) : (E * F) n = (U * G) n := by
  rw [mul_congr_right n h, mul_comm, mul_congr_right n h', mul_comm]

lemma all_le {ι : Type*} {f : ι → ArithmeticFunction ℤ} {L : ArithmeticFunction ℤ}
    (hf : ∀ n, ∀ᶠ s in atTop, (∏ i ∈ s, f i) n = L n) (n : ℕ) :
    ∀ᶠ s in atTop, ∀ k ≤ n, (∏ i ∈ s, f i) k = L k := by
  have := (eventually_all_finite (l := (atTop : Filter (Finset ι))) (Set.finite_Iic n)
    (p := fun k s ↦ (∏ i ∈ s, f i) k = L k)).mpr fun k _ ↦ hf k
  exact this

lemma conv_mul {ι : Type*} {f g : ι → ArithmeticFunction ℤ} {L M : ArithmeticFunction ℤ}
    (hf : ∀ n, ∀ᶠ s in atTop, (∏ i ∈ s, f i) n = L n)
    (hg : ∀ n, ∀ᶠ s in atTop, (∏ i ∈ s, g i) n = M n) :
    ∀ n, ∀ᶠ s in atTop, (∏ i ∈ s, (f i * g i)) n = (L * M) n := by
  intro n
  filter_upwards [all_le hf n, all_le hg n] with s h1 h2
  rw [Finset.prod_mul_distrib]
  exact mul_congr' n h1 h2

theorem euler_fiber {ι κ : Type*} (π : κ → ι) (hπ : ∀ i, {w | π w = i}.Finite)
    {f : κ → ArithmeticFunction ℤ} {g : ι → ArithmeticFunction ℤ} {Lf Lg : ArithmeticFunction ℤ}
    (hf : ∀ n, ∀ᶠ s in atTop, (∏ i ∈ s, f i) n = Lf n)
    (hg : ∀ n, ∀ᶠ s in atTop, (∏ i ∈ s, g i) n = Lg n)
    (B : Finset ι) (U V : ι → ArithmeticFunction ℤ)
    (hB : ∀ i ∈ B, U i * ∏ w ∈ (hπ i).toFinset, f w = 1 ∧ V i * g i = 1)
    (hG : ∀ i ∉ B, ∏ w ∈ (hπ i).toFinset, f w = g i) :
    (∏ i ∈ B, U i) * Lf = (∏ i ∈ B, V i) * Lg := by
  ext n
  obtain ⟨t0, ht0⟩ := eventually_atTop.mp (all_le hf n)
  obtain ⟨s0, hs0⟩ := eventually_atTop.mp (all_le hg n)
  let s : Finset ι := B ∪ s0 ∪ t0.image π
  let t : Finset κ := s.biUnion fun i ↦ (hπ i).toFinset
  have hdis : (s : Set ι).PairwiseDisjoint fun i ↦ (hπ i).toFinset := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw hw'
    simp at hw hw'
    exact hij (hw.symm.trans hw')
  have ht : t0 ⊆ t := by
    intro w hw
    refine Finset.mem_biUnion.mpr ⟨π w, ?_, by simp⟩
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)
  have hs : s0 ⊆ s := fun i hi ↦ Finset.mem_union_left _ (Finset.mem_union_right _ hi)
  have hBs : B ⊆ s := fun i hi ↦ Finset.mem_union_left _ (Finset.mem_union_left _ hi)
  rw [← mul_congr_right n (ht0 t ht), ← mul_congr_right n (hs0 s hs)]
  have e : (∏ i ∈ B, U i) * ∏ w ∈ t, f w = (∏ i ∈ B, V i) * ∏ i ∈ s, g i := by
    rw [Finset.prod_biUnion hdis, ← Finset.prod_sdiff hBs, ← Finset.prod_sdiff hBs (f := g),
      mul_left_comm, mul_left_comm (∏ i ∈ B, V i), ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    congr 1
    · exact Finset.prod_congr rfl fun i hi ↦ hG i (Finset.mem_sdiff.mp hi).2
    · rw [Finset.prod_congr rfl fun i hi ↦ (hB i hi).1, Finset.prod_congr rfl fun i hi ↦ (hB i hi).2]
  rw [e]

/-- The local factor attached to a polynomial with constant term one. -/
noncomputable def E (q : ℕ) (p : Polynomial ℤ) : ArithmeticFunction ℤ :=
  ofPowerSeries q (PowerSeries.invOfUnit (p : PowerSeries ℤ) 1)

lemma E_mul (q : ℕ) (p : Polynomial ℤ) (h : p.coeff 0 = 1) :
    ofPowerSeries q (p : PowerSeries ℤ) * E q p = 1 := by
  rw [E, ← map_mul, PowerSeries.mul_invOfUnit _ _ (by simpa using h), map_one]

/-- The good polynomial. -/
noncomputable def gp (a q : ℤ) : Polynomial ℤ :=
  1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2

lemma gp0 (a q : ℤ) : (gp a q).coeff 0 = 1 := by simp [gp]

lemma ofPS_gp (N : ℕ) (a q : ℤ) : ofPowerSeries N ((gp a q : Polynomial ℤ) : PowerSeries ℤ) =
    1 - algebraMap ℤ (ArithmeticFunction ℤ) a * ofPowerSeries N (PowerSeries.X) +
      algebraMap ℤ (ArithmeticFunction ℤ) q * ofPowerSeries N (PowerSeries.X) ^ 2 := by
  have hC : ∀ c : ℤ, ofPowerSeries N (PowerSeries.C c) = algebraMap ℤ (ArithmeticFunction ℤ) c :=
    fun c ↦ (ofPowerSeries (R := ℤ) N).commutes c
  simp only [gp, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_one, map_add, map_sub, map_mul, map_one,
    map_pow, hC]

lemma E_inert (q : ℕ) (a : ℤ) :
    E (q ^ 2) (gp (a ^ 2 - 2 * q) (q ^ 2)) = E q (gp a q) * E q (gp (-a) q) := by
  have h1 := E_mul (q ^ 2) _ (gp0 (a ^ 2 - 2 * q) (q ^ 2))
  have h2 := E_mul q _ (gp0 a q)
  have h3 := E_mul q _ (gp0 (-a) q)
  have hX : ofPowerSeries (q ^ 2) (PowerSeries.X : PowerSeries ℤ) =
      ofPowerSeries q (PowerSeries.X) ^ 2 := by
    rw [ofPowerSeries_pow q two_ne_zero, PowerSeries.subst_X
      (PowerSeries.HasSubst.X_pow two_ne_zero), map_pow]
  have key : ofPowerSeries (q ^ 2) ((gp (a ^ 2 - 2 * q) (q ^ 2) : Polynomial ℤ) : PowerSeries ℤ) =
      ofPowerSeries q ((gp a q : Polynomial ℤ) : PowerSeries ℤ) *
        ofPowerSeries q ((gp (-a) q : Polynomial ℤ) : PowerSeries ℤ) := by
    rw [ofPS_gp, ofPS_gp, ofPS_gp, hX]
    simp only [map_sub, map_neg, map_pow, map_mul, map_ofNat]
    ring
  calc E (q ^ 2) (gp (a ^ 2 - 2 * q) (q ^ 2)) = E (q ^ 2) (gp (a ^ 2 - 2 * q) (q ^ 2)) *
        ((ofPowerSeries q ((gp a q : Polynomial ℤ) : PowerSeries ℤ) * E q (gp a q)) *
        (ofPowerSeries q ((gp (-a) q : Polynomial ℤ) : PowerSeries ℤ) * E q (gp (-a) q))) := by
          rw [h2, h3, mul_one, mul_one]
    _ = (ofPowerSeries (q ^ 2) ((gp (a ^ 2 - 2 * q) (q ^ 2) : Polynomial ℤ) : PowerSeries ℤ) *
        E (q ^ 2) (gp (a ^ 2 - 2 * q) (q ^ 2))) * (E q (gp a q) * E q (gp (-a) q)) := by
          rw [key]; ring
    _ = _ := by rw [h1, one_mul]

end QuadAF

namespace QuadPrimes

open NumberField IsDedekindDomain
open scoped Classical

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

lemma fib_finite (v : HeightOneSpectrum (𝓞 K)) :
    {w : HeightOneSpectrum (𝓞 F) | w.under (𝓞 K) = v}.Finite := by
  have h : (v.asIdeal.primesOver (𝓞 F)).Finite := by
    have := v.isMaximal
    exact IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 F)
  refine Set.Finite.of_injOn (f := HeightOneSpectrum.asIdeal) ?_ ?_ h
  · intro w hw
    refine ⟨w.isPrime, ⟨?_⟩⟩
    exact (congrArg HeightOneSpectrum.asIdeal hw).symm
  · intro a _ b _ h
    exact HeightOneSpectrum.ext h

lemma fib_ncard (v : HeightOneSpectrum (𝓞 K)) :
    {w : HeightOneSpectrum (𝓞 F) | w.under (𝓞 K) = v}.ncard = (v.asIdeal.primesOver (𝓞 F)).ncard := by
  refine Set.ncard_congr (fun w _ ↦ w.asIdeal) ?_ ?_ ?_
  · intro w hw
    refine ⟨w.isPrime, ⟨?_⟩⟩
    exact (congrArg HeightOneSpectrum.asIdeal hw).symm
  · intro a b _ _ h
    exact HeightOneSpectrum.ext h
  · rintro P ⟨hP, hP'⟩
    refine ⟨⟨P, hP, ?_⟩, ?_, rfl⟩
    · exact Ideal.ne_bot_of_mem_primesOver v.ne_bot ⟨hP, hP'⟩
    · exact HeightOneSpectrum.ext hP'.over.symm

lemma norm_eq (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 F)) (hw : w.under (𝓞 K) = v) :
    w.asIdeal.absNorm = v.asIdeal.absNorm ^ (w.asIdeal.inertiaDeg (𝓞 K)) := by
  have hv := v.isMaximal
  have hw' := w.isMaximal
  have : w.asIdeal.LiesOver v.asIdeal := ⟨(congrArg HeightOneSpectrum.asIdeal hw).symm⟩
  rw [Ideal.inertiaDeg_eq_of_isMaximal v.asIdeal w.asIdeal, Ideal.absNorm_apply, Ideal.absNorm_apply,
    Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  let : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field _
  have : Module.Finite (𝓞 K ⧸ v.asIdeal) (𝓞 F ⧸ w.asIdeal) := inferInstance
  exact Module.natCard_eq_pow_finrank (K := 𝓞 K ⧸ v.asIdeal)

/-- `g * (e * f) = 2`, with `f` the common inertia degree. -/
lemma efg [IsGalois K F] (h2 : Module.finrank K F = 2) (v : HeightOneSpectrum (𝓞 K)) :
    ∃ e f : ℕ, {w : HeightOneSpectrum (𝓞 F) | w.under (𝓞 K) = v}.ncard * (e * f) = 2 ∧
      ∀ w : HeightOneSpectrum (𝓞 F), w.under (𝓞 K) = v → w.asIdeal.inertiaDeg (𝓞 K) = f := by
  have hv := v.isMaximal
  refine ⟨v.asIdeal.ramificationIdxIn (𝓞 F), v.asIdeal.inertiaDegIn (𝓞 F), ?_, ?_⟩
  · rw [fib_ncard, Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn v.asIdeal (𝓞 F)
      Gal(F/K), IsGaloisGroup.card_eq_finrank Gal(F/K) K F, h2]
  · intro w hw
    have : w.asIdeal.LiesOver v.asIdeal := ⟨(congrArg HeightOneSpectrum.asIdeal hw).symm⟩
    have := w.isPrime
    exact (Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal w.asIdeal Gal(F/K)).symm

lemma mem_of_under (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 F))
    (hw : w.under (𝓞 K) = v) (x : 𝓞 K) : algebraMap (𝓞 K) (𝓞 F) x ∈ w.asIdeal ↔ x ∈ v.asIdeal := by
  rw [← hw]; rfl

variable [IsGalois K F] (h2 : Module.finrank K F = 2) (v : HeightOneSpectrum (𝓞 K))
  (d : 𝓞 K) (t : 𝓞 F) (ht : t ^ 2 = algebraMap (𝓞 K) (𝓞 F) d) (hd : ¬ IsSquare (d : K))
  (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) (hvd : d ∉ v.asIdeal)

include ht hd in
lemma exists_conj : ∃ σ : Gal(F/K), σ (t : F) = -t := by
  have htF : (t : F) ^ 2 = algebraMap K F d := by
    have := congrArg (algebraMap (𝓞 F) F) ht
    rw [map_pow] at this
    rw [this]; rfl
  have hne : ∃ σ : Gal(F/K), σ (t : F) ≠ t := by
    by_contra h
    push Not at h
    obtain ⟨c, hc⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (E := F) (t : F)).mpr h
    apply hd
    refine ⟨c, (algebraMap K F).injective ?_⟩
    rw [map_mul, hc, ← pow_two, htF]
  obtain ⟨σ, hσ⟩ := hne
  refine ⟨σ, ?_⟩
  have : σ (t : F) ^ 2 = (t : F) ^ 2 := by
    rw [← map_pow, htF, AlgEquiv.commutes]
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp this).resolve_left hσ

include h2 ht hd hv2 hvd in
lemma split_case (c : 𝓞 K) (hc : c ^ 2 - d ∈ v.asIdeal) :
    {w : HeightOneSpectrum (𝓞 F) | w.under (𝓞 K) = v}.ncard = 2 ∧
      ∀ w : HeightOneSpectrum (𝓞 F), w.under (𝓞 K) = v → w.asIdeal.absNorm = v.asIdeal.absNorm := by
  obtain ⟨e, f, hef, hf⟩ := efg (F := F) h2 v
  obtain ⟨σ, hσ⟩ := exists_conj d t ht hd
  have hcv : c ∉ v.asIdeal := by
    intro h
    apply hvd
    have : d = c * c - (c ^ 2 - d) := by ring
    rw [this]
    exact v.asIdeal.sub_mem (v.asIdeal.mul_mem_left _ h) hc
  -- at least two primes
  have hg : 2 ≤ {w : HeightOneSpectrum (𝓞 F) | w.under (𝓞 K) = v}.ncard := by
    have hpos : 0 < {w : HeightOneSpectrum (𝓞 F) | w.under (𝓞 K) = v}.ncard := by
      rcases Nat.eq_zero_or_pos ({w : HeightOneSpectrum (𝓞 F) | w.under (𝓞 K) = v}.ncard) with h | h
      · rw [h, zero_mul] at hef; omega
      · exact h
    obtain ⟨w, hw⟩ := (Set.ncard_pos (fib_finite v)).mp hpos
    by_contra hlt
    have h1 : {w : HeightOneSpectrum (𝓞 F) | w.under (𝓞 K) = v}.ncard = 1 := by omega
    obtain ⟨w0, hw0⟩ := Set.ncard_eq_one.mp h1
    let s : 𝓞 F ≃ₐ[𝓞 K] 𝓞 F := galRestrict (𝓞 K) K F (𝓞 F) σ
    have hst : s t = -t := by
      apply RingOfIntegers.ext
      rw [show ((s t : 𝓞 F) : F) = σ (t : F) from algebraMap_galRestrict_apply (𝓞 K) σ t, hσ]
      rfl
    have hsc : s (algebraMap (𝓞 K) (𝓞 F) c) = algebraMap (𝓞 K) (𝓞 F) c := s.commutes c
    let C : 𝓞 F := algebraMap (𝓞 K) (𝓞 F) c
    let w' : HeightOneSpectrum (𝓞 F) :=
      ⟨w.asIdeal.comap (s : 𝓞 F →+* 𝓞 F), Ideal.comap_isPrime (H := w.isPrime) .., by
        intro hbot
        apply w.ne_bot
        rw [eq_bot_iff]
        intro x hx
        have : s.symm x ∈ w.asIdeal.comap (s : 𝓞 F →+* 𝓞 F) := by
          rw [Ideal.mem_comap]
          change s (s.symm x) ∈ _
          rwa [s.apply_symm_apply]
        rw [hbot, Ideal.mem_bot] at this
        rw [Ideal.mem_bot, ← s.apply_symm_apply x, this, map_zero]⟩
    have hw' : w'.under (𝓞 K) = v := by
      rw [← (hw : w.under (𝓞 K) = v)]
      apply HeightOneSpectrum.ext
      ext x
      change s (algebraMap (𝓞 K) (𝓞 F) x) ∈ w.asIdeal ↔ algebraMap (𝓞 K) (𝓞 F) x ∈ w.asIdeal
      rw [s.commutes]
    have hww : w' = w := by
      have e1 : w ∈ ({w0} : Set _) := hw0 ▸ hw
      have e2 : w' ∈ ({w0} : Set _) := hw0 ▸ hw'
      rw [Set.mem_singleton_iff] at e1 e2
      rw [e1, e2]
    have hmem : ∀ x, x ∈ w.asIdeal → s x ∈ w.asIdeal := by
      intro x hx
      rw [← hww] at hx
      exact hx
    have h2c : algebraMap (𝓞 K) (𝓞 F) (2 * c) ∉ w.asIdeal := by
      rw [mem_of_under v w hw]
      intro h
      rcases v.isPrime.mem_or_mem h with h | h
      · exact hv2 h
      · exact hcv h
    have hprod : (C - t) * (C + t) ∈ w.asIdeal := by
      have : (C - t) * (C + t) = algebraMap (𝓞 K) (𝓞 F) (c ^ 2 - d) := by
        rw [map_sub, map_pow, ← ht]; ring
      rw [this, mem_of_under v w hw]
      exact hc
    apply h2c
    have e2 : algebraMap (𝓞 K) (𝓞 F) (2 * c) = (C - t) + (C + t) := by
      rw [map_mul, map_ofNat]; ring
    rw [e2]
    rcases w.isPrime.mem_or_mem hprod with h | h
    · refine w.asIdeal.add_mem h ?_
      have := hmem _ h
      rw [map_sub, hsc, hst, sub_neg_eq_add] at this
      exact this
    · refine w.asIdeal.add_mem ?_ h
      have := hmem _ h
      rw [map_add, hsc, hst, ← sub_eq_add_neg] at this
      exact this
  have hle : {w : HeightOneSpectrum (𝓞 F) | w.under (𝓞 K) = v}.ncard ≤ 2 :=
    Nat.le_of_dvd two_pos ⟨_, hef.symm⟩
  have heq : {w : HeightOneSpectrum (𝓞 F) | w.under (𝓞 K) = v}.ncard = 2 := le_antisymm hle hg
  refine ⟨heq, fun w hw ↦ ?_⟩
  rw [heq] at hef
  have : e * f = 1 := by omega
  rw [norm_eq v w hw, hf w hw, Nat.eq_one_of_mul_eq_one_left this, pow_one]

include h2 ht in
lemma inert_case (hc : ∀ c : 𝓞 K, c ^ 2 - d ∉ v.asIdeal) :
    {w : HeightOneSpectrum (𝓞 F) | w.under (𝓞 K) = v}.ncard = 1 ∧
      ∀ w : HeightOneSpectrum (𝓞 F), w.under (𝓞 K) = v →
        w.asIdeal.absNorm = v.asIdeal.absNorm ^ 2 := by
  obtain ⟨e, f, hef, hf⟩ := efg (F := F) h2 v
  have hpos : 0 < {w : HeightOneSpectrum (𝓞 F) | w.under (𝓞 K) = v}.ncard := by
    rcases Nat.eq_zero_or_pos ({w : HeightOneSpectrum (𝓞 F) | w.under (𝓞 K) = v}.ncard) with h | h
    · rw [h, zero_mul] at hef; omega
    · exact h
  obtain ⟨w, hw⟩ := (Set.ncard_pos (fib_finite v)).mp hpos
  have hf1 : f ≠ 1 := by
    intro h1
    have hwn := norm_eq v w hw
    rw [hf w hw, h1, pow_one] at hwn
    -- the residue extension is trivial
    have hv := v.isMaximal
    have hw' := w.isMaximal
    have hlo : w.asIdeal.LiesOver v.asIdeal := ⟨(congrArg HeightOneSpectrum.asIdeal hw).symm⟩
    let : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field _
    let φ := algebraMap (𝓞 K ⧸ v.asIdeal) (𝓞 F ⧸ w.asIdeal)
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
      Submodule.cardQuot_apply] at hwn
    have hwne : Nat.card (𝓞 F ⧸ w.asIdeal) ≠ 0 := by
      have := mt Ideal.absNorm_eq_zero_iff.mp w.ne_bot
      rwa [Ideal.absNorm_apply, Submodule.cardQuot_apply] at this
    have : Finite (𝓞 F ⧸ w.asIdeal) := Nat.finite_of_card_ne_zero hwne
    have hinj : Function.Injective φ := by
      have : Nontrivial (𝓞 F ⧸ w.asIdeal) := Ideal.Quotient.nontrivial_iff.mpr hw'.ne_top
      exact φ.injective
    have hsurj : Function.Surjective φ :=
      (hinj.bijective_of_nat_card_le hwn.le).2
    obtain ⟨c', hc'⟩ := hsurj (Ideal.Quotient.mk _ t)
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c'
    apply hc c
    rw [← mem_of_under v w hw, map_sub, map_pow, ← ht, ← Ideal.Quotient.eq_zero_iff_mem, map_sub,
      map_pow, map_pow, sub_eq_zero]
    congr 1
  have hf2 : f = 2 := by
    have : f ∣ 2 := ⟨{w : HeightOneSpectrum (𝓞 F) | w.under (𝓞 K) = v}.ncard * e, by rw [← hef]; ring⟩
    exact ((Nat.dvd_prime Nat.prime_two).mp this).resolve_left hf1
  refine ⟨?_, fun w hw ↦ by rw [norm_eq v w hw, hf w hw, hf2]⟩
  rw [hf2] at hef
  have : {w : HeightOneSpectrum (𝓞 F) | w.under (𝓞 K) = v}.ncard * e = 1 := by
    rw [← mul_assoc] at hef; omega
  exact Nat.eq_one_of_mul_eq_one_right this

end QuadPrimes

namespace BSDLocalModelTransport

open WeierstrassCurve Polynomial

section Points
variable {F : Type*} [Field F]

private lemma origin_iff (W : WeierstrassCurve F) (C : VariableChange F) :
    ((VariableChange.mk C.u 0 C.s 0) • W).toAffine.Nonsingular 0 0 ↔ W.toAffine.Nonsingular 0 0 := by
  rw [Affine.nonsingular_zero, Affine.nonsingular_zero]
  by_cases h : W.a₃ = 0 <;>
    simp [variableChange_a₆, variableChange_a₄, variableChange_a₃, h]

/-- This change preserves nonsingularity even on a singular special fiber. -/
theorem nonsingular_coord (W : WeierstrassCurve F) (C : VariableChange F) (p : F × F) :
    (C • W).toAffine.Nonsingular p.1 p.2 ↔
      W.toAffine.Nonsingular (C.u ^ 2 * p.1 + C.r) (C.u ^ 3 * p.2 + C.s * (C.u ^ 2 * p.1) + C.t) := by
  have h : VariableChange.mk 1 p.1 0 p.2 * C =
      VariableChange.mk C.u 0 C.s 0 *
        VariableChange.mk 1 (C.u ^ 2 * p.1 + C.r) 0 (C.u ^ 3 * p.2 + C.s * (C.u ^ 2 * p.1) + C.t) := by
    ext <;> simp [VariableChange.mul_def] <;> ring
  rw [Affine.nonsingular_iff_variableChange, ← mul_smul, h, mul_smul, origin_iff,
    ← Affine.nonsingular_iff_variableChange]

theorem point_card_change (W : WeierstrassCurve F) (C : VariableChange F) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  let coord (p : F × F) : F × F :=
    (C.u ^ 2 * p.1 + C.r, C.u ^ 3 * p.2 + C.s * (C.u ^ 2 * p.1) + C.t)
  let e : (F × F) ≃ (F × F) := {
    toFun := coord
    invFun p := ((p.1 - C.r) / C.u ^ 2, (p.2 - C.s * (p.1 - C.r) - C.t) / C.u ^ 3)
    left_inv p := by ext <;> (simp [coord] <;> field_simp <;> ring)
    right_inv p := by ext <;> simp [coord] <;> field_simp <;> ring }
  apply Nat.card_congr
  exact (C • W).toAffine.nonsingularPointEquiv.trans <|
    (e.subtypeEquiv (nonsingular_coord W C)).optionCongr.trans W.toAffine.nonsingularPointEquiv.symm

end Points

section Polynomial

variable {R : Type*} [CommRing R]

/-- The polynomial appearing in the registered split multiplicative test. -/
theorem node_formula (A : Type*) [CommRing A] :
    ∃ Q : WeierstrassCurve A → A[X], ∀ W, Q W =
      C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X -
        C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄) :=
  ⟨_, fun _ ↦ rfl⟩

theorem nodePolynomial_map {S : Type*} [CommRing S] (φ : R →+* S) (W : WeierstrassCurve R) :
    ((node_formula _).choose W).map φ = (node_formula _).choose (W.map φ) := by
  simp [(node_formula _).choose_spec, map_ofNat]

private lemma quad_comp (a b c u s v : R) :
    C v * (C a * X ^ 2 + C b * X - C c).comp (C u * X + C s) =
    C (v * a * u ^ 2) * X ^ 2 + C (v * (2 * a * u * s + b * u)) * X -
      C (v * (c - a * s ^ 2 - b * s)) := by
  simp only [sub_comp, add_comp, mul_comp, pow_comp, C_comp, X_comp, map_mul, map_add,
    map_sub, map_pow, map_ofNat]
  ring

variable {F : Type*} [Field F]

/-- Integral polynomial identity for the split-node test, with no inverses of
2, 3, or the discriminant. The only denominator is a power of the unit scale. -/
theorem nodePolynomial_change (W : WeierstrassCurve F) (V : VariableChange F) :
    (node_formula _).choose (V • W) =
      C ((V.u⁻¹ : Fˣ) : F) ^ 6 * ((node_formula _).choose W).comp (C (V.u : F) * X + C V.s) := by
  rw [← map_pow, (node_formula _).choose_spec, (node_formula _).choose_spec, quad_comp]
  simp only [variableChange_c₄, variableChange_a₁, variableChange_a₂, variableChange_b₂,
    variableChange_b₄, variableChange_b₆, Units.val_inv_eq_inv_val]
  congr 3
  all_goals congr 1
  all_goals field_simp <;> unfold WeierstrassCurve.c₄ <;> ring

theorem nodePolynomial_splits_iff (W : WeierstrassCurve F) (V : VariableChange F) :
    ((node_formula _).choose (V • W)).Splits ↔ ((node_formula _).choose W).Splits := by
  have fw (U : WeierstrassCurve F) (C' : VariableChange F) (h : ((node_formula _).choose U).Splits) :
      ((node_formula _).choose (C' • U)).Splits := by
    rw [nodePolynomial_change]
    refine ((Splits.C _).pow _).mul (h.comp_of_natDegree_le_one ?_)
    compute_degree
  exact ⟨fun h ↦ by simpa using fw (V • W) V⁻¹ h, fw W V⟩

end Polynomial

section Fiber
variable {F : Type*} [Field F]

open scoped Classical in
/-- The Euler polynomial read directly from a special fiber. -/
theorem fiber_formula (A : Type*) [Field A] :
    ∃ P : WeierstrassCurve A → ℤ[X], ∀ W, P W =
      let q : ℤ := Nat.card A
      let a : ℤ := q + 1 - Nat.card W.toAffine.Point
      if W.Δ ≠ 0 then 1 - C a * X + C q * X ^ 2
      else if W.c₄ ≠ 0 ∧ ((node_formula A).choose W).Splits then 1 - X
      else if W.c₄ ≠ 0 then 1 + X else 1 :=
  ⟨_, fun _ ↦ rfl⟩

theorem fiberPolynomial_change (W : WeierstrassCurve F) (V : VariableChange F) :
    (fiber_formula _).choose (V • W) = (fiber_formula _).choose W := by
  classical
  simp [(fiber_formula _).choose_spec, variableChange_Δ, variableChange_c₄, nodePolynomial_splits_iff,
    point_card_change W V]


end Fiber

section IntegralChange

variable {F : Type*} [Field F]

/-- Subtracting the b₈ transformation from r times the b₆ transformation
gives a monic quartic for r in every characteristic. -/
theorem r_quartic (W : WeierstrassCurve F) (V : VariableChange F) :
    V.r ^ 4 = W.b₄ * V.r ^ 2 + (2 * W.b₆ + (V.u : F) ^ 6 * (V • W).b₆) * V.r +
      (W.b₈ - (V.u : F) ^ 8 * (V • W).b₈) := by
  rw [variableChange_b₆, variableChange_b₈, Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma s_quadratic (W : WeierstrassCurve F) (V : VariableChange F) :
    V.s ^ 2 = -W.a₁ * V.s + (W.a₂ + 3 * V.r - (V.u : F) ^ 2 * (V • W).a₂) := by
  rw [variableChange_a₂, Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma t_quadratic (W : WeierstrassCurve F) (V : VariableChange F) :
    V.t ^ 2 = (-W.a₃ - V.r * W.a₁) * V.t +
      (W.a₆ + V.r * W.a₄ + V.r ^ 2 * W.a₂ + V.r ^ 3 - (V.u : F) ^ 6 * (V • W).a₆) := by
  rw [variableChange_a₆, Units.val_inv_eq_inv_val]
  field_simp
  ring

variable {R : Type*} [CommRing R] [IsIntegrallyClosed R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private lemma lift_quartic (x : K) (a b c : R) (h : x ^ 4 = algebraMap R K a * x ^ 2 +
    algebraMap R K b * x + algebraMap R K c) : ∃ y : R, algebraMap R K y = x := by
  refine IsIntegrallyClosed.isIntegral_iff.mp ⟨X ^ 4 - (C a * X ^ 2 + C b * X + C c),
    monic_X_pow_sub (by compute_degree; decide), ?_⟩
  simpa using sub_eq_zero.mpr h

private lemma lift_quadratic (x : K) (a b : R) (h : x ^ 2 = algebraMap R K a * x +
    algebraMap R K b) : ∃ y : R, algebraMap R K y = x := by
  refine IsIntegrallyClosed.isIntegral_iff.mp ⟨X ^ 2 - (C a * X + C b),
    monic_X_pow_sub (by compute_degree; decide), ?_⟩
  simpa using sub_eq_zero.mpr h

/-- Silverman VII.1.3(b) follows over any integrally closed domain: a change
between integral models whose scale lifts to a unit is itself integral. -/
theorem change_lifts (U W : WeierstrassCurve R) (V : VariableChange K) (u : Rˣ)
    (hu : algebraMap R K (u : R) = (V.u : K)) (hw : V • U⁄K = W⁄K) :
    ∃ C' : VariableChange R, C'.map (algebraMap R K) = V := by
  obtain ⟨r, hr⟩ := lift_quartic V.r U.b₄ (2 * U.b₆ + (u : R) ^ 6 * W.b₆)
    (U.b₈ - (u : R) ^ 8 * W.b₈) (by
      have h := r_quartic (U⁄K) V
      rw [hw] at h
      simpa [baseChange, hu, map_ofNat] using h)
  obtain ⟨s, hs⟩ := lift_quadratic V.s (-U.a₁) (U.a₂ + 3 * r - (u : R) ^ 2 * W.a₂) (by
    have h := s_quadratic (U⁄K) V
    rw [hw] at h
    simpa [baseChange, hu, hr, map_ofNat] using h)
  obtain ⟨t, ht⟩ := lift_quadratic V.t (-U.a₃ - r * U.a₁)
    (U.a₆ + r * U.a₄ + r ^ 2 * U.a₂ + r ^ 3 - (u : R) ^ 6 * W.a₆) (by
      have h := t_quadratic (U⁄K) V
      rw [hw] at h
      simpa [baseChange, hu, hr] using h)
  exact ⟨⟨u, r, s, t⟩, VariableChange.ext (Units.ext hu) hr hs ht⟩

end IntegralChange

section Local

open IsLocalRing IsDedekindDomain.HeightOneSpectrum
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private lemma val_lt_iff (a : R) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K a) < 1 ↔ residue R a = 0 :=
  (valuation_lt_one_iff_mem _ _).trans (residue_eq_zero_iff a).symm

private lemma val_one_iff (a : R) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K a) = 1 ↔ residue R a ≠ 0 :=
  (valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) a).ge_iff_eq.symm.trans <|
    not_lt.symm.trans (not_congr (val_lt_iff R a))

/-- This formula unfolds the registered local polynomial on its actual chosen
minimal model, including the split/nonsplit and additive branches. -/
theorem localPolynomial_eq_fiber (W : WeierstrassCurve K) :
    W.localPolynomial R = (fiber_formula _).choose ((W.minimal R).reduction R) := by
  classical
  let U := W.minimal R
  let D := U.reduction R
  have good : U.HasGoodReduction R ↔ D.Δ ≠ 0 := by
    rw [hasGoodReduction_iff, and_iff_right (inferInstance : IsMinimal R U),
      ← integralModel_Δ_eq R U, val_one_iff]
    simp [D, reduction]
  have mult : U.HasMultiplicativeReduction R ↔ D.Δ = 0 ∧ D.c₄ ≠ 0 := by
    rw [hasMultiplicativeReduction_iff, and_iff_right (inferInstance : IsMinimal R U), ← integralModel_Δ_eq R U,
      ← integralModel_c₄_eq R U, val_lt_iff, val_one_iff]
    simp [D, reduction]
  have split : U.HasSplitMultiplicativeReduction R ↔
      (D.Δ = 0 ∧ D.c₄ ≠ 0) ∧ ((node_formula _).choose D).Splits := by
    rw [hasSplitMultiplicativeReduction_iff]
    constructor
    · rintro ⟨hm, hs⟩
      refine ⟨mult.mp hm, ?_⟩
      rw [show D = (U.integralModel R).map (residue R) by rfl, ← nodePolynomial_map, (node_formula _).choose_spec]
      exact hs
    · rintro ⟨hm, hs⟩
      refine ⟨mult.mpr hm, ?_⟩
      rw [show D = (U.integralModel R).map (residue R) by rfl, ← nodePolynomial_map, (node_formula _).choose_spec] at hs
      exact hs
  rw [(fiber_formula _).choose_spec]
  unfold localPolynomial
  change (if U.HasGoodReduction R then _ else if U.HasSplitMultiplicativeReduction R then _
    else if U.HasMultiplicativeReduction R then _ else _) = _
  rw [good, split, mult]
  by_cases h : D.Δ = 0 <;> simp [h, D, U] at *

/-- An integral variable change descends to the special fibers of minimal models. -/
theorem reduction_change {U V : WeierstrassCurve K} [IsMinimal R U] [IsMinimal R V]
    (C' : VariableChange R) (h : C'.map (algebraMap R K) • U = V) :
    V.reduction R = C'.map (residue R) • U.reduction R := by
  have hi : C' • U.integralModel R = V.integralModel R := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
    change (C' • U.integralModel R).map (algebraMap R K) = (V.integralModel R).map (algebraMap R K)
    rw [← map_variableChange]
    change C'.map (algebraMap R K) • ((U.integralModel R)⁄K) = (V.integralModel R)⁄K
    rwa [baseChange_integralModel_eq, baseChange_integralModel_eq]
  rw [reduction, reduction, map_variableChange, hi]

/-- Equality of the registered local polynomials when an integral unit-scale
change joins their chosen minimal representatives. -/
theorem localPolynomial_eq_of_integral_change (W V : WeierstrassCurve K)
    (C' : VariableChange R) (h : C'.map (algebraMap R K) • W.minimal R = V.minimal R) :
    W.localPolynomial R = V.localPolynomial R := by
  rw [localPolynomial_eq_fiber, localPolynomial_eq_fiber, reduction_change R C' h,
    fiberPolynomial_change]

private lemma val_le_minimal (U : WeierstrassCurve K) [IsMinimal R U]
    (J : VariableChange K) [IsIntegral R (J • U)] :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (J • U).Δ ≤
      valuation K (IsDiscreteValuationRing.maximalIdeal R) U.Δ := by
  have hm := IsMinimal.val_Δ_maximal (R := R) (W := U)
  have hle : valuation_Δ_aux R (J • U) ≤ valuation_Δ_aux R ((1 : VariableChange K) • U) :=
    le_of_not_gt (fun h ↦ (maximalFor_iff_forall_gt.mp hm).2 h inferInstance)
  rw [one_smul] at hle
  change (valuation_Δ_aux R (J • U)).val ≤ (valuation_Δ_aux R U).val at hle
  simpa only [valuation_Δ_aux_eq_of_isIntegral] using hle

private lemma unit_lifts (u : Kˣ)
    (h : valuation K (IsDiscreteValuationRing.maximalIdeal R) (u : K) = 1) :
    ∃ w : Rˣ, Units.map (algebraMap R K).toMonoidHom w = u := by
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have lift (x : Kˣ) (hv : v (x : K) = 1) (hint : IsLocalization.IsInteger R (x : K)) :
      ∃ w : Rˣ, Units.map (algebraMap R K).toMonoidHom w = x := by
    obtain ⟨a, ha⟩ := hint
    rw [← ha] at hv
    have hau : IsUnit a := notMem_maximalIdeal.mp
      ((valuation_eq_one_iff_notMem (IsDiscreteValuationRing.maximalIdeal R)).mp hv)
    exact ⟨hau.unit, Units.ext (by simpa using ha)⟩
  rcases ValuationRing.isInteger_or_isInteger R (u : K) with hu | hu
  · exact lift u h hu
  · have hinv : v ((u⁻¹ : Kˣ) : K) = 1 := by simpa [v, Units.val_inv_eq_inv_val] using h
    obtain ⟨w, hw⟩ := lift u⁻¹ hinv (by simpa [Units.val_inv_eq_inv_val] using hu)
    exact ⟨w⁻¹, by rw [map_inv, hw, inv_inv]⟩

/-- A change between two minimal models of an elliptic curve is integral,
including when the residue characteristic is two or three. -/
theorem minimal_change_lifts {U W : WeierstrassCurve K} [U.IsElliptic] [IsMinimal R U]
    [IsMinimal R W] (J : VariableChange K) (hJ : J • U = W) :
    ∃ C' : VariableChange R, C'.map (algebraMap R K) = J := by
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have hJi : J⁻¹ • W = U := by rw [← hJ, inv_smul_smul]
  let : IsIntegral R (J • U) := hJ ▸ inferInstance
  let : IsIntegral R (J⁻¹ • W) := hJi ▸ inferInstance
  have hD : v (J • U).Δ = v U.Δ := le_antisymm (val_le_minimal R U J)
    (by simpa only [hJi, hJ] using val_le_minimal R W J⁻¹)
  rw [variableChange_Δ, map_mul, map_pow] at hD
  have hne : v U.Δ ≠ 0 := (map_ne_zero v).mpr U.isUnit_Δ.ne_zero
  have hp : v ((J.u⁻¹ : Kˣ) : K) ^ 12 = 1 := mul_right_cancel₀ hne (by simpa using hD)
  have hu := (pow_eq_one_iff_of_nonneg zero_le (by decide : 12 ≠ 0)).mp hp
  obtain ⟨u, hu'⟩ := unit_lifts R J.u (by simpa [Units.val_inv_eq_inv_val] using hu)
  apply change_lifts (U.integralModel R) (W.integralModel R) J u (congrArg Units.val hu')
  simpa only [baseChange_integralModel_eq] using hJ

/-- The registered local polynomial at a DVR is invariant under arbitrary
changes of variables over its fraction field. -/
theorem localPolynomial_change (W : WeierstrassCurve K) [W.IsElliptic] (J : VariableChange K) :
    (J • W).localPolynomial R = W.localPolynomial R := by
  let D := ((J • W).exists_isMinimal R).choose * J * (W.exists_isMinimal R).choose⁻¹
  have hD : D • W.minimal R = (J • W).minimal R := by simp [D, minimal, mul_smul]
  let : (W.minimal R).IsElliptic := by unfold minimal; infer_instance
  obtain ⟨C', hC'⟩ := minimal_change_lifts R D hD
  exact (localPolynomial_eq_of_integral_change R W (J • W) C' (by rw [hC', hD])).symm

end Local


end BSDLocalModelTransport

/- ===== begin EllipticCurves/Mathlib/Basic.lean and
EllipticCurves/Mathlib/AdicCompletionExtension.lean (EllipticCurves @ c4c72f486112),
three declarations ===== -/
section

open IsDedekindDomain WithZero

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- The maximal ideal of the ring of integers of the completion of `K` at `v` contracts
to `v` itself. -/
theorem comap_maximalIdeal_adicCompletionIntegers (v : HeightOneSpectrum R) :
    (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)).comap
      (algebraMap R (v.adicCompletionIntegers K)) = v.asIdeal := by
  ext x
  rw [Ideal.mem_comap, ← valuation_lt_one_iff_mem (K := K)]
  refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
    (WithZero (Multiplicative ℤ))))).trans ?_
  rw [show ((algebraMap R (v.adicCompletionIntegers K) x : v.adicCompletionIntegers K) :
    v.adicCompletion K) = ((algebraMap R K x : K) : v.adicCompletion K) from rfl,
    valuedAdicCompletion_eq_valuation']

variable (v : HeightOneSpectrum R)

/-- Any element of the ring of integers of the completion is congruent to an element of `R`
modulo the maximal ideal. -/
theorem exists_valued_sub_lt_one (x : v.adicCompletionIntegers K) :
    ∃ a : R, Valued.v ((x : v.adicCompletion K) - algebraMap R (v.adicCompletion K) a) < 1 := by
  -- approximate by an element of `K` first
  have hball : {y | Valued.v (y - (x : v.adicCompletion K)) < 1} ∈
      nhds (x : v.adicCompletion K) := by
    rw [Valued.mem_nhds]
    exact ⟨1, fun y hy ↦ by simpa using hy⟩
  obtain ⟨w, hwball, z, rfl⟩ :=
    mem_closure_iff_nhds.mp (denseRange_algebraMap (K := K) v _) _ hball
  rw [Set.mem_ofPred_eq] at hwball
  -- the approximating element is integral at `v`
  have hz1 : v.valuation K z ≤ 1 := by
    rw [show v.valuation K z = Valued.v (algebraMap K (v.adicCompletion K) z) from
      (v.valuedAdicCompletion_eq_valuation' z).symm]
    calc Valued.v (algebraMap K (v.adicCompletion K) z)
        = Valued.v (algebraMap K (v.adicCompletion K) z - (x : v.adicCompletion K)
            + (x : v.adicCompletion K)) := by ring_nf
      _ ≤ max (Valued.v (algebraMap K (v.adicCompletion K) z - (x : v.adicCompletion K)))
            (Valued.v (x : v.adicCompletion K)) := Valuation.map_add _ _ _
      _ ≤ 1 := max_le hwball.le x.2
  -- approximate the element of `K` by an element of `R`
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hz1 1
  refine ⟨a, ?_⟩
  have ha' : Valued.v (algebraMap K (v.adicCompletion K) z -
      algebraMap R (v.adicCompletion K) a) < 1 := by
    rw [IsScalarTower.algebraMap_apply R K (v.adicCompletion K), ← map_sub,
      show Valued.v (algebraMap K (v.adicCompletion K) (z - algebraMap R K a)) =
        v.valuation K (z - algebraMap R K a) from v.valuedAdicCompletion_eq_valuation' _,
      Valuation.map_sub_swap]
    simpa using ha
  calc Valued.v ((x : v.adicCompletion K) - algebraMap R (v.adicCompletion K) a)
      = Valued.v (((x : v.adicCompletion K) - algebraMap K (v.adicCompletion K) z)
          + (algebraMap K (v.adicCompletion K) z - algebraMap R (v.adicCompletion K) a)) := by
        ring_nf
    _ ≤ max _ _ := Valuation.map_add _ _ _
    _ < 1 := max_lt (by rwa [Valuation.map_sub_swap] at hwball) ha'

/-- The residue field of `v` maps isomorphically onto the residue field of the ring of
integers of the completion at `v`. -/
noncomputable def residueFieldEquivAdicCompletionIntegers :
    (R ⧸ v.asIdeal) ≃+*
      (v.adicCompletionIntegers K ⧸ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) := by
  refine RingEquiv.ofBijective (Ideal.quotientMap (IsLocalRing.maximalIdeal _)
    (algebraMap R (v.adicCompletionIntegers K))
    (le_of_eq (v.comap_maximalIdeal_adicCompletionIntegers (K := K)).symm)) ⟨?_, ?_⟩
  · exact Ideal.quotientMap_injective'
      (le_of_eq (v.comap_maximalIdeal_adicCompletionIntegers (K := K)))
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := v.exists_valued_sub_lt_one (K := K) x
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    rw [Ideal.quotientMap_mk]
    refine (Ideal.Quotient.eq).mpr ?_
    refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
      ℤᵐ⁰))).mpr ?_
    rw [show ((algebraMap R (v.adicCompletionIntegers K) a - x : v.adicCompletionIntegers K) :
      v.adicCompletion K) = algebraMap R (v.adicCompletion K) a - (x : v.adicCompletion K)
      from rfl, Valuation.map_sub_swap]
    exact ha

end IsDedekindDomain.HeightOneSpectrum

end
/- ===== end EllipticCurves/Mathlib ===== -/

/- ===== begin BSD/IdealNorms.lean (local library) ===== -/
section

/- # Prime norms and absolute convergence of norm weights -/

namespace BSDResearch

open Filter NumberField IsDedekindDomain
open scoped Topology

variable {K : Type*} [Field K] [NumberField K]

/-- The cardinality in Mathlib's local Euler factors is the absolute ideal norm. -/
theorem local_card_eq_norm (v : HeightOneSpectrum (𝓞 K)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) = v.asIdeal.absNorm :=
  Nat.card_congr (v.residueFieldEquivAdicCompletionIntegers (K := K)).symm.toEquiv

theorem local_card_northcott : Northcott (fun v : HeightOneSpectrum (𝓞 K) ↦
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))) := by
  simp only [local_card_eq_norm]
  exact ⟨fun n ↦ (Ideal.finite_setOfPred_absNorm_le n).preimage
    (fun _ _ _ _ h ↦ HeightOneSpectrum.ext h)⟩


end BSDResearch

end
/- ===== end BSD/IdealNorms.lean ===== -/

namespace QuadLocal

open WeierstrassCurve QuadBC QuadAF
open scoped Classical

section DVR

open IsLocalRing

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- The unit discriminant model is minimal (after minimumnz, weakBSD.R3.H2.R2.H2.R1.H1). -/
lemma isMinimal_of_isUnit_disc (W₀ : WeierstrassCurve R) (hΔ : IsUnit W₀.Δ) :
    IsMinimal R (W₀⁄K) := by
  have hint : IsIntegral R (W₀⁄K) := ⟨⟨W₀, rfl⟩⟩
  have hval : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) (W₀⁄K).Δ = 1 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem _).mpr
      (notMem_maximalIdeal.mpr hΔ)
  have hint1 : IsIntegral R ((1 : VariableChange K) • W₀⁄K) := by
    rw [one_smul]; exact hint
  have h1 : ((valuation_Δ_aux R ((1 : VariableChange K) • W₀⁄K)) :
      WithZero (Multiplicative ℤ)) = 1 := by
    rw [valuation_Δ_aux_eq_of_isIntegral, one_smul, hval]
  refine ⟨⟨hint1, fun D _ _ => ?_⟩⟩
  show valuation_Δ_aux R (D • W₀⁄K) ≤ valuation_Δ_aux R ((1 : VariableChange K) • W₀⁄K)
  refine Subtype.coe_le_coe.mp ?_
  rw [h1]
  exact (valuation_Δ_aux R (D • W₀⁄K)).2

theorem localPolynomial_good (V : WeierstrassCurve K) [V.IsElliptic]
    (W₀ : WeierstrassCurve R) (hΔ : IsUnit W₀.Δ) (D : VariableChange K) (h : D • V = W₀⁄K) :
    V.localPolynomial R = gp ((Nat.card (ResidueField R) : ℤ) + 1 -
      (Nat.card (W₀.map (residue R)).toAffine.Point : ℤ)) (Nat.card (ResidueField R) : ℤ) := by
  have hm := isMinimal_of_isUnit_disc R (K := K) W₀ hΔ
  have hell : (W₀⁄K).IsElliptic := by rw [← h]; infer_instance
  rw [← BSDLocalModelTransport.localPolynomial_change R V D, h,
    BSDLocalModelTransport.localPolynomial_eq_fiber]
  obtain ⟨C', hC'⟩ := BSDLocalModelTransport.minimal_change_lifts R
    (U := W₀⁄K) (W := (W₀⁄K).minimal R) ((W₀⁄K).exists_isMinimal R).choose rfl
  have hr := BSDLocalModelTransport.reduction_change R (U := W₀⁄K) (V := (W₀⁄K).minimal R) C'
    (by rw [hC']; rfl)
  have hred : (W₀⁄K).reduction R = W₀.map (residue R) := by
    have hIM : integralModel R (W₀⁄K) = W₀ := by
      apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
      exact baseChange_integralModel_eq R (W₀⁄K)
    unfold reduction
    rw [hIM]
  rw [hr, BSDLocalModelTransport.fiberPolynomial_change,
    (BSDLocalModelTransport.fiber_formula _).choose_spec, hred, if_pos, gp]
  rw [WeierstrassCurve.map_Δ, ne_eq, residue_eq_zero_iff]
  exact notMem_maximalIdeal.mpr hΔ

lemma locpoly_zero (W : WeierstrassCurve K) : (W.localPolynomial R).coeff 0 = 1 := by
  unfold WeierstrassCurve.localPolynomial
  split_ifs <;> simp

lemma point_pos {k : Type*} [Field k] [Finite k] (W : WeierstrassCurve k) :
    0 < Nat.card W.toAffine.Point := by
  have h0 : Finite (Option {xy : k × k // W.toAffine.Nonsingular xy.1 xy.2}) := inferInstance
  have : Finite W.toAffine.Point := @Finite.of_equiv _ _ h0 W.toAffine.nonsingularPointEquiv.symm
  exact Nat.card_pos

lemma locpoly_val [Finite (ResidueField R)] (W : WeierstrassCurve K) :
    (W.localPolynomial R).eval₂ (Int.castRingHom ℚ) ((Nat.card (ResidueField R) : ℚ)⁻¹) ≠ 0 := by
  have hq : 1 < Nat.card (ResidueField R) := Finite.one_lt_card
  have hq' : (1 : ℚ) < Nat.card (ResidueField R) := by exact_mod_cast hq
  have hq0 : (Nat.card (ResidueField R) : ℚ) ≠ 0 := by positivity
  unfold WeierstrassCurve.localPolynomial
  split_ifs
  · have hp : (0 : ℚ) < Nat.card ((W.minimal R).reduction R).toAffine.Point := by
      exact_mod_cast point_pos _
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X, Polynomial.eval₂_pow, Polynomial.eval₂_one, Int.coe_castRingHom]
    push_cast
    have : 1 - ((Nat.card (ResidueField R) : ℚ) + 1 -
        Nat.card ((W.minimal R).reduction R).toAffine.Point) * (Nat.card (ResidueField R) : ℚ)⁻¹ +
        (Nat.card (ResidueField R) : ℚ) * (Nat.card (ResidueField R) : ℚ)⁻¹ ^ 2 =
        (Nat.card ((W.minimal R).reduction R).toAffine.Point : ℚ) *
          (Nat.card (ResidueField R) : ℚ)⁻¹ := by
      field_simp
      ring
    rw [this]
    positivity
  · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_one]
    have := inv_lt_one_of_one_lt₀ hq'
    linarith
  · simp only [Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_one]
    positivity
  · simp

lemma locpoly_fin1 [Finite (ResidueField R)] (W : WeierstrassCurve K) :
    Fin1 (ArithmeticFunction.ofPowerSeries (Nat.card (ResidueField R))
      ((W.localPolynomial R : Polynomial ℤ) : PowerSeries ℤ)) := by
  apply Fin1.poly Finite.one_lt_card
  have h := locpoly_val R W
  rw [Polynomial.eval₂_eq_sum_range] at h
  simpa [div_eq_mul_inv] using! h

lemma locfac_mul (W : WeierstrassCurve K) :
    ArithmeticFunction.ofPowerSeries (Nat.card (ResidueField R))
      ((W.localPolynomial R : Polynomial ℤ) : PowerSeries ℤ) * W.localEulerFactor R = 1 :=
  E_mul _ _ (locpoly_zero R W)

end DVR

section Counting

lemma sw_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (a b : A) :
    (sw a b).map f = sw (f a) (f b) := by
  ext <;> simp

lemma sw_disc {A : Type*} [CommRing A] (a b d : A) :
    (sw (d ^ 2 * a) (d ^ 3 * b)).Δ = d ^ 6 * (sw a b).Δ := by
  simp [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]
  ring

/-- Point counts transport along ring equivalences (as in weakBSD.R3.H1.R2.H3). -/
lemma card_point_map_equiv {k₁ k₂ : Type*} [CommRing k₁] [CommRing k₂]
    (e : k₁ ≃+* k₂) (W : WeierstrassCurve k₁) :
    Nat.card W.toAffine.Point = Nat.card (W.map e.toRingHom).toAffine.Point :=
  Nat.card_congr
    { toFun := fun | .zero => .zero | .some x y h => .some (e x) (e y) ((W.toAffine.map_nonsingular e.injective x y).mpr h)
      invFun := fun
        | .zero => .zero
        | .some x y h => .some (e.symm x) (e.symm y) <| by
            simpa using (W.toAffine.map_nonsingular (f := e.toRingHom) e.injective (e.symm x) (e.symm y)).mp (by simpa using h)
      left_inv := by rintro (_ | _) <;> simp
      right_inv := by rintro (_ | _) <;> simp }

end Counting

section Places

open NumberField IsDedekindDomain

variable {K : Type} [Field K] [NumberField K]

lemma residue_finite (v : HeightOneSpectrum (𝓞 K)) :
    Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := by
  apply Nat.finite_of_card_ne_zero
  rw [BSDResearch.local_card_eq_norm]
  exact mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot

lemma place_poly (E : WeierstrassCurve K) [E.IsElliptic] (W₁ : WeierstrassCurve (𝓞 K))
    (C : VariableChange K) (h : C • E = W₁⁄K) (v : HeightOneSpectrum (𝓞 K)) (hΔ : W₁.Δ ∉ v.asIdeal) :
    (E⁄(v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K) =
      gp ((v.asIdeal.absNorm : ℤ) + 1 -
        Nat.card (W₁.map (Ideal.Quotient.mk v.asIdeal)).toAffine.Point) v.asIdeal.absNorm := by
  let O := v.adicCompletionIntegers K
  let W₀ : WeierstrassCurve O := W₁.map (algebraMap (𝓞 K) O)
  have hu : IsUnit W₀.Δ := by
    rw [← IsLocalRing.notMem_maximalIdeal, WeierstrassCurve.map_Δ]
    intro hm
    apply hΔ
    rw [← HeightOneSpectrum.comap_maximalIdeal_adicCompletionIntegers (K := K) v]
    exact hm
  have hE : (E⁄(v.adicCompletion K)).IsElliptic := by
    unfold WeierstrassCurve.baseChange; infer_instance
  have hD : C.map (algebraMap K (v.adicCompletion K)) • (E⁄(v.adicCompletion K)) =
      W₀⁄(v.adicCompletion K) := by
    change C.map (algebraMap K (v.adicCompletion K)) • (E.map (algebraMap K (v.adicCompletion K))) =
      (W₁.map (algebraMap (𝓞 K) O)).map (algebraMap O (v.adicCompletion K))
    rw [map_variableChange, h]
    change (W₁.map (algebraMap (𝓞 K) K)).map _ = _
    rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]
    rfl
  rw [localPolynomial_good O (E⁄(v.adicCompletion K)) W₀ hu _ hD, BSDResearch.local_card_eq_norm]
  have hc := card_point_map_equiv (v.residueFieldEquivAdicCompletionIntegers (K := K))
    (W₁.map (Ideal.Quotient.mk v.asIdeal))
  rw [hc]
  congr 4

/-- The local factor at a place. -/
noncomputable def fac (E : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K)) : ArithmeticFunction ℤ :=
  (E⁄(v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K)

/-- The local polynomial at a place as a Dirichlet polynomial. -/
noncomputable def den (E : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K)) : ArithmeticFunction ℤ :=
  ArithmeticFunction.ofPowerSeries (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)))
    (((E⁄(v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K) : Polynomial ℤ) : PowerSeries ℤ)

lemma den_mul (E : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K)) : den E v * fac E v = 1 :=
  locfac_mul _ _

lemma den_fin1 (E : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K)) : Fin1 (den E v) := by
  have := residue_finite v
  exact locpoly_fin1 _ _

lemma fac_conv (E : WeierstrassCurve K) :
    ∀ n, ∀ᶠ s in Filter.atTop, (∏ v ∈ s, fac E v) n = E.LFunction n := by
  intro n
  have := BSDResearch.local_card_northcott (K := K)
  exact ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries
    (fun v : HeightOneSpectrum (𝓞 K) ↦
      Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)))
    (fun v ↦ (E⁄(v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K))
    (fun v ↦ by simp [WeierstrassCurve.localPowerSeries]) n

lemma fac_good (E : WeierstrassCurve K) [E.IsElliptic] (W₁ : WeierstrassCurve (𝓞 K))
    (C : VariableChange K) (h : C • E = W₁⁄K) (v : HeightOneSpectrum (𝓞 K)) (hΔ : W₁.Δ ∉ v.asIdeal) :
    fac E v = QuadAF.E v.asIdeal.absNorm (gp ((v.asIdeal.absNorm : ℤ) + 1 -
        Nat.card (W₁.map (Ideal.Quotient.mk v.asIdeal)).toAffine.Point) v.asIdeal.absNorm) := by
  rw [fac, WeierstrassCurve.localEulerFactor, WeierstrassCurve.localPowerSeries,
    place_poly E W₁ C h v hΔ, BSDResearch.local_card_eq_norm, QuadAF.E]

end Places

section Good

open NumberField IsDedekindDomain QuadPrimes

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
  [IsGalois K F]

theorem good_place (h2 : Module.finrank K F = 2) (v : HeightOneSpectrum (𝓞 K))
    (a b d : 𝓞 K) (t : 𝓞 F) (ht : t ^ 2 = algebraMap (𝓞 K) (𝓞 F) d) (hd : ¬ IsSquare (d : K))
    (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) (hvd : d ∉ v.asIdeal) (hΔ : (sw a b).Δ ∉ v.asIdeal)
    (A D : WeierstrassCurve K) [A.IsElliptic] [D.IsElliptic] [(A⁄F).IsElliptic]
    (CA CD : VariableChange K) (hA : CA • A = (sw a b)⁄K)
    (hD : CD • D = (sw (d ^ 2 * a) (d ^ 3 * b))⁄K) :
    ∏ w ∈ (fib_finite (F := F) v).toFinset, fac (A⁄F) w = fac A v * fac D v := by
  have hvm := v.isMaximal
  let : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field _
  let k := 𝓞 K ⧸ v.asIdeal
  have hvn : v.asIdeal.absNorm ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot
  have hkc : Nat.card k = v.asIdeal.absNorm := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have : Finite k := Nat.finite_of_card_ne_zero (hkc ▸ hvn)
  let : Fintype k := Fintype.ofFinite k
  have hkf : Fintype.card k = v.asIdeal.absNorm := by rw [← hkc, Nat.card_eq_fintype_card]
  let m : 𝓞 K →+* k := Ideal.Quotient.mk v.asIdeal
  have hm0 : ∀ x, m x = 0 ↔ x ∈ v.asIdeal := fun x ↦ Ideal.Quotient.eq_zero_iff_mem
  have hk2 : (2 : k) ≠ 0 := by
    intro h; apply hv2; rw [← hm0, map_ofNat]; exact h
  have hmd : m d ≠ 0 := fun h ↦ hvd ((hm0 d).mp h)
  have hmΔ : (sw (m a) (m b)).Δ ≠ 0 := by
    rw [← sw_map, WeierstrassCurve.map_Δ]
    exact fun h ↦ hΔ ((hm0 _).mp h)
  have hell : (sw (m a) (m b)).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hmΔ⟩
  have hellD : (sw (m d ^ 2 * m a) (m d ^ 3 * m b)).IsElliptic :=
    ⟨isUnit_iff_ne_zero.mpr (by rw [sw_disc]; exact mul_ne_zero (pow_ne_zero _ hmd) hmΔ)⟩
  have hΔD : (sw (d ^ 2 * a) (d ^ 3 * b)).Δ ∉ v.asIdeal := by
    rw [sw_disc, ← hm0, map_mul, map_pow]
    refine mul_ne_zero (pow_ne_zero _ hmd) ?_
    rw [← WeierstrassCurve.map_Δ, sw_map]; exact hmΔ
  rw [fac_good A _ CA hA v hΔ, fac_good D _ CD hD v hΔD, sw_map, sw_map, map_mul, map_mul, map_pow,
    map_pow]
  change _ = QuadAF.E _ (gp (_ - Nat.card (sw (m a) (m b)).toAffine.Point) _) *
    QuadAF.E _ (gp (_ - Nat.card (sw (m d ^ 2 * m a) (m d ^ 3 * m b)).toAffine.Point) _)
  -- factors above
  have hAF : CA.map (algebraMap K F) • (A⁄F) =
      (sw (algebraMap (𝓞 K) (𝓞 F) a) (algebraMap (𝓞 K) (𝓞 F) b))⁄F := by
    change CA.map (algebraMap K F) • (A.map (algebraMap K F)) = _
    rw [map_variableChange, hA, ← sw_map]
    change ((sw a b).map (algebraMap (𝓞 K) K)).map _ =
      ((sw a b).map (algebraMap (𝓞 K) (𝓞 F))).map (algebraMap (𝓞 F) F)
    rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]
    rfl
  have hfw : ∀ w : HeightOneSpectrum (𝓞 F), w.under (𝓞 K) = v →
      fac (A⁄F) w = QuadAF.E w.asIdeal.absNorm (gp ((w.asIdeal.absNorm : ℤ) + 1 -
        Nat.card (sw (Ideal.Quotient.mk w.asIdeal (algebraMap (𝓞 K) (𝓞 F) a))
          (Ideal.Quotient.mk w.asIdeal (algebraMap (𝓞 K) (𝓞 F) b))).toAffine.Point)
          w.asIdeal.absNorm) := by
    intro w hw
    rw [fac_good (A⁄F) _ _ hAF w, sw_map]
    rw [← sw_map, WeierstrassCurve.map_Δ, mem_of_under v w hw]
    exact hΔ
  have hres : ∀ w : HeightOneSpectrum (𝓞 F), w.under (𝓞 K) = v →
      ∃ (kw : Type) (_ : Field kw) (_ : Fintype kw) (_ : Algebra k kw),
        Fintype.card kw = w.asIdeal.absNorm ∧
        Nat.card (sw (Ideal.Quotient.mk w.asIdeal (algebraMap (𝓞 K) (𝓞 F) a))
          (Ideal.Quotient.mk w.asIdeal (algebraMap (𝓞 K) (𝓞 F) b))).toAffine.Point =
        Nat.card ((sw (m a) (m b))⁄kw).toAffine.Point := by
    intro w hw
    have hwm := w.isMaximal
    have hlo : w.asIdeal.LiesOver v.asIdeal := ⟨(congrArg HeightOneSpectrum.asIdeal hw).symm⟩
    have hwn : w.asIdeal.absNorm ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp w.ne_bot
    have hwc : Nat.card (𝓞 F ⧸ w.asIdeal) = w.asIdeal.absNorm := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    have : Finite (𝓞 F ⧸ w.asIdeal) := Nat.finite_of_card_ne_zero (hwc ▸ hwn)
    let : Fintype (𝓞 F ⧸ w.asIdeal) := Fintype.ofFinite _
    refine ⟨𝓞 F ⧸ w.asIdeal, Ideal.Quotient.field _, this, (inferInstance : Algebra (𝓞 K ⧸ v.asIdeal) _),
      by rw [← hwc, Nat.card_eq_fintype_card], ?_⟩
    unfold WeierstrassCurve.baseChange
    rw [sw_map]
    rfl
  by_cases hs : ∃ c : 𝓞 K, c ^ 2 - d ∈ v.asIdeal
  · obtain ⟨c, hc⟩ := hs
    obtain ⟨hn, hN⟩ := split_case (F := F) h2 v d t ht hd hv2 hvd c hc
    have hcd : m d = m c ^ 2 := by
      have := (hm0 _).mpr hc
      rw [map_sub, map_pow, sub_eq_zero] at this
      exact this.symm
    have hc0 : m c ≠ 0 := by
      intro h; apply hmd; rw [hcd, h]; simp
    have hDc : Nat.card (sw (m d ^ 2 * m a) (m d ^ 3 * m b)).toAffine.Point =
        Nat.card (sw (m a) (m b)).toAffine.Point := by
      rw [hcd]; exact card_twist_sq (m c) (m a) (m b) hc0
    rw [hDc]
    have hall : ∀ w ∈ (fib_finite (F := F) v).toFinset, fac (A⁄F) w =
        QuadAF.E v.asIdeal.absNorm (gp ((v.asIdeal.absNorm : ℤ) + 1 -
          Nat.card (sw (m a) (m b)).toAffine.Point) v.asIdeal.absNorm) := by
      intro w hw
      have hw' : w.under (𝓞 K) = v := by simpa using hw
      obtain ⟨kw, iF, iT, iA, hcard, hpt⟩ := hres w hw'
      rw [hfw w hw', hpt, hN w hw']
      rw [hN w hw', ← hkf] at hcard
      have hbij : Function.Bijective (algebraMap k kw) :=
        (algebraMap k kw).injective.bijective_of_nat_card_le
          (by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard])
      rw [card_point_map_equiv (RingEquiv.ofBijective _ hbij) (sw (m a) (m b))]
      rfl
    rw [Finset.prod_congr rfl hall, Finset.prod_const, ← Set.ncard_eq_toFinset_card _ (fib_finite v), hn, pow_two]
  · push Not at hs
    obtain ⟨hn, hN⟩ := inert_case (F := F) h2 v d t ht hs
    have hsq : ¬ IsSquare (m d) := by
      rintro ⟨r, hr⟩
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective r
      apply hs c
      rw [← hm0, map_sub, map_pow, hr]
      change m c ^ 2 - m c * m c = 0
      ring
    have hDc := card_twist_nonsq hk2 (m d) (m a) (m b) hsq
    obtain ⟨w, hwf⟩ := Set.ncard_eq_one.mp hn
    have hw : w.under (𝓞 K) = v := by
      have : w ∈ ({w} : Set (HeightOneSpectrum (𝓞 F))) := rfl
      rw [← hwf] at this
      exact this
    have hfin : (fib_finite (F := F) v).toFinset = {w} := by
      ext x
      rw [Set.Finite.mem_toFinset, hwf]; simp
    obtain ⟨kw, iF, iT, iA, hcard, hpt⟩ := hres w hw
    rw [hfin, Finset.prod_singleton, hfw w hw, hpt, hN w hw]
    rw [hN w hw, ← hkf] at hcard
    have hodd : Odd (Fintype.card k) := by
      apply Nat.odd_iff.mpr
      apply FiniteField.odd_card_of_char_ne_two
      intro h
      apply hk2
      have := ringChar.Nat.cast_ringChar (R := k)
      rw [h] at this
      exact_mod_cast this
    have h1k : 1 < Fintype.card k := Fintype.one_lt_card
    have hq3 : 3 ≤ Fintype.card k := by
      obtain ⟨j, hj⟩ := hodd
      omega
    have hQ := card_quad hcard hk2 hq3 hodd (m a) (m b)
    rw [hQ, hDc, hkf]
    set n : ℤ := (Nat.card (sw (m a) (m b)).toAffine.Point : ℤ)
    set q : ℕ := v.asIdeal.absNorm
    have hin := E_inert q ((q : ℤ) + 1 - n)
    rw [show (q : ℤ) + 1 - (2 * q + 2 - n) = -((q : ℤ) + 1 - n) by ring, ← hin]
    congr 2
    push_cast; ring

end Good

section Main

open NumberField IsDedekindDomain QuadPrimes

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
  [IsGalois K F]

theorem integral_main (h2 : Module.finrank K F = 2)
    (a b d : 𝓞 K) (t : 𝓞 F) (ht : t ^ 2 = algebraMap (𝓞 K) (𝓞 F) d) (hd : ¬ IsSquare (d : K))
    (hd0 : d ≠ 0) (hΔ : (sw a b).Δ ≠ 0)
    (A D : WeierstrassCurve K) [A.IsElliptic] [D.IsElliptic] [(A⁄F).IsElliptic]
    (CA CD : VariableChange K) (hA : CA • A = (sw a b)⁄K)
    (hD : CD • D = (sw (d ^ 2 * a) (d ^ 3 * b))⁄K) :
    ∃ U V : ArithmeticFunction ℤ, Fin1 U ∧ Fin1 V ∧
      U * (A⁄F).LFunction = V * (A.LFunction * D.LFunction) := by
  let x : 𝓞 K := 2 * d * (sw a b).Δ
  have hx : x ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hd0) hΔ
  have hBfin : {v : HeightOneSpectrum (𝓞 K) | x ∈ v.asIdeal}.Finite := by
    have h : {v : HeightOneSpectrum (𝓞 K) | v.asIdeal ∣ Ideal.span {x}}.Finite := by
      apply Ideal.finite_factors
      simp [hx]
    refine h.subset ?_
    intro v hv
    exact Ideal.dvd_span_singleton.mpr hv
  let B := hBfin.toFinset
  let U : HeightOneSpectrum (𝓞 K) → ArithmeticFunction ℤ := fun v ↦
    ∏ w ∈ (fib_finite (F := F) v).toFinset, den (A⁄F) w
  let V : HeightOneSpectrum (𝓞 K) → ArithmeticFunction ℤ := fun v ↦ den A v * den D v
  refine ⟨∏ v ∈ B, U v, ∏ v ∈ B, V v,
    Fin1.prod _ _ fun v _ ↦ Fin1.prod _ _ fun w _ ↦ den_fin1 _ w,
    Fin1.prod _ _ fun v _ ↦ (den_fin1 _ v).mul (den_fin1 _ v), ?_⟩
  refine euler_fiber (fun w : HeightOneSpectrum (𝓞 F) ↦ w.under (𝓞 K)) (fib_finite (F := F))
    (f := fac (A⁄F)) (g := fun v ↦ fac A v * fac D v) (fac_conv _)
    (conv_mul (fac_conv A) (fac_conv D)) B U V ?_ ?_
  · intro v _
    refine ⟨?_, ?_⟩
    · simp only [U]
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun w _ ↦ den_mul _ w
    · simp only [V]
      rw [mul_mul_mul_comm, den_mul, den_mul, one_mul]
  · intro v hv
    have hxv : x ∉ v.asIdeal := by simpa [B] using hv
    refine good_place h2 v a b d t ht hd ?_ ?_ ?_ A D CA CD hA hD
    · exact fun h ↦ hxv (v.asIdeal.mul_mem_right _ (v.asIdeal.mul_mem_right _ h))
    · exact fun h ↦ hxv (v.asIdeal.mul_mem_right _ (v.asIdeal.mul_mem_left _ h))
    · exact fun h ↦ hxv (v.asIdeal.mul_mem_left _ h)

end Main

end QuadLocal

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H1_R1.H1 := by
  intro K F _ _ _ _ _ _ _ _ _ _ a b d t hdeg hd ht0 ht
  dsimp only
  intro hAell hDell
  classical
  open NumberField WeierstrassCurve QuadBC QuadLocal in
  let A : WeierstrassCurve K := ⟨0, 0, 0, a, b⟩
  let D : WeierstrassCurve K := ⟨0, 0, 0, d ^ 2 * a, d ^ 3 * b⟩
  have hA : A.IsElliptic := hAell
  have hD : D.IsElliptic := hDell
  have hAF : (A.baseChange F).IsElliptic := by
    unfold WeierstrassCurve.baseChange; infer_instance
  obtain ⟨m, hm⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors (NumberField.RingOfIntegers K)) ({a, b, d} : Finset K)
  have hm0 : ((m : NumberField.RingOfIntegers K) : K) ≠ 0 := by
    have := nonZeroDivisors.ne_zero m.2
    exact fun h ↦ this (NumberField.RingOfIntegers.ext (by rw [h]; rfl))
  obtain ⟨a1, ha1⟩ := hm a (by simp)
  obtain ⟨b1, hb1⟩ := hm b (by simp)
  obtain ⟨d1, hd1⟩ := hm d (by simp)
  set μ : K := ((m : NumberField.RingOfIntegers K) : K) with hμ
  have e1 : algebraMap (NumberField.RingOfIntegers K) K a1 = μ * a := ha1.trans (Algebra.smul_def _ _)
  have e2 : algebraMap (NumberField.RingOfIntegers K) K b1 = μ * b := hb1.trans (Algebra.smul_def _ _)
  have e3 : algebraMap (NumberField.RingOfIntegers K) K d1 = μ * d := hd1.trans (Algebra.smul_def _ _)
  let M : NumberField.RingOfIntegers K := m
  have eM : algebraMap (NumberField.RingOfIntegers K) K M = μ := rfl
  let a0 := M ^ 3 * a1
  let b0 := M ^ 5 * b1
  let d0 := M * d1
  have f1 : algebraMap (NumberField.RingOfIntegers K) K a0 = μ ^ 4 * a := by
    simp only [a0, map_mul, map_pow, e1, eM]; ring
  have f2 : algebraMap (NumberField.RingOfIntegers K) K b0 = μ ^ 6 * b := by
    simp only [b0, map_mul, map_pow, e2, eM]; ring
  have f3 : algebraMap (NumberField.RingOfIntegers K) K d0 = μ ^ 2 * d := by
    simp only [d0, map_mul, e3, eM]; ring
  have hdne : d ≠ 0 := by rintro rfl; exact hd IsSquare.zero
  have hT : (algebraMap K F μ * t) ^ 2 = algebraMap K F (algebraMap (NumberField.RingOfIntegers K) K d0) := by
    rw [f3, mul_pow, ht, map_mul, map_pow]
  have hTint : IsIntegral ℤ (algebraMap K F μ * t) := by
    apply IsIntegral.of_pow two_pos
    rw [hT]
    exact (NumberField.RingOfIntegers.isIntegral_coe d0).algebraMap
  let t0 : NumberField.RingOfIntegers F := ⟨_, hTint⟩
  have ht0' : t0 ^ 2 = algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers F) d0 := by
    apply NumberField.RingOfIntegers.ext
    exact (map_pow (algebraMap (NumberField.RingOfIntegers F) F) t0 2).trans hT
  have hdsq : ¬ IsSquare (d0 : K) := by
    rintro ⟨s, hs⟩
    apply hd
    refine ⟨s / μ, ?_⟩
    have hs' : μ ^ 2 * d = s * s := f3.symm.trans hs
    field_simp
    linear_combination hs'
  have hd00 : d0 ≠ 0 := by
    intro h
    have := f3
    rw [h, map_zero] at this
    exact mul_ne_zero (pow_ne_zero 2 hm0) hdne this.symm
  let u : Kˣ := (Units.mk0 μ hm0)⁻¹
  let CA : WeierstrassCurve.VariableChange K := ⟨u, 0, 0, 0⟩
  let CD : WeierstrassCurve.VariableChange K := ⟨u ^ 2, 0, 0, 0⟩
  have hCA : CA • A = (QuadBC.sw a0 b0).baseChange K := by
    unfold WeierstrassCurve.baseChange
    rw [QuadLocal.sw_map, f1, f2]
    ext <;> simp [CA, A, u, WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆]
  have hCD : CD • D = (QuadBC.sw (d0 ^ 2 * a0) (d0 ^ 3 * b0)).baseChange K := by
    unfold WeierstrassCurve.baseChange
    have g1 : algebraMap (NumberField.RingOfIntegers K) K (d0 ^ 2 * a0) =
        (μ ^ 2 * d) ^ 2 * (μ ^ 4 * a) := by rw [map_mul, map_pow, f1, f3]
    have g2 : algebraMap (NumberField.RingOfIntegers K) K (d0 ^ 3 * b0) =
        (μ ^ 2 * d) ^ 3 * (μ ^ 6 * b) := by rw [map_mul, map_pow, f2, f3]
    rw [QuadLocal.sw_map, g1, g2]
    ext <;> simp [CD, D, u, WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆] <;> ring
  have hΔ : (QuadBC.sw a0 b0).Δ ≠ 0 := by
    intro h
    have hell : ((QuadBC.sw a0 b0).baseChange K).IsElliptic := by rw [← hCA]; infer_instance
    have := (((QuadBC.sw a0 b0).baseChange K).isElliptic_iff.mp hell).ne_zero
    apply this
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, h, map_zero]
  obtain ⟨U, V, hU, hV, hUV⟩ := QuadLocal.integral_main hdeg a0 b0 d0 t0 ht0' hdsq hd00 hΔ
    A D CA CD hCA hCD
  obtain ⟨S, hS, hS1⟩ := hU.shift
  obtain ⟨T, hT', hT1⟩ := hV.shift
  exact ⟨U, V, S, T, hS, hT', hS1, hT1, hUV⟩
