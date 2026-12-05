import OMAStatements.S_arxiv_2506_06463
import Mathlib

/-!
# Reduction of arxiv-2506.06463 (Galois groups of random integer matrices, Conjecture 1.2)

Anderson and O'Dorney conjecture that the number `M_n(T)` of integer `n × n` matrices with entries
in `[-T, T]` whose characteristic polynomial does not have Galois group `S_n` satisfies
`M_n(T) ≍ T ^ (n ^ 2 - n + 1) * log T`.

Proved here, with no hypothesis:

* `card_gal_le_factorial`, `card_gal_mul_le`: the Galois group of a rational polynomial of degree
  `d` has at most `d !` elements, and that of a product `f * g` at most `(deg f) ! * (deg g) !`.
* `not_gal_equiv_perm_of_mul`, `not_gal_equiv_perm_of_isRoot`: a rational polynomial of degree
  `n` that factors as `f * g` with both factors of positive degree, or that has degree `n ≥ 2`
  and a rational root, does not have Galois group isomorphic to `S_n`.
* `exceptional_of_charpoly_eq_mul`, `exceptional_of_isRoot`, `exceptional_of_int_isRoot`,
  `exceptional_of_det_eq_zero`, `exceptional_of_mulVec_eq`: an integer matrix is `Exceptional` as
  soon as its characteristic polynomial is reducible over `ℚ`, or (for `n ≥ 2`) has a rational
  root, or an integer root `k`, or `k I - A` is singular, or `A` has a nonzero integer
  eigenvector with integer eigenvalue.
* `finite_box`, `card_intEigen_le_exceptionalCount`: the box is finite, so the matrices in the box
  with an integer eigenvalue are counted by `exceptionalCount n T`.
* `exists_int_root_of_exceptional`: for `n = 2` the converse holds. An exceptional `2 × 2`
  matrix has an integer eigenvalue, because an irreducible rational quadratic has Galois group
  `S_2` (`gal_equiv_perm_of_irreducible`) and a monic integer polynomial has only integer
  rational roots.
* `ncard_fin_two_le`, `card_quad_le`: the `2 × 2` integer matrices `[a, b; c, d]` with entries in
  `[-N, N]` and `(k - a) (k - d) = b c` for some integer `k` number at most
  `2 (2 N + 1) ^ 3 + 16 (2 N + 1) Q`, where `Q` counts the `(x, y, z, w)` in `[1, 3 N] ^ 4` with
  `x y`, `z w`, `x z`, `y w ≤ 3 N`, and `Q ≤ 2 (3 N) ^ 2 (1 + log (3 N))`.
* `upper_bound_two`: so `exceptionalCount 2 T ≤ 2646 * T ^ 3 * log T` for `T ≥ 3`. This is the
  upper bound of Conjecture 1.2 for `n = 2`.
* `shift_count`, `intEigen_lower_of_singular`: the shift argument of Section 2 of the paper.
  The map `(k, B) ↦ B + k I` on `{0, …, ⌊T / 2⌋} × {singular B in the box of size T / 2}` lands
  in the matrices with an integer eigenvalue and has fibres of size at most `n`. So a lower bound
  `≫ T ^ (n ^ 2 - n) * log T` for singular matrices gives the lower bound of Conjecture 1.2.

What is left:

* `H1`: the number of singular integer `n × n` matrices with entries in `[-T, T]` is
  `≫ T ^ (n ^ 2 - n) * log T`. This is the lower half of Katznelson's theorem on singular
  matrices in a box, a known result with no Galois theory in it. It is not formalized here.
* `H2`: the upper bound `M_n(T) ≪ T ^ (n ^ 2 - n + 1) * log T` for `n ≥ 3`. This is the open
  part of the conjecture.
-/

namespace OMA.R_arxiv_2506_06463_R1

open OMA.S_arxiv_2506_06463 Polynomial

/-- Katznelson's lower bound: the number of singular integer `n × n` matrices with entries in
`[-T, T]` has order at least `T ^ (n ^ 2 - n) * log T`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∃ c T₀ : ℝ, 0 < c ∧ 1 < T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        c * (T ^ (n ^ 2 - n) * Real.log T) ≤
          (Nat.card {B : Matrix (Fin n) (Fin n) ℤ //
            (∀ i j, |(B i j : ℝ)| ≤ T) ∧ B.det = 0} : ℝ)

/-- The upper bound of Conjecture 1.2 for `n ≥ 3`. This is the open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∃ C T₀ : ℝ, 0 < C ∧ 1 < T₀ ∧
      ∀ T : ℝ, T₀ ≤ T → (exceptionalCount n T : ℝ) ≤ C * scale n T

/-! ### The size of the Galois group of a polynomial -/

/-- The Galois group of a polynomial of degree `d` has at most `d !` elements. -/
theorem card_gal_le_factorial (q : ℚ[X]) : Nat.card q.Gal ≤ q.natDegree.factorial := by
  have : Fact ((q.map (algebraMap ℚ q.SplittingField)).Splits) := ⟨SplittingField.splits q⟩
  have h1 : Nat.card q.Gal ≤ Nat.card (Equiv.Perm (q.rootSet q.SplittingField)) :=
    Nat.card_le_card_of_injective _ (Gal.galActionHom_injective q q.SplittingField)
  rw [Nat.card_perm, Nat.card_coe_set_eq] at h1
  exact h1.trans (Nat.factorial_le (ncard_rootSet_le q _))

/-- The Galois group of `f * g` has at most `(deg f) ! * (deg g) !` elements. -/
theorem card_gal_mul_le (f g : ℚ[X]) :
    Nat.card (f * g).Gal ≤ f.natDegree.factorial * g.natDegree.factorial := by
  have h1 : Nat.card (f * g).Gal ≤ Nat.card (f.Gal × g.Gal) :=
    Nat.card_le_card_of_injective _ (Gal.restrictProd_injective f g)
  rw [Nat.card_prod] at h1
  exact h1.trans (Nat.mul_le_mul (card_gal_le_factorial f) (card_gal_le_factorial g))

/-- `a ! * b ! < (a + b) !` when `a` and `b` are at least 1. -/
theorem factorial_mul_factorial_lt {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a.factorial * b.factorial < (a + b).factorial := by
  induction b, hb using Nat.le_induction with
  | base =>
    rw [Nat.factorial_one, mul_one, Nat.factorial_succ]
    exact lt_mul_of_one_lt_left (Nat.factorial_pos a) (by omega)
  | succ b hb ih =>
    calc a.factorial * (b + 1).factorial
        = (b + 1) * (a.factorial * b.factorial) := by rw [Nat.factorial_succ]; ring
      _ < (b + 1) * (a + b).factorial := mul_lt_mul_of_pos_left ih (Nat.succ_pos b)
      _ ≤ (a + b + 1) * (a + b).factorial :=
          Nat.mul_le_mul_right (a + b).factorial (by omega)
      _ = (a + (b + 1)).factorial := by rw [← add_assoc, Nat.factorial_succ]

/-- A rational polynomial of degree `n` that factors as `f * g` with `f` and `g` of positive
degree does not have Galois group isomorphic to the symmetric group `S_n`. -/
theorem not_gal_equiv_perm_of_mul {n : ℕ} {f g : ℚ[X]} (hdeg : (f * g).natDegree = n)
    (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) :
    ¬ Nonempty ((f * g).Gal ≃* Equiv.Perm (Fin n)) := by
  rintro ⟨e⟩
  have hcard : Nat.card (f * g).Gal = n.factorial := by
    rw [Nat.card_congr e.toEquiv, Nat.card_perm, Nat.card_fin]
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hg
  have hsum : f.natDegree + g.natDegree = n := by rw [← natDegree_mul hf0 hg0, hdeg]
  have hle := card_gal_mul_le f g
  have hlt := factorial_mul_factorial_lt hf hg
  rw [hsum] at hlt
  omega

/-- A rational polynomial of degree `n ≥ 2` with a rational root does not have Galois group
isomorphic to the symmetric group `S_n`. -/
theorem not_gal_equiv_perm_of_isRoot {n : ℕ} (hn : 2 ≤ n) {p : ℚ[X]} (hdeg : p.natDegree = n)
    {r : ℚ} (hr : p.IsRoot r) : ¬ Nonempty (p.Gal ≃* Equiv.Perm (Fin n)) := by
  rintro ⟨e⟩
  have hcard : Nat.card p.Gal = n.factorial := by
    rw [Nat.card_congr e.toEquiv, Nat.card_perm, Nat.card_fin]
  have hfac : (X - C r) * (p /ₘ (X - C r)) = p := mul_divByMonic_eq_iff_isRoot.mpr hr
  have hqdeg : (p /ₘ (X - C r)).natDegree = n - 1 := by
    rw [natDegree_divByMonic p (monic_X_sub_C r), natDegree_X_sub_C, hdeg]
  have hle : Nat.card p.Gal ≤ (n - 1).factorial := by
    have h := card_gal_mul_le (X - C r) (p /ₘ (X - C r))
    rwa [hfac, hqdeg, natDegree_X_sub_C, Nat.factorial_one, one_mul] at h
  have hlt : (n - 1).factorial < n.factorial := (Nat.factorial_lt (by omega)).mpr (by omega)
  omega

/-! ### Exceptional matrices -/

/-- If the characteristic polynomial of `A` has a rational root, then `A` is exceptional. -/
theorem exceptional_of_isRoot {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ) {r : ℚ}
    (hr : (A.map (fun x : ℤ => (x : ℚ))).charpoly.IsRoot r) : Exceptional A := by
  have hdeg : (A.map (fun x : ℤ => (x : ℚ))).charpoly.natDegree = n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  exact not_gal_equiv_perm_of_isRoot hn hdeg hr

/-- If the characteristic polynomial of `A` factors over `ℚ` into two factors of positive degree,
then `A` is exceptional. -/
theorem exceptional_of_charpoly_eq_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) {f g : ℚ[X]}
    (hfg : (A.map (fun x : ℤ => (x : ℚ))).charpoly = f * g)
    (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) : Exceptional A := by
  have hdeg : (f * g).natDegree = n := by
    rw [← hfg, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have h := not_gal_equiv_perm_of_mul hdeg hf hg
  show ¬ Nonempty ((A.map (fun x : ℤ => (x : ℚ))).charpoly.Gal ≃* Equiv.Perm (Fin n))
  rw [hfg]
  exact h

/-- If the characteristic polynomial of `A` has an integer root, then `A` is exceptional. -/
theorem exceptional_of_int_isRoot {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ) {k : ℤ}
    (hk : A.charpoly.IsRoot k) : Exceptional A := by
  refine exceptional_of_isRoot hn A (r := (k : ℚ)) ?_
  have hmap : (A.map (fun x : ℤ => (x : ℚ))).charpoly = A.charpoly.map (Int.castRingHom ℚ) :=
    Matrix.charpoly_map A (Int.castRingHom ℚ)
  rw [hmap, IsRoot.def, eval_intCast_map, Int.cast_id, hk.eq_zero, map_zero]

/-- An integer `k` is a root of the characteristic polynomial of `A` exactly when `k I - A` is
singular. -/
theorem charpoly_isRoot_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (k : ℤ) :
    A.charpoly.IsRoot k ↔ (Matrix.scalar (Fin n) k - A).det = 0 := by
  rw [IsRoot.def, Matrix.eval_charpoly]

/-- If `k I - A` is singular for an integer `k`, then `A` is exceptional. -/
theorem exceptional_of_det_eq_zero {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ) (k : ℤ)
    (h : (Matrix.scalar (Fin n) k - A).det = 0) : Exceptional A :=
  exceptional_of_int_isRoot hn A ((charpoly_isRoot_iff A k).mpr h)

/-- If `A` has a nonzero integer eigenvector with integer eigenvalue, then `A` is exceptional. -/
theorem exceptional_of_mulVec_eq {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ) (k : ℤ)
    (v : Fin n → ℤ) (hv : v ≠ 0) (h : A.mulVec v = k • v) : Exceptional A := by
  refine exceptional_of_det_eq_zero hn A k ?_
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, h]
  ext i
  simp

/-! ### Counting -/

/-- Only finitely many integer matrices have all entries in `[-T, T]`. -/
theorem finite_box (n : ℕ) (T : ℝ) :
    {A : Matrix (Fin n) (Fin n) ℤ | ∀ i j, |(A i j : ℝ)| ≤ T}.Finite := by
  have hsub : {A : Matrix (Fin n) (Fin n) ℤ | ∀ i j, |(A i j : ℝ)| ≤ T} ⊆
      Set.pi Set.univ (fun _ : Fin n => Set.pi Set.univ
        (fun _ : Fin n => Set.Icc (-⌈T⌉) ⌈T⌉)) := by
    intro A hA i _ j _
    have h := abs_le.mp (hA i j)
    have hT := Int.le_ceil T
    constructor
    · have h1 : ((-⌈T⌉ : ℤ) : ℝ) ≤ (A i j : ℝ) := by push_cast; linarith
      exact_mod_cast h1
    · have h1 : (A i j : ℝ) ≤ ((⌈T⌉ : ℤ) : ℝ) := by linarith
      exact_mod_cast h1
  exact (Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _).subset hsub

/-- The matrices in the box with an integer eigenvalue are exceptional, so there are at most
`exceptionalCount n T` of them. -/
theorem card_intEigen_le_exceptionalCount {n : ℕ} (hn : 2 ≤ n) (T : ℝ) :
    Nat.card {A : Matrix (Fin n) (Fin n) ℤ //
      (∀ i j, |(A i j : ℝ)| ≤ T) ∧ ∃ k : ℤ, A.charpoly.IsRoot k} ≤ exceptionalCount n T := by
  unfold exceptionalCount
  have : Finite {A : Matrix (Fin n) (Fin n) ℤ //
      (∀ i j, |(A i j : ℝ)| ≤ T) ∧ Exceptional A} :=
    ((finite_box n T).subset fun A h => h.1).to_subtype
  exact Nat.card_le_card_of_injective
    (fun A => ⟨A.1, A.2.1, by
      obtain ⟨k, hk⟩ := A.2.2
      exact exceptional_of_int_isRoot hn A.1 hk⟩)
    (fun A B h => by
      have h' := congrArg Subtype.val h
      exact Subtype.ext h')

/-! ### From singular matrices to matrices with an integer eigenvalue -/

/-- If `B` is singular, then `k` is an eigenvalue of `B + k I`. -/
theorem isRoot_charpoly_add_scalar {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (k : ℤ)
    (hB : B.det = 0) : (B + Matrix.scalar (Fin n) k).charpoly.IsRoot k := by
  rw [charpoly_isRoot_iff]
  have h : Matrix.scalar (Fin n) k - (B + Matrix.scalar (Fin n) k) = -B := by abel
  rw [h, Matrix.det_neg, hB, mul_zero]

/-- The shift argument of Section 2 of the paper. The map `(k, B) ↦ B + k I` sends
`{0, …, N} × {singular B in the box of size T / 2}` to the matrices in the box of size `T` with
an integer eigenvalue, and every fibre has at most `n` elements, because `k` is a root of the
characteristic polynomial of the image. -/
theorem shift_count {n : ℕ} (N : ℕ) (T : ℝ) (hN : (N : ℝ) ≤ T / 2) :
    (N + 1) * Nat.card {B : Matrix (Fin n) (Fin n) ℤ //
        (∀ i j, |(B i j : ℝ)| ≤ T / 2) ∧ B.det = 0} ≤
      n * Nat.card {A : Matrix (Fin n) (Fin n) ℤ //
        (∀ i j, |(A i j : ℝ)| ≤ T) ∧ ∃ k : ℤ, A.charpoly.IsRoot k} := by
  have hfS : {B : Matrix (Fin n) (Fin n) ℤ |
      (∀ i j, |(B i j : ℝ)| ≤ T / 2) ∧ B.det = 0}.Finite :=
    (finite_box n (T / 2)).subset fun B h => h.1
  have hfE : {A : Matrix (Fin n) (Fin n) ℤ |
      (∀ i j, |(A i j : ℝ)| ≤ T) ∧ ∃ k : ℤ, A.charpoly.IsRoot k}.Finite :=
    (finite_box n T).subset fun A h => h.1
  have hS : Nat.card {B : Matrix (Fin n) (Fin n) ℤ //
      (∀ i j, |(B i j : ℝ)| ≤ T / 2) ∧ B.det = 0} = hfS.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card _ hfS]
    exact Nat.card_coe_set_eq {B : Matrix (Fin n) (Fin n) ℤ |
      (∀ i j, |(B i j : ℝ)| ≤ T / 2) ∧ B.det = 0}
  have hE : Nat.card {A : Matrix (Fin n) (Fin n) ℤ //
      (∀ i j, |(A i j : ℝ)| ≤ T) ∧ ∃ k : ℤ, A.charpoly.IsRoot k} = hfE.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card _ hfE]
    exact Nat.card_coe_set_eq {A : Matrix (Fin n) (Fin n) ℤ |
      (∀ i j, |(A i j : ℝ)| ≤ T) ∧ ∃ k : ℤ, A.charpoly.IsRoot k}
  rw [hS, hE]
  let f : ℕ × Matrix (Fin n) (Fin n) ℤ → Matrix (Fin n) (Fin n) ℤ :=
    fun x => x.2 + Matrix.scalar (Fin n) (x.1 : ℤ)
  have hT2 : (0 : ℝ) ≤ T / 2 := le_trans (Nat.cast_nonneg N) hN
  have himg : (Finset.range (N + 1) ×ˢ hfS.toFinset).image f ⊆ hfE.toFinset := by
    intro A hA
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨hk, hB⟩ := Finset.mem_product.mp hx
    have hB' := hfS.mem_toFinset.mp hB
    refine hfE.mem_toFinset.mpr
      ⟨fun i j => ?_, (x.1 : ℤ), isRoot_charpoly_add_scalar x.2 x.1 hB'.2⟩
    have hk' : (x.1 : ℝ) ≤ T / 2 :=
      le_trans (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hN
    have hb := abs_le.mp (hB'.1 i j)
    have hentry : f x i j = x.2 i j + if i = j then (x.1 : ℤ) else 0 := by
      show (x.2 + Matrix.scalar (Fin n) (x.1 : ℤ)) i j = _
      rw [Matrix.add_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
    rw [hentry, Int.cast_add]
    have hδ : (0 : ℝ) ≤ ((if i = j then (x.1 : ℤ) else 0 : ℤ) : ℝ) ∧
        ((if i = j then (x.1 : ℤ) else 0 : ℤ) : ℝ) ≤ T / 2 := by
      split_ifs
      · exact ⟨by positivity, by exact_mod_cast hk'⟩
      · exact ⟨by simp, by simpa using hT2⟩
    exact abs_le.mpr ⟨by linarith [hδ.1, hδ.2], by linarith [hδ.1, hδ.2]⟩
  have hfib : ∀ A ∈ (Finset.range (N + 1) ×ˢ hfS.toFinset).image f,
      ((Finset.range (N + 1) ×ˢ hfS.toFinset).filter (fun x => f x = A)).card ≤ n := by
    intro A _
    have hroots : A.charpoly.roots.toFinset.card ≤ n :=
      calc A.charpoly.roots.toFinset.card ≤ Multiset.card A.charpoly.roots :=
            Multiset.toFinset_card_le _
        _ ≤ A.charpoly.natDegree := Polynomial.card_roots' _
        _ = n := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    refine (Finset.card_le_card_of_injOn (fun x => (x.1 : ℤ)) ?_ ?_).trans hroots
    · intro x hx
      obtain ⟨hxs, hxA⟩ := Finset.mem_filter.mp hx
      have hB' := hfS.mem_toFinset.mp (Finset.mem_product.mp hxs).2
      have hroot := isRoot_charpoly_add_scalar x.2 x.1 hB'.2
      rw [show x.2 + Matrix.scalar (Fin n) (x.1 : ℤ) = A from hxA] at hroot
      exact Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero).mpr hroot)
    · intro x hx y hy hxy
      have hxA : x.2 + Matrix.scalar (Fin n) (x.1 : ℤ) = A := (Finset.mem_filter.mp hx).2
      have hyA : y.2 + Matrix.scalar (Fin n) (y.1 : ℤ) = A := (Finset.mem_filter.mp hy).2
      have hxy' : (x.1 : ℤ) = (y.1 : ℤ) := hxy
      have h1 : x.1 = y.1 := by exact_mod_cast hxy'
      have h2 := hxA.trans hyA.symm
      rw [h1] at h2
      exact Prod.ext h1 (add_right_cancel h2)
  have h := Finset.card_le_mul_card_image (Finset.range (N + 1) ×ˢ hfS.toFinset) n hfib
  rw [Finset.card_product, Finset.card_range] at h
  exact h.trans (Nat.mul_le_mul_left n (Finset.card_le_card himg))

/-- The real inequality behind the lower bound. -/
theorem lower_algebra (c T S E nR : ℝ) (m : ℕ) (F : ℝ) (hc : 0 < c) (hT4 : 4 ≤ T)
    (hn : 0 < nR) (hS0 : 0 ≤ S) (hS : c * ((T / 2) ^ m * Real.log (T / 2)) ≤ S)
    (hF : T / 2 ≤ F) (hshift : F * S ≤ nR * E) :
    c / (nR * 2 ^ (m + 2)) * (T ^ (m + 1) * Real.log T) ≤ E := by
  have hTpos : (0 : ℝ) < T := by linarith
  have hlog : Real.log T / 2 ≤ Real.log (T / 2) := by
    rw [Real.log_div hTpos.ne' (by norm_num)]
    have h4 : Real.log 4 ≤ Real.log T := Real.log_le_log (by norm_num) hT4
    have h42 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith
  have hW : (0 : ℝ) < 2 ^ (m + 1) := by positivity
  have hP : T ^ (m + 1) = 2 ^ (m + 1) * (T / 2) ^ (m + 1) := by
    rw [← mul_pow]
    congr 1
    ring
  have hTm : (0 : ℝ) ≤ (T / 2) ^ m := by positivity
  have key : c * (T / 2) ^ (m + 1) * (Real.log T / 2) ≤ nR * E :=
    calc c * (T / 2) ^ (m + 1) * (Real.log T / 2)
        = T / 2 * (c * ((T / 2) ^ m * (Real.log T / 2))) := by ring
      _ ≤ T / 2 * (c * ((T / 2) ^ m * Real.log (T / 2))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          refine mul_le_mul_of_nonneg_left ?_ hc.le
          exact mul_le_mul_of_nonneg_left hlog hTm
      _ ≤ T / 2 * S := mul_le_mul_of_nonneg_left hS (by linarith)
      _ ≤ F * S := mul_le_mul_of_nonneg_right hF hS0
      _ ≤ nR * E := hshift
  have hden : (0 : ℝ) < nR * 2 ^ (m + 2) := mul_pos hn (by positivity)
  have h2 : (2 : ℝ) ^ (m + 2) = 2 ^ (m + 1) * 2 := by ring
  rw [div_mul_eq_mul_div, div_le_iff₀ hden, hP, h2]
  have h3 := mul_le_mul_of_nonneg_left key (mul_pos hW (by norm_num : (0 : ℝ) < 2)).le
  nlinarith [h3]

/-- Katznelson's lower bound for singular matrices gives the lower bound for matrices with an
integer eigenvalue. -/
theorem intEigen_lower_of_singular {n : ℕ} (hn : 2 ≤ n)
    (h : ∃ c T₀ : ℝ, 0 < c ∧ 1 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      c * (T ^ (n ^ 2 - n) * Real.log T) ≤
        (Nat.card {B : Matrix (Fin n) (Fin n) ℤ //
          (∀ i j, |(B i j : ℝ)| ≤ T) ∧ B.det = 0} : ℝ)) :
    ∃ c T₀ : ℝ, 0 < c ∧ 1 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      c * scale n T ≤
        (Nat.card {A : Matrix (Fin n) (Fin n) ℤ //
          (∀ i j, |(A i j : ℝ)| ≤ T) ∧ ∃ k : ℤ, A.charpoly.IsRoot k} : ℝ) := by
  obtain ⟨c, T₀, hc, hT₀, hS⟩ := h
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine ⟨c / (n * 2 ^ (n ^ 2 - n + 2)), max (2 * T₀) 4,
    div_pos hc (mul_pos hnpos (by positivity)), lt_max_of_lt_right (by norm_num),
    fun T hT => ?_⟩
  have hT4 : 4 ≤ T := le_trans (le_max_right _ _) hT
  have hT2 : T₀ ≤ T / 2 := by linarith [le_max_left (2 * T₀) 4]
  have hshift : (((⌊T / 2⌋₊ : ℕ) : ℝ) + 1) *
      (Nat.card {B : Matrix (Fin n) (Fin n) ℤ //
        (∀ i j, |(B i j : ℝ)| ≤ T / 2) ∧ B.det = 0} : ℝ) ≤
      n * (Nat.card {A : Matrix (Fin n) (Fin n) ℤ //
        (∀ i j, |(A i j : ℝ)| ≤ T) ∧ ∃ k : ℤ, A.charpoly.IsRoot k} : ℝ) := by
    exact_mod_cast shift_count (n := n) ⌊T / 2⌋₊ T (Nat.floor_le (by linarith))
  exact lower_algebra c T _ _ n (n ^ 2 - n) _ hc hT4 hnpos (Nat.cast_nonneg _)
    (hS (T / 2) hT2) (Nat.lt_floor_add_one _).le hshift

/-! ### The upper bound for `n = 2` -/

/-- The Galois group of an irreducible rational quadratic is isomorphic to `S_2`. -/
theorem gal_equiv_perm_of_irreducible {p : ℚ[X]} (hirr : Irreducible p)
    (hdeg : p.natDegree = 2) : Nonempty (p.Gal ≃* Equiv.Perm (Fin 2)) := by
  have hdvd : 2 ∣ Nat.card p.Gal := by
    have h := Gal.prime_degree_dvd_card hirr (by rw [hdeg]; exact Nat.prime_two)
    rwa [hdeg] at h
  have hle : Nat.card p.Gal ≤ 2 := by
    have h := card_gal_le_factorial p
    rwa [hdeg, Nat.factorial_two] at h
  have hpos : 0 < Nat.card p.Gal := Nat.card_pos
  have hcard : Nat.card p.Gal = 2 := by omega
  have hperm : Nat.card (Equiv.Perm (Fin 2)) = 2 := by
    rw [Nat.card_perm, Nat.card_fin, Nat.factorial_two]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨mulEquivOfPrimeCardEq hcard hperm⟩

/-- For `n = 2`, an exceptional matrix has an integer eigenvalue. -/
theorem exists_int_root_of_exceptional (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : Exceptional A) :
    ∃ k : ℤ, A.charpoly.IsRoot k := by
  by_contra hno
  have hmap : (A.map (fun x : ℤ => (x : ℚ))).charpoly = A.charpoly.map (Int.castRingHom ℚ) :=
    Matrix.charpoly_map A (Int.castRingHom ℚ)
  have hdeg : (A.map (fun x : ℤ => (x : ℚ))).charpoly.natDegree = 2 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hmonic : (A.map (fun x : ℤ => (x : ℚ))).charpoly.Monic := Matrix.charpoly_monic _
  have hirr : Irreducible (A.map (fun x : ℤ => (x : ℚ))).charpoly := by
    rw [hmonic.irreducible_iff_roots_eq_zero_of_degree_le_three (le_of_eq hdeg.symm)
      (by rw [hdeg]; norm_num)]
    refine Multiset.eq_zero_of_forall_notMem fun r hr => hno ?_
    have hr' : (A.charpoly.map (Int.castRingHom ℚ)).IsRoot r := by
      rw [← hmap]
      exact (mem_roots hmonic.ne_zero).mp hr
    have haeval : aeval r A.charpoly = 0 := by
      rw [aeval_def, ← eval_map]
      exact hr'
    obtain ⟨k, hk⟩ := RingHom.mem_rangeS.mp
      (isInteger_of_is_root_of_monic (Matrix.charpoly_monic A) haeval)
    have hk' : (k : ℚ) = r := by simpa using hk
    have h4 := hr'.eq_zero
    rw [← hk', eval_intCast_map, Int.cast_id] at h4
    exact ⟨k, by simpa using h4⟩
  exact hA (gal_equiv_perm_of_irreducible hirr hdeg)

/-- The integer roots of the characteristic polynomial of a `2 × 2` matrix. -/
theorem isRoot_charpoly_fin_two (A : Matrix (Fin 2) (Fin 2) ℤ) (k : ℤ) :
    A.charpoly.IsRoot k ↔ (k - A 0 0) * (k - A 1 1) = A 0 1 * A 1 0 := by
  have h00 : (Matrix.scalar (Fin 2) k - A) 0 0 = k - A 0 0 := by
    rw [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
  have h11 : (Matrix.scalar (Fin 2) k - A) 1 1 = k - A 1 1 := by
    rw [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
  have h01 : (Matrix.scalar (Fin 2) k - A) 0 1 = -A 0 1 := by
    rw [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ (by decide),
      zero_sub]
  have h10 : (Matrix.scalar (Fin 2) k - A) 1 0 = -A 1 0 := by
    rw [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ (by decide),
      zero_sub]
  rw [charpoly_isRoot_iff, Matrix.det_fin_two, h00, h11, h01, h10]
  constructor <;> intro h <;> linear_combination h

/-- An integer of absolute value at most `N` lies in `[-N, N]`. -/
theorem int_bounds {z : ℤ} {N : ℕ} (h : z.natAbs ≤ N) : -(N : ℤ) ≤ z ∧ z ≤ N := by omega

/-- An integer is its absolute value times a sign. -/
theorem exists_sign (b : ℤ) (m : ℕ) (h : b.natAbs = m) :
    ∃ s ∈ ({1, -1} : Finset ℤ), b = s * (m : ℤ) := by
  rcases Int.natAbs_eq b with hb | hb
  · exact ⟨1, by simp, by rw [one_mul, ← h]; exact hb⟩
  · exact ⟨-1, by simp, by rw [neg_one_mul, ← h]; exact hb⟩

/-- If `p * q = b * c` with `p > 0`, then `p = x * y`, `b = x * z`, `c = y * w`, `q = z * w`
for some `x`, `y`, `z`, `w`. -/
theorem exists_four (p q b c : ℕ) (hp : 0 < p) (h : p * q = b * c) :
    ∃ x y z w : ℕ, p = x * y ∧ b = x * z ∧ c = y * w ∧ q = z * w := by
  obtain ⟨x, y, ⟨z, hz⟩, ⟨w, hw⟩, hxy⟩ := exists_dvd_and_dvd_of_dvd_mul (Dvd.intro q h)
  refine ⟨x, y, z, w, hxy, hz, hw, ?_⟩
  subst hxy hz hw
  exact Nat.eq_of_mul_eq_mul_left hp (by rw [h]; ring)

/-- The number of `(x, y, z, w)` in `[1, M] ^ 4` with `x y`, `z w`, `x z`, `y w ≤ M` is at most
`2 M ^ 2 (1 + log M)`. -/
theorem card_quad_le (M : ℕ) :
    (((Finset.Icc 1 M ×ˢ Finset.Icc 1 M ×ˢ Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter
      (fun t : ℕ × ℕ × ℕ × ℕ => t.1 * t.2.1 ≤ M ∧ t.2.2.1 * t.2.2.2 ≤ M ∧
        t.1 * t.2.2.1 ≤ M ∧ t.2.1 * t.2.2.2 ≤ M)).card : ℝ) ≤
      2 * ((M : ℝ) ^ 2 * (1 + Real.log M)) := by
  have hnat : ((Finset.Icc 1 M ×ˢ Finset.Icc 1 M ×ˢ Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter
      (fun t : ℕ × ℕ × ℕ × ℕ => t.1 * t.2.1 ≤ M ∧ t.2.2.1 * t.2.2.2 ≤ M ∧
        t.1 * t.2.2.1 ≤ M ∧ t.2.1 * t.2.2.2 ≤ M)).card ≤
      2 * ∑ x ∈ Finset.Icc 1 M, M / x * (M / x) * x := by
    have hsub : ((Finset.Icc 1 M ×ˢ Finset.Icc 1 M ×ˢ Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter
        (fun t : ℕ × ℕ × ℕ × ℕ => t.1 * t.2.1 ≤ M ∧ t.2.2.1 * t.2.2.2 ≤ M ∧
          t.1 * t.2.2.1 ≤ M ∧ t.2.1 * t.2.2.2 ≤ M)) ⊆
        (Finset.Icc 1 M).biUnion (fun x => ({x} : Finset ℕ) ×ˢ Finset.Icc 1 (M / x) ×ˢ
          Finset.Icc 1 (M / x) ×ˢ Finset.Icc 1 x) ∪
        (Finset.Icc 1 M).biUnion (fun w => Finset.Icc 1 w ×ˢ Finset.Icc 1 (M / w) ×ˢ
          Finset.Icc 1 (M / w) ×ˢ ({w} : Finset ℕ)) := by
      rintro ⟨x, y, z, w⟩ ht
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht
      obtain ⟨⟨⟨hx1, hxM⟩, ⟨hy1, hyM⟩, ⟨hz1, hzM⟩, hw1, hwM⟩, hxy, hzw, hxz, hyw⟩ := ht
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_singleton]
      rcases le_total w x with h | h
      · refine Or.inl ⟨x, ⟨hx1, hxM⟩, rfl, ⟨hy1, ?_⟩, ⟨hz1, ?_⟩, hw1, h⟩
        · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hxy)
        · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hxz)
      · refine Or.inr ⟨w, ⟨hw1, hwM⟩, ⟨hx1, h⟩, ⟨hy1, ?_⟩, ⟨hz1, ?_⟩, rfl⟩
        · exact (Nat.le_div_iff_mul_le (by omega)).mpr hyw
        · exact (Nat.le_div_iff_mul_le (by omega)).mpr hzw
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    rw [two_mul]
    refine Nat.add_le_add ?_ ?_
    · refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun x _ => ?_)
      simp only [Finset.card_product, Finset.card_singleton, Nat.card_Icc, Nat.add_sub_cancel,
        one_mul]
      exact le_of_eq (by ring)
    · refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun w _ => ?_)
      simp only [Finset.card_product, Finset.card_singleton, Nat.card_Icc, Nat.add_sub_cancel,
        mul_one]
      exact le_of_eq (by ring)
  have hH : (∑ x ∈ Finset.Icc 1 M, ((x : ℝ))⁻¹) ≤ 1 + Real.log M := by
    have h := harmonic_le_one_add_log M
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    exact h
  have hsum : ((∑ x ∈ Finset.Icc 1 M, M / x * (M / x) * x : ℕ) : ℝ) ≤
      (M : ℝ) ^ 2 * (1 + Real.log M) := by
    rw [Nat.cast_sum]
    refine (Finset.sum_le_sum (fun x _ => ?_ : ∀ x ∈ Finset.Icc 1 M,
      ((M / x * (M / x) * x : ℕ) : ℝ) ≤ (M : ℝ) ^ 2 * (x : ℝ)⁻¹)).trans ?_
    · have hax : ((M / x : ℕ) : ℝ) * (x : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self M x
      have ha : ((M / x : ℕ) : ℝ) ≤ (M : ℝ) * (x : ℝ)⁻¹ := by
        rw [← div_eq_mul_inv]
        exact Nat.cast_div_le
      have ha0 : (0 : ℝ) ≤ ((M / x : ℕ) : ℝ) := Nat.cast_nonneg _
      have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
      rw [Nat.cast_mul, Nat.cast_mul]
      calc ((M / x : ℕ) : ℝ) * ((M / x : ℕ) : ℝ) * (x : ℝ)
          = ((M / x : ℕ) : ℝ) * (((M / x : ℕ) : ℝ) * (x : ℝ)) := by ring
        _ ≤ ((M / x : ℕ) : ℝ) * (M : ℝ) := mul_le_mul_of_nonneg_left hax ha0
        _ ≤ (M : ℝ) * (x : ℝ)⁻¹ * (M : ℝ) := mul_le_mul_of_nonneg_right ha hM0
        _ = (M : ℝ) ^ 2 * (x : ℝ)⁻¹ := by ring
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hH (by positivity)
  refine (Nat.cast_le.mpr hnat).trans ?_
  rw [Nat.cast_mul, Nat.cast_ofNat]
  linarith

/-- The `2 × 2` integer matrices with entries in `[-N, N]` whose characteristic polynomial has an
integer root are parametrized by triangular matrices and by a base point, four signs and a
quadruple as in `card_quad_le`. -/
theorem ncard_fin_two_le (N : ℕ) :
    Set.ncard {A : Matrix (Fin 2) (Fin 2) ℤ | (∀ i j, (A i j).natAbs ≤ N) ∧
        ∃ k : ℤ, (k - A 0 0) * (k - A 1 1) = A 0 1 * A 1 0} ≤
      2 * (2 * N + 1) ^ 3 + (2 * N + 1) * 16 *
        ((Finset.Icc 1 (3 * N) ×ˢ Finset.Icc 1 (3 * N) ×ˢ Finset.Icc 1 (3 * N) ×ˢ
          Finset.Icc 1 (3 * N)).filter
          (fun t : ℕ × ℕ × ℕ × ℕ => t.1 * t.2.1 ≤ 3 * N ∧ t.2.2.1 * t.2.2.2 ≤ 3 * N ∧
            t.1 * t.2.2.1 ≤ 3 * N ∧ t.2.1 * t.2.2.2 ≤ 3 * N)).card := by
  set Q : Finset (ℕ × ℕ × ℕ × ℕ) :=
    (Finset.Icc 1 (3 * N) ×ˢ Finset.Icc 1 (3 * N) ×ˢ Finset.Icc 1 (3 * N) ×ˢ
      Finset.Icc 1 (3 * N)).filter
      (fun t : ℕ × ℕ × ℕ × ℕ => t.1 * t.2.1 ≤ 3 * N ∧ t.2.2.1 * t.2.2.2 ≤ 3 * N ∧
        t.1 * t.2.2.1 ≤ 3 * N ∧ t.2.1 * t.2.2.2 ≤ 3 * N) with hQdef
  let I : Finset ℤ := Finset.Icc (-(N : ℤ)) N
  let S : Finset ℤ := {1, -1}
  let P₀ : Finset (Bool × ℤ × ℤ × ℤ) := Finset.univ ×ˢ I ×ˢ I ×ˢ I
  let g₀ : Bool × ℤ × ℤ × ℤ → Matrix (Fin 2) (Fin 2) ℤ := fun ⟨β, a, e, d⟩ =>
    bif β then !![a, 0; e, d] else !![a, e; 0, d]
  let P : Finset ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℕ × ℕ × ℕ × ℕ)) := (I ×ˢ S ×ˢ S ×ˢ S ×ˢ S) ×ˢ Q
  let g : (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℕ × ℕ × ℕ × ℕ) → Matrix (Fin 2) (Fin 2) ℤ :=
    fun ⟨⟨a, sb, sc, sp, sq⟩, ⟨x, y, z, w⟩⟩ =>
      !![a, sb * ((x * z : ℕ) : ℤ); sc * ((y * w : ℕ) : ℤ),
        a + sp * ((x * y : ℕ) : ℤ) - sq * ((z * w : ℕ) : ℤ)]
  have hsub : {A : Matrix (Fin 2) (Fin 2) ℤ | (∀ i j, (A i j).natAbs ≤ N) ∧
      ∃ k : ℤ, (k - A 0 0) * (k - A 1 1) = A 0 1 * A 1 0} ⊆
      g₀ '' (P₀ : Set (Bool × ℤ × ℤ × ℤ)) ∪
        g '' (P : Set ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℕ × ℕ × ℕ × ℕ))) := by
    rintro A ⟨hbox, k, hk⟩
    have ha := int_bounds (hbox 0 0)
    have hb := int_bounds (hbox 0 1)
    have hc := int_bounds (hbox 1 0)
    have hd := int_bounds (hbox 1 1)
    have hIa : A 0 0 ∈ I := Finset.mem_Icc.mpr ha
    have hIb : A 0 1 ∈ I := Finset.mem_Icc.mpr hb
    have hIc : A 1 0 ∈ I := Finset.mem_Icc.mpr hc
    have hId : A 1 1 ∈ I := Finset.mem_Icc.mpr hd
    by_cases hbc : A 0 1 * A 1 0 = 0
    · left
      rcases mul_eq_zero.mp hbc with h | h
      · refine ⟨(true, A 0 0, A 1 0, A 1 1), ?_, ?_⟩
        · exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_product.mpr ⟨hIa, Finset.mem_product.mpr ⟨hIc, hId⟩⟩⟩)
        · ext i j
          fin_cases i <;> fin_cases j
          · rfl
          · exact h.symm
          · rfl
          · rfl
      · refine ⟨(false, A 0 0, A 0 1, A 1 1), ?_, ?_⟩
        · exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_product.mpr ⟨hIa, Finset.mem_product.mpr ⟨hIb, hId⟩⟩⟩)
        · ext i j
          fin_cases i <;> fin_cases j
          · rfl
          · rfl
          · exact h.symm
          · rfl
    · right
      have hb0 : A 0 1 ≠ 0 := left_ne_zero_of_mul hbc
      have hc0 : A 1 0 ≠ 0 := right_ne_zero_of_mul hbc
      have hN0 : (0 : ℤ) ≤ N := Int.natCast_nonneg N
      have hnat : (k - A 0 0).natAbs * (k - A 1 1).natAbs =
          (A 0 1).natAbs * (A 1 0).natAbs := by
        rw [← Int.natAbs_mul, ← Int.natAbs_mul, hk]
      have hp0 : 0 < (k - A 0 0).natAbs := by
        refine Int.natAbs_pos.mpr fun h0 => hbc ?_
        rw [← hk, h0, zero_mul]
      obtain ⟨x, y, z, w, hp, hbx, hcy, hq⟩ := exists_four _ _ _ _ hp0 hnat
      have h1 : (A 1 1 - A 0 0) ^ 2 ≤ 4 * (N : ℤ) ^ 2 := by
        nlinarith [mul_nonneg
          (by linarith [ha.1, ha.2, hd.1, hd.2] : (0 : ℤ) ≤ 2 * N - (A 1 1 - A 0 0))
          (by linarith [ha.1, ha.2, hd.1, hd.2] : (0 : ℤ) ≤ 2 * N + (A 1 1 - A 0 0))]
      have h2 : A 0 1 * A 1 0 ≤ (N : ℤ) ^ 2 := by
        nlinarith [mul_nonneg (by linarith [hb.2] : (0 : ℤ) ≤ N - A 0 1)
            (by linarith [hc.1] : (0 : ℤ) ≤ N + A 1 0),
          mul_nonneg (by linarith [hb.1] : (0 : ℤ) ≤ N + A 0 1)
            (by linarith [hc.2] : (0 : ℤ) ≤ N - A 1 0)]
      have h3 : (k - A 0 0) ^ 2 + (k - A 1 1) ^ 2 =
          (A 1 1 - A 0 0) ^ 2 + 2 * (A 0 1 * A 1 0) := by
        rw [← hk]
        ring
      have hp2 : (k - A 0 0) ^ 2 ≤ (3 * (N : ℤ)) ^ 2 := by
        nlinarith [sq_nonneg (k - A 1 1), sq_nonneg (N : ℤ)]
      have hq2 : (k - A 1 1) ^ 2 ≤ (3 * (N : ℤ)) ^ 2 := by
        nlinarith [sq_nonneg (k - A 0 0), sq_nonneg (N : ℤ)]
      have hpN : (k - A 0 0).natAbs ≤ 3 * N := by
        have h := abs_le_of_sq_le_sq hp2 (by linarith)
        rw [Int.abs_eq_natAbs] at h
        exact_mod_cast h
      have hqN : (k - A 1 1).natAbs ≤ 3 * N := by
        have h := abs_le_of_sq_le_sq hq2 (by linarith)
        rw [Int.abs_eq_natAbs] at h
        exact_mod_cast h
      have hxy : x * y ≤ 3 * N := by rw [← hp]; exact hpN
      have hzw : z * w ≤ 3 * N := by rw [← hq]; exact hqN
      have hxz : x * z ≤ N := by rw [← hbx]; exact hbox 0 1
      have hyw : y * w ≤ N := by rw [← hcy]; exact hbox 1 0
      have hx1 : 1 ≤ x := Nat.pos_of_ne_zero (by
        rintro rfl
        rw [zero_mul, Int.natAbs_eq_zero] at hbx
        exact hb0 hbx)
      have hz1 : 1 ≤ z := Nat.pos_of_ne_zero (by
        rintro rfl
        rw [mul_zero, Int.natAbs_eq_zero] at hbx
        exact hb0 hbx)
      have hy1 : 1 ≤ y := Nat.pos_of_ne_zero (by
        rintro rfl
        rw [zero_mul, Int.natAbs_eq_zero] at hcy
        exact hc0 hcy)
      have hw1 : 1 ≤ w := Nat.pos_of_ne_zero (by
        rintro rfl
        rw [mul_zero, Int.natAbs_eq_zero] at hcy
        exact hc0 hcy)
      have hxN : x ≤ 3 * N := by linarith [Nat.mul_le_mul_left x hz1]
      have hzN : z ≤ 3 * N := by linarith [Nat.mul_le_mul_right z hx1]
      have hyN : y ≤ 3 * N := by linarith [Nat.mul_le_mul_left y hw1]
      have hwN : w ≤ 3 * N := by linarith [Nat.mul_le_mul_right w hy1]
      have hxz3 : x * z ≤ 3 * N := by linarith
      have hyw3 : y * w ≤ 3 * N := by linarith
      obtain ⟨sb, hsb, hb'⟩ := exists_sign (A 0 1) (x * z) hbx
      obtain ⟨sc, hsc, hc'⟩ := exists_sign (A 1 0) (y * w) hcy
      obtain ⟨sp, hsp, hp'⟩ := exists_sign (k - A 0 0) (x * y) hp
      obtain ⟨sq, hsq, hq'⟩ := exists_sign (k - A 1 1) (z * w) hq
      refine ⟨((A 0 0, sb, sc, sp, sq), (x, y, z, w)), ?_, ?_⟩
      · have hQ : (x, y, z, w) ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨hx1, hxN⟩, Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hy1, hyN⟩,
            Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hz1, hzN⟩,
              Finset.mem_Icc.mpr ⟨hw1, hwN⟩⟩⟩⟩, hxy, hzw, hxz3, hyw3⟩
        exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hIa,
          Finset.mem_product.mpr ⟨hsb, Finset.mem_product.mpr ⟨hsc,
            Finset.mem_product.mpr ⟨hsp, hsq⟩⟩⟩⟩, hQ⟩)
      · ext i j
        fin_cases i <;> fin_cases j
        · rfl
        · exact hb'.symm
        · exact hc'.symm
        · show A 0 0 + sp * ((x * y : ℕ) : ℤ) - sq * ((z * w : ℕ) : ℤ) = A 1 1
          linarith
  have hfin : (g₀ '' (P₀ : Set (Bool × ℤ × ℤ × ℤ)) ∪
      g '' (P : Set ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℕ × ℕ × ℕ × ℕ)))).Finite :=
    ((Finset.finite_toSet P₀).image g₀).union ((Finset.finite_toSet P).image g)
  have hI : I.card = 2 * N + 1 := by
    show (Finset.Icc (-(N : ℤ)) N).card = 2 * N + 1
    rw [Int.card_Icc]
    omega
  have hS : S.card = 2 := rfl
  have hP₀ : P₀.card = 2 * ((2 * N + 1) * ((2 * N + 1) * (2 * N + 1))) := by
    show (Finset.univ ×ˢ I ×ˢ I ×ˢ I : Finset (Bool × ℤ × ℤ × ℤ)).card = _
    rw [Finset.card_product, Finset.card_product, Finset.card_product, hI, Finset.card_univ,
      Fintype.card_bool]
  have hP : P.card = (2 * N + 1) * (2 * (2 * (2 * 2))) * Q.card := by
    show ((I ×ˢ S ×ˢ S ×ˢ S ×ˢ S) ×ˢ Q).card = _
    rw [Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_product,
      Finset.card_product, hI, hS]
  have hle : Set.ncard {A : Matrix (Fin 2) (Fin 2) ℤ | (∀ i j, (A i j).natAbs ≤ N) ∧
      ∃ k : ℤ, (k - A 0 0) * (k - A 1 1) = A 0 1 * A 1 0} ≤ P₀.card + P.card :=
    calc Set.ncard {A : Matrix (Fin 2) (Fin 2) ℤ | (∀ i j, (A i j).natAbs ≤ N) ∧
          ∃ k : ℤ, (k - A 0 0) * (k - A 1 1) = A 0 1 * A 1 0}
        ≤ (g₀ '' (P₀ : Set (Bool × ℤ × ℤ × ℤ)) ∪
          g '' (P : Set ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℕ × ℕ × ℕ × ℕ)))).ncard :=
          Set.ncard_le_ncard hsub hfin
      _ ≤ (g₀ '' (P₀ : Set (Bool × ℤ × ℤ × ℤ))).ncard +
          (g '' (P : Set ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℕ × ℕ × ℕ × ℕ)))).ncard :=
          Set.ncard_union_le _ _
      _ ≤ P₀.card + P.card := Nat.add_le_add
          ((Set.ncard_image_le (Finset.finite_toSet P₀)).trans (Set.ncard_coe_finset P₀).le)
          ((Set.ncard_image_le (Finset.finite_toSet P)).trans (Set.ncard_coe_finset P).le)
  rw [hP₀, hP] at hle
  linarith

/-- The real inequality behind the `n = 2` upper bound. -/
theorem real_bound (T : ℝ) (N : ℕ) (hT : 3 ≤ T) (hN1 : 1 ≤ N) (hNT : (N : ℝ) ≤ T) (q : ℝ)
    (hq : q ≤ 2 * (((3 * N : ℕ) : ℝ) ^ 2 * (1 + Real.log ((3 * N : ℕ) : ℝ)))) :
    2 * (2 * (N : ℝ) + 1) ^ 3 + (2 * (N : ℝ) + 1) * 16 * q ≤
      2646 * (T ^ 3 * Real.log T) := by
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hT0 : (0 : ℝ) < T := by linarith
  have hm : ((3 * N : ℕ) : ℝ) = 3 * (N : ℝ) := by
    push_cast
    ring
  rw [hm] at hq
  have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact Real.exp_one_lt_three.le
  have hL3 : Real.log 3 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hL1 : 1 ≤ Real.log T := hlog3.trans hL3
  have hlm : Real.log (3 * (N : ℝ)) ≤ 2 * Real.log T := by
    have h1 : Real.log (3 * (N : ℝ)) ≤ Real.log (3 * T) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) hT0.ne'] at h1
    linarith
  have hlm0 : 0 ≤ Real.log (3 * (N : ℝ)) := Real.log_nonneg (by linarith)
  have hm2 : (3 * (N : ℝ)) ^ 2 ≤ 9 * T ^ 2 := by nlinarith
  have hB : (3 * (N : ℝ)) ^ 2 * (1 + Real.log (3 * (N : ℝ))) ≤
      9 * T ^ 2 * (3 * Real.log T) :=
    mul_le_mul hm2 (by linarith) (by linarith) (by positivity)
  have hTL : 0 ≤ T ^ 2 * Real.log T := mul_nonneg (by positivity) (by linarith)
  have hq' : q ≤ 54 * (T ^ 2 * Real.log T) := by linarith
  have hA1 : (2 * (N : ℝ) + 1) ^ 3 ≤ (3 * T) ^ 3 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 3
  have hA2 : (2 * (N : ℝ) + 1) * 16 * q ≤ 3 * T * 16 * (54 * (T ^ 2 * Real.log T)) :=
    calc (2 * (N : ℝ) + 1) * 16 * q
        ≤ (2 * (N : ℝ) + 1) * 16 * (54 * (T ^ 2 * Real.log T)) :=
          mul_le_mul_of_nonneg_left hq' (by linarith)
      _ ≤ 3 * T * 16 * (54 * (T ^ 2 * Real.log T)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hT3 : T ^ 3 ≤ T ^ 3 * Real.log T := le_mul_of_one_le_right (by positivity) hL1
  nlinarith [hA1, hA2, hT3]

/-- The upper bound of Conjecture 1.2 for `n = 2`. -/
theorem upper_bound_two :
    ∃ C T₀ : ℝ, 0 < C ∧ 1 < T₀ ∧
      ∀ T : ℝ, T₀ ≤ T → (exceptionalCount 2 T : ℝ) ≤ C * scale 2 T := by
  refine ⟨2646, 3, by norm_num, by norm_num, fun T hT => ?_⟩
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hNT : ((⌊T⌋₊ : ℕ) : ℝ) ≤ T := Nat.floor_le hT0
  have hN1 : 1 ≤ ⌊T⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; linarith)
  have hfinE : {A : Matrix (Fin 2) (Fin 2) ℤ | (∀ i j, (A i j).natAbs ≤ ⌊T⌋₊) ∧
      ∃ k : ℤ, (k - A 0 0) * (k - A 1 1) = A 0 1 * A 1 0}.Finite := by
    refine (finite_box 2 ((⌊T⌋₊ : ℕ) : ℝ)).subset fun A hA i j => ?_
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast hA.1 i j
  have h1 : exceptionalCount 2 T ≤ Set.ncard {A : Matrix (Fin 2) (Fin 2) ℤ |
      (∀ i j, (A i j).natAbs ≤ ⌊T⌋₊) ∧
        ∃ k : ℤ, (k - A 0 0) * (k - A 1 1) = A 0 1 * A 1 0} := by
    have he : exceptionalCount 2 T = Set.ncard {A : Matrix (Fin 2) (Fin 2) ℤ |
        (∀ i j, |(A i j : ℝ)| ≤ T) ∧ Exceptional A} :=
      Nat.card_coe_set_eq {A : Matrix (Fin 2) (Fin 2) ℤ |
        (∀ i j, |(A i j : ℝ)| ≤ T) ∧ Exceptional A}
    rw [he]
    refine Set.ncard_le_ncard (fun A hA => ⟨fun i j => ?_, ?_⟩) hfinE
    · refine Nat.le_floor ?_
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact hA.1 i j
    · obtain ⟨k, hk⟩ := exists_int_root_of_exceptional A hA.2
      exact ⟨k, (isRoot_charpoly_fin_two A k).mp hk⟩
  have hcast := (Nat.cast_le (α := ℝ)).mpr (h1.trans (ncard_fin_two_le ⌊T⌋₊))
  push_cast at hcast
  have hb := real_bound T ⌊T⌋₊ hT hN1 hNT _ (card_quad_le (3 * ⌊T⌋₊))
  have hscale : scale 2 T = T ^ 3 * Real.log T := by
    unfold scale
    norm_num
  rw [hscale]
  linarith

/-! ### The reduction -/

/-- Conjecture 1.2 follows from Katznelson's lower bound for singular matrices (`H1`) and the
upper bound for `n ≥ 3` (`H2`). The upper bound for `n = 2` is `upper_bound_two`. -/
theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2506_06463.main := by
  intro h1 h2 n hn
  obtain ⟨c, T₁, hc, hT₁, hlow⟩ := intEigen_lower_of_singular hn (h1 n hn)
  have hupper : ∃ C T₀ : ℝ, 0 < C ∧ 1 < T₀ ∧
      ∀ T : ℝ, T₀ ≤ T → (exceptionalCount n T : ℝ) ≤ C * scale n T := by
    rcases Nat.lt_or_ge n 3 with h | h
    · obtain rfl : n = 2 := by omega
      exact upper_bound_two
    · exact h2 n h
  obtain ⟨C, T₂, hC, _, hup⟩ := hupper
  refine ⟨c, C, max T₁ T₂, hc, hC, lt_max_of_lt_left hT₁, fun T hT => ⟨?_, ?_⟩⟩
  · have hle : (Nat.card {A : Matrix (Fin n) (Fin n) ℤ //
        (∀ i j, |(A i j : ℝ)| ≤ T) ∧ ∃ k : ℤ, A.charpoly.IsRoot k} : ℝ) ≤
        (exceptionalCount n T : ℝ) := by
      exact_mod_cast card_intEigen_le_exceptionalCount hn T
    exact (hlow T (le_trans (le_max_left _ _) hT)).trans hle
  · exact hup T (le_trans (le_max_right _ _) hT)

end OMA.R_arxiv_2506_06463_R1
