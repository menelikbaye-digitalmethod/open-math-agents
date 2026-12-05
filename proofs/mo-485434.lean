import OMAStatements.S_mo_485434
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.Splits

namespace OMA.S_mo_485434_Proof

open Matrix Polynomial

/-! ### Part 1: Primitive roots of unity in algebraically closed fields of characteristic zero -/

private lemma exists_isPrimitiveRoot_of_isAlgClosed (L : Type*) [Field L] [IsAlgClosed L]
    [CharZero L] (n : ℕ) (hn : 0 < n) : ∃ ζ : L, IsPrimitiveRoot ζ n := by
  classical
  have hne : (n : L) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let f : Polynomial L := X ^ n - 1
  have hf_deg : f.natDegree = n := by
    simpa [f] using Polynomial.natDegree_X_pow_sub_C (n := n) (r := (1 : L))
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hf_deg
    omega
  have hf_splits : f.Splits := IsAlgClosed.splits f
  have hf_card : f.roots.card = n := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hf_splits, hf_deg]
  have hf_nodup : f.roots.Nodup := by
    apply Polynomial.nodup_roots
    refine ⟨-1, C (n : L)⁻¹ * X, ?_⟩
    have hderiv : f.derivative = C (n : L) * X ^ (n - 1) := by
      simp [f, Polynomial.derivative_X_pow]
    rw [hderiv]
    have hX : X * X ^ (n - 1) = (X : Polynomial L) ^ n := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    calc -1 * f + C (n : L)⁻¹ * X * (C (n : L) * X ^ (n - 1))
        = -f + C ((n : L)⁻¹ * (n : L)) * (X * X ^ (n - 1)) := by rw [map_mul]; ring
      _ = -(X ^ n - 1) + 1 * X ^ n := by rw [inv_mul_cancel₀ hne, map_one, hX]
      _ = 1 := by ring
  let S : Finset L := f.roots.toFinset
  have hS_card : S.card = n := by
    rw [Multiset.toFinset_card_of_nodup hf_nodup, hf_card]
  have hS_pow : ∀ a ∈ S, a ^ n = 1 := by
    intro a ha
    have hmem : a ∈ f.roots := Multiset.mem_toFinset.mp ha
    have hroot : f.IsRoot a := (Polynomial.mem_roots hf_ne).mp hmem
    simpa [f, sub_eq_zero] using hroot
  haveI : NeZero n := ⟨hn.ne'⟩
  let emb : S → rootsOfUnity n L := fun a =>
    ⟨Units.mk0 a.1 (by
      intro h0
      have := hS_pow a.1 a.2
      rw [h0, zero_pow hn.ne'] at this
      exact zero_ne_one this), by
      rw [mem_rootsOfUnity]
      ext
      simpa using hS_pow a.1 a.2⟩
  have hemb_inj : Function.Injective emb := by
    intro a b hab
    ext
    have := congrArg (fun u : rootsOfUnity n L => ((u : Lˣ) : L)) hab
    simpa [emb] using this
  let proj : rootsOfUnity n L → S := fun u =>
    ⟨((u : Lˣ) : L), Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf_ne).mpr (by
      have hu := (mem_rootsOfUnity n _).mp u.2
      have hpow : (((u : Lˣ) : L)) ^ n = 1 := by
        simpa using congrArg (fun v : Lˣ => (v : L)) hu
      simp [f, hpow]))⟩
  have hproj_inj : Function.Injective proj := fun a b h =>
    Subtype.ext (Units.ext (congrArg Subtype.val h))
  letI : Fintype (rootsOfUnity n L) := Fintype.ofInjective proj hproj_inj
  have hcard_le : n ≤ Fintype.card (rootsOfUnity n L) := by
    calc n = S.card := hS_card.symm
      _ = Fintype.card S := (Fintype.card_coe S).symm
      _ ≤ Fintype.card (rootsOfUnity n L) := Fintype.card_le_of_injective emb hemb_inj
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := rootsOfUnity n L)
  have hg_pow : g ^ n = 1 := by
    ext
    have := (mem_rootsOfUnity n _).mp g.2
    simpa using congrArg (fun u : Lˣ => (u : L)) this
  have hg_ord_eq : orderOf g = Fintype.card (rootsOfUnity n L) :=
    (orderOf_eq_card_of_forall_mem_zpowers hg).trans Nat.card_eq_fintype_card
  have hg_ord_dvd : orderOf g ∣ n := orderOf_dvd_of_pow_eq_one hg_pow
  have hg_ord_le : orderOf g ≤ n := Nat.le_of_dvd hn hg_ord_dvd
  have hg_ord : orderOf g = n := le_antisymm hg_ord_le (hg_ord_eq ▸ hcard_le)
  refine ⟨((g : Lˣ) : L), ?_⟩
  rw [IsPrimitiveRoot.iff_orderOf]
  have hcast_inj : Function.Injective ((Units.coeHom L).comp (rootsOfUnity n L).subtype) :=
    fun a b h => Subtype.ext (Units.ext h)
  exact (orderOf_injective ((Units.coeHom L).comp (rootsOfUnity n L).subtype) hcast_inj g).trans hg_ord

private lemma X_pow_sub_one_eq_prod {L : Type*} [Field L] {ζ : L} {n : ℕ}
    (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) :
    (X : Polynomial L) ^ n - 1 = ∏ c : Fin n, (X - C (ζ ^ c.val)) := by
  let p : Polynomial L := ∏ c : Fin n, (X - C (ζ ^ c.val))
  have hp_monic : p.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun c _ => Polynomial.monic_X_sub_C _)
  have hp_deg : p.natDegree = n := by
    have h := Polynomial.natDegree_prod_of_monic (s := (Finset.univ : Finset (Fin n)))
      (f := fun c => X - C (ζ ^ c.val)) (fun c _ => Polynomial.monic_X_sub_C _)
    rw [show p.natDegree = _ from h]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  have hf_monic : ((X : Polynomial L) ^ n - 1).Monic :=
    Polynomial.monic_X_pow_sub_C 1 hn.ne'
  have hf_deg : ((X : Polynomial L) ^ n - 1).natDegree = n :=
    Polynomial.natDegree_X_pow_sub_C
  have hdvd : p ∣ (X : Polynomial L) ^ n - 1 := by
    apply Finset.prod_dvd_of_coprime
    · intro a _ b _ hab
      apply Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      apply isUnit_iff_ne_zero.mpr
      intro h0
      have heq : ζ ^ a.val = ζ ^ b.val := sub_eq_zero.mp h0
      exact hab (Fin.ext (hζ.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr a.isLt))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr b.isLt)) heq))
    · intro c _
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      simp only [eval_sub, eval_pow, eval_X, eval_one]
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
  obtain ⟨q, hq⟩ := hdvd
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq
    exact hf_monic.ne_zero hq
  have hq_deg : q.natDegree = 0 := by
    have h1 := congrArg Polynomial.natDegree hq
    rw [hf_deg, Polynomial.natDegree_mul hp_monic.ne_zero hq_ne, hp_deg] at h1
    omega
  have hq_monic : q.Monic := by
    have h1 := congrArg Polynomial.leadingCoeff hq
    rw [hf_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hp_monic.leadingCoeff, one_mul] at h1
    exact h1.symm
  have hq_one : q = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg]
    have hlc : q.coeff 0 = 1 := by
      rw [← hq_deg]
      exact hq_monic.leadingCoeff
    simp [hlc]
  rw [hq, hq_one, mul_one]

private lemma prod_zeta_sub {L : Type*} [Field L] {ζ : L} {n : ℕ}
    (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) (a : L) :
    (∏ c : Fin n, (ζ ^ c.val - a)) = (-1) ^ n * (a ^ n - 1) := by
  have h := congrArg (Polynomial.eval a) (X_pow_sub_one_eq_prod hζ hn)
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_prod, Polynomial.eval_C] at h
  have h2 : (∏ c : Fin n, (ζ ^ c.val - a)) = ∏ c : Fin n, ((-1 : L) * (a - ζ ^ c.val)) := by
    refine Finset.prod_congr rfl fun c _ => ?_
    ring
  rw [h2, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← h]

private lemma prod_zeta_inv {L : Type*} [Field L] {ζ : L} {n : ℕ}
    (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) :
    (∏ c : Fin n, (ζ ^ c.val)⁻¹) = -(-1) ^ n := by
  have h := prod_zeta_sub hζ hn 0
  simp only [sub_zero, zero_pow hn.ne', zero_sub, mul_neg, mul_one] at h
  rw [Finset.prod_inv_distrib, h, inv_neg, ← inv_pow, inv_neg, inv_one]

/-! ### Part 2: Block-circulant determinant factorization -/

private def circularMatrixF {d : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin d) (Fin d) R) (k : ℕ) :
    Matrix (Fin (k + 3) × Fin d) (Fin (k + 3) × Fin d) R :=
  Matrix.of fun i j =>
    (if j.1 = i.1 then A i.2 j.2 else 0) +
      (if j.1 = i.1 + 1 then B i.2 j.2 else 0) +
      (if i.1 = j.1 + 1 then B j.2 i.2 else 0)

private lemma zeta_pow_fin_mul {L : Type*} [Field L] {ζ : L} {n : ℕ} [NeZero n]
    (hζ : IsPrimitiveRoot ζ n) (a c : Fin n) :
    ζ ^ ((a + 1).val * c.val) = ζ ^ (a.val * c.val) * ζ ^ c.val := by
  have hpow : ∀ m : ℕ, ζ ^ (m % n) = ζ ^ m := fun m => by
    conv_rhs => rw [← Nat.div_add_mod m n]
    rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  have hval : (a + 1).val = (a.val + 1) % n := by
    simp [Fin.val_add, Fin.val_one']
  rw [hval, ← hpow (((a.val + 1) % n) * c.val), Nat.mod_mul_mod, hpow, add_mul, one_mul, pow_add]

private lemma zeta_pow_fin_sub_one_mul {L : Type*} [Field L] {ζ : L} {n : ℕ} [NeZero n]
    (hζ : IsPrimitiveRoot ζ n) (a c : Fin n) :
    ζ ^ ((a - 1).val * c.val) = ζ ^ (a.val * c.val) * (ζ ^ c.val)⁻¹ := by
  have h := zeta_pow_fin_mul hζ (a - 1) c
  rw [sub_add_cancel] at h
  have hne : ζ ^ c.val ≠ 0 := pow_ne_zero _ (hζ.ne_zero (NeZero.ne n))
  rw [h, mul_inv_cancel_right₀ hne]

private lemma det_circularMatrixF_eq_prod {d : ℕ} {L : Type*} [Field L] [CharZero L]
    (A B : Matrix (Fin d) (Fin d) L) (k : ℕ) (x : L)
    {ζ : L} (hζ : IsPrimitiveRoot ζ (k + 3)) :
    (Matrix.scalar (Fin (k + 3) × Fin d) x - circularMatrixF A B k).det =
      ∏ c : Fin (k + 3),
        (Matrix.scalar (Fin d) x - A - ζ ^ c.val • B - (ζ ^ c.val)⁻¹ • Bᵀ).det := by
  set n := k + 3
  have hn : 0 < n := Nat.succ_pos _
  have hnL : (n : L) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hζ_ne : ζ ≠ 0 := hζ.ne_zero hn.ne'
  let M : Matrix (Fin n × Fin d) (Fin n × Fin d) L :=
    Matrix.scalar (Fin n × Fin d) x - circularMatrixF A B k
  let F : Matrix (Fin n × Fin d) (Fin n × Fin d) L :=
    Matrix.of fun i j => if i.2 = j.2 then ζ ^ (i.1.val * j.1.val) else 0
  let G : Matrix (Fin n × Fin d) (Fin n × Fin d) L :=
    Matrix.of fun i j => if i.2 = j.2 then (n : L)⁻¹ * (ζ ^ (i.1.val * j.1.val))⁻¹ else 0
  have hFG : F * G = 1 := by
    ext ⟨a, u⟩ ⟨c, v⟩
    simp only [Matrix.mul_apply, F, G, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    rw [Fintype.sum_prod_type]
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte, true_and]
      have hsum : (∑ b : Fin n, ∑ w : Fin d,
          (if u = w then ζ ^ (a.val * b.val) else 0) *
            (if w = u then (n : L)⁻¹ * (ζ ^ (b.val * c.val))⁻¹ else 0)) =
          (n : L)⁻¹ * ∑ b : Fin n, (ζ ^ a.val * (ζ ^ c.val)⁻¹) ^ b.val := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single u]
        · simp only [↓reduceIte, mul_pow, inv_pow, ← pow_mul, mul_comm b.val c.val]
          ring
        · intro w _ hwu; simp [hwu, Ne.symm hwu]
        · intro hu; exact absurd (Finset.mem_univ u) hu
      rw [hsum]
      by_cases hac : a = c
      · subst hac
        have h1 : ζ ^ a.val * (ζ ^ a.val)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hζ_ne)
        simp [h1, inv_mul_cancel₀ hnL]
      · simp only [hac, ↓reduceIte]
        have hne1 : ζ ^ a.val * (ζ ^ c.val)⁻¹ ≠ 1 := by
          intro h1
          have heq : ζ ^ a.val = ζ ^ c.val := by
            have := congrArg (· * ζ ^ c.val) h1
            simpa [inv_mul_cancel_right₀ (pow_ne_zero _ hζ_ne)] using this
          exact hac (Fin.ext (hζ.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr a.isLt))
            (Finset.mem_coe.mpr (Finset.mem_range.mpr c.isLt)) heq))
        have hpow : (ζ ^ a.val * (ζ ^ c.val)⁻¹) ^ n = 1 := by
          rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm a.val n, mul_comm c.val n,
            pow_mul, pow_mul, hζ.pow_eq_one, one_pow, one_pow, inv_one, mul_one]
        have hgeom : (∑ b : Fin n, (ζ ^ a.val * (ζ ^ c.val)⁻¹) ^ b.val) = 0 := by
          set r := ζ ^ a.val * (ζ ^ c.val)⁻¹
          have hmul : ∀ m : ℕ, (r - 1) * ∑ b ∈ Finset.range m, r ^ b = r ^ m - 1 := by
            intro m
            induction m with
            | zero => simp
            | succ m ih =>
              rw [Finset.sum_range_succ, mul_add, ih]
              ring
          rw [Fin.sum_univ_eq_sum_range]
          apply mul_left_cancel₀ (sub_ne_zero.mpr hne1)
          rw [hmul n, hpow, sub_self, mul_zero]
        rw [hgeom, mul_zero]
        simp [hac]
    · simp only [huv, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun w _ => ?_
      by_cases huw : u = w
      · subst huw; simp [huv]
      · simp [huw]
  have hF_det_ne : F.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hFG
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  let Dblk : Fin n → Matrix (Fin d) (Fin d) L := fun c =>
    Matrix.scalar (Fin d) x - A - ζ ^ c.val • B - (ζ ^ c.val)⁻¹ • Bᵀ
  let D : Matrix (Fin n × Fin d) (Fin n × Fin d) L :=
    Matrix.reindex (Equiv.prodComm (Fin d) (Fin n)) (Equiv.prodComm (Fin d) (Fin n))
      (Matrix.blockDiagonal Dblk)
  have hMF : M * F = F * D := by
    ext ⟨a, u⟩ ⟨c, v⟩
    simp only [Matrix.mul_apply]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [M, F, D, Dblk, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.blockDiagonal_apply,
      Matrix.sub_apply, Matrix.scalar_apply, circularMatrixF, Matrix.of_apply,
      Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, Matrix.diagonal_apply, Prod.mk.injEq]
    -- Simplify RHS
    have hRHS : (∑ p : Fin n, ∑ w : Fin d,
        (if u = w then ζ ^ (a.val * p.val) else 0) *
          (if p = c then (if w = v then x else 0) - A w v - ζ ^ p.val * B w v -
            (ζ ^ p.val)⁻¹ * B v w else 0)) =
        ζ ^ (a.val * c.val) *
          ((if u = v then x else 0) - A u v - ζ ^ c.val * B u v - (ζ ^ c.val)⁻¹ * B v u) := by
      rw [Finset.sum_eq_single c]
      · rw [Finset.sum_eq_single u]
        · simp
        · intro w _ hwu; simp [Ne.symm hwu]
        · intro hu; exact absurd (Finset.mem_univ u) hu
      · intro p _ hpc
        refine Finset.sum_eq_zero fun w _ => ?_
        simp [hpc]
      · intro hc; exact absurd (Finset.mem_univ c) hc
    rw [hRHS]
    -- Simplify LHS
    have hLHS : (∑ p : Fin n, ∑ w : Fin d,
        ((if a = p ∧ u = w then x else 0) -
          ((if p = a then A u w else 0) + (if p = a + 1 then B u w else 0) +
            (if a = p + 1 then B w u else 0))) *
          (if w = v then ζ ^ (p.val * c.val) else 0)) =
        ∑ p : Fin n,
          ((if a = p ∧ u = v then x else 0) -
            ((if p = a then A u v else 0) + (if p = a + 1 then B u v else 0) +
              (if a = p + 1 then B v u else 0))) * ζ ^ (p.val * c.val) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single v]
      · simp
      · intro w _ hwv; simp [hwv]
      · intro hv; exact absurd (Finset.mem_univ v) hv
    rw [hLHS]
    have hsplit : (∑ p : Fin n,
        ((if a = p ∧ u = v then x else 0) -
          ((if p = a then A u v else 0) + (if p = a + 1 then B u v else 0) +
            (if a = p + 1 then B v u else 0))) * ζ ^ (p.val * c.val)) =
        (∑ p : Fin n, (if a = p ∧ u = v then x else 0) * ζ ^ (p.val * c.val)) -
        (∑ p : Fin n, (if p = a then A u v else 0) * ζ ^ (p.val * c.val)) -
        (∑ p : Fin n, (if p = a + 1 then B u v else 0) * ζ ^ (p.val * c.val)) -
        (∑ p : Fin n, (if a = p + 1 then B v u else 0) * ζ ^ (p.val * c.val)) := by
      simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      ring
    rw [hsplit]
    have h1 : (∑ p : Fin n, (if a = p ∧ u = v then x else 0) * ζ ^ (p.val * c.val)) =
        (if u = v then x else 0) * ζ ^ (a.val * c.val) := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro p _ hpa; simp [Ne.symm hpa]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have h2 : (∑ p : Fin n, (if p = a then A u v else 0) * ζ ^ (p.val * c.val)) =
        A u v * ζ ^ (a.val * c.val) := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro p _ hpa; simp [hpa]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have h3 : (∑ p : Fin n, (if p = a + 1 then B u v else 0) * ζ ^ (p.val * c.val)) =
        B u v * ζ ^ ((a + 1).val * c.val) := by
      rw [Finset.sum_eq_single (a + 1)]
      · simp
      · intro p _ hpa; simp [hpa]
      · intro ha; exact absurd (Finset.mem_univ (a + 1)) ha
    have h4 : (∑ p : Fin n, (if a = p + 1 then B v u else 0) * ζ ^ (p.val * c.val)) =
        B v u * ζ ^ ((a - 1).val * c.val) := by
      rw [Finset.sum_eq_single (a - 1)]
      · simp
      · intro p _ hpa
        have : a ≠ p + 1 := fun h => hpa (by rw [h, add_sub_cancel_right])
        simp [this]
      · intro ha; exact absurd (Finset.mem_univ (a - 1)) ha
    rw [h1, h2, h3, h4, zeta_pow_fin_mul hζ a c, zeta_pow_fin_sub_one_mul hζ a c]
    ring
  have hdet := congrArg Matrix.det hMF
  rw [Matrix.det_mul, Matrix.det_mul] at hdet
  have hMD : M.det = D.det := mul_right_cancel₀ hF_det_ne (by rw [hdet, mul_comm])
  rw [hMD, Matrix.det_reindex_self, Matrix.det_blockDiagonal]

/-! ### Part 3: Row reduction over ℚ and degree bound -/

private lemma exists_row_reduced_matrix {d : ℕ} (B : Matrix (Fin d) (Fin d) ℚ) :
    ∃ S : Matrix (Fin d) (Fin d) ℚ, S.det ≠ 0 ∧
      ∀ i : Fin d, B.rank ≤ i.val → ∀ j : Fin d, (S * B) i j = 0 := by
  let W : Submodule ℚ (Fin d → ℚ) := LinearMap.range B.mulVecLin
  have hW_dim : Module.finrank ℚ W = B.rank := rfl
  obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
  have hdim_sum : Module.finrank ℚ W + Module.finrank ℚ W' = d := by
    have h := Submodule.finrank_add_eq_of_isCompl hcompl
    simpa [Module.finrank_fin_fun] using h
  set t := B.rank
  have ht_le : t ≤ d := by omega
  have hW'_dim : Module.finrank ℚ W' = d - t := by omega
  let bW : Module.Basis (Fin t) ℚ W := Module.finBasisOfFinrankEq ℚ W hW_dim
  let bW' : Module.Basis (Fin (d - t)) ℚ W' := Module.finBasisOfFinrankEq ℚ W' hW'_dim
  let e_fin : Fin t ⊕ Fin (d - t) ≃ Fin d :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' ht_le))
  let e_mod : (W × W') ≃ₗ[ℚ] (Fin d → ℚ) := Submodule.prodEquivOfIsCompl W W' hcompl
  let b_prod : Module.Basis (Fin t ⊕ Fin (d - t)) ℚ (W × W') := bW.prod bW'
  let b : Module.Basis (Fin d) ℚ (Fin d → ℚ) := (b_prod.map e_mod).reindex e_fin
  let S : Matrix (Fin d) (Fin d) ℚ := b.toMatrix (Pi.basisFun ℚ (Fin d))
  let P : Matrix (Fin d) (Fin d) ℚ := (Pi.basisFun ℚ (Fin d)).toMatrix b
  have hSP : S * P = 1 := by
    simp [S, P]
  have hS_det : S.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hSP
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  refine ⟨S, hS_det, ?_⟩
  intro i hi j
  have hcol : (S * B) i j = b.repr (B.mulVec (Pi.single j 1)) i := by
    have hmul : (S * B).mulVec (Pi.single j 1) = S.mulVec (B.mulVec (Pi.single j 1)) :=
      (Matrix.mulVec_mulVec _ _ _).symm
    have h1 : (S * B) i j = ((S * B).mulVec (Pi.single j 1)) i := by
      simp [Matrix.mulVec_single]
    rw [h1, hmul]
    have h2 : S.mulVec (B.mulVec (Pi.single j 1)) = b.repr (B.mulVec (Pi.single j 1)) := by
      have hP : P.mulVec (b.repr (B.mulVec (Pi.single j 1))) = B.mulVec (Pi.single j 1) := by
        have h := b.toMatrix_mulVec_repr (Pi.basisFun ℚ (Fin d)) (B.mulVec (Pi.single j 1))
        change P.mulVec (b.repr (B.mulVec (Pi.single j 1))) = (Pi.basisFun ℚ (Fin d)).repr (B.mulVec (Pi.single j 1)) at h
        rw [h]
        ext r
        simp [Pi.basisFun_repr]
      calc S.mulVec (B.mulVec (Pi.single j 1))
          = S.mulVec (P.mulVec (b.repr (B.mulVec (Pi.single j 1)))) := by rw [hP]
        _ = (S * P).mulVec (b.repr (B.mulVec (Pi.single j 1))) := Matrix.mulVec_mulVec _ _ _
        _ = b.repr (B.mulVec (Pi.single j 1)) := by rw [hSP, Matrix.one_mulVec]
    exact congrFun h2 i
  rw [hcol]
  set v : Fin d → ℚ := B.mulVec (Pi.single j 1)
  have hv : v ∈ W := ⟨Pi.single j 1, rfl⟩
  have hv_sum : v = ∑ k : Fin t, (bW.repr ⟨v, hv⟩ k) • b (e_fin (Sum.inl k)) := by
    have h1 : (⟨v, hv⟩ : W) = ∑ k : Fin t, (bW.repr ⟨v, hv⟩ k) • bW k :=
      (bW.sum_repr ⟨v, hv⟩).symm
    have h2 := congrArg Subtype.val h1
    simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul] at h2
    calc v = ∑ k : Fin t, (bW.repr ⟨v, hv⟩ k) • (bW k : Fin d → ℚ) := h2
      _ = ∑ k : Fin t, (bW.repr ⟨v, hv⟩ k) • b (e_fin (Sum.inl k)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          simp only [b, Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply,
            b_prod, Module.Basis.prod_apply, Sum.elim_inl]
          change (bW k : Fin d → ℚ) = (bW k : Fin d → ℚ) + 0
          simp
  rw [hv_sum, map_sum]
  simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_finset_sum, Finsupp.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hne : e_fin (Sum.inl k) ≠ i := by
    intro heq
    have hval := congrArg Fin.val heq
    simp only [e_fin, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply,
      Fin.val_cast, Fin.val_castAdd] at hval
    omega
  simp [hne]

/-! ### Part 4: Palindromic polynomial reduction -/

private def IsPalindromicOf {L : Type*} [CommRing L] (t : ℕ) (P : Polynomial L) : Prop :=
  (∀ m, 2 * t < m → P.coeff m = 0) ∧ (∀ m, m ≤ 2 * t → P.coeff (2 * t - m) = P.coeff m)

private lemma palindromic_eval_symm {L : Type*} [Field L] {t : ℕ} {P : Polynomial L}
    (hP : IsPalindromicOf t P) {z : L} (hz : z ≠ 0) :
    z ^ (2 * t) * P.eval z⁻¹ = P.eval z := by
  have hdeg : P.natDegree ≤ 2 * t := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hP.1
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg),
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_le : m ≤ 2 * t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hsub : 2 * t + 1 - 1 - m = 2 * t - m := by omega
  rw [hsub, hP.2 m hm_le, inv_pow]
  have hpow : z ^ (2 * t) = z ^ (2 * t - m) * z ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hm_le]
  rw [hpow]
  field_simp [pow_ne_zero _ hz]

private lemma palindromic_of_eval_symm {L : Type*} [Field L] [CharZero L] {d : ℕ}
    {Q : Polynomial L} (hdeg : Q.natDegree ≤ 2 * d)
    (hsymm : ∀ z : L, z ≠ 0 → z ^ (2 * d) * Q.eval z⁻¹ = Q.eval z) :
    IsPalindromicOf d Q := by
  classical
  haveI : Infinite L := Infinite.of_injective (Nat.cast : ℕ → L) Nat.cast_injective
  refine ⟨fun m hm => Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hm), ?_⟩
  let Qrev : Polynomial L := ∑ m ∈ Finset.range (2 * d + 1), C (Q.coeff (2 * d - m)) * X ^ m
  have hQrev_eval : ∀ z : L, z ≠ 0 → Qrev.eval z = z ^ (2 * d) * Q.eval z⁻¹ := by
    intro z hz
    simp only [Qrev, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X]
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_le : m ≤ 2 * d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hsub : 2 * d + 1 - 1 - m = 2 * d - m := by omega
    rw [hsub, inv_pow]
    have hpow : z ^ (2 * d) = z ^ m * z ^ (2 * d - m) := by
      rw [← pow_add, Nat.add_sub_cancel' hm_le]
    rw [hpow, Nat.sub_sub_self hm_le]
    field_simp [pow_ne_zero _ hz]
  have hQeq : Qrev = Q := by
    by_contra hne
    have hdiff : Qrev - Q ≠ 0 := sub_ne_zero.mpr hne
    have hinf : ({0}ᶜ : Set L).Infinite := by
      simpa [Set.compl_eq_univ_diff] using Set.infinite_univ.diff (Set.finite_singleton (0 : L))
    have hsub : ({0}ᶜ : Set L) ⊆ (Qrev - Q).roots.toFinset := by
      intro z hz
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hdiff, Polynomial.IsRoot.def,
        eval_sub, hQrev_eval z hz, hsymm z hz, sub_self]
    exact hinf ((Qrev - Q).roots.toFinset.finite_toSet.subset hsub)
  intro m hm
  have hcoeff := congrArg (fun p : Polynomial L => p.coeff m) hQeq
  simp only [Qrev, finset_sum_coeff, coeff_C_mul_X_pow] at hcoeff
  rw [Finset.sum_eq_single m] at hcoeff
  · simpa using hcoeff
  · intro k _ hkm; simp [hkm.symm]
  · intro hm'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hm'

private lemma palindromic_eq_eval_sum_inv {L : Type*} [Field L] [CharZero L] :
    ∀ (t : ℕ) (P : Polynomial L), IsPalindromicOf t P →
      ∃ H : Polynomial L, H.natDegree ≤ t ∧
        ∀ z : L, z ≠ 0 → z⁻¹ ^ t * P.eval z = H.eval (z + z⁻¹)
  | 0, P, hP => by
    refine ⟨C (P.coeff 0), by simp, fun z _ => ?_⟩
    have hdeg : P.natDegree = 0 :=
      Nat.eq_zero_of_le_zero (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm =>
        hP.1 m (by omega))
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
    simp
  | t + 1, P, hP => by
    let c : L := P.coeff (2 * (t + 1))
    let B : Polynomial L := (X ^ 2 + 1) ^ (t + 1)
    have hB_pal : IsPalindromicOf (t + 1) B := by
      have hdegB : B.natDegree ≤ 2 * (t + 1) := by
        calc B.natDegree ≤ (t + 1) * (X ^ 2 + 1 : Polynomial L).natDegree := Polynomial.natDegree_pow_le
          _ ≤ (t + 1) * 2 := Nat.mul_le_mul_left _ (by compute_degree!)
          _ = 2 * (t + 1) := mul_comm _ 2
      exact palindromic_of_eval_symm hdegB (fun z hz => by
        simp only [B, eval_pow, eval_add, eval_X, eval_one]
        rw [show z ^ (2 * (t + 1)) = (z ^ 2) ^ (t + 1) by rw [← pow_mul], ← mul_pow]
        congr 1
        field_simp [hz]
        ring)
    have hB_top : B.coeff (2 * (t + 1)) = 1 := by
      have hmon : B.Monic := (Polynomial.monic_X_pow_add_C 1 (by norm_num : (2 : ℕ) ≠ 0)).pow (t + 1)
      have hdeg2 : (X ^ 2 + 1 : Polynomial L).natDegree = 2 := by compute_degree!
      have hdeg : B.natDegree = 2 * (t + 1) := by
        rw [Polynomial.natDegree_pow, hdeg2, mul_comm]
      rw [← hdeg]
      exact hmon.leadingCoeff
    let P' : Polynomial L := P - C c * B
    have hP'_pal : IsPalindromicOf (t + 1) P' := by
      refine ⟨fun m hm => ?_, fun m hm => ?_⟩
      · simp [P', hP.1 m hm, hB_pal.1 m hm]
      · simp [P', hP.2 m hm, hB_pal.2 m hm]
    have hP'_top : P'.coeff (2 * (t + 1)) = 0 := by
      simp [P', c, hB_top]
    have hP'_zero : P'.coeff 0 = 0 := by
      have := hP'_pal.2 0 (Nat.zero_le _)
      simpa [hP'_top] using this.symm
    let P2 : Polynomial L := P'.divX
    have hP'_eq : P' = X * P2 := by
      have h := Polynomial.X_mul_divX_add P'
      rw [hP'_zero, map_zero, add_zero] at h
      exact h.symm
    have hP2_pal : IsPalindromicOf t P2 := by
      refine ⟨fun m hm => ?_, fun m hm => ?_⟩
      · rw [Polynomial.coeff_divX]
        by_cases hgt : 2 * (t + 1) < m + 1
        · exact hP'_pal.1 (m + 1) hgt
        · have heq : m + 1 = 2 * (t + 1) := by omega
          rw [heq]; exact hP'_top
      · rw [Polynomial.coeff_divX, Polynomial.coeff_divX]
        have hsub : 2 * (t + 1) - (m + 1) = 2 * t - m + 1 := by omega
        rw [← hsub]
        exact hP'_pal.2 (m + 1) (by omega)
    obtain ⟨H2, hH2_deg, hH2_eval⟩ := palindromic_eq_eval_sum_inv t P2 hP2_pal
    refine ⟨C c * X ^ (t + 1) + H2, ?_, ?_⟩
    · exact le_trans (Polynomial.natDegree_add_le _ _)
        (max_le (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)) (le_trans hH2_deg (Nat.le_succ t)))
    · intro z hz
      have hP_split : P.eval z = c * (z ^ 2 + 1) ^ (t + 1) + z * P2.eval z := by
        have h1 : P = C c * B + X * P2 := by
          rw [← hP'_eq]; simp [P']
        rw [h1]
        simp [B]
      rw [hP_split, mul_add]
      have hterm1 : z⁻¹ ^ (t + 1) * (c * (z ^ 2 + 1) ^ (t + 1)) = c * (z + z⁻¹) ^ (t + 1) := by
        rw [mul_left_comm, ← mul_pow]
        congr 2
        field_simp [hz]
      have hterm2 : z⁻¹ ^ (t + 1) * (z * P2.eval z) = z⁻¹ ^ t * P2.eval z := by
        rw [pow_succ, mul_assoc, ← mul_assoc z⁻¹ z, inv_mul_cancel₀ hz, one_mul]
      rw [hterm1, hterm2, hH2_eval z hz]
      simp

/-! ### Part 5: Exponential sum to linear recurrence over L and descent to K -/

private lemma recurrence_of_exp_sum {L : Type*} [Field L] {ι : Type*} [Fintype ι]
    (a lam : ι → L) (s : ℕ → L) (hs : ∀ k, s k = ∑ f : ι, a f * (lam f) ^ k) :
    ∃ coeff : Fin (Fintype.card ι) → L,
      ∀ k : ℕ, s (k + Fintype.card ι) = ∑ i : Fin (Fintype.card ι), coeff i * s (k + i.val) := by
  set m := Fintype.card ι
  let Q : Polynomial L := ∏ f : ι, (X - C (lam f))
  have hQ_monic : Q.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun f _ => Polynomial.monic_X_sub_C _)
  have hQ_deg : Q.natDegree = m := by
    have h := Polynomial.natDegree_prod_of_monic (s := (Finset.univ : Finset ι))
      (f := fun f => X - C (lam f)) (fun f _ => Polynomial.monic_X_sub_C _)
    simpa [Q, m] using h
  refine ⟨fun i => -Q.coeff i.val, ?_⟩
  intro k
  have hlam : ∀ f : ι, (lam f) ^ m = ∑ i : Fin m, (-Q.coeff i.val) * (lam f) ^ i.val := by
    intro f
    have hroot : Q.eval (lam f) = 0 := by
      simp only [Q, eval_prod, eval_sub, eval_X, eval_C]
      exact Finset.prod_eq_zero (Finset.mem_univ f) (sub_self _)
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ_deg.le),
      Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range] at hroot
    have hlc : Q.coeff m = 1 := by
      rw [← hQ_deg]
      exact hQ_monic.leadingCoeff
    rw [hlc, one_mul] at hroot
    have hneg : (lam f) ^ m = - ∑ i : Fin m, Q.coeff i.val * (lam f) ^ i.val :=
      eq_neg_of_add_eq_zero_right hroot
    rw [hneg, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hs (k + m)]
  calc ∑ f : ι, a f * (lam f) ^ (k + m)
      = ∑ f : ι, a f * (lam f) ^ k * (lam f) ^ m := by
        refine Finset.sum_congr rfl fun f _ => by rw [pow_add]; ring
    _ = ∑ f : ι, a f * (lam f) ^ k * (∑ i : Fin m, (-Q.coeff i.val) * (lam f) ^ i.val) := by
        refine Finset.sum_congr rfl fun f _ => by rw [hlam f]
    _ = ∑ f : ι, ∑ i : Fin m, (-Q.coeff i.val) * (a f * (lam f) ^ (k + i.val)) := by
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [pow_add]; ring
    _ = ∑ i : Fin m, (-Q.coeff i.val) * (∑ f : ι, a f * (lam f) ^ (k + i.val)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ i : Fin m, (-Q.coeff i.val) * s (k + i.val) := by
        refine Finset.sum_congr rfl fun i _ => by rw [hs]

private lemma recurrence_descent_field {K L : Type*} [Field K] [Field L] [Algebra K L]
    {m : ℕ} {s : ℕ → K} {c : Fin m → L}
    (hc : ∀ k, algebraMap K L (s (k + m)) = ∑ i : Fin m, c i * algebraMap K L (s (k + i.val))) :
    ∃ c' : Fin m → K, ∀ k, s (k + m) = ∑ i : Fin m, c' i * s (k + i.val) := by
  have hinj : LinearMap.ker (Algebra.linearMap K L) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact (algebraMap K L).injective
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K L) hinj
  refine ⟨fun i => φ (c i), fun k => ?_⟩
  have h1 := congrArg φ (hc k)
  have hL : φ (algebraMap K L (s (k + m))) = s (k + m) :=
    LinearMap.congr_fun hφ (s (k + m))
  rw [hL, map_sum] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsmul : c i * algebraMap K L (s (k + i.val)) = s (k + i.val) • c i := by
    rw [Algebra.smul_def, mul_comm]
  rw [hsmul, map_smul, smul_eq_mul, mul_comm]

/-! ### Part 6: Fatou's Lemma (descent from FractionRing R to UFD R) -/

private lemma prime_dvd_powerSeries_right {R : Type*} [CommRing R] [IsDomain R]
    {p : R} (hp : Prime p) {B W : PowerSeries R}
    (hB : ∃ i, ¬ p ∣ PowerSeries.coeff i B)
    (hBW : ∀ n, p ∣ PowerSeries.coeff n (B * W)) :
    ∀ j, p ∣ PowerSeries.coeff j W := by
  by_contra hnot
  push_neg at hnot
  classical
  let i0 := Nat.find hB
  have hi0 : ¬ p ∣ PowerSeries.coeff i0 B := Nat.find_spec hB
  have hi0_min : ∀ a < i0, p ∣ PowerSeries.coeff a B := fun a ha => by
    by_contra h; exact Nat.find_min hB ha h
  let j0 := Nat.find hnot
  have hj0 : ¬ p ∣ PowerSeries.coeff j0 W := Nat.find_spec hnot
  have hj0_min : ∀ b < j0, p ∣ PowerSeries.coeff b W := fun b hb => by
    by_contra h; exact Nat.find_min hnot hb h
  have hdvd_sum : p ∣ PowerSeries.coeff (i0 + j0) (B * W) := hBW (i0 + j0)
  rw [PowerSeries.coeff_mul] at hdvd_sum
  have hmem : (i0, j0) ∈ Finset.antidiagonal (i0 + j0) := by
    simp [Finset.mem_antidiagonal]
  have hrest : p ∣ ∑ q ∈ (Finset.antidiagonal (i0 + j0)).erase (i0, j0),
      PowerSeries.coeff q.1 B * PowerSeries.coeff q.2 W := by
    apply Finset.dvd_sum
    intro q hq
    have hq_ne : q ≠ (i0, j0) := (Finset.mem_erase.mp hq).1
    have hq_sum : q.1 + q.2 = i0 + j0 := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hq).2
    by_cases h1 : q.1 < i0
    · exact dvd_mul_of_dvd_left (hi0_min q.1 h1) _
    · have h2 : q.2 < j0 := by
        by_contra hge
        have hq1 : q.1 = i0 := by omega
        have hq2 : q.2 = j0 := by omega
        exact hq_ne (Prod.ext hq1 hq2)
      exact dvd_mul_of_dvd_right (hj0_min q.2 h2) _
  have hterm : p ∣ PowerSeries.coeff i0 B * PowerSeries.coeff j0 W := by
    have hsplit := Finset.add_sum_erase (Finset.antidiagonal (i0 + j0))
      (fun q => PowerSeries.coeff q.1 B * PowerSeries.coeff q.2 W) hmem
    rw [← hsplit] at hdvd_sum
    exact (dvd_add_left hrest).mp hdvd_sum
  rcases hp.dvd_or_dvd hterm with h1 | h2
  · exact hi0 h1
  · exact hj0 h2

private lemma fatou_unit_of_prim_mul_eq_C {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {B : Polynomial R} (hB_prim : B.IsPrimitive)
    (hB0_ne : B.coeff 0 ≠ 0) {c : R} (hc_ne : c ≠ 0)
    (hW : ∃ W : PowerSeries R, (B : PowerSeries R) * W = PowerSeries.C c) :
    IsUnit (B.coeff 0) := by
  by_contra hnot_unit
  obtain ⟨p, hp_irr, hpdvd⟩ := WfDvdMonoid.exists_irreducible_factor hnot_unit hB0_ne
  have hp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
  have hB_ndvd : ∃ i, ¬ p ∣ PowerSeries.coeff i (B : PowerSeries R) := by
    by_contra hall
    push_neg at hall
    have hdvd_B : Polynomial.C p ∣ B := by
      rw [Polynomial.C_dvd_iff_dvd_coeff]
      intro i
      simpa using hall i
    have hunit : IsUnit p := by
      have := Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hB_prim p hdvd_B
      exact this
    exact hp.not_unit hunit
  -- Well-founded induction on c under DvdNotUnit
  have hmain : ∀ c : R, c ≠ 0 →
      (∃ W : PowerSeries R, (B : PowerSeries R) * W = PowerSeries.C c) → False := by
    intro c
    induction c using (wellFounded_dvdNotUnit (α := R)).induction with
    | h c ih =>
      intro hc ⟨W, hBW⟩
      have hc0 : B.coeff 0 * PowerSeries.coeff 0 W = c := by
        have h0 := congrArg (PowerSeries.coeff 0) hBW
        simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h0
      have hpc : p ∣ c := by
        rw [← hc0]
        exact dvd_mul_of_dvd_left hpdvd _
      obtain ⟨c1, hc1⟩ := hpc
      have hc1_ne : c1 ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hc1; exact hc hc1
      have hBW_dvd : ∀ n, p ∣ PowerSeries.coeff n ((B : PowerSeries R) * W) := by
        intro n
        rw [hBW]
        by_cases hn : n = 0
        · subst hn
          rw [PowerSeries.coeff_C]
          simp only [↓reduceIte]
          exact ⟨c1, hc1⟩
        · simp [PowerSeries.coeff_C, hn]
      have hW_dvd : ∀ j, p ∣ PowerSeries.coeff j W :=
        prime_dvd_powerSeries_right hp hB_ndvd hBW_dvd
      choose W1_coeff hW1_coeff using hW_dvd
      let W1 : PowerSeries R := PowerSeries.mk W1_coeff
      have hW_eq : W = PowerSeries.C p * W1 := by
        ext n
        simp [W1, hW1_coeff n]
      have hBW1 : (B : PowerSeries R) * W1 = PowerSeries.C c1 := by
        have h1 : PowerSeries.C p * ((B : PowerSeries R) * W1) = PowerSeries.C p * PowerSeries.C c1 := by
          calc PowerSeries.C p * ((B : PowerSeries R) * W1)
              = (B : PowerSeries R) * (PowerSeries.C p * W1) := by ring
            _ = (B : PowerSeries R) * W := by rw [← hW_eq]
            _ = PowerSeries.C c := hBW
            _ = PowerSeries.C (p * c1) := by rw [hc1]
            _ = PowerSeries.C p * PowerSeries.C c1 := map_mul _ _ _
        ext n
        have hn := congrArg (PowerSeries.coeff n) h1
        simp only [PowerSeries.coeff_C_mul] at hn
        exact mul_left_cancel₀ hp.ne_zero hn
      have hdnu : DvdNotUnit c1 c := ⟨hc1_ne, p, hp.not_unit, by rw [hc1, mul_comm]⟩
      exact ih c1 hdnu hc1_ne ⟨W1, hBW1⟩
  exact hmain c hc_ne hW

private lemma exists_clear_denom_poly {R : Type*} [CommRing R] [IsDomain R]
    (P : Polynomial (FractionRing R)) :
    ∃ (d : R) (Q : Polynomial R), d ≠ 0 ∧
      Q.map (algebraMap R (FractionRing R)) = C (algebraMap R (FractionRing R) d) * P := by
  classical
  have hcoeff : ∀ i : ℕ, ∃ (n d : R), d ≠ 0 ∧
      algebraMap R (FractionRing R) d * P.coeff i = algebraMap R (FractionRing R) n := by
    intro i
    obtain ⟨⟨n, d, hd⟩, h⟩ := IsLocalization.surj (nonZeroDivisors R) (P.coeff i)
    refine ⟨n, d, mem_nonZeroDivisors_iff_ne_zero.mp hd, ?_⟩
    rw [mul_comm]; exact h
  choose num den hden_ne hden_eq using hcoeff
  let d : R := ∏ i ∈ Finset.range (P.natDegree + 1), den i
  have hd_ne : d ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hden_ne i)
  let Q : Polynomial R :=
    ∑ i ∈ Finset.range (P.natDegree + 1),
      C (num i * ∏ j ∈ (Finset.range (P.natDegree + 1)).erase i, den j) * X ^ i
  refine ⟨d, Q, hd_ne, ?_⟩
  ext k
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  by_cases hk : k ∈ Finset.range (P.natDegree + 1)
  · simp only [Q, finset_sum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, map_mul, map_prod]
      have hd_split : d = den k * ∏ j ∈ (Finset.range (P.natDegree + 1)).erase k, den j :=
        (Finset.mul_prod_erase _ _ hk).symm
      rw [hd_split, map_mul, map_prod, mul_right_comm, hden_eq k]
    · intro i _ hik; simp [hik.symm]
    · intro hk'; exact absurd hk hk'
  · have hP0 : P.coeff k = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_le (fun h => hk (Finset.mem_range.mpr (Nat.lt_succ_of_le h))))
    rw [hP0, mul_zero]
    simp only [Q, finset_sum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_zero, map_zero]
    intro i hi
    have hik : k ≠ i := fun h => hk (h ▸ hi)
    simp [hik]

private lemma fatou_recurrence_descent {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [NormalizedGCDMonoid R]
    {m : ℕ} (hm : 0 < m) (s : ℕ → R)
    (c : Fin m → FractionRing R)
    (hc : ∀ k : ℕ, algebraMap R (FractionRing R) (s (k + m)) =
      ∑ i : Fin m, c i * algebraMap R (FractionRing R) (s (k + i.val))) :
    ∃ cR : Fin m → R, ∀ k : ℕ, s (k + m) = ∑ i : Fin m, cR i * s (k + i.val) := by
  classical
  let K := FractionRing R
  let ι := algebraMap R K
  have hι_inj : Function.Injective ι := IsFractionRing.injective R K
  let S : PowerSeries R := PowerSeries.mk s
  let SK : PowerSeries K := S.map ι
  let B0 : Polynomial K := 1 - ∑ i : Fin m, C (c i) * X ^ (m - i.val)
  have hB0_coeff0 : B0.coeff 0 = 1 := by
    simp only [B0, coeff_sub, coeff_one_zero, finset_sum_coeff, coeff_C_mul_X_pow]
    have hzero : (∑ i : Fin m, if 0 = m - i.val then c i else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have : 0 ≠ m - i.val := by omega
      simp [this]
    rw [hzero, sub_zero]
  have hB0_deg : B0.natDegree ≤ m := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    exact le_trans (Polynomial.natDegree_C_mul_le _ _)
      (by rw [Polynomial.natDegree_X_pow]; exact Nat.sub_le m i.val)
  have hB0S_zero : ∀ n, m ≤ n → PowerSeries.coeff n ((B0 : PowerSeries K) * SK) = 0 := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [PowerSeries.coeff_mul]
    have hcoeff_B0 : ∀ j : ℕ, B0.coeff j =
        if hj0 : j = 0 then 1 else if hj : j ≤ m then - c ⟨m - j, by omega⟩ else 0 := by
      intro j
      by_cases hj0 : j = 0
      · subst hj0; simpa using hB0_coeff0
      · simp only [hj0, ↓reduceDIte, B0, coeff_sub, coeff_one, ↓reduceIte, zero_sub,
          finset_sum_coeff, coeff_C_mul_X_pow]
        by_cases hjm : j ≤ m
        · simp only [hjm, ↓reduceDIte]
          rw [Finset.sum_eq_single ⟨m - j, by omega⟩]
          · have hsub : j = m - (m - j) := by omega
            rw [if_pos hsub]
          · intro i _ hi
            have hne : j ≠ m - i.val := by
              intro h; apply hi; ext; simp; omega
            rw [if_neg hne]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · simp only [hjm, ↓reduceDIte]
          rw [Finset.sum_eq_zero, neg_zero]
          intro i _
          have : j ≠ m - i.val := by omega
          rw [if_neg this]
    have hsum : (∑ q ∈ Finset.antidiagonal (k + m),
        PowerSeries.coeff q.1 (B0 : PowerSeries K) * PowerSeries.coeff q.2 SK) =
        ι (s (k + m)) - ∑ i : Fin m, c i * ι (s (k + i.val)) := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
        PowerSeries.coeff a (B0 : PowerSeries K) * PowerSeries.coeff b SK)]
      rw [Finset.sum_range_succ']
      simp only [Polynomial.coeff_coe, hB0_coeff0, one_mul, Nat.sub_zero,
        SK, PowerSeries.coeff_map, S, PowerSeries.coeff_mk]
      have hsplit : ∑ j ∈ Finset.range (k + m),
          B0.coeff (j + 1) * ι (s (k + m - (j + 1))) =
          ∑ j ∈ Finset.range m, B0.coeff (j + 1) * ι (s (k + m - (j + 1))) := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hjm => ?_
        have hgt : m < j + 1 := by
          rw [Finset.mem_range] at hjm; omega
        rw [hcoeff_B0 (j + 1)]
        simp [Nat.not_le_of_gt hgt]
      have hneg : ∑ j ∈ Finset.range m, B0.coeff (j + 1) * ι (s (k + m - (j + 1))) =
          - ∑ i : Fin m, c i * ι (s (k + i.val)) := by
        rw [← Fin.sum_univ_eq_sum_range, ← Finset.sum_neg_distrib]
        refine Finset.sum_equiv (Equiv.ofBijective (fun j : Fin m => (⟨m - 1 - j.val, by omega⟩ : Fin m))
          ⟨fun a b h => Fin.ext (by simp at h; omega),
           fun b => ⟨⟨m - 1 - b.val, by omega⟩, Fin.ext (by simp; omega)⟩⟩) (fun _ => by simp) ?_
        intro j _
        rw [hcoeff_B0 (j.val + 1)]
        have hne0 : j.val + 1 ≠ 0 := Nat.succ_ne_zero j.val
        have hle : j.val + 1 ≤ m := j.isLt
        rw [dif_neg hne0, dif_pos hle]
        change -c ⟨m - (j.val + 1), _⟩ * ι (s (k + m - (j.val + 1))) =
          -(c ⟨m - 1 - j.val, _⟩ * ι (s (k + (m - 1 - j.val))))
        have hidx1 : (⟨m - (j.val + 1), by omega⟩ : Fin m) = ⟨m - 1 - j.val, by omega⟩ := by
          ext; simp; omega
        have hidx2 : k + m - (j.val + 1) = k + (m - 1 - j.val) := by omega
        rw [hidx1, hidx2]
        ring
      rw [hsplit, hneg, add_comm, sub_eq_add_neg]
    rw [hsum, hc k, sub_self]
  let A0 : Polynomial K := ∑ n ∈ Finset.range m,
    C (PowerSeries.coeff n ((B0 : PowerSeries K) * SK)) * X ^ n
  have hA0_eq : (B0 : PowerSeries K) * SK = (A0 : PowerSeries K) := by
    ext n
    by_cases hn : n < m
    · simp only [Polynomial.coeff_coe, A0, finset_sum_coeff, coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single n]
      · simp
      · intro i _ hin; simp [hin.symm]
      · intro hn'; exact absurd (Finset.mem_range.mpr hn) hn'
    · rw [hB0S_zero n (Nat.le_of_not_lt hn)]
      simp only [Polynomial.coeff_coe, A0, finset_sum_coeff, coeff_C_mul_X_pow]
      symm
      refine Finset.sum_eq_zero fun i hi => ?_
      have : n ≠ i := by rw [Finset.mem_range] at hi; omega
      simp [this]
  have hA0_zero : ∀ n, m ≤ n → A0.coeff n = 0 := by
    intro n hn
    have h := congrArg (PowerSeries.coeff n) hA0_eq
    simpa [hB0S_zero n hn] using h.symm
  -- Reduce A0, B0 by their gcd in Polynomial K
  let g : Polynomial K := EuclideanDomain.gcd A0 B0
  have hB0_ne : B0 ≠ 0 := by intro h0; rw [h0, coeff_zero] at hB0_coeff0; exact zero_ne_one hB0_coeff0
  have hg_dvd_A0 : g ∣ A0 := EuclideanDomain.gcd_dvd_left A0 B0
  have hg_dvd_B0 : g ∣ B0 := EuclideanDomain.gcd_dvd_right A0 B0
  have hg0_ne : g.coeff 0 ≠ 0 := by
    obtain ⟨q, hq⟩ := hg_dvd_B0
    have h0 := congrArg (fun p : Polynomial K => p.coeff 0) hq
    rw [hB0_coeff0, Polynomial.mul_coeff_zero] at h0
    intro hg0; rw [hg0, zero_mul] at h0; exact one_ne_zero h0
  let g1 : Polynomial K := C (g.coeff 0)⁻¹ * g
  have hg1_ne : g1 ≠ 0 := by
    intro h0
    have := congrArg (fun p : Polynomial K => p.coeff 0) h0
    simp [g1, inv_mul_cancel₀ hg0_ne] at this
  have hg1_coeff0 : g1.coeff 0 = 1 := by simp [g1, inv_mul_cancel₀ hg0_ne]
  have hg1_dvd_A0 : g1 ∣ A0 := by
    obtain ⟨q, hq⟩ := hg_dvd_A0
    refine ⟨C (g.coeff 0) * q, ?_⟩
    calc A0 = g * q := hq
      _ = C ((g.coeff 0)⁻¹ * g.coeff 0) * (g * q) := by rw [inv_mul_cancel₀ hg0_ne, map_one, one_mul]
      _ = g1 * (C (g.coeff 0) * q) := by simp only [g1, map_mul]; ring
  have hg1_dvd_B0 : g1 ∣ B0 := by
    obtain ⟨q, hq⟩ := hg_dvd_B0
    refine ⟨C (g.coeff 0) * q, ?_⟩
    calc B0 = g * q := hq
      _ = C ((g.coeff 0)⁻¹ * g.coeff 0) * (g * q) := by rw [inv_mul_cancel₀ hg0_ne, map_one, one_mul]
      _ = g1 * (C (g.coeff 0) * q) := by simp only [g1, map_mul]; ring
  obtain ⟨A1, hA1_eq⟩ := hg1_dvd_A0
  obtain ⟨B1, hB1_eq⟩ := hg1_dvd_B0
  have hB1_coeff0 : B1.coeff 0 = 1 := by
    have h0 := congrArg (fun p : Polynomial K => p.coeff 0) hB1_eq
    rw [hB0_coeff0, Polynomial.mul_coeff_zero, hg1_coeff0, one_mul] at h0
    exact h0.symm
  have hB1_ne : B1 ≠ 0 := by intro h0; rw [h0, coeff_zero] at hB1_coeff0; exact zero_ne_one hB1_coeff0
  have hB1_deg : B1.natDegree ≤ m := by
    have hdeg := congrArg Polynomial.natDegree hB1_eq
    rw [Polynomial.natDegree_mul hg1_ne hB1_ne] at hdeg
    omega
  have hA1_zero : ∀ n, m ≤ n → A1.coeff n = 0 := by
    intro n hn
    by_cases hA10 : A1 = 0
    · simp [hA10]
    · have hA0_ne : A0 ≠ 0 := by rw [hA1_eq]; exact mul_ne_zero hg1_ne hA10
      have hA0_deg : A0.natDegree < m := by
        by_contra hge
        exact Polynomial.leadingCoeff_ne_zero.mpr hA0_ne (hA0_zero A0.natDegree (Nat.le_of_not_lt hge))
      have hdeg := congrArg Polynomial.natDegree hA1_eq
      rw [Polynomial.natDegree_mul hg1_ne hA10] at hdeg
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hcop : IsCoprime A1 B1 := by
    have hbez : g = A0 * EuclideanDomain.gcdA A0 B0 + B0 * EuclideanDomain.gcdB A0 B0 :=
      EuclideanDomain.gcd_eq_gcd_ab A0 B0
    refine ⟨C (g.coeff 0)⁻¹ * EuclideanDomain.gcdA A0 B0,
      C (g.coeff 0)⁻¹ * EuclideanDomain.gcdB A0 B0, ?_⟩
    apply mul_left_cancel₀ hg1_ne
    calc g1 * (C (g.coeff 0)⁻¹ * EuclideanDomain.gcdA A0 B0 * A1 +
            C (g.coeff 0)⁻¹ * EuclideanDomain.gcdB A0 B0 * B1)
        = C (g.coeff 0)⁻¹ * (g1 * A1 * EuclideanDomain.gcdA A0 B0 +
            g1 * B1 * EuclideanDomain.gcdB A0 B0) := by ring
      _ = C (g.coeff 0)⁻¹ * (A0 * EuclideanDomain.gcdA A0 B0 +
            B0 * EuclideanDomain.gcdB A0 B0) := by rw [← hA1_eq, ← hB1_eq]
      _ = C (g.coeff 0)⁻¹ * g := by rw [← hbez]
      _ = g1 * 1 := by simp [g1]
  have hB1S : (B1 : PowerSeries K) * SK = (A1 : PowerSeries K) := by
    have hmul : (g1 : PowerSeries K) * ((B1 : PowerSeries K) * SK) =
        (g1 : PowerSeries K) * (A1 : PowerSeries K) := by
      rw [← mul_assoc, ← Polynomial.coe_mul, ← hB1_eq, hA0_eq, hA1_eq, Polynomial.coe_mul]
    ext n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have h0 := congrArg (PowerSeries.coeff n) hmul
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
          PowerSeries.coeff a (g1 : PowerSeries K) * PowerSeries.coeff b ((B1 : PowerSeries K) * SK)),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
          PowerSeries.coeff a (g1 : PowerSeries K) * PowerSeries.coeff b (A1 : PowerSeries K)),
        Finset.sum_range_succ', Finset.sum_range_succ'] at h0
      simp only [Polynomial.coeff_coe, hg1_coeff0, one_mul, Nat.sub_zero] at h0
      have hsum_eq : ∑ j ∈ Finset.range n,
            g1.coeff (j + 1) * PowerSeries.coeff (n - (j + 1)) ((B1 : PowerSeries K) * SK) =
          ∑ j ∈ Finset.range n,
            g1.coeff (j + 1) * PowerSeries.coeff (n - (j + 1)) (A1 : PowerSeries K) :=
        Finset.sum_congr rfl fun j hj => by
          rw [ih (n - (j + 1)) (by rw [Finset.mem_range] at hj; omega)]
      rw [hsum_eq] at h0
      simp only [Polynomial.coeff_coe] at h0 ⊢
      exact add_left_cancel h0
  -- Helper: mapping polynomial as power series
  have hps_map_coe : ∀ P : Polynomial R, ((P : PowerSeries R).map ι) = ((P.map ι : Polynomial K) : PowerSeries K) := by
    intro P; ext n; simp [PowerSeries.coeff_map, Polynomial.coeff_coe]
  -- Clear denominators of B1 and take primitive part
  obtain ⟨d0, Bt0, hd0_ne, hBt0⟩ := exists_clear_denom_poly B1
  have hBt0_ne : Bt0 ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hBt0
    have h0' := congrArg (fun p : Polynomial K => p.coeff 0) hBt0
    simp only [Polynomial.coeff_zero, Polynomial.coeff_C_mul, hB1_coeff0, mul_one] at h0'
    exact hd0_ne (hι_inj (by rw [map_zero]; exact h0'.symm))
  let cont := Bt0.content
  have hcont_ne : cont ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hBt0_ne
  let Bt := Bt0.primPart
  have hBt_prim : Bt.IsPrimitive := Polynomial.isPrimitive_primPart Bt0
  have hBt_eq : C cont * Bt = Bt0 := (Polynomial.eq_C_content_mul_primPart Bt0).symm
  have hBt0_coeff0 : Bt0.coeff 0 = d0 := by
    apply hι_inj
    have h0 := congrArg (fun p : Polynomial K => p.coeff 0) hBt0
    simpa only [Polynomial.coeff_map, Polynomial.coeff_C_mul, hB1_coeff0, mul_one] using h0
  have hcont_dvd_d0 : cont ∣ d0 := by
    rw [← hBt0_coeff0, ← hBt_eq, Polynomial.coeff_C_mul]
    exact dvd_mul_right cont _
  obtain ⟨d1, hd1_eq⟩ := hcont_dvd_d0
  have hd1_ne : d1 ≠ 0 := by intro h0; rw [h0, mul_zero] at hd1_eq; exact hd0_ne hd1_eq
  have hBt_map : Bt.map ι = C (ι d1) * B1 := by
    have hCne : C (ι cont) ≠ 0 := by
      intro h0
      have := congrArg (fun p : Polynomial K => p.coeff 0) h0
      simp only [Polynomial.coeff_C_zero, Polynomial.coeff_zero] at this
      exact hcont_ne (hι_inj (by rw [map_zero]; exact this))
    apply mul_left_cancel₀ hCne
    calc C (ι cont) * Bt.map ι
        = (C cont * Bt).map ι := by simp
      _ = Bt0.map ι := by rw [hBt_eq]
      _ = C (ι d0) * B1 := hBt0
      _ = C (ι cont) * (C (ι d1) * B1) := by rw [hd1_eq, map_mul, map_mul, mul_assoc]
  have hBt_coeff0 : Bt.coeff 0 = d1 := by
    apply hι_inj
    have h0 := congrArg (fun p : Polynomial K => p.coeff 0) hBt_map
    simpa only [Polynomial.coeff_map, Polynomial.coeff_C_mul, hB1_coeff0, mul_one] using h0
  -- Form At = Bt * S as a polynomial in R[X]
  let At_ps : PowerSeries R := (Bt : PowerSeries R) * S
  have hAt_map : At_ps.map ι = ((C (ι d1) * A1 : Polynomial K) : PowerSeries K) := by
    calc At_ps.map ι
        = ((Bt : PowerSeries R).map ι) * SK := by simp [At_ps, SK, map_mul]
      _ = ((Bt.map ι : Polynomial K) : PowerSeries K) * SK := by rw [hps_map_coe]
      _ = ((C (ι d1) * B1 : Polynomial K) : PowerSeries K) * SK := by rw [hBt_map]
      _ = ((C (ι d1) : Polynomial K) : PowerSeries K) * ((B1 : PowerSeries K) * SK) := by
          push_cast; ring
      _ = ((C (ι d1) * A1 : Polynomial K) : PowerSeries K) := by
          rw [hB1S]
          exact (Polynomial.coe_mul (C (ι d1)) A1).symm
  have hAt_zero : ∀ n, m ≤ n → PowerSeries.coeff n At_ps = 0 := by
    intro n hn
    apply hι_inj
    have h := congrArg (PowerSeries.coeff n) hAt_map
    simp only [PowerSeries.coeff_map, Polynomial.coeff_coe, coeff_C_mul, hA1_zero n hn,
      mul_zero] at h
    rw [map_zero]; exact h
  let At : Polynomial R := ∑ n ∈ Finset.range m, C (PowerSeries.coeff n At_ps) * X ^ n
  have hAt_ps_eq : (At : PowerSeries R) = At_ps := by
    ext n
    by_cases hn : n < m
    · simp only [Polynomial.coeff_coe, At, finset_sum_coeff, coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single n]
      · simp
      · intro i _ hin; simp [hin.symm]
      · intro hn'; exact absurd (Finset.mem_range.mpr hn) hn'
    · rw [hAt_zero n (Nat.le_of_not_lt hn)]
      simp only [Polynomial.coeff_coe, At, finset_sum_coeff, coeff_C_mul_X_pow]
      refine Finset.sum_eq_zero fun i hi => ?_
      have : n ≠ i := by rw [Finset.mem_range] at hi; omega
      simp [this]
  have hAt_map_poly : At.map ι = C (ι d1) * A1 := by
    ext n
    have h := congrArg (PowerSeries.coeff n) hAt_map
    rw [← hAt_ps_eq] at h
    simpa only [PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_map] using h
  -- Bezout relation in R[X]
  obtain ⟨U, V, hUV⟩ := hcop
  obtain ⟨dU, U0, hdU_ne, hU0⟩ := exists_clear_denom_poly U
  obtain ⟨dV, V0, hdV_ne, hV0⟩ := exists_clear_denom_poly V
  let U1 : Polynomial R := C dV * U0
  let V1 : Polynomial R := C dU * V0
  let c0 : R := dU * dV * d1
  have hc0_ne : c0 ≠ 0 := mul_ne_zero (mul_ne_zero hdU_ne hdV_ne) hd1_ne
  have hbezR : U1 * At + V1 * Bt = C c0 := by
    apply Polynomial.map_injective ι hι_inj
    have hU0' : U0.map ι = C (ι dU) * U := hU0
    have hV0' : V0.map ι = C (ι dV) * V := hV0
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, U1, V1,
      hU0', hV0', hAt_map_poly, hBt_map, c0, map_mul]
    have h1 : C (ι dV) * (C (ι dU) * U) * (C (ι d1) * A1) +
        C (ι dU) * (C (ι dV) * V) * (C (ι d1) * B1) =
        C (ι dU) * C (ι dV) * C (ι d1) * (U * A1 + V * B1) := by ring
    rw [h1, hUV, mul_one]
  -- Apply Fatou unit lemma
  have hd1_unit : IsUnit d1 := by
    rw [← hBt_coeff0]
    refine fatou_unit_of_prim_mul_eq_C hBt_prim (by rw [hBt_coeff0]; exact hd1_ne) hc0_ne ?_
    refine ⟨(U1 : PowerSeries R) * S + (V1 : PowerSeries R), ?_⟩
    calc (Bt : PowerSeries R) * ((U1 : PowerSeries R) * S + (V1 : PowerSeries R))
        = (U1 : PowerSeries R) * ((Bt : PowerSeries R) * S) + (V1 : PowerSeries R) * (Bt : PowerSeries R) := by ring
      _ = (U1 : PowerSeries R) * (At : PowerSeries R) + (V1 : PowerSeries R) * (Bt : PowerSeries R) := by
          rw [hAt_ps_eq]
      _ = ((U1 * At + V1 * Bt : Polynomial R) : PowerSeries R) := by push_cast; rfl
      _ = ((C c0 : Polynomial R) : PowerSeries R) := by rw [hbezR]
      _ = PowerSeries.C c0 := by ext n; simp [Polynomial.coeff_coe, Polynomial.coeff_C, PowerSeries.coeff_C]
  obtain ⟨u, hu⟩ := hd1_unit
  let BR : Polynomial R := C ((u⁻¹ : Rˣ) : R) * Bt
  have hBR_coeff0 : BR.coeff 0 = 1 := by
    rw [Polynomial.coeff_C_mul, hBt_coeff0, ← hu]
    exact u.inv_mul
  have hBR_map : BR.map ι = B1 := by
    simp only [BR, Polynomial.map_mul, Polynomial.map_C, hBt_map, ← mul_assoc, ← map_mul]
    rw [← hu, u.inv_mul, map_one, map_one, one_mul]
  have hBR_deg : BR.natDegree ≤ m := by
    rw [← Polynomial.natDegree_map_eq_of_injective hι_inj, hBR_map]
    exact hB1_deg
  have hBRS_zero : ∀ k : ℕ, PowerSeries.coeff (k + m) ((BR : PowerSeries R) * S) = 0 := by
    intro k
    apply hι_inj
    have h : ((BR : PowerSeries R) * S).map ι = (A1 : PowerSeries K) := by
      rw [map_mul, hps_map_coe, hBR_map]
      exact hB1S
    have hcoeff := congrArg (PowerSeries.coeff (k + m)) h
    rw [PowerSeries.coeff_map, Polynomial.coeff_coe, hA1_zero (k + m) (Nat.le_add_left m k)] at hcoeff
    rw [map_zero]; exact hcoeff
  refine ⟨fun i => -BR.coeff (m - i.val), fun k => ?_⟩
  have h0 := hBRS_zero k
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
    PowerSeries.coeff a (BR : PowerSeries R) * PowerSeries.coeff b S),
    Finset.sum_range_succ'] at h0
  simp only [Polynomial.coeff_coe, hBR_coeff0, one_mul, Nat.sub_zero,
    S, PowerSeries.coeff_mk] at h0
  have hsplit : ∑ j ∈ Finset.range (k + m),
      BR.coeff (j + 1) * s (k + m - (j + 1)) =
      ∑ j ∈ Finset.range m, BR.coeff (j + 1) * s (k + m - (j + 1)) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hjm => ?_
    have hgt : m < j + 1 := by rw [Finset.mem_range] at hjm; omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hBR_deg hgt), zero_mul]
  rw [hsplit] at h0
  have heq : s (k + m) = - ∑ j ∈ Finset.range m, BR.coeff (j + 1) * s (k + m - (j + 1)) :=
    eq_neg_of_add_eq_zero_right h0
  rw [heq, ← Fin.sum_univ_eq_sum_range, ← Finset.sum_neg_distrib]
  refine Finset.sum_equiv (Equiv.ofBijective (fun j : Fin m => (⟨m - 1 - j.val, by omega⟩ : Fin m))
    ⟨fun a b h => Fin.ext (by simp at h; omega),
     fun b => ⟨⟨m - 1 - b.val, by omega⟩, Fin.ext (by simp; omega)⟩⟩) (fun _ => by simp) ?_
  intro j _
  have h1 : m - (m - 1 - j.val) = j.val + 1 := by omega
  have h2 : k + m - (j.val + 1) = k + (m - 1 - j.val) := by omega
  change -(BR.coeff (j.val + 1) * s (k + m - (j.val + 1))) =
    -BR.coeff (m - (m - 1 - j.val)) * s (k + (m - 1 - j.val))
  rw [h1, h2]
  ring

/-! ### Part 7: Main theorem assembly -/

private lemma main_proof :
    ∀ (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℤ), A.IsSymm →
      ∃ (r : ℕ) (coeff : Fin r → Polynomial ℤ),
        0 < r ∧ r ≤ 3 ^ (B.map (Int.castRingHom ℚ)).rank ∧
          OMA.S_mo_485434.FollowsRecurrence (OMA.S_mo_485434.sequence A B) r coeff := by
  intro d A B hA
  set t := (B.map (Int.castRingHom ℚ)).rank
  let R := Polynomial ℤ
  let K := FractionRing R
  let L := AlgebraicClosure K
  let ιRK : R →+* K := algebraMap R K
  let ιKL : K →+* L := algebraMap K L
  let ιRL : R →+* L := ιKL.comp ιRK
  let ιZL : ℤ →+* L := ιRL.comp Polynomial.C
  let ιQL : ℚ →+* L := Rat.castHom L
  have hιQL_comp : ιQL.comp (Int.castRingHom ℚ) = ιZL := by
    ext; simp [ιQL, ιZL]
  let x : L := ιRL Polynomial.X
  let AL : Matrix (Fin d) (Fin d) L := A.map ιZL
  let BL : Matrix (Fin d) (Fin d) L := B.map ιZL
  have hAL_symm : ALᵀ = AL := by
    ext i j
    simp only [AL, Matrix.transpose_apply, Matrix.map_apply]
    have h := congrFun (congrFun hA i) j
    simpa [Matrix.transpose_apply] using congrArg ιZL h
  -- Step 1: Build M_poly over L[Z] and Q = det M_poly
  let Mpoly : Matrix (Fin d) (Fin d) (Polynomial L) :=
    Matrix.of fun i j =>
      X * C ((Matrix.scalar (Fin d) x - AL) i j) - X ^ 2 * C (BL i j) - C (BL j i)
  let Q : Polynomial L := Mpoly.det
  -- Step 2: Degree bound Q.natDegree ≤ d + t using row reduction over ℚ
  obtain ⟨SQ, hSQ_det, hSQ_zero⟩ := exists_row_reduced_matrix (B.map (Int.castRingHom ℚ))
  let SL : Matrix (Fin d) (Fin d) L := SQ.map ιQL
  have hSL_det : SL.det ≠ 0 := by
    change (ιQL.mapMatrix SQ).det ≠ 0
    rw [← RingHom.map_det, ← map_zero ιQL]
    exact (RingHom.injective ιQL).ne hSQ_det
  have hSL_zero : ∀ i : Fin d, t ≤ i.val → ∀ j : Fin d, (SL * BL) i j = 0 := by
    intro i hi j
    have hBL_eq : BL = (B.map (Int.castRingHom ℚ)).map ιQL := by
      ext a b; simp [BL, ← hιQL_comp]
    rw [hBL_eq, ← Matrix.map_mul, Matrix.map_apply, hSQ_zero i hi j, map_zero]
  have hQ_deg : Q.natDegree ≤ d + t := by
    let SLp : Matrix (Fin d) (Fin d) (Polynomial L) := SL.map Polynomial.C
    have hSLp_det : SLp.det = C SL.det := (RingHom.map_det Polynomial.C SL).symm
    have hdet_mul : (SLp * Mpoly).det = C SL.det * Q := by
      rw [Matrix.det_mul, hSLp_det]
    have hdeg_eq : (SLp * Mpoly).det.natDegree = Q.natDegree := by
      rw [hdet_mul, Polynomial.natDegree_C_mul hSL_det]
    rw [← hdeg_eq, Matrix.det_apply]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
    have hsign_le : (Equiv.Perm.sign σ • ∏ i : Fin d, (SLp * Mpoly) (σ i) i).natDegree ≤
        (∏ i : Fin d, (SLp * Mpoly) (σ i) i).natDegree := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;>
        simp [hσ]
    refine le_trans hsign_le ?_
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    have hrow : ∀ i : Fin d, ((SLp * Mpoly) (σ i) i).natDegree ≤ if t ≤ (σ i).val then 1 else 2 := by
      intro i
      -- Compute (SLp * Mpoly) r j
      have hentry : (SLp * Mpoly) (σ i) i =
          X * C ((SL * (Matrix.scalar (Fin d) x - AL)) (σ i) i) -
            X ^ 2 * C ((SL * BL) (σ i) i) - C ((SL * BLᵀ) (σ i) i) := by
        simp only [Matrix.mul_apply, SLp, Mpoly, Matrix.map_apply, Matrix.of_apply,
          Matrix.transpose_apply, mul_sub, Finset.sum_sub_distrib, map_sum, map_mul]
        congr 1
        · congr 1
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hentry]
      split_ifs with hge
      · rw [hSL_zero (σ i) hge i, map_zero, mul_zero, sub_zero]
        exact le_trans (Polynomial.natDegree_sub_le _ _)
          (max_le (le_trans (Polynomial.natDegree_mul_le) (by simp)) (by simp))
      · refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by simp))
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
        · exact le_trans (Polynomial.natDegree_mul_le) (by simp)
        · exact le_trans (Polynomial.natDegree_mul_le) (by simp)
    calc ∑ i : Fin d, ((SLp * Mpoly) (σ i) i).natDegree
        ≤ ∑ i : Fin d, (if t ≤ (σ i).val then 1 else 2) := Finset.sum_le_sum fun i _ => hrow i
      _ = ∑ i : Fin d, (if t ≤ i.val then 1 else 2) := Equiv.sum_comp σ (fun i : Fin d => if t ≤ i.val then 1 else 2)
      _ ≤ d + t := by
        have h1 : (∑ i : Fin d, if t ≤ i.val then (1 : ℕ) else 2) =
            ∑ i : Fin d, (1 + if i.val < t then 1 else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> omega
        rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one]
        apply Nat.add_le_add_left
        calc (∑ i : Fin d, if i.val < t then (1 : ℕ) else 0)
            = (Finset.univ.filter (fun i : Fin d => i.val < t)).card := by simp
          _ ≤ (Finset.range t).card := by
              refine Finset.card_le_card_of_injOn Fin.val (fun i hi => by
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
                exact Finset.mem_range.mpr hi) (fun a _ b _ h => Fin.ext h)
          _ = t := Finset.card_range t
  -- Step 3: Q is palindromic of degree 2*d
  have hQ_deg2d : Q.natDegree ≤ 2 * d := by
    have ht_le_d : t ≤ d := by
      have h := Matrix.rank_le_height (B.map (Int.castRingHom ℚ))
      simpa [t] using h
    omega
  have hQ_eval : ∀ z : L, z ≠ 0 →
      Q.eval z = z ^ d * (Matrix.scalar (Fin d) x - AL - z • BL - z⁻¹ • BLᵀ).det := by
    intro z hz
    have hmap : Mpoly.map (Polynomial.evalRingHom z) =
        z • (Matrix.scalar (Fin d) x - AL - z • BL - z⁻¹ • BLᵀ) := by
      ext i j
      simp only [Mpoly, Matrix.map_apply, Matrix.of_apply, Polynomial.coe_evalRingHom,
        eval_sub, eval_mul, eval_pow, eval_X, eval_C, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.transpose_apply, smul_eq_mul]
      rw [mul_sub, mul_sub, mul_sub, ← mul_assoc z z⁻¹, mul_inv_cancel₀ hz, one_mul]
      ring
    calc Q.eval z = (Mpoly.map (Polynomial.evalRingHom z)).det :=
          RingHom.map_det (Polynomial.evalRingHom z) Mpoly
      _ = (z • (Matrix.scalar (Fin d) x - AL - z • BL - z⁻¹ • BLᵀ)).det := by rw [hmap]
      _ = z ^ d * (Matrix.scalar (Fin d) x - AL - z • BL - z⁻¹ • BLᵀ).det := by
          rw [Matrix.det_smul, Fintype.card_fin]
  have hQ_pal : IsPalindromicOf d Q := by
    refine palindromic_of_eval_symm hQ_deg2d fun z hz => ?_
    rw [hQ_eval z⁻¹ (inv_ne_zero hz), hQ_eval z hz]
    have htr : (Matrix.scalar (Fin d) x - AL - z⁻¹ • BL - (z⁻¹)⁻¹ • BLᵀ)ᵀ =
        Matrix.scalar (Fin d) x - AL - z • BL - z⁻¹ • BLᵀ := by
      ext i j
      have hAij : AL j i = AL i j := by
        have := congrFun (congrFun hAL_symm i) j
        simpa [Matrix.transpose_apply] using this
      have hsc : Matrix.scalar (Fin d) x j i = Matrix.scalar (Fin d) x i j := by
        by_cases hij : i = j
        · subst hij; rfl
        · simp [Matrix.scalar_apply, Matrix.diagonal_apply, hij, Ne.symm hij]
      simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, hAij, hsc]
      rw [inv_inv z]
      ring
    rw [← Matrix.det_transpose, htr, inv_pow, ← mul_assoc]
    have hpow : z ^ (2 * d) * (z ^ d)⁻¹ = z ^ d := by
      rw [show 2 * d = d + d by omega, pow_add, mul_inv_cancel_right₀ (pow_ne_zero _ hz)]
    rw [hpow]
  -- Step 4: Shift Q by d - t to get palindromic P of degree ≤ 2*t
  have ht_le_d : t ≤ d := by
    have h := Matrix.rank_le_height (B.map (Int.castRingHom ℚ))
    simpa [t] using h
  let P : Polynomial L :=
    ∑ m ∈ Finset.range (2 * t + 1), C (Q.coeff (m + (d - t))) * X ^ m
  have hP_coeff : ∀ m, P.coeff m = if m ≤ 2 * t then Q.coeff (m + (d - t)) else 0 := by
    intro m
    simp only [P, finset_sum_coeff, coeff_C_mul_X_pow]
    by_cases hm : m ≤ 2 * t
    · simp only [hm, ↓reduceIte]
      rw [Finset.sum_eq_single m]
      · simp
      · intro i _ him; simp [him.symm]
      · intro hm'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hm'
    · simp only [hm, ↓reduceIte]
      refine Finset.sum_eq_zero fun i hi => ?_
      have : m ≠ i := by rw [Finset.mem_range] at hi; omega
      simp [this]
  have hP_pal : IsPalindromicOf t P := by
    refine ⟨fun m hm => by rw [hP_coeff]; simp [Nat.not_le_of_gt hm], fun m hm => ?_⟩
    rw [hP_coeff (2 * t - m), hP_coeff m]
    have h1 : 2 * t - m ≤ 2 * t := Nat.sub_le _ _
    simp only [h1, hm, ↓reduceIte]
    have h2 : 2 * t - m + (d - t) = 2 * d - (m + (d - t)) := by omega
    rw [h2]
    exact hQ_pal.2 (m + (d - t)) (by omega)
  have hQ_eq_P : Q = X ^ (d - t) * P := by
    ext m
    rw [Polynomial.coeff_X_pow_mul']
    by_cases hm : d - t ≤ m
    · simp only [hm, ↓reduceIte, hP_coeff]
      by_cases hhi : m - (d - t) ≤ 2 * t
      · simp only [hhi, ↓reduceIte, Nat.sub_add_cancel hm]
      · simp only [hhi, ↓reduceIte]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · simp only [hm, ↓reduceIte]
      have hsym := hQ_pal.2 m (by omega)
      rw [← hsym]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  -- Step 5: Reduce P to H(z + z⁻¹) of degree ≤ t
  obtain ⟨H, hH_deg, hH_eval⟩ := palindromic_eq_eval_sum_inv t P hP_pal
  have hdet_eq_H : ∀ z : L, z ≠ 0 →
      (Matrix.scalar (Fin d) x - AL - z • BL - z⁻¹ • BLᵀ).det = H.eval (z + z⁻¹) := by
    intro z hz
    rw [← hH_eval z hz]
    have h1 := hQ_eval z hz
    rw [hQ_eq_P, eval_mul, eval_pow, eval_X] at h1
    have hzd : z ^ d ≠ 0 := pow_ne_zero _ hz
    have hpow : z ^ d = z ^ (d - t) * z ^ t := by
      rw [← pow_add, Nat.sub_add_cancel ht_le_d]
    have h2 : (Matrix.scalar (Fin d) x - AL - z • BL - z⁻¹ • BLᵀ).det =
        (z ^ d)⁻¹ * (z ^ (d - t) * P.eval z) := by
      rw [h1, inv_mul_cancel_left₀ hzd]
    rw [h2, hpow, mul_inv, ← inv_pow, ← inv_pow]
    calc z⁻¹ ^ (d - t) * z⁻¹ ^ t * (z ^ (d - t) * P.eval z)
        = (z⁻¹ ^ (d - t) * z ^ (d - t)) * (z⁻¹ ^ t * P.eval z) := by ring
      _ = 1 * (z⁻¹ ^ t * P.eval z) := by rw [← mul_pow, inv_mul_cancel₀ hz, one_pow]
      _ = z⁻¹ ^ t * P.eval z := one_mul _
  -- Step 6: Express ιRL (sequence A B k) as a sum of ≤ 3^t exponentials
  have hseq_eval : ∀ k : ℕ,
      ιRL (OMA.S_mo_485434.sequence A B k) =
        (Matrix.scalar (Fin (k + 3) × Fin d) x - circularMatrixF AL BL k).det := by
    intro k
    unfold OMA.S_mo_485434.sequence Matrix.charpoly
    rw [RingHom.map_det]
    congr 1
    ext i j
    have hite : ∀ (P : Prop) [Decidable P] (a : ℤ),
        ιZL (if P then a else 0) = if P then ιZL a else 0 := fun P _ a => by
      by_cases hP : P <;> simp [hP]
    have hiteX : ιRL (if i = j then Polynomial.X else 0) = if i = j then x else 0 := by
      by_cases hij : i = j <;> simp [hij, x]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix, Matrix.sub_apply,
      Matrix.scalar_apply, Matrix.diagonal_apply, OMA.S_mo_485434.circularMatrix, circularMatrixF,
      Matrix.of_apply, map_sub, map_add, AL, BL]
    rw [hiteX]
    change (if i = j then x else 0) -
        (ιZL (if j.1 = i.1 then A i.2 j.2 else 0) +
          ιZL (if j.1 = i.1 + 1 then B i.2 j.2 else 0) +
          ιZL (if i.1 = j.1 + 1 then B j.2 i.2 else 0)) = _
    rw [hite, hite, hite]
  by_cases hH0 : H = 0
  · refine ⟨1, fun _ => 0, Nat.one_pos, Nat.one_le_pow t 3 (by norm_num), fun k => ?_⟩
    simp only [Finset.sum_const_zero, zero_mul]
    have hL0 : ιRL (OMA.S_mo_485434.sequence A B (k + 1)) = 0 := by
      obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_isAlgClosed L (k + 1 + 3) (Nat.succ_pos _)
      rw [hseq_eval, det_circularMatrixF_eq_prod AL BL (k + 1) x hζ]
      refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (k + 1 + 3))) ?_
      rw [hdet_eq_H _ (pow_ne_zero _ (hζ.ne_zero (Nat.succ_ne_zero _))), hH0, eval_zero]
    have hK0 : ιRK (OMA.S_mo_485434.sequence A B (k + 1)) = 0 :=
      (RingHom.injective ιKL) (by rw [map_zero]; exact hL0)
    exact IsFractionRing.injective R K (by rw [map_zero]; exact hK0)
  · set t' := H.natDegree
    have ht'_le : t' ≤ t := hH_deg
    have hH_splits : H.Splits := IsAlgClosed.splits H
    obtain ⟨mroots, hH_fac⟩ := Polynomial.splits_iff_exists_multiset.mp hH_splits
    have hmroots_card : mroots.card = t' := by
      have hlc : H.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hH0
      have hdeg := congrArg Polynomial.natDegree hH_fac
      rw [Polynomial.natDegree_C_mul hlc] at hdeg
      have hmon : (mroots.map (fun y => X - C y)).prod.natDegree = mroots.card := by
        have h := Polynomial.natDegree_multiset_prod_of_monic
          (mroots.map (fun y => X - C y)) (fun p hp => by
            rcases Multiset.mem_map.mp hp with ⟨y, _, rfl⟩
            exact Polynomial.monic_X_sub_C y)
        simpa [Polynomial.natDegree_X_sub_C] using h
      rw [hmon] at hdeg
      exact hdeg.symm
    let yList : List L := mroots.toList
    have hyList_len : yList.length = t' := by
      simpa [yList] using hmroots_card
    let y : Fin t' → L := fun i => yList.get (i.cast hyList_len.symm)
    have hH_prod : H = C H.leadingCoeff * ∏ i : Fin t', (X - C (y i)) := by
      conv_lhs => rw [hH_fac]
      congr 1
      have h1 : mroots = (yList : Multiset L) := (Multiset.coe_toList mroots).symm
      rw [h1, Multiset.map_coe, Multiset.prod_coe, ← List.prod_ofFn]
      congr 1
      apply List.ext_getElem
      · simp [hyList_len]
      · intro i hi1 hi2
        simp [y, List.get_eq_getElem]
    have hα_ex : ∀ i : Fin t', ∃ α : L, α ≠ 0 ∧ α + α⁻¹ = y i := by
      intro i
      let q : Polynomial L := X ^ 2 - C (y i) * X + 1
      have hq_deg : q.degree ≠ 0 := by
        have hnd : q.natDegree = 2 := by
          have : q = X ^ 2 + (-C (y i) * X + 1) := by ring
          rw [this]
          compute_degree!
        have hq_ne : q ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hnd; omega
        rw [Polynomial.degree_eq_natDegree hq_ne, hnd]
        decide
      obtain ⟨α, hα⟩ := IsAlgClosed.exists_root q hq_deg
      have hα_eq : α ^ 2 - y i * α + 1 = 0 := by simpa [q] using hα
      have hα_ne : α ≠ 0 := by
        intro h0; rw [h0] at hα_eq; norm_num at hα_eq
      refine ⟨α, hα_ne, ?_⟩
      apply mul_right_cancel₀ hα_ne
      rw [add_mul, inv_mul_cancel₀ hα_ne]
      linear_combination hα_eq
    choose α hα_ne hα_sum using hα_ex
    let c0 : L := H.leadingCoeff
    let w : (Fin t' → Fin 3) → L := fun f =>
      ∏ i : Fin t', if f i = 0 then (1 : L) else if f i = 1 then 1 else -2
    let lam : (Fin t' → Fin 3) → L := fun f =>
      ((-1 : L) ^ t' * c0) *
        ∏ i : Fin t', if f i = 0 then α i else if f i = 1 then (α i)⁻¹ else 1
    have hs_exp : ∀ k : ℕ,
        ιRL (OMA.S_mo_485434.sequence A B k) =
          ∑ f : Fin t' → Fin 3, (w f * (lam f) ^ 3) * (lam f) ^ k := by
      intro k
      set n := k + 3
      have hn : 0 < n := Nat.succ_pos _
      obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_isAlgClosed L n hn
      rw [hseq_eval k, det_circularMatrixF_eq_prod AL BL k x hζ]
      have hstep1 : (∏ c : Fin n,
          (Matrix.scalar (Fin d) x - AL - ζ ^ c.val • BL - (ζ ^ c.val)⁻¹ • BLᵀ).det) =
          ∏ c : Fin n, H.eval (ζ ^ c.val + (ζ ^ c.val)⁻¹) :=
        Finset.prod_congr rfl fun c _ => hdet_eq_H _ (pow_ne_zero _ (hζ.ne_zero hn.ne'))
      rw [hstep1]
      have hH_factor_eval : ∀ z : L, z ≠ 0 →
          H.eval (z + z⁻¹) = c0 * ∏ i : Fin t', (z⁻¹ * (z - α i) * (z - (α i)⁻¹)) := by
        intro z hz
        rw [hH_prod]
        simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X, c0]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← hα_sum i]
        have h1 : z⁻¹ * (z - α i) * (z - (α i)⁻¹) =
            z⁻¹ * z * z - z⁻¹ * z * (α i)⁻¹ - z⁻¹ * z * α i + z⁻¹ * (α i * (α i)⁻¹) := by ring
        rw [h1, inv_mul_cancel₀ hz, mul_inv_cancel₀ (hα_ne i)]
        ring
      have hstep2 : (∏ c : Fin n, H.eval (ζ ^ c.val + (ζ ^ c.val)⁻¹)) =
          c0 ^ n * ∏ i : Fin t',
            ((∏ c : Fin n, (ζ ^ c.val)⁻¹) *
              (∏ c : Fin n, (ζ ^ c.val - α i)) *
              (∏ c : Fin n, (ζ ^ c.val - (α i)⁻¹))) := by
        calc (∏ c : Fin n, H.eval (ζ ^ c.val + (ζ ^ c.val)⁻¹))
            = ∏ c : Fin n, (c0 * ∏ i : Fin t', ((ζ ^ c.val)⁻¹ * (ζ ^ c.val - α i) * (ζ ^ c.val - (α i)⁻¹))) :=
              Finset.prod_congr rfl fun c _ => hH_factor_eval _ (pow_ne_zero _ (hζ.ne_zero hn.ne'))
          _ = c0 ^ n * ∏ c : Fin n, ∏ i : Fin t', ((ζ ^ c.val)⁻¹ * (ζ ^ c.val - α i) * (ζ ^ c.val - (α i)⁻¹)) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ = c0 ^ n * ∏ i : Fin t', ∏ c : Fin n, ((ζ ^ c.val)⁻¹ * (ζ ^ c.val - α i) * (ζ ^ c.val - (α i)⁻¹)) := by
              rw [Finset.prod_comm]
          _ = _ := by
              congr 1
              refine Finset.prod_congr rfl fun i _ => ?_
              simp only [Finset.prod_mul_distrib]
      rw [hstep2]
      have hstep3 : ∀ i : Fin t',
          (∏ c : Fin n, (ζ ^ c.val)⁻¹) *
            (∏ c : Fin n, (ζ ^ c.val - α i)) *
            (∏ c : Fin n, (ζ ^ c.val - (α i)⁻¹)) =
          (-1 : L) ^ n * ((α i) ^ n + ((α i)⁻¹) ^ n + (-2 : L) * 1 ^ n) := by
        intro i
        rw [prod_zeta_inv hζ hn, prod_zeta_sub hζ hn (α i), prod_zeta_sub hζ hn (α i)⁻¹]
        have hsq : ((-1 : L) ^ n) * ((-1 : L) ^ n) = 1 := by
          rw [← mul_pow]; norm_num
        have hinv : (α i) ^ n * ((α i)⁻¹) ^ n = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ (hα_ne i), one_pow]
        calc -(-1) ^ n * ((-1) ^ n * ((α i) ^ n - 1)) * ((-1) ^ n * (((α i)⁻¹) ^ n - 1))
            = -(-1) ^ n * (((-1) ^ n * (-1) ^ n) * (((α i) ^ n - 1) * (((α i)⁻¹) ^ n - 1))) := by ring
          _ = -(-1) ^ n * (1 * ((α i) ^ n * ((α i)⁻¹) ^ n - (α i) ^ n - ((α i)⁻¹) ^ n + 1)) := by
              rw [hsq]; ring
          _ = (-1) ^ n * ((α i) ^ n + ((α i)⁻¹) ^ n + (-2 : L) * 1 ^ n) := by
              rw [hinv]; ring
      have hstep4 : c0 ^ n * ∏ i : Fin t',
            ((∏ c : Fin n, (ζ ^ c.val)⁻¹) *
              (∏ c : Fin n, (ζ ^ c.val - α i)) *
              (∏ c : Fin n, (ζ ^ c.val - (α i)⁻¹))) =
          ((-1 : L) ^ t' * c0) ^ n *
            ∏ i : Fin t', ∑ j : Fin 3,
              (if j = 0 then (1 : L) else if j = 1 then 1 else -2) *
                (if j = 0 then α i else if j = 1 then (α i)⁻¹ else 1) ^ n := by
        have hsub : ∏ i : Fin t',
            ((∏ c : Fin n, (ζ ^ c.val)⁻¹) *
              (∏ c : Fin n, (ζ ^ c.val - α i)) *
              (∏ c : Fin n, (ζ ^ c.val - (α i)⁻¹))) =
            ((-1 : L) ^ t') ^ n * ∏ i : Fin t', ((α i) ^ n + ((α i)⁻¹) ^ n + (-2 : L) * 1 ^ n) := by
          simp_rw [hstep3]
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← pow_mul, mul_comm n t', pow_mul]
        rw [hsub, mul_pow, ← mul_assoc, mul_comm (c0 ^ n)]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Fin.sum_univ_three]
        simp
      rw [hstep4, Fintype.prod_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib]
      simp only [w, lam, n, mul_pow, Finset.prod_pow]
      rw [pow_add, pow_add, pow_add]
      ring
    -- Apply exponential sum recurrence -> descent L → K → R
    obtain ⟨cL, hcL⟩ := recurrence_of_exp_sum (fun f => w f * (lam f) ^ 3) lam
      (fun k => ιRL (OMA.S_mo_485434.sequence A B k)) hs_exp
    have hcard : Fintype.card (Fin t' → Fin 3) = 3 ^ t' := by simp
    let cL' : Fin (3 ^ t') → L := fun i => cL (i.cast hcard.symm)
    have hcL' : ∀ k : ℕ,
        algebraMap K L (ιRK (OMA.S_mo_485434.sequence A B (k + 3 ^ t'))) =
          ∑ i : Fin (3 ^ t'), cL' i * algebraMap K L (ιRK (OMA.S_mo_485434.sequence A B (k + i.val))) := by
      intro k
      have h := hcL k
      conv_lhs => rw [← hcard]
      change ιRL (OMA.S_mo_485434.sequence A B (k + Fintype.card (Fin t' → Fin 3))) = _
      rw [h]
      symm
      exact Equiv.sum_comp (finCongr hcard.symm) (fun i => cL i * ιRL (OMA.S_mo_485434.sequence A B (k + i.val)))
    obtain ⟨cK, hcK⟩ := recurrence_descent_field (s := fun k => ιRK (OMA.S_mo_485434.sequence A B k)) hcL'
    have hm_pos : 0 < 3 ^ t' := Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num))
    obtain ⟨cR, hcR⟩ := fatou_recurrence_descent hm_pos (OMA.S_mo_485434.sequence A B) cK hcK
    exact ⟨3 ^ t', cR, hm_pos, Nat.pow_le_pow_right (by norm_num) ht'_le, hcR⟩

end OMA.S_mo_485434_Proof

theorem OMA.solution : type_of% @OMA.S_mo_485434.main :=
  OMA.S_mo_485434_Proof.main_proof
