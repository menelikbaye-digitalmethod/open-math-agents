import OMAStatements.S_mo_418328
import Mathlib

open Finset
open scoped BigOperators

namespace OMA.P_mo_418328

open OMA.S_mo_418328

/-! ### 1. Compound matrix multiplicativity (Cauchy–Binet) -/

/-- Canonical factorization of an injective map `f : Fin k → Fin n` into its image `KSubset`
and a permutation of `Fin k`. -/
def injFunInv (n k : ℕ) : KSubset n k × Equiv.Perm (Fin k) →
    {f : Fin k → Fin n // Function.Injective f} :=
  fun p => ⟨fun i => p.1.1.orderEmbOfFin p.1.2 (p.2 i),
    (p.1.1.orderEmbOfFin p.1.2).injective.comp p.2.injective⟩

lemma injFunInv_bijective (n k : ℕ) : Function.Bijective (injFunInv n k) := by
  classical
  constructor
  · rintro ⟨u1, τ1⟩ ⟨u2, τ2⟩ h
    have hfun : ∀ i : Fin k, u1.1.orderEmbOfFin u1.2 (τ1 i) = u2.1.orderEmbOfFin u2.2 (τ2 i) :=
      fun i => congrFun (congrArg Subtype.val h) i
    have hu_set : u1.1 = u2.1 := by
      ext x
      constructor
      · intro hx
        have hmem : x ∈ Set.range (u1.1.orderEmbOfFin u1.2) := by
          rw [Finset.range_orderEmbOfFin]; exact hx
        rcases hmem with ⟨j, rfl⟩
        have := hfun (τ1.symm j)
        simp only [Equiv.apply_symm_apply] at this
        rw [this]
        exact Finset.orderEmbOfFin_mem u2.1 u2.2 _
      · intro hx
        have hmem : x ∈ Set.range (u2.1.orderEmbOfFin u2.2) := by
          rw [Finset.range_orderEmbOfFin]; exact hx
        rcases hmem with ⟨j, rfl⟩
        have := (hfun (τ2.symm j)).symm
        simp only [Equiv.apply_symm_apply] at this
        rw [this]
        exact Finset.orderEmbOfFin_mem u1.1 u1.2 _
    have hu : u1 = u2 := Subtype.ext hu_set
    subst hu
    have hτ : τ1 = τ2 := Equiv.ext fun i => (u1.1.orderEmbOfFin u1.2).injective (hfun i)
    rw [hτ]
  · intro f
    let s : Finset (Fin n) := Finset.univ.image f.1
    have hs : s.card = k := by
      rw [Finset.card_image_of_injective _ f.2, Finset.card_fin]
    let e := s.orderEmbOfFin hs
    have hrange : ∀ i : Fin k, ∃ j : Fin k, e j = f.1 i := fun i => by
      have hmem : f.1 i ∈ (s : Set (Fin n)) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem f.1 (Finset.mem_univ i))
      rw [← Finset.range_orderEmbOfFin s hs] at hmem
      exact hmem
    let g : Fin k → Fin k := fun i => Classical.choose (hrange i)
    have hg_spec : ∀ i, e (g i) = f.1 i := fun i => Classical.choose_spec (hrange i)
    have hg_inj : Function.Injective g := fun a b hab => by
      have h1 : f.1 a = f.1 b := by rw [← hg_spec a, ← hg_spec b, hab]
      exact f.2 h1
    refine ⟨(⟨s, hs⟩, Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)), ?_⟩
    apply Subtype.ext
    funext i
    exact hg_spec i

noncomputable def injFunEquiv (n k : ℕ) :
    {f : Fin k → Fin n // Function.Injective f} ≃ KSubset n k × Equiv.Perm (Fin k) :=
  (Equiv.ofBijective (injFunInv n k) (injFunInv_bijective n k)).symm

lemma compound_one {R : Type*} [CommRing R] {n k : ℕ} :
    compound (k := k) (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext s t
  simp only [compound, Matrix.of_apply, Matrix.one_apply]
  split_ifs with hst
  · subst hst
    have hsub : (1 : Matrix (Fin n) (Fin n) R).submatrix
        (s.1.orderEmbOfFin s.2) (s.1.orderEmbOfFin s.2) = 1 := by
      ext i j
      simp [Matrix.submatrix_apply, Matrix.one_apply, (s.1.orderEmbOfFin s.2).injective.eq_iff]
    rw [hsub, Matrix.det_one]
  · have hne : s.1 ≠ t.1 := fun h => hst (Subtype.ext h)
    have hnsub : ¬ s.1 ⊆ t.1 := fun hsub =>
      hne (Finset.eq_of_subset_of_card_le hsub (by rw [s.2, t.2]))
    rw [Finset.not_subset] at hnsub
    obtain ⟨x, hxs, hxt⟩ := hnsub
    have hxrange : x ∈ Set.range (s.1.orderEmbOfFin s.2) := by
      rw [Finset.range_orderEmbOfFin]; exact hxs
    obtain ⟨i, hi⟩ := hxrange
    refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
    simp only [Matrix.submatrix_apply, Matrix.one_apply, hi]
    have hne_xj : x ≠ t.1.orderEmbOfFin t.2 j := fun h =>
      hxt (h ▸ Finset.orderEmbOfFin_mem t.1 t.2 j)
    rw [if_neg hne_xj]

lemma compound_mul {R : Type*} [CommRing R] {n k : ℕ}
    (M N : Matrix (Fin n) (Fin n) R) :
    compound (k := k) (M * N) = compound (k := k) M * compound (k := k) N := by
  classical
  ext s t
  let es := s.1.orderEmbOfFin s.2
  let et := t.1.orderEmbOfFin t.2
  simp only [compound, Matrix.of_apply, Matrix.mul_apply]
  change ((M * N).submatrix es et).det =
    ∑ u : KSubset n k, (M.submatrix es (u.1.orderEmbOfFin u.2)).det *
      (N.submatrix (u.1.orderEmbOfFin u.2) et).det
  have h1 : ((M * N).submatrix es et).det =
      ∑ f : Fin k → Fin n, (M.submatrix es f).det * ∏ i : Fin k, N (f i) (et i) := by
    rw [Matrix.det_apply]
    have hstep : ∀ σ : Equiv.Perm (Fin k),
        Equiv.Perm.sign σ • ∏ i : Fin k, ((M * N).submatrix es et) (σ i) i =
        ∑ f : Fin k → Fin n,
          (Equiv.Perm.sign σ • ∏ i : Fin k, M (es (σ i)) (f i)) *
            ∏ i : Fin k, N (f i) (et i) := by
      intro σ
      have hprod : ∏ i : Fin k, ((M * N).submatrix es et) (σ i) i =
          ∑ f : Fin k → Fin n, (∏ i : Fin k, M (es (σ i)) (f i)) *
            ∏ i : Fin k, N (f i) (et i) := by
        simp only [Matrix.submatrix_apply, Matrix.mul_apply]
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.prod_mul_distrib]
      rw [hprod, Finset.smul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [smul_mul_assoc]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.sum_mul, Matrix.det_apply]
    rfl
  rw [h1]
  have hzero : ∀ f : Fin k → Fin n, ¬ Function.Injective f →
      (M.submatrix es f).det * ∏ i : Fin k, N (f i) (et i) = 0 := by
    intro f hni
    unfold Function.Injective at hni
    push Not at hni
    obtain ⟨a, b, hab, hne⟩ := hni
    have hdet0 : (M.submatrix es f).det = 0 :=
      Matrix.det_zero_of_column_eq hne fun r => by simp [Matrix.submatrix_apply, hab]
    rw [hdet0, zero_mul]
  have hfilter : (∑ f : Fin k → Fin n, (M.submatrix es f).det * ∏ i : Fin k, N (f i) (et i)) =
      ∑ f : {f : Fin k → Fin n // Function.Injective f},
        (M.submatrix es f.1).det * ∏ i : Fin k, N (f.1 i) (et i) := by
    rw [← Finset.sum_subset
      (s₁ := Finset.univ.filter (fun f : Fin k → Fin n => Function.Injective f))
      (Finset.subset_univ _)]
    · symm
      refine Finset.sum_nbij Subtype.val ?_ ?_ ?_ ?_
      · intro f _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.2⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro f hf; exact ⟨⟨f, (Finset.mem_filter.mp hf).2⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    · intro f _ hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      exact hzero f hf
  rw [hfilter]
  rw [← Equiv.sum_comp (injFunEquiv n k).symm]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hterm : ∀ τ : Equiv.Perm (Fin k),
      (M.submatrix es ((injFunEquiv n k).symm (u, τ)).1).det *
        ∏ i : Fin k, N (((injFunEquiv n k).symm (u, τ)).1 i) (et i) =
      (M.submatrix es (u.1.orderEmbOfFin u.2)).det *
        (Equiv.Perm.sign τ • ∏ i : Fin k, N (u.1.orderEmbOfFin u.2 (τ i)) (et i)) := by
    intro τ
    have hsub : M.submatrix es ((injFunEquiv n k).symm (u, τ)).1 =
        (M.submatrix es (u.1.orderEmbOfFin u.2)).submatrix id τ := by
      ext i j; rfl
    rw [hsub, Matrix.det_permute']
    change (((τ.sign : ℤ) : R) * (M.submatrix es (u.1.orderEmbOfFin u.2)).det) *
        ∏ i : Fin k, N (u.1.orderEmbOfFin u.2 (τ i)) (et i) =
      (M.submatrix es (u.1.orderEmbOfFin u.2)).det *
        (Equiv.Perm.sign τ • ∏ i : Fin k, N (u.1.orderEmbOfFin u.2 (τ i)) (et i))
    rw [Units.smul_def, zsmul_eq_mul]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  rw [Matrix.det_apply]
  rfl

lemma compound_list_prod {R : Type*} [CommRing R] {n k : ℕ}
    (L : List (Matrix (Fin n) (Fin n) R)) :
    compound (k := k) L.prod = (L.map (compound (k := k))).prod := by
  induction L with
  | nil => simp [compound_one]
  | cons M L ih => simp [compound_mul, ih]

/-! ### 2. Factorization `(1 - A)⁻¹ = (List.ofFn (rowFactor A)).prod` -/

def rowMat {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (i : Fin n) : Matrix (Fin n) (Fin n) R :=
  Matrix.of (fun u v => if u = i then A u v else 0)

lemma rowFactor_eq {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    rowFactor A i = 1 + rowMat A i := rfl

lemma rowMat_mul_eq_zero {R : Type*} [CommRing R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : ∀ i j, j ≤ i → A i j = 0)
    {i j : Fin n} (hji : j ≤ i) :
    rowMat A i * rowMat A j = 0 := by
  ext u w
  simp only [Matrix.mul_apply, rowMat, Matrix.of_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun v _ => ?_
  by_cases hui : u = i
  · by_cases hvj : v = j
    · subst hui; subst hvj; simp [hA u v hji]
    · simp [hvj]
  · simp [hui]

lemma one_sub_mul_one_add_rowMat {R : Type*} [CommRing R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : ∀ i j, j ≤ i → A i j = 0) (i : Fin n) :
    (1 - rowMat A i) * (1 + rowMat A i) = 1 := by
  have hsq : rowMat A i * rowMat A i = 0 := rowMat_mul_eq_zero hA le_rfl
  calc (1 - rowMat A i) * (1 + rowMat A i)
      = 1 + rowMat A i - rowMat A i - rowMat A i * rowMat A i := by noncomm_ring
    _ = 1 := by rw [hsq]; simp

lemma rev_prod_mul_prod_eq_one {M : Type*} [Monoid M] :
    ∀ {l1 l2 : List M}, l1.length = l2.length →
      (∀ i (h1 : i < l1.length) (h2 : i < l2.length), l1[i]'h1 * l2[i]'h2 = 1) →
      l1.reverse.prod * l2.prod = 1
  | [], [], _, _ => by simp
  | a :: l1, b :: l2, hlen, hmul => by
    simp only [List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil, mul_one]
    have hab : a * b = 1 := hmul 0 (by simp) (by simp)
    have hrec : l1.reverse.prod * l2.prod = 1 :=
      rev_prod_mul_prod_eq_one (by simpa using hlen) fun i h1 h2 =>
        hmul (i + 1) (by simpa using Nat.succ_lt_succ h1) (by simpa using Nat.succ_lt_succ h2)
    calc l1.reverse.prod * a * (b * l2.prod)
        = l1.reverse.prod * (a * b) * l2.prod := by simp [mul_assoc]
      _ = l1.reverse.prod * l2.prod := by rw [hab, mul_one]
      _ = 1 := hrec

lemma rev_prod_one_sub_rowMat {R : Type*} [CommRing R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : ∀ i j, j ≤ i → A i j = 0) :
    ∀ (m : ℕ) (hm : m ≤ n),
      (List.ofFn (fun i : Fin m => 1 - rowMat A (i.castLE hm))).reverse.prod =
      1 - ∑ i : Fin m, rowMat A (i.castLE hm)
  | 0, _ => by simp
  | m + 1, hm => by
    rw [List.ofFn_succ', List.concat_eq_append]
    have hrev : (List.ofFn (fun i : Fin m => 1 - rowMat A ((i.castSucc).castLE hm)) ++
        [1 - rowMat A ((Fin.last m).castLE hm)]).reverse.prod =
        (1 - rowMat A ((Fin.last m).castLE hm)) *
        (List.ofFn (fun i : Fin m => 1 - rowMat A (i.castLE (Nat.le_of_succ_le hm)))).reverse.prod := by
      simp [List.reverse_append]
    rw [hrev, rev_prod_one_sub_rowMat hA m (Nat.le_of_succ_le hm)]
    rw [Fin.sum_univ_castSucc]
    have hkill : rowMat A ((Fin.last m).castLE hm) *
        ∑ i : Fin m, rowMat A (i.castLE (Nat.le_of_succ_le hm)) = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      exact rowMat_mul_eq_zero hA (by change i.val ≤ m; omega)
    calc (1 - rowMat A ((Fin.last m).castLE hm)) *
            (1 - ∑ i : Fin m, rowMat A (i.castLE (Nat.le_of_succ_le hm)))
        = 1 - ∑ i : Fin m, rowMat A (i.castLE (Nat.le_of_succ_le hm)) -
          rowMat A ((Fin.last m).castLE hm) +
          rowMat A ((Fin.last m).castLE hm) *
            ∑ i : Fin m, rowMat A (i.castLE (Nat.le_of_succ_le hm)) := by noncomm_ring
      _ = 1 - (∑ i : Fin m, rowMat A (i.castLE (Nat.le_of_succ_le hm)) +
          rowMat A ((Fin.last m).castLE hm)) := by rw [hkill]; abel

lemma one_sub_inv_eq_prod_rowFactor {R : Type*} [CommRing R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : ∀ i j, j ≤ i → A i j = 0) :
    (1 - A)⁻¹ = (List.ofFn (fun i => rowFactor A i)).prod := by
  have hsumA : ∑ i : Fin n, rowMat A i = A := by
    ext u v
    simp [Matrix.sum_apply, rowMat]
  have hleft : (List.ofFn (fun i : Fin n => 1 - rowMat A i)).reverse.prod = 1 - A := by
    have h := rev_prod_one_sub_rowMat hA n le_rfl
    simpa [hsumA] using h
  have hmul : (1 - A) * (List.ofFn (fun i => rowFactor A i)).prod = 1 := by
    rw [← hleft]
    refine rev_prod_mul_prod_eq_one (by simp) fun idx h1 h2 => ?_
    simp only [List.length_ofFn] at h1
    simp only [List.getElem_ofFn, rowFactor_eq]
    exact one_sub_mul_one_add_rowMat hA ⟨idx, h1⟩
  exact Matrix.inv_eq_right_inv hmul

lemma compound_inv_eq_factors {R : Type*} [CommRing R] {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : ∀ i j, j ≤ i → A i j = 0) :
    compound (k := k) ((1 - A)⁻¹) =
      (List.ofFn (fun i => compound (k := k) (rowFactor A i))).prod := by
  rw [one_sub_inv_eq_prod_rowFactor hA, compound_list_prod, List.map_ofFn]
  rfl

/-! ### 3. Explicit entries of `compound (rowFactor A i₀)` -/

/-- Given `t : KSubset n k`, `i₀ ∉ t.1`, and `v ∈ t.1`, the `k`-subset obtained by replacing `v`
with `i₀`. -/
def replaceSubset {n k : ℕ} (t : KSubset n k) (i₀ v : Fin n) (hi : i₀ ∉ t.1) (hv : v ∈ t.1) :
    KSubset n k :=
  ⟨insert i₀ (t.1.erase v), by
    have hi' : i₀ ∉ t.1.erase v := fun h => hi (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem hi', Finset.card_erase_of_mem hv, t.2]
    have hpos : 0 < t.1.card := Finset.card_pos.mpr ⟨v, hv⟩
    omega⟩

lemma replacePerm_exists {n k : ℕ} (t : KSubset n k) (i₀ v : Fin n)
    (hi : i₀ ∉ t.1) (hv : v ∈ t.1) (a : Fin k) :
    ∃ b : Fin k, t.1.orderEmbOfFin t.2 b =
      if (replaceSubset t i₀ v hi hv).1.orderEmbOfFin (replaceSubset t i₀ v hi hv).2 a = i₀
      then v
      else (replaceSubset t i₀ v hi hv).1.orderEmbOfFin (replaceSubset t i₀ v hi hv).2 a := by
  let u := replaceSubset t i₀ v hi hv
  have hmem : (if u.1.orderEmbOfFin u.2 a = i₀ then v else u.1.orderEmbOfFin u.2 a) ∈ t.1 := by
    have ha : u.1.orderEmbOfFin u.2 a ∈ insert i₀ (t.1.erase v) := Finset.orderEmbOfFin_mem u.1 u.2 a
    by_cases h : u.1.orderEmbOfFin u.2 a = i₀
    · simp only [h, ↓reduceIte]; exact hv
    · simp only [h, ↓reduceIte]
      rcases Finset.mem_insert.mp ha with heq | ha'
      · exact absurd heq h
      · exact Finset.mem_of_mem_erase ha'
  have h : (if u.1.orderEmbOfFin u.2 a = i₀ then v else u.1.orderEmbOfFin u.2 a) ∈
      (t.1 : Set (Fin n)) := Finset.mem_coe.mpr hmem
  rw [← Finset.range_orderEmbOfFin t.1 t.2] at h
  exact h

noncomputable def replacePermFun {n k : ℕ} (t : KSubset n k) (i₀ v : Fin n)
    (hi : i₀ ∉ t.1) (hv : v ∈ t.1) (a : Fin k) : Fin k :=
  Classical.choose (replacePerm_exists t i₀ v hi hv a)

lemma replacePermFun_injective {n k : ℕ} (t : KSubset n k) (i₀ v : Fin n)
    (hi : i₀ ∉ t.1) (hv : v ∈ t.1) :
    Function.Injective (replacePermFun t i₀ v hi hv) := by
  intro a b hab
  let u := replaceSubset t i₀ v hi hv
  let eu := u.1.orderEmbOfFin u.2
  have ha_spec := Classical.choose_spec (replacePerm_exists t i₀ v hi hv a)
  have hb_spec := Classical.choose_spec (replacePerm_exists t i₀ v hi hv b)
  change t.1.orderEmbOfFin t.2 (replacePermFun t i₀ v hi hv a) = _ at ha_spec
  change t.1.orderEmbOfFin t.2 (replacePermFun t i₀ v hi hv b) = _ at hb_spec
  have h1 : (if eu a = i₀ then v else eu a) = (if eu b = i₀ then v else eu b) := by
    rw [← ha_spec, ← hb_spec, hab]
  have hphi_eq : eu a = eu b := by
    by_cases ha : eu a = i₀ <;> by_cases hb : eu b = i₀
    · exact ha.trans hb.symm
    · exfalso
      simp only [ha, hb, ↓reduceIte] at h1
      have hmb : eu b ∈ insert i₀ (t.1.erase v) := Finset.orderEmbOfFin_mem u.1 u.2 b
      rcases Finset.mem_insert.mp hmb with heq | hmb'
      · exact hb heq
      · exact (Finset.mem_erase.mp hmb').1 h1.symm
    · exfalso
      simp only [ha, hb, ↓reduceIte] at h1
      have hma : eu a ∈ insert i₀ (t.1.erase v) := Finset.orderEmbOfFin_mem u.1 u.2 a
      rcases Finset.mem_insert.mp hma with heq | hma'
      · exact ha heq
      · exact (Finset.mem_erase.mp hma').1 h1
    · simpa only [ha, hb, ↓reduceIte] using h1
  exact eu.injective hphi_eq

/-- The unique permutation `τ : Equiv.Perm (Fin k)` mapping `u = replaceSubset t i₀ v` to `t`
by sending `i₀ ↦ v` and fixing all other elements of `Fin n`. -/
noncomputable def replacePerm {n k : ℕ} (t : KSubset n k) (i₀ v : Fin n)
    (hi : i₀ ∉ t.1) (hv : v ∈ t.1) : Equiv.Perm (Fin k) :=
  Equiv.ofBijective (replacePermFun t i₀ v hi hv)
    (Finite.injective_iff_bijective.mp (replacePermFun_injective t i₀ v hi hv))

lemma replacePerm_spec {n k : ℕ} (t : KSubset n k) (i₀ v : Fin n)
    (hi : i₀ ∉ t.1) (hv : v ∈ t.1) (a : Fin k) :
    t.1.orderEmbOfFin t.2 (replacePerm t i₀ v hi hv a) =
      if (replaceSubset t i₀ v hi hv).1.orderEmbOfFin (replaceSubset t i₀ v hi hv).2 a = i₀
      then v
      else (replaceSubset t i₀ v hi hv).1.orderEmbOfFin (replaceSubset t i₀ v hi hv).2 a :=
  Classical.choose_spec (replacePerm_exists t i₀ v hi hv a)

lemma compound_rowFactor_diag {R : Type*} [CommRing R] {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : ∀ i j, j ≤ i → A i j = 0)
    (i₀ : Fin n) (t : KSubset n k) :
    compound (k := k) (rowFactor A i₀) t t = 1 := by
  classical
  let et := t.1.orderEmbOfFin t.2
  simp only [compound, Matrix.of_apply]
  change ((rowFactor A i₀).submatrix et et).det = 1
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin k))]
  · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, id_eq]
    refine Finset.prod_eq_one fun a _ => ?_
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, rowFactor, Matrix.add_apply,
      Matrix.one_apply_eq, Matrix.of_apply]
    split_ifs with h
    · rw [hA _ _ le_rfl, add_zero]
    · rw [add_zero]
  · intro σ _ hσ1
    have hne : ∃ a : Fin k, σ a ≠ a ∧ et a ≠ i₀ := by
      by_contra hall
      push Not at hall
      apply hσ1
      refine Equiv.ext fun a => ?_
      change σ a = a
      by_cases ha : et a = i₀
      · by_contra hneq
        have hfix : σ (σ a) = σ a := by
          by_contra h2
          have := hall (σ a) h2
          exact hneq (et.injective (this.trans ha.symm))
        exact hneq (σ.injective hfix)
      · by_contra hneq; exact ha (hall a hneq)
    obtain ⟨a, hσa, hai⟩ := hne
    have hzero : ((rowFactor A i₀).submatrix et et).transpose (σ a) a = 0 := by
      simp only [Matrix.transpose_apply, Matrix.submatrix_apply, rowFactor, Matrix.add_apply,
        Matrix.one_apply, Matrix.of_apply, if_neg hai, add_zero]
      exact if_neg (fun h => hσa (et.injective h).symm)
    rw [Finset.prod_eq_zero (f := fun i => ((rowFactor A i₀).submatrix et et).transpose (σ i) i)
      (Finset.mem_univ a) hzero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma compound_rowFactor_replace {R : Type*} [CommRing R] {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) R}
    (i₀ v : Fin n) (t : KSubset n k) (hi : i₀ ∉ t.1) (hv : v ∈ t.1) :
    compound (k := k) (rowFactor A i₀) (replaceSubset t i₀ v hi hv) t =
      (((replacePerm t i₀ v hi hv).sign : ℤ) : R) * A i₀ v := by
  classical
  let u := replaceSubset t i₀ v hi hv
  let eu := u.1.orderEmbOfFin u.2
  let et := t.1.orderEmbOfFin t.2
  let τ := replacePerm t i₀ v hi hv
  have hvi : i₀ ≠ v := fun h => hi (h ▸ hv)
  have hi_mem_u : i₀ ∈ u.1 := Finset.mem_insert_self i₀ _
  have hrange_i : i₀ ∈ Set.range eu := by rw [Finset.range_orderEmbOfFin]; exact hi_mem_u
  obtain ⟨a₀, ha₀⟩ := hrange_i
  simp only [compound, Matrix.of_apply]
  change ((rowFactor A i₀).submatrix eu et).det = ((τ.sign : ℤ) : R) * A i₀ v
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rw [Finset.sum_eq_single τ]
  · congr 1
    rw [Finset.prod_eq_single a₀]
    · have hspec := replacePerm_spec t i₀ v hi hv a₀
      change et (τ a₀) = if eu a₀ = i₀ then v else eu a₀ at hspec
      rw [ha₀, if_pos rfl] at hspec
      simp only [Matrix.transpose_apply, Matrix.submatrix_apply, ha₀, hspec, rowFactor,
        Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, ↓reduceIte, if_neg hvi, zero_add]
    · intro a _ hne
      have hai : eu a ≠ i₀ := fun h => hne (eu.injective (h.trans ha₀.symm))
      have hspec := replacePerm_spec t i₀ v hi hv a
      change et (τ a) = if eu a = i₀ then v else eu a at hspec
      rw [if_neg hai] at hspec
      simp only [Matrix.transpose_apply, Matrix.submatrix_apply, hspec, rowFactor,
        Matrix.add_apply, Matrix.one_apply_eq, Matrix.of_apply, if_neg hai, add_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro σ _ hστ
    have hbad : ∃ a : Fin k, eu a ≠ i₀ ∧ eu a ≠ et (σ a) := by
      by_contra hall
      push Not at hall
      apply hστ
      refine Equiv.ext fun a => ?_
      by_cases ha : a = a₀
      · rw [ha]
        by_contra hneq
        have hmem_other : ∃ b : Fin k, b ≠ a₀ ∧ τ b = σ a₀ := by
          refine ⟨τ.symm (σ a₀), ?_, by simp⟩
          intro heq
          apply hneq
          have := congrArg τ heq
          simpa using this
        obtain ⟨b, hba, htb⟩ := hmem_other
        have hbi : eu b ≠ i₀ := fun h => hba (eu.injective (h.trans ha₀.symm))
        have hσb : eu b = et (σ b) := hall b hbi
        have hτb : et (τ b) = eu b := by
          have := replacePerm_spec t i₀ v hi hv b
          change et (τ b) = if eu b = i₀ then v else eu b at this
          rwa [if_neg hbi] at this
        have : σ b = σ a₀ := et.injective (hσb.symm.trans (hτb.symm.trans (congrArg et htb)))
        exact hba (σ.injective this)
      · have hai : eu a ≠ i₀ := fun h => ha (eu.injective (h.trans ha₀.symm))
        have hσa : eu a = et (σ a) := hall a hai
        have hτa : et (τ a) = eu a := by
          have := replacePerm_spec t i₀ v hi hv a
          change et (τ a) = if eu a = i₀ then v else eu a at this
          rwa [if_neg hai] at this
        exact et.injective (hσa.symm.trans hτa.symm)
    obtain ⟨a, hai, hne⟩ := hbad
    have hzero : ((rowFactor A i₀).submatrix eu et).transpose (σ a) a = 0 := by
      simp [Matrix.transpose_apply, Matrix.submatrix_apply, rowFactor, hai, hne]
    rw [Finset.prod_eq_zero (f := fun i => ((rowFactor A i₀).submatrix eu et).transpose (σ i) i)
      (Finset.mem_univ a) hzero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma compound_rowFactor_eq_zero_of_ne {R : Type*} [CommRing R] {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (i₀ : Fin n) {u t : KSubset n k}
    (hne : u ≠ t) (hnot : ¬ (i₀ ∈ u.1 ∧ u.1.erase i₀ ⊆ t.1)) :
    compound (k := k) (rowFactor A i₀) u t = 0 := by
  classical
  let eu := u.1.orderEmbOfFin u.2
  let et := t.1.orderEmbOfFin t.2
  simp only [compound, Matrix.of_apply]
  change ((rowFactor A i₀).submatrix eu et).det = 0
  have hex : ∃ x ∈ u.1, x ≠ i₀ ∧ x ∉ t.1 := by
    by_cases hi : i₀ ∈ u.1
    · have hnsub : ¬ u.1.erase i₀ ⊆ t.1 := fun h => hnot ⟨hi, h⟩
      rw [Finset.not_subset] at hnsub
      obtain ⟨x, hx, hxt⟩ := hnsub
      exact ⟨x, Finset.mem_of_mem_erase hx, (Finset.mem_erase.mp hx).1, hxt⟩
    · have hne' : u.1 ≠ t.1 := fun h => hne (Subtype.ext h)
      have hnsub : ¬ u.1 ⊆ t.1 := fun h =>
        hne' (Finset.eq_of_subset_of_card_le h (by rw [u.2, t.2]))
      rw [Finset.not_subset] at hnsub
      obtain ⟨x, hxu, hxt⟩ := hnsub
      exact ⟨x, hxu, fun h => hi (h ▸ hxu), hxt⟩
  obtain ⟨x, hxu, hxi, hxt⟩ := hex
  have hxrange : x ∈ Set.range eu := by rw [Finset.range_orderEmbOfFin]; exact hxu
  obtain ⟨a, ha⟩ := hxrange
  refine Matrix.det_eq_zero_of_row_eq_zero a fun b => ?_
  have hne_b : x ≠ et b := fun h => hxt (h ▸ Finset.orderEmbOfFin_mem t.1 t.2 b)
  simp [Matrix.submatrix_apply, rowFactor, ha, hxi, hne_b]

/-! ### 4. Path-weight step lemma and prefix-product induction -/

lemma pathWeight_singleton {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (x : Fin n) :
    pathWeight A {x} = 1 := by
  classical
  unfold pathWeight
  have hemp : (({x} : Finset (Fin n)) ×ˢ {x}).filter
      (fun e => e.1 < e.2 ∧ ¬ ∃ v ∈ ({x} : Finset (Fin n)), e.1 < v ∧ v < e.2) = ∅ := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
      Finset.notMem_empty, iff_false, not_and]
    rintro ⟨rfl, rfl⟩ h _
    exact lt_irrefl _ h
  rw [hemp, Finset.prod_empty]

lemma pathWeight_insert_greatest {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (P : Finset (Fin n)) (m v : Fin n)
    (hm : IsGreatest (P : Set (Fin n)) m) (hmv : m < v) :
    pathWeight A (insert v P) = A m v * pathWeight A P := by
  classical
  unfold pathWeight
  let S := (P ×ˢ P).filter (fun e => e.1 < e.2 ∧ ¬ ∃ w ∈ P, e.1 < w ∧ w < e.2)
  let S' := ((insert v P) ×ˢ (insert v P)).filter
    (fun e => e.1 < e.2 ∧ ¬ ∃ w ∈ insert v P, e.1 < w ∧ w < e.2)
  have hv_not : v ∉ P := fun h => not_lt_of_ge (hm.2 h) hmv
  have hnotmem : (m, v) ∉ S := by
    intro h
    exact hv_not (Finset.mem_product.mp (Finset.mem_filter.mp h).1).2
  have hEq : S' = insert (m, v) S := by
    ext ⟨a, b⟩
    simp only [S', S, Finset.mem_insert, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb⟩, hab, hno⟩
      rcases hb with rfl | hbP
      · rcases ha with rfl | haP
        · exact absurd hab (lt_irrefl _)
        · left
          refine ⟨le_antisymm (hm.2 haP) ?_, rfl⟩
          by_contra hlt
          push Not at hlt
          exact hno ⟨m, Or.inr hm.1, hlt, hmv⟩
      · rcases ha with rfl | haP
        · exact absurd (lt_trans hmv hab) (not_lt_of_ge (hm.2 hbP))
        · right
          refine ⟨⟨haP, hbP⟩, hab, fun ⟨w, hwP, h1, h2⟩ => hno ⟨w, Or.inr hwP, h1, h2⟩⟩
    · rintro (⟨rfl, rfl⟩ | ⟨⟨haP, hbP⟩, hab, hno⟩)
      · refine ⟨⟨Or.inr hm.1, Or.inl rfl⟩, hmv, ?_⟩
        rintro ⟨w, hw, h1, h2⟩
        rcases hw with rfl | hwP
        · exact lt_irrefl _ h2
        · exact not_lt_of_ge (hm.2 hwP) h1
      · refine ⟨⟨Or.inr haP, Or.inr hbP⟩, hab, ?_⟩
        rintro ⟨w, hw, h1, h2⟩
        rcases hw with rfl | hwP
        · exact not_lt_of_ge (hm.2 hbP) (lt_trans hmv h2)
        · exact hno ⟨w, hwP, h1, h2⟩
  change ∏ e ∈ S', A e.1 e.2 = A m v * ∏ e ∈ S, A e.1 e.2
  rw [hEq, Finset.prod_insert hnotmem]

def isValidPrefix {n k : ℕ} (m : ℕ) (s t : KSubset n k)
    (σ : Equiv.Perm (Fin k)) (P : Fin k → Finset (Fin n)) : Prop :=
  (∀ i, IsLeast (↑(P i) : Set (Fin n)) (s.1.orderEmbOfFin s.2 i) ∧
        IsGreatest (↑(P i) : Set (Fin n)) (t.1.orderEmbOfFin t.2 (σ i))) ∧
  (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
  (∀ i, ∀ v ∈ P i, v < t.1.orderEmbOfFin t.2 (σ i) → v.val < m)

noncomputable def disjointPathSumPrefix {R : Type*} [CommRing R] {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (m : ℕ) (s t : KSubset n k) : R := by
  classical
  exact ∑ σ : Equiv.Perm (Fin k), ((σ.sign : ℤ) : R) *
    ∑ P : Fin k → Finset (Fin n),
      if isValidPrefix m s t σ P then ∏ i, pathWeight A (P i) else 0

lemma disjointPathSumPrefix_zero {R : Type*} [CommRing R] {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (s t : KSubset n k) :
    disjointPathSumPrefix A 0 s t = (1 : Matrix (KSubset n k) (KSubset n k) R) s t := by
  classical
  unfold disjointPathSumPrefix
  simp only [Matrix.one_apply]
  have hchar : ∀ σ P, isValidPrefix 0 s t σ P ↔
      (s = t ∧ σ = 1 ∧ P = fun i => {s.1.orderEmbOfFin s.2 i}) := by
    intro σ P
    constructor
    · rintro ⟨hlg, _, hbd⟩
      have heq_end : ∀ i : Fin k, s.1.orderEmbOfFin s.2 i = t.1.orderEmbOfFin t.2 (σ i) := by
        intro i
        have hle : s.1.orderEmbOfFin s.2 i ≤ t.1.orderEmbOfFin t.2 (σ i) :=
          (hlg i).2.2 (hlg i).1.1
        by_contra hne
        have hlt : s.1.orderEmbOfFin s.2 i < t.1.orderEmbOfFin t.2 (σ i) :=
          lt_of_le_of_ne hle hne
        have := hbd i (s.1.orderEmbOfFin s.2 i) (hlg i).1.1 hlt
        omega
      have hst_set : s.1 = t.1 := by
        ext x
        constructor
        · intro hx
          have hmem : x ∈ Set.range (s.1.orderEmbOfFin s.2) := by
            rw [Finset.range_orderEmbOfFin]; exact hx
          rcases hmem with ⟨i, rfl⟩
          rw [heq_end i]
          exact Finset.orderEmbOfFin_mem t.1 t.2 (σ i)
        · intro hx
          have hmem : x ∈ Set.range (t.1.orderEmbOfFin t.2) := by
            rw [Finset.range_orderEmbOfFin]; exact hx
          rcases hmem with ⟨j, rfl⟩
          have : t.1.orderEmbOfFin t.2 (σ (σ.symm j)) = t.1.orderEmbOfFin t.2 j := by simp
          rw [← this, ← heq_end (σ.symm j)]
          exact Finset.orderEmbOfFin_mem s.1 s.2 (σ.symm j)
      have hst : s = t := Subtype.ext hst_set
      subst hst
      have hσ1 : σ = 1 := Equiv.ext fun i =>
        (s.1.orderEmbOfFin s.2).injective (heq_end i).symm
      subst hσ1
      refine ⟨rfl, rfl, funext fun i => ?_⟩
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro hx
        exact le_antisymm ((hlg i).2.2 hx) ((hlg i).1.2 hx)
      · rintro rfl; exact (hlg i).1.1
    · rintro ⟨rfl, rfl, rfl⟩
      refine ⟨fun i => ?_, fun i j hne => ?_, fun i v hv hlt => ?_⟩
      · constructor
        · exact ⟨Finset.mem_singleton_self _, fun x hx => le_of_eq (Finset.mem_singleton.mp hx).symm⟩
        · exact ⟨Finset.mem_singleton_self _, fun x hx => le_of_eq (Finset.mem_singleton.mp hx)⟩
      · exact Finset.disjoint_singleton.mpr (fun h => hne ((s.1.orderEmbOfFin s.2).injective h))
      · rw [Finset.mem_singleton.mp hv] at hlt
        exact absurd hlt (lt_irrefl _)
  split_ifs with hst
  · subst hst
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin k))]
    · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul]
      rw [Finset.sum_eq_single (fun i => {s.1.orderEmbOfFin s.2 i})]
      · rw [if_pos ((hchar 1 _).mpr ⟨rfl, rfl, rfl⟩)]
        exact Finset.prod_eq_one fun i _ => pathWeight_singleton A _
      · intro P _ hP
        rw [if_neg (fun h => hP ((hchar 1 P).mp h).2.2)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro σ _ hσ
      have h0 : (∑ P : Fin k → Finset (Fin n),
          if isValidPrefix 0 s s σ P then ∏ i, pathWeight A (P i) else 0) = 0 :=
        Finset.sum_eq_zero fun P _ => if_neg (fun h => hσ ((hchar σ P).mp h).2.1)
      rw [h0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun σ _ => ?_
    have h0 : (∑ P : Fin k → Finset (Fin n),
        if isValidPrefix 0 s t σ P then ∏ i, pathWeight A (P i) else 0) = 0 :=
      Finset.sum_eq_zero fun P _ => if_neg (fun h => hst ((hchar σ P).mp h).1)
    rw [h0, mul_zero]

lemma disjointPathSumPrefix_full {R : Type*} [CommRing R] {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (s t : KSubset n k) :
    disjointPathSumPrefix A n s t = disjointPathSum A s t := by
  classical
  unfold disjointPathSumPrefix disjointPathSum isValidPrefix
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun P _ => ?_
  simp

/-- Inductive step multiplying `disjointPathSumPrefix A m` on the right by
`compound (rowFactor A ⟨m, hm⟩)`. -/
lemma disjointPathSumPrefix_succ {R : Type*} [CommRing R] {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : ∀ i j, j ≤ i → A i j = 0)
    (m : ℕ) (hm : m < n) (s t : KSubset n k) :
    (∑ u : KSubset n k,
      disjointPathSumPrefix A m s u * compound (k := k) (rowFactor A ⟨m, hm⟩) u t) =
    disjointPathSumPrefix A (m + 1) s t := by
  classical
  let i₀ : Fin n := ⟨m, hm⟩
  -- Helper: any (m+1)-valid family with i₀ as a non-final vertex implies i₀ ∉ t.1
  have hnot_in_t : ∀ σ P r, isValidPrefix (m + 1) s t σ P →
      i₀ ∈ P r → i₀ < t.1.orderEmbOfFin t.2 (σ r) → i₀ ∉ t.1 := by
    intro σ P r hval hir hlt hi_t
    have hrange : i₀ ∈ Set.range (t.1.orderEmbOfFin t.2) := by
      rw [Finset.range_orderEmbOfFin]; exact hi_t
    rcases hrange with ⟨b, hb⟩
    let j := σ.symm b
    have hj_end : t.1.orderEmbOfFin t.2 (σ j) = i₀ := by simp [j, hb]
    have hij : i₀ ∈ P j := hj_end ▸ (hval.1 j).2.1
    have hjr : j = r := by
      by_contra hne
      exact Finset.disjoint_left.mp (hval.2.1 j r hne) hij hir
    rw [← hjr, hj_end] at hlt
    exact lt_irrefl _ hlt
  -- Split LHS by whether i₀ ∈ t.1
  by_cases hi_t : i₀ ∈ t.1
  · -- Case 1: i₀ ∈ t.1
    -- LHS collapses to u = t
    have hlhs : (∑ u : KSubset n k,
        disjointPathSumPrefix A m s u * compound (k := k) (rowFactor A i₀) u t) =
        disjointPathSumPrefix A m s t := by
      rw [Finset.sum_eq_single t]
      · rw [compound_rowFactor_diag hA i₀ t, mul_one]
      · intro u _ hut
        have hnot : ¬ (i₀ ∈ u.1 ∧ u.1.erase i₀ ⊆ t.1) := by
          rintro ⟨hiu, hsub⟩
          have hu_sub : u.1 ⊆ t.1 := by
            intro x hx
            by_cases hxi : x = i₀
            · exact hxi ▸ hi_t
            · exact hsub (Finset.mem_erase.mpr ⟨hxi, hx⟩)
          exact hut (Subtype.ext (Finset.eq_of_subset_of_card_le hu_sub (by rw [u.2, t.2])))
        rw [compound_rowFactor_eq_zero_of_ne i₀ hut hnot, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hlhs]
    -- RHS equals disjointPathSumPrefix A m s t because no (m+1)-valid family has i₀ non-final
    unfold disjointPathSumPrefix
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun P _ => ?_
    have hiff : isValidPrefix m s t σ P ↔ isValidPrefix (m + 1) s t σ P := by
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h2, fun i v hv hlt => Nat.lt_succ_of_lt (h3 i v hv hlt)⟩
      · intro hval
        refine ⟨hval.1, hval.2.1, fun i v hv hlt => ?_⟩
        have hvlt := hval.2.2 i v hv hlt
        have hne : v ≠ i₀ := fun h => hnot_in_t σ P i hval (h ▸ hv) (h ▸ hlt) hi_t
        have hne_val : v.val ≠ m := fun h => hne (Fin.ext h)
        omega
    simp [hiff]
  · -- Case 2: i₀ ∉ t.1
    -- Express LHS as u = t term plus sum over v ∈ t.1 with i₀ < v
    let Vgt : Finset (Fin n) := t.1.filter (fun v => i₀ < v)
    have hLHS_split : (∑ u : KSubset n k,
        disjointPathSumPrefix A m s u * compound (k := k) (rowFactor A i₀) u t) =
        disjointPathSumPrefix A m s t +
        ∑ v ∈ Vgt,
          if hv : v ∈ t.1 then
            disjointPathSumPrefix A m s (replaceSubset t i₀ v hi_t hv) *
              ((((replacePerm t i₀ v hi_t hv).sign : ℤ) : R) * A i₀ v)
          else 0 := by
      -- Partition Finset.univ of KSubset n k into {t} and remaining u
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t),
          compound_rowFactor_diag hA i₀ t, mul_one]
      congr 1
      -- Map Vgt injectively into (Finset.univ.erase t) via replaceSubset
      let Ugood : Finset (KSubset n k) :=
        (Finset.univ.erase t).filter (fun u =>
          ∃ (v : Fin n) (hv : v ∈ t.1), i₀ < v ∧ u = replaceSubset t i₀ v hi_t hv)
      have hzero_rest : ∀ u ∈ Finset.univ.erase t, u ∉ Ugood →
          disjointPathSumPrefix A m s u * compound (k := k) (rowFactor A i₀) u t = 0 := by
        intro u hu hnotU
        have hut : u ≠ t := (Finset.mem_erase.mp hu).1
        by_cases hcond : i₀ ∈ u.1 ∧ u.1.erase i₀ ⊆ t.1
        · -- Then u = replaceSubset t i₀ v for unique v ∈ t.1 \ (u.1.erase i₀),
          -- and since u ∉ Ugood we must have v ≤ i₀, so A i₀ v = 0!
          have hcard_sdiff : (t.1 \ u.1.erase i₀).card = 1 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hcond.2,
                Finset.card_erase_of_mem hcond.1, u.2, t.2]
            have hpos : 0 < u.1.card := Finset.card_pos.mpr ⟨i₀, hcond.1⟩
            omega
          obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hcard_sdiff
          have hv_mem : v ∈ t.1 \ u.1.erase i₀ := by rw [hv_eq]; exact Finset.mem_singleton_self v
          have hvt : v ∈ t.1 := (Finset.mem_sdiff.mp hv_mem).1
          have hv_not : v ∉ u.1.erase i₀ := (Finset.mem_sdiff.mp hv_mem).2
          have hu_eq : u = replaceSubset t i₀ v hi_t hvt := by
            apply Subtype.ext
            change u.1 = insert i₀ (t.1.erase v)
            have herase_eq : u.1.erase i₀ = t.1.erase v := by
              refine Finset.eq_of_subset_of_card_le ?_ ?_
              · intro x hx
                refine Finset.mem_erase.mpr ⟨fun h => hv_not (h ▸ hx), hcond.2 hx⟩
              · rw [Finset.card_erase_of_mem hvt, Finset.card_erase_of_mem hcond.1, u.2, t.2]
            rw [← herase_eq, Finset.insert_erase hcond.1]
          have hvle : v ≤ i₀ := by
            by_contra hlt
            push Not at hlt
            exact hnotU (Finset.mem_filter.mpr ⟨hu, v, hvt, hlt, hu_eq⟩)
          rw [hu_eq, compound_rowFactor_replace i₀ v t hi_t hvt, hA i₀ v hvle, mul_zero, mul_zero]
        · rw [compound_rowFactor_eq_zero_of_ne i₀ hut hcond, mul_zero]
      rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero_rest]
      -- Now match Ugood with Vgt via Finset.sum_nbij'
      symm
      refine Finset.sum_nbij'
        (fun v => if hv : v ∈ t.1 then replaceSubset t i₀ v hi_t hv else t)
        (fun u => if h : (t.1 \ u.1.erase i₀).Nonempty then (t.1 \ u.1.erase i₀).min' h else i₀)
        ?_ ?_ ?_ ?_ ?_
      · intro v hv
        have hvt : v ∈ t.1 := (Finset.mem_filter.mp hv).1
        have hlt : i₀ < v := (Finset.mem_filter.mp hv).2
        rw [dif_pos hvt]
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, v, hvt, hlt, rfl⟩
        intro heq
        have : i₀ ∈ t.1 := by
          have := congrArg Subtype.val heq
          dsimp only [replaceSubset] at this
          rw [← this]; exact Finset.mem_insert_self i₀ _
        exact hi_t this
      · intro u hu
        rcases (Finset.mem_filter.mp hu).2 with ⟨v, hvt, hlt, rfl⟩
        have hsdiff : t.1 \ (replaceSubset t i₀ v hi_t hvt).1.erase i₀ = {v} := by
          ext x
          simp only [replaceSubset, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hxt, hnot⟩
            by_contra hxv
            exact hnot ⟨fun h => hi_t (h ▸ hxt), Or.inr ⟨hxv, hxt⟩⟩
          · rintro rfl
            exact ⟨hvt, fun h => by rcases h.2 with h1 | h2; exact h.1 h1; exact h2.1 rfl⟩
        have hne : (t.1 \ (replaceSubset t i₀ v hi_t hvt).1.erase i₀).Nonempty := by
          rw [hsdiff]; exact Finset.singleton_nonempty v
        rw [dif_pos hne]
        have hmin : (t.1 \ (replaceSubset t i₀ v hi_t hvt).1.erase i₀).min' hne = v :=
          Finset.mem_singleton.mp (hsdiff ▸ Finset.min'_mem _ hne)
        rw [hmin]
        exact Finset.mem_filter.mpr ⟨hvt, hlt⟩
      · intro v hv
        have hvt : v ∈ t.1 := (Finset.mem_filter.mp hv).1
        rw [dif_pos hvt]
        have hsdiff : t.1 \ (replaceSubset t i₀ v hi_t hvt).1.erase i₀ = {v} := by
          ext x
          simp only [replaceSubset, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hxt, hnot⟩
            by_contra hxv
            exact hnot ⟨fun h => hi_t (h ▸ hxt), Or.inr ⟨hxv, hxt⟩⟩
          · rintro rfl
            exact ⟨hvt, fun h => by rcases h.2 with h1 | h2; exact h.1 h1; exact h2.1 rfl⟩
        have hne : (t.1 \ (replaceSubset t i₀ v hi_t hvt).1.erase i₀).Nonempty := by
          rw [hsdiff]; exact Finset.singleton_nonempty v
        rw [dif_pos hne]
        exact Finset.mem_singleton.mp (hsdiff ▸ Finset.min'_mem _ hne)
      · intro u hu
        rcases (Finset.mem_filter.mp hu).2 with ⟨v, hvt, _, rfl⟩
        have hsdiff : t.1 \ (replaceSubset t i₀ v hi_t hvt).1.erase i₀ = {v} := by
          ext x
          simp only [replaceSubset, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hxt, hnot⟩
            by_contra hxv
            exact hnot ⟨fun h => hi_t (h ▸ hxt), Or.inr ⟨hxv, hxt⟩⟩
          · rintro rfl
            exact ⟨hvt, fun h => by rcases h.2 with h1 | h2; exact h.1 h1; exact h2.1 rfl⟩
        have hne : (t.1 \ (replaceSubset t i₀ v hi_t hvt).1.erase i₀).Nonempty := by
          rw [hsdiff]; exact Finset.singleton_nonempty v
        rw [dif_pos hne]
        have hmin : (t.1 \ (replaceSubset t i₀ v hi_t hvt).1.erase i₀).min' hne = v :=
          Finset.mem_singleton.mp (hsdiff ▸ Finset.min'_mem _ hne)
        simp [hmin, hvt]
      · intro v hv
        have hvt : v ∈ t.1 := (Finset.mem_filter.mp hv).1
        rw [dif_pos hvt, dif_pos hvt, compound_rowFactor_replace i₀ v t hi_t hvt]
    rw [hLHS_split]
    let GoodAll : Finset (Equiv.Perm (Fin k) × (Fin k → Finset (Fin n))) :=
      Finset.univ.filter (fun p => isValidPrefix (m + 1) s t p.1 p.2)
    let GoodOld : Finset (Equiv.Perm (Fin k) × (Fin k → Finset (Fin n))) :=
      Finset.univ.filter (fun p => isValidPrefix m s t p.1 p.2)
    let GoodAt : Fin n → Finset (Equiv.Perm (Fin k) × (Fin k → Finset (Fin n))) := fun v =>
      GoodAll.filter (fun p => ∃ r : Fin k, i₀ ∈ p.2 r ∧ t.1.orderEmbOfFin t.2 (p.1 r) = v)
    let weightTerm : Equiv.Perm (Fin k) × (Fin k → Finset (Fin n)) → R := fun p =>
      ((p.1.sign : ℤ) : R) * ∏ i : Fin k, pathWeight A (p.2 i)
    have hRHS_eq : disjointPathSumPrefix A (m + 1) s t = ∑ p ∈ GoodAll, weightTerm p := by
      unfold disjointPathSumPrefix
      simp_rw [Finset.mul_sum, mul_ite, mul_zero]
      rw [← Fintype.sum_prod_type']
      rw [← Finset.sum_filter]
    have hOld_eq : disjointPathSumPrefix A m s t = ∑ p ∈ GoodOld, weightTerm p := by
      unfold disjointPathSumPrefix
      simp_rw [Finset.mul_sum, mul_ite, mul_zero]
      rw [← Fintype.sum_prod_type']
      rw [← Finset.sum_filter]
    -- Step A: Show GoodAll = GoodOld ∪ Vgt.biUnion GoodAt, all pairwise disjoint
    have hGoodOld_sub : GoodOld ⊆ GoodAll := by
      intro p hp
      simp only [GoodOld, GoodAll, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1, hp.2.1, fun i v hv hlt => Nat.lt_succ_of_lt (hp.2.2 i v hv hlt)⟩
    have hGoodAt_sub : ∀ v ∈ Vgt, GoodAt v ⊆ GoodAll := fun _ _ => Finset.filter_subset _ _
    have hDisj_old_at : ∀ v ∈ Vgt, Disjoint GoodOld (GoodAt v) := by
      intro v hv
      have hlt : i₀ < v := (Finset.mem_filter.mp hv).2
      rw [Finset.disjoint_left]
      intro p hpOld hpAt
      have hval := (Finset.mem_filter.mp hpOld).2
      rcases (Finset.mem_filter.mp hpAt).2 with ⟨r, hir, hrend⟩
      have := hval.2.2 r i₀ hir (hrend.symm ▸ hlt)
      change m < m at this
      omega
    have hDisj_at : (Vgt : Set (Fin n)).PairwiseDisjoint GoodAt := by
      intro v1 _ v2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      have hval := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).2
      rcases (Finset.mem_filter.mp hp1).2 with ⟨r1, hr1, he1⟩
      rcases (Finset.mem_filter.mp hp2).2 with ⟨r2, hr2, he2⟩
      have hr : r1 = r2 := by
        by_contra hneq
        exact Finset.disjoint_left.mp (hval.2.1 r1 r2 hneq) hr1 hr2
      exact hne (he1.symm.trans (hr ▸ he2))
    have hCover : GoodAll = GoodOld ∪ Vgt.biUnion GoodAt := by
      ext p
      simp only [Finset.mem_union, Finset.mem_biUnion]
      constructor
      · intro hp
        by_cases hold : p ∈ GoodOld
        · exact Or.inl hold
        · right
          have hval := (Finset.mem_filter.mp hp).2
          have hex : ∃ r : Fin k, i₀ ∈ p.2 r ∧ i₀ < t.1.orderEmbOfFin t.2 (p.1 r) := by
            by_contra hno
            push Not at hno
            apply hold
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval.1, hval.2.1, fun i x hx hlt => ?_⟩
            have hxlt := hval.2.2 i x hx hlt
            have hne : x ≠ i₀ := fun h =>
              not_lt_of_ge (hno i (h ▸ hx)) (h ▸ hlt)
            have hne_val : x.val ≠ m := fun h => hne (Fin.ext h)
            omega
          obtain ⟨r, hir, hlt⟩ := hex
          let v := t.1.orderEmbOfFin t.2 (p.1 r)
          refine ⟨v, Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem t.1 t.2 (p.1 r), hlt⟩,
            Finset.mem_filter.mpr ⟨hp, r, hir, rfl⟩⟩
      · rintro (h | ⟨v, hv, h⟩)
        · exact hGoodOld_sub h
        · exact hGoodAt_sub v hv h
    have hDisj_union : Disjoint GoodOld (Vgt.biUnion GoodAt) := by
      rw [Finset.disjoint_left]
      intro p hpOld hpU
      rcases Finset.mem_biUnion.mp hpU with ⟨v, hv, hpAt⟩
      exact Finset.disjoint_left.mp (hDisj_old_at v hv) hpOld hpAt
    rw [hRHS_eq, hCover, Finset.sum_union hDisj_union,
        Finset.sum_biUnion hDisj_at, ← hOld_eq]
    congr 1
    -- Step B: For each v ∈ Vgt, prove the v-summand equals ∑ p ∈ GoodAt v, weightTerm p!
    refine Finset.sum_congr rfl fun v hv => ?_
    have hvt : v ∈ t.1 := (Finset.mem_filter.mp hv).1
    have hlt_iv : i₀ < v := (Finset.mem_filter.mp hv).2
    rw [dif_pos hvt]
    let u := replaceSubset t i₀ v hi_t hvt
    let τ := replacePerm t i₀ v hi_t hvt
    have hi_u : i₀ ∈ u.1 := Finset.mem_insert_self i₀ _
    have hrange_i : i₀ ∈ Set.range (u.1.orderEmbOfFin u.2) := by
      rw [Finset.range_orderEmbOfFin]; exact hi_u
    obtain ⟨a₀, ha₀⟩ := hrange_i
    have hτa₀ : t.1.orderEmbOfFin t.2 (τ a₀) = v := by
      have := replacePerm_spec t i₀ v hi_t hvt a₀
      change t.1.orderEmbOfFin t.2 (τ a₀) =
        if u.1.orderEmbOfFin u.2 a₀ = i₀ then v else u.1.orderEmbOfFin u.2 a₀ at this
      rwa [ha₀, if_pos rfl] at this
    have hτ_other : ∀ a : Fin k, a ≠ a₀ →
        t.1.orderEmbOfFin t.2 (τ a) = u.1.orderEmbOfFin u.2 a := fun a ha => by
      have hai : u.1.orderEmbOfFin u.2 a ≠ i₀ := fun h =>
        ha ((u.1.orderEmbOfFin u.2).injective (h.trans ha₀.symm))
      have := replacePerm_spec t i₀ v hi_t hvt a
      change t.1.orderEmbOfFin t.2 (τ a) =
        if u.1.orderEmbOfFin u.2 a = i₀ then v else u.1.orderEmbOfFin u.2 a at this
      rwa [if_neg hai] at this
    let GoodFromU : Finset (Equiv.Perm (Fin k) × (Fin k → Finset (Fin n))) :=
      Finset.univ.filter (fun p => isValidPrefix m s u p.1 p.2)
    have hLHS_v : disjointPathSumPrefix A m s u * (((τ.sign : ℤ) : R) * A i₀ v) =
        ∑ p ∈ GoodFromU, (((τ * p.1).sign : ℤ) : R) * (A i₀ v * ∏ i : Fin k, pathWeight A (p.2 i)) := by
      unfold disjointPathSumPrefix
      rw [Finset.sum_mul]
      have hstep : ∀ σ : Equiv.Perm (Fin k),
          (((σ.sign : ℤ) : R) *
            ∑ P : Fin k → Finset (Fin n),
              if isValidPrefix m s u σ P then ∏ i, pathWeight A (P i) else 0) *
            (((τ.sign : ℤ) : R) * A i₀ v) =
          ∑ P : Fin k → Finset (Fin n),
            if isValidPrefix m s u σ P then
              (((τ * σ).sign : ℤ) : R) * (A i₀ v * ∏ i, pathWeight A (P i))
            else 0 := by
        intro σ
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun P _ => ?_
        split_ifs
        · simp only [map_mul, Units.val_mul, Int.cast_mul]; ring
        · simp
      simp_rw [hstep]
      rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    rw [hLHS_v]
    refine Finset.sum_nbij'
      (fun p => (τ * p.1, Function.update p.2 (p.1.symm a₀) (insert v (p.2 (p.1.symm a₀)))))
      (fun q => (τ.symm * q.1, Function.update q.2 (q.1.symm (τ a₀)) ((q.2 (q.1.symm (τ a₀))).erase v)))
      ?_ ?_ ?_ ?_ ?_
    · -- Map GoodFromU → GoodAt v
      intro ⟨σ, P⟩ hp
      have hval := (Finset.mem_filter.mp hp).2
      have hσr : σ (σ.symm a₀) = a₀ := σ.apply_symm_apply a₀
      have heur : u.1.orderEmbOfFin u.2 (σ (σ.symm a₀)) = i₀ := by rw [hσr]; exact ha₀
      have hv_not_P : ∀ j : Fin k, v ∉ P j := fun j hvj => by
        have hle : v ≤ u.1.orderEmbOfFin u.2 (σ j) := (hval.1 j).2.2 hvj
        rcases lt_or_eq_of_le hle with hlt | heq
        · have hvlt := hval.2.2 j v hvj hlt
          have : m < v.val := hlt_iv
          omega
        · have hvu : v ∈ u.1 := heq ▸ Finset.orderEmbOfFin_mem u.1 u.2 (σ j)
          rcases Finset.mem_insert.mp hvu with hvi | hv_er
          · exact (ne_of_gt hlt_iv) hvi
          · exact (Finset.mem_erase.mp hv_er).1 rfl
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩,
        σ.symm a₀, ?_, ?_⟩
      · intro j
        by_cases hjr : j = σ.symm a₀
        · rw [hjr]
          simp only [Function.update_self, Equiv.Perm.mul_apply, hσr, hτa₀]
          constructor
          · refine ⟨Finset.mem_insert_of_mem (hval.1 (σ.symm a₀)).1.1, fun x hx => ?_⟩
            rcases Finset.mem_insert.mp hx with rfl | hxP
            · exact le_trans ((hval.1 (σ.symm a₀)).2.2 (hval.1 (σ.symm a₀)).1.1)
                (heur ▸ le_of_lt hlt_iv)
            · exact (hval.1 (σ.symm a₀)).1.2 hxP
          · refine ⟨Finset.mem_insert_self v _, fun x hx => ?_⟩
            rcases Finset.mem_insert.mp hx with rfl | hxP
            · exact le_rfl
            · exact le_trans ((hval.1 (σ.symm a₀)).2.2 hxP) (heur ▸ le_of_lt hlt_iv)
        · have hσj : σ j ≠ a₀ := fun h => hjr (σ.injective (h.trans hσr.symm))
          simp only [Function.update_of_ne hjr, Equiv.Perm.mul_apply, hτ_other (σ j) hσj]
          exact hval.1 j
      · intro j1 j2 hne
        by_cases h1 : j1 = σ.symm a₀
        · rw [h1]
          simp only [Function.update_self, Function.update_of_ne (h1 ▸ hne).symm,
            Finset.disjoint_insert_left]
          exact ⟨hv_not_P j2, hval.2.1 (σ.symm a₀) j2 (h1 ▸ hne)⟩
        · by_cases h2 : j2 = σ.symm a₀
          · rw [h2]
            simp only [Function.update_self, Function.update_of_ne h1, Finset.disjoint_insert_right]
            exact ⟨hv_not_P j1, hval.2.1 j1 (σ.symm a₀) h1⟩
          · simp only [Function.update_of_ne h1, Function.update_of_ne h2]
            exact hval.2.1 j1 j2 hne
      · intro j x hx hlt
        by_cases hjr : j = σ.symm a₀
        · rw [hjr] at hx hlt
          simp only [Function.update_self, Equiv.Perm.mul_apply, hσr, hτa₀] at hx hlt
          rcases Finset.mem_insert.mp hx with rfl | hxP
          · exact absurd hlt (lt_irrefl _)
          · have hxle : x ≤ i₀ := heur ▸ (hval.1 (σ.symm a₀)).2.2 hxP
            change x.val ≤ m at hxle
            omega
        · have hσj : σ j ≠ a₀ := fun h => hjr (σ.injective (h.trans hσr.symm))
          simp only [Function.update_of_ne hjr, Equiv.Perm.mul_apply, hτ_other (σ j) hσj] at hx hlt
          exact Nat.lt_succ_of_lt (hval.2.2 j x hx hlt)
      · simp only [Function.update_self]
        exact Finset.mem_insert_of_mem (heur ▸ (hval.1 (σ.symm a₀)).2.1)
      · simp only [Equiv.Perm.mul_apply, hσr, hτa₀]
    · -- Map GoodAt v → GoodFromU
      intro ⟨σ', P'⟩ hq
      have hval := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      rcases (Finset.mem_filter.mp hq).2 with ⟨r, hir, hrend⟩
      have hσ'r : σ' r = τ a₀ := (t.1.orderEmbOfFin t.2).injective (hrend.trans hτa₀.symm)
      have hr_eq : σ'.symm (τ a₀) = r := by rw [← hσ'r, σ'.symm_apply_apply]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · intro j
        by_cases hjr : j = r
        · rw [hjr]
          simp only [hr_eq, Function.update_self, Equiv.Perm.mul_apply, hσ'r,
            Equiv.symm_apply_apply, ha₀]
          constructor
          · have hs_ne_v : s.1.orderEmbOfFin s.2 r ≠ v :=
              ne_of_lt (lt_of_le_of_lt ((hval.1 r).1.2 hir) hlt_iv)
            refine ⟨Finset.mem_erase.mpr ⟨hs_ne_v, (hval.1 r).1.1⟩, fun x hx =>
              (hval.1 r).1.2 (Finset.mem_of_mem_erase hx)⟩
          · refine ⟨Finset.mem_erase.mpr ⟨ne_of_lt hlt_iv, hir⟩, fun x hx => ?_⟩
            have hxne : x ≠ v := (Finset.mem_erase.mp hx).1
            have hxP : x ∈ P' r := Finset.mem_of_mem_erase hx
            have hxlt : x < t.1.orderEmbOfFin t.2 (σ' r) :=
              hrend.symm ▸ lt_of_le_of_ne (hrend ▸ (hval.1 r).2.2 hxP) hxne
            have hxval : x.val < m + 1 := hval.2.2 r x hxP hxlt
            change x.val ≤ m
            omega
        · have hjne : j ≠ σ'.symm (τ a₀) := hr_eq.symm ▸ hjr
          have hτj : τ.symm (σ' j) ≠ a₀ := fun h => by
            apply hjr
            have h1 : σ' j = τ a₀ := by rw [← h, τ.apply_symm_apply]
            exact σ'.injective (h1.trans hσ'r.symm)
          have htr : u.1.orderEmbOfFin u.2 (τ.symm (σ' j)) = t.1.orderEmbOfFin t.2 (σ' j) := by
            have := hτ_other (τ.symm (σ' j)) hτj
            simpa using this.symm
          simp only [Function.update_of_ne hjne, Equiv.Perm.mul_apply, htr]
          exact hval.1 j
      · intro j1 j2 hne
        have hsub : ∀ j, Function.update P' (σ'.symm (τ a₀)) ((P' (σ'.symm (τ a₀))).erase v) j ⊆ P' j := by
          intro j
          by_cases hj : j = σ'.symm (τ a₀)
          · subst hj; simp [Finset.erase_subset]
          · simp [Function.update_of_ne hj]
        exact (hval.2.1 j1 j2 hne).mono (hsub j1) (hsub j2)
      · intro j x hx hlt
        by_cases hjr : j = r
        · rw [hjr] at hx hlt
          simp only [hr_eq, Function.update_self, Equiv.Perm.mul_apply, hσ'r,
            Equiv.symm_apply_apply, ha₀] at hx hlt
          exact hlt
        · have hjne : j ≠ σ'.symm (τ a₀) := hr_eq.symm ▸ hjr
          have hτj : τ.symm (σ' j) ≠ a₀ := fun h => by
            apply hjr
            have h1 : σ' j = τ a₀ := by rw [← h, τ.apply_symm_apply]
            exact σ'.injective (h1.trans hσ'r.symm)
          have htr : u.1.orderEmbOfFin u.2 (τ.symm (σ' j)) = t.1.orderEmbOfFin t.2 (σ' j) := by
            have := hτ_other (τ.symm (σ' j)) hτj
            simpa using this.symm
          simp only [Function.update_of_ne hjne, Equiv.Perm.mul_apply, htr] at hx hlt
          have hxlt := hval.2.2 j x hx hlt
          have hxi : x ≠ i₀ := fun h =>
            Finset.disjoint_left.mp (hval.2.1 j r hjr) (h ▸ hx) hir
          have hxv : x.val ≠ m := fun h => hxi (Fin.ext h)
          omega
    · -- Left inverse on GoodFromU
      intro ⟨σ, P⟩ hp
      have hval := (Finset.mem_filter.mp hp).2
      have hv_not_P : v ∉ P (σ.symm a₀) := fun hvj => by
        have hle : v ≤ u.1.orderEmbOfFin u.2 (σ (σ.symm a₀)) := (hval.1 (σ.symm a₀)).2.2 hvj
        rw [σ.apply_symm_apply, ha₀] at hle
        exact not_lt_of_ge hle hlt_iv
      apply Prod.ext
      · exact Equiv.ext fun i => by simp [Equiv.Perm.mul_apply]
      · have hidx : (τ * σ).symm (τ a₀) = σ.symm a₀ := by
          apply (τ * σ).injective
          simp [Equiv.Perm.mul_apply]
        rw [hidx]
        ext j x
        by_cases hj : j = σ.symm a₀
        · subst hj
          simp [Function.update_self, Finset.erase_insert hv_not_P]
        · simp [Function.update_of_ne hj]
    · -- Right inverse on GoodAt v
      intro ⟨σ', P'⟩ hq
      have hval := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      rcases (Finset.mem_filter.mp hq).2 with ⟨r, _, hrend⟩
      have hσ'r : σ' r = τ a₀ := (t.1.orderEmbOfFin t.2).injective (hrend.trans hτa₀.symm)
      have hr_eq : σ'.symm (τ a₀) = r := by rw [← hσ'r, σ'.symm_apply_apply]
      have hv_mem : v ∈ P' (σ'.symm (τ a₀)) := by
        rw [hr_eq, ← hrend]
        exact (hval.1 r).2.1
      apply Prod.ext
      · exact Equiv.ext fun i => by simp [Equiv.Perm.mul_apply]
      · have hidx : (τ.symm * σ').symm a₀ = σ'.symm (τ a₀) := by
          apply (τ.symm * σ').injective
          simp [Equiv.Perm.mul_apply]
        rw [hidx]
        ext j x
        by_cases hj : j = σ'.symm (τ a₀)
        · subst hj
          simp [Function.update_self, Finset.insert_erase hv_mem]
        · simp [Function.update_of_ne hj]
    · -- Weight equality
      intro ⟨σ, P⟩ hp
      have hval := (Finset.mem_filter.mp hp).2
      dsimp only [weightTerm]
      congr 1
      let r := σ.symm a₀
      have hσr : σ r = a₀ := σ.apply_symm_apply a₀
      have heur : u.1.orderEmbOfFin u.2 (σ r) = i₀ := by rw [hσr]; exact ha₀
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
      have hother : ∏ x ∈ Finset.univ.erase r,
          pathWeight A (Function.update P r (insert v (P r)) x) =
          ∏ x ∈ Finset.univ.erase r, pathWeight A (P x) :=
        Finset.prod_congr rfl fun j hj => by
          rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [hother, Function.update_self]
      have hstep : pathWeight A (insert v (P r)) = A i₀ v * pathWeight A (P r) :=
        pathWeight_insert_greatest A (P r) i₀ v (heur ▸ (hval.1 r).2) hlt_iv
      rw [hstep]
      ring

lemma prefix_prod_eq_disjointPathSumPrefix {R : Type*} [CommRing R] {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : ∀ i j, j ≤ i → A i j = 0) :
    ∀ (m : ℕ) (hm : m ≤ n) (s t : KSubset n k),
      (List.ofFn (fun i : Fin m => compound (k := k) (rowFactor A (i.castLE hm)))).prod s t =
      disjointPathSumPrefix A m s t
  | 0, _, s, t => by
    simp [disjointPathSumPrefix_zero]
  | m + 1, hm, s, t => by
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_cons, List.prod_nil,
      mul_one]
    rw [Matrix.mul_apply]
    have hfn : (fun i : Fin m => compound (k := k) (rowFactor A (Fin.castLE hm i.castSucc))) =
        (fun i : Fin m => compound (k := k) (rowFactor A (i.castLE (Nat.le_of_succ_le hm)))) := rfl
    rw [hfn]
    have ih := prefix_prod_eq_disjointPathSumPrefix (k := k) hA m (Nat.le_of_succ_le hm)
    simp_rw [ih]
    exact disjointPathSumPrefix_succ hA m hm s t

theorem main_proof :
    ∀ (R : Type) [CommRing R] (n k : ℕ) (A : Matrix (Fin n) (Fin n) R),
      (∀ i j, j ≤ i → A i j = 0) →
      let factors := (List.ofFn (fun i => compound (k := k) (rowFactor A i))).prod
      compound (k := k) ((1 - A)⁻¹) = factors ∧
        ∀ s t, factors s t = disjointPathSum A s t := by
  intro R _ n k A hA
  refine ⟨compound_inv_eq_factors hA, fun s t => ?_⟩
  have h := prefix_prod_eq_disjointPathSumPrefix (k := k) hA n le_rfl s t
  rw [disjointPathSumPrefix_full] at h
  simpa using h

end OMA.P_mo_418328

theorem OMA.solution : type_of% @OMA.S_mo_418328.main :=
  OMA.P_mo_418328.main_proof
