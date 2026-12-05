import OMAStatements.S_mo_162909

/-!
Proof of MathOverflow 162909 (`OMA.S_mo_162909.main`):
Trees can have exponentially close distinct eigenvalues.

Construction: for `m ≥ 5`, let `k = 2 * m` (`n = 4 * m + 10`) and consider the symmetric
double-broom tree `T` formed by joining two `5`-leaf stars `K_{1, 5}` with a path of
`2 * k` vertices (`0..2*k-1`), leaves `2*k..2*k+4` attached to `0` and leaves `2*k+5..2*k+9`
attached to `2*k-1`. By unitriangular leaf elimination and tridiagonal Chebyshev expansion,
at `x = r + r⁻¹` (`r > 1`), `det(x I - A) = x^10 * Φ(r) / (r - r⁻¹)` where
`Φ(r) = r^(2k-1) * (r - 5/x)^2 - r^(-(2k-1)) * (r⁻¹ - 5/x)^2`.
With `δ = 16 / 4^k`, `Φ(2 - δ) > 0`, `Φ(2) < 0`, and `Φ(2 + δ) > 0`, so IVT produces two
distinct roots `a < 5/2 < b` with `|a - b| < 2 * δ = 32 / 16^m < exp(-(1/4) * n)`.
-/

namespace OMAMO162909

open Matrix

/-! ### Part 1: Symmetric double-broom graph and proof that it is a tree -/

def broomAdj (m : ℕ) (u v : Fin (m + 10)) : Prop :=
  (u.val < m ∧ v.val < m ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)) ∨
  (1 ≤ m ∧ u.val = 0 ∧ m ≤ v.val ∧ v.val < m + 5) ∨
  (1 ≤ m ∧ v.val = 0 ∧ m ≤ u.val ∧ u.val < m + 5) ∨
  (2 ≤ m ∧ u.val + 1 = m ∧ m + 5 ≤ v.val) ∨
  (2 ≤ m ∧ v.val + 1 = m ∧ m + 5 ≤ u.val)

instance (m : ℕ) : DecidableRel (broomAdj m) := fun u v =>
  inferInstanceAs (Decidable ((u.val < m ∧ v.val < m ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)) ∨
    (1 ≤ m ∧ u.val = 0 ∧ m ≤ v.val ∧ v.val < m + 5) ∨
    (1 ≤ m ∧ v.val = 0 ∧ m ≤ u.val ∧ u.val < m + 5) ∨
    (2 ≤ m ∧ u.val + 1 = m ∧ m + 5 ≤ v.val) ∨
    (2 ≤ m ∧ v.val + 1 = m ∧ m + 5 ≤ u.val)))

def broomGraph (m : ℕ) : SimpleGraph (Fin (m + 10)) where
  Adj := broomAdj m
  symm := ⟨fun _ _ h => by
    rcases h with ⟨hu, hv, h1 | h1⟩ | h | h | h | h
    · exact Or.inl ⟨hv, hu, Or.inr h1⟩
    · exact Or.inl ⟨hv, hu, Or.inl h1⟩
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨_, _, h1 | h1⟩ | ⟨_, h1, h2, _⟩ | ⟨_, h1, h2, _⟩ |
      ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;> omega⟩

instance (m : ℕ) : DecidableRel (broomGraph m).Adj :=
  inferInstanceAs (DecidableRel (broomAdj m))

lemma broomGraph_connected {m : ℕ} (hm : 2 ≤ m) : (broomGraph m).Connected := by
  have hback : ∀ (t : ℕ) (ht : t < m),
      (broomGraph m).Reachable ⟨t, by omega⟩ ⟨0, by omega⟩ := by
    intro t
    induction t with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ t ih =>
      intro htm
      have hadj : (broomGraph m).Adj ⟨t + 1, by omega⟩ ⟨t, by omega⟩ :=
        Or.inl ⟨by dsimp; omega, by dsimp; omega, Or.inr rfl⟩
      exact hadj.reachable.trans (ih (by omega))
  have hreach0 : ∀ u : Fin (m + 10), (broomGraph m).Reachable u ⟨0, by omega⟩ := by
    intro u
    have hu_lt := u.isLt
    by_cases hu : u.val < m
    · exact (show u = ⟨u.val, by omega⟩ from Fin.ext rfl) ▸ hback u.val hu
    · by_cases hu5 : u.val < m + 5
      · have hadj : (broomGraph m).Adj u ⟨0, by omega⟩ :=
          Or.inr (Or.inr (Or.inl ⟨by omega, rfl, by omega, hu5⟩))
        exact hadj.reachable
      · have hadj1 : (broomGraph m).Adj u ⟨m - 1, by omega⟩ :=
          Or.inr (Or.inr (Or.inr (Or.inr ⟨hm, by dsimp; omega, by omega⟩)))
        exact hadj1.reachable.trans (hback (m - 1) (by omega))
  exact ⟨fun u v => (hreach0 u).trans (hreach0 v).symm⟩

def broomEdgeMap (m : ℕ) (hm : 2 ≤ m) (i : Fin (m + 9)) : Sym2 (Fin (m + 10)) :=
  if i.val < m - 1 then
    s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩)
  else if i.val < m + 4 then
    s(⟨0, by omega⟩, ⟨i.val + 1, by omega⟩)
  else
    s(⟨m - 1, by omega⟩, ⟨i.val + 1, by omega⟩)

lemma broomEdgeMap_inj {m : ℕ} (hm : 2 ≤ m) : Function.Injective (broomEdgeMap m hm) := by
  intro i j hij
  dsimp [broomEdgeMap] at hij
  split_ifs at hij with hi1 hi2 hj1 hj2 hj1' hj2' <;>
    simp only [Sym2.eq_iff, Fin.ext_iff] at hij <;>
    ext <;> omega

lemma broomGraph_isTree {m : ℕ} (hm : 2 ≤ m) : (broomGraph m).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨broomGraph_connected hm, ?_⟩
  have hedge_set : (broomGraph m).edgeSet = Set.range (broomEdgeMap m hm) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet]
      have hu_lt := u.isLt
      have hv_lt := v.isLt
      constructor
      · intro hadj
        rcases hadj with ⟨hu, hv, h1 | h1⟩ | ⟨_, hu0, hmv, hvm⟩ | ⟨_, hv0, hmu, hum⟩ |
            ⟨_, hum, hmv⟩ | ⟨_, hvm, hmu⟩
        · refine ⟨⟨u.val, by omega⟩, ?_⟩
          rw [broomEdgeMap, if_pos (by simp; omega)]
          rw [Sym2.eq_iff]; left; exact ⟨Fin.ext rfl, Fin.ext h1⟩
        · refine ⟨⟨v.val, by omega⟩, ?_⟩
          rw [broomEdgeMap, if_pos (by simp; omega)]
          rw [Sym2.eq_iff]; right; exact ⟨Fin.ext rfl, Fin.ext h1⟩
        · refine ⟨⟨v.val - 1, by omega⟩, ?_⟩
          rw [broomEdgeMap, if_neg (by simp; omega), if_pos (by simp; omega)]
          rw [Sym2.eq_iff]; left; simp only [Fin.ext_iff]; omega
        · refine ⟨⟨u.val - 1, by omega⟩, ?_⟩
          rw [broomEdgeMap, if_neg (by simp; omega), if_pos (by simp; omega)]
          rw [Sym2.eq_iff]; right; simp only [Fin.ext_iff]; omega
        · refine ⟨⟨v.val - 1, by omega⟩, ?_⟩
          rw [broomEdgeMap, if_neg (by simp; omega), if_neg (by simp; omega)]
          rw [Sym2.eq_iff]; left; simp only [Fin.ext_iff]; omega
        · refine ⟨⟨u.val - 1, by omega⟩, ?_⟩
          rw [broomEdgeMap, if_neg (by simp; omega), if_neg (by simp; omega)]
          rw [Sym2.eq_iff]; right; simp only [Fin.ext_iff]; omega
      · rintro ⟨i, hi⟩
        have hi_lt := i.isLt
        dsimp [broomEdgeMap] at hi
        split_ifs at hi with h1 h2 <;> simp only [Sym2.eq_iff, Fin.ext_iff, Fin.val_zero] at hi
        · rcases hi with ⟨hA, hB⟩ | ⟨hA, hB⟩
          · exact Or.inl ⟨by omega, by omega, Or.inl (by omega)⟩
          · exact Or.inl ⟨by omega, by omega, Or.inr (by omega)⟩
        · rcases hi with ⟨hA, hB⟩ | ⟨hA, hB⟩
          · exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩))
        · rcases hi with ⟨hA, hB⟩ | ⟨hA, hB⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hm, by omega, by omega⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hm, by omega, by omega⟩)))
  rw [hedge_set, Nat.card_range_of_injective (broomEdgeMap_inj hm), Nat.card_fin, Nat.card_fin]

/-! ### Part 2: Unitriangular leaf elimination and tridiagonal Chebyshev formula -/

noncomputable def pMat (m : ℕ) (x : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j =>
    if i = j then x else if (i.val + 1 = j.val ∨ j.val + 1 = i.val) then -1 else 0

noncomputable def cMat (m : ℕ) : Matrix (Fin m) (Fin 10) ℝ :=
  Matrix.of fun i j =>
    if (i.val = 0 ∧ j.val < 5) ∨ (i.val + 1 = m ∧ 5 ≤ j.val) then 1 else 0

noncomputable def pEff (m : ℕ) (x : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j =>
    pMat m x i j -
      (5 / x) * (if (i.val = 0 ∧ j.val = 0) ∨ (i.val + 1 = m ∧ j.val + 1 = m) then 1 else 0)

lemma cMat_mul_transpose {m : ℕ} (hm : 2 ≤ m) (i j : Fin m) :
    (cMat m * (cMat m)ᵀ) i j =
      if (i.val = 0 ∧ j.val = 0) ∨ (i.val + 1 = m ∧ j.val + 1 = m) then 5 else 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, cMat, Matrix.of_apply]
  let S1 : Finset (Fin 10) := Finset.univ.filter fun k : Fin 10 => k.val < 5
  let S2 : Finset (Fin 10) := Finset.univ.filter fun k : Fin 10 => ¬ (k.val < 5)
  have hS1_card : S1.card = 5 := by decide
  have hS2_card : S2.card = 5 := by decide
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin 10 => k.val < 5)]
  have hsum1 : ∑ k ∈ S1,
      (if (i.val = 0 ∧ k.val < 5) ∨ (i.val + 1 = m ∧ 5 ≤ k.val) then (1 : ℝ) else 0) *
        (if (j.val = 0 ∧ k.val < 5) ∨ (j.val + 1 = m ∧ 5 ≤ k.val) then (1 : ℝ) else 0) =
      if i.val = 0 ∧ j.val = 0 then 5 else 0 := by
    have hcon : ∀ k ∈ S1,
        (if (i.val = 0 ∧ k.val < 5) ∨ (i.val + 1 = m ∧ 5 ≤ k.val) then (1 : ℝ) else 0) *
          (if (j.val = 0 ∧ k.val < 5) ∨ (j.val + 1 = m ∧ 5 ≤ k.val) then (1 : ℝ) else 0) =
        if i.val = 0 ∧ j.val = 0 then 1 else 0 := by
      intro k hk
      have hk5 : k.val < 5 := (Finset.mem_filter.mp hk).2
      have hnk5 : ¬ (5 ≤ k.val) := by omega
      simp only [hk5, hnk5, and_true, and_false, or_false]
      by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp [hi, hj]
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, hS1_card, nsmul_eq_mul]
    split_ifs <;> norm_num
  have hsum2 : ∑ k ∈ S2,
      (if (i.val = 0 ∧ k.val < 5) ∨ (i.val + 1 = m ∧ 5 ≤ k.val) then (1 : ℝ) else 0) *
        (if (j.val = 0 ∧ k.val < 5) ∨ (j.val + 1 = m ∧ 5 ≤ k.val) then (1 : ℝ) else 0) =
      if i.val + 1 = m ∧ j.val + 1 = m then 5 else 0 := by
    have hcon : ∀ k ∈ S2,
        (if (i.val = 0 ∧ k.val < 5) ∨ (i.val + 1 = m ∧ 5 ≤ k.val) then (1 : ℝ) else 0) *
          (if (j.val = 0 ∧ k.val < 5) ∨ (j.val + 1 = m ∧ 5 ≤ k.val) then (1 : ℝ) else 0) =
        if i.val + 1 = m ∧ j.val + 1 = m then 1 else 0 := by
      intro k hk
      have hnk5 : ¬ (k.val < 5) := (Finset.mem_filter.mp hk).2
      have hk5 : 5 ≤ k.val := by omega
      simp only [hk5, hnk5, and_true, and_false, false_or]
      by_cases hi : i.val + 1 = m <;> by_cases hj : j.val + 1 = m <;> simp [hi, hj]
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, hS2_card, nsmul_eq_mul]
    split_ifs <;> norm_num
  change (∑ k ∈ S1, _) + (∑ k ∈ S2, _) = _
  rw [hsum1, hsum2]
  by_cases hi0 : i.val = 0 <;> by_cases ham : i.val + 1 = m <;>
    by_cases hj0 : j.val = 0 <;> by_cases hbm : j.val + 1 = m <;>
    simp [hi0, ham, hj0, hbm] <;> omega

lemma reindex_broom_matrix {m : ℕ} (hm : 2 ≤ m) (x : ℝ) :
    Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm
      (Matrix.scalar (Fin (m + 10)) x - (broomGraph m).adjMatrix ℝ) =
    Matrix.fromBlocks (pMat m x) (-cMat m) (-(cMat m)ᵀ) (x • (1 : Matrix (Fin 10) (Fin 10) ℝ)) := by
  ext (i | i) (j | j)
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply,
      Matrix.fromBlocks_apply₁₁, pMat, Matrix.of_apply, Equiv.apply_eq_iff_eq, Sum.inl.injEq]
    have hid := i.isLt
    have hjd := j.isLt
    by_cases hij : i = j
    · subst hij
      have hnl : ¬ (broomGraph m).Adj (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl i)) :=
        (broomGraph m).loopless.irrefl _
      rw [if_pos rfl, if_pos rfl, if_neg hnl, sub_zero]
    · simp only [hij, ↓reduceIte, zero_sub]
      by_cases h1 : i.val + 1 = j.val ∨ j.val + 1 = i.val
      · have hadj : (broomGraph m).Adj (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j)) := by
          change broomAdj m _ _
          rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_left]
          exact Or.inl ⟨by simp [hid], by simp [hjd], by simpa [Fin.val_castAdd] using h1⟩
        rw [if_pos hadj, if_pos h1]
      · have hadj : ¬ (broomGraph m).Adj (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j)) := by
          change ¬ broomAdj m _ _
          rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_left]
          dsimp [broomAdj]
          omega
        rw [if_neg hadj, if_neg h1, neg_zero]
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply,
      Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, cMat, Matrix.of_apply,
      Equiv.apply_eq_iff_eq, Sum.inl_ne_inr, ↓reduceIte, zero_sub]
    by_cases h1 : (i.val = 0 ∧ j.val < 5) ∨ (i.val + 1 = m ∧ 5 ≤ j.val)
    · have hadj : (broomGraph m).Adj (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) := by
        change broomAdj m _ _
        rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
        dsimp [broomAdj]
        rcases h1 with ⟨h0, h5⟩ | ⟨hm1, h5⟩
        · exact Or.inr (Or.inl ⟨by omega, h0, by omega, by omega⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hm, hm1, by omega⟩)))
      rw [if_pos hadj, if_pos h1]
    · have hadj : ¬ (broomGraph m).Adj (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) := by
        change ¬ broomAdj m _ _
        rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
        dsimp [broomAdj]
        omega
      rw [if_neg hadj, if_neg h1, neg_zero]
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply,
      Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.transpose_apply,
      cMat, Matrix.of_apply, Equiv.apply_eq_iff_eq, Sum.inr_ne_inl, ↓reduceIte, zero_sub]
    by_cases h1 : (j.val = 0 ∧ i.val < 5) ∨ (j.val + 1 = m ∧ 5 ≤ i.val)
    · have hadj : (broomGraph m).Adj (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j)) := by
        change broomAdj m _ _
        rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left]
        dsimp [broomAdj]
        rcases h1 with ⟨h0, h5⟩ | ⟨hm1, h5⟩
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, h0, by omega, by omega⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hm, hm1, by omega⟩)))
      rw [if_pos hadj, if_pos h1]
    · have hadj : ¬ (broomGraph m).Adj (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j)) := by
        change ¬ broomAdj m _ _
        rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left]
        dsimp [broomAdj]
        omega
      rw [if_neg hadj, if_neg h1, neg_zero]
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply,
      Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Equiv.apply_eq_iff_eq, Sum.inr.injEq]
    have hnot : ¬ (broomGraph m).Adj (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inr j)) := by
      change ¬ broomAdj m _ _
      rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_right]
      dsimp [broomAdj]
      omega
    rw [if_neg hnot, sub_zero]
    split_ifs <;> ring

lemma det_broom_eq_det_pEff {m : ℕ} (hm : 2 ≤ m) {x : ℝ} (hx : x ≠ 0) :
    (Matrix.scalar (Fin (m + 10)) x - (broomGraph m).adjMatrix ℝ).det =
      (pEff m x).det * x ^ 10 := by
  let M' := Matrix.fromBlocks (pMat m x) (-cMat m) (-(cMat m)ᵀ)
    (x • (1 : Matrix (Fin 10) (Fin 10) ℝ))
  let L := Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) ((x⁻¹) • cMat m) 0
    (1 : Matrix (Fin 10) (Fin 10) ℝ)
  have hM' : M'.det = (Matrix.scalar (Fin (m + 10)) x - (broomGraph m).adjMatrix ℝ).det := by
    dsimp only [M']
    rw [← reindex_broom_matrix hm x, Matrix.det_reindex_self]
  have hL : L.det = 1 := by
    dsimp [L]
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_one]
  have hLM : L * M' = Matrix.fromBlocks (pEff m x) 0 (-(cMat m)ᵀ)
      (x • (1 : Matrix (Fin 10) (Fin 10) ℝ)) := by
    dsimp [L, M']
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · ext i j
      simp only [Matrix.add_apply, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_apply,
        Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, pEff, Matrix.of_apply,
        cMat_mul_transpose hm]
      split_ifs <;> ring
    · rw [Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ hx, one_smul,
        neg_add_cancel]
    · rw [Matrix.zero_mul, Matrix.one_mul, zero_add]
    · rw [Matrix.zero_mul, Matrix.one_mul, zero_add]
  have hdet_prod : (L * M').det = M'.det := by rw [Matrix.det_mul, hL, one_mul]
  rw [← hM', ← hdet_prod, hLM, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Matrix.det_one,
    mul_one, Fintype.card_fin]

noncomputable def tridiagRight (n : ℕ) (x b : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i = j then (if i.val + 1 = n then b else x)
    else if (i.val + 1 = j.val ∨ j.val + 1 = i.val) then -1 else 0

lemma det_tridiagRight_succ_succ (n : ℕ) (x b : ℝ) :
    (tridiagRight (n + 2) x b).det =
      x * (tridiagRight (n + 1) x b).det - (tridiagRight n x b).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have htail : (∑ j : Fin n, (-1 : ℝ) ^ ((j.succ.succ : Fin (n + 2)) : ℕ) *
      tridiagRight (n + 2) x b 0 j.succ.succ *
      ((tridiagRight (n + 2) x b).submatrix Fin.succ j.succ.succ.succAbove).det) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hz : tridiagRight (n + 2) x b 0 j.succ.succ = 0 := by
      simp [tridiagRight, Matrix.of_apply, Fin.ext_iff]
    rw [hz, mul_zero, zero_mul]
  rw [htail, add_zero]
  have h00 : tridiagRight (n + 2) x b 0 0 = x := by simp [tridiagRight, Matrix.of_apply]
  have h01 : tridiagRight (n + 2) x b 0 (Fin.succ 0) = -1 := by
    simp [tridiagRight, Matrix.of_apply, Fin.ext_iff]
  have hsub0 : (tridiagRight (n + 2) x b).submatrix Fin.succ (0 : Fin (n + 2)).succAbove =
      tridiagRight (n + 1) x b := by
    ext i j
    simp only [Matrix.submatrix_apply, Fin.succAbove_zero, tridiagRight, Matrix.of_apply,
      Fin.ext_iff, Fin.val_succ]
    split_ifs <;> first | rfl | omega
  have hcol : ((tridiagRight (n + 2) x b).submatrix Fin.succ (Fin.succ 0).succAbove).det =
      -(tridiagRight n x b).det := by
    have h_sa0 : (Fin.succ 0 : Fin (n + 2)).succAbove 0 = 0 := by simp [Fin.succAbove]
    have h_sas (k : Fin n) : (Fin.succ 0 : Fin (n + 2)).succAbove k.succ = k.succ.succ := by
      rw [Fin.succ_succAbove_succ, Fin.succAbove_zero]
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hctail : (∑ i : Fin n, (-1 : ℝ) ^ ((i.succ : Fin (n + 1)) : ℕ) *
        ((tridiagRight (n + 2) x b).submatrix Fin.succ (Fin.succ 0).succAbove) i.succ 0 *
        (((tridiagRight (n + 2) x b).submatrix Fin.succ (Fin.succ 0).succAbove).submatrix
          i.succ.succAbove Fin.succ).det) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hz : ((tridiagRight (n + 2) x b).submatrix Fin.succ
          (Fin.succ 0).succAbove) i.succ 0 = 0 := by
        rw [Matrix.submatrix_apply, h_sa0]
        dsimp [tridiagRight]
      rw [hz, mul_zero, zero_mul]
    rw [hctail, add_zero]
    have hb00 : ((tridiagRight (n + 2) x b).submatrix Fin.succ
        (Fin.succ 0).succAbove) 0 0 = -1 := by
      simp [Matrix.submatrix_apply, tridiagRight, Matrix.of_apply, Fin.ext_iff]
    have hsub1 : (((tridiagRight (n + 2) x b).submatrix Fin.succ
        (Fin.succ 0).succAbove).submatrix (0 : Fin (n + 1)).succAbove Fin.succ) =
        tridiagRight n x b := by
      ext i j
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero, h_sas, tridiagRight,
        Matrix.of_apply, Fin.ext_iff, Fin.val_succ]
      split_ifs <;> (first | rfl | omega)
    rw [hb00, hsub1]
    simp
  rw [h00, h01, hsub0, hcol]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ]
  ring

def chebU : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | n + 2, x => x * chebU (n + 1) x - chebU n x

lemma det_tridiagRight_two_eq (n : ℕ) (x b : ℝ) :
    (tridiagRight (n + 2) x b).det = b * chebU (n + 1) x - chebU n x := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · have hdet : (tridiagRight 2 x b).det = x * b - 1 := by
        rw [det_tridiagRight_succ_succ]
        have h1 : (tridiagRight 1 x b).det = b := by
          rw [Matrix.det_unique]; simp [tridiagRight]
        have h0 : (tridiagRight 0 x b).det = 1 := by simp [Matrix.det_fin_zero]
        rw [h1, h0]
      rw [hdet]
      simp only [chebU]
      ring
    · have hdet : (tridiagRight 3 x b).det = x * (x * b - 1) - b := by
        rw [det_tridiagRight_succ_succ, det_tridiagRight_succ_succ]
        have h1 : (tridiagRight 1 x b).det = b := by
          rw [Matrix.det_unique]; simp [tridiagRight]
        have h0 : (tridiagRight 0 x b).det = 1 := by simp [Matrix.det_fin_zero]
        rw [h1, h0]
      rw [hdet]
      simp only [chebU]
      ring
    · rw [det_tridiagRight_succ_succ, ih (n + 1) (by omega), ih n (by omega)]
      have hU1 : chebU (n + 3) x = x * chebU (n + 2) x - chebU (n + 1) x := rfl
      have hU2 : chebU (n + 2) x = x * chebU (n + 1) x - chebU n x := rfl
      rw [hU1, hU2]
      ring

lemma det_pEff_eq {n : ℕ} (x : ℝ) :
    (pEff (n + 4) x).det =
      chebU (n + 4) x - 2 * (5 / x) * chebU (n + 3) x + (5 / x) ^ 2 * chebU (n + 2) x := by
  have hexp : (pEff (n + 4) x).det =
      (x - 5 / x) * (tridiagRight (n + 3) x (x - 5 / x)).det -
        (tridiagRight (n + 2) x (x - 5 / x)).det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have htail : (∑ j : Fin (n + 2), (-1 : ℝ) ^ ((j.succ.succ : Fin (n + 4)) : ℕ) *
        pEff (n + 4) x 0 j.succ.succ *
        ((pEff (n + 4) x).submatrix Fin.succ j.succ.succ.succAbove).det) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hz : pEff (n + 4) x 0 j.succ.succ = 0 := by
        simp only [pEff, pMat, Matrix.of_apply]
        have h1 : (0 : Fin (n + 4)) ≠ j.succ.succ := (Fin.succ_ne_zero _).symm
        have h2 : ¬ ((0 : Fin (n + 4)).val + 1 = j.succ.succ.val ∨
            j.succ.succ.val + 1 = (0 : Fin (n + 4)).val) := by
          simp only [Fin.val_zero, Fin.val_succ]; omega
        have h3 : ¬ (((0 : Fin (n + 4)).val = 0 ∧ j.succ.succ.val = 0) ∨
            ((0 : Fin (n + 4)).val + 1 = n + 4 ∧ j.succ.succ.val + 1 = n + 4)) := by
          simp only [Fin.val_zero, Fin.val_succ]; omega
        rw [if_neg h1, if_neg h2, if_neg h3]; ring
      rw [hz, mul_zero, zero_mul]
    rw [htail, add_zero]
    have h00 : pEff (n + 4) x 0 0 = x - 5 / x := by
      simp only [pEff, pMat, Matrix.of_apply, Fin.val_zero, ↓reduceIte, true_and, true_or]
      ring
    have h01 : pEff (n + 4) x 0 (Fin.succ 0) = -1 := by
      dsimp [pEff, pMat]; simp
    have hsub0 : (pEff (n + 4) x).submatrix Fin.succ (0 : Fin (n + 4)).succAbove =
        tridiagRight (n + 3) x (x - 5 / x) := by
      ext i j
      rw [Matrix.submatrix_apply, Fin.succAbove_zero]
      simp only [pEff, pMat, tridiagRight, Matrix.of_apply]
      by_cases hij : i = j
      · subst hij
        by_cases hlast : i.val + 1 = n + 3
        · have h3 : (i.succ.val = 0 ∧ i.succ.val = 0) ∨
              (i.succ.val + 1 = n + 4 ∧ i.succ.val + 1 = n + 4) :=
            Or.inr ⟨by simp [Fin.val_succ, hlast], by simp [Fin.val_succ, hlast]⟩
          rw [if_pos rfl, if_pos rfl, if_pos hlast, if_pos h3]; ring
        · have h3 : ¬ ((i.succ.val = 0 ∧ i.succ.val = 0) ∨
              (i.succ.val + 1 = n + 4 ∧ i.succ.val + 1 = n + 4)) := by
            simp only [Fin.val_succ]; omega
          rw [if_pos rfl, if_pos rfl, if_neg hlast, if_neg h3]; ring
      · have hijv : i.val ≠ j.val := fun h => hij (Fin.ext h)
        have hne : i.succ ≠ j.succ := fun h => hij (Fin.succ_injective _ h)
        have h3 : ¬ ((i.succ.val = 0 ∧ j.succ.val = 0) ∨
            (i.succ.val + 1 = n + 4 ∧ j.succ.val + 1 = n + 4)) := by
          simp only [Fin.val_succ]; omega
        rw [if_neg hne, if_neg hij, if_neg h3]
        by_cases h1 : i.val + 1 = j.val ∨ j.val + 1 = i.val
        · have h1' : i.succ.val + 1 = j.succ.val ∨ j.succ.val + 1 = i.succ.val := by
            simp only [Fin.val_succ]; omega
          rw [if_pos h1', if_pos h1]; ring
        · have h1' : ¬ (i.succ.val + 1 = j.succ.val ∨ j.succ.val + 1 = i.succ.val) := by
            simp only [Fin.val_succ]; omega
          rw [if_neg h1', if_neg h1]; ring
    have hcol : ((pEff (n + 4) x).submatrix Fin.succ (Fin.succ 0).succAbove).det =
        -(tridiagRight (n + 2) x (x - 5 / x)).det := by
      have h_sa0 : (Fin.succ 0 : Fin (n + 4)).succAbove 0 = 0 := by simp [Fin.succAbove]
      have h_sas (k : Fin (n + 2)) :
          (Fin.succ 0 : Fin (n + 4)).succAbove k.succ = k.succ.succ := by
        rw [Fin.succ_succAbove_succ, Fin.succAbove_zero]
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      have hctail : (∑ i : Fin (n + 2), (-1 : ℝ) ^ ((i.succ : Fin (n + 3)) : ℕ) *
          ((pEff (n + 4) x).submatrix Fin.succ (Fin.succ 0).succAbove) i.succ 0 *
          (((pEff (n + 4) x).submatrix Fin.succ (Fin.succ 0).succAbove).submatrix
            i.succ.succAbove Fin.succ).det) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hz : ((pEff (n + 4) x).submatrix Fin.succ
            (Fin.succ 0).succAbove) i.succ 0 = 0 := by
          rw [Matrix.submatrix_apply, h_sa0]
          simp only [pEff, pMat, Matrix.of_apply]
          have h1 : (Fin.succ i.succ : Fin (n + 4)) ≠ 0 := Fin.succ_ne_zero _
          have h2 : ¬ ((Fin.succ i.succ : Fin (n + 4)).val + 1 = (0 : Fin (n + 4)).val ∨
              (0 : Fin (n + 4)).val + 1 = (Fin.succ i.succ : Fin (n + 4)).val) := by
            simp only [Fin.val_zero, Fin.val_succ]; omega
          have h3 : ¬ (((Fin.succ i.succ : Fin (n + 4)).val = 0 ∧ (0 : Fin (n + 4)).val = 0) ∨
              ((Fin.succ i.succ : Fin (n + 4)).val + 1 = n + 4 ∧ (0 : Fin (n + 4)).val + 1 = n + 4)) := by
            simp only [Fin.val_zero, Fin.val_succ]; omega
          rw [if_neg h1, if_neg h2, if_neg h3]; ring
        rw [hz, mul_zero, zero_mul]
      rw [hctail, add_zero]
      have hb00 : ((pEff (n + 4) x).submatrix Fin.succ
          (Fin.succ 0).succAbove) 0 0 = -1 := by
        rw [Matrix.submatrix_apply, h_sa0]
        dsimp [pEff, pMat]; simp
      have hsub1 : (((pEff (n + 4) x).submatrix Fin.succ
          (Fin.succ 0).succAbove).submatrix (0 : Fin (n + 3)).succAbove Fin.succ) =
          tridiagRight (n + 2) x (x - 5 / x) := by
        ext i j
        rw [Matrix.submatrix_apply, Matrix.submatrix_apply, Fin.succAbove_zero, h_sas]
        simp only [pEff, pMat, tridiagRight, Matrix.of_apply]
        by_cases hij : i = j
        · subst hij
          by_cases hlast : i.val + 1 = n + 2
          · have h3 : (i.succ.succ.val = 0 ∧ i.succ.succ.val = 0) ∨
                (i.succ.succ.val + 1 = n + 4 ∧ i.succ.succ.val + 1 = n + 4) :=
              Or.inr ⟨by simp [Fin.val_succ, hlast], by simp [Fin.val_succ, hlast]⟩
            rw [if_pos rfl, if_pos rfl, if_pos hlast, if_pos h3]; ring
          · have h3 : ¬ ((i.succ.succ.val = 0 ∧ i.succ.succ.val = 0) ∨
                (i.succ.succ.val + 1 = n + 4 ∧ i.succ.succ.val + 1 = n + 4)) := by
              simp only [Fin.val_succ]; omega
            rw [if_pos rfl, if_pos rfl, if_neg hlast, if_neg h3]; ring
        · have hijv : i.val ≠ j.val := fun h => hij (Fin.ext h)
          have hne : i.succ.succ ≠ j.succ.succ :=
            fun h => hij (Fin.succ_injective _ (Fin.succ_injective _ h))
          have h3 : ¬ ((i.succ.succ.val = 0 ∧ j.succ.succ.val = 0) ∨
              (i.succ.succ.val + 1 = n + 4 ∧ j.succ.succ.val + 1 = n + 4)) := by
            simp only [Fin.val_succ]; omega
          rw [if_neg hne, if_neg hij, if_neg h3]
          by_cases h1 : i.val + 1 = j.val ∨ j.val + 1 = i.val
          · have h1' : i.succ.succ.val + 1 = j.succ.succ.val ∨
                j.succ.succ.val + 1 = i.succ.succ.val := by
              simp only [Fin.val_succ]; omega
            rw [if_pos h1', if_pos h1]; ring
          · have h1' : ¬ (i.succ.succ.val + 1 = j.succ.succ.val ∨
                j.succ.succ.val + 1 = i.succ.succ.val) := by
              simp only [Fin.val_succ]; omega
            rw [if_neg h1', if_neg h1]; ring
      rw [hb00, hsub1]
      simp
    rw [h00, h01, hsub0, hcol]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ]
    ring
  rw [hexp, det_tridiagRight_two_eq (n + 1), det_tridiagRight_two_eq n]
  rw [show chebU (n + 4) x = x * chebU (n + 3) x - chebU (n + 2) x from rfl,
      show chebU (n + 3) x = x * chebU (n + 2) x - chebU (n + 1) x from rfl,
      show chebU (n + 2) x = x * chebU (n + 1) x - chebU n x from rfl]
  ring

lemma chebU_r_add_inv (n : ℕ) {r : ℝ} (hr : r ≠ 0) :
    (r - r⁻¹) * chebU n (r + r⁻¹) = r ^ (n + 1) - r⁻¹ ^ (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · simp [chebU]
    · simp only [chebU]
      ring
    · have h1 := ih (n + 1) (by omega)
      have h2 := ih n (by omega)
      rw [chebU]
      have heq : (r - r⁻¹) * ((r + r⁻¹) * chebU (n + 1) (r + r⁻¹) - chebU n (r + r⁻¹)) =
          (r + r⁻¹) * ((r - r⁻¹) * chebU (n + 1) (r + r⁻¹)) - (r - r⁻¹) * chebU n (r + r⁻¹) := by
        ring
      rw [heq, h1, h2]
      have hinv : r * r⁻¹ = 1 := mul_inv_cancel₀ hr
      have hp1 : r ^ (n + 3) = r ^ (n + 2) * r := pow_succ _ _
      have hp2 : r⁻¹ ^ (n + 3) = r⁻¹ ^ (n + 2) * r⁻¹ := pow_succ _ _
      have hp3 : r ^ (n + 2) = r ^ (n + 1) * r := pow_succ _ _
      have hp4 : r⁻¹ ^ (n + 2) = r⁻¹ ^ (n + 1) * r⁻¹ := pow_succ _ _
      rw [show n + 2 + 1 = n + 3 from rfl, hp1, hp2, hp3, hp4]
      linear_combination (r ^ (n + 1) - r⁻¹ ^ (n + 1)) * hinv

noncomputable def phi (k : ℕ) (r : ℝ) : ℝ :=
  r ^ (2 * k - 1) * (r - 5 / (r + r⁻¹)) ^ 2 -
    r⁻¹ ^ (2 * k - 1) * (r⁻¹ - 5 / (r + r⁻¹)) ^ 2

lemma det_broom_phi {k : ℕ} (hk : 2 ≤ k) {r : ℝ} (hr : 1 < r) :
    (r - r⁻¹) * ((broomGraph (2 * k)).adjMatrix ℝ).charpoly.eval (r + r⁻¹) =
      (r + r⁻¹) ^ 10 * phi k r := by
  have hr0 : r ≠ 0 := by linarith
  have hx0 : r + r⁻¹ ≠ 0 := by positivity
  rw [Matrix.eval_charpoly, det_broom_eq_det_pEff (by omega) hx0]
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show 4 ≤ 2 * k by omega)
  have h2k : 2 * k = n + 4 := by omega
  rw [h2k, det_pEff_eq]
  have h1 := chebU_r_add_inv (n + 4) hr0
  have h2 := chebU_r_add_inv (n + 3) hr0
  have h3 := chebU_r_add_inv (n + 2) hr0
  have h2k1 : (2 * k - 1 : ℕ) = n + 3 := by omega
  dsimp [phi]
  rw [h2k1]
  have hU : (r - r⁻¹) * (chebU (n + 4) (r + r⁻¹) - 2 * (5 / (r + r⁻¹)) * chebU (n + 3) (r + r⁻¹) +
      (5 / (r + r⁻¹)) ^ 2 * chebU (n + 2) (r + r⁻¹)) =
      r ^ (n + 3) * (r - 5 / (r + r⁻¹)) ^ 2 - r⁻¹ ^ (n + 3) * (r⁻¹ - 5 / (r + r⁻¹)) ^ 2 := by
    calc
      (r - r⁻¹) * (chebU (n + 4) (r + r⁻¹) - 2 * (5 / (r + r⁻¹)) * chebU (n + 3) (r + r⁻¹) +
          (5 / (r + r⁻¹)) ^ 2 * chebU (n + 2) (r + r⁻¹))
          = (r - r⁻¹) * chebU (n + 4) (r + r⁻¹) - 2 * (5 / (r + r⁻¹)) * ((r - r⁻¹) * chebU (n + 3) (r + r⁻¹)) +
            (5 / (r + r⁻¹)) ^ 2 * ((r - r⁻¹) * chebU (n + 2) (r + r⁻¹)) := by ring
      _ = (r ^ (n + 5) - r⁻¹ ^ (n + 5)) - 2 * (5 / (r + r⁻¹)) * (r ^ (n + 4) - r⁻¹ ^ (n + 4)) +
            (5 / (r + r⁻¹)) ^ 2 * (r ^ (n + 3) - r⁻¹ ^ (n + 3)) := by rw [h1, h2, h3]
      _ = r ^ (n + 3) * (r - 5 / (r + r⁻¹)) ^ 2 - r⁻¹ ^ (n + 3) * (r⁻¹ - 5 / (r + r⁻¹)) ^ 2 := by
            rw [show n + 5 = (n + 3) + 2 by omega, show n + 4 = (n + 3) + 1 by omega]
            rw [pow_add, pow_add, pow_add, pow_add]
            ring
  calc
    (r - r⁻¹) * ((chebU (n + 4) (r + r⁻¹) - 2 * (5 / (r + r⁻¹)) * chebU (n + 3) (r + r⁻¹) +
        (5 / (r + r⁻¹)) ^ 2 * chebU (n + 2) (r + r⁻¹)) * (r + r⁻¹) ^ 10)
        = (r + r⁻¹) ^ 10 * ((r - r⁻¹) * (chebU (n + 4) (r + r⁻¹) -
            2 * (5 / (r + r⁻¹)) * chebU (n + 3) (r + r⁻¹) +
            (5 / (r + r⁻¹)) ^ 2 * chebU (n + 2) (r + r⁻¹))) := by ring
    _ = (r + r⁻¹) ^ 10 * (r ^ (n + 3) * (r - 5 / (r + r⁻¹)) ^ 2 -
            r⁻¹ ^ (n + 3) * (r⁻¹ - 5 / (r + r⁻¹)) ^ 2) := by rw [hU]

/-! ### Part 3: Sign changes of `Φ` near `r = 2`, IVT roots, and exponential gap bound -/

lemma one_sub_mul_le_pow {t : ℝ} (_ht0 : 0 ≤ t) (ht1 : t ≤ 1) (n : ℕ) :
    1 - n * t ≤ (1 - t) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hnn : 0 ≤ 1 - t := by linarith
    have hmul : (1 - t) ^ (n + 1) = (1 - t) ^ n * (1 - t) := pow_succ _ _
    rw [hmul]
    have h1 : (1 - (n : ℝ) * t) * (1 - t) ≤ (1 - t) ^ n * (1 - t) :=
      mul_le_mul_of_nonneg_right ih hnn
    have h2 : 1 - ((n + 1 : ℕ) : ℝ) * t ≤ (1 - (n : ℝ) * t) * (1 - t) := by
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg t)]
    linarith

lemma phi_two_neg {k : ℕ} (_hk : 2 ≤ k) : phi k 2 < 0 := by
  dsimp [phi]
  have h5 : (5 : ℝ) / (2 + 2⁻¹) = 2 := by norm_num
  rw [h5, sub_self, sq, mul_zero, mul_zero, zero_sub]
  have h2 : ((2 : ℝ)⁻¹ - 2) ^ 2 = 9 / 4 := by norm_num
  rw [h2, neg_lt_zero]
  positivity

lemma phi_right_pos {k : ℕ} (hk : 8 ≤ k) :
    let δ : ℝ := 16 / (4 : ℝ) ^ k
    phi k (2 + δ) > 0 := by
  intro δ
  have h4k : (4 : ℝ) ^ k ≥ 65536 := by
    calc
      (4 : ℝ) ^ k ≥ (4 : ℝ) ^ 8 := by gcongr; norm_num
      _ = 65536 := by norm_num
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 / 4096 := by
    dsimp [δ]
    rw [div_le_iff₀ (by positivity)]
    linarith
  set r : ℝ := 2 + δ
  have hr2 : 2 < r := by linarith
  have hr3 : r ≤ 3 := by linarith
  have hr0 : 0 < r := by linarith
  have hinv_id : r * r⁻¹ = 1 := mul_inv_cancel₀ hr0.ne'
  have hx_ge : (5 / 2 : ℝ) ≤ r + r⁻¹ := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hinv1 : (1 / 3 : ℝ) ≤ r⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hr0]
    linarith
  have hinv2 : r⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div, div_le_iff₀ hr0]
    linarith
  have hterm2_sq : (r⁻¹ - 5 / (r + r⁻¹)) ^ 2 ≤ 4 := by
    have hx1 : 5 / (r + r⁻¹) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hx0 : 0 ≤ 5 / (r + r⁻¹) := by positivity
    nlinarith
  have h2k_pow : (2 : ℝ) ^ (2 * k - 1) = (4 : ℝ) ^ k / 2 := by
    have hmul : (2 : ℝ) ^ (2 * k - 1) * 2 = (4 : ℝ) ^ k := by
      rw [← pow_succ, show 2 * k - 1 + 1 = 2 * k by omega, pow_mul]
      norm_num
    linarith
  have hr_pow : r ^ (2 * k - 1) ≥ (4 : ℝ) ^ k / 2 := by
    calc
      r ^ (2 * k - 1) ≥ 2 ^ (2 * k - 1) := pow_le_pow_left₀ (by norm_num) hr2.le _
      _ = (4 : ℝ) ^ k / 2 := h2k_pow
  have hrinv_pow : r⁻¹ ^ (2 * k - 1) ≤ 2 / (4 : ℝ) ^ k := by
    have hle : r⁻¹ ≤ (2 : ℝ)⁻¹ := by
      rw [inv_eq_one_div, inv_eq_one_div, div_le_div_iff_of_pos_left (by norm_num) hr0 (by norm_num)]
      exact hr2.le
    calc
      r⁻¹ ^ (2 * k - 1) ≤ ((2 : ℝ)⁻¹) ^ (2 * k - 1) := pow_le_pow_left₀ (by positivity) hle _
      _ = (2 ^ (2 * k - 1))⁻¹ := inv_pow 2 _
      _ = ((4 : ℝ) ^ k / 2)⁻¹ := by rw [h2k_pow]
      _ = 2 / (4 : ℝ) ^ k := by ring
  have hdiff : 4 / 5 * δ ≤ r - 5 / (r + r⁻¹) := by
    have hxpos : 0 < r + r⁻¹ := by positivity
    have hid : r - 5 / (r + r⁻¹) = r * (r ^ 2 - 4) / (r ^ 2 + 1) := by
      field_simp [hr0.ne', hxpos.ne']
      ring
    rw [hid, le_div_iff₀ (by positivity)]
    have hsq : 4 * δ ≤ r ^ 2 - 4 := by dsimp [r]; nlinarith
    have hden : r ^ 2 + 1 ≤ 10 := by nlinarith
    nlinarith
  have hdiff_sq : 16 / 25 * δ ^ 2 ≤ (r - 5 / (r + r⁻¹)) ^ 2 := by nlinarith
  have ht1 : 80 / (4 : ℝ) ^ k < r ^ (2 * k - 1) * (r - 5 / (r + r⁻¹)) ^ 2 := by
    have h1 : (4 : ℝ) ^ k / 2 * (16 / 25 * δ ^ 2) ≤ r ^ (2 * k - 1) * (r - 5 / (r + r⁻¹)) ^ 2 :=
      mul_le_mul hr_pow hdiff_sq (by positivity) (by positivity)
    have h4k0 : (4 : ℝ) ^ k ≠ 0 := by positivity
    have h2 : (4 : ℝ) ^ k / 2 * (16 / 25 * δ ^ 2) = (2048 / 25 : ℝ) / (4 : ℝ) ^ k := by
      dsimp [δ]; field_simp [h4k0]; ring
    rw [h2] at h1
    have h3 : (80 : ℝ) / (4 : ℝ) ^ k < (2048 / 25 : ℝ) / (4 : ℝ) ^ k :=
      div_lt_div_of_pos_right (by norm_num) (by positivity)
    linarith
  have ht2 : r⁻¹ ^ (2 * k - 1) * (r⁻¹ - 5 / (r + r⁻¹)) ^ 2 ≤ 8 / (4 : ℝ) ^ k := by
    have h1 : r⁻¹ ^ (2 * k - 1) * (r⁻¹ - 5 / (r + r⁻¹)) ^ 2 ≤ 2 / (4 : ℝ) ^ k * 4 :=
      mul_le_mul hrinv_pow hterm2_sq (by positivity) (by positivity)
    rw [show 2 / (4 : ℝ) ^ k * 4 = 8 / (4 : ℝ) ^ k by ring] at h1
    exact h1
  have h_gap : (8 : ℝ) / (4 : ℝ) ^ k < 80 / (4 : ℝ) ^ k :=
    div_lt_div_of_pos_right (by norm_num) (by positivity)
  dsimp [phi]
  linarith

lemma two_pow_ge_add_one (j : ℕ) : (j : ℝ) + 1 ≤ (2 : ℝ) ^ j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [pow_succ']
    push_cast at ih ⊢
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast Nat.one_le_two_pow (n := j)
    linarith

lemma phi_left_pos {k : ℕ} (hk : 8 ≤ k) :
    let δ : ℝ := 16 / (4 : ℝ) ^ k
    phi k (2 - δ) > 0 := by
  intro δ
  have h4k : (4 : ℝ) ^ k ≥ 65536 := by
    calc
      (4 : ℝ) ^ k ≥ (4 : ℝ) ^ 8 := by gcongr; norm_num
      _ = 65536 := by norm_num
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 / 4096 := by
    dsimp [δ]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hk_bound : ((2 * k - 1 : ℕ) : ℝ) * (δ / 2) ≤ 1 / 2 := by
    have hk_le : (2 * k - 1 : ℝ) ≤ (2 : ℝ) ^ k := by
      have h1 : ((k - 1 : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (k - 1) := two_pow_ge_add_one (k - 1)
      rw [Nat.cast_sub (by omega), Nat.cast_one] at h1
      have h2 : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
        rw [← pow_succ', show (k - 1) + 1 = k by omega]
      linarith
    have hcalc : (2 : ℝ) ^ k / (4 : ℝ) ^ k ≤ 1 / 256 := by
      have hdiv : (2 : ℝ) ^ k / (4 : ℝ) ^ k = (1 / 2 : ℝ) ^ k := by
        rw [div_pow, one_pow, show (4 : ℝ) ^ k = (2 * 2) ^ k by norm_num, mul_pow]
        have h20 : (2 : ℝ) ^ k ≠ 0 := by positivity
        field_simp [h20]
      rw [hdiv]
      calc
        (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ 8 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
        _ = 1 / 256 := by norm_num
    have hnat : ((2 * k - 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    have hmul : (2 : ℝ) ^ k * (δ / 2) = 8 * ((2 : ℝ) ^ k / (4 : ℝ) ^ k) := by
      dsimp [δ]; ring
    nlinarith
  set r : ℝ := 2 - δ
  have hr15 : (3 / 2 : ℝ) ≤ r := by linarith
  have hr2 : r < 2 := by linarith
  have hr_factor : r = 2 * (1 - δ / 2) := by dsimp [r]; ring
  have hbern : 1 / 2 ≤ (1 - δ / 2) ^ (2 * k - 1) := by
    have h := one_sub_mul_le_pow (t := δ / 2) (by linarith) (by linarith) (2 * k - 1)
    linarith
  have h2k_pow : (2 : ℝ) ^ (2 * k - 1) = (4 : ℝ) ^ k / 2 := by
    have hmul : (2 : ℝ) ^ (2 * k - 1) * 2 = (4 : ℝ) ^ k := by
      rw [← pow_succ, show 2 * k - 1 + 1 = 2 * k by omega, pow_mul]
      norm_num
    linarith
  have hr_pow : r ^ (2 * k - 1) ≥ (4 : ℝ) ^ k / 4 := by
    rw [hr_factor, mul_pow, h2k_pow]
    nlinarith
  have hrinv_pow : r⁻¹ ^ (2 * k - 1) ≤ 4 / (4 : ℝ) ^ k := by
    rw [inv_pow, inv_eq_one_div, div_le_iff₀ (by positivity)]
    have h1 : (4 : ℝ) ^ k / 4 * (4 / (4 : ℝ) ^ k) = 1 := by
      have hp : (4 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [hp]
    have h2 : (4 : ℝ) ^ k / 4 * (4 / (4 : ℝ) ^ k) ≤ r ^ (2 * k - 1) * (4 / (4 : ℝ) ^ k) :=
      mul_le_mul_of_nonneg_right hr_pow (by positivity)
    linarith
  have hr0 : 0 < r := by linarith
  have hinv_id : r * r⁻¹ = 1 := mul_inv_cancel₀ hr0.ne'
  have hinv1 : 1 / 2 ≤ r⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hr0]
    linarith
  have hinv2 : r⁻¹ ≤ 2 / 3 := by
    rw [inv_eq_one_div, div_le_iff₀ hr0]
    linarith
  have hterm2_sq : (r⁻¹ - 5 / (r + r⁻¹)) ^ 2 ≤ 4 := by
    have hx_le : r + r⁻¹ ≤ 5 / 2 + 1 / 6 := by linarith
    have hx_ge : (2 : ℝ) ≤ r + r⁻¹ := by
      nlinarith [sq_nonneg (r - 1)]
    have hx1 : 5 / (r + r⁻¹) ≤ 5 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hx0 : 0 ≤ 5 / (r + r⁻¹) := by positivity
    nlinarith
  have hdiff : δ ≤ 5 / (r + r⁻¹) - r := by
    have hxpos : 0 < r + r⁻¹ := by positivity
    have hid : 5 / (r + r⁻¹) - r = r * (4 - r ^ 2) / (r ^ 2 + 1) := by
      field_simp [hr0.ne', hxpos.ne']
      ring
    rw [hid, le_div_iff₀ (by positivity)]
    have hsq : 3 * δ ≤ 4 - r ^ 2 := by dsimp [r]; nlinarith
    have hden : r ^ 2 + 1 ≤ 5 := by nlinarith
    nlinarith
  have hdiff_sq : δ ^ 2 ≤ (r - 5 / (r + r⁻¹)) ^ 2 := by nlinarith
  have ht1 : 60 / (4 : ℝ) ^ k < r ^ (2 * k - 1) * (r - 5 / (r + r⁻¹)) ^ 2 := by
    have h1 : (4 : ℝ) ^ k / 4 * δ ^ 2 ≤ r ^ (2 * k - 1) * (r - 5 / (r + r⁻¹)) ^ 2 :=
      mul_le_mul hr_pow hdiff_sq (by positivity) (by positivity)
    have h4k0 : (4 : ℝ) ^ k ≠ 0 := by positivity
    have h2 : (4 : ℝ) ^ k / 4 * δ ^ 2 = 64 / (4 : ℝ) ^ k := by
      dsimp [δ]; field_simp [h4k0]; ring
    rw [h2] at h1
    have h3 : (60 : ℝ) / (4 : ℝ) ^ k < 64 / (4 : ℝ) ^ k :=
      div_lt_div_of_pos_right (by norm_num) (by positivity)
    linarith
  have ht2 : r⁻¹ ^ (2 * k - 1) * (r⁻¹ - 5 / (r + r⁻¹)) ^ 2 ≤ 16 / (4 : ℝ) ^ k := by
    have h1 : r⁻¹ ^ (2 * k - 1) * (r⁻¹ - 5 / (r + r⁻¹)) ^ 2 ≤ 4 / (4 : ℝ) ^ k * 4 :=
      mul_le_mul hrinv_pow hterm2_sq (by positivity) (by positivity)
    rw [show 4 / (4 : ℝ) ^ k * 4 = 16 / (4 : ℝ) ^ k by ring] at h1
    exact h1
  have h_gap : (16 : ℝ) / (4 : ℝ) ^ k < 60 / (4 : ℝ) ^ k :=
    div_lt_div_of_pos_right (by norm_num) (by positivity)
  dsimp [phi]
  linarith

lemma exp_gap_bound (m : ℕ) (hm : 5 ≤ m) :
    32 / (16 : ℝ) ^ m < Real.exp (-(((4 * m + 10 : ℕ) : ℝ) / 4)) := by
  rw [Real.exp_neg, inv_eq_one_div, lt_div_iff₀ (by positivity)]
  have hexp_le : Real.exp (((4 * m + 10 : ℕ) : ℝ) / 4) ≤ Real.exp ((m : ℝ) + 3) := by
    apply Real.exp_le_exp.mpr
    push_cast
    linarith
  have hexp3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp_pow : Real.exp ((m : ℝ) + 3) = Real.exp 1 ^ m * Real.exp 1 ^ 3 := by
    rw [Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    simp [mul_one, mul_comm]
  have hpow3 : Real.exp 1 ^ m * Real.exp 1 ^ 3 < 3 ^ m * 27 := by
    have h1 : Real.exp 1 ^ m ≤ 3 ^ m := pow_le_pow_left₀ (Real.exp_pos 1).le hexp3.le m
    have h2 : Real.exp 1 ^ 3 < 3 ^ 3 := pow_lt_pow_left₀ hexp3 (Real.exp_pos 1).le (by norm_num)
    have hpos : 0 < Real.exp 1 ^ m := pow_pos (Real.exp_pos 1) m
    nlinarith
  have h16_3 : 864 * (3 : ℝ) ^ m < (16 : ℝ) ^ m := by
    clear hexp_le hexp_pow hpow3
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm' ih =>
      rw [pow_succ', pow_succ']
      have hpos : 0 < (3 : ℝ) ^ m := by positivity
      linarith
  have hlt : Real.exp (((4 * m + 10 : ℕ) : ℝ) / 4) < 27 * (3 : ℝ) ^ m := by linarith
  have hmul : (32 / (16 : ℝ) ^ m) * Real.exp (((4 * m + 10 : ℕ) : ℝ) / 4) <
      (32 / (16 : ℝ) ^ m) * (27 * (3 : ℝ) ^ m) :=
    mul_lt_mul_of_pos_left hlt (by positivity)
  have heq : (32 / (16 : ℝ) ^ m) * (27 * (3 : ℝ) ^ m) = 864 * (3 : ℝ) ^ m / (16 : ℝ) ^ m := by
    ring
  have hlt1 : 864 * (3 : ℝ) ^ m / (16 : ℝ) ^ m < 1 := (div_lt_one (by positivity)).mpr h16_3
  linarith

lemma main_proof : ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ n ≥ N, ∃ (T : SimpleGraph (Fin n))
    (_ : DecidableRel T.Adj), T.IsTree ∧ ∃ a b : ℝ, a ≠ b ∧
      (T.adjMatrix ℝ).charpoly.eval a = 0 ∧ (T.adjMatrix ℝ).charpoly.eval b = 0 ∧
      |a - b| < Real.exp (-(c * n)) := by
  refine ⟨1 / 4, by norm_num, fun N => ?_⟩
  let m := max N 5
  have hm5 : 5 ≤ m := le_max_right N 5
  let k := 2 * m
  have hk8 : 8 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  refine ⟨2 * k + 10, by have := le_max_left N 5; omega,
    broomGraph (2 * k), inferInstance, broomGraph_isTree (by omega), ?_⟩
  let f : ℝ → ℝ := fun r => ((broomGraph (2 * k)).adjMatrix ℝ).charpoly.eval (r + r⁻¹)
  have hf_cont : ContinuousOn f (Set.Icc (3 / 2) (5 / 2)) := by
    have h_inv : ContinuousOn (fun r : ℝ => r + r⁻¹) (Set.Icc (3 / 2) (5 / 2)) :=
      continuousOn_id.add (continuousOn_inv₀.mono fun r hr => ne_of_gt (by linarith [hr.1]))
    exact (((broomGraph (2 * k)).adjMatrix ℝ).charpoly.continuous).comp_continuousOn h_inv
  let δ : ℝ := 16 / (4 : ℝ) ^ k
  have h4k : (4 : ℝ) ^ k ≥ 65536 := by
    calc
      (4 : ℝ) ^ k ≥ (4 : ℝ) ^ 8 := by gcongr; norm_num
      _ = 65536 := by norm_num
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 / 4096 := by dsimp [δ]; rw [div_le_iff₀ (by positivity)]; linarith
  have hsign : ∀ r : ℝ, 1 < r →
      (phi k r < 0 → f r < 0) ∧ (0 < phi k r → 0 < f r) := by
    intro r hr
    have hd := det_broom_phi hk2 hr
    have h1 : 0 < r - r⁻¹ := by
      have hr0 : 0 < r := by linarith
      rw [sub_pos, inv_eq_one_div, div_lt_iff₀ hr0]
      nlinarith
    have h2 : 0 < (r + r⁻¹) ^ 10 := by positivity
    constructor
    · intro hneg
      have hmul : (r - r⁻¹) * f r < 0 := by
        dsimp [f]; rw [hd]; exact mul_neg_of_pos_of_neg h2 hneg
      exact neg_of_mul_neg_right hmul h1.le
    · intro hpos
      have hmul : 0 < (r - r⁻¹) * f r := by
        dsimp [f]; rw [hd]; exact mul_pos h2 hpos
      exact pos_of_mul_pos_right hmul h1.le
  have hf2_neg : f 2 < 0 := (hsign 2 (by norm_num)).1 (phi_two_neg hk2)
  have hfl_pos : 0 < f (2 - δ) := (hsign (2 - δ) (by linarith)).2 (phi_left_pos hk8)
  have hfr_pos : 0 < f (2 + δ) := (hsign (2 + δ) (by linarith)).2 (phi_right_pos hk8)
  have h_left_sub : Set.Icc (2 - δ) 2 ⊆ Set.Icc (3 / 2 : ℝ) (5 / 2) :=
    fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have h_right_sub : Set.Icc 2 (2 + δ) ⊆ Set.Icc (3 / 2 : ℝ) (5 / 2) :=
    fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hivt1 : (0 : ℝ) ∈ (fun r => -f r) '' Set.Icc (2 - δ) 2 :=
    intermediate_value_Icc (by linarith) (hf_cont.mono h_left_sub).neg
      ⟨show -f (2 - δ) ≤ 0 by linarith, show 0 ≤ -f 2 by linarith⟩
  obtain ⟨r₁, hr1_mem, hr1_eq⟩ := hivt1
  have hf_r1 : f r₁ = 0 := by linarith
  have hivt2 : (0 : ℝ) ∈ f '' Set.Icc 2 (2 + δ) :=
    intermediate_value_Icc (by linarith) (hf_cont.mono h_right_sub)
      ⟨show f 2 ≤ 0 by linarith, show 0 ≤ f (2 + δ) by linarith⟩
  obtain ⟨r₂, hr2_mem, hr2_eq⟩ := hivt2
  have hr1_lt_2 : r₁ < 2 := by
    rcases lt_or_eq_of_le hr1_mem.2 with hlt | heq
    · exact hlt
    · rw [heq] at hf_r1; linarith
  have hr2_gt_2 : 2 < r₂ := by
    rcases lt_or_eq_of_le hr2_mem.1 with hlt | heq
    · exact hlt
    · rw [← heq] at hr2_eq; linarith
  have hr1_pos : 0 < r₁ := by linarith [hr1_mem.1]
  have hr2_pos : 0 < r₂ := by linarith
  have hdiff : (r₂ + r₂⁻¹) - (r₁ + r₁⁻¹) = (r₂ - r₁) * (1 - 1 / (r₁ * r₂)) := by
    field_simp [hr1_pos.ne', hr2_pos.ne']
    ring
  have hprod : 1 < r₁ * r₂ := by nlinarith [hr1_mem.1, hr2_mem.1]
  have hfac_pos : 0 < 1 - 1 / (r₁ * r₂) := by
    rw [sub_pos, div_lt_one (by positivity)]; exact hprod
  have hpos_diff : 0 < (r₂ + r₂⁻¹) - (r₁ + r₁⁻¹) := by
    rw [hdiff]; exact mul_pos (by linarith) hfac_pos
  refine ⟨r₁ + r₁⁻¹, r₂ + r₂⁻¹, by linarith, hf_r1, hr2_eq, ?_⟩
  have hfac_lt1 : 1 - 1 / (r₁ * r₂) < 1 := by
    rw [sub_lt_self_iff]; positivity
  have hlt_r : (r₂ + r₂⁻¹) - (r₁ + r₁⁻¹) < r₂ - r₁ := by
    rw [hdiff]
    nlinarith
  have h_abs : |(r₁ + r₁⁻¹) - (r₂ + r₂⁻¹)| < 2 * δ := by
    rw [abs_sub_comm, abs_of_pos hpos_diff]
    linarith [hr1_mem.1, hr2_mem.2]
  have h2δ : 2 * δ = 32 / (16 : ℝ) ^ m := by
    dsimp [δ]
    rw [show (4 : ℝ) ^ k = (16 : ℝ) ^ m by
      rw [show k = 2 * m from rfl, pow_mul]; norm_num]
    ring
  have hexp := exp_gap_bound m hm5
  have hcast : -((1 / 4 : ℝ) * ((2 * k + 10 : ℕ) : ℝ)) = -(((4 * m + 10 : ℕ) : ℝ) / 4) := by
    push_cast [show 2 * k = 4 * m by omega]
    ring
  rw [hcast]
  linarith [h_abs, h2δ, hexp]

end OMAMO162909

theorem OMA.solution : type_of% @OMA.S_mo_162909.main :=
  OMAMO162909.main_proof