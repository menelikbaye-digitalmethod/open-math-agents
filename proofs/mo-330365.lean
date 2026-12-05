import OMAStatements.S_mo_330365

/-!
# Proof of mo-330365 (Part a)

We establish the upper bound
`#{π ∈ S_n : rank(A(π)) ≤ r} ≤ ∑_{b = 1}^{min(n, 2r + 1)} C(n - 1, b - 1) * b!`
for all `n ≥ 1` and `r : ℕ`.

1. **Matrix reduction (`diffMat`)**: Forming row differences `D_row`, permuting columns by `π⁻¹`,
   and taking column differences `D_col` yields an `(n - 1) × n` matrix `C(π)` with
   `rank(C(π)) ≤ rank(A(π))` and exact entries
   `C(π)_{i, x} = -[x = π(i)] + [x = π(i + 1) + 1]`.
2. **Breakpoint bound (`card_breakSet_le_two_mul_rank`)**: Letting `G(π)` be the set of
   breakpoints `i : Fin (n - 1)` with `π(i + 1) + 1 ≠ π(i)`, the kernel of the row-combination
   map `(G(π) → ℝ) → (Fin n → ℝ)` is determined by one minimum element per directed cycle of the
   partially injective predecessor map on `G(π)`. Since every cycle has length at least `2`,
   `2 * dim(ker) ≤ |G(π)|`, so rank-nullity gives `|G(π)| ≤ 2 * rank(C(π)) ≤ 2 * rank(A(π))`.
3. **Fiber encoding (`card_filter_breakSet_le_factorial`)**: For a fixed breakpoint set `G`,
   the endpoints `E_G = G ∪ {n - 1}` split `Fin n` into `b = |G| + 1` descending blocks where
   `π(x) = π(e(blk x)) + (e(blk x) - x)`. Disjointness of block images implies
   `π(x) < π(e m) ↔ π(e(blk x)) < π(e m)`, so the relative order `Tuple.sort (π ∘ e)` uniquely
   determines `π` on the fiber `{π : G(π) = G}`, bounding each fiber by `b!`.
-/

namespace OMA.P_mo_330365

open OMA.S_mo_330365 Finset

private def i0 {n : ℕ} (i : Fin (n - 1)) : Fin n :=
  ⟨i.val, by omega⟩

private def i1 {n : ℕ} (i : Fin (n - 1)) : Fin n :=
  ⟨i.val + 1, by omega⟩

private lemma i0_inj {n : ℕ} : Function.Injective (@i0 n) := by
  intro a b h
  have hv : (i0 a).val = (i0 b).val := congrArg Fin.val h
  exact Fin.ext hv

private lemma i1_inj {n : ℕ} : Function.Injective (@i1 n) := by
  intro a b h
  have hv : a.val + 1 = b.val + 1 := congrArg Fin.val h
  exact Fin.ext (by omega)

private lemma i0_ne_i1 {n : ℕ} (i : Fin (n - 1)) : i0 i ≠ i1 i := by
  intro h
  have hv : i.val = i.val + 1 := congrArg Fin.val h
  omega

/-- Row-difference matrix `(D_row * M) i j = M (i + 1) j - M i j`. -/
private def dRow (n : ℕ) : Matrix (Fin (n - 1)) (Fin n) ℝ :=
  fun i k => (if k = i1 i then (1 : ℝ) else 0) - (if k = i0 i then 1 else 0)

/-- Column-permutation matrix `(M * pMat π) i x = M i (π.symm x)`. -/
private def pMat {n : ℕ} (π : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun j x => if j = π.symm x then (1 : ℝ) else 0

/-- Column-difference matrix taking column `x` minus column `x - 1` (with column `-1` zero). -/
private def dCol (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun y x => (if y = x then (1 : ℝ) else 0) - (if y.val + 1 = x.val then 1 else 0)

/-- The reduced `(n - 1) × n` matrix `C(π) = D_row * A(π) * P_π * D_col`. -/
private noncomputable def diffMat {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Matrix (Fin (n - 1)) (Fin n) ℝ :=
  dRow n * permMatrix π * pMat π * dCol n

private lemma dRow_mul_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin (n - 1)) (j : Fin n) :
    (dRow n * M) i j = M (i1 i) j - M (i0 i) j := by
  rw [Matrix.mul_apply]
  simp only [dRow, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ,
    ↓reduceIte]

private lemma mul_pMat_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (π : Equiv.Perm (Fin n)) (i : Fin m) (x : Fin n) :
    (M * pMat π) i x = M i (π.symm x) := by
  rw [Matrix.mul_apply]
  simp only [pMat, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]

private lemma mul_dCol_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (x : Fin n) :
    (M * dCol n) i x =
      M i x - if h : 0 < x.val then M i ⟨x.val - 1, by omega⟩ else 0 := by
  rw [Matrix.mul_apply]
  simp only [dCol, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
    ↓reduceIte]
  congr 1
  split_ifs with h
  · have hpred : ∀ y : Fin n, (y.val + 1 = x.val) ↔ y = ⟨x.val - 1, by omega⟩ := by
      intro y
      constructor
      · intro hy
        exact Fin.ext (by change y.val = x.val - 1; omega)
      · intro hy
        have hv : y.val = x.val - 1 := congrArg Fin.val hy
        omega
    simp only [hpred, sum_ite_eq', mem_univ, ↓reduceIte]
  · apply sum_eq_zero
    intro y _
    split_ifs with hy
    · omega
    · rfl

private lemma midMat_apply {n : ℕ} (π : Equiv.Perm (Fin n))
    (i : Fin (n - 1)) (x : Fin n) :
    (dRow n * permMatrix π * pMat π) i x =
      if π (i0 i) < π (i1 i) then
        if π (i0 i) ≤ x ∧ x ≤ π (i1 i) then (-1 : ℝ) else 0
      else
        if π (i1 i) < x ∧ x < π (i0 i) then 1 else 0 := by
  rw [mul_pMat_apply, dRow_mul_apply]
  set j : Fin n := π.symm x
  have hπj : π j = x := π.apply_symm_apply x
  have hne : π (i0 i) ≠ π (i1 i) := fun h => i0_ne_i1 i (π.injective h)
  have hxu : x = π (i0 i) ↔ j = i0 i := by
    rw [← hπj]
    exact π.injective.eq_iff
  have hxv : x = π (i1 i) ↔ j = i1 i := by
    rw [← hπj]
    exact π.injective.eq_iff
  have hi0 : (i0 i).val = i.val := rfl
  have hi1 : (i1 i).val = i.val + 1 := rfl
  simp only [permMatrix, hπj, Fin.le_def, Fin.lt_def]
  have hne_val : (π (i0 i)).val ≠ (π (i1 i)).val := fun h => hne (Fin.ext h)
  by_cases h1 : j.val < i.val
  · have hj0 : j ≠ i0 i := fun h => by have := congrArg Fin.val h; omega
    have hj1 : j ≠ i1 i := fun h => by have := congrArg Fin.val h; omega
    have hxu' : x.val ≠ (π (i0 i)).val := fun h => hj0 (hxu.mp (Fin.ext h))
    have hxv' : x.val ≠ (π (i1 i)).val := fun h => hj1 (hxv.mp (Fin.ext h))
    split_ifs <;> first | (norm_num; done) | (exfalso; omega)
  · by_cases h2 : j.val = i.val
    · have hj0 : j = i0 i := Fin.ext (by omega)
      have hxu' : x = π (i0 i) := hxu.mpr hj0
      subst hxu'
      split_ifs <;> first | (norm_num; done) | (exfalso; omega)
    · by_cases h3 : j.val = i.val + 1
      · have hj1 : j = i1 i := Fin.ext (by omega)
        have hxv' : x = π (i1 i) := hxv.mpr hj1
        subst hxv'
        split_ifs <;> first | (norm_num; done) | (exfalso; omega)
      · have hj0 : j ≠ i0 i := fun h => by have := congrArg Fin.val h; omega
        have hj1 : j ≠ i1 i := fun h => by have := congrArg Fin.val h; omega
        have hxu' : x.val ≠ (π (i0 i)).val := fun h => hj0 (hxu.mp (Fin.ext h))
        have hxv' : x.val ≠ (π (i1 i)).val := fun h => hj1 (hxv.mp (Fin.ext h))
        split_ifs <;> first | (norm_num; done) | (exfalso; omega)

private lemma diffMat_apply {n : ℕ} (π : Equiv.Perm (Fin n))
    (i : Fin (n - 1)) (x : Fin n) :
    diffMat π i x =
      (if x = π (i0 i) then (-1 : ℝ) else 0) +
      (if x.val = (π (i1 i)).val + 1 then 1 else 0) := by
  unfold diffMat
  rw [mul_dCol_apply, midMat_apply]
  have hne : π (i0 i) ≠ π (i1 i) := fun h => i0_ne_i1 i (π.injective h)
  have hne_val : (π (i0 i)).val ≠ (π (i1 i)).val := fun h => hne (Fin.ext h)
  by_cases hx : 0 < x.val
  · simp only [hx, ↓reduceDIte, midMat_apply, Fin.le_def, Fin.lt_def, Fin.ext_iff]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega)
  · simp only [hx, ↓reduceDIte, sub_zero, Fin.le_def, Fin.lt_def, Fin.ext_iff]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega)

private lemma rank_diffMat_le {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (diffMat π).rank ≤ (permMatrix π).rank := by
  unfold diffMat
  calc
    (dRow n * permMatrix π * pMat π * dCol n).rank
        ≤ (dRow n * permMatrix π * pMat π).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (dRow n * permMatrix π).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (permMatrix π).rank := Matrix.rank_mul_le_right _ _

/-- The set of breakpoint indices `i : Fin (n - 1)` where `π(i + 1) + 1 ≠ π(i)`. -/
private def breakSet {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin (n - 1)) :=
  Finset.univ.filter fun i : Fin (n - 1) => (π (i1 i)).val + 1 ≠ (π (i0 i)).val

/-- Linear combination of the rows of `diffMat π` indexed by `breakSet π`. -/
private noncomputable def rowComb {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (breakSet π → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun f := ∑ i : breakSet π, f i • diffMat π i.1
  map_add' f g := by
    simp only [Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_sum]

private lemma finrank_range_rowComb_le {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Module.finrank ℝ (LinearMap.range (rowComb π)) ≤ (diffMat π).rank := by
  have hle : LinearMap.range (rowComb π) ≤
      Submodule.span ℝ (Set.range (diffMat π).transpose.col) := by
    rintro v ⟨f, rfl⟩
    change ∑ i : breakSet π, f i • diffMat π i.1 ∈
      Submodule.span ℝ (Set.range (diffMat π).transpose.col)
    exact Submodule.sum_mem _ fun (i : breakSet π) _ =>
      Submodule.smul_mem _ _
        (Submodule.subset_span
          (show diffMat π i.1 ∈ Set.range (diffMat π).transpose.col from
            ⟨i.1, by ext j; rfl⟩))
  calc
    Module.finrank ℝ (LinearMap.range (rowComb π))
        ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range (diffMat π).transpose.col)) :=
          Submodule.finrank_mono hle
    _ = (diffMat π).transpose.rank :=
          (Matrix.rank_eq_finrank_span_cols (diffMat π).transpose).symm
    _ = (diffMat π).rank := Matrix.rank_transpose (diffMat π)

/-- Predecessor map on `breakSet π`: sends `i` to the unique `j ∈ breakSet π` with
`π(j + 1) + 1 = π(i)`, if one exists. -/
private noncomputable def pred {n : ℕ} (π : Equiv.Perm (Fin n))
    (i : breakSet π) : Option (breakSet π) :=
  letI := Classical.decPred fun i : breakSet π =>
    ∃ j : breakSet π, (π (i1 j.1)).val + 1 = (π (i0 i.1)).val
  if h : ∃ j : breakSet π, (π (i1 j.1)).val + 1 = (π (i0 i.1)).val then
    some (Classical.choose h)
  else none

private lemma pred_eq_some_iff {n : ℕ} (π : Equiv.Perm (Fin n))
    (i j : breakSet π) :
    pred π i = some j ↔ (π (i1 j.1)).val + 1 = (π (i0 i.1)).val := by
  classical
  unfold pred
  split_ifs with h
  · constructor
    · intro hEq
      have hj : Classical.choose h = j := Option.some.inj hEq
      rw [← hj]
      exact Classical.choose_spec h
    · intro hval
      congr 1
      have hspec := Classical.choose_spec h
      have hπ : π (i1 (Classical.choose h).1) = π (i1 j.1) := Fin.ext (by omega)
      exact Subtype.ext (i1_inj (π.injective hπ))
  · constructor
    · intro hEq
      exact absurd hEq (by simp)
    · intro hval
      exact absurd ⟨j, hval⟩ h

private lemma pred_eq_none_iff {n : ℕ} (π : Equiv.Perm (Fin n))
    (i : breakSet π) :
    pred π i = none ↔ ∀ j : breakSet π, (π (i1 j.1)).val + 1 ≠ (π (i0 i.1)).val := by
  constructor
  · intro hnone j hj
    have hsome : pred π i = some j := (pred_eq_some_iff π i j).mpr hj
    rw [hnone] at hsome
    cases hsome
  · intro hall
    cases hp : pred π i with
    | none => rfl
    | some j => exact absurd ((pred_eq_some_iff π i j).mp hp) (hall j)

private lemma pred_ne_self {n : ℕ} (π : Equiv.Perm (Fin n))
    (i : breakSet π) : pred π i ≠ some i := by
  intro h
  have hval := (pred_eq_some_iff π i i).mp h
  have hi : (π (i1 i.1)).val + 1 ≠ (π (i0 i.1)).val := (mem_filter.mp i.2).2
  exact hi hval

private lemma pred_inj {n : ℕ} (π : Equiv.Perm (Fin n))
    {i₁ i₂ j : breakSet π} (h₁ : pred π i₁ = some j) (h₂ : pred π i₂ = some j) :
    i₁ = i₂ := by
  have hv₁ := (pred_eq_some_iff π i₁ j).mp h₁
  have hv₂ := (pred_eq_some_iff π i₂ j).mp h₂
  have hπ : π (i0 i₁.1) = π (i0 i₂.1) := Fin.ext (by omega)
  exact Subtype.ext (i0_inj (π.injective hπ))

private noncomputable def step {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Option (breakSet π) → Option (breakSet π) :=
  fun o => o.bind (pred π)

private lemma step_iter_none {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) :
    (step π)^[k] none = none := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      rfl

private lemma step_iter_inj {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ∀ (k : ℕ) {x y z : breakSet π},
      (step π)^[k] (some x) = some z → (step π)^[k] (some y) = some z → x = y
  | 0, x, y, z, hx, hy => by
      simp only [Function.iterate_zero, id_eq] at hx hy
      exact Option.some.inj (hx.trans hy.symm)
  | k + 1, x, y, z, hx, hy => by
      rw [Function.iterate_succ_apply'] at hx hy
      cases hxk : (step π)^[k] (some x) with
      | none =>
          rw [hxk] at hx
          simp [step] at hx
      | some x' =>
          cases hyk : (step π)^[k] (some y) with
          | none =>
              rw [hyk] at hy
              simp [step] at hy
          | some y' =>
              rw [hxk] at hx
              rw [hyk] at hy
              have hxy' : x' = y' := pred_inj π hx hy
              subst hxy'
              exact step_iter_inj π k hxk hyk

private lemma ker_rowComb_pred {n : ℕ} (π : Equiv.Perm (Fin n))
    {f : breakSet π → ℝ} (hf : f ∈ LinearMap.ker (rowComb π)) (i : breakSet π) :
    match pred π i with
    | none => f i = 0
    | some j => f i = f j := by
  have heval : rowComb π f (π (i0 i.1)) = 0 := by
    have h0 : rowComb π f = 0 := LinearMap.mem_ker.mp hf
    exact congrFun h0 (π (i0 i.1))
  have hsum :
      rowComb π f (π (i0 i.1)) =
        -f i + ∑ j : breakSet π,
          if (π (i0 i.1)).val = (π (i1 j.1)).val + 1 then f j else 0 := by
    simp only [rowComb, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, diffMat_apply, mul_add, sum_add_distrib]
    congr 1
    · have hiff : ∀ j : breakSet π, π (i0 i.1) = π (i0 j.1) ↔ j = i := by
        intro j
        constructor
        · intro h
          exact Subtype.ext (i0_inj (π.injective h.symm))
        · intro h
          subst h
          rfl
      simp only [hiff, mul_ite, mul_neg, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
    · apply sum_congr rfl
      intro j _
      split_ifs <;> ring
  rw [hsum] at heval
  cases hp : pred π i with
  | none =>
      have hall := (pred_eq_none_iff π i).mp hp
      have hz : (∑ j : breakSet π,
          if (π (i0 i.1)).val = (π (i1 j.1)).val + 1 then f j else 0) = 0 := by
        apply sum_eq_zero
        intro j _
        split_ifs with h
        · exact absurd h.symm (hall j)
        · rfl
      rw [hz, add_zero] at heval
      linarith
  | some j₀ =>
      have hiff : ∀ j : breakSet π,
          (π (i0 i.1)).val = (π (i1 j.1)).val + 1 ↔ j = j₀ := by
        intro j
        constructor
        · intro h
          have h1 : pred π i = some j := (pred_eq_some_iff π i j).mpr h.symm
          exact Option.some.inj (h1.symm.trans hp)
        · intro h
          subst h
          exact ((pred_eq_some_iff π i j).mp hp).symm
      simp only [hiff, sum_ite_eq', mem_univ, ↓reduceIte] at heval
      linarith

private lemma ker_rowComb_iter_some {n : ℕ} (π : Equiv.Perm (Fin n))
    {f : breakSet π → ℝ} (hf : f ∈ LinearMap.ker (rowComb π)) :
    ∀ (k : ℕ) {i j : breakSet π}, (step π)^[k] (some i) = some j → f i = f j
  | 0, i, j, h => by
      simp only [Function.iterate_zero, id_eq] at h
      rw [Option.some.inj h]
  | k + 1, i, j, h => by
      rw [Function.iterate_succ_apply] at h
      have hstep := ker_rowComb_pred π hf i
      cases hp : pred π i with
      | none =>
          change (step π)^[k] (pred π i) = some j at h
          rw [hp, step_iter_none] at h
          cases h
      | some i' =>
          change (step π)^[k] (pred π i) = some j at h
          rw [hp] at h hstep
          exact hstep.trans (ker_rowComb_iter_some π hf k h)

private lemma ker_rowComb_iter_none {n : ℕ} (π : Equiv.Perm (Fin n))
    {f : breakSet π → ℝ} (hf : f ∈ LinearMap.ker (rowComb π)) :
    ∀ (k : ℕ) {i : breakSet π}, (step π)^[k] (some i) = none → f i = 0
  | 0, i, h => by
      simp only [Function.iterate_zero, id_eq] at h
      cases h
  | k + 1, i, h => by
      rw [Function.iterate_succ_apply] at h
      have hstep := ker_rowComb_pred π hf i
      cases hp : pred π i with
      | none =>
          rw [hp] at hstep
          exact hstep
      | some i' =>
          change (step π)^[k] (pred π i) = none at h
          rw [hp] at h hstep
          exact hstep.trans (ker_rowComb_iter_none π hf k h)

private def isCycle {n : ℕ} (π : Equiv.Perm (Fin n)) (i : breakSet π) : Prop :=
  ∃ k : ℕ, 0 < k ∧ (step π)^[k] (some i) = some i

private lemma not_isCycle_hits_none {n : ℕ} (π : Equiv.Perm (Fin n))
    {i : breakSet π} (hnc : ¬ isCycle π i) :
    ∃ k : ℕ, (step π)^[k] (some i) = none := by
  by_contra h
  push Not at h
  let g : Fin (Fintype.card (breakSet π) + 1) → breakSet π :=
    fun k => Option.get _ (Option.isSome_iff_ne_none.mpr (h k.val))
  have hlt : Fintype.card (breakSet π) < Fintype.card (Fin (Fintype.card (breakSet π) + 1)) := by
    simp
  obtain ⟨a, b, hab, hgab⟩ := Fintype.exists_ne_map_eq_of_card_lt g hlt
  have hspec : ∀ k : Fin (Fintype.card (breakSet π) + 1),
      (step π)^[k.val] (some i) = some (g k) := fun k => by
    simp [g]
  have hcycle_of_lt : ∀ p q : Fin (Fintype.card (breakSet π) + 1),
      p.val < q.val → g p = g q → isCycle π i := by
    intro p q hpq hg
    have hp := hspec p
    have hq := hspec q
    rw [← hg] at hq
    have hsplit : q.val = p.val + (q.val - p.val) := by omega
    rw [hsplit, Function.iterate_add_apply] at hq
    cases hd : (step π)^[q.val - p.val] (some i) with
    | none =>
        rw [hd, step_iter_none] at hq
        cases hq
    | some y =>
        rw [hd] at hq
        have hyi : y = i := step_iter_inj π p.val hq hp
        subst hyi
        exact ⟨q.val - p.val, by omega, hd⟩
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt' | hgt'
  · exact hnc (hcycle_of_lt a b hlt' hgab)
  · exact hnc (hcycle_of_lt b a hgt' hgab.symm)

private lemma two_mul_finrank_ker_rowComb_le {n : ℕ} (π : Equiv.Perm (Fin n)) :
    2 * Module.finrank ℝ (LinearMap.ker (rowComb π)) ≤ (breakSet π).card := by
  classical
  let B : Finset (breakSet π) :=
    Finset.univ.filter fun i : breakSet π =>
      isCycle π i ∧ ∀ k (j : breakSet π), (step π)^[k] (some i) = some j → i.1 ≤ j.1
  -- Step 1: Every kernel vector is determined by its restriction to B.
  let res : LinearMap.ker (rowComb π) →ₗ[ℝ] (B → ℝ) :=
    { toFun := fun f b => f.1 b.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hres_inj : Function.Injective res := by
    rw [injective_iff_map_eq_zero]
    intro f hfB
    ext i
    by_cases hcyc : isCycle π i
    · let orb : Finset (breakSet π) :=
        Finset.univ.filter fun j : breakSet π => ∃ k : ℕ, (step π)^[k] (some i) = some j
      have horb_ne : orb.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, 0, rfl⟩⟩
      obtain ⟨m, hm_orb, hm_min⟩ := exists_min_image orb (fun j : breakSet π => j.1) horb_ne
      obtain ⟨k₁, hk₁⟩ := (mem_filter.mp hm_orb).2
      have hm_cyc : isCycle π m := by
        obtain ⟨p, hp, hpi⟩ := hcyc
        refine ⟨p, hp, ?_⟩
        rw [← hk₁, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hpi, hk₁]
      have hm_B : m ∈ B := by
        refine mem_filter.mpr ⟨mem_univ _, hm_cyc, fun k j hkj => ?_⟩
        have hj_orb : j ∈ orb := by
          refine mem_filter.mpr ⟨mem_univ _, k + k₁, ?_⟩
          rw [Function.iterate_add_apply, hk₁, hkj]
        exact hm_min j hj_orb
      have hfm : f.1 m = 0 := congrFun hfB ⟨m, hm_B⟩
      exact (ker_rowComb_iter_some π f.2 k₁ hk₁).trans hfm
    · obtain ⟨k, hk⟩ := not_isCycle_hits_none π hcyc
      exact ker_rowComb_iter_none π f.2 k hk
  have hker_le_B : Module.finrank ℝ (LinearMap.ker (rowComb π)) ≤ B.card := by
    calc
      Module.finrank ℝ (LinearMap.ker (rowComb π))
          ≤ Module.finrank ℝ (B → ℝ) := LinearMap.finrank_le_finrank_of_injective hres_inj
      _ = Fintype.card B := Module.finrank_fintype_fun_eq_card ℝ
      _ = B.card := Fintype.card_coe B
  -- Step 2: B and its image under pred are disjoint subsets of breakSet π of the same size.
  let nxt : breakSet π → breakSet π := fun i => (pred π i).getD i
  have hpred_nxt : ∀ b ∈ B, pred π b = some (nxt b) := by
    intro b hb
    obtain ⟨p, hp, hpb⟩ := (mem_filter.mp hb).2.1
    cases h : pred π b with
    | none =>
        rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hp) with ⟨p', rfl⟩
        rw [Function.iterate_succ_apply] at hpb
        change (step π)^[p'] (pred π b) = some b at hpb
        rw [h, step_iter_none] at hpb
        cases hpb
    | some j =>
        simp [nxt, h]
  have hdisj : Disjoint B (B.image nxt) := by
    rw [disjoint_left]
    intro x hxB hxIm
    obtain ⟨b, hbB, rfl⟩ := mem_image.mp hxIm
    have hp := hpred_nxt b hbB
    have hstep1 : (step π)^[1] (some b) = some (nxt b) := by
      simpa [step] using hp
    have hle : b.1 ≤ (nxt b).1 := (mem_filter.mp hbB).2.2 1 (nxt b) hstep1
    have hne : nxt b ≠ b := fun heq => pred_ne_self π b (by rwa [heq] at hp)
    have hlt : b.1 < (nxt b).1 := lt_of_le_of_ne hle (fun heq => hne (Subtype.ext heq.symm))
    obtain ⟨p, hp_pos, hpb⟩ := (mem_filter.mp hbB).2.1
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hp_pos) with ⟨p', rfl⟩
    rw [Function.iterate_succ_apply] at hpb
    change (step π)^[p'] (pred π b) = some b at hpb
    rw [hp] at hpb
    have hle' : (nxt b).1 ≤ b.1 := (mem_filter.mp hxB).2.2 p' b hpb
    exact not_lt_of_ge hle' hlt
  have hinjOn : Set.InjOn nxt (B : Set (breakSet π)) := by
    intro b₁ hb₁ b₂ hb₂ heq
    have h₁ := hpred_nxt b₁ hb₁
    have h₂ := hpred_nxt b₂ hb₂
    rw [heq] at h₁
    exact pred_inj π h₁ h₂
  have h2B : 2 * B.card ≤ (breakSet π).card := by
    have hcard_union : (B ∪ B.image nxt).card = B.card + B.card := by
      rw [card_union_of_disjoint hdisj, card_image_of_injOn hinjOn]
    have hle_univ : (B ∪ B.image nxt).card ≤ (Finset.univ : Finset (breakSet π)).card :=
      card_le_card (subset_univ _)
    rw [Finset.card_univ, Fintype.card_coe] at hle_univ
    omega
  omega

private lemma card_breakSet_le_two_mul_rank {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (breakSet π).card ≤ 2 * (permMatrix π).rank := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (rowComb π)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrn
  have h1 := finrank_range_rowComb_le π
  have h2 := rank_diffMat_le π
  have h3 := two_mul_finrank_ker_rowComb_le π
  omega

/-- Block endpoints `E_G = {n - 1} ∪ i0(G)` in `Fin n` for `n ≥ 1`. -/
private def endSet {n : ℕ} (hn : 1 ≤ n) (G : Finset (Fin (n - 1))) : Finset (Fin n) :=
  insert ⟨n - 1, by omega⟩ (G.image i0)

private lemma card_endSet {n : ℕ} (hn : 1 ≤ n) (G : Finset (Fin (n - 1))) :
    (endSet hn G).card = G.card + 1 := by
  unfold endSet
  have hnot : (⟨n - 1, by omega⟩ : Fin n) ∉ G.image i0 := by
    intro h
    obtain ⟨i, _, hi⟩ := mem_image.mp h
    have hv : i.val = n - 1 := congrArg Fin.val hi
    omega
  rw [card_insert_of_notMem hnot, card_image_of_injective _ i0_inj]

private lemma card_filter_lt_fin {n : ℕ} (a : Fin n) :
    (Finset.univ.filter fun y : Fin n => y < a).card = a.val := by
  have hbij : (Finset.univ.filter fun y : Fin n => y < a).card =
      (Finset.univ : Finset (Fin a.val)).card := by
    refine Finset.card_bij (fun y hy => ⟨y.val, (mem_filter.mp hy).2⟩)
      (fun _ _ => mem_univ _) ?_ ?_
    · intro y₁ _ y₂ _ heq
      exact Fin.ext (Fin.mk.inj heq)
    · intro z _
      refine ⟨⟨z.val, lt_trans z.isLt a.isLt⟩, mem_filter.mpr ⟨mem_univ _, z.isLt⟩, ?_⟩
      exact Fin.ext rfl
  rw [hbij, Finset.card_univ, Fintype.card_fin]

private lemma sort_eq_iff_lt {b n : ℕ} {f₁ f₂ : Fin b → Fin n}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    (hsort : Tuple.sort f₁ = Tuple.sort f₂) (m₁ m₂ : Fin b) :
    f₁ m₁ < f₁ m₂ ↔ f₂ m₁ < f₂ m₂ := by
  have hsm₁ : StrictMono (f₁ ∘ Tuple.sort f₁) :=
    (Tuple.monotone_sort f₁).strictMono_of_injective (hf₁.comp (Tuple.sort f₁).injective)
  have hsm₂ : StrictMono (f₂ ∘ Tuple.sort f₂) :=
    (Tuple.monotone_sort f₂).strictMono_of_injective (hf₂.comp (Tuple.sort f₂).injective)
  have h₁ : f₁ m₁ < f₁ m₂ ↔ (Tuple.sort f₁).symm m₁ < (Tuple.sort f₁).symm m₂ := by
    have := hsm₁.lt_iff_lt (a := (Tuple.sort f₁).symm m₁) (b := (Tuple.sort f₁).symm m₂)
    simpa [Function.comp_apply] using this
  have h₂ : f₂ m₁ < f₂ m₂ ↔ (Tuple.sort f₂).symm m₁ < (Tuple.sort f₂).symm m₂ := by
    have := hsm₂.lt_iff_lt (a := (Tuple.sort f₂).symm m₁) (b := (Tuple.sort f₂).symm m₂)
    simpa [Function.comp_apply] using this
  rw [h₁, h₂, hsort]

private lemma card_filter_breakSet_le_factorial {n : ℕ} (hn : 1 ≤ n)
    (G : Finset (Fin (n - 1))) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) => breakSet π = G).card ≤
      (G.card + 1).factorial := by
  let b : ℕ := G.card + 1
  let e : Fin b ↪o Fin n := (endSet hn G).orderEmbOfFin (card_endSet hn G)
  have he_mem : ∀ m : Fin b, e m ∈ endSet hn G := fun m => orderEmbOfFin_mem _ _ m
  have hmem_e : ∀ x : Fin n, x ∈ endSet hn G → ∃ m : Fin b, e m = x := by
    intro x hx
    have hrange : Set.range e = (endSet hn G : Set (Fin n)) := range_orderEmbOfFin _ _
    have hx' : x ∈ Set.range e := by
      rw [hrange]
      exact hx
    exact hx'
  have hne_ge : ∀ x : Fin n, (Finset.univ.filter fun m : Fin b => x ≤ e m).Nonempty := by
    intro x
    obtain ⟨m, hm⟩ := hmem_e ⟨n - 1, by omega⟩ (mem_insert_self _ _)
    refine ⟨m, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    rw [hm]
    change x.val ≤ n - 1
    omega
  let blk : Fin n → Fin b := fun x =>
    (Finset.univ.filter fun m : Fin b => x ≤ e m).min' (hne_ge x)
  have hle_eblk : ∀ x : Fin n, x ≤ e (blk x) := fun x =>
    (mem_filter.mp (min'_mem _ (hne_ge x))).2
  have hblk_le : ∀ x : Fin n, ∀ m : Fin b, x ≤ e m → blk x ≤ m := fun x m hm =>
    min'_le _ m (mem_filter.mpr ⟨mem_univ _, hm⟩)
  have hblk_eq_of_between : ∀ x y : Fin n, x ≤ y → y ≤ e (blk x) → blk y = blk x := by
    intro x y hxy hy
    apply le_antisymm
    · exact hblk_le y (blk x) hy
    · exact hblk_le x (blk y) (le_trans hxy (hle_eblk y))
  have hdescent : ∀ (π : Equiv.Perm (Fin n)), breakSet π = G →
      ∀ (d : ℕ) (x : Fin n), (e (blk x)).val - x.val = d →
        (π x).val = (π (e (blk x))).val + d := by
    intro π hG d
    induction d with
    | zero =>
        intro x hd
        have hxle : x.val ≤ (e (blk x)).val := hle_eblk x
        have heq : x = e (blk x) := Fin.ext (by omega)
        rw [Nat.add_zero]
        exact congrArg (fun z => (π z).val) heq
    | succ d ih =>
        intro x hd
        have hxlt : x.val < (e (blk x)).val := by omega
        have hx_lt_pred : x.val < n - 1 := by
          have := (e (blk x)).isLt
          omega
        let i : Fin (n - 1) := ⟨x.val, hx_lt_pred⟩
        have hi0 : i0 i = x := Fin.ext rfl
        have hi_not_G : i ∉ G := by
          intro hiG
          have hx_end : x ∈ endSet hn G := by
            rw [← hi0]
            exact mem_insert_of_mem (mem_image_of_mem i0 hiG)
          obtain ⟨m, hm⟩ := hmem_e x hx_end
          have hbm : blk x ≤ m := hblk_le x m (le_of_eq hm.symm)
          have hebm : (e (blk x)).val ≤ (e m).val := e.monotone hbm
          rw [hm] at hebm
          omega
        have hi_not_br : i ∉ breakSet π := by
          rwa [hG]
        have hstep_val : (π (i1 i)).val + 1 = (π x).val := by
          have hnot : ¬ ((π (i1 i)).val + 1 ≠ (π (i0 i)).val) := by
            intro hne
            exact hi_not_br (mem_filter.mpr ⟨mem_univ _, hne⟩)
          rw [hi0] at hnot
          exact not_not.mp hnot
        have hblk_next : blk (i1 i) = blk x :=
          hblk_eq_of_between x (i1 i) (show x.val ≤ x.val + 1 by omega)
            (show x.val + 1 ≤ (e (blk x)).val by omega)
        have hd_next : (e (blk (i1 i))).val - (i1 i).val = d := by
          rw [hblk_next]
          change (e (blk x)).val - (x.val + 1) = d
          omega
        have hnext := ih (i1 i) hd_next
        rw [hblk_next] at hnext
        omega
  have hlt_iff : ∀ (π : Equiv.Perm (Fin n)), breakSet π = G →
      ∀ (x : Fin n) (m : Fin b), π x < π (e m) ↔ π (e (blk x)) < π (e m) := by
    intro π hG x m
    have hdesc_x := hdescent π hG ((e (blk x)).val - x.val) x rfl
    constructor
    · intro hlt
      exact lt_of_le_of_lt (show (π (e (blk x))).val ≤ (π x).val by omega) hlt
    · intro hlt
      by_contra hge
      push Not at hge
      have hge_val : (π (e m)).val ≤ (π x).val := hge
      have hlt_val : (π (e (blk x))).val < (π (e m)).val := hlt
      let k : ℕ := (π (e m)).val - (π (e (blk x))).val
      have hk_pos : 0 < k := by omega
      have hk_le : k ≤ (e (blk x)).val - x.val := by omega
      let y : Fin n := ⟨(e (blk x)).val - k, by omega⟩
      have hxy : x ≤ y := by
        change x.val ≤ (e (blk x)).val - k
        have := hle_eblk x
        change x.val ≤ (e (blk x)).val at this
        omega
      have hy_lt : y < e (blk x) := by
        change (e (blk x)).val - k < (e (blk x)).val
        have := hle_eblk x
        change x.val ≤ (e (blk x)).val at this
        omega
      have hblk_y : blk y = blk x := hblk_eq_of_between x y hxy (le_of_lt hy_lt)
      have hdesc_y := hdescent π hG ((e (blk y)).val - y.val) y rfl
      rw [hblk_y] at hdesc_y
      have hπy : π y = π (e m) := by
        apply Fin.ext
        have hy_val : y.val = (e (blk x)).val - k := rfl
        have := hle_eblk x
        change x.val ≤ (e (blk x)).val at this
        omega
      have hyem : y = e m := π.injective hπy
      have hbm : blk x ≤ m := hblk_le x m (hyem ▸ hxy)
      have hebm : e (blk x) ≤ e m := e.monotone hbm
      rw [← hyem] at hebm
      exact not_lt_of_ge hebm hy_lt
  have hval_eq : ∀ (π : Equiv.Perm (Fin n)), breakSet π = G → ∀ m : Fin b,
      (π (e m)).val =
        (Finset.univ.filter fun x : Fin n => π (e (blk x)) < π (e m)).card := by
    intro π hG m
    rw [← card_filter_lt_fin (π (e m))]
    refine Finset.card_bij (fun y _ => π.symm y) ?_ ?_ ?_
    · intro y hy
      have hlt : y < π (e m) := (mem_filter.mp hy).2
      rw [← π.apply_symm_apply y] at hlt
      exact mem_filter.mpr ⟨mem_univ _, (hlt_iff π hG (π.symm y) m).mp hlt⟩
    · intro y₁ _ y₂ _ heq
      exact π.symm.injective heq
    · intro x hx
      have hlt : π x < π (e m) := (hlt_iff π hG x m).mpr (mem_filter.mp hx).2
      exact ⟨π x, mem_filter.mpr ⟨mem_univ _, hlt⟩, π.symm_apply_apply x⟩
  let enc : Equiv.Perm (Fin n) → Equiv.Perm (Fin b) :=
    fun π => Tuple.sort (fun m : Fin b => π (e m))
  have hinj : Set.InjOn enc
      ((Finset.univ.filter fun π : Equiv.Perm (Fin n) => breakSet π = G) :
        Set (Equiv.Perm (Fin n))) := by
    intro π₁ h₁ π₂ h₂ hsort
    have hG₁ : breakSet π₁ = G := (mem_filter.mp h₁).2
    have hG₂ : breakSet π₂ = G := (mem_filter.mp h₂).2
    have hord : ∀ m₁ m₂ : Fin b, π₁ (e m₁) < π₁ (e m₂) ↔ π₂ (e m₁) < π₂ (e m₂) :=
      sort_eq_iff_lt (π₁.injective.comp e.injective) (π₂.injective.comp e.injective) hsort
    have he_eq : ∀ m : Fin b, (π₁ (e m)).val = (π₂ (e m)).val := by
      intro m
      rw [hval_eq π₁ hG₁ m, hval_eq π₂ hG₂ m]
      congr 1
      ext x
      simp only [mem_filter, mem_univ, true_and]
      exact hord (blk x) m
    ext x
    have hd₁ := hdescent π₁ hG₁ ((e (blk x)).val - x.val) x rfl
    have hd₂ := hdescent π₂ hG₂ ((e (blk x)).val - x.val) x rfl
    rw [hd₁, hd₂, he_eq (blk x)]
  calc
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) => breakSet π = G).card
        = ((Finset.univ.filter fun π : Equiv.Perm (Fin n) => breakSet π = G).image enc).card :=
          (card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin b))).card := card_le_card (subset_univ _)
    _ = Fintype.card (Equiv.Perm (Fin b)) := Finset.card_univ
    _ = b.factorial := by rw [Fintype.card_perm, Fintype.card_fin]

end OMA.P_mo_330365

open OMA.S_mo_330365 OMA.P_mo_330365 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_330365.main := by
  intro n r hn
  have hsub :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) => (permMatrix π).rank ≤ r) ⊆
        (Finset.Icc 1 (min n (2 * r + 1))).biUnion fun b =>
          ((Finset.univ : Finset (Fin (n - 1))).powersetCard (b - 1)).biUnion fun G =>
            Finset.univ.filter fun π : Equiv.Perm (Fin n) => breakSet π = G := by
    intro π hπ
    have hrk : (permMatrix π).rank ≤ r := (mem_filter.mp hπ).2
    have hbr : (breakSet π).card ≤ 2 * r :=
      le_trans (card_breakSet_le_two_mul_rank π) (Nat.mul_le_mul_left 2 hrk)
    have hbn : (breakSet π).card ≤ n - 1 := by
      calc
        (breakSet π).card ≤ (Finset.univ : Finset (Fin (n - 1))).card :=
          card_le_card (subset_univ _)
        _ = n - 1 := by rw [Finset.card_univ, Fintype.card_fin]
    refine mem_biUnion.mpr ⟨(breakSet π).card + 1, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    refine mem_biUnion.mpr ⟨breakSet π, mem_powersetCard.mpr ⟨subset_univ _, by omega⟩, ?_⟩
    exact mem_filter.mpr ⟨mem_univ _, rfl⟩
  calc
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) => (permMatrix π).rank ≤ r).card
        ≤ ((Finset.Icc 1 (min n (2 * r + 1))).biUnion fun b =>
            ((Finset.univ : Finset (Fin (n - 1))).powersetCard (b - 1)).biUnion fun G =>
              Finset.univ.filter fun π : Equiv.Perm (Fin n) => breakSet π = G).card :=
          card_le_card hsub
    _ ≤ ∑ b ∈ Finset.Icc 1 (min n (2 * r + 1)),
          (((Finset.univ : Finset (Fin (n - 1))).powersetCard (b - 1)).biUnion fun G =>
            Finset.univ.filter fun π : Equiv.Perm (Fin n) => breakSet π = G).card :=
          card_biUnion_le
    _ ≤ ∑ b ∈ Finset.Icc 1 (min n (2 * r + 1)),
          ∑ G ∈ (Finset.univ : Finset (Fin (n - 1))).powersetCard (b - 1),
            (Finset.univ.filter fun π : Equiv.Perm (Fin n) => breakSet π = G).card :=
          sum_le_sum fun b _ => card_biUnion_le
    _ ≤ ∑ b ∈ Finset.Icc 1 (min n (2 * r + 1)),
          ∑ _G ∈ (Finset.univ : Finset (Fin (n - 1))).powersetCard (b - 1), b.factorial := by
          refine sum_le_sum fun b hb => sum_le_sum fun G hG => ?_
          have hb1 : 1 ≤ b := (mem_Icc.mp hb).1
          have hGc : G.card = b - 1 := (mem_powersetCard.mp hG).2
          have hcb : G.card + 1 = b := by omega
          simpa [hcb] using card_filter_breakSet_le_factorial hn G
    _ = ∑ b ∈ Finset.Icc 1 (min n (2 * r + 1)), (n - 1).choose (b - 1) * b.factorial := by
          refine sum_congr rfl fun b _ => ?_
          rw [sum_const, smul_eq_mul, card_powersetCard, Finset.card_univ, Fintype.card_fin]
