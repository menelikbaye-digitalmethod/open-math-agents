import OMAStatements.S_mo_211444

open scoped BigOperators
open MvPolynomial

namespace OMA.MO211444Proof

open S_mo_211444
variable {n m : ℕ}

noncomputable def generated (n m : ℕ) : Subalgebra ℝ (Symbol n m) :=
  Algebra.adjoin ℝ (Set.range fun ij : Fin m × Fin m => delta (n := n) ij.1 ij.2)


/- Row and column first-order operators on the symbol polynomial ring. -/
noncomputable def row (a b : Fin n) (p : Symbol n m) : Symbol n m :=
  ∑ i : Fin m, X (a, i) * pderiv (b, i) p

noncomputable def col (i j : Fin m) (p : Symbol n m) : Symbol n m :=
  ∑ a : Fin n, X (a, i) * pderiv (a, j) p

noncomputable def euler (p : Symbol n m) : Symbol n m :=
  ∑ a : Fin n, row a a p

noncomputable def lap (i j : Fin m) : Symbol n m →ₗ[ℝ] Symbol n m :=
  ∑ a : Fin n, (pderiv (a, i)).toLinearMap.comp (pderiv (a, j)).toLinearMap

theorem lap_apply (i j : Fin m) (p : Symbol n m) :
    lap i j p = ∑ a : Fin n, pderiv (a, i) (pderiv (a, j) p) := by
  simp [lap, LinearMap.sum_apply]

noncomputable def B : Symbol n m →ₗ[ℝ] Symbol n m :=
  ∑ i : Fin m, ∑ j : Fin m, (Algebra.lmul ℝ (Symbol n m) (delta i j)).comp (lap i j)

theorem B_apply (p : Symbol n m) :
    B p = ∑ i : Fin m, ∑ j : Fin m, delta i j * lap i j p := by
  simp [B, LinearMap.sum_apply]

theorem row_comp (a b c d : Fin n) (p : Symbol n m) :
    row a b (row c d p) = (if b = c then row a d p else 0) +
      ∑ i : Fin m, ∑ j : Fin m, X (a, i) * X (c, j) * pderiv (b, i) (pderiv (d, j) p) := by
  classical
  unfold row
  simp only [map_sum, pderiv_mul, Finset.mul_sum, mul_add, Finset.sum_add_distrib, mul_assoc]
  congr 1
  by_cases h : b = c
  · subst c
    simp [MvPolynomial.pderiv_X, Pi.single_apply, Prod.mk.injEq]
  · simp [MvPolynomial.pderiv_X, Prod.mk.injEq, h]

theorem col_comp (i j k l : Fin m) (p : Symbol n m) :
    col i j (col k l p) = (if j = k then col i l p else 0) +
      ∑ a : Fin n, ∑ b : Fin n, X (a, i) * X (b, k) * pderiv (a, j) (pderiv (b, l) p) := by
  classical
  unfold col
  simp only [map_sum, pderiv_mul, Finset.mul_sum, mul_add, Finset.sum_add_distrib, mul_assoc]
  congr 1
  by_cases h : j = k
  · subst k
    simp [MvPolynomial.pderiv_X, Pi.single_apply, Prod.mk.injEq]
  · simp [MvPolynomial.pderiv_X, Prod.mk.injEq, h]

theorem sum_rows_cols {α β R : Type*} [Fintype α] [Fintype β] [AddCommMonoid R]
    (f : α → α → β → β → R) :
    (∑ a, ∑ b, ∑ i, ∑ j, f a b i j) = ∑ i, ∑ j, ∑ a, ∑ b, f a b i j := by
  calc
    _ = ∑ a, ∑ i, ∑ b, ∑ j, f a b i j := Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ i, ∑ a, ∑ b, ∑ j, f a b i j := Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ j, ∑ b, f a b i j := Finset.sum_congr rfl (fun i _ =>
      Finset.sum_congr rfl (fun a _ => Finset.sum_comm))
    _ = _ := Finset.sum_congr rfl (fun i _ => Finset.sum_comm)

theorem euler_col (p : Symbol n m) : euler p = ∑ i : Fin m, col i i p := by
  unfold euler row col
  exact Finset.sum_comm

theorem rows_self (p : Symbol n m) :
    (∑ a : Fin n, ∑ b : Fin n, row a b (row a b p)) = euler p + B p := by
  classical
  calc
    _ = euler p + ∑ a : Fin n, ∑ b : Fin n, ∑ i : Fin m, ∑ j : Fin m,
        X (a, i) * X (a, j) * pderiv (b, i) (pderiv (b, j) p) := by
      simp [row_comp, Finset.sum_add_distrib, euler, eq_comm]
    _ = euler p + ∑ i : Fin m, ∑ j : Fin m, ∑ a : Fin n, ∑ b : Fin n,
        X (a, i) * X (a, j) * pderiv (b, i) (pderiv (b, j) p) :=
      congrArg (euler p + ·) (sum_rows_cols fun (a b : Fin n) (i j : Fin m) =>
        X (a, i) * X (a, j) * pderiv (b, i) (pderiv (b, j) p))
    _ = _ := by
      simp only [B_apply, lap_apply, delta, Finset.sum_mul, Finset.mul_sum]
      exact congrArg (euler p + ·) (Finset.sum_congr rfl (fun i _ =>
        Finset.sum_congr rfl (fun j _ => Finset.sum_comm)))

theorem rows_swap (p : Symbol n m) :
    (∑ a : Fin n, ∑ b : Fin n, row a b (row b a p)) =
      n • euler p + ∑ i : Fin m, ∑ j : Fin m,
        ∑ a : Fin n, ∑ b : Fin n, X (a, i) * X (b, j) * pderiv (b, i) (pderiv (a, j) p) := by
  simp only [row_comp, if_true, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← Finset.smul_sum]
  exact congrArg (n • euler p + ·) (sum_rows_cols fun (a b : Fin n) (i j : Fin m) =>
    X (a, i) * X (b, j) * pderiv (b, i) (pderiv (a, j) p))

theorem pderiv_swap {σ : Type*} (a b : σ) (p : MvPolynomial σ ℝ) :
    pderiv a (pderiv b p) = pderiv b (pderiv a p) := by
  classical
  by_cases h : a = b
  · subst b
    rfl
  ext1 d
  simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_apply, h, Ne.symm h, if_false,
    add_zero]
  rw [add_right_comm d]
  ring

theorem cols_swap (p : Symbol n m) :
    (∑ i : Fin m, ∑ j : Fin m, col i j (col j i p)) =
      m • euler p + ∑ i : Fin m, ∑ j : Fin m,
        ∑ a : Fin n, ∑ b : Fin n, X (a, i) * X (b, j) * pderiv (b, i) (pderiv (a, j) p) := by
  simp only [col_comp, if_true, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← Finset.smul_sum, ← euler_col]
  refine congrArg (m • euler p + ·) <| Finset.sum_congr rfl (fun i _ =>
    Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun a _ =>
      Finset.sum_congr rfl (fun b _ => ?_))))
  rw [pderiv_swap (a, j) (b, i)]

/- On row-rotation invariants, the two row contractions agree. Their
expansions express the sum of Gram multiplications followed by contractions
as a column Casimir plus a multiple of the Euler operator. -/
theorem casimir (p : Symbol n m) (h : ∀ a b, row a b p = row b a p) :
    B p = ((n : ℝ) - m - 1) • euler p + ∑ i : Fin m, ∑ j : Fin m, col i j (col j i p) := by
  have heq : (∑ a : Fin n, ∑ b : Fin n, row a b (row a b p)) =
      ∑ a : Fin n, ∑ b : Fin n, row a b (row b a p) := by
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    rw [h a b]
  rw [rows_self, rows_swap] at heq
  rw [cols_swap, sub_smul, sub_smul, one_smul, Nat.cast_smul_eq_nsmul,
    Nat.cast_smul_eq_nsmul]
  calc
    B p = euler p + B p - euler p := by abel
    _ = _ := by rw [heq]; abel


/- The Fischer pairing weights each monomial by its multi-index factorial.
For this pairing, multiplication by a variable is adjoint to its partial derivative. -/
section Fischer

variable {σ : Type*} [Fintype σ]

noncomputable def weight (d : σ →₀ ℕ) : ℝ :=
  ∏ a : σ, ((d a).factorial : ℝ)

theorem weight_pos (d : σ →₀ ℕ) : 0 < weight d := by
  exact Finset.prod_pos (fun a _ => Nat.cast_pos.mpr (Nat.factorial_pos (d a)))

theorem weight_succ (d : σ →₀ ℕ) (a : σ) :
    weight (d + Finsupp.single a 1) = weight d * ((d a : ℝ) + 1) := by
  classical
  unfold weight
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ a), ← Finset.prod_erase_mul
    (f := fun i => ((d i).factorial : ℝ)) _ (Finset.mem_univ a)]
  have h : (∏ i ∈ Finset.univ.erase a, (((d + Finsupp.single a (1 : ℕ) : σ →₀ ℕ) i).factorial : ℝ)) =
      ∏ i ∈ Finset.univ.erase a, ((d i).factorial : ℝ) := by
    refine Finset.prod_congr rfl (fun i hi => ?_)
    have hi' : a ≠ i := Ne.symm (Finset.ne_of_mem_erase hi)
    simp [Finsupp.add_apply, hi']
  rw [h]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  ring

noncomputable def pair (p q : MvPolynomial σ ℝ) : ℝ :=
  Finsupp.sum (AddMonoidAlgebra.coeff p) (fun d r => weight d * r * coeff d q)

theorem pair_symm (p q : MvPolynomial σ ℝ) : pair p q = pair q p := by
  classical
  have expand (u v : MvPolynomial σ ℝ) :
      pair u v = ∑ d ∈ u.support ∪ v.support, weight d * coeff d u * coeff d v := by
    apply Finset.sum_subset Finset.subset_union_left
    intro d _ hd
    change weight d * coeff d u * coeff d v = 0
    simp [MvPolynomial.notMem_support_iff.mp hd]
  rw [expand p q, expand q p, Finset.union_comm q.support p.support]
  exact Finset.sum_congr rfl (fun d _ => by ring)

theorem pair_add (p q r : MvPolynomial σ ℝ) : pair (p + q) r = pair p r + pair q r := by
  classical
  simp only [pair, AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index (fun _ _ => by simp) (fun _ _ _ _ => by ring)

theorem pair_smul (c : ℝ) (p q : MvPolynomial σ ℝ) :
    pair (c • p) q = c * pair p q := by
  classical
  simp only [pair, AddMonoidAlgebra.coeff_smul]
  rw [Finsupp.sum_smul_index (fun _ => by simp)]
  simp only [Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  ring

theorem pair_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℝ)
    (p : MvPolynomial σ ℝ) :
    pair (∑ i ∈ s, f i) p = ∑ i ∈ s, pair (f i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pair]
  | insert a s ha ih => simp [Finset.sum_insert, ha, pair_add, ih]

theorem pair_nonneg (p : MvPolynomial σ ℝ) : 0 ≤ pair p p := by
  exact Finset.sum_nonneg (fun d _ => by
    change 0 ≤ weight d * coeff d p * coeff d p
    rw [mul_assoc]
    exact mul_nonneg (weight_pos d).le (mul_self_nonneg _))

theorem pair_self_pos (p : MvPolynomial σ ℝ) (hp : p ≠ 0) : 0 < pair p p := by
  obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr (by simpa using hp : p.support ≠ ∅)
  apply Finset.sum_pos'
  · intro a _
    change 0 ≤ weight a * coeff a p * coeff a p
    rw [mul_assoc]
    exact mul_nonneg (weight_pos a).le (mul_self_nonneg _)
  · refine ⟨d, hd, ?_⟩
    change 0 < weight d * coeff d p * coeff d p
    rw [mul_assoc]
    exact mul_pos (weight_pos d) (mul_self_pos.mpr (MvPolynomial.mem_support_iff.mp hd))

theorem pair_monomial (d : σ →₀ ℕ) (r : ℝ) (q : MvPolynomial σ ℝ) :
    pair (monomial d r) q = weight d * r * coeff d q := by
  unfold pair
  rw [← MvPolynomial.single_eq_monomial, AddMonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (by simp)

theorem pair_X (a : σ) (p q : MvPolynomial σ ℝ) :
    pair (X a * p) q = pair p (pderiv a q) := by
  induction p using MvPolynomial.induction_on' with
  | add p r hp hr => rw [mul_add, pair_add, pair_add, hp, hr]
  | monomial d r =>
    rw [mul_comm (X a), MvPolynomial.X, monomial_mul, mul_one, pair_monomial, pair_monomial,
      coeff_pderiv, weight_succ]
    ring

end Fischer

theorem pair_col (i j : Fin m) (p q : Symbol n m) : pair (col i j p) q = pair p (col j i q) := by
  unfold col
  rw [pair_sum, pair_symm p, pair_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [pair_X, pair_symm (pderiv (a, j) p), pair_X]

theorem euler_homogeneous {d : ℕ} {p : Symbol n m} (h : p.IsHomogeneous d) :
    euler p = (d : ℝ) • p := by
  rw [Nat.cast_smul_eq_nsmul, ← h.sum_X_mul_pderiv]
  unfold euler row
  exact (Fintype.sum_prod_type' fun (a : Fin n) (i : Fin m) =>
    X (a, i) * pderiv (a, i) p).symm

theorem B_injective_on {d : ℕ} (hnm : m < n) (hd : 0 < d) (p : Symbol n m)
    (hp : p.IsHomogeneous d) (hr : ∀ a b, row a b p = row b a p) (hB : B p = 0) : p = 0 := by
  have hcoef : 0 ≤ (n : ℝ) - m - 1 := by
    have h : (m : ℝ) + 1 ≤ n := by exact_mod_cast hnm
    linarith
  have hdegree : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  have h := congrArg (fun q => pair q p) (casimir p hr)
  have hz : pair (0 : Symbol n m) p = 0 := by simp [pair]
  change pair (B p) p = _ at h
  rw [hB, hz] at h
  simp only [pair_add, pair_smul, euler_homogeneous hp, pair_sum] at h
  have hpair : (∑ i : Fin m, ∑ j : Fin m, pair (col i j (col j i p)) p) =
      ∑ i : Fin m, ∑ j : Fin m, pair (col j i p) (col j i p) :=
    Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
      pair_col i j (col j i p) p))
  rw [hpair] at h
  have hsum : (∑ i : Fin m, ∑ j : Fin m, pair (col j i p) (col j i p)) = 0 := by
    have ht : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, pair (col j i p) (col j i p) :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => pair_nonneg _))
    have hs : 0 ≤ ((n : ℝ) - m - 1) * ((d : ℝ) * pair p p) :=
      mul_nonneg hcoef (mul_nonneg hdegree (pair_nonneg _))
    linarith
  have hcol : ∀ i j : Fin m, col j i p = 0 := by
    intro i j
    have h₂ := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg
      (fun _ _ => pair_nonneg _))).mp hsum i (Finset.mem_univ i)
    have h₁ := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => pair_nonneg _)).mp h₂ j
      (Finset.mem_univ j)
    by_contra! hc
    exact (pair_self_pos _ hc).ne' h₁
  have he : euler p = 0 := by simp [euler_col, hcol]
  rw [euler_homogeneous hp, smul_eq_zero] at he
  exact he.resolve_left (Nat.cast_ne_zero.mpr hd.ne')


section Action

theorem action_X (g : Matrix (Fin n) (Fin n) ℝ) (a : Fin n) (i : Fin m) :
    action g (X (a, i)) = ∑ k : Fin n, C (g a k) * X (k, i) := aeval_X _ _

theorem ortho_rows (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) (a b : Fin n) :
    (∑ k : Fin n, g.val a k * g.val b k) = if a = b then 1 else 0 := by
  have h := (Matrix.mem_specialOrthogonalGroup_iff.mp g.prop).1
  have he := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff _ _).mp h) a) b
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using he

theorem ortho_cols (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) (a b : Fin n) :
    (∑ k : Fin n, g.val k a * g.val k b) = if a = b then 1 else 0 := by
  have h := (Matrix.mem_specialOrthogonalGroup_iff.mp g.prop).1
  have he := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' _ _).mp h) a) b
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using he

theorem contract {α β R : Type*} [Fintype α] [Fintype β] [NonUnitalNonAssocSemiring R]
    (u v : α → β → R) (f : β → β → R) :
    (∑ a, ∑ b, ∑ c, u a b * v a c * f b c) =
      ∑ b, ∑ c, (∑ a, u a b * v a c) * f b c := by
  simp only [Finset.sum_mul]
  calc
    _ = ∑ b, ∑ a, ∑ c, u a b * v a c * f b c := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun b _ => Finset.sum_comm)

set_option maxHeartbeats 1600000 in
theorem action_delta (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) (i j : Fin m) :
    action g.val (delta i j) = delta i j := by
  classical
  unfold delta
  simp only [map_sum, map_mul, action_X, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        C (g.val a b) * C (g.val a c) * (X (c, i) * X (b, j)) := by
      exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
        Finset.sum_congr rfl (fun c _ => by ring)))
    _ = _ := by
      rw [contract]
      simp_rw [← C_mul, ← map_sum C, ortho_cols, apply_ite C, C_1, C_0, ite_mul,
        one_mul, zero_mul]
      simp

theorem pderiv_subst {σ τ : Type*} [Fintype σ] (f : σ → MvPolynomial τ ℝ)
    (k : τ) (p : MvPolynomial σ ℝ) :
    pderiv k (aeval f p) = ∑ a : σ, pderiv k (f a) * aeval f (pderiv a p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r => simp [MvPolynomial.algebraMap_eq]
  | add p q hp hq =>
    simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p a hp =>
    simp only [pderiv_mul, map_add, map_mul, aeval_X, hp, pderiv_X, Pi.single_apply,
      mul_ite, mul_one, mul_zero, apply_ite (aeval f), map_zero, mul_add,
      Finset.sum_add_distrib, ← mul_assoc, Finset.sum_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    ring

theorem pderiv_action (g : Matrix (Fin n) (Fin n) ℝ) (a : Fin n) (i : Fin m)
    (p : Symbol n m) :
    pderiv (a, i) (action g p) = ∑ b : Fin n, C (g b a) * action g (pderiv (b, i) p) := by
  classical
  change pderiv (a, i) (aeval _ p) = _
  rw [pderiv_subst]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have h (j : Fin m) : pderiv (a, i) (∑ k : Fin n, C (g b k) * X (k, j)) =
      if i = j then C (g b a) else 0 := by
    simp only [map_sum, pderiv_C_mul, pderiv_X, Pi.single_apply, Prod.mk.injEq]
    by_cases hij : i = j <;> simp [hij, eq_comm (a := j)]
  simp only [h, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, action]

set_option maxHeartbeats 1600000 in
theorem action_lap (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) (i j : Fin m)
    (p : Symbol n m) : lap i j (action g.val p) = action g.val (lap i j p) := by
  classical
  simp only [lap_apply, pderiv_action, map_sum, pderiv_C_mul, Finset.mul_sum]
  calc
    _ = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        C (g.val b a) * C (g.val c a) * action g.val (pderiv (c, i) (pderiv (b, j) p)) := by
      exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
        Finset.sum_congr rfl (fun c _ => by ring)))
    _ = _ := by
      rw [contract]
      simp_rw [← C_mul, ← map_sum C, ortho_rows, apply_ite C, C_1, C_0, ite_mul,
        one_mul, zero_mul]
      simp

theorem action_C (g : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) :
    action (m := m) g (C r) = C r := by simp [action, MvPolynomial.algebraMap_eq]

theorem invariant_of_generated (p : Symbol n m) (hp : p ∈ generated n m) : invariant p := by
  intro g
  refine Algebra.adjoin_induction (fun x hx => ?_) (fun r => ?_) ?_ ?_ hp
  · obtain ⟨⟨i, j⟩, rfl⟩ := hx
    exact action_delta g i j
  · exact action_C g.val r
  · intro x y _ _ hx hy
    rw [map_add, hx, hy]
  · intro x y _ _ hx hy
    rw [map_mul, hx, hy]

end Action


section Rotation

open scoped Matrix Matrix.Norms.Operator

theorem exp_mem_so (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = -A) :
    NormedSpace.exp A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  have horth : NormedSpace.exp A * (NormedSpace.exp A)ᵀ = 1 := by
    rw [← Matrix.exp_transpose, hA, ← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_right,
      add_neg_cancel, NormedSpace.exp_zero]
  refine ⟨horth, ?_⟩
  have hsq : (NormedSpace.exp A).det * (NormedSpace.exp A).det = 1 := by
    simpa [Matrix.det_mul, Matrix.det_transpose] using congrArg Matrix.det horth
  have hn : 0 ≤ (NormedSpace.exp A).det := by
    let H : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • A
    have h2 : H + H = A := by
      dsimp [H]
      rw [← add_smul]
      norm_num
    rw [← h2, Matrix.exp_add_of_commute _ _ (Commute.refl H), Matrix.det_mul]
    exact mul_self_nonneg _
  exact (mul_self_inj_of_nonneg hn zero_le_one).mp (by simpa using hsq)

theorem hasDerivAt_exp_entry (A : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A) a b) (A a b) 0 := by
  let L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M => M a b
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h := hasDerivAt_exp_smul_const A (0 : ℝ)
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at h
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h

theorem hasDerivAt_eval {σ : Type*} [Fintype σ] (x : ℝ → σ → ℝ) (v : σ → ℝ)
    (h : ∀ a, HasDerivAt (fun t => x t a) (v a) 0) (p : MvPolynomial σ ℝ) :
    HasDerivAt (fun t => eval (x t) p) (∑ a : σ, v a * eval (x 0) (pderiv a p)) 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r => simpa [pderiv_C] using hasDerivAt_const (x := (0 : ℝ)) r
  | add p q hp hq =>
    have hfun : (fun t => eval (x t) (p + q)) =
        (fun t => eval (x t) p) + (fun t => eval (x t) q) := by
      funext t
      exact map_add (eval (x t)) p q
    rw [hfun]
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p a hp =>
    have hfun : (fun t => eval (x t) (p * X a)) =
        (fun t => eval (x t) p) * (fun t => x t a) := by
      funext t
      simp [map_mul]
    rw [hfun]
    have hval :
        (∑ b : σ, v b * eval (x 0) (pderiv b (p * X a))) =
        (∑ b : σ, v b * eval (x 0) (pderiv b p)) * x 0 a + eval (x 0) p * v a := by
      simp only [pderiv_mul, map_add, map_mul, eval_X, pderiv_X, Pi.single_apply,
        mul_ite, mul_one, mul_zero, apply_ite (eval (x 0)), map_zero, mul_add,
        Finset.sum_add_distrib, ← mul_assoc, Finset.sum_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      ring
    rw [hval]
    exact hp.mul (h a)

theorem eval_action (g : Matrix (Fin n) (Fin n) ℝ) (x : Fin n × Fin m → ℝ)
    (p : Symbol n m) :
    eval x (action g p) = eval (fun ij => ∑ k : Fin n, g ij.1 k * x (k, ij.2)) p := by
  change aeval x (aeval _ p) = aeval _ p
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  apply congrArg (fun y : Fin n × Fin m → ℝ => aeval y p)
  funext ij
  simp [MvPolynomial.aeval_eq_eval]

set_option maxHeartbeats 1000000 in
theorem invariant_row {p : Symbol n m} (hp : invariant p) (a b : Fin n) :
    row a b p = row b a p := by
  classical
  let K : Matrix (Fin n) (Fin n) ℝ := Matrix.single b a 1 - Matrix.single a b 1
  have hK : Kᵀ = -K := by
    simp [K, Matrix.transpose_sub, Matrix.transpose_single, neg_sub]
  apply MvPolynomial.funext
  intro x
  let f (t : ℝ) (ij : Fin n × Fin m) : ℝ :=
    ∑ k : Fin n, NormedSpace.exp (t • K) ij.1 k * x (k, ij.2)
  let v (ij : Fin n × Fin m) : ℝ := ∑ k : Fin n, K ij.1 k * x (k, ij.2)
  have hf (ij : Fin n × Fin m) : HasDerivAt (fun t => f t ij) (v ij) 0 :=
    HasDerivAt.fun_sum (fun k _ => (hasDerivAt_exp_entry K ij.1 k).mul_const (x (k, ij.2)))
  have hf0 : f 0 = x := by
    funext ij
    simp [f, NormedSpace.exp_zero, Matrix.one_apply]
  have hconst (t : ℝ) : eval (f t) p = eval x p := by
    have hskew : (t • K)ᵀ = -(t • K) := by simp [hK, smul_neg]
    have heq := hp ⟨_, exp_mem_so (t • K) hskew⟩
    have h := congrArg (eval x) heq
    exact (eval_action (NormedSpace.exp (t • K)) x p).symm.trans h
  have hz := hasDerivAt_eval f v hf p
  have hfun : (fun t => eval (f t) p) = fun _ => eval x p := funext hconst
  rw [hfun, hf0] at hz
  have hv : (∑ ij : Fin n × Fin m, v ij * eval x (pderiv ij p)) = 0 :=
    hz.unique (hasDerivAt_const (x := (0 : ℝ)) (eval x p))
  have hsingle (c d r : Fin n) (i : Fin m) :
      (∑ k : Fin n, Matrix.single c d (1 : ℝ) r k * x (k, i)) =
        if c = r then x (d, i) else 0 := by
    by_cases hcr : c = r <;> simp [Matrix.single_apply, hcr, ite_mul]
  have hv' (r : Fin n) (i : Fin m) :
      v (r, i) = (if b = r then x (a, i) else 0) - (if a = r then x (b, i) else 0) := by
    simp only [v, K, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, hsingle]
  simp only [Fintype.sum_prod_type, hv', sub_mul, Finset.sum_sub_distrib] at hv
  rw [Finset.sum_comm (f := fun r i => (if b = r then x (a, i) else 0) * eval x (pderiv (r, i) p)),
    Finset.sum_comm (f := fun r i => (if a = r then x (b, i) else 0) * eval x (pderiv (r, i) p))] at hv
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at hv
  simpa only [row, map_sum, map_mul, eval_X] using sub_eq_zero.mp hv

end Rotation


section Generation

theorem delta_hom (i j : Fin m) : (delta (n := n) i j).IsHomogeneous 2 := by
  apply IsHomogeneous.sum
  intro a _
  exact (isHomogeneous_X ℝ (a, i)).mul (isHomogeneous_X ℝ (a, j))

theorem lap_hom {d : ℕ} {p : Symbol n m} (hp : p.IsHomogeneous d) (i j : Fin m) :
    (lap i j p).IsHomogeneous (d - 2) := by
  rw [lap_apply]
  apply IsHomogeneous.sum
  intro a _
  simpa only [Nat.sub_sub] using (hp.pderiv (i := (a,j))).pderiv (i := (a,i))

theorem B_hom {d : ℕ} {p : Symbol n m} (hd : 2 ≤ d) (hp : p.IsHomogeneous d) :
    (B p).IsHomogeneous d := by
  rw [B_apply]
  apply IsHomogeneous.sum
  intro i _
  apply IsHomogeneous.sum
  intro j _
  have h := (delta_hom (n := n) i j).mul (lap_hom hp i j)
  rwa [show 2 + (d - 2) = d by omega] at h

theorem inv_lap {p : Symbol n m} (hp : invariant p) (i j : Fin m) :
    invariant (lap i j p) := by
  intro g
  rw [← action_lap, hp g]

theorem inv_B {p : Symbol n m} (hp : invariant p) : invariant (B p) := by
  intro g
  simp only [B_apply, map_sum, map_mul, action_delta, ← action_lap, hp g]

theorem action_hom {d : ℕ} {p : Symbol n m} (hp : p.IsHomogeneous d)
    (g : Matrix (Fin n) (Fin n) ℝ) : (action g p).IsHomogeneous d := by
  have h (ij : Fin n × Fin m) :
      (∑ k : Fin n, C (g ij.1 k) * X (k, ij.2)).IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    intro k _
    exact isHomogeneous_C_mul_X _ _
  simpa only [action, one_mul] using hp.aeval _ h

theorem homogeneousComponent_action (g : Matrix (Fin n) (Fin n) ℝ) (d : ℕ)
    (p : Symbol n m) :
    homogeneousComponent d (action g p) = action g (homogeneousComponent d p) := by
  classical
  calc
    _ = ∑ e ∈ Finset.range (p.totalDegree + 1),
        homogeneousComponent d (action g (homogeneousComponent e p)) := by
      rw [← map_sum, ← map_sum, sum_homogeneousComponent]
    _ = _ := by
      simp only [homogeneousComponent_of_mem (action_hom (homogeneousComponent_isHomogeneous _ _) g),
        Finset.sum_ite_eq]
      split_ifs with hd
      · rfl
      · rw [homogeneousComponent_eq_zero _ _ (by simpa using hd), map_zero]

noncomputable def fixed (n m : ℕ) : Submodule ℝ (Symbol n m) where
  carrier := {p | invariant p}
  zero_mem' g := map_zero _
  add_mem' hp hq g := by rw [map_add, hp g, hq g]
  smul_mem' r p hp := by
    intro g
    rw [map_smul, hp g]

noncomputable def fixedHomogeneous (n m d : ℕ) : Submodule ℝ (Symbol n m) :=
  fixed n m ⊓ homogeneousSubmodule (Fin n × Fin m) ℝ d

/- The Casimir identity and positivity make the contraction operator injective
on each positive homogeneous degree. Finite dimensionality gives surjectivity. -/
theorem B_preimage {d : ℕ} (hnm : m < n) (hd : 2 ≤ d) {p : Symbol n m}
    (hp : invariant p) (hh : p.IsHomogeneous d) :
    ∃ q : Symbol n m, invariant q ∧ q.IsHomogeneous d ∧ B q = p := by
  let V := fixedHomogeneous n m d
  let H := homogeneousSubmodule (Fin n × Fin m) ℝ d
  let : FiniteDimensional ℝ H :=
    (Submodule.fg_iff_finiteDimensional H).mp (homogeneousSubmodule_fg (Fin n × Fin m) ℝ d)
  have hle : V ≤ H := inf_le_right
  let : FiniteDimensional ℝ V :=
    FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  let T : V →ₗ[ℝ] V := B.restrict (fun _ hx => ⟨inv_B hx.1, B_hom hd hx.2⟩)
  have hinj : Function.Injective T := by
    intro u v h
    apply Subtype.ext
    apply sub_eq_zero.mp
    let w : V := u - v
    have hw : (w.val : Symbol n m) = u.val - v.val := Submodule.coe_sub V u v
    rw [← hw]
    apply B_injective_on hnm (by omega : 0 < d) _ w.prop.2 (invariant_row w.prop.1)
    rw [hw, map_sub, sub_eq_zero]
    exact congrArg Subtype.val h
  obtain ⟨q, hq⟩ := LinearMap.injective_iff_surjective.mp hinj ⟨p, hp, hh⟩
  exact ⟨q.val, q.prop.1, q.prop.2, congrArg Subtype.val hq⟩

theorem generated_of_homogeneous (hnm : m < n) (d : ℕ) :
    ∀ p : Symbol n m, invariant p → p.IsHomogeneous d → p ∈ generated n m := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro p hp hh
    by_cases h0 : d = 0
    · have h := (totalDegree_eq_zero_iff_eq_C (p := p)).mp (by simpa [h0] using hh.totalDegree_le)
      rw [h]
      exact (generated n m).algebraMap_mem _
    by_cases h1 : d = 1
    · have hLap (i j : Fin m) : lap i j p = 0 := by
        rw [lap_apply]
        apply Finset.sum_eq_zero
        intro a _
        have hdeg := (hh.pderiv (i := (a, j))).totalDegree_le
        have hC := (totalDegree_eq_zero_iff_eq_C (p := pderiv (a, j) p)).mp
          (by simpa [h1] using hdeg)
        rw [hC, pderiv_C]
      have hB : B p = 0 := by simp [B_apply, hLap]
      have hz := B_injective_on hnm (by omega : 0 < d) p hh (invariant_row hp) hB
      rw [hz]
      exact (generated n m).zero_mem
    obtain ⟨q, hq, hqh, he⟩ := B_preimage hnm (by omega : 2 ≤ d) hp hh
    rw [← he, B_apply]
    apply Subalgebra.sum_mem
    intro i _
    apply Subalgebra.sum_mem
    intro j _
    refine (generated n m).mul_mem ?_ ?_
    · exact Algebra.subset_adjoin ⟨(i, j), rfl⟩
    · exact ih (d - 2) (by omega) _ (inv_lap hq _ _) (lap_hom hqh _ _)

theorem generated_of_invariant (hnm : m < n) {p : Symbol n m} (hp : invariant p) :
    p ∈ generated n m := by
  have hgen (d : ℕ) : homogeneousComponent d p ∈ generated n m := by
    apply generated_of_homogeneous hnm d _ _ (homogeneousComponent_isHomogeneous _ _)
    intro g
    rw [← homogeneousComponent_action, hp g]
  have hs : (∑ d ∈ Finset.range (p.totalDegree + 1), homogeneousComponent d p) ∈ generated n m :=
    Subalgebra.sum_mem _ (fun d _ => hgen d)
  rwa [sum_homogeneousComponent] at hs

end Generation


theorem constantCoeff_delta (i j : Fin m) :
    constantCoeff (delta (n := n) i j) = 0 := by
  simp [delta, map_sum, map_mul]

theorem constantCoeff_subst_delta (q : MvPolynomial (Fin m × Fin m) ℝ) :
    constantCoeff (aeval (fun ij : Fin m × Fin m => delta (n := n) ij.1 ij.2) q) =
      constantCoeff q := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p ij _ => simp only [map_mul, aeval_X, constantCoeff_delta, constantCoeff_X, mul_zero]

theorem nonunital_claim (hnm : m < n) (p : Symbol n m) :
    (constantCoeff p = 0 ∧ invariant p) ↔
      ∃ q : MvPolynomial (Fin m × Fin m) ℝ, constantCoeff q = 0 ∧
        aeval (fun ij : Fin m × Fin m => delta (n := n) ij.1 ij.2) q = p := by
  have hgen :
      (aeval (fun ij : Fin m × Fin m => delta (n := n) ij.1 ij.2)).range = generated n m :=
    aeval_range _
  constructor
  · rintro ⟨hp0, hp⟩
    have h := generated_of_invariant hnm hp
    rw [← hgen] at h
    obtain ⟨q, hq⟩ := h
    change aeval (fun ij : Fin m × Fin m => delta (n := n) ij.1 ij.2) q = p at hq
    exact ⟨q, by rw [← constantCoeff_subst_delta (n := n) q, hq, hp0], hq⟩
  · rintro ⟨q, hq0, rfl⟩
    refine ⟨by rw [constantCoeff_subst_delta, hq0], invariant_of_generated _ ?_⟩
    rw [← hgen]
    exact ⟨q, rfl⟩


end OMA.MO211444Proof

theorem OMA.solution : type_of% @OMA.S_mo_211444.main := by
  intro n m hnm p
  exact OMA.MO211444Proof.nonunital_claim hnm p
