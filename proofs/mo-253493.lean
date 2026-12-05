import OMAStatements.S_mo_253493

open Matrix NormedSpace
open scoped Matrix.Norms.Operator

namespace OMA.S_mo_253493

private noncomputable def entry {ι : Type*} [Fintype ι] (i j : ι) :
    Matrix ι ι ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)

private theorem exp_nonneg_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j) (i j : ι) : 0 ≤ exp A i j := by
  have hpow (n : ℕ) : ∀ k l, 0 ≤ (A ^ n) k l := by
    induction n with
    | zero =>
      intro k l
      simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    | succ n ih =>
      intro k l
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun m _ => mul_nonneg (ih k m) (hA m l)
  change 0 ≤ entry i j (exp A)
  rw [exp_eq_tsum ℝ, (entry i j).map_tsum (expSeries_summable' A)]
  apply tsum_nonneg
  intro n
  change 0 ≤ ((n.factorial : ℝ)⁻¹) * (A ^ n) i j
  exact mul_nonneg (by positivity) (hpow n i j)

/-- A nonnegative off-diagonal is enough for the exponential to preserve nonnegativity. -/
private theorem exp_nonneg_of_offDiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : ∀ i j, i ≠ j → 0 ≤ A i j) (i j : ι) : 0 ≤ exp A i j := by
  let c : ℝ := ∑ k, |A k k|
  let C : ℝ →+* Matrix ι ι ℝ := algebraMap ℝ _
  have hshift (k l : ι) : 0 ≤ (C c + A) k l := by
    simp only [C, Algebra.algebraMap_eq_smul_one, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply]
    split_ifs with h
    · subst l
      have hc : |A k k| ≤ c :=
        Finset.single_le_sum (fun p _ => abs_nonneg (A p p)) (Finset.mem_univ k)
      linarith [neg_abs_le (A k k)]
    · simpa using hA k l h
  have hcomm : Commute (C (-c)) (C c + A) := Algebra.commutes _ _
  have heq : A = C (-c) + (C c + A) := by simp [← add_assoc]
  have hC : exp (C (-c)) = C (Real.exp (-c)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.map_exp C (continuous_algebraMap ℝ _) _).symm
  calc
    0 ≤ Real.exp (-c) * exp (C c + A) i j :=
      mul_nonneg (Real.exp_nonneg _) (exp_nonneg_of_nonneg _ hshift _ _)
    _ = (C (Real.exp (-c)) * exp (C c + A)) i j := by
      simp [C, Algebra.algebraMap_eq_smul_one]
    _ = exp A i j := by
      have h : exp A = C (Real.exp (-c)) * exp (C c + A) := by
        calc
          exp A = exp (C (-c) + (C c + A)) := congrArg exp heq
          _ = exp (C (-c)) * exp (C c + A) := NormedSpace.exp_add_of_commute hcomm
          _ = _ := congrArg (fun M => M * exp (C c + A)) hC
      exact congrArg (fun M : Matrix ι ι ℝ => M i j) h.symm

/-- Differentiate the curve transported from time `s` to the final time `t`. -/
private theorem transported_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (v v' : ℝ → ι → ℝ) (t s : ℝ) (i : ι)
    (hv : ∀ j, HasDerivAt (fun r => v r j) (v' s j) s) :
    HasDerivAt (fun r => ((exp ((t - r) • A)).mulVec (v r)) i)
      ((exp ((t - s) • A)).mulVec (v' s - A.mulVec (v s)) i) s := by
  let E : ℝ → Matrix ι ι ℝ := fun r => exp ((t - r) • A)
  have hE (j : ι) : HasDerivAt (fun r => E r i j) ((-(E s * A)) i j) s := by
    have he : HasDerivAt (fun r : ℝ => exp (r • A) i j) ((E s * A) i j) (t - s) :=
      (entry i j).hasFDerivAt.comp_hasDerivAt _ (hasDerivAt_exp_smul_const A (t - s))
    simpa [E, Function.comp_def] using
      he.comp s ((hasDerivAt_const s t).sub (hasDerivAt_id s))
  have hd (j : ι) : HasDerivAt (fun r => E r i j * v r j)
      ((-(E s * A)) i j * v s j + E s i j * v' s j) s :=
    (hE j).mul (hv j)
  have hsum : HasDerivAt (fun r => ∑ j, E r i j * v r j)
      (∑ j, ((-(E s * A)) i j * v s j + E s i j * v' s j)) s :=
    HasDerivAt.fun_sum fun j _ => hd j
  have hvalue : (E s).mulVec (v' s - A.mulVec (v s)) i =
      ∑ j, ((-(E s * A)) i j * v s j + E s i j * v' s j) := by
    rw [Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_mulVec, Finset.sum_add_distrib,
      sub_eq_neg_add]
    simp [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
  change HasDerivAt (fun r => (E r).mulVec (v r) i)
    ((E s).mulVec (v' s - A.mulVec (v s)) i) s
  rw [hvalue]
  exact hsum

/-- A componentwise subsolution stays below the solution with the same initial vector. -/
private theorem subsolution_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : ∀ i j, i ≠ j → 0 ≤ A i j)
    (v v' : ℝ → ι → ℝ) (hv : ∀ s j, HasDerivAt (fun r => v r j) (v' s j) s)
    {t : ℝ} (ht : 0 ≤ t) (hsub : ∀ s ∈ Set.Icc 0 t, ∀ j, v' s j ≤ A.mulVec (v s) j)
    (i : ι) : v t i ≤ (exp (t • A)).mulVec (v 0) i := by
  let f : ℝ → ℝ := fun s => (exp ((t - s) • A)).mulVec (v s) i
  have hd (s : ℝ) : HasDerivAt f
      ((exp ((t - s) • A)).mulVec (v' s - A.mulVec (v s)) i) s :=
    transported_hasDerivAt A v v' t s i (hv s)
  have hanti : AntitoneOn f (Set.Icc 0 t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).hasDerivWithinAt) ?_
    intro s hs
    have hs' : s ∈ Set.Icc 0 t := interior_subset hs
    rw [Matrix.mulVec_apply, dotProduct]
    exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos
      (exp_nonneg_of_offDiag _ (fun k l hkl => mul_nonneg (sub_nonneg.mpr hs'.2) (hA k l hkl)) i j)
      (sub_nonpos.mpr (hsub s hs' j))
  simpa [f, exp_zero] using hanti (show (0 : ℝ) ∈ Set.Icc 0 t from ⟨le_rfl, ht⟩)
    (show t ∈ Set.Icc 0 t from ⟨ht, le_rfl⟩) ht

private theorem rate_succ {N : ℕ} (a : ℝ) {i j : Fin (2 * N + 1)}
    (hij : i.val + 1 = j.val) : diagonalRate N a j = diagonalRate N a i + a := by
  have hcast : (i.val : ℝ) + 1 = (j.val : ℝ) := by exact_mod_cast hij
  unfold diagonalRate
  rw [← hcast]
  ring

private theorem neighbor_card_le_two {N : ℕ} (i : Fin (2 * N + 1)) :
    (Finset.univ.filter (Adjacent i)).card ≤ 2 := by
  calc
    _ ≤ ({i.val + 1, i.val - 1} : Finset ℕ).card := by
      apply Finset.card_le_card_of_injOn Fin.val
      · intro j hj
        have h : Adjacent i j := (Finset.mem_filter.mp hj).2
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
        rcases h with h | h <;> omega
      · intro j _ k _ hjk
        exact Fin.ext hjk
    _ ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)

private theorem entry_bounds (N : ℕ) {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : Fin (2 * N + 1)) :
    Real.exp (diagonalRate N a i * t) ≤ solutionVector N a b t i ∧
      solutionVector N a b t i ≤ Real.exp ((diagonalRate N a i + 2 * b * Real.exp a) * t) := by
  let d := diagonalRate N a
  let A := tridiagonal N a b
  let K := 2 * b * Real.exp a
  let v (c s : ℝ) (j : Fin (2 * N + 1)) := Real.exp ((d j + c) * s)
  let v' (c s : ℝ) (j : Fin (2 * N + 1)) := (d j + c) * v c s j
  have hv (c s : ℝ) (j : Fin (2 * N + 1)) :
      HasDerivAt (fun r => v c r j) (v' c s j) s := by
    simpa [v, v', Function.comp_def, mul_comm] using
      (Real.hasDerivAt_exp ((d j + c) * s)).comp s ((hasDerivAt_id s).const_mul (d j + c))
  have hzero (c : ℝ) : v c 0 = fun _ => 1 := by
    funext j
    simp [v]
  have hA (j k : Fin (2 * N + 1)) (hjk : j ≠ k) : 0 ≤ A j k := by
    simp only [A, tridiagonal, Matrix.add_apply, Matrix.diagonal_apply_ne _ hjk, zero_add,
      Matrix.of_apply]
    split_ifs <;> first | exact hb | exact le_rfl
  have hrow (c s : ℝ) (j : Fin (2 * N + 1)) :
      A.mulVec (v c s) j = d j * v c s j +
        ∑ k ∈ Finset.univ.filter (Adjacent j), b * v c s k := by
    dsimp only [A]
    rw [tridiagonal, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal,
      Matrix.mulVec_apply, dotProduct, Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : Adjacent j k <;> simp [Matrix.row, h]
  have hlower (s : ℝ) (_ : s ∈ Set.Icc 0 t) (j : Fin (2 * N + 1)) :
      v' 0 s j ≤ A.mulVec (v 0 s) j := by
    rw [hrow, show v' 0 s j = d j * v 0 s j by simp [v']]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => mul_nonneg hb (Real.exp_nonneg _))
  have hupper (s : ℝ) (hs : s ∈ Set.Icc 0 t) (j : Fin (2 * N + 1)) :
      A.mulVec (v K s) j ≤ v' K s j := by
    have hneighbor (k : Fin (2 * N + 1)) (hk : Adjacent j k) : d k ≤ d j + a := by
      rcases hk with h | h
      · exact (rate_succ a h).le
      · have he : d j = d k + a := rate_succ a h
        linarith
    have hterm (k : Fin (2 * N + 1)) (hk : Adjacent j k) :
        b * v K s k ≤ b * Real.exp a * v K s j := by
      have harg : (d k + K) * s ≤ (d j + K) * s + a := calc
        _ ≤ (d j + a + K) * s :=
          mul_le_mul_of_nonneg_right (add_le_add (hneighbor k hk) (le_refl K)) hs.1
        _ = (d j + K) * s + a * s := by ring
        _ ≤ _ := add_le_add (le_refl _) (mul_le_of_le_one_right ha (hs.2.trans ht.2))
      have hexp := Real.exp_le_exp.mpr harg
      rw [Real.exp_add] at hexp
      simpa [v, mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_left hexp hb
    have hsum : ∑ k ∈ Finset.univ.filter (Adjacent j), b * v K s k ≤ K * v K s j := calc
      _ ≤ ∑ _k ∈ Finset.univ.filter (Adjacent j), b * Real.exp a * v K s j :=
        Finset.sum_le_sum fun k hk => hterm k (Finset.mem_filter.mp hk).2
      _ = ((Finset.univ.filter (Adjacent j)).card : ℝ) * (b * Real.exp a * v K s j) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (b * Real.exp a * v K s j) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast neighbor_card_le_two j)
          (mul_nonneg (mul_nonneg hb (Real.exp_nonneg _)) (Real.exp_nonneg _))
      _ = _ := by dsimp [K]; ring
    rw [hrow]
    change _ ≤ (d j + K) * v K s j
    rw [add_mul]
    exact add_le_add (le_refl _) hsum
  have hlo := subsolution_le A hA (v 0) (v' 0) (hv 0) ht.1 hlower i
  rw [hzero] at hlo
  have hhi := subsolution_le A hA (fun s => -v K s) (fun s => -v' K s)
    (fun s j => (hv K s j).neg) ht.1 (fun s hs j => by
      rw [Matrix.mulVec_neg]
      exact neg_le_neg (hupper s hs j)) i
  simp only [hzero, Matrix.mulVec_neg, Pi.neg_apply, neg_le_neg_iff] at hhi
  exact ⟨by simpa [v, d, A, solutionVector] using hlo, hhi⟩

end OMA.S_mo_253493

open OMA.S_mo_253493 in
theorem OMA.solution : type_of% @OMA.S_mo_253493.main := by
  intro a b t ha hb ht
  let K := 2 * b * Real.exp a
  refine ⟨Real.exp ((K + a) * t), Real.exp ((K - a) * t),
    Real.exp_pos _, Real.exp_pos _, ?_⟩
  intro N i j hij
  have hstep := rate_succ a hij
  obtain ⟨hi₀, hi₁⟩ := entry_bounds N ha hb.le ht i
  obtain ⟨hj₀, hj₁⟩ := entry_bounds N ha hb.le ht j
  change solutionVector N a b t i ≤ Real.exp ((diagonalRate N a i + K) * t) at hi₁
  change solutionVector N a b t j ≤ Real.exp ((diagonalRate N a j + K) * t) at hj₁
  constructor
  · calc
      _ ≤ Real.exp ((diagonalRate N a j + K) * t) / Real.exp (diagonalRate N a i * t) :=
        div_le_div_of_nonneg_right hj₁ ((Real.exp_pos _).trans_le hi₀).le |>.trans
          (div_le_div_of_nonneg_left (Real.exp_nonneg _) (Real.exp_pos _) hi₀)
      _ = _ := by rw [← Real.exp_sub, hstep]; congr 1; ring
  · calc
      _ ≤ Real.exp ((diagonalRate N a i + K) * t) / Real.exp (diagonalRate N a j * t) :=
        div_le_div_of_nonneg_right hi₁ ((Real.exp_pos _).trans_le hj₀).le |>.trans
          (div_le_div_of_nonneg_left (Real.exp_nonneg _) (Real.exp_pos _) hj₀)
      _ = _ := by rw [← Real.exp_sub, hstep]; congr 1; ring
