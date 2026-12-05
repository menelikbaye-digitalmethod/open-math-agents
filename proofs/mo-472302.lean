import OMAStatements.S_mo_472302

/-!
Take `α = 2 ^ γ` and `β = 1 / γ` for a suitable `γ > 0`, so that `α ^ β = 2`.

* Exponential polynomials. A function `x ↦ ∑_{i ≤ m} q_i(x) exp (i c x)` (`c ≠ 0`, the `q_i` real
  polynomials, not all zero) has finitely many real zeros. Induction on `m` and on the degree of
  `q_0`: if `q_0 = 0`, factor out `exp (c x)`; if only `q_0` is nonzero, this is a polynomial;
  otherwise the derivative is an exponential polynomial of the same shape, not identically zero,
  in which `q_0` is replaced by `q_0'`, and by Rolle's theorem a function whose derivative has
  finitely many zeros has finitely many zeros.
* For a nonzero `p ∈ ℚ[X, Y]` and `γ > 0`, `γ ^ N p(2 ^ γ, 1 / γ)` is such an exponential
  polynomial in `γ` (with `c = log 2`), not identically zero. So `p(2 ^ γ, 1 / γ) = 0` for only
  finitely many `γ > 0`.
* There are countably many `p`, so the bad `γ` form a countable set, whose complement is dense:
  some `γ > 0` is good, and then `2 ^ γ` and `1 / γ` are algebraically independent (hence
  irrational).
-/

open Polynomial

namespace MO472302

/-- Rolle: if the derivative has finitely many zeros, so has the function. -/
theorem finite_zeros_of_deriv {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hF : {x | f' x = 0}.Finite) : {x | f x = 0}.Finite := by
  classical
  let g : ℝ → WithTop ℝ := fun z => (hF.toFinset.filter (fun c => z ≤ c)).min
  have key : ∀ z z', f z = 0 → f z' = 0 → z < z' → g z < g z' := by
    intro z z' hz hz' hlt
    obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero hlt
      (fun x _ => (hd x).continuousAt.continuousWithinAt) (hz.trans hz'.symm) (fun x _ => hd x)
    have h1 : g z ≤ (c : WithTop ℝ) :=
      Finset.min_le (Finset.mem_filter.mpr ⟨hF.mem_toFinset.mpr hc0, hc.1.le⟩)
    have h2 : ((z' : ℝ) : WithTop ℝ) ≤ g z' :=
      Finset.le_min fun a ha => WithTop.coe_le_coe.mpr (Finset.mem_filter.mp ha).2
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hc.2) h2)
  have hinj : Set.InjOn g {x | f x = 0} := by
    intro z hz z' hz' h
    rcases lt_trichotomy z z' with hlt | heq | hgt
    · exact absurd h (key z z' hz hz' hlt).ne
    · exact heq
    · exact absurd h (key z' z hz' hz hgt).ne'
  refine Set.Finite.of_finite_image ?_ hinj
  refine Set.Finite.subset ((Set.finite_singleton (⊤ : WithTop ℝ)).union
    (hF.image (fun a : ℝ => (a : WithTop ℝ)))) ?_
  rintro _ ⟨z, -, rfl⟩
  rcases (hF.toFinset.filter (fun c => z ≤ c)).eq_empty_or_nonempty with he | hne
  · left
    exact Finset.min_eq_top.mpr he
  · right
    obtain ⟨a, ha⟩ := Finset.min_of_nonempty hne
    exact ⟨a, hF.mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_of_min ha)).1, ha.symm⟩

/-- The exponential polynomial `∑_{i ≤ m} q_i(x) exp (i c x)`. -/
noncomputable def expPoly (c : ℝ) (m : ℕ) (q : ℕ → ℝ[X]) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (m + 1), (q i).eval x * Real.exp ((i : ℝ) * c * x)

/-- The coefficients of the derivative of an exponential polynomial. -/
noncomputable def Dq (c : ℝ) (q : ℕ → ℝ[X]) (i : ℕ) : ℝ[X] :=
  derivative (q i) + C ((i : ℝ) * c) * q i

theorem hasDerivAt_expPoly (c : ℝ) (m : ℕ) (q : ℕ → ℝ[X]) (x : ℝ) :
    HasDerivAt (expPoly c m q) (expPoly c m (Dq c q) x) x := by
  have h : ∀ i ∈ Finset.range (m + 1),
      HasDerivAt (fun y => (q i).eval y * Real.exp ((i : ℝ) * c * y))
        ((Dq c q i).eval x * Real.exp ((i : ℝ) * c * x)) x := by
    intro i _
    have h1 := (q i).hasDerivAt x
    have h2 : HasDerivAt (fun y : ℝ => Real.exp ((i : ℝ) * c * y))
        (Real.exp ((i : ℝ) * c * x) * ((i : ℝ) * c)) x := by
      simpa using ((hasDerivAt_id x).const_mul ((i : ℝ) * c)).exp
    have h3 := h1.mul h2
    have e : (Dq c q i).eval x * Real.exp ((i : ℝ) * c * x)
        = eval x (derivative (q i)) * Real.exp ((i : ℝ) * c * x)
          + eval x (q i) * (Real.exp ((i : ℝ) * c * x) * ((i : ℝ) * c)) := by
      simp only [Dq, eval_add, eval_mul, eval_C]
      ring
    rw [e]
    exact h3
  exact HasDerivAt.fun_sum h

theorem Dq_ne_zero (c : ℝ) (hc : c ≠ 0) (q : ℕ → ℝ[X]) (i : ℕ) (hi : i ≠ 0) (hq : q i ≠ 0) :
    Dq c q i ≠ 0 := by
  intro h
  have hcc : (i : ℝ) * c ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hi) hc
  have h1 : C ((i : ℝ) * c) * q i = -derivative (q i) := by
    rw [Dq] at h
    linear_combination h
  have h2 := congrArg degree h1
  rw [degree_C_mul hcc, degree_neg] at h2
  exact (degree_derivative_lt hq).ne h2.symm

theorem expPoly_succ (c : ℝ) (m : ℕ) (q : ℕ → ℝ[X]) (x : ℝ) :
    expPoly c (m + 1) q x
      = Real.exp (c * x) * expPoly c m (fun i => q (i + 1)) x + (q 0).eval x := by
  have h := Finset.sum_range_succ' (fun i => (q i).eval x * Real.exp ((i : ℝ) * c * x)) (m + 1)
  have h2 : Real.exp (c * x) * expPoly c m (fun i => q (i + 1)) x
      = ∑ i ∈ Finset.range (m + 1),
          (q (i + 1)).eval x * Real.exp (((i + 1 : ℕ) : ℝ) * c * x) := by
    show Real.exp (c * x) * ∑ i ∈ Finset.range (m + 1),
      (q (i + 1)).eval x * Real.exp ((i : ℝ) * c * x) = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show ((i + 1 : ℕ) : ℝ) * c * x = c * x + (i : ℝ) * c * x by push_cast; ring,
      Real.exp_add]
    ring
  show ∑ i ∈ Finset.range (m + 1 + 1), (q i).eval x * Real.exp ((i : ℝ) * c * x) = _
  rw [h, h2]
  simp

theorem finite_zeros (c : ℝ) (hc : c ≠ 0) : ∀ (m : ℕ) (q : ℕ → ℝ[X]),
    (∃ i, i ≤ m ∧ q i ≠ 0) → {x | expPoly c m q x = 0}.Finite := by
  intro m
  induction m with
  | zero =>
    rintro q ⟨i, hi, hq⟩
    obtain rfl : i = 0 := by omega
    have h : {x | expPoly c 0 q x = 0} = {x | (q 0).IsRoot x} := by
      ext x
      simp [expPoly, IsRoot]
    rw [h]
    exact Polynomial.finite_setOfPred_isRoot hq
  | succ m ih =>
    intro q hq
    generalize hd : (q 0).degree = d
    induction d using WellFoundedLT.induction generalizing q with
    | ind d ihd =>
      by_cases h0 : q 0 = 0
      · have hq' : ∃ i, i ≤ m ∧ q (i + 1) ≠ 0 := by
          obtain ⟨i, hi, hqi⟩ := hq
          have hi0 : i ≠ 0 := fun e => hqi (e ▸ h0)
          exact ⟨i - 1, by omega, by rwa [show i - 1 + 1 = i by omega]⟩
        refine (ih (fun i => q (i + 1)) hq').subset fun x hx => ?_
        have h1 : expPoly c (m + 1) q x = 0 := hx
        rw [expPoly_succ, h0, eval_zero, add_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_left (Real.exp_pos _).ne'
      · by_cases hrest : ∀ i, i ≤ m → q (i + 1) = 0
        · refine (Polynomial.finite_setOfPred_isRoot h0).subset fun x hx => ?_
          have h1 : expPoly c (m + 1) q x = 0 := hx
          have h2 : expPoly c m (fun i => q (i + 1)) x = 0 :=
            Finset.sum_eq_zero fun i hi => by
              show (q (i + 1)).eval x * Real.exp ((i : ℝ) * c * x) = 0
              rw [hrest i (by have := Finset.mem_range.mp hi; omega), eval_zero, zero_mul]
          rw [expPoly_succ, h2, mul_zero, zero_add] at h1
          exact h1
        · rw [not_forall] at hrest
          obtain ⟨i, hi⟩ := hrest
          rw [Classical.not_imp] at hi
          have hlt : (Dq c q 0).degree < d := by
            have e : Dq c q 0 = derivative (q 0) := by simp [Dq]
            rw [e, ← hd]
            exact degree_derivative_lt h0
          have hD : {x | expPoly c (m + 1) (Dq c q) x = 0}.Finite :=
            ihd _ hlt (Dq c q) ⟨i + 1, by omega, Dq_ne_zero c hc q (i + 1) (by omega) hi.2⟩ rfl
          exact finite_zeros_of_deriv (fun x => hasDerivAt_expPoly c (m + 1) q x) hD

/-- The largest exponent of the first variable. -/
noncomputable def degX (p : MvPolynomial (Fin 2) ℚ) : ℕ := p.support.sup fun d => d 0

/-- The largest exponent of the second variable. -/
noncomputable def degY (p : MvPolynomial (Fin 2) ℚ) : ℕ := p.support.sup fun d => d 1

/-- The polynomial coefficients of the exponential polynomial attached to `p`. -/
noncomputable def qOf (p : MvPolynomial (Fin 2) ℚ) (i : ℕ) : ℝ[X] :=
  ∑ d ∈ p.support.filter (fun d => d 0 = i),
    C ((MvPolynomial.coeff d p : ℚ) : ℝ) * X ^ (degY p - d 1)

theorem aeval_eq (p : MvPolynomial (Fin 2) ℚ) (a b : ℝ) :
    MvPolynomial.aeval ![a, b] p
      = ∑ d ∈ p.support, ((MvPolynomial.coeff d p : ℚ) : ℝ) * (a ^ d 0 * b ^ d 1) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fin.prod_univ_two, eq_ratCast]
  rfl

theorem scaled_eq (p : MvPolynomial (Fin 2) ℚ) (γ : ℝ) (hγ : 0 < γ) :
    γ ^ degY p * MvPolynomial.aeval ![(2 : ℝ) ^ γ, 1 / γ] p
      = expPoly (Real.log 2) (degX p) (qOf p) γ := by
  rw [aeval_eq, Finset.mul_sum]
  have hmaps : ∀ d ∈ p.support, d 0 ∈ Finset.range (degX p + 1) := fun d hd =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun d : Fin 2 →₀ ℕ => d 0) hd))
  unfold expPoly
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [qOf, eval_finsetSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  obtain ⟨hd1, hd2⟩ := Finset.mem_filter.mp hd
  have hN : d 1 ≤ degY p := Finset.le_sup (f := fun d : Fin 2 →₀ ℕ => d 1) hd1
  have e : γ ^ degY p = γ ^ (degY p - d 1) * γ ^ d 1 := by
    rw [← pow_add, Nat.sub_add_cancel hN]
  have h1 : γ ^ degY p * (1 / γ) ^ d 1 = γ ^ (degY p - d 1) := by
    rw [e, one_div, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hγ.ne'), mul_one]
  have h2 : ((2 : ℝ) ^ γ) ^ d 0 = Real.exp ((i : ℝ) * Real.log 2 * γ) := by
    rw [Real.rpow_def_of_pos two_pos, ← Real.exp_nat_mul, hd2]
    congr 1
    ring
  rw [eval_mul, eval_C, eval_pow, eval_X, ← h1, ← h2]
  ring

theorem qOf_ne_zero (p : MvPolynomial (Fin 2) ℚ) (hp : p ≠ 0) :
    ∃ i, i ≤ degX p ∧ qOf p i ≠ 0 := by
  obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hp
  refine ⟨e 0, Finset.le_sup (f := fun d : Fin 2 →₀ ℕ => d 0) he, fun h => ?_⟩
  have hc := congrArg (fun r : ℝ[X] => r.coeff (degY p - e 1)) h
  simp only [qOf, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
  rw [Finset.sum_eq_single e] at hc
  · rw [if_pos rfl] at hc
    exact MvPolynomial.mem_support_iff.mp he (by exact_mod_cast hc)
  · intro b hb hbe
    obtain ⟨hb1, hb2⟩ := Finset.mem_filter.mp hb
    have hbN : b 1 ≤ degY p := Finset.le_sup (f := fun d : Fin 2 →₀ ℕ => d 1) hb1
    have heN : e 1 ≤ degY p := Finset.le_sup (f := fun d : Fin 2 →₀ ℕ => d 1) he
    rw [if_neg]
    intro hk
    apply hbe
    ext j
    fin_cases j
    · exact hb2
    · show b 1 = e 1
      omega
  · intro hne
    exact (hne (Finset.mem_filter.mpr ⟨he, rfl⟩)).elim

theorem finite_bad (p : MvPolynomial (Fin 2) ℚ) (hp : p ≠ 0) :
    {γ : ℝ | 0 < γ ∧ MvPolynomial.aeval ![(2 : ℝ) ^ γ, 1 / γ] p = 0}.Finite := by
  have hc : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  refine (finite_zeros (Real.log 2) hc (degX p) (qOf p) (qOf_ne_zero p hp)).subset ?_
  rintro γ ⟨hγ, h⟩
  show expPoly (Real.log 2) (degX p) (qOf p) γ = 0
  rw [← scaled_eq p γ hγ, h, mul_zero]

theorem countable_mvPoly : Countable (MvPolynomial (Fin 2) ℚ) := by
  rw [← Cardinal.mk_le_aleph0_iff]
  exact (MvPolynomial.cardinalMk_le_max (σ := Fin 2) (R := ℚ)).trans
    (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)

end MO472302

open MO472302 in
theorem OMA.solution : type_of% @OMA.S_mo_472302.main := by
  have hcount : Countable (MvPolynomial (Fin 2) ℚ) := countable_mvPoly
  have hB : (⋃ p : {p : MvPolynomial (Fin 2) ℚ // p ≠ 0},
      {γ : ℝ | 0 < γ ∧ MvPolynomial.aeval ![(2 : ℝ) ^ γ, 1 / γ] p.1 = 0}).Countable :=
    Set.countable_iUnion fun p => (finite_bad p.1 p.2).countable
  obtain ⟨γ, hγ0, hγ⟩ :=
    (hB.dense_compl ℝ).inter_open_nonempty (Set.Ioi 0) isOpen_Ioi ⟨1, Set.mem_Ioi.mpr one_pos⟩
  have hγ0' : (0 : ℝ) < γ := hγ0
  have hind : AlgebraicIndependent ℚ (![(2 : ℝ) ^ γ, 1 / γ] : Fin 2 → ℝ) := by
    rw [algebraicIndependent_iff]
    intro p hp
    by_contra hne
    exact hγ (Set.mem_iUnion.mpr ⟨⟨p, hne⟩, hγ0', hp⟩)
  refine ⟨(2 : ℝ) ^ γ, 1 / γ, Real.rpow_pos_of_pos two_pos γ,
    (hind.transcendental 0).irrational, (hind.transcendental 1).irrational, hind, 2, ?_⟩
  rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hγ0'.ne', Real.rpow_one]
  norm_num
