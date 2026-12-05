import OMAStatements.S_oeis_a134972

/-!
# Proof of OEIS A134972: 2/phi as a series in exp(-k*Pi) with A225701 coefficients

We prove Simon Plouffe's identity
`HasSum (fun k : ℕ => ((a k : ℚ) : ℝ) * Real.exp (-((k : ℝ) * Real.pi))) (2 / Real.goldenRatio)`,
where `a k` is the coefficient of `X^k` in `chi(X)^5 / chi(X^5)` with `chi(X) = Prod_{n>=0} (1 + X^(2n+1))`.

The proof has four parts:
1. Jacobi theta functions `th3`, `th4`, `th2`, degree-2 lattice identities, and Poisson summation.
2. Elementary direct-induction Jacobi triple product and product formulas for `th3` and `th2 * th3 * th4`.
3. The Weber class invariant `weberG c = exp(c/24) * chi(exp(-c)) / 2^(1/4)`, proved to satisfy
   `weberG pi = 1`, `weberG (pi / 5) = weberG (5 * pi)`, and via the 2D lattice bijection
   `(a, b) |-> (a + 2b, 2a - b)` the degree-5 identity
   `th3 c ^ 2 / th3 (5 * c) ^ 2 = 1 + 2 * weberG c / weberG (5 * c) ^ 5`,
   yielding `(v^2 - v - 1)^2 * (v^2 + 1) = 0` for `v = weberG (5 * pi)` and hence `v = Real.goldenRatio`.
4. Power-series stabilization, positive-coefficient majorization at `r = 1/4`, and dominated convergence
   for `HasSum` at `q = exp(-pi)`.
-/

open OMA.S_oeis_a134972

/-!
Part 1: Theta Functions, Degree-2 Lattice Identities, and Poisson Summation
-/

private noncomputable def th3 (c : ℝ) : ℝ :=
  ∑' n : ℤ, Real.exp (-c * (n : ℝ) ^ 2)

private noncomputable def th4 (c : ℝ) : ℝ :=
  ∑' n : ℤ, (-1 : ℝ) ^ n.natAbs * Real.exp (-c * (n : ℝ) ^ 2)

private noncomputable def th2 (c : ℝ) : ℝ :=
  ∑' n : ℤ, Real.exp (-c * ((n : ℝ) + 1 / 2) ^ 2)

private def evenOddIntEquiv : ℤ ⊕ ℤ ≃ ℤ where
  toFun := Sum.elim (fun n => 2 * n) (fun n => 2 * n + 1)
  invFun m := if m % 2 = 0 then Sum.inl (m / 2) else Sum.inr ((m - 1) / 2)
  left_inv x := by
    rcases x with n | n
    · dsimp only [Sum.elim_inl]
      split_ifs
      · congr 1; omega
      · omega
    · dsimp only [Sum.elim_inr]
      split_ifs
      · omega
      · congr 1; omega
  right_inv m := by
    dsimp only
    split_ifs <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> omega

private def parityPairEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun := Sum.elim (fun p => (p.1 + p.2, p.1 - p.2)) (fun p => (p.1 + p.2 + 1, p.1 - p.2))
  invFun p :=
    if (p.1 + p.2) % 2 = 0 then
      Sum.inl ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
    else
      Sum.inr ((p.1 + p.2 - 1) / 2, (p.1 - p.2 - 1) / 2)
  left_inv x := by
    rcases x with ⟨u, v⟩ | ⟨u, v⟩
    · dsimp only [Sum.elim_inl]
      split_ifs
      · congr 1; ext <;> dsimp only <;> omega
      · omega
    · dsimp only [Sum.elim_inr]
      split_ifs
      · omega
      · congr 1; ext <;> dsimp only <;> omega
  right_inv p := by
    rcases p with ⟨a, b⟩
    dsimp only
    split_ifs <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> ext <;> dsimp only <;> omega

private def intSplitZeroEquiv : (Unit ⊕ ℕ) ⊕ ℕ ≃ ℤ where
  toFun
    | Sum.inl (Sum.inl ()) => 0
    | Sum.inl (Sum.inr n) => (n : ℤ) + 1
    | Sum.inr n => -((n : ℤ) + 1)
  invFun m :=
    if m = 0 then Sum.inl (Sum.inl ())
    else if 0 < m then Sum.inl (Sum.inr (m - 1).toNat)
    else Sum.inr (-m - 1).toNat
  left_inv x := by
    rcases x with (⟨⟩ | n) | n
    · simp
    · dsimp only
      split_ifs
      · omega
      · congr 2; omega
      · omega
    · dsimp only
      split_ifs
      · omega
      · omega
      · congr 1; omega
  right_inv m := by
    dsimp only
    split_ifs <;> dsimp only <;> omega

private lemma tsum_int_split_zero {f : ℤ → ℝ} (hf : Summable f) :
    (∑' m : ℤ, f m) = f 0 + ∑' n : ℕ, (f ((n : ℤ) + 1) + f (-((n : ℤ) + 1))) := by
  have hsum := (intSplitZeroEquiv.summable_iff (f := f)).mpr hf
  have h1 := hsum.comp_injective Sum.inl_injective
  have h2 := hsum.comp_injective Sum.inr_injective
  have h1a := h1.comp_injective Sum.inl_injective
  have h1b := h1.comp_injective Sum.inr_injective
  rw [← intSplitZeroEquiv.tsum_eq]
  change (∑' x : (Unit ⊕ ℕ) ⊕ ℕ, (f ∘ intSplitZeroEquiv) x) = _
  rw [h1.tsum_sum h2]
  change (∑' x : Unit ⊕ ℕ, ((f ∘ intSplitZeroEquiv) ∘ Sum.inl) x) + _ = _
  rw [h1a.tsum_sum h1b]
  have h0 : (∑' u : Unit, ((f ∘ intSplitZeroEquiv) ∘ Sum.inl) (Sum.inl u)) = f 0 := by
    rw [tsum_fintype, Fintype.sum_unique]
    rfl
  rw [h0, add_assoc]
  congr 1
  exact (h1b.tsum_add h2).symm

private lemma even_natAbs_iff (a : ℤ) : Even a.natAbs ↔ Even a := by
  rw [Nat.even_iff, Int.even_iff]
  omega

private lemma neg_one_pow_natAbs_mul (a b : ℤ) :
    (-1 : ℝ) ^ a.natAbs * (-1 : ℝ) ^ b.natAbs = (-1 : ℝ) ^ (a + b).natAbs := by
  rw [← pow_add]
  have hpar : Even (a.natAbs + b.natAbs) ↔ Even (a + b).natAbs := by
    rw [Nat.even_add, even_natAbs_iff, even_natAbs_iff, even_natAbs_iff, Int.even_add]
  rcases Nat.even_or_odd (a.natAbs + b.natAbs) with h | h
  · rw [h.neg_one_pow, (hpar.mp h).neg_one_pow]
  · have h2 : Odd (a + b).natAbs := by
      rcases Nat.even_or_odd (a + b).natAbs with he | ho
      · exact absurd (hpar.mpr he) (Nat.not_even_iff_odd.mpr h)
      · exact ho
    rw [h.neg_one_pow, h2.neg_one_pow]

private lemma neg_one_pow_natAbs_neg (a : ℤ) :
    (-1 : ℝ) ^ (-a).natAbs = (-1 : ℝ) ^ a.natAbs := by
  rw [Int.natAbs_neg]

private lemma neg_one_pow_natAbs_two_mul (u : ℤ) :
    (-1 : ℝ) ^ (2 * u).natAbs = 1 := by
  have he : Even (2 * u).natAbs := by
    rw [even_natAbs_iff]
    exact even_two_mul u
  exact he.neg_one_pow

private lemma neg_one_pow_natAbs_two_mul_add_one (u : ℤ) :
    (-1 : ℝ) ^ (2 * u + 1).natAbs = -1 := by
  have ho : Odd (2 * u + 1).natAbs := by
    rcases Nat.even_or_odd (2 * u + 1).natAbs with he | ho
    · rw [even_natAbs_iff] at he
      rcases he with ⟨k, hk⟩
      omega
    · exact ho
  exact ho.neg_one_pow

private lemma summable_exp_neg_mul_int_sq {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℤ => Real.exp (-c * (n : ℝ) ^ 2) := by
  have hr0 : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
  have hr1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hnat : Summable fun m : ℕ => Real.exp (-c * (m : ℝ) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun m => ?_)
      (summable_geometric_of_lt_one hr0 hr1)
    have hm : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
      cases m with
      | zero => norm_num
      | succ m =>
        have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by norm_cast; omega
        nlinarith
    calc
      Real.exp (-c * (m : ℝ) ^ 2) ≤ Real.exp (-c * (m : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      _ = Real.exp ((m : ℕ) * (-c)) := by congr 1; ring
      _ = (Real.exp (-c)) ^ m := Real.exp_nat_mul (-c) m
  have hneg : Summable fun m : ℕ => Real.exp (-c * ((-m : ℤ) : ℝ) ^ 2) := by
    simpa only [Int.cast_neg, Int.cast_natCast, neg_sq] using hnat
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨by simpa using hnat, hneg⟩

private lemma summable_th3 {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℤ => Real.exp (-c * (n : ℝ) ^ 2) :=
  summable_exp_neg_mul_int_sq hc

private lemma summable_th4 {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℤ => (-1 : ℝ) ^ n.natAbs * Real.exp (-c * (n : ℝ) ^ 2) := by
  refine ((summable_th3 hc).norm.congr fun n => ?_).of_norm
  simp only [Real.norm_eq_abs, abs_mul, abs_neg_one_pow, one_mul]

private lemma summable_th2 {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℤ => Real.exp (-c * ((n : ℝ) + 1 / 2) ^ 2) := by
  have h := summable_exp_neg_mul_int_sq (by linarith : (0 : ℝ) < c / 4)
  have hsum := (evenOddIntEquiv.summable_iff).mpr h
  refine (hsum.comp_injective Sum.inr_injective).congr fun n => ?_
  simp only [Function.comp_apply, evenOddIntEquiv, Equiv.coe_fn_mk, Sum.elim_inr, Int.cast_add,
    Int.cast_mul, Int.cast_ofNat, Int.cast_one]
  congr 1
  ring

private lemma summable_prod_of_norm {f g : ℤ → ℝ}
    (hf : Summable fun x => ‖f x‖) (hg : Summable fun y => ‖g y‖) :
    Summable fun p : ℤ × ℤ => f p.1 * g p.2 := by
  have hnorm : Summable fun p : ℤ × ℤ => ‖f p.1 * g p.2‖ := by
    have hprod : Summable fun p : ℤ × ℤ => ‖f p.1‖ * ‖g p.2‖ := by
      refine (summable_prod_of_nonneg fun p => mul_nonneg (norm_nonneg _) (norm_nonneg _)).mpr ?_
      refine ⟨fun x => hg.mul_left ‖f x‖, ?_⟩
      simp only [tsum_mul_left]
      exact hf.mul_right (∑' y, ‖g y‖)
    refine hprod.congr fun p => ?_
    rw [norm_mul]
  exact hnorm.of_norm

private lemma tsum_mul_tsum_eq_tsum_prod {f g : ℤ → ℝ}
    (hf : Summable fun x => ‖f x‖) (hg : Summable fun y => ‖g y‖) :
    (∑' x : ℤ, f x) * (∑' y : ℤ, g y) = ∑' p : ℤ × ℤ, f p.1 * g p.2 := by
  have hp := summable_prod_of_norm hf hg
  rw [hp.tsum_prod]
  simp only [tsum_mul_left, tsum_mul_right]

private lemma th3_sq_eq {c : ℝ} (hc : 0 < c) :
    th3 c ^ 2 = th3 (2 * c) ^ 2 + th2 (2 * c) ^ 2 := by
  have h3 := summable_th3 hc
  have hprod : Summable fun p : ℤ × ℤ =>
      Real.exp (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
    have hp := summable_prod_of_norm h3.norm h3.norm
    refine hp.congr fun p => ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have hL : th3 c ^ 2 = ∑' p : ℤ × ℤ, Real.exp (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
    rw [sq, th3, tsum_mul_tsum_eq_tsum_prod h3.norm h3.norm]
    refine tsum_congr fun p => ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have hsum := (parityPairEquiv.summable_iff (f := fun p : ℤ × ℤ =>
    Real.exp (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)))).mpr hprod
  have h1 := hsum.comp_injective Sum.inl_injective
  have h2 := hsum.comp_injective Sum.inr_injective
  rw [hL, ← parityPairEquiv.tsum_eq]
  change (∑' x : (ℤ × ℤ) ⊕ (ℤ × ℤ),
    ((fun p : ℤ × ℤ => Real.exp (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) ∘ parityPairEquiv) x) = _
  rw [h1.tsum_sum h2]
  have h2c : 0 < 2 * c := by linarith
  have hA := summable_th3 h2c
  have hB := summable_th2 h2c
  congr 1
  · rw [sq, th3, tsum_mul_tsum_eq_tsum_prod hA.norm hA.norm]
    refine tsum_congr fun p => ?_
    simp only [Function.comp_apply, parityPairEquiv, Equiv.coe_fn_mk, Sum.elim_inl,
      Int.cast_add, Int.cast_sub, ← Real.exp_add]
    congr 1
    ring
  · rw [sq, th2, tsum_mul_tsum_eq_tsum_prod hB.norm hB.norm]
    refine tsum_congr fun p => ?_
    simp only [Function.comp_apply, parityPairEquiv, Equiv.coe_fn_mk, Sum.elim_inr,
      Int.cast_add, Int.cast_sub, Int.cast_one, ← Real.exp_add]
    congr 1
    ring

private lemma th4_sq_eq {c : ℝ} (hc : 0 < c) :
    th4 c ^ 2 = th3 (2 * c) ^ 2 - th2 (2 * c) ^ 2 := by
  have h4n : Summable fun n : ℤ => ‖(-1 : ℝ) ^ n.natAbs * Real.exp (-c * (n : ℝ) ^ 2)‖ := by
    refine (summable_th3 hc).congr fun n => ?_
    simp only [Real.norm_eq_abs, abs_mul, abs_neg_one_pow, one_mul, abs_of_pos (Real.exp_pos _)]
  have hp := summable_prod_of_norm h4n h4n
  have hprod : Summable fun p : ℤ × ℤ =>
      (-1 : ℝ) ^ (p.1 + p.2).natAbs * Real.exp (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
    refine hp.congr fun p => ?_
    calc
      (-1 : ℝ) ^ p.1.natAbs * Real.exp (-c * (p.1 : ℝ) ^ 2) *
          ((-1 : ℝ) ^ p.2.natAbs * Real.exp (-c * (p.2 : ℝ) ^ 2))
          = ((-1 : ℝ) ^ p.1.natAbs * (-1 : ℝ) ^ p.2.natAbs) *
              (Real.exp (-c * (p.1 : ℝ) ^ 2) * Real.exp (-c * (p.2 : ℝ) ^ 2)) := by ring
      _ = (-1 : ℝ) ^ (p.1 + p.2).natAbs * Real.exp (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
            rw [neg_one_pow_natAbs_mul, ← Real.exp_add]
            congr 2
            ring
  have hL : th4 c ^ 2 = ∑' p : ℤ × ℤ,
      (-1 : ℝ) ^ (p.1 + p.2).natAbs * Real.exp (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
    rw [sq, th4, tsum_mul_tsum_eq_tsum_prod h4n h4n]
    refine tsum_congr fun p => ?_
    calc
      (-1 : ℝ) ^ p.1.natAbs * Real.exp (-c * (p.1 : ℝ) ^ 2) *
          ((-1 : ℝ) ^ p.2.natAbs * Real.exp (-c * (p.2 : ℝ) ^ 2))
          = ((-1 : ℝ) ^ p.1.natAbs * (-1 : ℝ) ^ p.2.natAbs) *
              (Real.exp (-c * (p.1 : ℝ) ^ 2) * Real.exp (-c * (p.2 : ℝ) ^ 2)) := by ring
      _ = (-1 : ℝ) ^ (p.1 + p.2).natAbs * Real.exp (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
            rw [neg_one_pow_natAbs_mul, ← Real.exp_add]
            congr 2
            ring
  have hsum := (parityPairEquiv.summable_iff (f := fun p : ℤ × ℤ =>
    (-1 : ℝ) ^ (p.1 + p.2).natAbs * Real.exp (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)))).mpr hprod
  have h1 := hsum.comp_injective Sum.inl_injective
  have h2 := hsum.comp_injective Sum.inr_injective
  rw [hL, ← parityPairEquiv.tsum_eq]
  change (∑' x : (ℤ × ℤ) ⊕ (ℤ × ℤ),
    ((fun p : ℤ × ℤ =>
      (-1 : ℝ) ^ (p.1 + p.2).natAbs * Real.exp (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) ∘
      parityPairEquiv) x) = _
  rw [h1.tsum_sum h2, sub_eq_add_neg]
  have h2c : 0 < 2 * c := by linarith
  have hA := summable_th3 h2c
  have hB := summable_th2 h2c
  congr 1
  · rw [sq, th3, tsum_mul_tsum_eq_tsum_prod hA.norm hA.norm]
    refine tsum_congr fun p => ?_
    simp only [Function.comp_apply, parityPairEquiv, Equiv.coe_fn_mk, Sum.elim_inl,
      Int.cast_add, Int.cast_sub, ← Real.exp_add]
    have hadd : p.1 + p.2 + (p.1 - p.2) = 2 * p.1 := by ring
    rw [hadd, neg_one_pow_natAbs_two_mul, one_mul]
    congr 1
    ring
  · rw [sq, th2, tsum_mul_tsum_eq_tsum_prod hB.norm hB.norm, ← tsum_neg]
    refine tsum_congr fun p => ?_
    simp only [Function.comp_apply, parityPairEquiv, Equiv.coe_fn_mk, Sum.elim_inr,
      Int.cast_add, Int.cast_sub, Int.cast_one, ← Real.exp_add]
    have hadd : p.1 + p.2 + 1 + (p.1 - p.2) = 2 * p.1 + 1 := by ring
    rw [hadd, neg_one_pow_natAbs_two_mul_add_one, neg_one_mul]
    congr 2
    ring


private lemma th3_split_zero {c : ℝ} (hc : 0 < c) :
    th3 c = 1 + 2 * ∑' n : ℕ, Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) := by
  rw [th3, tsum_int_split_zero (summable_th3 hc), ← tsum_mul_left]
  have h0 : Real.exp (-c * ((0 : ℤ) : ℝ) ^ 2) = 1 := by simp
  rw [h0]
  congr 1
  refine tsum_congr fun n => ?_
  simp only [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, neg_sq,
    Nat.cast_add, Nat.cast_one]
  ring

private lemma th4_split_zero {c : ℝ} (hc : 0 < c) :
    th4 c = 1 + 2 * ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) := by
  rw [th4, tsum_int_split_zero (summable_th4 hc), ← tsum_mul_left]
  have h0 : (-1 : ℝ) ^ (0 : ℤ).natAbs * Real.exp (-c * ((0 : ℤ) : ℝ) ^ 2) = 1 := by simp
  rw [h0]
  congr 1
  refine tsum_congr fun n => ?_
  have hna1 : ((n : ℤ) + 1).natAbs = n + 1 := by omega
  have hna2 : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
  rw [hna1, hna2]
  simp only [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, neg_sq,
    Nat.cast_add, Nat.cast_one]
  ring


private lemma th3_pos {c : ℝ} (hc : 0 < c) : 0 < th3 c := by
  have hge : Real.exp (-c * ((0 : ℤ) : ℝ) ^ 2) ≤ th3 c :=
    (summable_th3 hc).le_tsum 0 fun _ _ => (Real.exp_pos _).le
  simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Real.exp_zero] at hge
  linarith

private lemma th2_pos {c : ℝ} (hc : 0 < c) : 0 < th2 c := by
  have hge : Real.exp (-c * (((0 : ℤ) : ℝ) + 1 / 2) ^ 2) ≤ th2 c :=
    (summable_th2 hc).le_tsum 0 fun _ _ => (Real.exp_pos _).le
  linarith [Real.exp_pos (-c * (((0 : ℤ) : ℝ) + 1 / 2) ^ 2)]


private lemma th3_quarter_eq_add {c : ℝ} (hc : 0 < c) :
    th3 (c / 4) = th3 c + th2 c := by
  have hhc : 0 < c / 4 := by positivity
  have hsum := (evenOddIntEquiv.summable_iff (f := fun m : ℤ =>
    Real.exp (-(c / 4) * (m : ℝ) ^ 2))).mpr (summable_th3 hhc)
  have h1 := hsum.comp_injective Sum.inl_injective
  have h2 := hsum.comp_injective Sum.inr_injective
  rw [th3, ← evenOddIntEquiv.tsum_eq]
  change (∑' x : ℤ ⊕ ℤ,
    ((fun m : ℤ => Real.exp (-(c / 4) * (m : ℝ) ^ 2)) ∘ evenOddIntEquiv) x) = _
  rw [h1.tsum_sum h2, th3, th2]
  congr 1
  · refine tsum_congr fun n => ?_
    simp only [Function.comp_apply, evenOddIntEquiv, Equiv.coe_fn_mk, Sum.elim_inl,
      Int.cast_mul, Int.cast_ofNat]
    congr 1
    ring
  · refine tsum_congr fun n => ?_
    simp only [Function.comp_apply, evenOddIntEquiv, Equiv.coe_fn_mk, Sum.elim_inr,
      Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
    congr 1
    ring

private lemma th3_add_th4 {c : ℝ} (hc : 0 < c) :
    th3 c + th4 c = 2 * th3 (4 * c) := by
  have h3 := summable_th3 hc
  have h4 := summable_th4 hc
  rw [th3, th4, ← h3.tsum_add h4]
  have hcomb : Summable fun m : ℤ =>
      Real.exp (-c * (m : ℝ) ^ 2) + (-1 : ℝ) ^ m.natAbs * Real.exp (-c * (m : ℝ) ^ 2) :=
    h3.add h4
  have hsum := (evenOddIntEquiv.summable_iff).mpr hcomb
  have h1 := hsum.comp_injective Sum.inl_injective
  have h2 := hsum.comp_injective Sum.inr_injective
  rw [← evenOddIntEquiv.tsum_eq]
  change (∑' x : ℤ ⊕ ℤ,
    ((fun m : ℤ =>
      Real.exp (-c * (m : ℝ) ^ 2) + (-1 : ℝ) ^ m.natAbs * Real.exp (-c * (m : ℝ) ^ 2)) ∘
      evenOddIntEquiv) x) = _
  rw [h1.tsum_sum h2]
  have hodd : (∑' n : ℤ,
      ((fun m : ℤ =>
        Real.exp (-c * (m : ℝ) ^ 2) + (-1 : ℝ) ^ m.natAbs * Real.exp (-c * (m : ℝ) ^ 2)) ∘
        evenOddIntEquiv) (Sum.inr n)) = 0 := by
    have hzero : (fun n : ℤ =>
      ((fun m : ℤ =>
        Real.exp (-c * (m : ℝ) ^ 2) + (-1 : ℝ) ^ m.natAbs * Real.exp (-c * (m : ℝ) ^ 2)) ∘
        evenOddIntEquiv) (Sum.inr n)) = fun _ => 0 := by
      ext n
      simp only [Function.comp_apply, evenOddIntEquiv, Equiv.coe_fn_mk, Sum.elim_inr,
        neg_one_pow_natAbs_two_mul_add_one]
      ring
    rw [hzero, tsum_zero]
  rw [hodd, add_zero, th3, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [Function.comp_apply, evenOddIntEquiv, Equiv.coe_fn_mk, Sum.elim_inl,
    neg_one_pow_natAbs_two_mul, Int.cast_mul, Int.cast_ofNat]
  have hexp : -c * (2 * (n : ℝ)) ^ 2 = -(4 * c) * (n : ℝ) ^ 2 := by ring
  rw [hexp]
  ring

private lemma th3_poisson {t : ℝ} (ht : 0 < t) :
    th3 (Real.pi / t) = Real.sqrt t * th3 (Real.pi * t) := by
  have hpois := Real.tsum_exp_neg_mul_int_sq ht
  have hL : (∑' n : ℤ, Real.exp (-Real.pi * t * (n : ℝ) ^ 2)) = th3 (Real.pi * t) := by
    rw [th3]
    refine tsum_congr fun n => ?_
    congr 1
    ring
  have hR : (∑' n : ℤ, Real.exp (-Real.pi / t * (n : ℝ) ^ 2)) = th3 (Real.pi / t) := by
    rw [th3]
    refine tsum_congr fun n => ?_
    congr 1
    ring
  rw [hL, hR, ← Real.sqrt_eq_rpow t] at hpois
  have hsq : Real.sqrt t ≠ 0 := by positivity
  calc
    th3 (Real.pi / t)
        = Real.sqrt t * (1 / Real.sqrt t * th3 (Real.pi / t)) := by field_simp
    _ = Real.sqrt t * th3 (Real.pi * t) := by rw [← hpois]

private lemma th4_poisson {t : ℝ} (ht : 0 < t) :
    th4 (Real.pi / t) = Real.sqrt t * th2 (Real.pi * t) := by
  have hpt : 0 < Real.pi / t := by positivity
  have hadd := th3_add_th4 hpt
  have h4eq : 4 * (Real.pi / t) = Real.pi / (t / 4) := by field_simp
  have hp1 := th3_poisson (by positivity : 0 < t / 4)
  have hp2 := th3_poisson ht
  have hq : th3 (Real.pi * (t / 4)) = th3 (Real.pi * t) + th2 (Real.pi * t) := by
    have hmul : Real.pi * (t / 4) = Real.pi * t / 4 := by ring
    rw [hmul]
    exact th3_quarter_eq_add (by positivity)
  have hsq4 : 2 * Real.sqrt (t / 4) = Real.sqrt t := by
    rw [Real.sqrt_div ht.le]
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    ring
  rw [h4eq, hp1, hq] at hadd
  rw [hp2] at hadd
  calc
    th4 (Real.pi / t)
        = 2 * (Real.sqrt (t / 4) * (th3 (Real.pi * t) + th2 (Real.pi * t))) -
            Real.sqrt t * th3 (Real.pi * t) := by linarith
    _ = (2 * Real.sqrt (t / 4)) * (th3 (Real.pi * t) + th2 (Real.pi * t)) -
          Real.sqrt t * th3 (Real.pi * t) := by ring
    _ = Real.sqrt t * th2 (Real.pi * t) := by rw [hsq4]; ring

private lemma th2_poisson {t : ℝ} (ht : 0 < t) :
    th2 (Real.pi / t) = Real.sqrt t * th4 (Real.pi * t) := by
  have hinv : 0 < 1 / t := by positivity
  have h4 := th4_poisson hinv
  have h1 : Real.pi / (1 / t) = Real.pi * t := by field_simp
  have h2 : Real.pi * (1 / t) = Real.pi / t := by field_simp
  rw [h1, h2, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one] at h4
  have hsq : Real.sqrt t ≠ 0 := by positivity
  calc
    th2 (Real.pi / t)
        = Real.sqrt t * (1 / Real.sqrt t * th2 (Real.pi / t)) := by field_simp
    _ = Real.sqrt t * th4 (Real.pi * t) := by rw [← h4]

private lemma th4_pos {c : ℝ} (hc : 0 < c) : 0 < th4 c := by
  have ht : 0 < Real.pi / c := by positivity
  have h := th4_poisson ht
  have heq : Real.pi / (Real.pi / c) = c := by field_simp [Real.pi_pos.ne']
  rw [heq] at h
  rw [h]
  exact mul_pos (Real.sqrt_pos.mpr ht) (th2_pos (by positivity))

private lemma th2_pi_eq_th4_pi : th2 Real.pi = th4 Real.pi := by
  have h := th2_poisson (by norm_num : (0 : ℝ) < 1)
  simpa using h

private lemma th2_two_pi_eq :
    th2 (2 * Real.pi) = (Real.sqrt 2 - 1) * th3 (2 * Real.pi) := by
  have h1 := th3_poisson (by norm_num : (0 : ℝ) < 2)
  have h2 : th3 (Real.pi / 2) = th3 (2 * Real.pi) + th2 (2 * Real.pi) := by
    have heq : Real.pi / 2 = (2 * Real.pi) / 4 := by ring
    rw [heq]
    exact th3_quarter_eq_add (by positivity)
  have hmul : Real.pi * 2 = 2 * Real.pi := by ring
  rw [hmul, h2] at h1
  linarith

private lemma th3_pi_sq_eq_sqrt_two_mul_th4_pi_sq :
    th3 Real.pi ^ 2 = Real.sqrt 2 * th4 Real.pi ^ 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h3 := th3_sq_eq hpi
  have h4 := th4_sq_eq hpi
  have hr := th2_two_pi_eq
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnum : (1 : ℝ) + (Real.sqrt 2 - 1) ^ 2 = Real.sqrt 2 * (1 - (Real.sqrt 2 - 1) ^ 2) := by
    have hL : (1 : ℝ) + (Real.sqrt 2 - 1) ^ 2 = 4 - 2 * Real.sqrt 2 := by nlinarith [hs2]
    have hR1 : (1 : ℝ) - (Real.sqrt 2 - 1) ^ 2 = 2 * Real.sqrt 2 - 2 := by nlinarith [hs2]
    rw [hL, hR1]
    nlinarith [hs2]
  rw [h3, h4, hr]
  calc
    th3 (2 * Real.pi) ^ 2 + ((Real.sqrt 2 - 1) * th3 (2 * Real.pi)) ^ 2
        = (1 + (Real.sqrt 2 - 1) ^ 2) * th3 (2 * Real.pi) ^ 2 := by ring
    _ = Real.sqrt 2 * (1 - (Real.sqrt 2 - 1) ^ 2) * th3 (2 * Real.pi) ^ 2 := by rw [hnum]
    _ = Real.sqrt 2 * (th3 (2 * Real.pi) ^ 2 - ((Real.sqrt 2 - 1) * th3 (2 * Real.pi)) ^ 2) := by
          ring

/-!
Part 2: Elementary Direct-Induction Jacobi Triple Product and Infinite Products
-/

private noncomputable def jtpProd (q z : ℝ) (N : ℕ) : ℝ :=
  (∏ j ∈ Finset.range N, (1 - q ^ (2 * (j + 1)))) *
    (∏ k ∈ Finset.range N, (1 + z * q ^ (2 * k + 1)) * (1 + z⁻¹ * q ^ (2 * k + 1)))

private def jtpA (q : ℝ) (N n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range (N - n), (1 - q ^ (2 * (N + n + 1 + j)))

private def jtpB (q : ℝ) (N n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (1 - q ^ (2 * (N - j)))

private def jtpCoeff (q : ℝ) (N n : ℕ) : ℝ :=
  if n ≤ N then jtpA q N n * jtpB q N n else 0

private noncomputable def symTerm (z : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => z ^ (n + 1) + (z⁻¹) ^ (n + 1)

private lemma jtpA_step_lo (q : ℝ) (N n : ℕ) (hn : n < N) :
    jtpA q N n = (1 - q ^ (2 * (N + n + 1))) * jtpA q N (n + 1) := by
  dsimp only [jtpA]
  have hsub : N - n = (N - (n + 1)) + 1 := by omega
  rw [hsub, Finset.prod_range_succ']
  simp only [Nat.add_zero]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 2
  omega

private lemma jtpA_step_hi (q : ℝ) (N n : ℕ) (hn : n < N) :
    jtpA q (N + 1) n = jtpA q N (n + 1) * (1 - q ^ (4 * N + 2)) * (1 - q ^ (4 * N + 4)) := by
  dsimp only [jtpA]
  have hsub : N + 1 - n = (N - (n + 1)) + 2 := by omega
  rw [hsub, Finset.prod_range_succ, Finset.prod_range_succ]
  congr 2
  · refine Finset.prod_congr rfl fun j _ => ?_
    congr 2
    omega
  · congr 2; omega
  · congr 2; omega

private lemma jtpB_step_lo (q : ℝ) (N n : ℕ) (hn : 1 ≤ n) (hnN : n ≤ N) :
    jtpB q N n = jtpB q N (n - 1) * (1 - q ^ (2 * (N - n + 1))) := by
  dsimp only [jtpB]
  have hsub : n = (n - 1) + 1 := by omega
  conv_lhs => rw [hsub]
  rw [Finset.prod_range_succ]
  have hexp : 2 * (N - (n - 1)) = 2 * (N - n + 1) := by omega
  rw [hexp]

private lemma jtpB_step_succN (q : ℝ) (N n : ℕ) (hn : 1 ≤ n) :
    jtpB q (N + 1) n = (1 - q ^ (2 * N + 2)) * jtpB q N (n - 1) := by
  dsimp only [jtpB]
  have hsub : n = (n - 1) + 1 := by omega
  conv_lhs => rw [hsub]
  rw [Finset.prod_range_succ']
  simp only [Nat.sub_zero]
  rw [mul_comm]
  have h1 : 2 * (N + 1) = 2 * N + 2 := by omega
  rw [h1]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  have h2 : 2 * (N + 1 - (j + 1)) = 2 * (N - j) := by omega
  rw [h2]

private lemma jtpCoeff_step_zero (q : ℝ) (N : ℕ) :
    (1 - q ^ (2 * N + 2)) *
        ((1 + q ^ (4 * N + 2)) * (jtpCoeff q N 0 * q ^ (0 ^ 2)) +
          2 * q ^ (2 * N + 1) * (jtpCoeff q N 1 * q ^ (1 ^ 2))) =
      jtpCoeff q (N + 1) 0 * q ^ (0 ^ 2) := by
  cases N with
  | zero =>
    have hno : ¬ (1 ≤ 0) := by omega
    have h01 : 0 ≤ 1 := by omega
    simp only [jtpCoeff, Nat.le_refl, hno, h01, ↓reduceIte, jtpA, jtpB, Nat.sub_zero,
      Finset.prod_range_zero]
    rw [Finset.prod_range_one]
    ring
  | succ M =>
    have h0 : 0 ≤ M + 1 := Nat.zero_le _
    have h1 : 1 ≤ M + 1 := by omega
    have h0' : 0 ≤ M + 2 := Nat.zero_le _
    simp only [jtpCoeff, h0, h1, h0', ↓reduceIte]
    have hA0 := jtpA_step_lo q (M + 1) 0 (by omega)
    have hA1 := jtpA_step_hi q (M + 1) 0 (by omega)
    have hB0 : jtpB q (M + 1) 0 = 1 := by simp [jtpB]
    have hB0' : jtpB q (M + 2) 0 = 1 := by simp [jtpB]
    have hB1 : jtpB q (M + 1) 1 = 1 - q ^ (2 * (M + 1)) := by
      simp [jtpB]
    rw [hA0, hA1, hB0, hB0', hB1]
    set X : ℝ := q ^ (2 * (M + 1))
    set Q : ℝ := q ^ 2
    have h1a : q ^ (2 * (M + 1 + 0 + 1)) = Q * X := by
      dsimp only [X, Q]; rw [← pow_add]; congr 1; omega
    have h1b : q ^ (2 * (M + 1) + 2) = Q * X := by
      dsimp only [X, Q]; rw [← pow_add]; congr 1; omega
    have h1c : q ^ (4 * (M + 1) + 2) = Q * X ^ 2 := by
      dsimp only [X, Q]; rw [← pow_mul, ← pow_add]; congr 1; omega
    have h1d : q ^ (4 * (M + 1) + 4) = Q ^ 2 * X ^ 2 := by
      dsimp only [X, Q]; rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
    have h1e : q ^ (2 * (M + 1) + 1) * q ^ (1 ^ 2) = Q * X := by
      dsimp only [X, Q]; rw [← pow_add, ← pow_add]; congr 1; omega
    have h0sq : q ^ (0 ^ 2) = 1 := by norm_num
    rw [h0sq, h1a, h1b, h1c, h1d]
    calc
      (1 - Q * X) * ((1 + Q * X ^ 2) * ((1 - Q * X) * jtpA q (M + 1) 1 * 1 * 1) +
          2 * q ^ (2 * (M + 1) + 1) * (jtpA q (M + 1) 1 * (1 - X) * q ^ (1 ^ 2)))
          = (1 - Q * X) * ((1 + Q * X ^ 2) * (1 - Q * X) +
              2 * (q ^ (2 * (M + 1) + 1) * q ^ (1 ^ 2)) * (1 - X)) * jtpA q (M + 1) 1 := by ring
      _ = (1 - Q * X) * ((1 + Q * X ^ 2) * (1 - Q * X) + 2 * (Q * X) * (1 - X)) *
            jtpA q (M + 1) 1 := by rw [h1e]
      _ = jtpA q (M + 1) 1 * (1 - Q * X ^ 2) * (1 - Q ^ 2 * X ^ 2) * 1 * 1 := by ring

private lemma jtpCoeff_step_pos (q : ℝ) (N m : ℕ) (hm : m ≤ N) :
    (1 - q ^ (2 * N + 2)) *
        ((1 + q ^ (4 * N + 2)) * (jtpCoeff q N (m + 1) * q ^ ((m + 1) ^ 2)) +
          q ^ (2 * N + 1) * (jtpCoeff q N m * q ^ (m ^ 2)) +
          q ^ (2 * N + 1) * (jtpCoeff q N (m + 2) * q ^ ((m + 2) ^ 2))) =
      jtpCoeff q (N + 1) (m + 1) * q ^ ((m + 1) ^ 2) := by
  have hleN1 : m + 1 ≤ N + 1 := by omega
  rcases eq_or_lt_of_le hm with rfl | hlt
  · have hno1 : ¬ (m + 1 ≤ m) := by omega
    have hno2 : ¬ (m + 2 ≤ m) := by omega
    simp only [jtpCoeff, Nat.le_refl, hno1, hno2, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add]
    have hA1 : jtpA q m m = 1 := by simp [jtpA]
    have hA2 : jtpA q (m + 1) (m + 1) = 1 := by simp [jtpA]
    have hB := jtpB_step_succN q m (m + 1) (by omega)
    rw [hA1, hA2, hB, Nat.add_sub_cancel]
    have hexp : q ^ (2 * m + 1) * q ^ (m ^ 2) = q ^ ((m + 1) ^ 2) := by
      rw [← pow_add]; congr 1; ring
    calc
      (1 - q ^ (2 * m + 2)) * (q ^ (2 * m + 1) * (1 * jtpB q m m * q ^ (m ^ 2)))
          = (1 - q ^ (2 * m + 2)) * jtpB q m m * (q ^ (2 * m + 1) * q ^ (m ^ 2)) := by ring
      _ = 1 * ((1 - q ^ (2 * m + 2)) * jtpB q m m) * q ^ ((m + 1) ^ 2) := by rw [hexp]; ring
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hlt2
    · have hmN : m + 1 = N := heq
      have hno2 : ¬ (m + 2 ≤ N) := by omega
      simp only [jtpCoeff, hm, Nat.succ_le_of_lt hlt, hno2, hleN1, ↓reduceIte,
        zero_mul, mul_zero, add_zero]
      have hAn : jtpA q N (m + 1) = 1 := by rw [hmN]; simp [jtpA]
      have hAm : jtpA q N m = 1 - q ^ (4 * N) := by
        dsimp only [jtpA]
        have hs : N - m = 1 := by omega
        rw [hs, Finset.prod_range_one]
        congr 2; omega
      have hAn1 : jtpA q (N + 1) (m + 1) = 1 - q ^ (4 * N + 4) := by
        dsimp only [jtpA]
        have hs : N + 1 - (m + 1) = 1 := by omega
        rw [hs, Finset.prod_range_one]
        congr 2; omega
      have hBn : jtpB q N (m + 1) = jtpB q N m * (1 - q ^ 2) := by
        have h := jtpB_step_lo q N (m + 1) (by omega) (by omega)
        rw [Nat.add_sub_cancel] at h
        rw [h]
        congr 3; omega
      have hBn1 : jtpB q (N + 1) (m + 1) = (1 - q ^ (2 * N + 2)) * jtpB q N m := by
        have h := jtpB_step_succN q N (m + 1) (by omega)
        rw [Nat.add_sub_cancel] at h
        exact h
      rw [hAn, hAm, hAn1, hBn, hBn1]
      have hexp : q ^ (2 * N + 1) * q ^ (m ^ 2) = q ^ 2 * q ^ ((m + 1) ^ 2) := by
        rw [← pow_add, ← pow_add]; congr 1
        have hN : N = m + 1 := hmN.symm
        rw [hN]; ring
      have h42 : q ^ (4 * N + 2) = q ^ 2 * q ^ (4 * N) := by
        rw [← pow_add]; congr 1; omega
      have h44 : q ^ (4 * N + 4) = q ^ 2 * (q ^ 2 * q ^ (4 * N)) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [h42, h44]
      calc
        (1 - q ^ (2 * N + 2)) *
            ((1 + q ^ 2 * q ^ (4 * N)) * (1 * (jtpB q N m * (1 - q ^ 2)) * q ^ ((m + 1) ^ 2)) +
              q ^ (2 * N + 1) * ((1 - q ^ (4 * N)) * jtpB q N m * q ^ (m ^ 2)))
            = (1 - q ^ (2 * N + 2)) * jtpB q N m *
                ((1 + q ^ 2 * q ^ (4 * N)) * (1 - q ^ 2) * q ^ ((m + 1) ^ 2) +
                  (1 - q ^ (4 * N)) * (q ^ (2 * N + 1) * q ^ (m ^ 2))) := by ring
        _ = (1 - q ^ (2 * N + 2)) * jtpB q N m *
              ((1 + q ^ 2 * q ^ (4 * N)) * (1 - q ^ 2) * q ^ ((m + 1) ^ 2) +
                (1 - q ^ (4 * N)) * (q ^ 2 * q ^ ((m + 1) ^ 2))) := by rw [hexp]
        _ = (1 - q ^ 2 * (q ^ 2 * q ^ (4 * N))) * ((1 - q ^ (2 * N + 2)) * jtpB q N m) *
              q ^ ((m + 1) ^ 2) := by ring
    · have hle1 : m + 1 ≤ N := by omega
      have hle2 : m + 2 ≤ N := by omega
      simp only [jtpCoeff, hm, hle1, hle2, hleN1, ↓reduceIte]
      have hAn := jtpA_step_lo q N (m + 1) hlt2
      have hAm := jtpA_step_lo q N m hlt
      rw [hAn] at hAm
      have hAn1 := jtpA_step_hi q N (m + 1) hlt2
      have hBn := jtpB_step_lo q N (m + 1) (by omega) hle1
      rw [Nat.add_sub_cancel] at hBn
      have hBn2 := jtpB_step_lo q N (m + 2) (by omega) hle2
      have hsub2 : m + 2 - 1 = m + 1 := by omega
      rw [hsub2, hBn] at hBn2
      have hBn1 := jtpB_step_succN q N (m + 1) (by omega)
      rw [Nat.add_sub_cancel] at hBn1
      rw [hAm, hAn, hAn1, hBn2, hBn, hBn1]
      set X : ℝ := q ^ (2 * (N - (m + 1)))
      set Y : ℝ := q ^ (2 * (m + 1))
      set Q : ℝ := q ^ 2
      have he1 : q ^ (2 * (N - (m + 2) + 1)) = X := by
        dsimp only [X]; congr 1; omega
      have he2 : q ^ (2 * (N - (m + 1) + 1)) = Q * X := by
        dsimp only [X, Q]; rw [← pow_add]; congr 1; omega
      have he3 : q ^ (2 * (N + m + 1)) = X * Y ^ 2 := by
        dsimp only [X, Y]; rw [← pow_mul, ← pow_add]; congr 1; omega
      have he4 : q ^ (2 * (N + (m + 1) + 1)) = Q * X * Y ^ 2 := by
        dsimp only [X, Y, Q]; rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
      have he5 : q ^ (4 * N + 2) = Q * X ^ 2 * Y ^ 2 := by
        dsimp only [X, Y, Q]; rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
      have he6 : q ^ (4 * N + 4) = Q ^ 2 * X ^ 2 * Y ^ 2 := by
        dsimp only [X, Y, Q]; rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        congr 1; omega
      have hm_exp : q ^ (2 * N + 1) * q ^ (m ^ 2) = Q * X * q ^ ((m + 1) ^ 2) := by
        dsimp only [X, Q]; rw [← pow_add, ← pow_add, ← pow_add]; congr 1
        have h1 : N = (N - (m + 1)) + (m + 1) := by omega
        calc
          2 * N + 1 + m ^ 2 = 2 * ((N - (m + 1)) + (m + 1)) + 1 + m ^ 2 := by rw [← h1]
          _ = 2 + 2 * (N - (m + 1)) + (m + 1) ^ 2 := by ring
      have hp_exp : q ^ (2 * N + 1) * q ^ ((m + 2) ^ 2) = Q * X * Y ^ 2 * q ^ ((m + 1) ^ 2) := by
        dsimp only [X, Y, Q]; rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
        congr 1
        have h1 : N = (N - (m + 1)) + (m + 1) := by omega
        calc
          2 * N + 1 + (m + 2) ^ 2 = 2 * ((N - (m + 1)) + (m + 1)) + 1 + (m + 2) ^ 2 := by rw [← h1]
          _ = 2 + 2 * (N - (m + 1)) + 2 * (m + 1) * 2 + (m + 1) ^ 2 := by ring
      rw [he1, he2, he3, he4, he5, he6]
      set P : ℝ := (1 - q ^ (2 * N + 2)) * jtpA q N (m + 2) * jtpB q N m
      calc
        (1 - q ^ (2 * N + 2)) *
            ((1 + Q * X ^ 2 * Y ^ 2) *
                ((1 - Q * X * Y ^ 2) * jtpA q N (m + 2) * (jtpB q N m * (1 - Q * X)) *
                  q ^ ((m + 1) ^ 2)) +
              q ^ (2 * N + 1) *
                ((1 - X * Y ^ 2) * ((1 - Q * X * Y ^ 2) * jtpA q N (m + 2)) * jtpB q N m *
                  q ^ (m ^ 2)) +
              q ^ (2 * N + 1) *
                (jtpA q N (m + 2) * (jtpB q N m * (1 - Q * X) * (1 - X)) * q ^ ((m + 2) ^ 2)))
            = P * ((1 + Q * X ^ 2 * Y ^ 2) * (1 - Q * X * Y ^ 2) * (1 - Q * X) * q ^ ((m + 1) ^ 2) +
                (1 - X * Y ^ 2) * (1 - Q * X * Y ^ 2) * (q ^ (2 * N + 1) * q ^ (m ^ 2)) +
                (1 - Q * X) * (1 - X) * (q ^ (2 * N + 1) * q ^ ((m + 2) ^ 2))) := by
              dsimp only [P]; ring
        _ = P * ((1 + Q * X ^ 2 * Y ^ 2) * (1 - Q * X * Y ^ 2) * (1 - Q * X) * q ^ ((m + 1) ^ 2) +
              (1 - X * Y ^ 2) * (1 - Q * X * Y ^ 2) * (Q * X * q ^ ((m + 1) ^ 2)) +
              (1 - Q * X) * (1 - X) * (Q * X * Y ^ 2 * q ^ ((m + 1) ^ 2))) := by
              rw [hm_exp, hp_exp]
        _ = jtpA q N (m + 2) * (1 - Q * X ^ 2 * Y ^ 2) * (1 - Q ^ 2 * X ^ 2 * Y ^ 2) *
              ((1 - q ^ (2 * N + 2)) * jtpB q N m) * q ^ ((m + 1) ^ 2) := by
              dsimp only [P]; ring

private lemma symTerm_mul_add_inv {z : ℝ} (hz : z ≠ 0) (k : ℕ) :
    (z + z⁻¹) * symTerm z (k + 1) =
      symTerm z (k + 2) + (if k = 0 then 2 else 1) * symTerm z k := by
  cases k with
  | zero =>
    simp only [symTerm, Nat.zero_add, pow_one, ↓reduceIte, mul_one]
    have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
    calc
      (z + z⁻¹) * (z + z⁻¹) = z ^ 2 + (z⁻¹) ^ 2 + 2 * (z * z⁻¹) := by ring
      _ = z ^ 2 + (z⁻¹) ^ 2 + 2 := by rw [hzz]; ring
  | succ j =>
    simp only [symTerm, Nat.succ_ne_zero, ↓reduceIte, one_mul]
    have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
    calc
      (z + z⁻¹) * (z ^ (j + 2) + (z⁻¹) ^ (j + 2))
          = (z ^ (j + 3) + (z⁻¹) ^ (j + 3)) +
              (z * z⁻¹) * (z ^ (j + 1) + (z⁻¹) ^ (j + 1)) := by
            rw [pow_succ, pow_succ, pow_succ, pow_succ]
            ring
      _ = (z ^ (j + 3) + (z⁻¹) ^ (j + 3)) + (z ^ (j + 1) + (z⁻¹) ^ (j + 1)) := by
            rw [hzz, one_mul]

private lemma sum_mul_add_inv {z : ℝ} (hz : z ≠ 0) (f : ℕ → ℝ) (N : ℕ)
    (hf1 : f (N + 1) = 0) (hf2 : f (N + 2) = 0) :
    (z + z⁻¹) * ∑ n ∈ Finset.range (N + 1), f n * symTerm z n =
      2 * f 1 * symTerm z 0 +
        ∑ m ∈ Finset.range (N + 1), (f m + f (m + 2)) * symTerm z (m + 1) := by
  rw [Finset.sum_range_succ', mul_add, Finset.mul_sum]
  have h0 : (z + z⁻¹) * (f 0 * symTerm z 0) = f 0 * symTerm z 1 := by
    simp only [symTerm, mul_one]
    ring
  rw [h0]
  have hsplit : ∑ k ∈ Finset.range N, (z + z⁻¹) * (f (k + 1) * symTerm z (k + 1)) =
      (∑ k ∈ Finset.range N, f (k + 1) * symTerm z (k + 2)) +
      (∑ k ∈ Finset.range N, f (k + 1) * ((if k = 0 then 2 else 1) * symTerm z k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    calc
      (z + z⁻¹) * (f (k + 1) * symTerm z (k + 1))
          = f (k + 1) * ((z + z⁻¹) * symTerm z (k + 1)) := by ring
      _ = f (k + 1) * (symTerm z (k + 2) + (if k = 0 then 2 else 1) * symTerm z k) := by
            rw [symTerm_mul_add_inv hz k]
      _ = f (k + 1) * symTerm z (k + 2) +
            f (k + 1) * ((if k = 0 then 2 else 1) * symTerm z k) := by ring
  rw [hsplit]
  have hup : (∑ k ∈ Finset.range N, f (k + 1) * symTerm z (k + 2)) + f 0 * symTerm z 1 =
      ∑ m ∈ Finset.range (N + 1), f m * symTerm z (m + 1) := by
    rw [Finset.sum_range_succ']
  have hdn : ∑ k ∈ Finset.range N, f (k + 1) * ((if k = 0 then 2 else 1) * symTerm z k) =
      2 * f 1 * symTerm z 0 + ∑ m ∈ Finset.range (N + 1), f (m + 2) * symTerm z (m + 1) := by
    cases N with
    | zero =>
      rw [Finset.sum_range_zero, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have hf1' : f 1 = 0 := hf1
      have hf2' : f 2 = 0 := hf2
      rw [hf1', hf2']
      ring
    | succ M =>
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, Nat.succ_ne_zero, one_mul]
      rw [add_comm]
      congr 1
      · ring
      · rw [Finset.sum_range_succ, Finset.sum_range_succ, hf1, hf2, zero_mul, zero_mul,
          add_zero, add_zero]
  have hcomb : ∑ m ∈ Finset.range (N + 1), (f m + f (m + 2)) * symTerm z (m + 1) =
      (∑ m ∈ Finset.range (N + 1), f m * symTerm z (m + 1)) +
      (∑ m ∈ Finset.range (N + 1), f (m + 2) * symTerm z (m + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  linarith

private lemma jtpProd_eq_sum {q z : ℝ} (hz : z ≠ 0) (N : ℕ) :
    jtpProd q z N = ∑ n ∈ Finset.range (N + 1), jtpCoeff q N n * symTerm z n * q ^ (n ^ 2) := by
  induction N with
  | zero =>
    simp [jtpProd, jtpCoeff, jtpA, jtpB, symTerm]
  | succ N ih =>
    have hstep : jtpProd q z (N + 1) =
        (1 - q ^ (2 * N + 2)) * ((1 + q ^ (4 * N + 2)) + q ^ (2 * N + 1) * (z + z⁻¹)) *
          jtpProd q z N := by
      dsimp only [jtpProd]
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
      have hfac : (1 + z * q ^ (2 * N + 1)) * (1 + z⁻¹ * q ^ (2 * N + 1)) =
          (1 + q ^ (4 * N + 2)) + q ^ (2 * N + 1) * (z + z⁻¹) := by
        have hq : q ^ (2 * N + 1) * q ^ (2 * N + 1) = q ^ (4 * N + 2) := by
          rw [← pow_add]; congr 1; omega
        calc
          (1 + z * q ^ (2 * N + 1)) * (1 + z⁻¹ * q ^ (2 * N + 1))
              = 1 + (z * z⁻¹) * (q ^ (2 * N + 1) * q ^ (2 * N + 1)) +
                  q ^ (2 * N + 1) * (z + z⁻¹) := by ring
          _ = (1 + q ^ (4 * N + 2)) + q ^ (2 * N + 1) * (z + z⁻¹) := by rw [hzz, hq]; ring
      have h2n : 2 * (N + 1) = 2 * N + 2 := by omega
      rw [hfac, h2n]
      ring
    set f : ℕ → ℝ := fun n => jtpCoeff q N n * q ^ (n ^ 2)
    have hf1 : f (N + 1) = 0 := by simp [f, jtpCoeff]
    have hf2 : f (N + 2) = 0 := by simp [f, jtpCoeff]
    have hih : jtpProd q z N = ∑ n ∈ Finset.range (N + 1), f n * symTerm z n := by
      rw [ih]
      refine Finset.sum_congr rfl fun n _ => by dsimp only [f]; ring
    have hS1 : (1 + q ^ (4 * N + 2)) * ∑ n ∈ Finset.range (N + 1), f n * symTerm z n =
        (1 + q ^ (4 * N + 2)) * f 0 * symTerm z 0 +
          ∑ m ∈ Finset.range (N + 1), (1 + q ^ (4 * N + 2)) * f (m + 1) * symTerm z (m + 1) := by
      have hext : ∑ n ∈ Finset.range (N + 1), f n * symTerm z n =
          ∑ n ∈ Finset.range (N + 2), f n * symTerm z n := by
        symm
        rw [Finset.sum_range_succ, hf1, zero_mul, add_zero]
      rw [hext, Finset.sum_range_succ', mul_add, Finset.mul_sum, add_comm]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun m _ => by ring
    have hS2 := sum_mul_add_inv hz f N hf1 hf2
    rw [hstep, hih]
    have hexpand :
        (1 - q ^ (2 * N + 2)) * ((1 + q ^ (4 * N + 2)) + q ^ (2 * N + 1) * (z + z⁻¹)) *
            ∑ n ∈ Finset.range (N + 1), f n * symTerm z n =
          (1 - q ^ (2 * N + 2)) * ((1 + q ^ (4 * N + 2)) * f 0 + 2 * q ^ (2 * N + 1) * f 1) *
              symTerm z 0 +
            ∑ m ∈ Finset.range (N + 1),
              (1 - q ^ (2 * N + 2)) *
                ((1 + q ^ (4 * N + 2)) * f (m + 1) + q ^ (2 * N + 1) * f m +
                  q ^ (2 * N + 1) * f (m + 2)) * symTerm z (m + 1) := by
      calc
        (1 - q ^ (2 * N + 2)) * ((1 + q ^ (4 * N + 2)) + q ^ (2 * N + 1) * (z + z⁻¹)) *
              ∑ n ∈ Finset.range (N + 1), f n * symTerm z n
            = (1 - q ^ (2 * N + 2)) *
                ((1 + q ^ (4 * N + 2)) * ∑ n ∈ Finset.range (N + 1), f n * symTerm z n +
                  q ^ (2 * N + 1) *
                    ((z + z⁻¹) * ∑ n ∈ Finset.range (N + 1), f n * symTerm z n)) := by ring
        _ = (1 - q ^ (2 * N + 2)) *
              ((1 + q ^ (4 * N + 2)) * f 0 * symTerm z 0 +
                  ∑ m ∈ Finset.range (N + 1),
                    (1 + q ^ (4 * N + 2)) * f (m + 1) * symTerm z (m + 1) +
                q ^ (2 * N + 1) *
                  (2 * f 1 * symTerm z 0 +
                    ∑ m ∈ Finset.range (N + 1), (f m + f (m + 2)) * symTerm z (m + 1))) := by
              rw [hS1, hS2]
        _ = (1 - q ^ (2 * N + 2)) * ((1 + q ^ (4 * N + 2)) * f 0 + 2 * q ^ (2 * N + 1) * f 1) *
                symTerm z 0 +
              ((1 - q ^ (2 * N + 2)) *
                ∑ m ∈ Finset.range (N + 1), (1 + q ^ (4 * N + 2)) * f (m + 1) * symTerm z (m + 1) +
               (1 - q ^ (2 * N + 2)) * q ^ (2 * N + 1) *
                ∑ m ∈ Finset.range (N + 1), (f m + f (m + 2)) * symTerm z (m + 1)) := by ring
        _ = (1 - q ^ (2 * N + 2)) * ((1 + q ^ (4 * N + 2)) * f 0 + 2 * q ^ (2 * N + 1) * f 1) *
                symTerm z 0 +
              ∑ m ∈ Finset.range (N + 1),
                (1 - q ^ (2 * N + 2)) *
                  ((1 + q ^ (4 * N + 2)) * f (m + 1) + q ^ (2 * N + 1) * f m +
                    q ^ (2 * N + 1) * f (m + 2)) * symTerm z (m + 1) := by
              congr 1
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun m _ => by ring
    rw [hexpand]
    conv_rhs => rw [Finset.sum_range_succ', add_comm]
    congr 1
    · have h0 := jtpCoeff_step_zero q N
      dsimp only [f]
      rw [h0]
      ring
    · refine Finset.sum_congr rfl fun m hm => ?_
      have hmle : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hp := jtpCoeff_step_pos q N m hmle
      dsimp only [f]
      rw [hp]
      ring

private lemma one_sub_sum_le_prod (s : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih hfs
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h1a : 0 ≤ 1 - f a := by linarith
    have hs0 : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi => (hfs i hi).1
    nlinarith

private lemma prod_one_sub_le_one (s : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    ∏ i ∈ s, (1 - f i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih hfs
    have hnn : 0 ≤ ∏ i ∈ s, (1 - f i) := Finset.prod_nonneg fun i hi => by linarith [(hfs i hi).2]
    rw [Finset.prod_insert ha]
    nlinarith

private lemma jtpCoeff_bounds {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (N n : ℕ) :
    0 ≤ jtpCoeff q N n ∧ jtpCoeff q N n ≤ 1 := by
  dsimp only [jtpCoeff]
  split_ifs with h
  · have hA0 : 0 ≤ jtpA q N n := Finset.prod_nonneg fun j _ => by
      have hle : q ^ (2 * (N + n + 1 + j)) ≤ 1 := pow_le_one₀ hq0.le hq1.le
      linarith
    have hA1 : jtpA q N n ≤ 1 := prod_one_sub_le_one _ _ fun j _ =>
      ⟨by positivity, pow_le_one₀ hq0.le hq1.le⟩
    have hB0 : 0 ≤ jtpB q N n := Finset.prod_nonneg fun j _ => by
      have hle : q ^ (2 * (N - j)) ≤ 1 := pow_le_one₀ hq0.le hq1.le
      linarith
    have hB1 : jtpB q N n ≤ 1 := prod_one_sub_le_one _ _ fun j _ =>
      ⟨by positivity, pow_le_one₀ hq0.le hq1.le⟩
    exact ⟨mul_nonneg hA0 hB0, by nlinarith⟩
  · exact ⟨le_rfl, by norm_num⟩

private lemma tendsto_jtpCoeff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    Filter.Tendsto (fun N : ℕ => jtpCoeff q N n) Filter.atTop (nhds 1) := by
  have hq2_0 : 0 ≤ q ^ 2 := by positivity
  have hq2_1 : q ^ 2 < 1 := by nlinarith
  have hA : Filter.Tendsto (fun N : ℕ => jtpA q N n) Filter.atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun N : ℕ => 1 - (q ^ 2) ^ N / (1 - q ^ 2))
      (h := fun _ => (1 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
    · simpa only [zero_div, sub_zero] using
        tendsto_const_nhds.sub
          ((tendsto_pow_atTop_nhds_zero_of_lt_one hq2_0 hq2_1).div_const (1 - q ^ 2))
    · refine Filter.Eventually.of_forall fun N => ?_
      have hbern := one_sub_sum_le_prod (Finset.range (N - n))
        (fun j => q ^ (2 * (N + n + 1 + j)))
        (fun j _ => ⟨by positivity, pow_le_one₀ hq0.le hq1.le⟩)
      have hsum : ∑ j ∈ Finset.range (N - n), q ^ (2 * (N + n + 1 + j)) ≤
          (q ^ 2) ^ N / (1 - q ^ 2) := by
        calc
          ∑ j ∈ Finset.range (N - n), q ^ (2 * (N + n + 1 + j))
              ≤ ∑ j ∈ Finset.range (N - n), (q ^ 2) ^ N * (q ^ 2) ^ j := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [← pow_add, ← pow_mul]
                exact pow_le_pow_of_le_one hq0.le hq1.le (by omega)
          _ = (q ^ 2) ^ N * ∑ j ∈ Finset.range (N - n), (q ^ 2) ^ j := by
                rw [← Finset.mul_sum]
          _ ≤ (q ^ 2) ^ N * (∑' j : ℕ, (q ^ 2) ^ j) := by
                exact mul_le_mul_of_nonneg_left
                  ((summable_geometric_of_lt_one hq2_0 hq2_1).sum_le_tsum _
                    (fun _ _ => by positivity)) (by positivity)
          _ = (q ^ 2) ^ N / (1 - q ^ 2) := by
                rw [tsum_geometric_of_lt_one hq2_0 hq2_1, div_eq_mul_inv]
      dsimp only [jtpA]
      linarith
    · refine Filter.Eventually.of_forall fun N => ?_
      exact prod_one_sub_le_one _ _ fun j _ => ⟨by positivity, pow_le_one₀ hq0.le hq1.le⟩
  have hB : Filter.Tendsto (fun N : ℕ => jtpB q N n) Filter.atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun N : ℕ => 1 - (n : ℝ) * (q ^ 2) ^ (N - n))
      (h := fun _ => (1 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
    · have hshift : Filter.Tendsto (fun N : ℕ => (q ^ 2) ^ (N - n)) Filter.atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq2_0 hq2_1).comp
          (Filter.tendsto_sub_atTop_nat n)
      simpa only [mul_zero, sub_zero] using
        tendsto_const_nhds.sub (hshift.const_mul (n : ℝ))
    · refine Filter.eventually_atTop.mpr ⟨n, fun N hN => ?_⟩
      have hbern := one_sub_sum_le_prod (Finset.range n)
        (fun j => q ^ (2 * (N - j)))
        (fun j _ => ⟨by positivity, pow_le_one₀ hq0.le hq1.le⟩)
      have hsum : ∑ j ∈ Finset.range n, q ^ (2 * (N - j)) ≤ (n : ℝ) * (q ^ 2) ^ (N - n) := by
        calc
          ∑ j ∈ Finset.range n, q ^ (2 * (N - j))
              ≤ ∑ _j ∈ Finset.range n, (q ^ 2) ^ (N - n) := by
                refine Finset.sum_le_sum fun j hj => ?_
                have hjn : j < n := Finset.mem_range.mp hj
                rw [← pow_mul]
                exact pow_le_pow_of_le_one hq0.le hq1.le (by omega)
          _ = (n : ℝ) * (q ^ 2) ^ (N - n) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      dsimp only [jtpB]
      linarith
    · refine Filter.Eventually.of_forall fun N => ?_
      exact prod_one_sub_le_one _ _ fun j _ => ⟨by positivity, pow_le_one₀ hq0.le hq1.le⟩
  have hmul : Filter.Tendsto (fun N : ℕ => jtpA q N n * jtpB q N n) Filter.atTop (nhds 1) := by
    simpa only [mul_one] using hA.mul hB
  refine hmul.congr' (Filter.eventually_atTop.mpr ⟨n, fun N hN => ?_⟩)
  simp only [jtpCoeff, hN, ↓reduceIte]

private lemma summable_symTerm_mul_pow_sq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℝ) :
    Summable fun n : ℕ => |symTerm z n| * q ^ (n ^ 2) := by
  let M : ℝ := max |z| |z⁻¹| + 1
  have hM1 : 1 ≤ M := by
    dsimp only [M]
    linarith [le_max_left |z| |z⁻¹|, abs_nonneg z]
  have hM0 : 0 < M := by linarith
  have hbound : ∀ n : ℕ, |symTerm z n| ≤ 2 * M ^ n := by
    intro n
    cases n with
    | zero => simp [symTerm]
    | succ k =>
      dsimp only [symTerm]
      have h1 : |z| ≤ M := by dsimp only [M]; linarith [le_max_left |z| |z⁻¹|]
      have h2 : |z⁻¹| ≤ M := by dsimp only [M]; linarith [le_max_right |z| |z⁻¹|]
      calc
        |z ^ (k + 1) + (z⁻¹) ^ (k + 1)| ≤ |z ^ (k + 1)| + |(z⁻¹) ^ (k + 1)| := abs_add_le _ _
        _ = |z| ^ (k + 1) + |z⁻¹| ^ (k + 1) := by rw [abs_pow, abs_pow]
        _ ≤ M ^ (k + 1) + M ^ (k + 1) := by
              exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) h1 _)
                (pow_le_pow_left₀ (abs_nonneg _) h2 _)
        _ = 2 * M ^ (k + 1) := by ring
  have ht : Filter.Tendsto (fun n : ℕ => M * q ^ n) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul M
  rw [Metric.tendsto_atTop] at ht
  rcases ht (1 / 2) (by norm_num) with ⟨N0, hN0⟩
  rw [← summable_nat_add_iff N0]
  have hgeom : Summable fun k : ℕ => 2 * (1 / 2 : ℝ) ^ (k + N0) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (add_left_injective N0)).mul_left 2
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hgeom
  have hk := hN0 (k + N0) (Nat.le_add_left N0 k)
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hk
  calc
    |symTerm z (k + N0)| * q ^ ((k + N0) ^ 2)
        ≤ 2 * M ^ (k + N0) * q ^ ((k + N0) ^ 2) :=
          mul_le_mul_of_nonneg_right (hbound (k + N0)) (by positivity)
    _ = 2 * (M * q ^ (k + N0)) ^ (k + N0) := by
          rw [mul_pow, ← pow_mul, sq]
          ring
    _ ≤ 2 * (1 / 2 : ℝ) ^ (k + N0) := by
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hk.le _) (by norm_num)

private lemma jtp_tendsto {q z : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hz : z ≠ 0) :
    Filter.Tendsto (jtpProd q z) Filter.atTop
      (nhds (∑' n : ℕ, symTerm z n * q ^ (n ^ 2))) := by
  have heq : jtpProd q z = fun N : ℕ => ∑' n : ℕ, jtpCoeff q N n * symTerm z n * q ^ (n ^ 2) := by
    ext N
    rw [jtpProd_eq_sum hz N]
    refine (tsum_eq_sum (s := Finset.range (N + 1)) fun n hn => ?_).symm
    have hgt : ¬ (n ≤ N) := by
      simp only [Finset.mem_range, not_lt] at hn
      omega
    simp only [jtpCoeff, hgt, ↓reduceIte, zero_mul]
  rw [heq]
  refine tendsto_tsum_of_dominated_convergence (summable_symTerm_mul_pow_sq hq0 hq1 z)
    (fun n => ?_) (Filter.Eventually.of_forall fun N n => ?_)
  · simpa only [one_mul] using
      ((tendsto_jtpCoeff hq0 hq1 n).mul_const (symTerm z n)).mul_const (q ^ (n ^ 2))
  · have hb := jtpCoeff_bounds hq0 hq1 N n
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hb.1, abs_of_pos (pow_pos hq0 _)]
    have hnn : 0 ≤ |symTerm z n| * q ^ (n ^ 2) := by positivity
    calc
      jtpCoeff q N n * |symTerm z n| * q ^ (n ^ 2)
          = jtpCoeff q N n * (|symTerm z n| * q ^ (n ^ 2)) := by ring
      _ ≤ 1 * (|symTerm z n| * q ^ (n ^ 2)) := mul_le_mul_of_nonneg_right hb.2 hnn
      _ = |symTerm z n| * q ^ (n ^ 2) := one_mul _

/-!
Part 4: Euler Pentagonal Formula, Product Identities, and Final Evaluation
-/

private def phiProd (q : ℝ) (N : ℕ) : ℝ :=
  ∏ k ∈ Finset.range N, (1 - q ^ (k + 1))

private noncomputable def phiLim (q : ℝ) : ℝ :=
  ⨅ N : ℕ, phiProd q N

private lemma phiProd_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (N : ℕ) :
    0 ≤ phiProd q N := by
  refine Finset.prod_nonneg fun k _ => ?_
  linarith [pow_le_one₀ hq0 hq1 (n := k + 1)]

private lemma phiProd_antitone {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Antitone (phiProd q) := by
  refine antitone_nat_of_succ_le fun N => ?_
  dsimp only [phiProd]
  rw [Finset.prod_range_succ]
  have h0 : 0 ≤ phiProd q N := phiProd_nonneg hq0 hq1 N
  have h1 : 1 - q ^ (N + 1) ≤ 1 := by linarith [pow_nonneg hq0 (N + 1)]
  dsimp only [phiProd] at h0
  nlinarith

private lemma tendsto_phiProd {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Filter.Tendsto (phiProd q) Filter.atTop (nhds (phiLim q)) :=
  tendsto_atTop_ciInf (phiProd_antitone hq0 hq1) ⟨0, by rintro _ ⟨N, rfl⟩; exact phiProd_nonneg hq0 hq1 N⟩

private lemma phiLim_pos {q : ℝ} (hq0 : 0 < q) (hqhalf : q < 1 / 2) :
    0 < phiLim q := by
  have hq1 : q < 1 := by linarith
  have hlow : ∀ N : ℕ, 1 - q / (1 - q) ≤ phiProd q N := by
    intro N
    have hbern := one_sub_sum_le_prod (Finset.range N) (fun k => q ^ (k + 1))
      (fun k _ => ⟨by positivity, pow_le_one₀ hq0.le hq1.le⟩)
    have hsum : ∑ k ∈ Finset.range N, q ^ (k + 1) ≤ q / (1 - q) := by
      calc
        ∑ k ∈ Finset.range N, q ^ (k + 1)
            = q * ∑ k ∈ Finset.range N, q ^ k := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by rw [pow_succ']
        _ ≤ q * ∑' k : ℕ, q ^ k :=
              mul_le_mul_of_nonneg_left
                ((summable_geometric_of_lt_one hq0.le hq1).sum_le_tsum _ (fun _ _ => by positivity))
                hq0.le
        _ = q / (1 - q) := by
              rw [tsum_geometric_of_lt_one hq0.le hq1, div_eq_mul_inv]
    dsimp only [phiProd]
    linarith
  have hle : 1 - q / (1 - q) ≤ phiLim q :=
    le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_phiProd hq0.le hq1.le)
      (Filter.Eventually.of_forall hlow)
  have hpos : 0 < 1 - q / (1 - q) := by
    have hdiv : q / (1 - q) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  linarith

private lemma phiProd_two_mul (q : ℝ) (N : ℕ) :
    phiProd q (2 * N) = (∏ k ∈ Finset.range N, (1 - q ^ (2 * k + 1))) * phiProd (q ^ 2) N := by
  induction N with
  | zero => simp [phiProd]
  | succ N ih =>
    have h2 : 2 * (N + 1) = 2 * N + 2 := by omega
    dsimp only [phiProd] at ih ⊢
    rw [h2, Finset.prod_range_succ, Finset.prod_range_succ, ih,
      Finset.prod_range_succ, Finset.prod_range_succ]
    have hp : (q ^ 2) ^ (N + 1) = q ^ (2 * N + 2) := by
      have he : 2 * (N + 1) = 2 * N + 2 := by omega
      rw [← pow_mul, he]
    rw [hp]
    ring

private lemma symTerm_tsum_one {c : ℝ} (hc : 0 < c) :
    (∑' n : ℕ, symTerm 1 n * (Real.exp (-c)) ^ (n ^ 2)) = th3 c := by
  have hq0 : 0 < Real.exp (-c) := Real.exp_pos _
  have hq1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hs : Summable fun n : ℕ => symTerm 1 n * (Real.exp (-c)) ^ (n ^ 2) := by
    refine ((summable_symTerm_mul_pow_sq hq0 hq1 1).congr fun n => ?_).of_norm
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hq0 _)]
  rw [hs.tsum_eq_zero_add, th3_split_zero hc, ← tsum_mul_left]
  have h0 : symTerm 1 0 * (Real.exp (-c)) ^ (0 ^ 2) = 1 := by simp [symTerm]
  rw [h0]
  congr 1
  refine tsum_congr fun n => ?_
  simp only [symTerm, one_pow, inv_one, ← Real.exp_nat_mul]
  have hexp : (((n + 1) ^ 2 : ℕ) : ℝ) * (-c) = -c * ((n + 1 : ℕ) : ℝ) ^ 2 := by push_cast; ring
  rw [hexp]
  ring

private lemma symTerm_tsum_neg_one {c : ℝ} (hc : 0 < c) :
    (∑' n : ℕ, symTerm (-1) n * (Real.exp (-c)) ^ (n ^ 2)) = th4 c := by
  have hq0 : 0 < Real.exp (-c) := Real.exp_pos _
  have hq1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hs : Summable fun n : ℕ => symTerm (-1) n * (Real.exp (-c)) ^ (n ^ 2) := by
    refine ((summable_symTerm_mul_pow_sq hq0 hq1 (-1)).congr fun n => ?_).of_norm
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hq0 _)]
  rw [hs.tsum_eq_zero_add, th4_split_zero hc, ← tsum_mul_left]
  have h0 : symTerm (-1) 0 * (Real.exp (-c)) ^ (0 ^ 2) = 1 := by simp [symTerm]
  rw [h0]
  congr 1
  refine tsum_congr fun n => ?_
  simp only [symTerm, inv_neg, inv_one, ← Real.exp_nat_mul]
  have hexp : (((n + 1) ^ 2 : ℕ) : ℝ) * (-c) = -c * ((n + 1 : ℕ) : ℝ) ^ 2 := by push_cast; ring
  rw [hexp]
  ring

private lemma symTerm_tsum_q {c : ℝ} (hc : 0 < c) :
    (∑' n : ℕ, symTerm (Real.exp (-c)) n * (Real.exp (-c)) ^ (n ^ 2)) =
      Real.exp (c / 4) * th2 c := by
  have hq0 : 0 < Real.exp (-c) := Real.exp_pos _
  have hq1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hs_sym : Summable fun n : ℕ => symTerm (Real.exp (-c)) n * (Real.exp (-c)) ^ (n ^ 2) := by
    refine ((summable_symTerm_mul_pow_sq hq0 hq1 (Real.exp (-c))).congr fun n => ?_).of_norm
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hq0 _)]
  have hrhs : Real.exp (c / 4) * th2 c =
      ∑' m : ℤ, Real.exp (-c * ((m : ℝ) ^ 2 + (m : ℝ))) := by
    rw [th2, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hrhs]
  have hs_int : Summable fun m : ℤ => Real.exp (-c * ((m : ℝ) ^ 2 + (m : ℝ))) := by
    refine ((summable_th2 hc).mul_left (Real.exp (c / 4))).congr fun m => ?_
    rw [← Real.exp_add]
    congr 1
    ring
  rw [tsum_int_split_zero hs_int, hs_sym.tsum_eq_zero_add]
  have h0 : Real.exp (-c * (((0 : ℤ) : ℝ) ^ 2 + ((0 : ℤ) : ℝ))) = 1 := by simp
  have hsym0 : symTerm (Real.exp (-c)) 0 * (Real.exp (-c)) ^ (0 ^ 2) = 1 := by simp [symTerm]
  rw [h0, hsym0]
  congr 1
  refine tsum_congr fun n => ?_
  simp only [symTerm, add_mul, ← Real.exp_neg, neg_neg, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  · congr 1; push_cast; ring
  · congr 1; push_cast; ring


private lemma prod_one_add_even_shift (q : ℝ) (N : ℕ) :
    (1 + q ^ (2 * N)) * (∏ k ∈ Finset.range N, (1 + q ^ (2 * k))) =
      2 * ∏ k ∈ Finset.range N, (1 + q ^ (2 * k + 2)) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have h2n : 2 * (N + 1) = 2 * N + 2 := by omega
    rw [h2n]
    calc
      (1 + q ^ (2 * N + 2)) * ((∏ k ∈ Finset.range N, (1 + q ^ (2 * k))) * (1 + q ^ (2 * N)))
          = (1 + q ^ (2 * N + 2)) *
              ((1 + q ^ (2 * N)) * ∏ k ∈ Finset.range N, (1 + q ^ (2 * k))) := by ring
      _ = (1 + q ^ (2 * N + 2)) * (2 * ∏ k ∈ Finset.range N, (1 + q ^ (2 * k + 2))) := by rw [ih]
      _ = 2 * ((∏ k ∈ Finset.range N, (1 + q ^ (2 * k + 2))) * (1 + q ^ (2 * N + 2))) := by ring


private def chiProd (q : ℝ) (N : ℕ) : ℝ :=
  ∏ k ∈ Finset.range N, (1 + q ^ (2 * k + 1))

private noncomputable def chiLim (q : ℝ) : ℝ :=
  ⨆ N : ℕ, chiProd q N

private lemma one_le_chiProd {q : ℝ} (hq0 : 0 ≤ q) (N : ℕ) :
    1 ≤ chiProd q N := by
  induction N with
  | zero => simp [chiProd]
  | succ N ih =>
    dsimp only [chiProd] at ih ⊢
    rw [Finset.prod_range_succ]
    have h2 : 0 ≤ q ^ (2 * N + 1) := pow_nonneg hq0 _
    nlinarith

private lemma chiProd_monotone {q : ℝ} (hq0 : 0 ≤ q) :
    Monotone (chiProd q) := by
  refine monotone_nat_of_le_succ fun N => ?_
  dsimp only [chiProd]
  rw [Finset.prod_range_succ]
  have h1 : 1 ≤ chiProd q N := one_le_chiProd hq0 N
  have h2 : 0 ≤ q ^ (2 * N + 1) := pow_nonneg hq0 _
  dsimp only [chiProd] at h1
  nlinarith

private lemma chiProd_bddAbove {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    BddAbove (Set.range (chiProd q)) := by
  refine ⟨Real.exp (q / (1 - q)), ?_⟩
  rintro _ ⟨N, rfl⟩
  dsimp only [chiProd]
  have h1 : ∏ k ∈ Finset.range N, (1 + q ^ (2 * k + 1)) ≤
      ∏ k ∈ Finset.range N, Real.exp (q ^ (2 * k + 1)) := by
    refine Finset.prod_le_prod (fun k _ => by positivity) (fun k _ => ?_)
    linarith [Real.add_one_le_exp (q ^ (2 * k + 1))]
  rw [← Real.exp_sum] at h1
  refine le_trans h1 (Real.exp_le_exp.mpr ?_)
  have hsum : ∑ k ∈ Finset.range N, q ^ (2 * k + 1) ≤ ∑ k ∈ Finset.range (2 * N), q ^ (k + 1) := by
    have hsub : Finset.image (fun k => 2 * k) (Finset.range N) ⊆ Finset.range (2 * N) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      simp only [Finset.mem_range] at hk ⊢
      omega
    have hinj : Set.InjOn (fun k : ℕ => 2 * k) (Finset.range N) := fun a _ b _ hab => by
      dsimp only at hab
      omega
    calc
      ∑ k ∈ Finset.range N, q ^ (2 * k + 1)
          = ∑ x ∈ Finset.image (fun k => 2 * k) (Finset.range N), q ^ (x + 1) := by
              rw [Finset.sum_image hinj]
      _ ≤ ∑ x ∈ Finset.range (2 * N), q ^ (x + 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hq0 _
  have hgeom : ∑ x ∈ Finset.range (2 * N), q ^ (x + 1) ≤ q / (1 - q) := by
    calc
      ∑ x ∈ Finset.range (2 * N), q ^ (x + 1)
          = q * ∑ x ∈ Finset.range (2 * N), q ^ x := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => by rw [pow_succ']
      _ ≤ q * ∑' x : ℕ, q ^ x :=
            mul_le_mul_of_nonneg_left
              ((summable_geometric_of_lt_one hq0 hq1).sum_le_tsum _ (fun _ _ => pow_nonneg hq0 _))
              hq0
      _ = q / (1 - q) := by rw [tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]
  linarith

private lemma tendsto_chiProd {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Filter.Tendsto (chiProd q) Filter.atTop (nhds (chiLim q)) :=
  tendsto_atTop_ciSup (chiProd_monotone hq0) (chiProd_bddAbove hq0 hq1)

private lemma one_le_chiLim {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    1 ≤ chiLim q :=
  le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_chiProd hq0 hq1)
    (Filter.Eventually.of_forall (one_le_chiProd hq0))

private lemma chiLim_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    0 < chiLim q :=
  lt_of_lt_of_le zero_lt_one (one_le_chiLim hq0 hq1)

private lemma exp_neg_one_lt_half : Real.exp (-1 : ℝ) < 1 / 2 := by
  have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  rw [Real.exp_neg]
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  rw [inv_eq_one_div, one_div_lt_one_div hpos (by norm_num : (0 : ℝ) < 2)]
  exact he

private lemma th3_eq_phi_mul_chi_sq {c : ℝ} (hc : 0 < c) :
    th3 c = phiLim (Real.exp (-c) ^ 2) * chiLim (Real.exp (-c)) ^ 2 := by
  set q : ℝ := Real.exp (-c)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hfin : ∀ N : ℕ, jtpProd q 1 N = phiProd (q ^ 2) N * chiProd q N ^ 2 := by
    intro N
    dsimp only [jtpProd, phiProd, chiProd]
    have h1 : ∏ j ∈ Finset.range N, (1 - q ^ (2 * (j + 1))) =
        ∏ k ∈ Finset.range N, (1 - (q ^ 2) ^ (k + 1)) :=
      Finset.prod_congr rfl fun k _ => by rw [← pow_mul]
    have h2 : ∏ k ∈ Finset.range N,
        (1 + 1 * q ^ (2 * k + 1)) * (1 + (1 : ℝ)⁻¹ * q ^ (2 * k + 1)) =
        (∏ k ∈ Finset.range N, (1 + q ^ (2 * k + 1))) ^ 2 := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun k _ => by norm_num; ring
    rw [h1, h2]
  have htL : Filter.Tendsto (jtpProd q 1) Filter.atTop (nhds (th3 c)) := by
    rw [← symTerm_tsum_one hc]
    exact jtp_tendsto hq0 hq1 one_ne_zero
  have htR : Filter.Tendsto (fun N : ℕ => phiProd (q ^ 2) N * chiProd q N ^ 2) Filter.atTop
      (nhds (phiLim (q ^ 2) * chiLim q ^ 2)) :=
    (tendsto_phiProd (by positivity) (by nlinarith)).mul ((tendsto_chiProd hq0.le hq1).pow 2)
  rw [show jtpProd q 1 = fun N => phiProd (q ^ 2) N * chiProd q N ^ 2 from funext hfin] at htL
  exact tendsto_nhds_unique htL htR

private lemma phiLim_cube_eq {c : ℝ} (hc : 1 / 2 ≤ c) :
    Real.exp (c / 4) * th2 c * th3 c * th4 c = 2 * phiLim (Real.exp (-c) ^ 2) ^ 3 := by
  set q : ℝ := Real.exp (-c)
  set r : ℝ := q ^ 2
  have hc0 : 0 < c := by linarith
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by dsimp only [r]; nlinarith
  have hfin : ∀ N : ℕ,
      (1 + q ^ (2 * N)) * jtpProd q q N * jtpProd q 1 N * jtpProd q (-1) N * phiProd r N ^ 2 =
        2 * phiProd r N ^ 3 * phiProd r (2 * N) ^ 2 := by
    intro N
    have hphi_r : ∏ j ∈ Finset.range N, (1 - q ^ (2 * (j + 1))) = phiProd r N := by
      dsimp only [phiProd, r]
      refine Finset.prod_congr rfl fun j _ => by rw [← pow_mul]
    have hj_q : (1 + q ^ (2 * N)) * jtpProd q q N =
        2 * phiProd r N * (∏ k ∈ Finset.range N, (1 + r ^ (k + 1))) ^ 2 := by
      dsimp only [jtpProd]
      rw [hphi_r, Finset.prod_mul_distrib]
      have h1 : ∏ k ∈ Finset.range N, (1 + q * q ^ (2 * k + 1)) =
          ∏ k ∈ Finset.range N, (1 + q ^ (2 * k + 2)) :=
        Finset.prod_congr rfl fun k _ => by rw [← pow_succ']
      have h2 : ∏ k ∈ Finset.range N, (1 + q⁻¹ * q ^ (2 * k + 1)) =
          ∏ k ∈ Finset.range N, (1 + q ^ (2 * k)) := by
        refine Finset.prod_congr rfl fun k _ => ?_
        have hinv : q⁻¹ * q ^ (2 * k + 1) = q ^ (2 * k) := by
          rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hq0.ne', one_mul]
        rw [hinv]
      have h3 : ∏ k ∈ Finset.range N, (1 + q ^ (2 * k + 2)) =
          ∏ k ∈ Finset.range N, (1 + r ^ (k + 1)) := by
        dsimp only [r]
        refine Finset.prod_congr rfl fun k _ => ?_
        have he : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [← pow_mul, he]
      rw [h1, h2]
      calc
        (1 + q ^ (2 * N)) *
            (phiProd r N * ((∏ k ∈ Finset.range N, (1 + q ^ (2 * k + 2))) *
              (∏ k ∈ Finset.range N, (1 + q ^ (2 * k)))))
            = phiProd r N * (∏ k ∈ Finset.range N, (1 + q ^ (2 * k + 2))) *
                ((1 + q ^ (2 * N)) * ∏ k ∈ Finset.range N, (1 + q ^ (2 * k))) := by ring
        _ = phiProd r N * (∏ k ∈ Finset.range N, (1 + q ^ (2 * k + 2))) *
              (2 * ∏ k ∈ Finset.range N, (1 + q ^ (2 * k + 2))) := by
                rw [prod_one_add_even_shift]
        _ = 2 * phiProd r N * (∏ k ∈ Finset.range N, (1 + r ^ (k + 1))) ^ 2 := by
              rw [h3]; ring
    have hj_1m1 : jtpProd q 1 N * jtpProd q (-1) N =
        phiProd r N ^ 2 * (∏ k ∈ Finset.range N, (1 - r ^ (2 * k + 1))) ^ 2 := by
      dsimp only [jtpProd]
      rw [hphi_r]
      have h1 : ∏ k ∈ Finset.range N,
          (1 + 1 * q ^ (2 * k + 1)) * (1 + (1 : ℝ)⁻¹ * q ^ (2 * k + 1)) =
          (∏ k ∈ Finset.range N, (1 + q ^ (2 * k + 1))) ^ 2 := by
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun k _ => by norm_num; ring
      have h2 : ∏ k ∈ Finset.range N,
          (1 + (-1 : ℝ) * q ^ (2 * k + 1)) * (1 + (-1 : ℝ)⁻¹ * q ^ (2 * k + 1)) =
          (∏ k ∈ Finset.range N, (1 - q ^ (2 * k + 1))) ^ 2 := by
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun k _ => by norm_num; ring
      have h3 : (∏ k ∈ Finset.range N, (1 + q ^ (2 * k + 1))) *
          (∏ k ∈ Finset.range N, (1 - q ^ (2 * k + 1))) =
          ∏ k ∈ Finset.range N, (1 - r ^ (2 * k + 1)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        have hp : q ^ (2 * k + 1) * q ^ (2 * k + 1) = r ^ (2 * k + 1) := by
          dsimp only [r]; rw [← pow_add, ← pow_mul]; congr 1; omega
        calc
          (1 + q ^ (2 * k + 1)) * (1 - q ^ (2 * k + 1))
              = 1 - q ^ (2 * k + 1) * q ^ (2 * k + 1) := by ring
          _ = 1 - r ^ (2 * k + 1) := by rw [hp]
      rw [h1, h2]
      calc
        phiProd r N * (∏ k ∈ Finset.range N, (1 + q ^ (2 * k + 1))) ^ 2 *
            (phiProd r N * (∏ k ∈ Finset.range N, (1 - q ^ (2 * k + 1))) ^ 2)
            = phiProd r N ^ 2 *
                ((∏ k ∈ Finset.range N, (1 + q ^ (2 * k + 1))) *
                  (∏ k ∈ Finset.range N, (1 - q ^ (2 * k + 1)))) ^ 2 := by ring
        _ = phiProd r N ^ 2 * (∏ k ∈ Finset.range N, (1 - r ^ (2 * k + 1))) ^ 2 := by rw [h3]
    have hmerge : phiProd r N * (∏ k ∈ Finset.range N, (1 + r ^ (k + 1))) *
        (∏ k ∈ Finset.range N, (1 - r ^ (2 * k + 1))) = phiProd r (2 * N) := by
      rw [phiProd_two_mul r N]
      have hprod : phiProd r N * (∏ k ∈ Finset.range N, (1 + r ^ (k + 1))) = phiProd (r ^ 2) N := by
        dsimp only [phiProd]
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        have hp : r ^ (k + 1) * r ^ (k + 1) = (r ^ 2) ^ (k + 1) := by
          rw [← mul_pow, sq]
        calc
          (1 - r ^ (k + 1)) * (1 + r ^ (k + 1)) = 1 - r ^ (k + 1) * r ^ (k + 1) := by ring
          _ = 1 - (r ^ 2) ^ (k + 1) := by rw [hp]
      rw [hprod, mul_comm]
    calc
      (1 + q ^ (2 * N)) * jtpProd q q N * jtpProd q 1 N * jtpProd q (-1) N * phiProd r N ^ 2
          = ((1 + q ^ (2 * N)) * jtpProd q q N) * (jtpProd q 1 N * jtpProd q (-1) N) *
              phiProd r N ^ 2 := by ring
      _ = (2 * phiProd r N * (∏ k ∈ Finset.range N, (1 + r ^ (k + 1))) ^ 2) *
            (phiProd r N ^ 2 * (∏ k ∈ Finset.range N, (1 - r ^ (2 * k + 1))) ^ 2) *
            phiProd r N ^ 2 := by rw [hj_q, hj_1m1]
      _ = 2 * phiProd r N ^ 3 *
            (phiProd r N * (∏ k ∈ Finset.range N, (1 + r ^ (k + 1))) *
              (∏ k ∈ Finset.range N, (1 - r ^ (2 * k + 1)))) ^ 2 := by ring
      _ = 2 * phiProd r N ^ 3 * phiProd r (2 * N) ^ 2 := by rw [hmerge]
  have ht1 : Filter.Tendsto (fun N : ℕ => 1 + q ^ (2 * N)) Filter.atTop (nhds 1) := by
    have hpow : Filter.Tendsto (fun N : ℕ => r ^ N) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1
    have hadd : Filter.Tendsto (fun N : ℕ => (1 : ℝ) + r ^ N) Filter.atTop (nhds 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add hpow
    refine hadd.congr fun N => ?_
    dsimp only [r]
    rw [← pow_mul]
  have ht2 : Filter.Tendsto (jtpProd q q) Filter.atTop (nhds (Real.exp (c / 4) * th2 c)) := by
    rw [← symTerm_tsum_q hc0]
    exact jtp_tendsto hq0 hq1 hq0.ne'
  have ht3 : Filter.Tendsto (jtpProd q 1) Filter.atTop (nhds (th3 c)) := by
    rw [← symTerm_tsum_one hc0]
    exact jtp_tendsto hq0 hq1 one_ne_zero
  have ht4 : Filter.Tendsto (jtpProd q (-1)) Filter.atTop (nhds (th4 c)) := by
    rw [← symTerm_tsum_neg_one hc0]
    exact jtp_tendsto hq0 hq1 (by norm_num)
  have ht5 : Filter.Tendsto (phiProd r) Filter.atTop (nhds (phiLim r)) :=
    tendsto_phiProd hr0.le hr1.le
  have hsub : Filter.Tendsto (fun N : ℕ => 2 * N) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun N => by omega : ∀ N, N ≤ 2 * N) Filter.tendsto_id
  have ht6 : Filter.Tendsto (fun N : ℕ => phiProd r (2 * N)) Filter.atTop (nhds (phiLim r)) :=
    ht5.comp hsub
  have htL := (((ht1.mul ht2).mul ht3).mul ht4).mul (ht5.pow 2)
  have htR := ((ht5.pow 3).const_mul 2).mul (ht6.pow 2)
  have heq :
      (fun N : ℕ => (1 + q ^ (2 * N)) * jtpProd q q N * jtpProd q 1 N * jtpProd q (-1) N *
        phiProd r N ^ 2) =
      fun N : ℕ => 2 * phiProd r N ^ 3 * phiProd r (2 * N) ^ 2 := funext hfin
  rw [heq] at htL
  have hlim := tendsto_nhds_unique htL htR
  have hr_half : r < 1 / 2 := by
    have hreq : r = Real.exp (-2 * c) := by
      dsimp only [r, q]
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [hreq]
    exact lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) exp_neg_one_lt_half
  have hphi_pos : 0 < phiLim r := phiLim_pos hr0 hr_half
  have hphi2_ne : phiLim r ^ 2 ≠ 0 := (sq_pos_of_pos hphi_pos).ne'
  refine mul_right_cancel₀ hphi2_ne ?_
  calc
    Real.exp (c / 4) * th2 c * th3 c * th4 c * phiLim r ^ 2
        = 1 * (Real.exp (c / 4) * th2 c) * th3 c * th4 c * phiLim r ^ 2 := by ring
    _ = 2 * phiLim r ^ 3 * phiLim r ^ 2 := hlim


/-!
Part 3: Weber Class Invariant and Degree-5 2D Lattice Bijection
-/

private noncomputable def s2 : ℝ := Real.sqrt (Real.sqrt 2)

private lemma s2_pos : 0 < s2 := by
  dsimp only [s2]
  positivity

private lemma s2_pow_four : s2 ^ 4 = 2 := by
  dsimp only [s2]
  have h1 : Real.sqrt (Real.sqrt 2) ^ 2 = Real.sqrt 2 := Real.sq_sqrt (Real.sqrt_nonneg 2)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc
    Real.sqrt (Real.sqrt 2) ^ 4 = (Real.sqrt (Real.sqrt 2) ^ 2) ^ 2 := by ring
    _ = Real.sqrt 2 ^ 2 := by rw [h1]
    _ = 2 := h2

private lemma s2_pow_six : s2 ^ 6 = 2 * Real.sqrt 2 := by
  dsimp only [s2]
  have h1 : Real.sqrt (Real.sqrt 2) ^ 2 = Real.sqrt 2 := Real.sq_sqrt (Real.sqrt_nonneg 2)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc
    Real.sqrt (Real.sqrt 2) ^ 6 = (Real.sqrt (Real.sqrt 2) ^ 2) ^ 3 := by ring
    _ = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by rw [h1]; ring
    _ = 2 * Real.sqrt 2 := by rw [h2]

private noncomputable def weberG (c : ℝ) : ℝ :=
  Real.exp (c / 24) * chiLim (Real.exp (-c)) / s2

private lemma weberG_pos {c : ℝ} (hc : 0 < c) : 0 < weberG c := by
  dsimp only [weberG]
  have hq0 : 0 < Real.exp (-c) := Real.exp_pos _
  have hq1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact div_pos (mul_pos (Real.exp_pos _) (chiLim_pos hq0.le hq1)) s2_pos

private lemma weberG_pow_six {c : ℝ} (hc : 1 / 2 ≤ c) :
    weberG c ^ 6 = th3 c ^ 2 / (Real.sqrt 2 * th2 c * th4 c) := by
  have hc0 : 0 < c := by linarith
  have h3 := th3_eq_phi_mul_chi_sq hc0
  have hcube := phiLim_cube_eq hc
  have hth3p : 0 < th3 c := th3_pos hc0
  have hth2p : 0 < th2 c := th2_pos hc0
  have hth4p : 0 < th4 c := th4_pos hc0
  have hs2p : 0 < s2 := s2_pos
  have hexp6 : Real.exp (c / 24) ^ 6 = Real.exp (c / 4) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hmul : 2 * th3 c ^ 3 = Real.exp (c / 4) * th2 c * th3 c * th4 c * chiLim (Real.exp (-c)) ^ 6 := by
    calc
      2 * th3 c ^ 3
          = 2 * (phiLim (Real.exp (-c) ^ 2) * chiLim (Real.exp (-c)) ^ 2) ^ 3 := by rw [h3]
      _ = (2 * phiLim (Real.exp (-c) ^ 2) ^ 3) * chiLim (Real.exp (-c)) ^ 6 := by ring
      _ = Real.exp (c / 4) * th2 c * th3 c * th4 c * chiLim (Real.exp (-c)) ^ 6 := by rw [← hcube]
  have hchi6 : Real.exp (c / 4) * chiLim (Real.exp (-c)) ^ 6 * (th2 c * th4 c) = 2 * th3 c ^ 2 := by
    refine mul_right_cancel₀ hth3p.ne' ?_
    linarith
  dsimp only [weberG]
  rw [div_pow, mul_pow, hexp6, s2_pow_six]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  calc
    Real.exp (c / 4) * chiLim (Real.exp (-c)) ^ 6 * (Real.sqrt 2 * th2 c * th4 c)
        = Real.sqrt 2 * (Real.exp (c / 4) * chiLim (Real.exp (-c)) ^ 6 * (th2 c * th4 c)) := by ring
    _ = Real.sqrt 2 * (2 * th3 c ^ 2) := by rw [hchi6]
    _ = th3 c ^ 2 * (2 * Real.sqrt 2) := by ring

private lemma weberG_pi : weberG Real.pi = 1 := by
  have hpi : (1 / 2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have h6 := weberG_pow_six hpi
  have h24 := th2_pi_eq_th4_pi
  have h34 := th3_pi_sq_eq_sqrt_two_mul_th4_pi_sq
  have h4p : 0 < th4 Real.pi := th4_pos Real.pi_pos
  have hpow : weberG Real.pi ^ 6 = (1 : ℝ) ^ 6 := by
    rw [h6, h24, h34]
    have hne : Real.sqrt 2 * th4 Real.pi * th4 Real.pi ≠ 0 := by positivity
    rw [one_pow, div_eq_one_iff_eq hne]
    ring
  exact (pow_left_inj₀ (weberG_pos Real.pi_pos).le (by norm_num) (by norm_num : (6 : ℕ) ≠ 0)).mp hpow

private lemma weberG_pi_div_five : weberG (Real.pi / 5) = weberG (5 * Real.pi) := by
  have h1 : (1 / 2 : ℝ) ≤ Real.pi / 5 := by linarith [Real.pi_gt_three]
  have h2 : (1 / 2 : ℝ) ≤ 5 * Real.pi := by linarith [Real.pi_gt_three]
  have hp3 := th3_poisson (by norm_num : (0 : ℝ) < 5)
  have hp4 := th4_poisson (by norm_num : (0 : ℝ) < 5)
  have hp2 := th2_poisson (by norm_num : (0 : ℝ) < 5)
  have hm : Real.pi * 5 = 5 * Real.pi := by ring
  rw [hm] at hp3 hp4 hp2
  have hpow : weberG (Real.pi / 5) ^ 6 = weberG (5 * Real.pi) ^ 6 := by
    rw [weberG_pow_six h1, weberG_pow_six h2, hp3, hp4, hp2]
    have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hth2p : 0 < th2 (5 * Real.pi) := th2_pos (by positivity)
    have hth4p : 0 < th4 (5 * Real.pi) := th4_pos (by positivity)
    field_simp
  exact (pow_left_inj₀ (weberG_pos (by positivity)).le (weberG_pos (by positivity)).le
    (by norm_num : (6 : ℕ) ≠ 0)).mp hpow

private def deg5SplitEquiv : (ℤ × ℤ) ⊕ (Fin 4 × (ℤ × ℤ)) ≃ ℤ × ℤ where
  toFun
    | Sum.inl (a, b) => (a + 2 * b, 2 * a - b)
    | Sum.inr (0, (a, b)) => (a + 2 * b + 1, 2 * a - b)
    | Sum.inr (1, (a, b)) => (-(a + 2 * b + 1), -(2 * a - b))
    | Sum.inr (2, (a, b)) => (-(2 * a - b), a + 2 * b + 1)
    | Sum.inr (3, (a, b)) => (2 * a - b, -(a + 2 * b + 1))
  invFun p :=
    let x := p.1
    let y := p.2
    let r := (x + 2 * y) % 5
    if r = 0 then Sum.inl ((x + 2 * y) / 5, (2 * x - y) / 5)
    else if r = 1 then Sum.inr (0, ((x + 2 * y - 1) / 5, (2 * x - y - 2) / 5))
    else if r = 4 then Sum.inr (1, ((-x - 2 * y - 1) / 5, (-2 * x + y - 2) / 5))
    else if r = 2 then Sum.inr (2, ((y - 2 * x - 1) / 5, (2 * y + x - 2) / 5))
    else Sum.inr (3, ((-y + 2 * x - 1) / 5, (-2 * y - x - 2) / 5))
  left_inv z := by
    rcases z with ⟨a, b⟩ | ⟨i, ⟨a, b⟩⟩
    · dsimp only
      split_ifs <;> first | omega | (congr 1; ext <;> dsimp only <;> omega)
    · fin_cases i <;> dsimp only <;>
        split_ifs <;> first | omega | (congr 1; congr 1; ext <;> dsimp only <;> omega)
  right_inv p := by
    rcases p with ⟨x, y⟩
    dsimp only
    split_ifs <;> dsimp only <;> ext <;> dsimp only <;> omega

private lemma summable_exp_quad {c a b : ℝ} (hc : 0 < c) (ha : 0 < a) :
    Summable fun m : ℤ => Real.exp (-c * (a * (m : ℝ) ^ 2 + b * (m : ℝ))) := by
  have hhalf : 0 < c * a / 2 := by positivity
  have hbase := (summable_exp_neg_mul_int_sq hhalf).mul_left (Real.exp (c * b ^ 2 / (2 * a)))
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun m => ?_) hbase
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hsq : 0 ≤ c * a / 2 * ((m : ℝ) + b / a) ^ 2 := by positivity
  have hident : -c * (a * (m : ℝ) ^ 2 + b * (m : ℝ)) + c * a / 2 * ((m : ℝ) + b / a) ^ 2 =
      c * b ^ 2 / (2 * a) + -(c * a / 2) * (m : ℝ) ^ 2 := by
    field_simp [ha.ne']
    ring
  linarith

private lemma symTerm_tsum_exp {c a b : ℝ} (hc : 0 < c) (ha : 0 < a) :
    (∑' n : ℕ, symTerm (Real.exp (-c * b)) n * (Real.exp (-c * a)) ^ (n ^ 2)) =
      ∑' m : ℤ, Real.exp (-c * (a * (m : ℝ) ^ 2 + b * (m : ℝ))) := by
  have hq0 : 0 < Real.exp (-c * a) := Real.exp_pos _
  have hq1 : Real.exp (-c * a) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hs_sym : Summable fun n : ℕ =>
      symTerm (Real.exp (-c * b)) n * (Real.exp (-c * a)) ^ (n ^ 2) := by
    refine ((summable_symTerm_mul_pow_sq hq0 hq1 (Real.exp (-c * b))).congr fun n => ?_).of_norm
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hq0 _)]
  have hs_int : Summable fun m : ℤ => Real.exp (-c * (a * (m : ℝ) ^ 2 + b * (m : ℝ))) :=
    summable_exp_quad hc ha
  rw [tsum_int_split_zero hs_int, hs_sym.tsum_eq_zero_add]
  have h0 : Real.exp (-c * (a * ((0 : ℤ) : ℝ) ^ 2 + b * ((0 : ℤ) : ℝ))) = 1 := by simp
  have hsym0 : symTerm (Real.exp (-c * b)) 0 * (Real.exp (-c * a)) ^ (0 ^ 2) = 1 := by
    simp [symTerm]
  rw [h0, hsym0]
  congr 1
  refine tsum_congr fun n => ?_
  simp only [symTerm, add_mul, ← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  · congr 1; push_cast; ring
  · congr 1; push_cast; ring

private lemma chiProd_five_mul (q : ℝ) (N : ℕ) :
    chiProd q (5 * N) =
      chiProd (q ^ 5) N *
        (∏ k ∈ Finset.range N, (1 + q ^ 2 * (q ^ 5) ^ (2 * k + 1)) * (1 + (q ^ 2)⁻¹ * (q ^ 5) ^ (2 * k + 1))) *
        (∏ k ∈ Finset.range N, (1 + q ^ 4 * (q ^ 5) ^ (2 * k + 1)) * (1 + (q ^ 4)⁻¹ * (q ^ 5) ^ (2 * k + 1))) := by
  have hq_case : q = 0 ∨ q ≠ 0 := eq_or_ne q 0
  rcases hq_case with rfl | hq
  · simp [chiProd]
  · induction N with
    | zero => simp [chiProd]
    | succ N ih =>
      have h5 : 5 * (N + 1) = 5 * N + 5 := by omega
      dsimp only [chiProd] at ih ⊢
      rw [h5, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
        Finset.prod_range_succ, Finset.prod_range_succ, ih,
        Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
      have e1 : 2 * (5 * N) + 1 = 10 * N + 1 := by omega
      have e2 : 2 * (5 * N + 1) + 1 = 10 * N + 3 := by omega
      have e3 : 2 * (5 * N + 2) + 1 = 10 * N + 5 := by omega
      have e4 : 2 * (5 * N + 3) + 1 = 10 * N + 7 := by omega
      have e5 : 2 * (5 * N + 4) + 1 = 10 * N + 9 := by omega
      rw [e1, e2, e3, e4, e5]
      have p5 : (q ^ 5) ^ (2 * N + 1) = q ^ (10 * N + 5) := by
        rw [← pow_mul]; congr 1; omega
      have p7 : q ^ 2 * q ^ (10 * N + 5) = q ^ (10 * N + 7) := by
        rw [← pow_add]; congr 1; omega
      have p3 : (q ^ 2)⁻¹ * q ^ (10 * N + 5) = q ^ (10 * N + 3) := by
        have hsplit : q ^ (10 * N + 5) = q ^ 2 * q ^ (10 * N + 3) := by
          rw [← pow_add]; congr 1; omega
        rw [hsplit, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hq), one_mul]
      have p9 : q ^ 4 * q ^ (10 * N + 5) = q ^ (10 * N + 9) := by
        rw [← pow_add]; congr 1; omega
      have p1 : (q ^ 4)⁻¹ * q ^ (10 * N + 5) = q ^ (10 * N + 1) := by
        have hsplit : q ^ (10 * N + 5) = q ^ 4 * q ^ (10 * N + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hsplit, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 4 hq), one_mul]
      rw [p5, p7, p3, p9, p1]
      ring

private lemma th3_sq_sub_th3_five_sq {c : ℝ} (hc : 0 < c) :
    th3 c ^ 2 - th3 (5 * c) ^ 2 =
      4 * Real.exp (-c) * phiLim (Real.exp (-c) ^ 10) ^ 2 *
        (chiLim (Real.exp (-c)) / chiLim (Real.exp (-c) ^ 5)) := by
  set q : ℝ := Real.exp (-c)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h3 := summable_th3 hc
  have hprod : Summable fun p : ℤ × ℤ =>
      Real.exp (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
    have hp := summable_prod_of_norm h3.norm h3.norm
    refine hp.congr fun p => ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have hL : th3 c ^ 2 = ∑' p : ℤ × ℤ, Real.exp (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
    rw [sq, th3, tsum_mul_tsum_eq_tsum_prod h3.norm h3.norm]
    refine tsum_congr fun p => ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have hsum := (deg5SplitEquiv.summable_iff (f := fun p : ℤ × ℤ =>
    Real.exp (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)))).mpr hprod
  have h1 := hsum.comp_injective Sum.inl_injective
  have h2 := hsum.comp_injective Sum.inr_injective
  have hsplit : th3 c ^ 2 =
      th3 (5 * c) ^ 2 +
        4 * q * (∑' a : ℤ, Real.exp (-c * (5 * (a : ℝ) ^ 2 + 2 * (a : ℝ)))) *
          (∑' b : ℤ, Real.exp (-c * (5 * (b : ℝ) ^ 2 + 4 * (b : ℝ)))) := by
    rw [hL, ← deg5SplitEquiv.tsum_eq]
    change (∑' x : (ℤ × ℤ) ⊕ (Fin 4 × (ℤ × ℤ)),
      ((fun p : ℤ × ℤ => Real.exp (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) ∘
        deg5SplitEquiv) x) = _
    rw [h1.tsum_sum h2]
    have hpart1 : (∑' p : ℤ × ℤ,
        ((fun p : ℤ × ℤ => Real.exp (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) ∘
          deg5SplitEquiv) (Sum.inl p)) = th3 (5 * c) ^ 2 := by
      have h5c : 0 < 5 * c := by linarith
      have h5s := summable_th3 h5c
      rw [sq, th3, tsum_mul_tsum_eq_tsum_prod h5s.norm h5s.norm]
      refine tsum_congr fun ⟨a, b⟩ => ?_
      simp only [Function.comp_apply, deg5SplitEquiv, Equiv.coe_fn_mk, ← Real.exp_add]
      push_cast
      congr 1
      ring
    have hS1 := summable_exp_quad (a := 5) (b := 2) hc (by norm_num)
    have hS2 := summable_exp_quad (a := 5) (b := 4) hc (by norm_num)
    have hpart2_one : ∀ i : Fin 4,
        (∑' p : ℤ × ℤ,
          ((fun p : ℤ × ℤ => Real.exp (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) ∘
            deg5SplitEquiv) (Sum.inr (i, p))) =
        q * (∑' a : ℤ, Real.exp (-c * (5 * (a : ℝ) ^ 2 + 2 * (a : ℝ)))) *
          (∑' b : ℤ, Real.exp (-c * (5 * (b : ℝ) ^ 2 + 4 * (b : ℝ)))) := by
      intro i
      rw [mul_assoc, tsum_mul_tsum_eq_tsum_prod hS1.norm hS2.norm, ← tsum_mul_left]
      refine tsum_congr fun ⟨a, b⟩ => ?_
      fin_cases i <;>
        · dsimp only [Function.comp_apply, deg5SplitEquiv, Equiv.coe_fn_mk, q]
          rw [← Real.exp_add, ← Real.exp_add]
          push_cast
          congr 1
          ring
    have hpart2 : (∑' x : Fin 4 × (ℤ × ℤ),
        ((fun p : ℤ × ℤ => Real.exp (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) ∘
          deg5SplitEquiv) (Sum.inr x)) =
        4 * q * (∑' a : ℤ, Real.exp (-c * (5 * (a : ℝ) ^ 2 + 2 * (a : ℝ)))) *
          (∑' b : ℤ, Real.exp (-c * (5 * (b : ℝ) ^ 2 + 4 * (b : ℝ)))) := by
      change (∑' x : Fin 4 × (ℤ × ℤ),
        (((fun p : ℤ × ℤ => Real.exp (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) ∘
          deg5SplitEquiv) ∘ Sum.inr) x) = _
      rw [h2.tsum_prod, tsum_fintype]
      have hterm : ∀ i : Fin 4,
          (∑' p : ℤ × ℤ, (((fun p : ℤ × ℤ => Real.exp (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) ∘
            deg5SplitEquiv) ∘ Sum.inr) (i, p)) =
          q * (∑' a : ℤ, Real.exp (-c * (5 * (a : ℝ) ^ 2 + 2 * (a : ℝ)))) *
            (∑' b : ℤ, Real.exp (-c * (5 * (b : ℝ) ^ 2 + 4 * (b : ℝ)))) :=
        fun i => hpart2_one i
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    rw [hpart1, hpart2]
  have hfin : ∀ N : ℕ,
      chiProd (q ^ 5) N * jtpProd (q ^ 5) (q ^ 2) N * jtpProd (q ^ 5) (q ^ 4) N =
        phiProd (q ^ 10) N ^ 2 * chiProd q (5 * N) := by
    intro N
    dsimp only [jtpProd]
    have hphi10 : ∏ j ∈ Finset.range N, (1 - (q ^ 5) ^ (2 * (j + 1))) = phiProd (q ^ 10) N := by
      dsimp only [phiProd]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← pow_mul, ← pow_mul]
      congr 2
      omega
    rw [hphi10, chiProd_five_mul q N]
    ring
  have hq5_eq : q ^ 5 = Real.exp (-c * 5) := by
    dsimp only [q]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hq2_eq : q ^ 2 = Real.exp (-c * 2) := by
    dsimp only [q]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hq4_eq : q ^ 4 = Real.exp (-c * 4) := by
    dsimp only [q]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hq5_pos : 0 < q ^ 5 := pow_pos hq0 5
  have hq5_lt : q ^ 5 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num)
  have hq10_pos : 0 ≤ q ^ 10 := by positivity
  have hq10_le : q ^ 10 ≤ 1 := pow_le_one₀ hq0.le hq1.le
  have ht1 : Filter.Tendsto (chiProd (q ^ 5)) Filter.atTop (nhds (chiLim (q ^ 5))) :=
    tendsto_chiProd hq5_pos.le hq5_lt
  have ht2 : Filter.Tendsto (jtpProd (q ^ 5) (q ^ 2)) Filter.atTop
      (nhds (∑' a : ℤ, Real.exp (-c * (5 * (a : ℝ) ^ 2 + 2 * (a : ℝ))))) := by
    rw [hq5_eq, hq2_eq, ← symTerm_tsum_exp hc (by norm_num : (0 : ℝ) < 5)]
    exact jtp_tendsto (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by nlinarith)) (Real.exp_pos _).ne'
  have ht3 : Filter.Tendsto (jtpProd (q ^ 5) (q ^ 4)) Filter.atTop
      (nhds (∑' b : ℤ, Real.exp (-c * (5 * (b : ℝ) ^ 2 + 4 * (b : ℝ))))) := by
    rw [hq5_eq, hq4_eq, ← symTerm_tsum_exp hc (by norm_num : (0 : ℝ) < 5)]
    exact jtp_tendsto (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by nlinarith)) (Real.exp_pos _).ne'
  have hsub5 : Filter.Tendsto (fun N : ℕ => 5 * N) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun N => by omega : ∀ N, N ≤ 5 * N) Filter.tendsto_id
  have htR : Filter.Tendsto (fun N : ℕ => phiProd (q ^ 10) N ^ 2 * chiProd q (5 * N)) Filter.atTop
      (nhds (phiLim (q ^ 10) ^ 2 * chiLim q)) :=
    ((tendsto_phiProd hq10_pos hq10_le).pow 2).mul ((tendsto_chiProd hq0.le hq1).comp hsub5)
  have htL := (ht1.mul ht2).mul ht3
  have hfun : (fun N : ℕ => chiProd (q ^ 5) N * jtpProd (q ^ 5) (q ^ 2) N * jtpProd (q ^ 5) (q ^ 4) N) =
      fun N => phiProd (q ^ 10) N ^ 2 * chiProd q (5 * N) := funext hfin
  rw [hfun] at htL
  have hlim := tendsto_nhds_unique htL htR
  have hchi5p : 0 < chiLim (q ^ 5) := chiLim_pos hq5_pos.le hq5_lt
  have hprod_eq :
      (∑' a : ℤ, Real.exp (-c * (5 * (a : ℝ) ^ 2 + 2 * (a : ℝ)))) *
        (∑' b : ℤ, Real.exp (-c * (5 * (b : ℝ) ^ 2 + 4 * (b : ℝ)))) =
      phiLim (q ^ 10) ^ 2 * (chiLim q / chiLim (q ^ 5)) := by
    refine mul_left_cancel₀ hchi5p.ne' ?_
    calc
      chiLim (q ^ 5) *
          ((∑' a : ℤ, Real.exp (-c * (5 * (a : ℝ) ^ 2 + 2 * (a : ℝ)))) *
            (∑' b : ℤ, Real.exp (-c * (5 * (b : ℝ) ^ 2 + 4 * (b : ℝ)))))
          = chiLim (q ^ 5) * (∑' a : ℤ, Real.exp (-c * (5 * (a : ℝ) ^ 2 + 2 * (a : ℝ)))) *
              (∑' b : ℤ, Real.exp (-c * (5 * (b : ℝ) ^ 2 + 4 * (b : ℝ)))) := by ring
      _ = phiLim (q ^ 10) ^ 2 * chiLim q := hlim
      _ = chiLim (q ^ 5) * (phiLim (q ^ 10) ^ 2 * (chiLim q / chiLim (q ^ 5))) := by
            field_simp [hchi5p.ne']
  rw [hsplit, show 4 * q * (∑' a : ℤ, Real.exp (-c * (5 * (a : ℝ) ^ 2 + 2 * (a : ℝ)))) *
      (∑' b : ℤ, Real.exp (-c * (5 * (b : ℝ) ^ 2 + 4 * (b : ℝ)))) =
      4 * q * ((∑' a : ℤ, Real.exp (-c * (5 * (a : ℝ) ^ 2 + 2 * (a : ℝ)))) *
        (∑' b : ℤ, Real.exp (-c * (5 * (b : ℝ) ^ 2 + 4 * (b : ℝ))))) by ring, hprod_eq]
  ring

private lemma th3_sq_div_th3_five_sq {c : ℝ} (hc : 0 < c) :
    th3 c ^ 2 / th3 (5 * c) ^ 2 = 1 + 2 * weberG c / weberG (5 * c) ^ 5 := by
  have h5c : 0 < 5 * c := by linarith
  have hsub := th3_sq_sub_th3_five_sq hc
  have h3_5 := th3_eq_phi_mul_chi_sq h5c
  have hq5 : Real.exp (-(5 * c)) = Real.exp (-c) ^ 5 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hq10 : Real.exp (-(5 * c)) ^ 2 = Real.exp (-c) ^ 10 := by
    rw [hq5, ← pow_mul]
  rw [hq10, hq5] at h3_5
  have hth5p : 0 < th3 (5 * c) := th3_pos h5c
  have hchi5p : 0 < chiLim (Real.exp (-c) ^ 5) :=
    chiLim_pos (pow_nonneg (Real.exp_pos _).le 5)
      (pow_lt_one₀ (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith)) (by norm_num))
  have hphi10 : phiLim (Real.exp (-c) ^ 10) = th3 (5 * c) / chiLim (Real.exp (-c) ^ 5) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hchi5p.ne')]
    exact h3_5.symm
  have hG5 : weberG (5 * c) = Real.exp (5 * c / 24) * chiLim (Real.exp (-c) ^ 5) / s2 := by
    dsimp only [weberG]
    rw [hq5]
  have hs2p : 0 < s2 := s2_pos
  have hs2_4 : s2 ^ 4 = 2 := s2_pow_four
  have hexp_cancel : Real.exp (-c) * Real.exp (5 * c / 24) ^ 5 = Real.exp (c / 24) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hratio : 4 * Real.exp (-c) * chiLim (Real.exp (-c)) / chiLim (Real.exp (-c) ^ 5) ^ 5 =
      2 * weberG c / weberG (5 * c) ^ 5 := by
    rw [hG5]
    dsimp only [weberG]
    have hne1 : chiLim (Real.exp (-c) ^ 5) ^ 5 ≠ 0 := pow_ne_zero 5 hchi5p.ne'
    have hne2 : (Real.exp (5 * c / 24) * chiLim (Real.exp (-c) ^ 5) / s2) ^ 5 ≠ 0 := by positivity
    rw [div_eq_div_iff hne1 hne2, div_pow, mul_pow]
    field_simp [hs2p.ne']
    have hmul5 : c * 5 / 24 = 5 * c / 24 := by ring
    rw [hmul5]
    calc
      4 * Real.exp (-c) * chiLim (Real.exp (-c)) * Real.exp (5 * c / 24) ^ 5
          = 4 * (Real.exp (-c) * Real.exp (5 * c / 24) ^ 5) * chiLim (Real.exp (-c)) := by ring
      _ = 4 * Real.exp (c / 24) * chiLim (Real.exp (-c)) := by rw [hexp_cancel]
      _ = chiLim (Real.exp (-c)) * 2 * 2 * Real.exp (c / 24) := by ring
      _ = chiLim (Real.exp (-c)) * s2 ^ 4 * 2 * Real.exp (c / 24) := by rw [hs2_4]
  rw [hphi10] at hsub
  have hstep : th3 c ^ 2 / th3 (5 * c) ^ 2 - 1 =
      4 * Real.exp (-c) * chiLim (Real.exp (-c)) / chiLim (Real.exp (-c) ^ 5) ^ 5 := by
    rw [div_sub_one (pow_ne_zero 2 hth5p.ne'), hsub]
    have hT : th3 (5 * c) ≠ 0 := hth5p.ne'
    have hC : chiLim (Real.exp (-c) ^ 5) ≠ 0 := hchi5p.ne'
    rw [div_pow, div_eq_div_iff (pow_ne_zero 2 hT) (pow_ne_zero 5 hC)]
    field_simp [hC]
  linarith [hstep, hratio]

private lemma weberG_five_pi : weberG (5 * Real.pi) = Real.goldenRatio := by
  set v : ℝ := weberG (5 * Real.pi)
  have hvpos : 0 < v := weberG_pos (by positivity)
  have h1 := th3_sq_div_th3_five_sq Real.pi_pos
  rw [weberG_pi] at h1
  have h2 := th3_sq_div_th3_five_sq (by positivity : (0 : ℝ) < Real.pi / 5)
  have h5pi : 5 * (Real.pi / 5) = Real.pi := by ring
  rw [h5pi, weberG_pi_div_five, weberG_pi] at h2
  have hp3 := th3_poisson (by norm_num : (0 : ℝ) < 5)
  have hm : Real.pi * 5 = 5 * Real.pi := by ring
  rw [hm] at hp3
  have hth3p : 0 < th3 Real.pi := th3_pos Real.pi_pos
  have hth5p : 0 < th3 (5 * Real.pi) := th3_pos (by positivity)
  have hprod : (th3 (Real.pi / 5) ^ 2 / th3 Real.pi ^ 2) * (th3 Real.pi ^ 2 / th3 (5 * Real.pi) ^ 2) = 5 := by
    rw [hp3]
    have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    field_simp [hth3p.ne', hth5p.ne']
    nlinarith [hs5]
  rw [h1, h2] at hprod
  have hpoly : 2 * (v ^ 2 - v - 1) ^ 2 * (v ^ 2 + 1) = 0 := by
    have hv5 : v ^ 5 ≠ 0 := pow_ne_zero 5 hvpos.ne'
    have hmul : (1 + 2 * v / (1 : ℝ) ^ 5) * (1 + 2 * 1 / v ^ 5) * v ^ 5 = 5 * v ^ 5 := by
      rw [hprod]
    field_simp [hv5] at hmul
    nlinarith [hmul]
  have hquad : v ^ 2 - v - 1 = 0 := by
    have hpos : 0 < v ^ 2 + 1 := by positivity
    have hsq : (v ^ 2 - v - 1) ^ 2 = 0 := by nlinarith
    exact sq_eq_zero_iff.mp hsq
  have hphi : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
  rw [hphi]
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hfac : (v - (1 + Real.sqrt 5) / 2) * (v - (1 - Real.sqrt 5) / 2) = 0 := by
    nlinarith [hquad, hs5]
  have hgt : 0 < v - (1 - Real.sqrt 5) / 2 := by
    have hs5_gt : (1 : ℝ) < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  rcases mul_eq_zero.mp hfac with h | h
  · linarith
  · linarith

private lemma chi_ratio_eq :
    chiLim (Real.exp (-Real.pi)) ^ 5 / chiLim (Real.exp (-Real.pi) ^ 5) = 2 / Real.goldenRatio := by
  have hG1 : weberG Real.pi = 1 := weberG_pi
  have hG5 : weberG (5 * Real.pi) = Real.goldenRatio := weberG_five_pi
  have hq5 : Real.exp (-(5 * Real.pi)) = Real.exp (-Real.pi) ^ 5 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hchi1 : chiLim (Real.exp (-Real.pi)) = s2 * Real.exp (-Real.pi / 24) := by
    dsimp only [weberG] at hG1
    have h1 : Real.exp (Real.pi / 24) * chiLim (Real.exp (-Real.pi)) = s2 := by
      rw [div_eq_one_iff_eq s2_pos.ne'] at hG1
      exact hG1
    have hexp : Real.exp (Real.pi / 24) * Real.exp (-Real.pi / 24) = 1 := by
      rw [← Real.exp_add]
      have : Real.pi / 24 + -Real.pi / 24 = 0 := by ring
      rw [this, Real.exp_zero]
    calc
      chiLim (Real.exp (-Real.pi))
          = (Real.exp (Real.pi / 24) * chiLim (Real.exp (-Real.pi))) * Real.exp (-Real.pi / 24) := by
              rw [mul_assoc, mul_comm (chiLim _), ← mul_assoc, hexp, one_mul]
      _ = s2 * Real.exp (-Real.pi / 24) := by rw [h1]
  have hchi5 : chiLim (Real.exp (-Real.pi) ^ 5) =
      Real.goldenRatio * s2 * Real.exp (-5 * Real.pi / 24) := by
    dsimp only [weberG] at hG5
    rw [hq5] at hG5
    have h1 : Real.exp (5 * Real.pi / 24) * chiLim (Real.exp (-Real.pi) ^ 5) =
        Real.goldenRatio * s2 := by
      rw [div_eq_iff s2_pos.ne'] at hG5
      exact hG5
    have hexp : Real.exp (5 * Real.pi / 24) * Real.exp (-5 * Real.pi / 24) = 1 := by
      rw [← Real.exp_add]
      have : 5 * Real.pi / 24 + -5 * Real.pi / 24 = 0 := by ring
      rw [this, Real.exp_zero]
    calc
      chiLim (Real.exp (-Real.pi) ^ 5)
          = (Real.exp (5 * Real.pi / 24) * chiLim (Real.exp (-Real.pi) ^ 5)) *
              Real.exp (-5 * Real.pi / 24) := by
              rw [mul_assoc, mul_comm (chiLim _), ← mul_assoc, hexp, one_mul]
      _ = Real.goldenRatio * s2 * Real.exp (-5 * Real.pi / 24) := by rw [h1]
  rw [hchi1, hchi5]
  have hexp5 : Real.exp (-Real.pi / 24) ^ 5 = Real.exp (-5 * Real.pi / 24) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hphi_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hs2p : 0 < s2 := s2_pos
  rw [mul_pow, hexp5]
  have hne : Real.goldenRatio * s2 * Real.exp (-5 * Real.pi / 24) ≠ 0 := by positivity
  rw [div_eq_div_iff hne hphi_pos.ne']
  calc
    s2 ^ 5 * Real.exp (-5 * Real.pi / 24) * Real.goldenRatio
        = s2 ^ 4 * (Real.goldenRatio * s2 * Real.exp (-5 * Real.pi / 24)) := by ring
    _ = 2 * (Real.goldenRatio * s2 * Real.exp (-5 * Real.pi / 24)) := by rw [s2_pow_four]


/-!
Part 4: Power-Series Stabilization, Majorization, and Dominated Convergence
-/

private noncomputable def altGeomPS (m : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => if m ∣ k then (-1 : ℚ) ^ (k / m) else 0

private noncomputable def posGeomPS (m : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => if m ∣ k then (1 : ℚ) else 0

private lemma dvd_sub_self_iff {m k : ℕ} (hmk : m ≤ k) : m ∣ k - m ↔ m ∣ k := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q + 1, ?_⟩
    rw [Nat.mul_succ]
    omega
  · rintro ⟨q, hq⟩
    cases q with
    | zero =>
      have hk0 : k = 0 := by simpa using hq
      have hm0 : m = 0 := by omega
      simp [hk0, hm0]
    | succ q' =>
      refine ⟨q', ?_⟩
      rw [Nat.mul_succ] at hq
      omega

private lemma mul_altGeomPS {m : ℕ} (hm : 1 ≤ m) :
    (1 + (PowerSeries.X : PowerSeries ℚ) ^ m) * altGeomPS m = 1 := by
  ext k
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
  dsimp only [altGeomPS]
  simp only [PowerSeries.coeff_mk]
  by_cases hk0 : k = 0
  · subst hk0
    have hlt : ¬ (m ≤ 0) := by omega
    simp [hlt]
  · simp only [hk0, ↓reduceIte]
    by_cases hmk : m ≤ k
    · simp only [hmk, ↓reduceIte]
      by_cases hdvd : m ∣ k
      · have hdvd' : m ∣ k - m := (dvd_sub_self_iff hmk).mpr hdvd
        simp only [hdvd, hdvd', ↓reduceIte]
        have hdiv : k / m = (k - m) / m + 1 := by
          rcases hdvd with ⟨q, rfl⟩
          have hq : 1 ≤ q := by
            rcases Nat.eq_zero_or_pos q with rfl | hqp
            · simp at hk0
            · exact hqp
          have hsub : m * q - m = m * (q - 1) := by
            cases q with
            | zero => omega
            | succ q' => simp [Nat.mul_succ]
          rw [hsub, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
          omega
        rw [hdiv, pow_succ]
        ring
      · have hdvd' : ¬ (m ∣ k - m) := fun h => hdvd ((dvd_sub_self_iff hmk).mp h)
        simp [hdvd, hdvd']
    · simp only [hmk, ↓reduceIte, add_zero]
      have hdvd : ¬ (m ∣ k) := fun h => by
        have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) h
        omega
      simp [hdvd]

private lemma mul_posGeomPS {m : ℕ} (hm : 1 ≤ m) :
    (1 - (PowerSeries.X : PowerSeries ℚ) ^ m) * posGeomPS m = 1 := by
  ext k
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
  dsimp only [posGeomPS]
  simp only [PowerSeries.coeff_mk]
  by_cases hk0 : k = 0
  · subst hk0
    have hlt : ¬ (m ≤ 0) := by omega
    simp [hlt]
  · simp only [hk0, ↓reduceIte]
    by_cases hmk : m ≤ k
    · simp only [hmk, ↓reduceIte]
      by_cases hdvd : m ∣ k
      · have hdvd' : m ∣ k - m := (dvd_sub_self_iff hmk).mpr hdvd
        simp [hdvd, hdvd']
      · have hdvd' : ¬ (m ∣ k - m) := fun h => hdvd ((dvd_sub_self_iff hmk).mp h)
        simp [hdvd, hdvd']
    · simp only [hmk, ↓reduceIte, sub_zero]
      have hdvd : ¬ (m ∣ k) := fun h => by
        have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) h
        omega
      simp [hdvd]

private lemma inv_eq_of_mul_eq_one {f g : PowerSeries ℚ} (h : f * g = 1) :
    f⁻¹ = g := by
  have hu : IsUnit f := isUnit_iff_exists_inv.mpr ⟨g, h⟩
  have h1 : f * f⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel f (PowerSeries.isUnit_iff_constantCoeff.mp hu).ne_zero
  calc
    f⁻¹ = 1 * f⁻¹ := (one_mul _).symm
    _ = (g * f) * f⁻¹ := by rw [← h, mul_comm f g]
    _ = g * (f * f⁻¹) := mul_assoc _ _ _
    _ = g * 1 := by rw [h1]
    _ = g := mul_one _

private lemma inv_one_add_X_pow {m : ℕ} (hm : 1 ≤ m) :
    (1 + (PowerSeries.X : PowerSeries ℚ) ^ m)⁻¹ = altGeomPS m :=
  inv_eq_of_mul_eq_one (mul_altGeomPS hm)

private lemma inv_one_sub_X_pow {m : ℕ} (hm : 1 ≤ m) :
    (1 - (PowerSeries.X : PowerSeries ℚ) ^ m)⁻¹ = posGeomPS m :=
  inv_eq_of_mul_eq_one (mul_posGeomPS hm)

private noncomputable def psNum (N : ℕ) : PowerSeries ℚ :=
  (∏ n ∈ Finset.range N, (1 + (PowerSeries.X : PowerSeries ℚ) ^ (2 * n + 1))) ^ 5

private noncomputable def psDen (N : ℕ) : PowerSeries ℚ :=
  ∏ n ∈ Finset.range N, (1 + (PowerSeries.X : PowerSeries ℚ) ^ (5 * (2 * n + 1)))

private noncomputable def psDenInv (N : ℕ) : PowerSeries ℚ :=
  ∏ n ∈ Finset.range N, altGeomPS (5 * (2 * n + 1))

private noncomputable def psMaj (N : ℕ) : PowerSeries ℚ :=
  psNum N * ∏ n ∈ Finset.range N, posGeomPS (5 * (2 * n + 1))

private lemma psDen_inv_eq (N : ℕ) : (psDen N)⁻¹ = psDenInv N := by
  refine inv_eq_of_mul_eq_one ?_
  dsimp only [psDen, psDenInv]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun n _ => ?_
  exact mul_altGeomPS (by omega)

private lemma coeff_mul_eq_of_unit_tail {f g : PowerSeries ℚ} {k : ℕ}
    (h0 : PowerSeries.coeff (R := ℚ) 0 f = 1)
    (htail : ∀ j, 1 ≤ j → j ≤ k → PowerSeries.coeff (R := ℚ) j f = 0) :
    ∀ j ≤ k, PowerSeries.coeff (R := ℚ) j (g * f) = PowerSeries.coeff (R := ℚ) j g := by
  intro j hj
  rw [PowerSeries.coeff_mul]
  rw [Finset.sum_eq_single (j, 0)]
  · rw [h0, mul_one]
  · intro x hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have hx2 : x.2 ≠ 0 := by
      intro h0'
      apply hne
      ext <;> dsimp only <;> omega
    have hle : x.2 ≤ k := by omega
    rw [htail x.2 (Nat.pos_of_ne_zero hx2) hle, mul_zero]
  · intro hmem
    exfalso
    exact hmem (Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_zero j))

private lemma coeff_mul_congr {f₁ f₂ g₁ g₂ : PowerSeries ℚ} {k : ℕ}
    (hf : ∀ j ≤ k, PowerSeries.coeff (R := ℚ) j f₁ = PowerSeries.coeff (R := ℚ) j f₂)
    (hg : ∀ j ≤ k, PowerSeries.coeff (R := ℚ) j g₁ = PowerSeries.coeff (R := ℚ) j g₂) :
    ∀ j ≤ k, PowerSeries.coeff (R := ℚ) j (f₁ * g₁) = PowerSeries.coeff (R := ℚ) j (f₂ * g₂) := by
  intro j hj
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [hf x.1 (by omega), hg x.2 (by omega)]

private lemma coeff_pow_congr {f₁ f₂ : PowerSeries ℚ} {k : ℕ}
    (hf : ∀ j ≤ k, PowerSeries.coeff (R := ℚ) j f₁ = PowerSeries.coeff (R := ℚ) j f₂)
    (m : ℕ) :
    ∀ j ≤ k, PowerSeries.coeff (R := ℚ) j (f₁ ^ m) = PowerSeries.coeff (R := ℚ) j (f₂ ^ m) := by
  induction m with
  | zero => intro j _; simp
  | succ m ih =>
    intro j hj
    rw [pow_succ, pow_succ]
    exact coeff_mul_congr ih hf j hj

private lemma coeff_psTrunc_eq_a {k N : ℕ} (hN : k < N) :
    PowerSeries.coeff (R := ℚ) k (psNum N * psDenInv N) = a k := by
  have hnum : ∀ M, k + 1 ≤ M → ∀ j ≤ k,
      PowerSeries.coeff (R := ℚ) j (∏ n ∈ Finset.range M, (1 + (PowerSeries.X : PowerSeries ℚ) ^ (2 * n + 1))) =
      PowerSeries.coeff (R := ℚ) j (∏ n ∈ Finset.range (k + 1), (1 + (PowerSeries.X : PowerSeries ℚ) ^ (2 * n + 1))) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => intro j _; rfl
    | succ M hM ih =>
      intro j hj
      rw [Finset.prod_range_succ]
      have htail : PowerSeries.coeff (R := ℚ) j
          ((∏ n ∈ Finset.range M, (1 + (PowerSeries.X : PowerSeries ℚ) ^ (2 * n + 1))) *
            (1 + (PowerSeries.X : PowerSeries ℚ) ^ (2 * M + 1))) =
          PowerSeries.coeff (R := ℚ) j
            (∏ n ∈ Finset.range M, (1 + (PowerSeries.X : PowerSeries ℚ) ^ (2 * n + 1))) := by
        refine coeff_mul_eq_of_unit_tail ?_ ?_ j hj
        · rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
          have hne : (0 : ℕ) ≠ 2 * M + 1 := by omega
          simp
        · intro i hi1 hik
          rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
          have hne0 : i ≠ 0 := by omega
          have hne : i ≠ 2 * M + 1 := by omega
          simp [hne0, hne]
      rw [htail, ih j hj]
  have hden : ∀ M, k + 1 ≤ M → ∀ j ≤ k,
      PowerSeries.coeff (R := ℚ) j (psDenInv M) = PowerSeries.coeff (R := ℚ) j (psDenInv (k + 1)) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => intro j _; rfl
    | succ M hM ih =>
      intro j hj
      dsimp only [psDenInv] at ih ⊢
      rw [Finset.prod_range_succ]
      have htail : PowerSeries.coeff (R := ℚ) j
          ((∏ n ∈ Finset.range M, altGeomPS (5 * (2 * n + 1))) * altGeomPS (5 * (2 * M + 1))) =
          PowerSeries.coeff (R := ℚ) j (∏ n ∈ Finset.range M, altGeomPS (5 * (2 * n + 1))) := by
        refine coeff_mul_eq_of_unit_tail ?_ ?_ j hj
        · simp [altGeomPS]
        · intro i hi1 hik
          dsimp only [altGeomPS]
          simp only [PowerSeries.coeff_mk]
          have hndvd : ¬ (5 * (2 * M + 1) ∣ i) := fun h => by
            have hle := Nat.le_of_dvd (by omega) h
            omega
          simp [hndvd]
      rw [htail, ih j hj]
  have hN' : k + 1 ≤ N := by omega
  have h1 := coeff_pow_congr (hnum N hN') 5
  have h2 := hden N hN'
  have heq := coeff_mul_congr h1 h2 k (le_refl k)
  dsimp only [a, psNum]
  rw [heq, ← psDen_inv_eq (k + 1)]
  rfl

private def IsDomPS (f g : PowerSeries ℚ) : Prop :=
  ∀ k : ℕ, |PowerSeries.coeff (R := ℚ) k f| ≤ PowerSeries.coeff (R := ℚ) k g

private lemma isDomPS_nonneg {f g : PowerSeries ℚ} (h : IsDomPS f g) (k : ℕ) :
    0 ≤ PowerSeries.coeff (R := ℚ) k g :=
  le_trans (abs_nonneg _) (h k)

private lemma isDomPS_one : IsDomPS 1 1 := by
  intro k
  rw [PowerSeries.coeff_one]
  split_ifs <;> norm_num

private lemma isDomPS_mul {f₁ g₁ f₂ g₂ : PowerSeries ℚ}
    (h1 : IsDomPS f₁ g₁) (h2 : IsDomPS f₂ g₂) :
    IsDomPS (f₁ * f₂) (g₁ * g₂) := by
  intro k
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  calc
    |∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, PowerSeries.coeff (R := ℚ) x.1 f₁ * PowerSeries.coeff (R := ℚ) x.2 f₂|
        ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, |PowerSeries.coeff (R := ℚ) x.1 f₁ * PowerSeries.coeff (R := ℚ) x.2 f₂| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, |PowerSeries.coeff (R := ℚ) x.1 f₁| * |PowerSeries.coeff (R := ℚ) x.2 f₂| := by
          refine Finset.sum_congr rfl fun x _ => abs_mul _ _
    _ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, PowerSeries.coeff (R := ℚ) x.1 g₁ * PowerSeries.coeff (R := ℚ) x.2 g₂ := by
          refine Finset.sum_le_sum fun x _ =>
            mul_le_mul (h1 x.1) (h2 x.2) (abs_nonneg _) (isDomPS_nonneg h1 x.1)

private lemma isDomPS_pow {f g : PowerSeries ℚ} (h : IsDomPS f g) (m : ℕ) :
    IsDomPS (f ^ m) (g ^ m) := by
  induction m with
  | zero => exact isDomPS_one
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact isDomPS_mul ih h

private lemma isDomPS_self_one_add (m : ℕ) :
    IsDomPS (1 + (PowerSeries.X : PowerSeries ℚ) ^ m) (1 + (PowerSeries.X : PowerSeries ℚ) ^ m) := by
  intro k
  rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
  split_ifs <;> norm_num

private lemma isDomPS_alt_pos (m : ℕ) :
    IsDomPS (altGeomPS m) (posGeomPS m) := by
  intro k
  dsimp only [altGeomPS, posGeomPS]
  simp only [PowerSeries.coeff_mk]
  split_ifs
  · rw [abs_pow, abs_neg, abs_one, one_pow]
  · norm_num

private lemma isDomPS_psTrunc (N : ℕ) :
    IsDomPS (psNum N * psDenInv N) (psMaj N) := by
  dsimp only [psMaj]
  refine isDomPS_mul ?_ ?_
  · dsimp only [psNum]
    refine isDomPS_pow ?_ 5
    induction N with
    | zero => simpa using isDomPS_one
    | succ N ih =>
      rw [Finset.prod_range_succ]
      exact isDomPS_mul ih (isDomPS_self_one_add _)
  · dsimp only [psDenInv]
    induction N with
    | zero => simpa using isDomPS_one
    | succ N ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      exact isDomPS_mul ih (isDomPS_alt_pos _)

private def HasAbsSumPS (f : PowerSeries ℚ) (r L : ℝ) : Prop :=
  Summable (fun k : ℕ => ‖((PowerSeries.coeff (R := ℚ) k f : ℚ) : ℝ) * r ^ k‖) ∧
    HasSum (fun k : ℕ => ((PowerSeries.coeff (R := ℚ) k f : ℚ) : ℝ) * r ^ k) L

private lemma hasAbsSumPS_one (r : ℝ) : HasAbsSumPS 1 r 1 := by
  constructor
  · refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
    simp only [Finset.mem_singleton] at hk
    simp [PowerSeries.coeff_one, hk]
  · have h : HasSum (fun k : ℕ => ((PowerSeries.coeff (R := ℚ) k (1 : PowerSeries ℚ) : ℚ) : ℝ) * r ^ k)
        (∑ k ∈ ({0} : Finset ℕ), ((PowerSeries.coeff (R := ℚ) k (1 : PowerSeries ℚ) : ℚ) : ℝ) * r ^ k) :=
      hasSum_sum_of_ne_finset_zero fun k hk => by
        simp only [Finset.mem_singleton] at hk
        simp [PowerSeries.coeff_one, hk]
    simpa [PowerSeries.coeff_one] using h

private lemma hasAbsSumPS_one_add_X_pow {m : ℕ} (hm : 1 ≤ m) (r : ℝ) :
    HasAbsSumPS (1 + (PowerSeries.X : PowerSeries ℚ) ^ m) r (1 + r ^ m) := by
  have hm0 : m ≠ 0 := by omega
  constructor
  · refine summable_of_ne_finset_zero (s := {0, m}) fun k hk => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
    simp [hk.1, hk.2]
  · have h : HasSum (fun k : ℕ =>
        ((PowerSeries.coeff (R := ℚ) k (1 + (PowerSeries.X : PowerSeries ℚ) ^ m) : ℚ) : ℝ) * r ^ k)
        (∑ k ∈ ({0, m} : Finset ℕ),
          ((PowerSeries.coeff (R := ℚ) k (1 + (PowerSeries.X : PowerSeries ℚ) ^ m) : ℚ) : ℝ) * r ^ k) :=
      hasSum_sum_of_ne_finset_zero fun k hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
        simp [hk.1, hk.2]
    rw [Finset.sum_pair hm0.symm, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow,
      map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow] at h
    simpa [hm0, hm0.symm] using h

private lemma hasAbsSumPS_mul {f g : PowerSeries ℚ} {r L₁ L₂ : ℝ}
    (hf : HasAbsSumPS f r L₁) (hg : HasAbsSumPS g r L₂) :
    HasAbsSumPS (f * g) r (L₁ * L₂) := by
  let F : ℕ → ℝ := fun k => ‖((PowerSeries.coeff (R := ℚ) k f : ℚ) : ℝ) * r ^ k‖
  let G : ℕ → ℝ := fun k => ‖((PowerSeries.coeff (R := ℚ) k g : ℚ) : ℝ) * r ^ k‖
  have hF : Summable fun k => ‖F k‖ := by
    simpa only [F, norm_norm] using hf.1
  have hG : Summable fun k => ‖G k‖ := by
    simpa only [G, norm_norm] using hg.1
  have hcauchy_norm :
      Summable fun k : ℕ =>
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, F x.1 * G x.2 :=
    summable_sum_mul_antidiagonal_of_summable_mul (f := F) (g := G)
      (summable_mul_of_summable_norm hF hG)
  have hnorm : Summable fun k : ℕ => ‖((PowerSeries.coeff (R := ℚ) k (f * g) : ℚ) : ℝ) * r ^ k‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hcauchy_norm
    rw [PowerSeries.coeff_mul, Rat.cast_sum, Finset.sum_mul]
    calc
      ‖∑ x ∈ Finset.HasAntidiagonal.antidiagonal k,
          (((PowerSeries.coeff (R := ℚ) x.1 f * PowerSeries.coeff (R := ℚ) x.2 g : ℚ) : ℝ) * r ^ k)‖
          ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k,
              ‖(((PowerSeries.coeff (R := ℚ) x.1 f * PowerSeries.coeff (R := ℚ) x.2 g : ℚ) : ℝ) * r ^ k)‖ :=
            norm_sum_le _ _
      _ = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, F x.1 * G x.2 := by
            refine Finset.sum_congr rfl fun x hx => ?_
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
            dsimp only [F, G]
            rw [Rat.cast_mul, ← hx, pow_add, ← norm_mul]
            congr 1
            ring
  have htsum_eq : (∑' k : ℕ, ((PowerSeries.coeff (R := ℚ) k (f * g) : ℚ) : ℝ) * r ^ k) = L₁ * L₂ := by
    rw [← hf.2.tsum_eq, ← hg.2.tsum_eq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf.1 hg.1]
    refine tsum_congr fun k => ?_
    rw [PowerSeries.coeff_mul, Rat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [Rat.cast_mul, ← hx, pow_add]
    ring
  exact ⟨hnorm, htsum_eq ▸ hnorm.of_norm.hasSum⟩

private lemma hasAbsSumPS_pow {f : PowerSeries ℚ} {r L : ℝ}
    (hf : HasAbsSumPS f r L) (m : ℕ) :
    HasAbsSumPS (f ^ m) r (L ^ m) := by
  induction m with
  | zero => simpa using hasAbsSumPS_one r
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact hasAbsSumPS_mul ih hf

private lemma hasAbsSumPS_altGeomPS {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasAbsSumPS (altGeomPS m) r (1 + r ^ m)⁻¹ := by
  have hrm0 : 0 ≤ r ^ m := pow_nonneg hr0 m
  have hrm1 : r ^ m < 1 := pow_lt_one₀ hr0 hr1 (by omega)
  have hinj : Function.Injective (fun j : ℕ => j * m) := fun a b hab => Nat.eq_of_mul_eq_mul_right (by omega) hab
  have hgeom : HasSum (fun j : ℕ => (-(r ^ m)) ^ j) (1 - (-(r ^ m)))⁻¹ :=
    hasSum_geometric_of_norm_lt_one (by rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg hrm0]; exact hrm1)
  have hgeom_abs : Summable (fun j : ℕ => (r ^ m) ^ j) :=
    summable_geometric_of_lt_one hrm0 hrm1
  have h1 : (1 - -(r ^ m))⁻¹ = (1 + r ^ m)⁻¹ := by ring_nf
  rw [h1] at hgeom
  constructor
  · have hcomp := (Function.Injective.summable_iff hinj (f := fun k : ℕ =>
        ‖((PowerSeries.coeff (R := ℚ) k (altGeomPS m) : ℚ) : ℝ) * r ^ k‖) ?_).mp ?_
    · exact hcomp
    · intro k hk
      dsimp only [altGeomPS]
      simp only [PowerSeries.coeff_mk]
      have hndvd : ¬ (m ∣ k) := by
        rintro ⟨j, rfl⟩
        exact hk ⟨j, mul_comm j m⟩
      simp [hndvd]
    · refine hgeom_abs.congr fun j => ?_
      dsimp only [Function.comp_apply, altGeomPS]
      simp only [PowerSeries.coeff_mk]
      have hdvd : m ∣ j * m := dvd_mul_left m j
      simp only [hdvd, ↓reduceIte, Nat.mul_div_cancel _ (by omega : 0 < m)]
      rw [Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Real.norm_eq_abs, abs_mul,
        abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (pow_nonneg hr0 _),
        ← pow_mul, mul_comm]
  · refine (Function.Injective.hasSum_iff hinj (f := fun k : ℕ =>
        ((PowerSeries.coeff (R := ℚ) k (altGeomPS m) : ℚ) : ℝ) * r ^ k) ?_).mp ?_
    · intro k hk
      dsimp only [altGeomPS]
      simp only [PowerSeries.coeff_mk]
      have hndvd : ¬ (m ∣ k) := by
        rintro ⟨j, rfl⟩
        exact hk ⟨j, mul_comm j m⟩
      simp [hndvd]
    · refine hgeom.congr_fun fun j => ?_
      dsimp only [Function.comp_apply, altGeomPS]
      simp only [PowerSeries.coeff_mk]
      have hdvd : m ∣ j * m := dvd_mul_left m j
      simp only [hdvd, ↓reduceIte, Nat.mul_div_cancel _ (by omega : 0 < m)]
      rw [Rat.cast_pow, Rat.cast_neg, Rat.cast_one, neg_pow, one_pow, mul_one, mul_comm j m,
        pow_mul, ← mul_pow, neg_one_mul]

private lemma hasAbsSumPS_posGeomPS {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasAbsSumPS (posGeomPS m) r (1 - r ^ m)⁻¹ := by
  have hrm0 : 0 ≤ r ^ m := pow_nonneg hr0 m
  have hrm1 : r ^ m < 1 := pow_lt_one₀ hr0 hr1 (by omega)
  have hinj : Function.Injective (fun j : ℕ => j * m) := fun a b hab => Nat.eq_of_mul_eq_mul_right (by omega) hab
  have hgeom : HasSum (fun j : ℕ => (r ^ m) ^ j) (1 - r ^ m)⁻¹ :=
    hasSum_geometric_of_lt_one hrm0 hrm1
  constructor
  · refine (Function.Injective.summable_iff hinj (f := fun k : ℕ =>
        ‖((PowerSeries.coeff (R := ℚ) k (posGeomPS m) : ℚ) : ℝ) * r ^ k‖) ?_).mp ?_
    · intro k hk
      dsimp only [posGeomPS]
      simp only [PowerSeries.coeff_mk]
      have hndvd : ¬ (m ∣ k) := by
        rintro ⟨j, rfl⟩
        exact hk ⟨j, mul_comm j m⟩
      simp [hndvd]
    · refine hgeom.summable.congr fun j => ?_
      dsimp only [Function.comp_apply, posGeomPS]
      simp only [PowerSeries.coeff_mk]
      have hdvd : m ∣ j * m := dvd_mul_left m j
      simp only [hdvd, ↓reduceIte]
      rw [Rat.cast_one, one_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 _), ← pow_mul,
        mul_comm m j]
  · refine (Function.Injective.hasSum_iff hinj (f := fun k : ℕ =>
        ((PowerSeries.coeff (R := ℚ) k (posGeomPS m) : ℚ) : ℝ) * r ^ k) ?_).mp ?_
    · intro k hk
      dsimp only [posGeomPS]
      simp only [PowerSeries.coeff_mk]
      have hndvd : ¬ (m ∣ k) := by
        rintro ⟨j, rfl⟩
        exact hk ⟨j, mul_comm j m⟩
      simp [hndvd]
    · refine hgeom.congr_fun fun j => ?_
      dsimp only [Function.comp_apply, posGeomPS]
      simp only [PowerSeries.coeff_mk]
      have hdvd : m ∣ j * m := dvd_mul_left m j
      simp only [hdvd, ↓reduceIte]
      rw [Rat.cast_one, one_mul, ← pow_mul, mul_comm m j]

private lemma hasAbsSumPS_psNum (N : ℕ) (r : ℝ) :
    HasAbsSumPS (psNum N) r (chiProd r N ^ 5) := by
  dsimp only [psNum]
  refine hasAbsSumPS_pow ?_ 5
  induction N with
  | zero => simpa [chiProd] using hasAbsSumPS_one r
  | succ N ih =>
    dsimp only [chiProd] at ih ⊢
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    exact hasAbsSumPS_mul ih (hasAbsSumPS_one_add_X_pow (by omega) r)

private lemma hasAbsSumPS_psTrunc (N : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasAbsSumPS (psNum N * psDenInv N) r (chiProd r N ^ 5 / chiProd (r ^ 5) N) := by
  rw [div_eq_mul_inv]
  refine hasAbsSumPS_mul (hasAbsSumPS_psNum N r) ?_
  dsimp only [psDenInv, chiProd]
  induction N with
  | zero => simpa using hasAbsSumPS_one r
  | succ N ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, mul_inv]
    have hpow : (r ^ 5) ^ (2 * N + 1) = r ^ (5 * (2 * N + 1)) := by rw [← pow_mul]
    rw [hpow]
    exact hasAbsSumPS_mul ih (hasAbsSumPS_altGeomPS (by omega) hr0 hr1)

private lemma hasAbsSumPS_psMaj (N : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasAbsSumPS (psMaj N) r
      (chiProd r N ^ 5 * ∏ n ∈ Finset.range N, (1 - r ^ (5 * (2 * n + 1)))⁻¹) := by
  dsimp only [psMaj]
  refine hasAbsSumPS_mul (hasAbsSumPS_psNum N r) ?_
  induction N with
  | zero => simpa using hasAbsSumPS_one r
  | succ N ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    exact hasAbsSumPS_mul ih (hasAbsSumPS_posGeomPS (by omega) hr0 hr1)

private lemma hasSum_a_mul_exp :
    HasSum (fun k : ℕ => ((a k : ℚ) : ℝ) * Real.exp (-((k : ℝ) * Real.pi)))
      (chiLim (Real.exp (-Real.pi)) ^ 5 / chiLim (Real.exp (-Real.pi) ^ 5)) := by
  set q : ℝ := Real.exp (-Real.pi)
  have hq0 : 0 < q := Real.exp_pos _
  have hq_lt_quarter : q < 1 / 4 := by
    dsimp only [q]
    have h1 : Real.exp (-Real.pi) ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by linarith [Real.pi_gt_three])
    have h2 : Real.exp (-3 : ℝ) = Real.exp (-1 : ℝ) ^ 3 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    have h3 : Real.exp (-1 : ℝ) ^ 3 < (1 / 2 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ exp_neg_one_lt_half (Real.exp_pos _).le (by norm_num)
    linarith
  have hq1 : q < 1 := by linarith
  set r : ℝ := 1 / 4
  have hr0 : 0 < r := by norm_num
  have hr1 : r < 1 := by norm_num
  have hr_half : r < 1 / 2 := by norm_num
  have hphi_pos : 0 < phiLim r := phiLim_pos hr0 hr_half
  set C : ℝ := chiLim r ^ 5 / phiLim r
  have hC_bound : ∀ N k : ℕ,
      |((PowerSeries.coeff (R := ℚ) k (psNum N * psDenInv N) : ℚ) : ℝ)| * r ^ k ≤ C := by
    intro N k
    have hdom := isDomPS_psTrunc N k
    have hdomR : |((PowerSeries.coeff (R := ℚ) k (psNum N * psDenInv N) : ℚ) : ℝ)| ≤
        ((PowerSeries.coeff (R := ℚ) k (psMaj N) : ℚ) : ℝ) := by
      exact_mod_cast hdom
    have hmaj := hasAbsSumPS_psMaj N hr0.le hr1
    have hterm_nn : ∀ j : ℕ, 0 ≤ ((PowerSeries.coeff (R := ℚ) j (psMaj N) : ℚ) : ℝ) * r ^ j := fun j => by
      have hj : (0 : ℝ) ≤ ((PowerSeries.coeff (R := ℚ) j (psMaj N) : ℚ) : ℝ) := by
        exact_mod_cast isDomPS_nonneg (isDomPS_psTrunc N) j
      exact mul_nonneg hj (pow_nonneg hr0.le j)
    have hle_tsum : ((PowerSeries.coeff (R := ℚ) k (psMaj N) : ℚ) : ℝ) * r ^ k ≤
        chiProd r N ^ 5 * ∏ n ∈ Finset.range N, (1 - r ^ (5 * (2 * n + 1)))⁻¹ := by
      rw [← hmaj.2.tsum_eq]
      exact hmaj.2.summable.le_tsum k fun j _ => hterm_nn j
    have hchi_le : chiProd r N ≤ chiLim r :=
      le_ciSup (chiProd_bddAbove hr0.le hr1) N
    have hchi5_le : chiProd r N ^ 5 ≤ chiLim r ^ 5 :=
      pow_le_pow_left₀ (le_trans zero_le_one (one_le_chiProd hr0.le N)) hchi_le 5
    have hden_ge : phiLim r ≤ ∏ n ∈ Finset.range N, (1 - r ^ (5 * (2 * n + 1))) := by
      have hphi_le : phiLim r ≤ phiProd r (5 * (2 * N + 1)) :=
        ciInf_le ⟨0, by rintro _ ⟨M, rfl⟩; exact phiProd_nonneg hr0.le hr1.le M⟩ _
      refine le_trans hphi_le ?_
      dsimp only [phiProd]
      have hsub : Finset.image (fun n => 5 * (2 * n + 1) - 1) (Finset.range N) ⊆
          Finset.range (5 * (2 * N + 1)) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
        simp only [Finset.mem_range] at hn ⊢
        omega
      have hinj : Set.InjOn (fun n : ℕ => 5 * (2 * n + 1) - 1) (Finset.range N) :=
        fun a _ b _ hab => by dsimp only at hab; omega
      have himg : ∏ x ∈ Finset.image (fun n => 5 * (2 * n + 1) - 1) (Finset.range N), (1 - r ^ (x + 1)) =
          ∏ n ∈ Finset.range N, (1 - r ^ (5 * (2 * n + 1))) := by
        rw [Finset.prod_image hinj]
        refine Finset.prod_congr rfl fun n _ => ?_
        have he : 5 * (2 * n + 1) - 1 + 1 = 5 * (2 * n + 1) := by omega
        rw [he]
      rw [← himg, ← Finset.prod_sdiff hsub]
      have hle1 : ∏ x ∈ Finset.range (5 * (2 * N + 1)) \
            Finset.image (fun n => 5 * (2 * n + 1) - 1) (Finset.range N), (1 - r ^ (x + 1)) ≤ 1 :=
        Finset.prod_le_one (fun x _ => by linarith [pow_le_one₀ hr0.le hr1.le (n := x + 1)])
          (fun x _ => by linarith [pow_nonneg hr0.le (x + 1)])
      have hnn : 0 ≤ ∏ x ∈ Finset.image (fun n => 5 * (2 * n + 1) - 1) (Finset.range N), (1 - r ^ (x + 1)) :=
        Finset.prod_nonneg fun x _ => by linarith [pow_le_one₀ hr0.le hr1.le (n := x + 1)]
      nlinarith
    have hinv_le : (∏ n ∈ Finset.range N, (1 - r ^ (5 * (2 * n + 1)))⁻¹) ≤ (phiLim r)⁻¹ := by
      rw [Finset.prod_inv_distrib]
      exact inv_anti₀ hphi_pos hden_ge
    have hchi_pos : 0 < chiLim r := chiLim_pos hr0.le hr1
    calc
      |((PowerSeries.coeff (R := ℚ) k (psNum N * psDenInv N) : ℚ) : ℝ)| * r ^ k
          ≤ ((PowerSeries.coeff (R := ℚ) k (psMaj N) : ℚ) : ℝ) * r ^ k :=
            mul_le_mul_of_nonneg_right hdomR (pow_nonneg hr0.le k)
      _ ≤ chiProd r N ^ 5 * ∏ n ∈ Finset.range N, (1 - r ^ (5 * (2 * n + 1)))⁻¹ := hle_tsum
      _ ≤ chiLim r ^ 5 * (phiLim r)⁻¹ :=
            mul_le_mul hchi5_le hinv_le (Finset.prod_nonneg fun n _ => by
              have hlt : r ^ (5 * (2 * n + 1)) < 1 := pow_lt_one₀ hr0.le hr1 (by omega)
              positivity) (by positivity)
      _ = C := by dsimp only [C]; rw [div_eq_mul_inv]
  have h4q_lt : 4 * q < 1 := by
    have hqr : q < 1 / 4 := hq_lt_quarter
    linarith
  have hbound_summable : Summable fun k : ℕ => C * (4 * q) ^ k :=
    (summable_geometric_of_lt_one (by positivity) h4q_lt).mul_left C
  have hpoint : ∀ k : ℕ,
      Filter.Tendsto (fun N : ℕ => ((PowerSeries.coeff (R := ℚ) k (psNum N * psDenInv N) : ℚ) : ℝ) * q ^ k)
        Filter.atTop (nhds (((a k : ℚ) : ℝ) * q ^ k)) := by
    intro k
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop k] with N hN
    rw [coeff_psTrunc_eq_a hN]
  have hdom_all : ∀ N k : ℕ,
      ‖((PowerSeries.coeff (R := ℚ) k (psNum N * psDenInv N) : ℚ) : ℝ) * q ^ k‖ ≤ C * (4 * q) ^ k := by
    intro N k
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hq0 k)]
    have hq_eq : q ^ k = r ^ k * (4 * q) ^ k := by
      rw [← mul_pow]
      congr 1
      dsimp only [r]
      ring
    rw [hq_eq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hC_bound N k) (pow_nonneg (by positivity) k)
  have ht_tsum := tendsto_tsum_of_dominated_convergence hbound_summable hpoint
    (Filter.Eventually.of_forall hdom_all)
  have ht_rhs : Filter.Tendsto (fun N : ℕ => chiProd q N ^ 5 / chiProd (q ^ 5) N) Filter.atTop
      (nhds (chiLim q ^ 5 / chiLim (q ^ 5))) := by
    have hq5_pos : 0 < q ^ 5 := pow_pos hq0 5
    have hq5_lt : q ^ 5 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num)
    exact ((tendsto_chiProd hq0.le hq1).pow 5).div (tendsto_chiProd hq5_pos.le hq5_lt)
      (chiLim_pos hq5_pos.le hq5_lt).ne'
  have htsum_eq_trunc : ∀ N : ℕ,
      (∑' k : ℕ, ((PowerSeries.coeff (R := ℚ) k (psNum N * psDenInv N) : ℚ) : ℝ) * q ^ k) =
        chiProd q N ^ 5 / chiProd (q ^ 5) N :=
    fun N => (hasAbsSumPS_psTrunc N hq0.le hq1).2.tsum_eq
  have hlim_eq : (∑' k : ℕ, ((a k : ℚ) : ℝ) * q ^ k) = chiLim q ^ 5 / chiLim (q ^ 5) := by
    have ht1 : Filter.Tendsto (fun N : ℕ => chiProd q N ^ 5 / chiProd (q ^ 5) N) Filter.atTop
        (nhds (∑' k : ℕ, ((a k : ℚ) : ℝ) * q ^ k)) := by
      simpa only [htsum_eq_trunc] using ht_tsum
    exact tendsto_nhds_unique ht1 ht_rhs
  have hs_a : Summable fun k : ℕ => ((a k : ℚ) : ℝ) * q ^ k := by
    refine Summable.of_norm_bounded hbound_summable fun k => ?_
    have h := hdom_all (k + 1) k
    rw [coeff_psTrunc_eq_a (Nat.lt_succ_self k)] at h
    exact h
  have hhas : HasSum (fun k : ℕ => ((a k : ℚ) : ℝ) * q ^ k) (chiLim q ^ 5 / chiLim (q ^ 5)) := by
    rw [← hlim_eq]
    exact hs_a.hasSum
  refine hhas.congr_fun fun k => ?_
  congr 1
  dsimp only [q]
  rw [← Real.exp_nat_mul]
  congr 1
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a134972.main := by
  simpa only [chi_ratio_eq] using hasSum_a_mul_exp
