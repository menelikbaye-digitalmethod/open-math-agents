import OMAStatements.S_mo_245544

/-!
Disproof. Enumerate `ℚ = {r 0, r 1, …}` and put `P n = ∏_{i<n} (den (r i) X - num (r i))^(2n)`,
an integer polynomial vanishing to order `2n` at `r 0, …, r (n-1)`. With positive rationals
`c n` that are very small at the real place and at every prime `p ≤ n`, the series
`g = ∑ c n P n` and all its termwise derivatives converge locally uniformly in every completion.
At a rational `q`, only finitely many terms of each derivative are nonzero, so all derivatives
take the same rational values in `ℝ` and in every `ℚ_p`. All terms are nonnegative on `ℚ`, so
`g ≥ c n P n` there for every `n`; hence `g` grows faster than any rational function.
-/

namespace OMA.S_mo_245544.Proof

open Polynomial Filter Topology Finset
open scoped ContDiff

section Analysis

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

lemma norm_natCast_le' (n : ℕ) : ‖(n : 𝕜)‖ ≤ n := by
  simpa using Nat.norm_cast_le (α := 𝕜) n

lemma norm_intCast_le' (z : ℤ) : ‖(z : 𝕜)‖ ≤ (z.natAbs : ℝ) := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · simpa using norm_natCast_le' (𝕜 := 𝕜) n
  · simpa using norm_natCast_le' (𝕜 := 𝕜) n

/-- Coefficient size of a polynomial weighted by powers of `R`. -/
noncomputable def wsize (Q : 𝕜[X]) (R : ℝ) : ℝ := Q.sum fun k a => ‖a‖ * R ^ k

lemma wsize_nonneg (Q : 𝕜[X]) {R : ℝ} (hR : 0 ≤ R) : 0 ≤ wsize Q R :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hR _)

lemma wsize_eq_range (Q : 𝕜[X]) (R : ℝ) {N : ℕ} (hN : Q.natDegree < N) :
    wsize Q R = ∑ k ∈ range N, ‖Q.coeff k‖ * R ^ k :=
  sum_over_range' _ (by simp) N hN

lemma norm_eval_le (Q : 𝕜[X]) (x : 𝕜) : ‖Q.eval x‖ ≤ wsize Q ‖x‖ := by
  rw [eval_eq_sum]
  unfold wsize Polynomial.sum
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, norm_pow]

lemma mono_rem (x h : 𝕜) (hh : ‖h‖ ≤ 1) (k : ℕ) :
    ‖(x + h) ^ k - x ^ k - h * ((k : 𝕜) * x ^ (k - 1))‖ ≤
      ‖h‖ ^ 2 * ((k : ℝ) ^ 2 * (1 + ‖x‖) ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have key : (x + h) ^ (k + 1) - x ^ (k + 1) - h * (((k + 1 : ℕ) : 𝕜) * x ^ (k + 1 - 1)) =
        (x + h) * ((x + h) ^ k - x ^ k - h * ((k : 𝕜) * x ^ (k - 1))) +
          (k : 𝕜) * h ^ 2 * x ^ (k - 1) := by
      rcases k with _ | k
      · simp
      · simp only [Nat.add_sub_cancel]
        push_cast
        ring
    rw [key]
    set a := 1 + ‖x‖ with ha_def
    have ha : 1 ≤ a := by simp [a]
    have hxh : ‖x + h‖ ≤ a := (norm_add_le _ _).trans (by simp only [a]; linarith)
    have hxk : ‖x‖ ^ (k - 1) ≤ a ^ (k + 1) :=
      (pow_le_pow_left₀ (norm_nonneg _) (by simp [a]) _).trans
        (pow_le_pow_right₀ ha (by omega))
    have hk := norm_natCast_le' (𝕜 := 𝕜) k
    have hH : 0 ≤ ‖h‖ ^ 2 := by positivity
    have hA : 0 ≤ a ^ k := by positivity
    calc _ ≤ ‖x + h‖ * ‖(x + h) ^ k - x ^ k - h * ((k : 𝕜) * x ^ (k - 1))‖ +
            ‖(k : 𝕜)‖ * ‖h‖ ^ 2 * ‖x‖ ^ (k - 1) := by
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
      _ ≤ a * (‖h‖ ^ 2 * ((k : ℝ) ^ 2 * a ^ k)) + k * ‖h‖ ^ 2 * a ^ (k + 1) := by
          gcongr
      _ ≤ ‖h‖ ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2 * a ^ (k + 1)) := by
          have e : ‖h‖ ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2 * a ^ (k + 1)) -
              (a * (‖h‖ ^ 2 * ((k : ℝ) ^ 2 * a ^ k)) + k * ‖h‖ ^ 2 * a ^ (k + 1)) =
              ‖h‖ ^ 2 * a ^ k * a * (k + 1) := by push_cast; ring
          have : 0 ≤ ‖h‖ ^ 2 * a ^ k * a * (k + 1) := by positivity
          linarith

lemma sq_le_four_pow (k : ℕ) : k ^ 2 ≤ 4 ^ k := by
  calc k ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 2
    _ = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

lemma poly_rem (Q : 𝕜[X]) (x h : 𝕜) (hh : ‖h‖ ≤ 1) :
    ‖Q.eval (x + h) - Q.eval x - h * (derivative Q).eval x‖ ≤
      ‖h‖ ^ 2 * wsize Q (4 * (1 + ‖x‖)) := by
  have e : Q.eval (x + h) - Q.eval x - h * (derivative Q).eval x =
      Q.sum fun k a => a * ((x + h) ^ k - x ^ k - h * ((k : 𝕜) * x ^ (k - 1))) := by
    rw [eval_eq_sum, eval_eq_sum, derivative_eval]
    simp only [Polynomial.sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  unfold wsize Polynomial.sum
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul]
  have h2 : (k : ℝ) ^ 2 * (1 + ‖x‖) ^ k ≤ (4 * (1 + ‖x‖)) ^ k := by
    rw [mul_pow]
    gcongr
    exact_mod_cast sq_le_four_pow k
  calc ‖Q.coeff k‖ * ‖(x + h) ^ k - x ^ k - h * ((k : 𝕜) * x ^ (k - 1))‖
      ≤ ‖Q.coeff k‖ * (‖h‖ ^ 2 * (4 * (1 + ‖x‖)) ^ k) := by
        gcongr
        exact (mono_rem x h hh k).trans (by gcongr)
    _ = ‖h‖ ^ 2 * (‖Q.coeff k‖ * (4 * (1 + ‖x‖)) ^ k) := by ring

variable [CompleteSpace 𝕜]

/-- The termwise `m`-th derivative of `∑ Q n`. -/
noncomputable def ser (Q : ℕ → 𝕜[X]) (m : ℕ) (x : 𝕜) : 𝕜 :=
  ∑' n, (derivative^[m] (Q n)).eval x

lemma summable_eval (Q : ℕ → 𝕜[X]) (hQ : ∀ R, 0 ≤ R → Summable fun n => wsize (Q n) R)
    (y : 𝕜) : Summable fun n => (Q n).eval y :=
  Summable.of_norm_bounded (hQ ‖y‖ (norm_nonneg _)) fun _ => norm_eval_le _ _

lemma hasDerivAt_ser (Q : ℕ → 𝕜[X])
    (hQ : ∀ m (R : ℝ), 0 ≤ R → Summable fun n => wsize (derivative^[m] (Q n)) R)
    (m : ℕ) (x : 𝕜) : HasDerivAt (ser Q m) (ser Q (m + 1) x) x := by
  have hg' : ∀ n, derivative^[m + 1] (Q n) = derivative (derivative^[m] (Q n)) :=
    fun n => Function.iterate_succ_apply' _ _ _
  have S0 := summable_eval (fun n => derivative^[m] (Q n)) (hQ m)
  have S1 := summable_eval (fun n => derivative^[m + 1] (Q n)) (hQ (m + 1))
  simp only [hg'] at S1
  have hC := (hQ m (4 * (1 + ‖x‖)) (by positivity)).hasSum
  rw [hasDerivAt_iff_isLittleO]
  refine Asymptotics.IsBigO.trans_isLittleO ?_ (Asymptotics.isLittleO_pow_sub_sub x one_lt_two)
  refine Asymptotics.IsBigO.of_bound (∑' n, wsize (derivative^[m] (Q n)) (4 * (1 + ‖x‖))) ?_
  filter_upwards [Metric.closedBall_mem_nhds x one_pos] with y hy
  have hy' : ‖y - x‖ ≤ 1 := by simpa [dist_eq_norm] using hy
  have e : ser Q m y - ser Q m x - (y - x) • ser Q (m + 1) x =
      ∑' n, ((derivative^[m] (Q n)).eval (x + (y - x)) - (derivative^[m] (Q n)).eval x -
        (y - x) * (derivative (derivative^[m] (Q n))).eval x) := by
    simp only [ser, smul_eq_mul, hg', add_sub_cancel]
    rw [← (S0 y).tsum_sub (S0 x), ← tsum_mul_left,
      ← ((S0 y).sub (S0 x)).tsum_sub ((S1 x).mul_left _)]
  rw [e, norm_pow, norm_norm, mul_comm (∑' n, _)]
  exact tsum_of_norm_bounded (hC.mul_left (‖y - x‖ ^ 2)) fun n => poly_rem _ _ _ hy'

lemma iteratedDeriv_ser (Q : ℕ → 𝕜[X])
    (hQ : ∀ m (R : ℝ), 0 ≤ R → Summable fun n => wsize (derivative^[m] (Q n)) R) (m : ℕ) :
    iteratedDeriv m (ser Q 0) = ser Q m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    exact (hasDerivAt_ser Q hQ m x).deriv

lemma contDiff_ser (Q : ℕ → 𝕜[X])
    (hQ : ∀ m (R : ℝ), 0 ≤ R → Summable fun n => wsize (derivative^[m] (Q n)) R) :
    ContDiff 𝕜 ∞ (ser Q 0) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro m _
  rw [iteratedDeriv_ser Q hQ m]
  exact fun x => (hasDerivAt_ser Q hQ m x).differentiableAt

end Analysis

/-! ### The construction -/

/-- An enumeration of `ℚ`. -/
noncomputable def r (i : ℕ) : ℚ := (Denumerable.eqv ℚ).symm i

/-- The index of `q` in the enumeration. -/
noncomputable def idx (q : ℚ) : ℕ := Denumerable.eqv ℚ q

noncomputable def lin (i : ℕ) : ℤ[X] := C ((r i).den : ℤ) * X - C (r i).num

noncomputable def P (n : ℕ) : ℤ[X] := ∏ i ∈ range n, lin i ^ (2 * n)

noncomputable def d (n : ℕ) : ℕ := (P n).natDegree

noncomputable def L (n : ℕ) : ℕ :=
  ∑ m ∈ range (n + 1), ∑ k ∈ range (d n + 1), ((derivative^[m] (P n)).coeff k).natAbs

noncomputable def G (n : ℕ) : ℕ := 2 ^ n * L n * (n + 1) ^ d n + 1

noncomputable def A (n : ℕ) : ℕ := n.factorial ^ G n

noncomputable def c (n : ℕ) : ℚ := (A n : ℚ) / ((G n * A n + 1 : ℕ) : ℚ)

/-- The `m`-th derivative of the series at a rational point, as a finite rational sum. -/
noncomputable def D (m : ℕ) (q : ℚ) : ℚ :=
  ∑ n ∈ range (idx q + m + 1), c n * aeval q (derivative^[m] (P n))

noncomputable def f : ℚ → ℚ := D 0

/-- The series terms over a field `𝕜`. -/
noncomputable def Qf (𝕜 : Type) [Field 𝕜] (n : ℕ) : 𝕜[X] :=
  C ((c n : ℚ) : 𝕜) * (P n).map (Int.castRingHom 𝕜)

lemma c_nonneg (n : ℕ) : 0 ≤ c n := by unfold c; positivity

lemma c_pos (n : ℕ) : 0 < c n := by
  unfold c A
  have := Nat.factorial_pos n
  positivity

lemma iterate_Qf (𝕜 : Type) [Field 𝕜] (n m : ℕ) :
    derivative^[m] (Qf 𝕜 n) =
      C ((c n : ℚ) : 𝕜) * (derivative^[m] (P n)).map (Int.castRingHom 𝕜) := by
  rw [Qf, iterate_derivative_C_mul, iterate_derivative_map]

lemma wsize_Qf_le {𝕜 : Type} [NontriviallyNormedField 𝕜] (n m : ℕ) (hm : m ≤ n) {R : ℝ}
    (hR0 : 0 ≤ R) (hR : R ≤ n + 1) :
    wsize (derivative^[m] (Qf 𝕜 n)) R ≤ ‖((c n : ℚ) : 𝕜)‖ * (L n * (n + 1 : ℝ) ^ d n) := by
  rw [iterate_Qf]
  have hdeg : (C ((c n : ℚ) : 𝕜) * (derivative^[m] (P n)).map (Int.castRingHom 𝕜)).natDegree <
      d n + 1 := by
    refine Nat.lt_succ_of_le ((natDegree_C_mul_le _ _).trans ((natDegree_map_le).trans ?_))
    exact (natDegree_iterate_derivative _ _).trans (Nat.sub_le _ _)
  rw [wsize_eq_range _ _ hdeg]
  have hL : (∑ k ∈ range (d n + 1), (((derivative^[m] (P n)).coeff k).natAbs : ℝ)) ≤ L n := by
    have := Finset.single_le_sum (f := fun m => ∑ k ∈ range (d n + 1),
      ((derivative^[m] (P n)).coeff k).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
    unfold L
    exact_mod_cast this
  calc ∑ k ∈ range (d n + 1),
        ‖(C ((c n : ℚ) : 𝕜) * (derivative^[m] (P n)).map (Int.castRingHom 𝕜)).coeff k‖ * R ^ k
      ≤ ∑ k ∈ range (d n + 1), ‖((c n : ℚ) : 𝕜)‖ *
          ((((derivative^[m] (P n)).coeff k).natAbs : ℝ) * (n + 1 : ℝ) ^ d n) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [coeff_C_mul, coeff_map, norm_mul, mul_assoc]
        gcongr
        · exact norm_intCast_le' _
        · calc R ^ k ≤ (n + 1 : ℝ) ^ k := pow_le_pow_left₀ hR0 hR k
            _ ≤ (n + 1 : ℝ) ^ d n :=
              pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    _ = ‖((c n : ℚ) : 𝕜)‖ * ((∑ k ∈ range (d n + 1),
          (((derivative^[m] (P n)).coeff k).natAbs : ℝ)) * (n + 1 : ℝ) ^ d n) := by
        rw [Finset.sum_mul, Finset.mul_sum]
    _ ≤ _ := by gcongr

lemma summable_Qf {𝕜 : Type} [NontriviallyNormedField 𝕜]
    (hc : ∀ᶠ n in atTop, ‖((c n : ℚ) : 𝕜)‖ ≤ 1 / G n) (m : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    Summable fun n => wsize (derivative^[m] (Qf 𝕜 n)) R := by
  refine Summable.of_norm_bounded_eventually (g := fun n : ℕ => (1 / 2 : ℝ) ^ n)
    summable_geometric_two ?_
  rw [Nat.cofinite_eq_atTop]
  obtain ⟨N, hN⟩ := exists_nat_ge R
  filter_upwards [hc, eventually_ge_atTop m, eventually_ge_atTop N] with n hcn hm hn
  rw [Real.norm_of_nonneg (wsize_nonneg _ hR)]
  have hRn : R ≤ n + 1 := by
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  refine (wsize_Qf_le n m hm hR hRn).trans ?_
  set X : ℝ := L n * (n + 1 : ℝ) ^ d n
  have hX : 0 ≤ X := by positivity
  have hG : (G n : ℝ) = 2 ^ n * X + 1 := by simp [G, X, mul_assoc]
  calc ‖((c n : ℚ) : 𝕜)‖ * X ≤ 1 / G n * X := by gcongr
    _ ≤ (1 / 2) ^ n := by
      rw [hG, one_div_pow, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith

lemma Qf_eval_rat (𝕜 : Type) [Field 𝕜] [CharZero 𝕜] (n m : ℕ) (q : ℚ) :
    (derivative^[m] (Qf 𝕜 n)).eval (q : 𝕜) =
      ((c n * aeval q (derivative^[m] (P n)) : ℚ) : 𝕜) := by
  rw [iterate_Qf, eval_mul, eval_C, eval_map, Rat.cast_mul, aeval_def]
  congr 1
  rw [← Rat.coe_castHom, hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _

lemma r_encode (q : ℚ) : r (idx q) = q := (Denumerable.eqv ℚ).symm_apply_apply q

lemma aeval_P_eq_zero (q : ℚ) (n m : ℕ) (hn : idx q < n) (hm : m < 2 * n) :
    aeval q (derivative^[m] (P n)) = 0 := by
  have hdvd : lin (idx q) ^ (2 * n) ∣ P n :=
    Finset.dvd_prod_of_mem (fun i => lin i ^ (2 * n)) (Finset.mem_range.2 hn)
  obtain ⟨t, ht⟩ := pow_sub_dvd_iterate_derivative_of_pow_dvd m hdvd
  have hlin : aeval q (lin (idx q)) = 0 := by
    simp only [lin, r_encode, map_sub, map_mul, aeval_X, eq_intCast,
      map_natCast, map_intCast]
    rw [mul_comm, Rat.mul_den_eq_num, sub_self]
  rw [ht, map_mul, map_pow, hlin, zero_pow (by omega), zero_mul]

lemma ser_rat (𝕜 : Type) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]
    (m : ℕ) (q : ℚ) : ser (Qf 𝕜) m (q : 𝕜) = ((D m q : ℚ) : 𝕜) := by
  unfold ser D
  simp only [Qf_eval_rat]
  rw [tsum_eq_sum (s := range (idx q + m + 1)), Rat.cast_sum]
  intro n hn
  rw [Finset.mem_range, not_lt] at hn
  rw [aeval_P_eq_zero q n m (by omega) (by omega), mul_zero, Rat.cast_zero]

lemma smoothExtension (𝕜 : Type) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]
    (hc : ∀ᶠ n in atTop, ‖((c n : ℚ) : 𝕜)‖ ≤ 1 / G n) : SmoothExtension 𝕜 D := by
  have hQ := summable_Qf hc
  refine ⟨ser (Qf 𝕜) 0, contDiff_ser _ hQ, fun n q => ?_⟩
  rw [iteratedDeriv_ser _ hQ, ser_rat]

lemma G_pos (n : ℕ) : 0 < G n := Nat.succ_pos _

lemma c_le_real (n : ℕ) : ‖((c n : ℚ) : ℝ)‖ ≤ 1 / G n := by
  rw [Real.norm_of_nonneg (by exact_mod_cast c_nonneg n)]
  unfold c
  push_cast
  have hG : (0 : ℝ) < G n := by exact_mod_cast G_pos n
  have hA : (0 : ℝ) ≤ A n := by positivity
  rw [div_le_div_iff₀ (by positivity) hG]
  nlinarith

lemma c_le_padic (p : ℕ) [hp : Fact p.Prime] (n : ℕ) (hn : p ≤ n) :
    ‖((c n : ℚ) : ℚ_[p])‖ ≤ 1 / G n := by
  have hpdvd : p ∣ n.factorial := Nat.dvd_factorial hp.out.pos hn
  have hpA : p ∣ A n := dvd_pow hpdvd (G_pos n).ne'
  have hB : ‖((G n * A n + 1 : ℕ) : ℚ_[p])‖ = 1 := by
    rw [Padic.norm_natCast_eq_one_iff, hp.out.coprime_iff_not_dvd]
    intro h
    have := (Nat.dvd_add_right (dvd_mul_of_dvd_right hpA _)).1 h
    exact hp.out.one_lt.ne' (Nat.dvd_one.1 this)
  have hfac : ‖((n.factorial : ℕ) : ℚ_[p])‖ ≤ 1 / 2 := by
    obtain ⟨k, hk⟩ := hpdvd
    rw [hk, Nat.cast_mul, norm_mul, Padic.norm_p]
    have hk1 : ‖((k : ℕ) : ℚ_[p])‖ ≤ 1 := by
      simpa using Padic.norm_int_le_one (p := p) (k : ℤ)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
    calc (p : ℝ)⁻¹ * ‖((k : ℕ) : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ * 1 := by gcongr
      _ ≤ 1 / 2 := by rw [mul_one, one_div]; gcongr
  have hAle : ‖((A n : ℕ) : ℚ_[p])‖ ≤ (1 / 2) ^ G n := by
    unfold A
    rw [Nat.cast_pow, norm_pow]
    gcongr
  unfold c
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, norm_div, hB, div_one]
  refine hAle.trans ?_
  have hlt : (G n : ℝ) < 2 ^ G n := by exact_mod_cast Nat.lt_two_pow_self
  rw [one_div_pow, one_div_le_one_div (by positivity) (by exact_mod_cast G_pos n)]
  exact hlt.le

lemma adelicSmooth_f : AdelicSmooth f := by
  refine ⟨D, rfl, smoothExtension ℝ (Eventually.of_forall c_le_real), fun p hp => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  exact smoothExtension ℚ_[p] ((eventually_ge_atTop p).mono fun n hn => c_le_padic p n hn)

/-! ### `f` is not a rational function -/

lemma aeval_P_nonneg (q : ℚ) (n : ℕ) : 0 ≤ aeval q (P n) := by
  unfold P
  rw [map_prod]
  refine Finset.prod_nonneg fun i _ => ?_
  rw [map_pow, pow_mul]
  positivity

lemma f_ge (q : ℚ) (j : ℕ) : c j * aeval q (P j) ≤ f q := by
  have hterm : ∀ n, 0 ≤ c n * aeval q (P n) := fun n => mul_nonneg (c_nonneg n) (aeval_P_nonneg q n)
  unfold f D
  simp only [Function.iterate_zero, id]
  by_cases hj : j < idx q + 0 + 1
  · exact Finset.single_le_sum (f := fun n => c n * aeval q (P n)) (fun n _ => hterm n)
      (Finset.mem_range.2 hj)
  · have h0 := aeval_P_eq_zero q j 0 (by omega) (by omega)
    simp only [Function.iterate_zero, id] at h0
    rw [h0, mul_zero]
    exact Finset.sum_nonneg fun n _ => hterm n

/-- `P j` over `ℚ`. -/
noncomputable def Pq (j : ℕ) : ℚ[X] := (P j).map (algebraMap ℤ ℚ)

lemma eval_Pq (j : ℕ) (q : ℚ) : (Pq j).eval q = aeval q (P j) := by
  rw [Pq, eval_map, aeval_def]

lemma natDegree_Pq (j : ℕ) : (Pq j).natDegree = j * (2 * j) := by
  have hlin : ∀ i, ((lin i).map (algebraMap ℤ ℚ)).natDegree = 1 := by
    intro i
    simp only [lin, Polynomial.map_sub, Polynomial.map_mul, map_C, map_X]
    rw [natDegree_sub_C, natDegree_C_mul_X]
    simp
  have hne : ∀ i, (lin i).map (algebraMap ℤ ℚ) ≠ 0 := fun i h => by
    have := hlin i
    rw [h, natDegree_zero] at this
    exact zero_ne_one this
  rw [Pq, P, Polynomial.map_prod]
  simp_rw [Polynomial.map_pow]
  rw [natDegree_prod _ _ fun i _ => pow_ne_zero _ (hne i)]
  simp_rw [natDegree_pow, hlin]
  simp

theorem disproof_aux : ¬ (∀ f : ℚ → ℚ, AdelicSmooth f →
    ∃ P Q : Polynomial ℚ, Q ≠ 0 ∧ {x : ℚ | f x * Q.eval x ≠ P.eval x}.Finite) := by
  intro hmain
  obtain ⟨Pp, Qq, hQ, hfin⟩ := hmain f adelicSmooth_f
  set j := Pp.natDegree + 1
  have hPq0 : Pq j ≠ 0 := by
    intro h
    have := natDegree_Pq j
    rw [h, natDegree_zero] at this
    have : 0 < j * (2 * j) := by positivity
    omega
  set T := Qq * Pq j
  have hT : T ≠ 0 := mul_ne_zero hQ hPq0
  have hdeg : Pp.degree < T.degree := by
    refine lt_of_le_of_lt degree_le_natDegree ?_
    rw [degree_eq_natDegree hT, natDegree_mul hQ hPq0, natDegree_Pq]
    have : j ≤ j * (2 * j) := Nat.le_mul_of_pos_right _ (by positivity)
    exact_mod_cast (show Pp.natDegree < Qq.natDegree + j * (2 * j) by omega)
  have hlim := Polynomial.div_tendsto_atTop_zero_of_degree_lt Pp T hdeg
  have hcj := c_pos j
  have h1 := hlim.eventually (Ioo_mem_nhds (neg_lt_zero.2 hcj) hcj)
  have hS : ({x : ℚ | f x * Qq.eval x ≠ Pp.eval x} ∪ {x | T.IsRoot x}).Finite :=
    hfin.union (Polynomial.finite_setOfPred_isRoot hT)
  obtain ⟨b, hb⟩ := hS.bddAbove
  obtain ⟨x, ⟨_, hx2⟩, hx⟩ := (h1.and (eventually_gt_atTop b)).exists
  have hxS : x ∉ ({x : ℚ | f x * Qq.eval x ≠ Pp.eval x} ∪ {x | T.IsRoot x}) :=
    fun h => absurd (hb h) (not_le.2 hx)
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, IsRoot.def] at hxS
  obtain ⟨hfx, hTx⟩ := hxS
  have hTx' : Qq.eval x * (Pq j).eval x ≠ 0 := by rwa [eval_mul] at hTx
  have hQx : Qq.eval x ≠ 0 := left_ne_zero_of_mul hTx'
  have hPx : (Pq j).eval x ≠ 0 := right_ne_zero_of_mul hTx'
  have hPpos : 0 < (Pq j).eval x :=
    lt_of_le_of_ne (by rw [eval_Pq]; exact aeval_P_nonneg x j) (Ne.symm hPx)
  have hratio : Pp.eval x / T.eval x = f x / (Pq j).eval x := by
    rw [← hfx, eval_mul]
    field_simp
  rw [hratio] at hx2
  have hge := f_ge x j
  rw [← eval_Pq] at hge
  rw [div_lt_iff₀ hPpos] at hx2
  linarith

theorem disproof : ¬ (type_of% @OMA.S_mo_245544.main) := disproof_aux

end OMA.S_mo_245544.Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_245544.main) := OMA.S_mo_245544.Proof.disproof
