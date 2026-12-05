import OMAReductions.R_BatemanHornConjecture_bateman_horn_conjecture_R1

-- Step BatemanHornConjecture.bateman_horn_conjecture.R1.H2: hypothesis H2 of reduction BatemanHornConjecture.bateman_horn_conjecture.R1
-- Credit: @StefanSpengler
-- H2 := ∀ f : ℤ[X], BunyakovskyCondition f → 2 ≤ f.natDegree →     ∃ c : ℝ, Tendsto (fun N : ℕ => ∑ p ∈ Nat.primesBelow N, ((OmegaP {f} p : ℝ) - 1) / p)       atTop (𝓝 c)

/-!
# Landau's convergence theorem for the root counts of an irreducible polynomial

For an irreducible `f` of degree at least two, `∑ (ω_f(p) - 1) / p` over the primes in
increasing order converges. The usual proof goes through the prime ideal theorem. This file uses
a weaker input: only the behaviour of the Dirichlet series `∑ (ω_f(p) - 1) / p ^ s` as the real
number `s` decreases to `1`, which follows from the simple pole of the Dedekind zeta function at
`1` (the class number formula, which Mathlib has). No zero-free region, no continuation past
`1`, no Chebotarev. Three parts and a short gluing.

* Chebyshev and Mertens (`P1.BH.primeLogSum_le`): the sum of `log p / p` over the primes in
  `(x, y]` is at most `4 * (log (y / x) + 1)`, from `θ(x) ≤ log 4 * x` on doubling blocks.
* A Tauberian theorem for prime series (`P2.BH.tauber`): if `c` is bounded on the primes and
  `∑ c(p) / p ^ s` tends to `L` as `s` decreases to `1`, then `∑ c(p) / p` over the primes in
  increasing order converges to `L`. Karamata's method: the Abel limit gives the limit of every
  monomial test sum in `u = p ^ (-1 / log x)`; the cutoff at `x` is a ramp across a small window
  around `1 / e` plus `v (1 - v) k(v)` with `k` continuous, approximated by Weierstrass; the
  errors are controlled by the interval bound.
* The Abel limit (`BH.abel_limit`): with `K = ℚ[x]/(f)`, for all large `p` the number of roots
  of `f` modulo `p` is the number `a_K(p)` of ideals of norm `p` (Kummer-Dedekind, after
  passing to the integral generator `a * r`), and both `∑ a_K(p) / p ^ s` and `∑ 1 / p ^ s` are
  `log (1 / (s - 1))` plus a function with a limit at `1`: the first by the Euler product of
  the Dedekind zeta function for real `s > 1` (the ideal counting function is multiplicative on
  coprime arguments and at most `(e + 1) ^ [K : ℚ]` at `p ^ e`, so Mathlib's Euler product for
  multiplicative functions applies) and the class number formula, the second by the Euler
  product of the zeta series.
-/

section chebyshev

namespace P1

open Finset

namespace BH

/-- One doubling block: the primes in `(z, 2z]`. -/
lemma block_le (z : ℝ) (hz : 0 < z) :
    ∑ p ∈ (Ioc ⌊z⌋₊ ⌊2 * z⌋₊).filter Nat.Prime, Real.log p / p ≤ 2 * Real.log 4 := by
  have h1 : ∀ p ∈ (Ioc ⌊z⌋₊ ⌊2 * z⌋₊).filter Nat.Prime, Real.log p / p ≤ Real.log p / z := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hzp : z < p := Nat.lt_of_floor_lt hp.1.1
    exact div_le_div_of_nonneg_left (Real.log_natCast_nonneg p) hz hzp.le
  have h2 : ∑ p ∈ (Ioc ⌊z⌋₊ ⌊2 * z⌋₊).filter Nat.Prime, Real.log p ≤ Chebyshev.theta (2 * z) := by
    rw [Chebyshev.theta]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
      exact ⟨⟨Nat.zero_le _ |>.trans_lt hp.1.1, hp.1.2⟩, hp.2⟩
    · intro p _ _
      exact Real.log_natCast_nonneg p
  have h3 : Chebyshev.theta (2 * z) ≤ Real.log 4 * (2 * z) :=
    Chebyshev.theta_le_log4_mul_x (by positivity)
  calc ∑ p ∈ (Ioc ⌊z⌋₊ ⌊2 * z⌋₊).filter Nat.Prime, Real.log p / p
      ≤ ∑ p ∈ (Ioc ⌊z⌋₊ ⌊2 * z⌋₊).filter Nat.Prime, Real.log p / z := Finset.sum_le_sum h1
    _ = (∑ p ∈ (Ioc ⌊z⌋₊ ⌊2 * z⌋₊).filter Nat.Prime, Real.log p) / z := by
        rw [Finset.sum_div]
    _ ≤ (Real.log 4 * (2 * z)) / z := by
        apply div_le_div_of_nonneg_right (h2.trans h3) hz.le
    _ = 2 * Real.log 4 := by
        field_simp

/-- `n` doubling blocks: the primes in `(z, 2 ^ n * z]`. -/
lemma blocks_le (z : ℝ) (hz : 0 < z) (n : ℕ) :
    ∑ p ∈ (Ioc ⌊z⌋₊ ⌊2 ^ n * z⌋₊).filter Nat.Prime, Real.log p / p
      ≤ n * (2 * Real.log 4) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have h1 : ⌊z⌋₊ ≤ ⌊2 ^ n * z⌋₊ := Nat.floor_le_floor (by nlinarith)
    have h2 : ⌊2 ^ n * z⌋₊ ≤ ⌊2 ^ (n + 1) * z⌋₊ := Nat.floor_le_floor (by
      rw [pow_succ]; nlinarith)
    have hb := block_le (2 ^ n * z) (by positivity)
    have e : (2 : ℝ) ^ (n + 1) * z = 2 * (2 ^ n * z) := by ring
    rw [Finset.sum_filter] at ih hb ⊢
    rw [← Finset.sum_Ioc_consecutive _ h1 h2, e]
    push_cast
    linarith

/-- The interval bound with the constant `4`. -/
theorem primeLogSum_le : ∃ C : ℝ, ∀ x y : ℝ, 1 ≤ x → x ≤ y →
    ∑ p ∈ (Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime, Real.log p / p ≤ C * (Real.log (y / x) + 1) := by
  refine ⟨4, fun x y hx hxy => ?_⟩
  have hx0 : 0 < x := by linarith
  have hr : 1 ≤ y / x := by rw [le_div_iff₀ hx0]; linarith
  have hlog : 0 ≤ Real.log (y / x) := Real.log_nonneg hr
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn1 : Real.log (y / x) / Real.log 2 ≤ (⌈Real.log (y / x) / Real.log 2⌉₊ : ℝ) :=
    Nat.le_ceil _
  have hn2 : (⌈Real.log (y / x) / Real.log 2⌉₊ : ℝ) < Real.log (y / x) / Real.log 2 + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hlog hlog2.le)
  generalize ⌈Real.log (y / x) / Real.log 2⌉₊ = n at hn1 hn2
  have hy : y ≤ 2 ^ n * x := by
    have h3 : Real.log (y / x) ≤ n * Real.log 2 := by
      rw [div_le_iff₀ hlog2] at hn1; exact hn1
    have h4 : y / x ≤ 2 ^ n := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
      exact h3
    rw [div_le_iff₀ hx0] at h4; exact h4
  have hsub : (Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime ⊆ (Ioc ⌊x⌋₊ ⌊2 ^ n * x⌋₊).filter Nat.Prime :=
    Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right (Nat.floor_le_floor hy))
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hn3 : (n : ℝ) * Real.log 2 < Real.log (y / x) + Real.log 2 := by
    have := mul_lt_mul_of_pos_right hn2 hlog2
    rw [add_mul, div_mul_cancel₀ _ hlog2.ne', one_mul] at this
    exact this
  calc ∑ p ∈ (Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime, Real.log p / p
      ≤ ∑ p ∈ (Ioc ⌊x⌋₊ ⌊2 ^ n * x⌋₊).filter Nat.Prime, Real.log p / p := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro p _ _
        exact div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
    _ ≤ n * (2 * Real.log 4) := blocks_le x hx0 n
    _ ≤ 4 * (Real.log (y / x) + 1) := by
        rw [h4]; nlinarith

end BH

end P1

end chebyshev

section tauberian

namespace P2

open Filter Topology Finset

namespace BH

/-- The coefficient `c p / p` on the primes, zero elsewhere. -/
noncomputable def coef (c : ℕ → ℝ) (n : ℕ) : ℝ := if n.Prime then c n / n else 0

/-- `u x n = exp (-(log n / log x))`, that is `n ^ (-1 / log x)`. -/
noncomputable def u (x : ℝ) (n : ℕ) : ℝ := Real.exp (-(Real.log n / Real.log x))

lemma u_pos (x : ℝ) (n : ℕ) : 0 < u x n := Real.exp_pos _

lemma u_le_one {x : ℝ} (hx : 1 < x) (n : ℕ) : u x n ≤ 1 := by
  rw [u, Real.exp_le_one_iff, neg_nonpos]
  exact div_nonneg (Real.log_natCast_nonneg n) (Real.log_pos hx).le

/-- `n ^ (1 + m / log x) = n / u ^ m`. -/
lemma rpow_eq {x : ℝ} (_hx : 1 < x) {n : ℕ} (hn : 0 < n) (m : ℕ) :
    (n : ℝ) ^ (1 + (m : ℝ) / Real.log x) = n * ((u x n) ^ m)⁻¹ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.rpow_add hn', Real.rpow_one, Real.rpow_def_of_pos hn', u, ← Real.exp_nat_mul,
    ← Real.exp_neg]
  congr 2
  ring

/-- The term of the Dirichlet series at `s = 1 + m / log x`, written with `u`. -/
lemma term_eq (c : ℕ → ℝ) {x : ℝ} (hx : 1 < x) {n : ℕ} (hn : 0 < n) (m : ℕ) :
    c n / (n : ℝ) ^ (1 + (m : ℝ) / Real.log x) = c n / n * (u x n) ^ m := by
  rw [rpow_eq hx hn m]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hu : (u x n) ^ m ≠ 0 := pow_ne_zero _ (u_pos x n).ne'
  field_simp

/-- A bound for one term of the tested series. -/
lemma abs_coef_mul_le (c : ℕ → ℝ) {M : ℝ} (hc : ∀ p : ℕ, p.Prime → |c p| ≤ M) (hM : 0 ≤ M)
    {x : ℝ} (hx : 1 < x) (m : ℕ) (n : ℕ) :
    |coef c n * (u x n) ^ m| ≤ M * (n : ℝ) ^ (-(1 + (m : ℝ) / Real.log x)) := by
  unfold coef
  split_ifs with hp
  · have hn : 0 < n := hp.pos
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.rpow_neg hn'.le, rpow_eq hx hn m, abs_mul, abs_div, abs_of_pos hn',
      abs_of_pos (pow_pos (u_pos x n) m), mul_inv, inv_inv]
    have := hc n hp
    have hu : 0 < (u x n) ^ m := pow_pos (u_pos x n) m
    calc |c n| / n * (u x n) ^ m = |c n| * ((n : ℝ)⁻¹ * (u x n) ^ m) := by ring
      _ ≤ M * ((n : ℝ)⁻¹ * (u x n) ^ m) :=
          mul_le_mul_of_nonneg_right this (by positivity)
  · rw [zero_mul, abs_zero]
    exact mul_nonneg hM (Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- The tested series is summable for every positive power of `u`. -/
lemma summable_coef_mul (c : ℕ → ℝ) {M : ℝ} (hc : ∀ p : ℕ, p.Prime → |c p| ≤ M) (hM : 0 ≤ M)
    {x : ℝ} (hx : 1 < x) {m : ℕ} (hm : 1 ≤ m) :
    Summable (fun n : ℕ => coef c n * (u x n) ^ m) := by
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : Summable (fun n : ℕ => M * (n : ℝ) ^ (-(1 + (m : ℝ) / Real.log x))) := by
    apply Summable.mul_left
    rw [Real.summable_nat_rpow]
    have : 0 < (m : ℝ) / Real.log x := div_pos hm' hlog
    linarith
  exact Summable.of_norm_bounded hs (fun n => by
    rw [Real.norm_eq_abs]; exact abs_coef_mul_le c hc hM hx m n)

/-- The tested series over `ℕ` is the Dirichlet series over the primes at `1 + m / log x`. -/
lemma tsum_coef_eq (c : ℕ → ℝ) {x : ℝ} (hx : 1 < x) (m : ℕ) :
    ∑' n : ℕ, coef c n * (u x n) ^ m
      = ∑' p : Nat.Primes, c p / (p : ℝ) ^ (1 + (m : ℝ) / Real.log x) := by
  have h1 : (fun n : ℕ => coef c n * (u x n) ^ m)
      = Set.indicator {n : ℕ | n.Prime} (fun n : ℕ => c n / n * (u x n) ^ m) := by
    funext n
    by_cases hp : n.Prime
    · simp [coef, hp, Set.indicator]
    · simp [coef, hp, Set.indicator]
  rw [h1, ← tsum_subtype {n : ℕ | n.Prime} (fun n : ℕ => c n / n * (u x n) ^ m)]
  refine tsum_congr (fun p => ?_)
  exact (term_eq c hx p.2.pos m).symm

/-- Each monomial test has the Abel limit. -/
lemma tendsto_monomial (c : ℕ → ℝ) {L : ℝ}
    (hL : Tendsto (fun s : ℝ => ∑' p : Nat.Primes, c p / (p : ℝ) ^ s) (𝓝[>] 1) (𝓝 L))
    {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun x : ℝ => ∑' n : ℕ, coef c n * (u x n) ^ m) atTop (𝓝 L) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : Tendsto (fun x : ℝ => 1 + (m : ℝ) / Real.log x) atTop (𝓝[>] 1) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have : Tendsto (fun x : ℝ => (m : ℝ) / Real.log x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
      simpa using tendsto_const_nhds.add this
    · filter_upwards [eventually_gt_atTop 1] with x hx
      have : 0 < (m : ℝ) / Real.log x := div_pos hm' (Real.log_pos hx)
      simp only [Set.mem_Ioi]
      linarith
  refine (hL.comp h1).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  exact (tsum_coef_eq c hx m).symm

/-- Polynomial tests without constant term have the Abel limit times the value at `1`. -/
lemma tendsto_poly (c : ℕ → ℝ) {M L : ℝ} (hc : ∀ p : ℕ, p.Prime → |c p| ≤ M) (hM : 0 ≤ M)
    (hL : Tendsto (fun s : ℝ => ∑' p : Nat.Primes, c p / (p : ℝ) ^ s) (𝓝[>] 1) (𝓝 L))
    (P : Polynomial ℝ) (hP : P.coeff 0 = 0) :
    Tendsto (fun x : ℝ => ∑' n : ℕ, coef c n * P.eval (u x n)) atTop (𝓝 (L * P.eval 1)) := by
  have hev : ∀ t : ℝ, P.eval t = ∑ m ∈ Finset.range (P.natDegree + 1), P.coeff m * t ^ m :=
    fun t => Polynomial.eval_eq_sum_range t
  -- the limit of each monomial piece
  have hpiece : ∀ m ∈ Finset.range (P.natDegree + 1),
      Tendsto (fun x : ℝ => ∑' n : ℕ, P.coeff m * (coef c n * (u x n) ^ m)) atTop
        (𝓝 (P.coeff m * L)) := by
    intro m _
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      simp [hP]
    · have := (tendsto_monomial c hL hpos).const_mul (P.coeff m)
      refine this.congr' ?_
      filter_upwards with x
      rw [tsum_mul_left]
  have hsum := tendsto_finsetSum (Finset.range (P.natDegree + 1)) hpiece
  have hlim : ∑ m ∈ Finset.range (P.natDegree + 1), P.coeff m * L = L * P.eval 1 := by
    rw [hev 1, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [one_pow, mul_one, mul_comm]
  rw [hlim] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hsummable : ∀ m ∈ Finset.range (P.natDegree + 1),
      Summable (fun n : ℕ => P.coeff m * (coef c n * (u x n) ^ m)) := by
    intro m _
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      simp [hP]
    · exact (summable_coef_mul c hc hM hx hpos).mul_left _
  rw [← Summable.tsum_finsetSum hsummable]
  refine tsum_congr (fun n => ?_)
  rw [hev (u x n), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  ring

/-- The interval bound, as a hypothesis. -/
def IntervalBound (C : ℝ) : Prop :=
  ∀ x y : ℝ, 1 ≤ x → x ≤ y →
    ∑ p ∈ (Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime, Real.log p / p ≤ C * (Real.log (y / x) + 1)

lemma IntervalBound.nonneg {C : ℝ} (hC : IntervalBound C) : 0 ≤ C := by
  have := hC 1 1 le_rfl le_rfl
  simpa using this

/-- Window estimate: the primes between `x ^ (1 - η)` and `x ^ (1 + η)` carry little of `∑ 1/p`. -/
lemma window_le {C : ℝ} (hC : IntervalBound C) {x η : ℝ} (hx : Real.exp 1 ≤ x)
    (hη0 : 0 < η) (hη : η ≤ 1 / 2) :
    ∑ p ∈ (Ioc ⌊x ^ (1 - η)⌋₊ ⌊x ^ (1 + η)⌋₊).filter Nat.Prime, (1 : ℝ) / p
      ≤ 4 * C * η + 2 * C / Real.log x := by
  have hx1 : (1 : ℝ) < x := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by norm_num)) hx
  have hx0 : 0 < x := by linarith
  have hlog : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) hx
    rwa [Real.log_exp] at this
  have hlo : 1 ≤ x ^ (1 - η) := Real.one_le_rpow hx1.le (by linarith)
  have hle : x ^ (1 - η) ≤ x ^ (1 + η) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
  have hmain := hC (x ^ (1 - η)) (x ^ (1 + η)) hlo hle
  have hlogdiv : Real.log (x ^ (1 + η) / x ^ (1 - η)) = 2 * η * Real.log x := by
    rw [Real.log_div (Real.rpow_pos_of_pos hx0 _).ne' (Real.rpow_pos_of_pos hx0 _).ne',
      Real.log_rpow hx0, Real.log_rpow hx0]
    ring
  rw [hlogdiv] at hmain
  have hterm : ∀ p ∈ (Ioc ⌊x ^ (1 - η)⌋₊ ⌊x ^ (1 + η)⌋₊).filter Nat.Prime,
      (1 : ℝ) / p ≤ (2 / Real.log x) * (Real.log p / p) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hpx : x ^ (1 - η) < p := Nat.lt_of_floor_lt hp.1.1
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
    have hlp : (1 - η) * Real.log x < Real.log p := by
      have := Real.log_lt_log (Real.rpow_pos_of_pos hx0 _) hpx
      rwa [Real.log_rpow hx0] at this
    have hhalf : Real.log x / 2 ≤ Real.log p := by nlinarith
    have hlx : 0 < Real.log x := by linarith
    rw [div_mul_div_comm, div_le_div_iff₀ hp0 (by positivity)]
    nlinarith
  calc ∑ p ∈ (Ioc ⌊x ^ (1 - η)⌋₊ ⌊x ^ (1 + η)⌋₊).filter Nat.Prime, (1 : ℝ) / p
      ≤ ∑ p ∈ (Ioc ⌊x ^ (1 - η)⌋₊ ⌊x ^ (1 + η)⌋₊).filter Nat.Prime,
          (2 / Real.log x) * (Real.log p / p) := Finset.sum_le_sum hterm
    _ = (2 / Real.log x) * ∑ p ∈ (Ioc ⌊x ^ (1 - η)⌋₊ ⌊x ^ (1 + η)⌋₊).filter Nat.Prime,
          Real.log p / p := by rw [Finset.mul_sum]
    _ ≤ (2 / Real.log x) * (C * (2 * η * Real.log x + 1)) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = 4 * C * η + 2 * C / Real.log x := by
        have hlx : Real.log x ≠ 0 := by linarith
        field_simp
        ring

/-- Low part of the kernel estimate: the primes up to `x`. -/
lemma kernel_low {C : ℝ} (hC : IntervalBound C) {x : ℝ} (hx : Real.exp 1 ≤ x) :
    ∑ p ∈ (Ioc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p * (u x p * (1 - u x p)) ≤ 2 * C := by
  have hx1 : (1 : ℝ) < x := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by norm_num)) hx
  have hlog : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) hx
    rwa [Real.log_exp] at this
  have hC0 := hC.nonneg
  have hmain := hC 1 x le_rfl hx1.le
  rw [Nat.floor_one, div_one] at hmain
  have hterm : ∀ p ∈ (Ioc 1 ⌊x⌋₊).filter Nat.Prime,
      (1 : ℝ) / p * (u x p * (1 - u x p)) ≤ (1 / Real.log x) * (Real.log p / p) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
    have hu0 := u_pos x p
    have hu1 := u_le_one hx1 p
    have h1u : 1 - u x p ≤ Real.log p / Real.log x := by
      have := Real.add_one_le_exp (-(Real.log p / Real.log x))
      rw [u]; linarith
    have hnn : 0 ≤ Real.log p / Real.log x :=
      div_nonneg (Real.log_natCast_nonneg p) (by linarith)
    have h2 : u x p * (1 - u x p) ≤ Real.log p / Real.log x := by nlinarith
    calc (1 : ℝ) / p * (u x p * (1 - u x p)) ≤ (1 : ℝ) / p * (Real.log p / Real.log x) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (1 / Real.log x) * (Real.log p / p) := by ring
  calc ∑ p ∈ (Ioc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p * (u x p * (1 - u x p))
      ≤ ∑ p ∈ (Ioc 1 ⌊x⌋₊).filter Nat.Prime, (1 / Real.log x) * (Real.log p / p) :=
        Finset.sum_le_sum hterm
    _ = (1 / Real.log x) * ∑ p ∈ (Ioc 1 ⌊x⌋₊).filter Nat.Prime, Real.log p / p := by
        rw [Finset.mul_sum]
    _ ≤ (1 / Real.log x) * (C * (Real.log x + 1)) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ ≤ 2 * C := by
        have hlx : 0 < Real.log x := by linarith
        rw [one_div, inv_mul_le_iff₀ hlx]
        nlinarith

/-- High part of the kernel estimate: the primes in `(x, x ^ (J + 1)]`, by blocks of ratio `x`. -/
lemma kernel_high {C : ℝ} (hC : IntervalBound C) {x : ℝ} (hx : Real.exp 1 ≤ x) (J : ℕ) :
    ∑ p ∈ (Ioc ⌊x⌋₊ ⌊x ^ (J + 1)⌋₊).filter Nat.Prime, (1 : ℝ) / p * (u x p * (1 - u x p))
      ≤ 2 * C * (1 - (1 / 2 : ℝ) ^ J) := by
  have hx1 : (1 : ℝ) < x := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by norm_num)) hx
  have hx0 : 0 < x := by linarith
  have hlog : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) hx
    rwa [Real.log_exp] at this
  have hC0 := hC.nonneg
  induction J with
  | zero => simp
  | succ J ih =>
    have hpow1 : (1 : ℝ) ≤ x ^ (J + 1) := one_le_pow₀ hx1.le
    have hpowle : x ^ (J + 1) ≤ x ^ (J + 1 + 1) := by
      rw [pow_succ x (J + 1)]; nlinarith
    have hx_le : x ≤ x ^ (J + 1) := by
      calc x = x ^ 1 := (pow_one x).symm
        _ ≤ x ^ (J + 1) := pow_le_pow_right₀ hx1.le (by omega)
    have h1 : ⌊x⌋₊ ≤ ⌊x ^ (J + 1)⌋₊ := Nat.floor_le_floor hx_le
    have h2 : ⌊x ^ (J + 1)⌋₊ ≤ ⌊x ^ (J + 1 + 1)⌋₊ := Nat.floor_le_floor hpowle
    have hmain := hC (x ^ (J + 1)) (x ^ (J + 1 + 1)) hpow1 hpowle
    have hratio : x ^ (J + 1 + 1) / x ^ (J + 1) = x := by
      rw [pow_succ x (J + 1)]; field_simp
    rw [hratio] at hmain
    -- the new block
    have hblock : ∑ p ∈ (Ioc ⌊x ^ (J + 1)⌋₊ ⌊x ^ (J + 1 + 1)⌋₊).filter Nat.Prime,
        (1 : ℝ) / p * (u x p * (1 - u x p)) ≤ 2 * C * (1 / 2 : ℝ) ^ (J + 1) := by
      have hterm : ∀ p ∈ (Ioc ⌊x ^ (J + 1)⌋₊ ⌊x ^ (J + 1 + 1)⌋₊).filter Nat.Prime,
          (1 : ℝ) / p * (u x p * (1 - u x p))
            ≤ ((1 / 2 : ℝ) ^ (J + 1) / Real.log x) * (Real.log p / p) := by
        intro p hp
        rw [Finset.mem_filter, Finset.mem_Ioc] at hp
        have hpx : x ^ (J + 1) < p := Nat.lt_of_floor_lt hp.1.1
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
        have hlp : ((J + 1 : ℕ) : ℝ) * Real.log x < Real.log p := by
          have := Real.log_lt_log (pow_pos hx0 _) hpx
          rwa [Real.log_pow] at this
        have hlx : 0 < Real.log x := by linarith
        have hJ : (1 : ℝ) ≤ ((J + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le J)
        have hlogp : Real.log x ≤ Real.log p := by nlinarith
        -- `u ≤ (1/2) ^ (J + 1)`
        have hu : u x p ≤ (1 / 2 : ℝ) ^ (J + 1) := by
          have hexp : u x p ≤ Real.exp (-((J + 1 : ℕ) : ℝ)) := by
            rw [u, Real.exp_le_exp, neg_le_neg_iff, le_div_iff₀ hlx]
            exact hlp.le
          have hhalf : Real.exp (-((J + 1 : ℕ) : ℝ)) ≤ (1 / 2 : ℝ) ^ (J + 1) := by
            have he : Real.exp (-1) ≤ 1 / 2 := by
              rw [Real.exp_neg, one_div]
              apply inv_anti₀ (by norm_num)
              have := Real.add_one_le_exp (1 : ℝ)
              linarith
            calc Real.exp (-((J + 1 : ℕ) : ℝ)) = Real.exp (-1) ^ (J + 1) := by
                  rw [← Real.exp_nat_mul]; ring_nf
              _ ≤ (1 / 2 : ℝ) ^ (J + 1) :=
                  pow_le_pow_left₀ (Real.exp_pos _).le he _
          exact hexp.trans hhalf
        have hu0 := u_pos x p
        have hu1 := u_le_one hx1 p
        have h2 : u x p * (1 - u x p) ≤ (1 / 2 : ℝ) ^ (J + 1) := by nlinarith
        have h3 : (1 : ℝ) / p ≤ (1 / Real.log x) * (Real.log p / p) := by
          rw [div_mul_div_comm, one_mul, div_le_div_iff₀ hp0 (by positivity)]
          nlinarith
        have hpw : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (J + 1) := by positivity
        have hnn : 0 ≤ u x p * (1 - u x p) := mul_nonneg hu0.le (by linarith)
        calc (1 : ℝ) / p * (u x p * (1 - u x p))
            ≤ ((1 / Real.log x) * (Real.log p / p)) * (1 / 2 : ℝ) ^ (J + 1) :=
              mul_le_mul h3 h2 hnn (by positivity)
          _ = ((1 / 2 : ℝ) ^ (J + 1) / Real.log x) * (Real.log p / p) := by ring
      calc ∑ p ∈ (Ioc ⌊x ^ (J + 1)⌋₊ ⌊x ^ (J + 1 + 1)⌋₊).filter Nat.Prime,
            (1 : ℝ) / p * (u x p * (1 - u x p))
          ≤ ∑ p ∈ (Ioc ⌊x ^ (J + 1)⌋₊ ⌊x ^ (J + 1 + 1)⌋₊).filter Nat.Prime,
              ((1 / 2 : ℝ) ^ (J + 1) / Real.log x) * (Real.log p / p) := Finset.sum_le_sum hterm
        _ = ((1 / 2 : ℝ) ^ (J + 1) / Real.log x)
              * ∑ p ∈ (Ioc ⌊x ^ (J + 1)⌋₊ ⌊x ^ (J + 1 + 1)⌋₊).filter Nat.Prime,
                Real.log p / p := by rw [Finset.mul_sum]
        _ ≤ ((1 / 2 : ℝ) ^ (J + 1) / Real.log x) * (C * (Real.log x + 1)) :=
            mul_le_mul_of_nonneg_left hmain (by positivity)
        _ ≤ 2 * C * (1 / 2 : ℝ) ^ (J + 1) := by
            have hlx : 0 < Real.log x := by linarith
            have hpw : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (J + 1) := by positivity
            rw [div_mul_eq_mul_div, div_le_iff₀ hlx]
            nlinarith [mul_nonneg hC0 hpw]
    rw [Finset.sum_filter] at ih hblock ⊢
    rw [← Finset.sum_Ioc_consecutive _ h1 h2]
    have e : (1 / 2 : ℝ) ^ (J + 1) = (1 / 2 : ℝ) ^ J / 2 := by rw [pow_succ]; ring
    rw [e] at hblock ⊢
    linarith

/-- Indicator of `n ≤ x`. -/
noncomputable def E (x : ℝ) (n : ℕ) : ℝ := if n ≤ ⌊x⌋₊ then 1 else 0

/-- The weight `1 / p` on the primes, zero elsewhere. -/
noncomputable def wt (n : ℕ) : ℝ := if n.Prime then (1 : ℝ) / n else 0

/-- Lower end of the window in the variable `u`. -/
noncomputable def lo (η : ℝ) : ℝ := Real.exp (-(1 + η))

/-- Upper end of the window in the variable `u`. -/
noncomputable def hi (η : ℝ) : ℝ := Real.exp (-(1 - η))

/-- A continuous ramp from `0` (up to `lo`) to `1` (from `hi` on). -/
noncomputable def ramp (η v : ℝ) : ℝ := max 0 (min 1 ((v - lo η) / (hi η - lo η)))

/-- The continuous function with `v + v (1 - v) kap v = ramp v` on `[0, 1]`. -/
noncomputable def kap (η v : ℝ) : ℝ :=
  (1 - ramp η v) * (-1 / (1 - min v (hi η))) + ramp η v * (1 / max v (lo η))

lemma lo_pos (η : ℝ) : 0 < lo η := Real.exp_pos _

lemma lo_lt_hi {η : ℝ} (hη : 0 < η) : lo η < hi η := by
  rw [lo, hi, Real.exp_lt_exp]; linarith

lemma hi_lt_one {η : ℝ} (hη : η < 1) : hi η < 1 := by
  rw [hi, Real.exp_lt_one_iff]; linarith

lemma ramp_nonneg (η v : ℝ) : 0 ≤ ramp η v := le_max_left _ _

lemma ramp_le_one (η v : ℝ) : ramp η v ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma ramp_of_le {η v : ℝ} (hη : 0 < η) (hv : v ≤ lo η) : ramp η v = 0 := by
  have hd : 0 < hi η - lo η := sub_pos.mpr (lo_lt_hi hη)
  have h : (v - lo η) / (hi η - lo η) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
  rw [ramp]
  exact max_eq_left ((min_le_right _ _).trans h)

lemma ramp_of_ge {η v : ℝ} (hη : 0 < η) (hv : hi η ≤ v) : ramp η v = 1 := by
  have hd : 0 < hi η - lo η := sub_pos.mpr (lo_lt_hi hη)
  have h : 1 ≤ (v - lo η) / (hi η - lo η) := by rw [le_div_iff₀ hd]; linarith
  rw [ramp, min_eq_left h]
  exact max_eq_right zero_le_one

lemma continuous_ramp (η : ℝ) : Continuous (ramp η) := by
  unfold ramp
  exact continuous_const.max
    (continuous_const.min ((continuous_id.sub continuous_const).div_const _))

lemma continuous_kap {η : ℝ} (hη1 : η < 1) : Continuous (kap η) := by
  have hhi := hi_lt_one hη1
  have hlo := lo_pos η
  have h1 : Continuous fun v : ℝ => -1 / (1 - min v (hi η)) :=
    continuous_const.div (continuous_const.sub (continuous_id.min continuous_const))
      (fun v => (sub_pos.mpr ((min_le_right v (hi η)).trans_lt hhi)).ne')
  have h2 : Continuous fun v : ℝ => 1 / max v (lo η) :=
    continuous_const.div (continuous_id.max continuous_const)
      (fun v => (hlo.trans_le (le_max_right v (lo η))).ne')
  unfold kap
  exact ((continuous_const.sub (continuous_ramp η)).mul h1).add ((continuous_ramp η).mul h2)

lemma kap_identity {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {v : ℝ} (_hv1 : v ≤ 1) :
    v + v * (1 - v) * kap η v = ramp η v := by
  have hlo := lo_pos η
  have hlh := lo_lt_hi hη0
  have hhi := hi_lt_one hη1
  rcases le_total v (lo η) with h | h
  · have h1 : 1 - v ≠ 0 := by
      have : v < 1 := lt_of_le_of_lt h (hlh.trans hhi)
      exact (sub_pos.mpr this).ne'
    rw [kap, ramp_of_le hη0 h, min_eq_left (h.trans hlh.le)]
    field_simp
    ring
  · have hvpos : v ≠ 0 := (hlo.trans_le h).ne'
    rcases le_total v (hi η) with h' | h'
    · have h1 : 1 - v ≠ 0 := (sub_pos.mpr (lt_of_le_of_lt h' hhi)).ne'
      rw [kap, min_eq_left h', max_eq_left h]
      field_simp
      ring
    · rw [kap, ramp_of_ge hη0 h', max_eq_left h]
      field_simp
      ring

lemma abs_coef_le (c : ℕ → ℝ) {M : ℝ} (hc : ∀ p : ℕ, p.Prime → |c p| ≤ M) (n : ℕ) :
    |coef c n| ≤ M * wt n := by
  unfold coef wt
  split_ifs with hp
  · have hn : (0 : ℝ) < n := by exact_mod_cast hp.pos
    rw [abs_div, abs_of_pos hn, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right (hc n hp) (by positivity)
  · simp

lemma wt_nonneg (n : ℕ) : 0 ≤ wt n := by
  unfold wt
  split_ifs <;> positivity

/-- Partial sums of the kernel series are bounded. -/
lemma kernel_sum_range_le {C : ℝ} (hC : IntervalBound C) {x : ℝ} (hx : Real.exp 1 ≤ x) (N : ℕ) :
    ∑ n ∈ range N, wt n * (u x n * (1 - u x n)) ≤ 4 * C := by
  have hx1 : (1 : ℝ) < x := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by norm_num)) hx
  have hx2 : (2 : ℝ) ≤ x := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hC0 := hC.nonneg
  have hterm : ∀ n : ℕ, wt n * (u x n * (1 - u x n))
      = if n.Prime then (1 : ℝ) / n * (u x n * (1 - u x n)) else 0 := by
    intro n; unfold wt; split_ifs <;> simp
  have hnn : ∀ n : ℕ, 0 ≤ (if n.Prime then (1 : ℝ) / n * (u x n * (1 - u x n)) else 0) := by
    intro n
    split_ifs
    · have := u_pos x n
      have := u_le_one hx1 n
      have h1 : 0 ≤ u x n * (1 - u x n) := mul_nonneg (u_pos x n).le (by linarith)
      positivity
    · exact le_rfl
  have hNle : N ≤ ⌊x ^ (N + 1)⌋₊ := by
    apply Nat.le_floor
    have h1 : (N : ℝ) < 2 ^ N := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ N ≤ 2 ^ (N + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ N)
    have h3 : (2 : ℝ) ^ (N + 1) ≤ x ^ (N + 1) := pow_le_pow_left₀ (by norm_num) hx2 _
    linarith
  have hfl1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx1.le)
  have hx_le : x ≤ x ^ (N + 1) := by
    calc x = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ (N + 1) := pow_le_pow_right₀ hx1.le (by omega)
  have hfl2 : ⌊x⌋₊ ≤ ⌊x ^ (N + 1)⌋₊ := Nat.floor_le_floor hx_le
  have hlow := kernel_low hC hx
  have hhigh := kernel_high hC hx N
  rw [Finset.sum_filter] at hlow hhigh
  have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
  calc ∑ n ∈ range N, wt n * (u x n * (1 - u x n))
      = ∑ n ∈ range N, (if n.Prime then (1 : ℝ) / n * (u x n * (1 - u x n)) else 0) :=
        Finset.sum_congr rfl (fun n _ => hterm n)
    _ = ∑ n ∈ (range N).filter Nat.Prime, (1 : ℝ) / n * (u x n * (1 - u x n)) := by
        rw [Finset.sum_filter]
    _ ≤ ∑ n ∈ (Ioc 1 ⌊x ^ (N + 1)⌋₊).filter Nat.Prime, (1 : ℝ) / n * (u x n * (1 - u x n)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          rw [Finset.mem_filter, Finset.mem_range] at hp
          rw [Finset.mem_filter, Finset.mem_Ioc]
          exact ⟨⟨hp.2.one_lt, hp.1.le.trans hNle⟩, hp.2⟩
        · intro p hp _
          rw [Finset.mem_filter] at hp
          have := hnn p
          rwa [if_pos hp.2] at this
    _ = ∑ n ∈ Ioc 1 ⌊x ^ (N + 1)⌋₊,
          (if n.Prime then (1 : ℝ) / n * (u x n * (1 - u x n)) else 0) := by
        rw [Finset.sum_filter]
    _ = (∑ n ∈ Ioc 1 ⌊x⌋₊, (if n.Prime then (1 : ℝ) / n * (u x n * (1 - u x n)) else 0))
          + ∑ n ∈ Ioc ⌊x⌋₊ ⌊x ^ (N + 1)⌋₊,
            (if n.Prime then (1 : ℝ) / n * (u x n * (1 - u x n)) else 0) :=
        (Finset.sum_Ioc_consecutive _ hfl1 hfl2).symm
    _ ≤ 2 * C + 2 * C * (1 - (1 / 2 : ℝ) ^ N) := add_le_add hlow hhigh
    _ ≤ 4 * C := by nlinarith [mul_nonneg hC0 hpow]

/-- The polynomial test function built from an approximant `Q` of `kap`. -/
noncomputable def testPoly (Q : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.X + Polynomial.X * (1 - Polynomial.X) * Q

lemma testPoly_coeff_zero (Q : Polynomial ℝ) : (testPoly Q).coeff 0 = 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, testPoly]
  simp

lemma testPoly_eval_one (Q : Polynomial ℝ) : (testPoly Q).eval 1 = 1 := by
  rw [testPoly]
  simp

/-- The pointwise comparison between the cutoff and the polynomial test function. -/
lemma pointwise_le {η ε : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 2) (Q : Polynomial ℝ)
    (hQ : ∀ v ∈ Set.Icc (0 : ℝ) 1, |Q.eval v - kap η v| < ε)
    {x : ℝ} (hx : Real.exp 1 ≤ x) {p : ℕ} (hp : p.Prime) :
    |E x p - (testPoly Q).eval (u x p)|
      ≤ ε * (u x p * (1 - u x p))
        + (if p ∈ Ioc ⌊x ^ (1 - η)⌋₊ ⌊x ^ (1 + η)⌋₊ then 1 else 0) := by
  unfold testPoly
  have hx1 : (1 : ℝ) < x := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by norm_num)) hx
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hv0 := u_pos x p
  have hv1 := u_le_one hx1 p
  have hη1 : η < 1 := by linarith
  have hmem : u x p ∈ Set.Icc (0 : ℝ) 1 := ⟨hv0.le, hv1⟩
  have hQv := (hQ (u x p) hmem).le
  have hkern : 0 ≤ u x p * (1 - u x p) := mul_nonneg hv0.le (by linarith)
  -- the polynomial is the ramp plus a small term
  have heval : (Polynomial.X + Polynomial.X * (1 - Polynomial.X) * Q).eval (u x p)
      = ramp η (u x p) + u x p * (1 - u x p) * (Q.eval (u x p) - kap η (u x p)) := by
    rw [← kap_identity hη0 hη1 hv1]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one]
    ring
  have hsmall : |u x p * (1 - u x p) * (Q.eval (u x p) - kap η (u x p))|
      ≤ ε * (u x p * (1 - u x p)) := by
    rw [abs_mul, abs_of_nonneg hkern, mul_comm]
    exact mul_le_mul_of_nonneg_right hQv hkern
  -- the cutoff against the ramp
  have hramp : |E x p - ramp η (u x p)|
      ≤ (if p ∈ Ioc ⌊x ^ (1 - η)⌋₊ ⌊x ^ (1 + η)⌋₊ then (1 : ℝ) else 0) := by
    by_cases h1 : p ≤ ⌊x ^ (1 - η)⌋₊
    · -- small primes: both are `1`
      have hpx : (p : ℝ) ≤ x ^ (1 - η) :=
        (Nat.le_floor_iff (Real.rpow_nonneg hx0.le _)).mp h1
      have hlogp : Real.log p ≤ (1 - η) * Real.log x := by
        have := Real.log_le_log hp0 hpx
        rwa [Real.log_rpow hx0] at this
      have hu : hi η ≤ u x p := by
        rw [hi, u, Real.exp_le_exp, neg_le_neg_iff, div_le_iff₀ hlx]
        exact hlogp
      have hfl : ⌊x ^ (1 - η)⌋₊ ≤ ⌊x⌋₊ := by
        apply Nat.floor_le_floor
        calc x ^ (1 - η) ≤ x ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
          _ = x := Real.rpow_one x
      have hE : E x p = 1 := by rw [E, if_pos (h1.trans hfl)]
      have hnot : p ∉ Ioc ⌊x ^ (1 - η)⌋₊ ⌊x ^ (1 + η)⌋₊ := by
        rw [Finset.mem_Ioc]; omega
      rw [hE, ramp_of_ge hη0 hu, if_neg hnot]
      simp
    · by_cases h2 : p ≤ ⌊x ^ (1 + η)⌋₊
      · -- the window
        have hin : p ∈ Ioc ⌊x ^ (1 - η)⌋₊ ⌊x ^ (1 + η)⌋₊ := by
          rw [Finset.mem_Ioc]; omega
        rw [if_pos hin]
        have hr0 := ramp_nonneg η (u x p)
        have hr1 := ramp_le_one η (u x p)
        have hE : E x p = 0 ∨ E x p = 1 := by
          unfold E; split_ifs <;> simp
        rw [abs_le]
        rcases hE with hE | hE <;> rw [hE] <;> constructor <;> linarith
      · -- large primes: both are `0`
        have hpx : x ^ (1 + η) < p := Nat.lt_of_floor_lt (not_le.mp h2)
        have hlogp : (1 + η) * Real.log x < Real.log p := by
          have := Real.log_lt_log (Real.rpow_pos_of_pos hx0 _) hpx
          rwa [Real.log_rpow hx0] at this
        have hu : u x p ≤ lo η := by
          rw [lo, u, Real.exp_le_exp, neg_le_neg_iff, le_div_iff₀ hlx]
          exact hlogp.le
        have hfl : ⌊x⌋₊ ≤ ⌊x ^ (1 + η)⌋₊ := by
          apply Nat.floor_le_floor
          calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
            _ ≤ x ^ (1 + η) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
        have hE : E x p = 0 := by
          rw [E, if_neg]; omega
        have hnot : p ∉ Ioc ⌊x ^ (1 - η)⌋₊ ⌊x ^ (1 + η)⌋₊ := by
          rw [Finset.mem_Ioc]; omega
        rw [hE, ramp_of_le hη0 hu, if_neg hnot]
        simp
  calc |E x p - (Polynomial.X + Polynomial.X * (1 - Polynomial.X) * Q).eval (u x p)|
      = |(E x p - ramp η (u x p))
          - u x p * (1 - u x p) * (Q.eval (u x p) - kap η (u x p))| := by
        rw [heval]; congr 1; ring
    _ ≤ |E x p - ramp η (u x p)|
          + |u x p * (1 - u x p) * (Q.eval (u x p) - kap η (u x p))| := abs_sub _ _
    _ ≤ (if p ∈ Ioc ⌊x ^ (1 - η)⌋₊ ⌊x ^ (1 + η)⌋₊ then (1 : ℝ) else 0)
          + ε * (u x p * (1 - u x p)) := add_le_add hramp hsmall
    _ = ε * (u x p * (1 - u x p))
          + (if p ∈ Ioc ⌊x ^ (1 - η)⌋₊ ⌊x ^ (1 + η)⌋₊ then 1 else 0) := add_comm _ _

/-- The partial sum of the prime series up to `x`. -/
noncomputable def S (c : ℕ → ℝ) (x : ℝ) : ℝ := ∑ n ∈ range (⌊x⌋₊ + 1), coef c n

/-- The cutoff series has finite support. -/
lemma coef_mul_E_eq_zero (c : ℕ → ℝ) (x : ℝ) :
    ∀ n ∉ range (⌊x⌋₊ + 1), coef c n * E x n = 0 := by
  intro n hn
  rw [Finset.mem_range, not_lt] at hn
  have h : ¬ n ≤ ⌊x⌋₊ := by omega
  rw [E, if_neg h, mul_zero]

lemma summable_coef_mul_E (c : ℕ → ℝ) (x : ℝ) : Summable (fun n : ℕ => coef c n * E x n) :=
  summable_of_ne_finset_zero (coef_mul_E_eq_zero c x)

/-- The cutoff series is the partial sum. -/
lemma tsum_coef_mul_E (c : ℕ → ℝ) (x : ℝ) : ∑' n : ℕ, coef c n * E x n = S c x := by
  rw [tsum_eq_sum (coef_mul_E_eq_zero c x), S]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  rw [Finset.mem_range] at hn
  have h : n ≤ ⌊x⌋₊ := by omega
  rw [E, if_pos h, mul_one]

/-- Polynomial tests without constant term give summable series. -/
lemma summable_coef_poly (c : ℕ → ℝ) {M : ℝ} (hc : ∀ p : ℕ, p.Prime → |c p| ≤ M) (hM : 0 ≤ M)
    {x : ℝ} (hx : 1 < x) (P : Polynomial ℝ) (hP : P.coeff 0 = 0) :
    Summable (fun n : ℕ => coef c n * P.eval (u x n)) := by
  have hsummable : ∀ m ∈ Finset.range (P.natDegree + 1),
      Summable (fun n : ℕ => P.coeff m * (coef c n * (u x n) ^ m)) := by
    intro m _
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      simp [hP]
    · exact (summable_coef_mul c hc hM hx hpos).mul_left _
  refine (summable_sum hsummable).congr (fun n => ?_)
  rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  ring

/-- The termwise error bound. -/
lemma abs_err_le (c : ℕ → ℝ) {M : ℝ} (hc : ∀ p : ℕ, p.Prime → |c p| ≤ M) (hM : 0 ≤ M)
    {η ε : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 2) (Q : Polynomial ℝ)
    (hQ : ∀ v ∈ Set.Icc (0 : ℝ) 1, |Q.eval v - kap η v| < ε)
    {x : ℝ} (hx : Real.exp 1 ≤ x) (n : ℕ) :
    |coef c n * E x n - coef c n * (testPoly Q).eval (u x n)|
      ≤ M * (ε * (wt n * (u x n * (1 - u x n)))
        + (if n ∈ (Ioc ⌊x ^ (1 - η)⌋₊ ⌊x ^ (1 + η)⌋₊).filter Nat.Prime
            then (1 : ℝ) / n else 0)) := by
  by_cases hp : n.Prime
  · have h2 := abs_coef_le c hc n
    have h3 := pointwise_le hη0 hη Q hQ hx hp
    have hw : wt n = (1 : ℝ) / n := by rw [wt, if_pos hp]
    have hw0 := wt_nonneg n
    rw [← mul_sub, abs_mul]
    calc |coef c n| * |E x n - (testPoly Q).eval (u x n)|
        ≤ (M * wt n) * (ε * (u x n * (1 - u x n))
            + (if n ∈ Ioc ⌊x ^ (1 - η)⌋₊ ⌊x ^ (1 + η)⌋₊ then 1 else 0)) :=
          mul_le_mul h2 h3 (abs_nonneg _) (mul_nonneg hM hw0)
      _ = M * (ε * (wt n * (u x n * (1 - u x n)))
            + (if n ∈ (Ioc ⌊x ^ (1 - η)⌋₊ ⌊x ^ (1 + η)⌋₊).filter Nat.Prime
                then (1 : ℝ) / n else 0)) := by
          by_cases hin : n ∈ Ioc ⌊x ^ (1 - η)⌋₊ ⌊x ^ (1 + η)⌋₊
          · have hin' : n ∈ (Ioc ⌊x ^ (1 - η)⌋₊ ⌊x ^ (1 + η)⌋₊).filter Nat.Prime :=
              Finset.mem_filter.mpr ⟨hin, hp⟩
            rw [if_pos hin, if_pos hin', hw]
            ring
          · have hin' : n ∉ (Ioc ⌊x ^ (1 - η)⌋₊ ⌊x ^ (1 + η)⌋₊).filter Nat.Prime :=
              fun h => hin (Finset.mem_filter.mp h).1
            rw [if_neg hin, if_neg hin']
            ring
  · have hcoef : coef c n = 0 := by rw [coef, if_neg hp]
    have hw : wt n = 0 := by rw [wt, if_neg hp]
    have hin' : n ∉ (Ioc ⌊x ^ (1 - η)⌋₊ ⌊x ^ (1 + η)⌋₊).filter Nat.Prime :=
      fun h => hp (Finset.mem_filter.mp h).2
    rw [hcoef, hw, if_neg hin']
    simp

/-- The partial sum is close to the polynomial test series. -/
lemma main_estimate (c : ℕ → ℝ) {M C : ℝ} (hc : ∀ p : ℕ, p.Prime → |c p| ≤ M) (hM : 0 ≤ M)
    (hC : IntervalBound C) {η ε : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 2) (hε : 0 ≤ ε)
    (Q : Polynomial ℝ) (hQ : ∀ v ∈ Set.Icc (0 : ℝ) 1, |Q.eval v - kap η v| < ε)
    {x : ℝ} (hx : Real.exp 1 ≤ x) :
    |S c x - ∑' n : ℕ, coef c n * (testPoly Q).eval (u x n)|
      ≤ M * (ε * (4 * C) + (4 * C * η + 2 * C / Real.log x)) := by
  have hx1 : (1 : ℝ) < x := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by norm_num)) hx
  have hsumE := summable_coef_mul_E c x
  have hsumP := summable_coef_poly c hc hM hx1 (testPoly Q) (testPoly_coeff_zero Q)
  have hsumg : Summable
      (fun n : ℕ => coef c n * E x n - coef c n * (testPoly Q).eval (u x n)) :=
    hsumE.sub hsumP
  have hdiff : S c x - ∑' n : ℕ, coef c n * (testPoly Q).eval (u x n)
      = ∑' n : ℕ, (coef c n * E x n - coef c n * (testPoly Q).eval (u x n)) := by
    rw [← tsum_coef_mul_E c x, ← Summable.tsum_sub hsumE hsumP]
  rw [hdiff]
  have h1 : |∑' n : ℕ, (coef c n * E x n - coef c n * (testPoly Q).eval (u x n))|
      ≤ ∑' n : ℕ, |coef c n * E x n - coef c n * (testPoly Q).eval (u x n)| := by
    have h := norm_tsum_le_tsum_norm
      (f := fun n : ℕ => coef c n * E x n - coef c n * (testPoly Q).eval (u x n)) hsumg.abs
    simpa [Real.norm_eq_abs] using h
  refine h1.trans (Real.tsum_le_of_sum_range_le (fun n => abs_nonneg _) (fun N => ?_))
  have hker := kernel_sum_range_le hC hx N
  have hwin := window_le hC hx hη0 hη
  have hwin' : ∑ n ∈ range N,
      (if n ∈ (Ioc ⌊x ^ (1 - η)⌋₊ ⌊x ^ (1 + η)⌋₊).filter Nat.Prime then (1 : ℝ) / n else 0)
        ≤ 4 * C * η + 2 * C / Real.log x := by
    rw [← Finset.sum_filter]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) hwin
    · intro n hn
      exact (Finset.mem_filter.mp hn).2
    · intro n _ _
      positivity
  calc ∑ n ∈ range N, |coef c n * E x n - coef c n * (testPoly Q).eval (u x n)|
      ≤ ∑ n ∈ range N, M * (ε * (wt n * (u x n * (1 - u x n)))
          + (if n ∈ (Ioc ⌊x ^ (1 - η)⌋₊ ⌊x ^ (1 + η)⌋₊).filter Nat.Prime
              then (1 : ℝ) / n else 0)) :=
        Finset.sum_le_sum (fun n _ => abs_err_le c hc hM hη0 hη Q hQ hx n)
    _ = M * (ε * ∑ n ∈ range N, wt n * (u x n * (1 - u x n))
          + ∑ n ∈ range N, (if n ∈ (Ioc ⌊x ^ (1 - η)⌋₊ ⌊x ^ (1 + η)⌋₊).filter Nat.Prime
              then (1 : ℝ) / n else 0)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ M * (ε * (4 * C) + (4 * C * η + 2 * C / Real.log x)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hker hε) hwin') hM

/-- A small parameter for the final estimate. -/
lemma exists_small (M C : ℝ) (hM : 0 ≤ M) (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ M * (κ * (4 * C)) ≤ ε / 4 := by
  have hD : 0 < 16 * (M + 1) * (C + 1) := by nlinarith [mul_nonneg hM hC]
  have hκ : 0 < ε / (16 * (M + 1) * (C + 1)) := div_pos hε hD
  have hκD : ε / (16 * (M + 1) * (C + 1)) * (16 * (M + 1) * (C + 1)) = ε :=
    div_mul_cancel₀ ε hD.ne'
  refine ⟨ε / (16 * (M + 1) * (C + 1)), hκ, ?_⟩
  generalize ε / (16 * (M + 1) * (C + 1)) = κ at hκ hκD ⊢
  nlinarith [mul_nonneg hκ.le hM, mul_nonneg hκ.le hC, mul_nonneg (mul_nonneg hκ.le hM) hC]

/-- The Tauberian step for the partial sums in a real variable. -/
lemma tendsto_S (c : ℕ → ℝ) (M L C : ℝ) (hc : ∀ p : ℕ, p.Prime → |c p| ≤ M)
    (hC : IntervalBound C)
    (hL : Tendsto (fun s : ℝ => ∑' p : Nat.Primes, c p / (p : ℝ) ^ s) (𝓝[>] 1) (𝓝 L)) :
    Tendsto (S c) atTop (𝓝 L) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hc 2 Nat.prime_two)
  have hC0 := hC.nonneg
  rw [Metric.tendsto_nhds]
  intro ε' hε'
  have hε4 : 0 < ε' / 4 := by linarith
  obtain ⟨κ, hκ, hκb⟩ := exists_small M C hM hC0 hε'
  obtain ⟨η, hη0, hη, hηκ⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ η ≤ κ :=
    ⟨min (1 / 2) κ, lt_min (by norm_num) hκ, min_le_left _ _, min_le_right _ _⟩
  have hη1 : η < 1 := by linarith
  obtain ⟨Q, hQ⟩ := exists_polynomial_near_of_continuousOn 0 1 (kap η)
    (continuous_kap hη1).continuousOn κ hκ
  have hT := tendsto_poly c hc hM hL (testPoly Q) (testPoly_coeff_zero Q)
  rw [testPoly_eval_one, mul_one] at hT
  have hT' := (Metric.tendsto_nhds.mp hT) (ε' / 4) hε4
  have hlog : ∀ᶠ x : ℝ in atTop, M * (2 * C / Real.log x) < ε' / 4 := by
    have h0 : Tendsto (fun x : ℝ => M * (2 * C / Real.log x)) atTop (𝓝 (M * 0)) :=
      (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).const_mul M
    rw [mul_zero] at h0
    exact (tendsto_order.mp h0).2 (ε' / 4) hε4
  filter_upwards [hT', hlog, eventually_ge_atTop (Real.exp 1)] with x hx1 hx2 hx3
  have hmain := main_estimate c hc hM hC hη0 hη hκ.le Q hQ hx3
  have hb2 : M * (4 * C * η) ≤ ε' / 4 := by
    have h : 4 * C * η ≤ κ * (4 * C) := by nlinarith [mul_le_mul_of_nonneg_left hηκ hC0]
    exact (mul_le_mul_of_nonneg_left h hM).trans hκb
  have hexp : M * (κ * (4 * C) + (4 * C * η + 2 * C / Real.log x))
      = M * (κ * (4 * C)) + M * (4 * C * η) + M * (2 * C / Real.log x) := by ring
  rw [hexp] at hmain
  rw [Real.dist_eq] at hx1 ⊢
  have h1 := abs_le.mp hmain
  have h2 := abs_lt.mp hx1
  rw [abs_lt]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The Tauberian theorem for prime series: an Abel limit plus the interval bound give convergence
of the partial sums. -/
theorem tauber (c : ℕ → ℝ) (M L C : ℝ) (hc : ∀ p : ℕ, p.Prime → |c p| ≤ M)
    (hC : IntervalBound C)
    (hL : Tendsto (fun s : ℝ => ∑' p : Nat.Primes, c p / (p : ℝ) ^ s) (𝓝[>] 1) (𝓝 L)) :
    Tendsto (fun N : ℕ => ∑ p ∈ Nat.primesBelow N, c p / p) atTop (𝓝 L) := by
  have hS := tendsto_S c M L C hc hC hL
  have h1 : Tendsto (fun N : ℕ => S c (N : ℝ)) atTop (𝓝 L) :=
    hS.comp tendsto_natCast_atTop_atTop
  have h2 : (fun N : ℕ => S c (N : ℝ))
      = fun N : ℕ => ∑ p ∈ Nat.primesBelow (N + 1), c p / p := by
    funext N
    rw [S, Nat.floor_natCast, Nat.primesBelow, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    unfold coef
    split_ifs <;> rfl
  rw [h2] at h1
  exact (tendsto_add_atTop_iff_nat 1).mp h1

end BH

end P2

end tauberian

section rational

open Filter Topology

namespace BH

/-- `n ↦ n ^ (-s)` as a multiplicative map with zero. -/
noncomputable def powHom (s : ℝ) (hs : s ≠ 0) : ℕ →*₀ ℝ where
  toFun n := (n : ℝ) ^ (-s)
  map_zero' := by
    simp only [Nat.cast_zero]
    exact Real.zero_rpow (neg_ne_zero.mpr hs)
  map_one' := by simp
  map_mul' m n := by
    simp only [Nat.cast_mul]
    exact Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)

lemma powHom_apply (s : ℝ) (hs : s ≠ 0) (n : ℕ) : powHom s hs n = (n : ℝ) ^ (-s) := rfl

/-- The Euler product of the zeta series for real `s > 1`. -/
lemma eulerProduct_real {s : ℝ} (hs : 1 < s) :
    HasProd (fun p : Nat.Primes => (1 - (p : ℝ) ^ (-s))⁻¹) (∑' n : ℕ, (n : ℝ) ^ (-s)) := by
  have hs0 : s ≠ 0 := by linarith
  have hsum : Summable (fun n : ℕ => ‖powHom s hs0 n‖) := by
    refine (Real.summable_nat_rpow.mpr (by linarith : -s < -1)).congr (fun n => ?_)
    rw [powHom_apply, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  have h := EulerProduct.eulerProduct_completely_multiplicative_hasProd hsum
  simpa only [powHom_apply] using h

lemma prime_rpow_lt_one {s : ℝ} (hs : 0 < s) (p : Nat.Primes) : (p : ℝ) ^ (-s) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.prop.one_lt) (by linarith)

lemma summable_log_one_sub {s : ℝ} (hs : 1 < s) :
    Summable (fun p : Nat.Primes => Real.log (1 - (p : ℝ) ^ (-s))) := by
  have h1 : Summable (fun p : Nat.Primes => -((p : ℝ) ^ (-s))) :=
    (Nat.Primes.summable_rpow.mpr (by linarith)).neg
  have h2 := Real.summable_log_one_add_of_summable h1
  refine h2.congr (fun p => ?_)
  rw [← sub_eq_add_neg]

/-- The zeta series is the exponential of the sum of the logarithms of its Euler factors. -/
lemma zeta_eq_exp {s : ℝ} (hs : 1 < s) :
    ∑' n : ℕ, (n : ℝ) ^ (-s)
      = Real.exp (∑' p : Nat.Primes, -Real.log (1 - (p : ℝ) ^ (-s))) := by
  have hpos : ∀ p : Nat.Primes, 0 < (1 - (p : ℝ) ^ (-s))⁻¹ := fun p =>
    inv_pos.mpr (sub_pos.mpr (prime_rpow_lt_one (by linarith) p))
  have hlog : ∀ p : Nat.Primes,
      Real.log ((1 - (p : ℝ) ^ (-s))⁻¹) = -Real.log (1 - (p : ℝ) ^ (-s)) :=
    fun p => Real.log_inv _
  have hsum : Summable (fun p : Nat.Primes => Real.log ((1 - (p : ℝ) ^ (-s))⁻¹)) := by
    refine (summable_log_one_sub hs).neg.congr (fun p => ?_)
    exact (hlog p).symm
  have h1 := Real.hasProd_of_hasSum_log hpos hsum.hasSum
  have h2 := (eulerProduct_real hs).unique h1
  rw [h2]
  congr 1
  exact tsum_congr hlog

lemma zeta_real_pos {s : ℝ} (hs : 1 < s) : 0 < ∑' n : ℕ, (n : ℝ) ^ (-s) := by
  rw [zeta_eq_exp hs]
  exact Real.exp_pos _

lemma log_zeta_eq {s : ℝ} (hs : 1 < s) :
    Real.log (∑' n : ℕ, (n : ℝ) ^ (-s)) = ∑' p : Nat.Primes, -Real.log (1 - (p : ℝ) ^ (-s)) := by
  rw [zeta_eq_exp hs, Real.log_exp]

/-- The second-order bound for `-log (1 - t) - t`. -/
lemma abs_neg_log_one_sub_sub_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    |-Real.log (1 - t) - t| ≤ 2 * t ^ 2 := by
  have habs : |t| < 1 := by rw [abs_of_nonneg h0]; linarith
  have h := Real.abs_log_sub_add_sum_range_le habs 1
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one,
    one_add_one_eq_two] at h
  rw [abs_of_nonneg h0] at h
  have h2 : t ^ 2 / (1 - t) ≤ 2 * t ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (sq_nonneg t) (by linarith : (0 : ℝ) ≤ 1 - 2 * t)]
  have h3 : |-Real.log (1 - t) - t| = |t + Real.log (1 - t)| := by
    rw [← abs_neg]; congr 1; ring
  rw [h3]
  exact h.trans h2

/-- The remainder of one Euler factor. -/
noncomputable def rem (s : ℝ) (p : Nat.Primes) : ℝ :=
  -Real.log (1 - (p : ℝ) ^ (-s)) - (p : ℝ) ^ (-s)

lemma prime_rpow_le_half {s : ℝ} (hs : 1 ≤ s) (p : Nat.Primes) : (p : ℝ) ^ (-s) ≤ 1 / 2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast p.prop.two_le
  have h1 : (p : ℝ) ^ (-s) ≤ (p : ℝ) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h3 : (p : ℝ)⁻¹ ≤ 1 / 2 := by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 2) hp2
    rw [one_div]; exact this
  rw [Real.rpow_neg_one] at h1
  exact h1.trans h3

lemma abs_rem_le {s : ℝ} (hs : 1 ≤ s) (p : Nat.Primes) :
    |rem s p| ≤ 2 * (p : ℝ) ^ (-2 : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast p.prop.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast p.prop.one_lt.le
  have ht0 : 0 ≤ (p : ℝ) ^ (-s) := Real.rpow_nonneg hp0.le _
  have ht1 := prime_rpow_le_half hs p
  have h1 := abs_neg_log_one_sub_sub_le ht0 ht1
  have h2 : (p : ℝ) ^ (-s) ≤ (p : ℝ) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  have h3 : ((p : ℝ) ^ (-s)) ^ 2 ≤ ((p : ℝ) ^ (-1 : ℝ)) ^ 2 := pow_le_pow_left₀ ht0 h2 2
  have h4 : ((p : ℝ) ^ (-1 : ℝ)) ^ 2 = (p : ℝ) ^ (-2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
    norm_num
  rw [rem]
  linarith

lemma summable_bound : Summable (fun p : Nat.Primes => 2 * (p : ℝ) ^ (-2 : ℝ)) :=
  (Nat.Primes.summable_rpow.mpr (by norm_num)).mul_left 2

lemma tendsto_rem (p : Nat.Primes) :
    Tendsto (fun s : ℝ => rem s p) (𝓝[>] 1) (𝓝 (rem 1 p)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast p.prop.pos
  have hcont : ContinuousAt (fun s : ℝ => rem s p) 1 := by
    unfold rem
    have h1 : ContinuousAt (fun s : ℝ => (p : ℝ) ^ (-s)) 1 :=
      (Real.continuousAt_const_rpow hp0.ne').comp continuous_neg.continuousAt
    have h2 : (1 : ℝ) - (p : ℝ) ^ (-(1 : ℝ)) ≠ 0 :=
      (sub_pos.mpr (prime_rpow_lt_one one_pos p)).ne'
    exact ((continuousAt_const.sub h1).log h2).neg.sub h1
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

lemma tendsto_tsum_rem :
    Tendsto (fun s : ℝ => ∑' p : Nat.Primes, rem s p) (𝓝[>] 1)
      (𝓝 (∑' p : Nat.Primes, rem 1 p)) := by
  refine tendsto_tsum_of_dominated_convergence summable_bound tendsto_rem ?_
  filter_upwards [self_mem_nhdsWithin] with s hs p
  rw [Real.norm_eq_abs]
  exact abs_rem_le (le_of_lt hs) p

lemma tsum_prime_rpow_eq {s : ℝ} (hs : 1 < s) :
    ∑' p : Nat.Primes, (p : ℝ) ^ (-s)
      = Real.log (∑' n : ℕ, (n : ℝ) ^ (-s)) - ∑' p : Nat.Primes, rem s p := by
  have h1 : Summable (fun p : Nat.Primes => (p : ℝ) ^ (-s)) :=
    Nat.Primes.summable_rpow.mpr (by linarith)
  have h2 : Summable (fun p : Nat.Primes => -Real.log (1 - (p : ℝ) ^ (-s))) :=
    (summable_log_one_sub hs).neg
  have h3 : Summable (fun p : Nat.Primes => rem s p) := h2.sub h1
  rw [log_zeta_eq hs, ← Summable.tsum_sub h2 h3]
  refine tsum_congr (fun p => ?_)
  rw [rem]; ring

/-- The rational case of the Abel limit: `∑ 1 / p ^ s - log (1 / (s - 1))` has a limit as `s`
decreases to `1`. -/
theorem tendsto_prime_zeta :
    ∃ L : ℝ, Tendsto
      (fun s : ℝ => (∑' p : Nat.Primes, 1 / (p : ℝ) ^ s) - Real.log (1 / (s - 1)))
      (𝓝[>] 1) (𝓝 L) := by
  refine ⟨-(∑' p : Nat.Primes, rem 1 p), ?_⟩
  have hz : Tendsto (fun s : ℝ => Real.log ((s - 1) * ∑' n : ℕ, 1 / (n : ℝ) ^ s))
      (𝓝[>] 1) (𝓝 (Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_sub_mul_tsum_nat_rpow
  rw [Real.log_one] at hz
  have h := hz.sub tendsto_tsum_rem
  rw [zero_sub] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs1 : 1 < s := hs
  have hpos : 0 < s - 1 := by linarith
  have E1 : ∑' n : ℕ, 1 / (n : ℝ) ^ s = ∑' n : ℕ, (n : ℝ) ^ (-s) :=
    tsum_congr (fun n => by rw [Real.rpow_neg (Nat.cast_nonneg n), one_div])
  have E2 : ∑' p : Nat.Primes, 1 / (p : ℝ) ^ s = ∑' p : Nat.Primes, (p : ℝ) ^ (-s) :=
    tsum_congr (fun p => by rw [Real.rpow_neg (Nat.cast_nonneg (p : ℕ)), one_div])
  have hZ := zeta_real_pos hs1
  rw [E1, E2, tsum_prime_rpow_eq hs1, Real.log_mul hpos.ne' hZ.ne', one_div, Real.log_inv]
  ring

end BH

end rational

section ideals

open Filter Topology NumberField

namespace BH

-- The ideal counting function is multiplicative on coprime arguments.

/-- Coprime natural numbers generate comaximal principal ideals. -/
theorem mul_span_sup (K : Type) [Field K] [NumberField K] {m n : ℕ} (h : Nat.Coprime m n) :
    Ideal.span {(m : 𝓞 K)} ⊔ Ideal.span {(n : 𝓞 K)} = ⊤ := by
  rw [← Ideal.isCoprime_iff_sup_eq]
  exact (Ideal.isCoprime_span_singleton_iff _ _).mpr (Nat.Coprime.cast h)

/-- An ideal containing `m * n` with `m`, `n` coprime splits as a product. -/
theorem mul_decomp (K : Type) [Field K] [NumberField K] {m n : ℕ} (h : Nat.Coprime m n)
    (I : Ideal (𝓞 K)) (hI : ((m : 𝓞 K) * (n : 𝓞 K)) ∈ I) :
    (I ⊔ Ideal.span {(m : 𝓞 K)}) * (I ⊔ Ideal.span {(n : 𝓞 K)}) = I := by
  apply le_antisymm
  · rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
    refine sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_left) (sup_le Ideal.mul_le_right ?_)
    rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]
    exact hI
  · have h1 : I * (Ideal.span {(m : 𝓞 K)} ⊔ Ideal.span {(n : 𝓞 K)}) = I := by
      rw [mul_span_sup K h, Ideal.mul_top]
    have h2 : I * Ideal.span {(m : 𝓞 K)} ≤
        (I ⊔ Ideal.span {(m : 𝓞 K)}) * (I ⊔ Ideal.span {(n : 𝓞 K)}) := by
      rw [mul_comm I]
      exact Ideal.mul_mono le_sup_right le_sup_left
    have h3 : I * Ideal.span {(n : 𝓞 K)} ≤
        (I ⊔ Ideal.span {(m : 𝓞 K)}) * (I ⊔ Ideal.span {(n : 𝓞 K)}) :=
      Ideal.mul_mono le_sup_left le_sup_right
    calc I = I * (Ideal.span {(m : 𝓞 K)} ⊔ Ideal.span {(n : 𝓞 K)}) := h1.symm
      _ = I * Ideal.span {(m : 𝓞 K)} ⊔ I * Ideal.span {(n : 𝓞 K)} := Ideal.mul_sup _ _ _
      _ ≤ _ := sup_le h2 h3

/-- Arithmetic: recover the factors from divisibility and coprimality. -/
theorem mul_nat_aux {a b m n : ℕ} (h : Nat.Coprime m n) (hab : a * b = m * n)
    (ha : Nat.Coprime a n) (hb : Nat.Coprime b m) : a = m ∧ b = n := by
  have h1 : a ∣ m := ha.dvd_of_dvd_mul_right (hab ▸ Dvd.intro b rfl)
  have h2 : b ∣ n := hb.dvd_of_dvd_mul_left (hab ▸ Dvd.intro_left a rfl)
  have h3 : m ∣ a := (Nat.Coprime.coprime_dvd_right h2 h).dvd_of_dvd_mul_right
    (hab ▸ Dvd.intro n rfl)
  have h4 : n ∣ b := (Nat.Coprime.coprime_dvd_right h1 h.symm).dvd_of_dvd_mul_left
    (hab ▸ Dvd.intro_left m rfl)
  exact ⟨Nat.dvd_antisymm h1 h3, Nat.dvd_antisymm h2 h4⟩

/-- The norm of `I ⊔ (m)` is coprime to `n`. -/
theorem mul_norm_coprime (K : Type) [Field K] [NumberField K] {m n : ℕ} (h : Nat.Coprime m n)
    (I : Ideal (𝓞 K)) :
    Nat.Coprime (Ideal.absNorm (I ⊔ Ideal.span {(m : 𝓞 K)})) n := by
  have h1 : Ideal.absNorm (I ⊔ Ideal.span {(m : 𝓞 K)}) ∣ m ^ Module.finrank ℤ (𝓞 K) := by
    rw [← Ideal.absNorm_span_natCast]
    exact Ideal.absNorm_dvd_absNorm_of_le le_sup_right
  exact Nat.Coprime.coprime_dvd_left h1 (Nat.Coprime.pow_left _ h)

/-- Norms of the two factors. -/
theorem mul_norm (K : Type) [Field K] [NumberField K] {m n : ℕ} (h : Nat.Coprime m n)
    (I : Ideal (𝓞 K)) (hI : Ideal.absNorm I = m * n) :
    Ideal.absNorm (I ⊔ Ideal.span {(m : 𝓞 K)}) = m ∧
      Ideal.absNorm (I ⊔ Ideal.span {(n : 𝓞 K)}) = n := by
  have hmem : ((m : 𝓞 K) * (n : 𝓞 K)) ∈ I := by
    have := Ideal.absNorm_mem I
    rw [hI] at this
    exact_mod_cast this
  have hprod : Ideal.absNorm (I ⊔ Ideal.span {(m : 𝓞 K)}) *
      Ideal.absNorm (I ⊔ Ideal.span {(n : 𝓞 K)}) = m * n := by
    rw [← map_mul, mul_decomp K h I hmem, hI]
  exact mul_nat_aux h hprod (mul_norm_coprime K h I) (mul_norm_coprime K h.symm I)

/-- Recover the first factor from the product. -/
theorem mul_recover (K : Type) [Field K] [NumberField K] {m n : ℕ} (h : Nat.Coprime m n)
    (I₁ I₂ : Ideal (𝓞 K)) (h1 : Ideal.absNorm I₁ = m) (h2 : Ideal.absNorm I₂ = n) :
    I₁ * I₂ ⊔ Ideal.span {(m : 𝓞 K)} = I₁ := by
  have hm : Ideal.span {(m : 𝓞 K)} ≤ I₁ := by
    rw [← h1]
    exact Ideal.span_singleton_absNorm_le I₁
  have hn : Ideal.span {(n : 𝓞 K)} ≤ I₂ := by
    rw [← h2]
    exact Ideal.span_singleton_absNorm_le I₂
  have htop : I₂ ⊔ Ideal.span {(m : 𝓞 K)} = ⊤ := by
    rw [eq_top_iff, ← mul_span_sup K h.symm]
    exact sup_le_sup_right hn _
  rw [Ideal.mul_sup_eq_of_coprime_right htop]
  exact sup_eq_left.mpr hm

/-- The equivalence behind multiplicativity. -/
noncomputable def mul_equiv (K : Type) [Field K] [NumberField K] {m n : ℕ}
    (h : Nat.Coprime m n) :
    {I : Ideal (𝓞 K) // Ideal.absNorm I = m * n} ≃
      {I : Ideal (𝓞 K) // Ideal.absNorm I = m} × {I : Ideal (𝓞 K) // Ideal.absNorm I = n} where
  toFun I := (⟨I.1 ⊔ Ideal.span {(m : 𝓞 K)}, (mul_norm K h I.1 I.2).1⟩,
    ⟨I.1 ⊔ Ideal.span {(n : 𝓞 K)}, (mul_norm K h I.1 I.2).2⟩)
  invFun p := ⟨p.1.1 * p.2.1, by rw [map_mul, p.1.2, p.2.2]⟩
  left_inv I := by
    apply Subtype.ext
    refine mul_decomp K h I.1 ?_
    have := Ideal.absNorm_mem I.1
    rw [I.2] at this
    exact_mod_cast this
  right_inv p := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · exact mul_recover K h p.1.1 p.2.1 p.1.2 p.2.2
    · show p.1.1 * p.2.1 ⊔ Ideal.span {(n : 𝓞 K)} = p.2.1
      rw [mul_comm]
      exact mul_recover K h.symm p.2.1 p.1.1 p.2.2 p.1.2

/-- The number of ideals of norm `n` is multiplicative on coprime arguments. -/
theorem card_norm_mul (K : Type) [Field K] [NumberField K] {m n : ℕ} (h : Nat.Coprime m n) :
    Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m * n} =
      Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} *
        Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := by
  rw [Nat.card_congr (mul_equiv K h), Nat.card_prod]

-- A polynomial bound for the number of ideals of prime power norm.

/-- If `p` divides every member of a multiset of naturals, `p ^ card` divides the product. -/
lemma pow_dvd_prod (p : ℕ) (s : Multiset ℕ) (h : ∀ a ∈ s, p ∣ a) :
    p ^ Multiset.card s ∣ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, Multiset.prod_cons, pow_succ, mul_comm]
    exact mul_dvd_mul (h a (Multiset.mem_cons_self a s))
      (ih fun b hb => h b (Multiset.mem_cons_of_mem hb))

/-- An ideal of norm `p ^ e` is not zero. -/
lemma pow_ne_bot (K : Type) [Field K] [NumberField K] {p e : ℕ} (hp : p.Prime)
    {I : Ideal (𝓞 K)} (hI : Ideal.absNorm I = p ^ e) : I ≠ ⊥ := by
  intro h0
  rw [h0, Ideal.absNorm_bot] at hI
  exact pow_ne_zero e hp.ne_zero hI.symm

/-- Every prime factor of an ideal of norm `p ^ e` has norm divisible by `p`. -/
lemma pow_dvd_absNorm_factor (K : Type) [Field K] [NumberField K] {p e : ℕ} (hp : p.Prime)
    {I P : Ideal (𝓞 K)} (hI : Ideal.absNorm I = p ^ e)
    (hP : P ∈ UniqueFactorizationMonoid.normalizedFactors I) : p ∣ Ideal.absNorm P := by
  obtain ⟨hPp, hle⟩ := (Ideal.mem_normalizedFactors_iff (pow_ne_bot K hp hI)).mp hP
  have hd : Ideal.absNorm P ∣ p ^ e := hI ▸ Ideal.absNorm_dvd_absNorm_of_le hle
  obtain ⟨f, -, hf⟩ := (Nat.dvd_prime_pow hp).mp hd
  rcases Nat.eq_zero_or_pos f with rfl | hfpos
  · rw [pow_zero, Ideal.absNorm_eq_one_iff] at hf
    exact absurd hf hPp.ne_top
  · rw [hf]
    exact dvd_pow_self p hfpos.ne'

/-- An ideal of norm `p ^ e` has at most `e` prime factors, counted with multiplicity. -/
lemma pow_card_factors_le (K : Type) [Field K] [NumberField K] {p e : ℕ} (hp : p.Prime)
    {I : Ideal (𝓞 K)} (hI : Ideal.absNorm I = p ^ e) :
    Multiset.card (UniqueFactorizationMonoid.normalizedFactors I) ≤ e := by
  have h1 : p ^ Multiset.card ((UniqueFactorizationMonoid.normalizedFactors I).map Ideal.absNorm) ∣
      ((UniqueFactorizationMonoid.normalizedFactors I).map Ideal.absNorm).prod :=
    pow_dvd_prod p _ (by
      intro a ha
      obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp ha
      exact pow_dvd_absNorm_factor K hp hI hP)
  rw [Multiset.card_map, ← map_multiset_prod,
    Ideal.prod_normalizedFactors_eq_self (pow_ne_bot K hp hI), hI] at h1
  exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp h1

/-- Every prime factor of an ideal of norm `p ^ e` is a prime factor of the ideal `(p)`. -/
lemma pow_mem_factors_span (K : Type) [Field K] [NumberField K] {p e : ℕ} (hp : p.Prime)
    {I P : Ideal (𝓞 K)} (hI : Ideal.absNorm I = p ^ e)
    (hP : P ∈ UniqueFactorizationMonoid.normalizedFactors I) :
    P ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 K)}) := by
  obtain ⟨hPp, hle⟩ := (Ideal.mem_normalizedFactors_iff (pow_ne_bot K hp hI)).mp hP
  have hd : Ideal.absNorm P ∣ p ^ e := hI ▸ Ideal.absNorm_dvd_absNorm_of_le hle
  obtain ⟨f, -, hf⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hmem : ((p ^ f : ℕ) : 𝓞 K) ∈ P := hf ▸ Ideal.absNorm_mem P
  rw [Nat.cast_pow] at hmem
  have hpP : (p : 𝓞 K) ∈ P := hPp.mem_of_pow_mem f hmem
  have hs0 : Ideal.span {(p : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.ne_zero
  exact (Ideal.mem_normalizedFactors_iff hs0).mpr
    ⟨hPp, (Ideal.span_singleton_le_iff_mem _).mpr hpP⟩

/-- The number of ideals of norm `p ^ e` is bounded by a polynomial in `e`, uniformly in `p`. -/
theorem card_norm_prime_pow_le (K : Type) [Field K] [NumberField K] (p : ℕ) (hp : p.Prime)
    (e : ℕ) :
    Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ e} ≤ (e + 1) ^ Module.finrank ℚ K := by
  classical
  let T : Finset (Ideal (𝓞 K)) :=
    (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 K)})).toFinset
  have hTcard : T.card ≤ Module.finrank ℚ K := by
    refine (Multiset.toFinset_card_le _).trans ?_
    exact pow_card_factors_le K hp (by rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank])
  let φ : {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ e} → (T → Fin (e + 1)) :=
    fun I P => ⟨Multiset.count (P : Ideal (𝓞 K)) (UniqueFactorizationMonoid.normalizedFactors I.1),
      Nat.lt_succ_of_le ((Multiset.count_le_card _ _).trans (pow_card_factors_le K hp I.2))⟩
  have hφ : Function.Injective φ := by
    rintro ⟨I, hI⟩ ⟨J, hJ⟩ h
    have hcount : ∀ P : Ideal (𝓞 K),
        Multiset.count P (UniqueFactorizationMonoid.normalizedFactors I) =
          Multiset.count P (UniqueFactorizationMonoid.normalizedFactors J) := by
      intro P
      by_cases hPT : P ∈ T
      · exact congrArg Fin.val (congrFun h ⟨P, hPT⟩)
      · rw [Multiset.count_eq_zero_of_notMem, Multiset.count_eq_zero_of_notMem]
        · intro hP
          exact hPT (Multiset.mem_toFinset.mpr (pow_mem_factors_span K hp hJ hP))
        · intro hP
          exact hPT (Multiset.mem_toFinset.mpr (pow_mem_factors_span K hp hI hP))
    have hnf : UniqueFactorizationMonoid.normalizedFactors I =
        UniqueFactorizationMonoid.normalizedFactors J := Multiset.ext.mpr hcount
    apply Subtype.ext
    show I = J
    rw [← Ideal.prod_normalizedFactors_eq_self (pow_ne_bot K hp hI), hnf,
      Ideal.prod_normalizedFactors_eq_self (pow_ne_bot K hp hJ)]
  calc Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ e}
      ≤ Nat.card (T → Fin (e + 1)) := Nat.card_le_card_of_injective φ hφ
    _ = (e + 1) ^ T.card := by
        rw [Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
          Fintype.card_coe]
    _ ≤ (e + 1) ^ Module.finrank ℚ K := Nat.pow_le_pow_right (Nat.succ_pos e) hTcard

-- A lemma on power series with polynomially bounded coefficients.

lemma summable_bnd (d : ℕ) : Summable (fun e : ℕ => ((e : ℝ) + 1) ^ d * (1 / 2 : ℝ) ^ e) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one d (r := (1 / 2 : ℝ)) (by norm_num)
  have h1 := ((summable_nat_add_iff 1).mpr h).mul_left 2
  refine h1.congr fun e => ?_
  push_cast
  rw [pow_succ]
  ring

lemma summable_bnd3 (d : ℕ) : Summable (fun e : ℕ => ((e : ℝ) + 3) ^ d * (1 / 2 : ℝ) ^ e) := by
  have h1 := ((summable_nat_add_iff 2).mpr (summable_bnd d)).mul_left 4
  refine h1.congr fun e => ?_
  push_cast
  have h3 : (e : ℝ) + 2 + 1 = (e : ℝ) + 3 := by ring
  rw [pow_add, h3]
  ring

/-- The constant bounding the tail of the power series from the second term on. -/
noncomputable def Dc (d : ℕ) : ℝ := ∑' e : ℕ, ((e : ℝ) + 3) ^ d * (1 / 2 : ℝ) ^ e

lemma Dc_nonneg (d : ℕ) : 0 ≤ Dc d := tsum_nonneg (fun _ => by positivity)

/-- The constant in the second-order bound. -/
noncomputable def Mc (d : ℕ) : ℝ := Dc d + ((2 : ℝ) ^ d + Dc d) ^ 2

lemma Mc_nonneg (d : ℕ) : 0 ≤ Mc d := add_nonneg (Dc_nonneg d) (sq_nonneg _)

/-- The power series with coefficients `c`. -/
noncomputable def PS (c : ℕ → ℝ) (x : ℝ) : ℝ := ∑' e : ℕ, c e * x ^ e

section powerSeries

variable {c : ℕ → ℝ} {d : ℕ} {x : ℝ}

lemma norm_term_le (hc0 : ∀ e, 0 ≤ c e) (hc : ∀ e, c e ≤ ((e : ℝ) + 1) ^ d)
    (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (e : ℕ) :
    ‖c e * x ^ e‖ ≤ ((e : ℝ) + 1) ^ d * (1 / 2 : ℝ) ^ e := by
  rw [Real.norm_of_nonneg (mul_nonneg (hc0 e) (pow_nonneg hx0 e))]
  exact mul_le_mul (hc e) (pow_le_pow_left₀ hx0 hx e) (pow_nonneg hx0 e) (by positivity)

lemma summable_PS (hc0 : ∀ e, 0 ≤ c e) (hc : ∀ e, c e ≤ ((e : ℝ) + 1) ^ d)
    (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) : Summable (fun e : ℕ => c e * x ^ e) :=
  Summable.of_norm_bounded (summable_bnd d) (norm_term_le hc0 hc hx0 hx)

lemma PS_eq (hc1 : c 0 = 1) (hc0 : ∀ e, 0 ≤ c e) (hc : ∀ e, c e ≤ ((e : ℝ) + 1) ^ d)
    (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    PS c x = 1 + c 1 * x + ∑' e : ℕ, c (e + 2) * x ^ (e + 2) := by
  have hs := summable_PS hc0 hc hx0 hx
  have h := hs.sum_add_tsum_nat_add 2
  rw [PS, ← h, Finset.sum_range_succ, Finset.sum_range_one]
  simp [hc1]

lemma rem_nonneg (hc0 : ∀ e, 0 ≤ c e) (hx0 : 0 ≤ x) :
    0 ≤ ∑' e : ℕ, c (e + 2) * x ^ (e + 2) :=
  tsum_nonneg (fun _ => mul_nonneg (hc0 _) (pow_nonneg hx0 _))

lemma rem_le (hc0 : ∀ e, 0 ≤ c e) (hc : ∀ e, c e ≤ ((e : ℝ) + 1) ^ d)
    (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    ∑' e : ℕ, c (e + 2) * x ^ (e + 2) ≤ Dc d * x ^ 2 := by
  have hs := summable_PS hc0 hc hx0 hx
  have h2 : Summable (fun e : ℕ => c (e + 2) * x ^ (e + 2)) := (summable_nat_add_iff 2).mpr hs
  have h3 : Summable (fun e : ℕ => ((e : ℝ) + 3) ^ d * (1 / 2 : ℝ) ^ e * x ^ 2) :=
    (summable_bnd3 d).mul_right _
  rw [Dc, ← tsum_mul_right]
  refine Summable.tsum_le_tsum (fun e => ?_) h2 h3
  have h4 : c (e + 2) ≤ ((e : ℝ) + 3) ^ d := by
    have h5 := hc (e + 2)
    have h6 : ((e + 2 : ℕ) : ℝ) + 1 = (e : ℝ) + 3 := by push_cast; ring
    rw [h6] at h5
    exact h5
  have h7 : x ^ e ≤ (1 / 2 : ℝ) ^ e := pow_le_pow_left₀ hx0 hx e
  rw [pow_add]
  calc c (e + 2) * (x ^ e * x ^ 2)
      ≤ ((e : ℝ) + 3) ^ d * ((1 / 2 : ℝ) ^ e * x ^ 2) :=
        mul_le_mul h4 (mul_le_mul_of_nonneg_right h7 (sq_nonneg x))
          (mul_nonneg (pow_nonneg hx0 e) (sq_nonneg x)) (by positivity)
    _ = ((e : ℝ) + 3) ^ d * (1 / 2 : ℝ) ^ e * x ^ 2 := by ring

lemma one_le_PS (hc1 : c 0 = 1) (hc0 : ∀ e, 0 ≤ c e) (hc : ∀ e, c e ≤ ((e : ℝ) + 1) ^ d)
    (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) : 1 ≤ PS c x := by
  rw [PS_eq hc1 hc0 hc hx0 hx]
  have h1 := rem_nonneg (c := c) hc0 hx0
  have h2 := mul_nonneg (hc0 1) hx0
  linarith

/-- The logarithm of the power series is its linear term up to a second-order error, with a
constant that depends only on the degree of the bound on the coefficients. -/
lemma abs_log_PS_sub_le (hc1 : c 0 = 1) (hc0 : ∀ e, 0 ≤ c e)
    (hc : ∀ e, c e ≤ ((e : ℝ) + 1) ^ d) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    |Real.log (PS c x) - c 1 * x| ≤ Mc d * x ^ 2 := by
  have hPS := PS_eq hc1 hc0 hc hx0 hx
  have hr0 := rem_nonneg (c := c) hc0 hx0
  have hrD := rem_le hc0 hc hx0 hx
  have hD0 := Dc_nonneg d
  have hc1' : c 1 ≤ (2 : ℝ) ^ d := by
    have h := hc 1
    have h2 : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
    rw [h2] at h
    exact h
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ∑' e : ℕ, c (e + 2) * x ^ (e + 2) := ⟨_, rfl⟩
  rw [← hr] at hPS hr0 hrD
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = c 1 * x + r := ⟨_, rfl⟩
  have hc1x : 0 ≤ c 1 * x := mul_nonneg (hc0 1) hx0
  have hu0 : 0 ≤ u := by linarith
  have hx2 : x ^ 2 ≤ x := by nlinarith
  have huB : u ≤ ((2 : ℝ) ^ d + Dc d) * x := by
    have h1 := mul_le_mul_of_nonneg_right hc1' hx0
    have h2 := mul_le_mul_of_nonneg_left hx2 hD0
    linarith
  have h1u : 0 < 1 + u := by linarith
  have hup : Real.log (1 + u) ≤ u := by
    have h := Real.log_le_sub_one_of_pos h1u
    linarith
  have hlo : u - u ^ 2 ≤ Real.log (1 + u) := by
    have h1 := Real.one_sub_inv_le_log_of_pos h1u
    have h2 : u - u ^ 2 ≤ 1 - (1 + u)⁻¹ := by
      have h3 : (1 : ℝ) - (1 + u)⁻¹ = u / (1 + u) := by
        field_simp
        ring
      rw [h3, le_div_iff₀ h1u]
      nlinarith [pow_nonneg hu0 3]
    linarith
  have hu2 : u ^ 2 ≤ ((2 : ℝ) ^ d + Dc d) ^ 2 * x ^ 2 := by
    have h := pow_le_pow_left₀ hu0 huB 2
    rw [mul_pow] at h
    exact h
  have hM : Mc d * x ^ 2 = Dc d * x ^ 2 + ((2 : ℝ) ^ d + Dc d) ^ 2 * x ^ 2 := by
    rw [Mc]
    ring
  have hDx : 0 ≤ Dc d * x ^ 2 := mul_nonneg hD0 (sq_nonneg x)
  have hBx : 0 ≤ ((2 : ℝ) ^ d + Dc d) ^ 2 * x ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg x)
  have hE : PS c x = 1 + u := by rw [hPS, hu]; ring
  rw [hE, abs_le, hM]
  constructor <;> linarith

lemma tendsto_PS {α : Type} {l : Filter α} (hc0 : ∀ e, 0 ≤ c e)
    (hc : ∀ e, c e ≤ ((e : ℝ) + 1) ^ d) {y : α → ℝ} {y0 : ℝ} (hy : Tendsto y l (𝓝 y0))
    (hb : ∀ᶠ a in l, 0 ≤ y a ∧ y a ≤ 1 / 2) :
    Tendsto (fun a => PS c (y a)) l (𝓝 (PS c y0)) := by
  refine tendsto_tsum_of_dominated_convergence (summable_bnd d)
    (fun e => (hy.pow e).const_mul (c e)) ?_
  filter_upwards [hb] with a ha e
  exact norm_term_le hc0 hc ha.1 ha.2 e

end powerSeries

-- The Dirichlet series of the ideal counting function.

section numberField

variable (K : Type) [Field K] [NumberField K]

/-- The number of ideals of norm `n`. -/
noncomputable def cnt (n : ℕ) : ℕ := Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}

lemma cnt_one : cnt K 1 = 1 := by
  unfold cnt
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨⟨⊤, by simp⟩⟩⟩
  rw [Ideal.absNorm_eq_one_iff.mp a.2, Ideal.absNorm_eq_one_iff.mp b.2]

/-- The terms of the Dirichlet series, as real numbers. -/
noncomputable def dterm (s : ℝ) (n : ℕ) : ℝ := (cnt K n : ℝ) * (n : ℝ) ^ (-s)

lemma dterm_nonneg (s : ℝ) (n : ℕ) : 0 ≤ dterm K s n :=
  mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

lemma dterm_zero {s : ℝ} (hs : s ≠ 0) : dterm K s 0 = 0 := by
  simp [dterm, Real.zero_rpow (neg_ne_zero.mpr hs)]

lemma dterm_one (s : ℝ) : dterm K s 1 = 1 := by
  simp [dterm, cnt_one]

lemma dterm_mul (s : ℝ) {m n : ℕ} (h : Nat.Coprime m n) :
    dterm K s (m * n) = dterm K s m * dterm K s n := by
  unfold dterm cnt
  rw [card_norm_mul K h, Nat.cast_mul, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
  ring

lemma term_eq {s : ℝ} (hs : s ≠ 0) (n : ℕ) :
    LSeries.term (fun n => ((cnt K n : ℕ) : ℂ)) (s : ℂ) n = ((dterm K s n : ℝ) : ℂ) := by
  rw [LSeries.term_def]
  split_ifs with h
  · subst h
    simp [dterm_zero K hs]
  · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [dterm, Complex.ofReal_mul, Complex.ofReal_natCast, Real.rpow_neg hn, Complex.ofReal_inv,
      Complex.ofReal_cpow hn, Complex.ofReal_natCast, div_eq_mul_inv]

lemma dedekindZeta_eq {s : ℝ} (hs : s ≠ 0) :
    dedekindZeta K (s : ℂ) = ((∑' n : ℕ, dterm K s n : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum, dedekindZeta, LSeries]
  exact tsum_congr (term_eq K hs)

open Ideal in
lemma tendsto_sum_cnt_div :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (cnt K k : ℝ)) / (n : ℝ)) atTop
      (𝓝 (dedekindZeta_residue K)) := by
  unfold cnt
  refine ((Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
  simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
  congr
  rw [← add_left_inj 1, ← card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // absNorm I = 0} by simp [Ideal.absNorm_eq_zero_iff],
    Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
    ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ ↦ finite_setOfPred_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

lemma summable_dterm {s : ℝ} (hs : 1 < s) : Summable (dterm K s) := by
  have h1 : LSeriesSummable (fun n => (((cnt K n : ℕ) : ℝ) : ℂ)) (s : ℂ) := by
    refine LSeriesSummable_of_sum_norm_bigO_and_nonneg ?_ (fun n => Nat.cast_nonneg _)
      zero_le_one (by simpa using hs)
    exact Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow
      (a := dedekindZeta_residue K) (by simpa using tendsto_sum_cnt_div K)
  have h2 : Summable (fun n : ℕ => ((dterm K s n : ℝ) : ℂ)) := by
    refine Summable.congr h1 (fun n => ?_)
    rw [← term_eq K (by linarith : s ≠ 0) n]
    simp
  exact Complex.summable_ofReal.mp h2

lemma tendsto_sub_one_mul_zeta :
    Tendsto (fun s : ℝ => (s - 1) * ∑' n : ℕ, dterm K s n) (𝓝[>] 1)
      (𝓝 (dedekindZeta_residue K)) := by
  have h := tendsto_sub_one_mul_dedekindZeta_nhdsGT K
  have h2 := (Complex.continuous_re.tendsto _).comp h
  rw [Complex.ofReal_re] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs1 : (1 : ℝ) < s := hs
  have hs0 : s ≠ 0 := by linarith
  rw [Function.comp_apply, dedekindZeta_eq K hs0, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_mul, Complex.ofReal_re]

-- The Euler factors.

/-- The coefficients of the Euler factor at `p`. -/
noncomputable def cp (p : ℕ) (e : ℕ) : ℝ := (cnt K (p ^ e) : ℝ)

lemma cp_zero (p : ℕ) : cp K p 0 = 1 := by
  simp [cp, cnt_one]

lemma cp_one (p : ℕ) : cp K p 1 = (cnt K p : ℝ) := by
  simp [cp]

lemma cp_nonneg (p : ℕ) (e : ℕ) : 0 ≤ cp K p e := Nat.cast_nonneg _

lemma cp_le {p : ℕ} (hp : p.Prime) (e : ℕ) :
    cp K p e ≤ ((e : ℝ) + 1) ^ Module.finrank ℚ K := by
  have h := card_norm_prime_pow_le K p hp e
  unfold cp cnt
  exact_mod_cast h

/-- The variable of the Euler factor at `p`. -/
noncomputable def xs (s : ℝ) (p : ℕ) : ℝ := (p : ℝ) ^ (-s)

lemma xs_nonneg (s : ℝ) (p : ℕ) : 0 ≤ xs s p := Real.rpow_nonneg (Nat.cast_nonneg p) _

lemma xs_le_inv {s : ℝ} (hs : 1 ≤ s) {p : ℕ} (hp : p.Prime) : xs s p ≤ (p : ℝ)⁻¹ := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have h1 : (p : ℝ) ^ (-s) ≤ (p : ℝ) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  rw [Real.rpow_neg_one] at h1
  exact h1

lemma xs_le_half {s : ℝ} (hs : 1 ≤ s) {p : ℕ} (hp : p.Prime) : xs s p ≤ 1 / 2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h3 : (p : ℝ)⁻¹ ≤ 1 / 2 := by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 2) hp2
    rw [one_div]
    exact this
  exact (xs_le_inv hs hp).trans h3

lemma xs_sq_le {s : ℝ} (hs : 1 ≤ s) {p : ℕ} (hp : p.Prime) :
    xs s p ^ 2 ≤ (p : ℝ) ^ (-2 : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h1 := pow_le_pow_left₀ (xs_nonneg s p) (xs_le_inv hs hp) 2
  have h2 : ((p : ℝ)⁻¹) ^ 2 = (p : ℝ) ^ (-2 : ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
    norm_num
  rw [h2] at h1
  exact h1

lemma dterm_prime_pow (s : ℝ) (p : ℕ) (e : ℕ) :
    dterm K s (p ^ e) = cp K p e * xs s p ^ e := by
  unfold dterm cp xs
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  congr 1
  rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp0, mul_comm (e : ℝ) (-s),
    Real.rpow_mul hp0, Real.rpow_natCast]

/-- The logarithm of the Euler factor at `p` minus its linear term. -/
noncomputable def Gp (s : ℝ) (p : ℕ) : ℝ :=
  Real.log (PS (cp K p) (xs s p)) - (cnt K p : ℝ) * xs s p

lemma abs_Gp_le {s : ℝ} (hs : 1 ≤ s) {p : ℕ} (hp : p.Prime) :
    |Gp K s p| ≤ Mc (Module.finrank ℚ K) * (p : ℝ) ^ (-2 : ℝ) := by
  have h := abs_log_PS_sub_le (cp_zero K p) (cp_nonneg K p) (cp_le K hp) (xs_nonneg s p)
    (xs_le_half hs hp)
  rw [cp_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (xs_sq_le hs hp) (Mc_nonneg _))

lemma tendsto_xs (p : ℕ) (hp : p.Prime) :
    Tendsto (fun s : ℝ => xs s p) (𝓝[>] 1) (𝓝 (xs 1 p)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hcont : ContinuousAt (fun s : ℝ => (p : ℝ) ^ (-s)) 1 :=
    (Real.continuousAt_const_rpow hp0.ne').comp continuous_neg.continuousAt
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

lemma tendsto_Gp {p : ℕ} (hp : p.Prime) :
    Tendsto (fun s : ℝ => Gp K s p) (𝓝[>] 1) (𝓝 (Gp K 1 p)) := by
  have hx := tendsto_xs p hp
  have hb : ∀ᶠ s : ℝ in 𝓝[>] 1, 0 ≤ xs s p ∧ xs s p ≤ 1 / 2 := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact ⟨xs_nonneg s p, xs_le_half (le_of_lt hs) hp⟩
  have hPS := tendsto_PS (cp_nonneg K p) (cp_le K hp) hx hb
  have hpos : PS (cp K p) (xs 1 p) ≠ 0 := by
    have h := one_le_PS (cp_zero K p) (cp_nonneg K p) (cp_le K hp) (xs_nonneg 1 p)
      (xs_le_half le_rfl hp)
    linarith
  exact (hPS.log hpos).sub (hx.const_mul _)

lemma summable_Mc_bound :
    Summable (fun p : Nat.Primes => Mc (Module.finrank ℚ K) * (p : ℝ) ^ (-2 : ℝ)) :=
  (Nat.Primes.summable_rpow.mpr (by norm_num)).mul_left _

lemma summable_Gp {s : ℝ} (hs : 1 ≤ s) : Summable (fun p : Nat.Primes => Gp K s p) :=
  Summable.of_norm_bounded (summable_Mc_bound K) (fun p => by
    rw [Real.norm_eq_abs]
    exact abs_Gp_le K hs p.prop)

lemma tendsto_tsum_Gp :
    Tendsto (fun s : ℝ => ∑' p : Nat.Primes, Gp K s p) (𝓝[>] 1)
      (𝓝 (∑' p : Nat.Primes, Gp K 1 p)) := by
  refine tendsto_tsum_of_dominated_convergence (summable_Mc_bound K)
    (fun p => tendsto_Gp K p.prop) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs p
  rw [Real.norm_eq_abs]
  exact abs_Gp_le K (le_of_lt hs) p.prop

lemma summable_cnt_xs {s : ℝ} (hs : 1 < s) :
    Summable (fun p : Nat.Primes => (cnt K p : ℝ) * xs s p) := by
  have h1 : Summable (fun p : Nat.Primes => (2 : ℝ) ^ Module.finrank ℚ K * (p : ℝ) ^ (-s)) :=
    (Nat.Primes.summable_rpow.mpr (by linarith)).mul_left _
  refine Summable.of_nonneg_of_le (fun p => mul_nonneg (Nat.cast_nonneg _) (xs_nonneg s p))
    (fun p => ?_) h1
  have h2 := cp_le K p.prop 1
  rw [cp_one] at h2
  have h3 : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
  rw [h3] at h2
  exact mul_le_mul_of_nonneg_right h2 (xs_nonneg s p)

lemma hasProd_PS {s : ℝ} (hs : 1 < s) :
    HasProd (fun p : Nat.Primes => PS (cp K p) (xs s p)) (∑' n : ℕ, dterm K s n) := by
  have h := EulerProduct.eulerProduct_hasProd (f := dterm K s) (dterm_one K s)
    (fun {m n} hmn => dterm_mul K s hmn) (summable_dterm K hs).norm
    (dterm_zero K (by linarith))
  have e : (fun p : Nat.Primes => ∑' e : ℕ, dterm K s ((p : ℕ) ^ e))
      = fun p : Nat.Primes => PS (cp K p) (xs s p) :=
    funext fun p => tsum_congr (dterm_prime_pow K s p)
  rw [← e]
  exact h

lemma log_PS_eq (s : ℝ) (p : ℕ) :
    Real.log (PS (cp K p) (xs s p)) = Gp K s p + (cnt K p : ℝ) * xs s p := by
  rw [Gp]
  ring

lemma log_dedekind_eq {s : ℝ} (hs : 1 < s) :
    Real.log (∑' n : ℕ, dterm K s n)
      = ∑' p : Nat.Primes, Gp K s p + ∑' p : Nat.Primes, (cnt K p : ℝ) * xs s p := by
  have hG := summable_Gp K hs.le
  have hC := summable_cnt_xs K hs
  have hpos : ∀ p : Nat.Primes, 0 < PS (cp K p) (xs s p) := fun p => by
    have h := one_le_PS (cp_zero K p) (cp_nonneg K p) (cp_le K p.prop) (xs_nonneg s p)
      (xs_le_half hs.le p.prop)
    linarith
  have hsum : Summable (fun p : Nat.Primes => Real.log (PS (cp K p) (xs s p))) := by
    refine (hG.add hC).congr (fun p => ?_)
    exact (log_PS_eq K s p).symm
  have h1 := Real.hasProd_of_hasSum_log hpos hsum.hasSum
  have h2 := (hasProd_PS K hs).unique h1
  rw [h2, Real.log_exp, ← Summable.tsum_add hG hC]
  exact tsum_congr (fun p => log_PS_eq K s p)

/-- The number field case of the Abel limit: `∑ a_K(p) / p ^ s - log (1 / (s - 1))` has a limit
as `s` decreases to `1`. -/
theorem tendsto_ideal_prime_series :
    ∃ L : ℝ, Tendsto
      (fun s : ℝ => (∑' p : Nat.Primes,
        (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = (p : ℕ)} : ℝ) / (p : ℝ) ^ s)
          - Real.log (1 / (s - 1)))
      (𝓝[>] 1) (𝓝 L) := by
  refine ⟨Real.log (dedekindZeta_residue K) - ∑' p : Nat.Primes, Gp K 1 p, ?_⟩
  have hz : Tendsto (fun s : ℝ => Real.log ((s - 1) * ∑' n : ℕ, dterm K s n))
      (𝓝[>] 1) (𝓝 (Real.log (dedekindZeta_residue K))) :=
    (tendsto_sub_one_mul_zeta K).log (dedekindZeta_residue_ne_zero K)
  refine (hz.sub (tendsto_tsum_Gp K)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs1 : 1 < s := hs
  have hpos : 0 < s - 1 := by linarith
  have hZ : 0 < ∑' n : ℕ, dterm K s n := by
    rw [(hasProd_PS K hs1).unique (Real.hasProd_of_hasSum_log (f := fun p : Nat.Primes =>
      PS (cp K p) (xs s p)) (fun p => by
        have h := one_le_PS (cp_zero K p) (cp_nonneg K p) (cp_le K p.prop) (xs_nonneg s p)
          (xs_le_half hs1.le p.prop)
        linarith) ((summable_Gp K hs1.le).add (summable_cnt_xs K hs1) |>.congr
          (fun p => (log_PS_eq K s p).symm)).hasSum)]
    exact Real.exp_pos _
  have E2 : ∑' p : Nat.Primes,
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = (p : ℕ)} : ℝ) / (p : ℝ) ^ s
        = ∑' p : Nat.Primes, (cnt K p : ℝ) * xs s p :=
    tsum_congr (fun p => by
      rw [xs, Real.rpow_neg (Nat.cast_nonneg (p : ℕ)), div_eq_mul_inv, cnt])
  rw [E2, Real.log_mul hpos.ne' hZ.ne', log_dedekind_eq K hs1, one_div, Real.log_inv]
  ring

end numberField

end BH

end ideals

section kummer

open Polynomial NumberField

namespace BH

/-- The number of roots of `f` modulo `p`. -/
noncomputable def rootCount (f : ℤ[X]) (p : ℕ) : ℕ :=
  {n : ZMod p | (f.map (Int.castRingHom (ZMod p))).eval n = 0}.ncard

/-- If `θ` generates `K` over `ℚ`, the conductor of `ℤ[θ]` in `𝓞 K` is not zero. -/
theorem kd_conductor_ne_bot (K : Type) [Field K] [NumberField K] (θ : 𝓞 K)
    (hθ : IntermediateField.adjoin ℚ {(θ : K)} = ⊤) : conductor ℤ θ ≠ ⊥ := by
  have hx : Algebra.adjoin ℚ {algebraMap (𝓞 K) K θ} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (IsAlgebraic.of_finite ℚ _)]
    change (IntermediateField.adjoin ℚ {(θ : K)}).toSubalgebra = ⊤
    rw [hθ, IntermediateField.top_toSubalgebra]
  have hAx : IsIntegral ℤ θ := θ.isIntegral
  have hne₁ : aeval (algebraMap (𝓞 K) K θ)
      (derivative (minpoly ℚ (algebraMap (𝓞 K) K θ))) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable ℚ _).aeval_derivative_ne_zero (minpoly.aeval _ _)
  have hne : algebraMap (𝓞 K) K (aeval θ (derivative (minpoly ℤ θ))) ≠ 0 := by
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions ℚ K hAx, derivative_map,
      aeval_map_algebraMap, aeval_algebraMap_apply] at hne₁
  intro h
  have key := conductor_mul_differentIdeal ℤ ℚ K θ hx
  rw [h, Ideal.bot_mul] at key
  have h0 : aeval θ (derivative (minpoly ℤ θ)) = 0 :=
    Ideal.span_singleton_eq_bot.mp key.symm
  exact hne (by rw [h0, map_zero])

theorem exponent_ne_zero (K : Type) [Field K] [NumberField K] (θ : 𝓞 K)
    (hθ : IntermediateField.adjoin ℚ {(θ : K)} = ⊤) : RingOfIntegers.exponent θ ≠ 0 := by
  have h := kd_conductor_ne_bot K θ hθ
  have h1 : Ideal.absNorm (conductor ℤ θ) ≠ 0 := by
    rwa [Ne, Ideal.absNorm_eq_zero_iff]
  intro h0
  have h2 := Int.absNorm_under_dvd_absNorm (conductor ℤ θ)
  rw [RingOfIntegers.exponent] at h0
  rw [h0, zero_dvd_iff] at h2
  exact h1 h2

/-- An ideal has norm `p` exactly when it is a prime over `p` of inertia degree one. -/
theorem kd_absNorm_eq_iff (K : Type) [Field K] [NumberField K] (p : ℕ) (hp : p.Prime)
    (I : Ideal (𝓞 K)) :
    Ideal.absNorm I = p ↔
      (I ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K) ∧ I.inertiaDeg ℤ = 1) := by
  have := Fact.mk hp
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  constructor
  · intro h
    have hI : (Ideal.absNorm I).Prime := h ▸ hp
    have hprime : I.IsPrime :=
      Ideal.isPrime_of_irreducible_absNorm ((Nat.irreducible_iff_nat_prime _).mpr hI)
    have hover : I.LiesOver (Ideal.span {(p : ℤ)}) :=
      ⟨by rw [← h]; exact Ideal.span_singleton_absNorm hI⟩
    have := hprime
    have := hover
    have : I.IsMaximal := Ideal.isMaximal_of_mem_primesOver ⟨hprime, hover⟩
    refine ⟨⟨hprime, hover⟩, ?_⟩
    have h2 := Ideal.absNorm_eq_pow_inertiaDeg' I hp
    rw [Ideal.inertiaDeg'_eq_inertiaDeg, h] at h2
    exact Nat.pow_right_injective hp.two_le (by simpa using h2.symm)
  · rintro ⟨⟨hprime, hover⟩, hf⟩
    have := hprime
    have := hover
    have : I.IsMaximal := Ideal.isMaximal_of_mem_primesOver ⟨hprime, hover⟩
    have h2 := Ideal.absNorm_eq_pow_inertiaDeg' I hp
    rw [Ideal.inertiaDeg'_eq_inertiaDeg, hf, pow_one] at h2
    exact h2

/-- Monic irreducible factors of degree one of the minimal polynomial modulo `p` correspond to
its roots modulo `p`. -/
theorem kd_card_factors (K : Type) [Field K] [NumberField K] (θ : 𝓞 K) (p : ℕ)
    [Fact p.Prime] :
    Nat.card {Q : RingOfIntegers.monicFactorsMod θ p // natDegree Q.1 = 1} =
      rootCount (minpoly ℤ θ) p := by
  have h₀ : map (Int.castRingHom (ZMod p)) (minpoly ℤ θ) ≠ 0 :=
    map_monic_ne_zero (minpoly.monic θ.isIntegral)
  have hmem : ∀ Q : (ZMod p)[X], Q ∈ RingOfIntegers.monicFactorsMod θ p ↔
      Irreducible Q ∧ Q.Monic ∧ Q ∣ map (Int.castRingHom (ZMod p)) (minpoly ℤ θ) := by
    intro Q
    rw [Multiset.mem_toFinset]
    exact Polynomial.mem_normalizedFactors_iff h₀
  rw [rootCount, ← Nat.card_coe_set_eq]
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun r =>
    ⟨⟨X - C r.1, (hmem _).mpr ⟨irreducible_X_sub_C _, monic_X_sub_C _,
      dvd_iff_isRoot.mpr r.2⟩⟩, natDegree_X_sub_C _⟩) ⟨?_, ?_⟩)
  · intro r s h
    have h1 : (X - C r.1 : (ZMod p)[X]) = X - C s.1 :=
      congrArg (fun Q => (Q.1.1 : (ZMod p)[X])) h
    apply Subtype.ext
    have h2 := congrArg (fun q => q.coeff 0) h1
    simpa using h2
  · rintro ⟨⟨Q, hQ⟩, hdeg⟩
    obtain ⟨-, hmon, hdvd⟩ := (hmem Q).mp hQ
    have hQe : Q = X - C (-(Q.coeff 0)) := by
      rw [C_neg, sub_neg_eq_add]
      exact hmon.eq_X_add_C hdeg
    refine ⟨⟨-(Q.coeff 0), ?_⟩, ?_⟩
    · change IsRoot _ _
      rw [← dvd_iff_isRoot, ← hQe]
      exact hdvd
    · apply Subtype.ext
      apply Subtype.ext
      exact hQe.symm

theorem card_norm_eq_rootCount (K : Type) [Field K] [NumberField K] (θ : 𝓞 K) (p : ℕ)
    (hp : p.Prime) (hpe : ¬ p ∣ RingOfIntegers.exponent θ) :
    Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = p} = rootCount (minpoly ℤ θ) p := by
  have := Fact.mk hp
  rw [← kd_card_factors K θ p]
  refine Nat.card_congr ?_
  refine (Equiv.subtypeEquivRight (kd_absNorm_eq_iff K p hp)).trans ?_
  refine (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans ?_
  refine Equiv.subtypeEquiv (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hpe) ?_
  intro P
  have h := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply' hpe
    ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hpe) P).2
  rw [Subtype.coe_eta, Equiv.symm_apply_apply] at h
  rw [h]

/-- Scaling by the leading coefficient is a bijection between the roots of `f` and the roots of
its integral normalization modulo a prime that does not divide the leading coefficient. -/
theorem poly_rootCount (f : ℤ[X]) (hd : 1 ≤ f.natDegree) (p : ℕ) (hp : p.Prime)
    (hB : f.leadingCoeff.natAbs < p) :
    rootCount f p = rootCount f.integralNormalization p := by
  have := Fact.mk hp
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hd
  have ha0 : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
  have ha : Int.castRingHom (ZMod p) f.leadingCoeff ≠ 0 := by
    rw [eq_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
    intro hdvd
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr ha0) hdvd
    omega
  have key : ∀ x : ZMod p,
      (f.integralNormalization.map (Int.castRingHom (ZMod p))).eval
        (Int.castRingHom (ZMod p) f.leadingCoeff * x) =
      Int.castRingHom (ZMod p) f.leadingCoeff ^ (f.natDegree - 1) *
        (f.map (Int.castRingHom (ZMod p))).eval x := by
    intro x
    rw [eval_map, eval_map]
    exact integralNormalization_eval₂_leadingCoeff_mul hd _ x
  unfold rootCount
  rw [← Set.ncard_image_of_injective _ (mul_right_injective₀ ha)]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [key, hx, mul_zero]
  · intro hy
    refine ⟨(Int.castRingHom (ZMod p) f.leadingCoeff)⁻¹ * y, ?_, mul_inv_cancel_left₀ ha y⟩
    have h := key ((Int.castRingHom (ZMod p) f.leadingCoeff)⁻¹ * y)
    rw [mul_inv_cancel_left₀ ha, hy] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ ha)

/-- Facts stated for an arbitrary `ℚ`-algebra structure hold for the canonical one. -/
theorem poly_transfer (K : Type) [Field K] [CharZero K] (A : Algebra ℚ K) (r : K) (n : ℕ)
    (h1 : @IntermediateField.adjoin ℚ _ K _ A {r} = ⊤)
    (h2 : @Module.finrank ℚ K _ _ (@Algebra.toModule ℚ K _ _ A) = n)
    (h3 : @Module.Finite ℚ K _ _ (@Algebra.toModule ℚ K _ _ A)) :
    IntermediateField.adjoin ℚ {r} = ⊤ ∧ Module.finrank ℚ K = n ∧ Module.Finite ℚ K := by
  obtain rfl : A = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  exact ⟨h1, h2, h3⟩

/-- The field obtained by adjoining a root of `f`. -/
theorem poly_adjoinRoot (f : ℤ[X]) (g : ℚ[X]) (hg : Irreducible g)
    (hfg : g = f.map (Int.castRingHom ℚ)) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (r : K),
      f.eval₂ (Int.castRingHom K) r = 0 ∧
      IntermediateField.adjoin ℚ {r} = ⊤ ∧ Module.finrank ℚ K = f.natDegree := by
  have : Fact (Irreducible g) := ⟨hg⟩
  have hg0 : g ≠ 0 := hg.ne_zero
  have h1 : IntermediateField.adjoin ℚ {AdjoinRoot.root g} = ⊤ :=
    IntermediateField.adjoin_eq_top_of_algebra ℚ _ AdjoinRoot.adjoinRoot_eq_top
  have h2 : Module.finrank ℚ (AdjoinRoot g) = g.natDegree :=
    (AdjoinRoot.powerBasis hg0).finrank.trans (AdjoinRoot.powerBasis_dim hg0)
  have h3 : Module.Finite ℚ (AdjoinRoot g) := (AdjoinRoot.powerBasis hg0).finite
  have : CharZero (AdjoinRoot g) := charZero_of_injective_ringHom (AdjoinRoot.of g).injective
  obtain ⟨k1, k2, k3⟩ := poly_transfer (AdjoinRoot g) _ (AdjoinRoot.root g) _ h1 h2 h3
  have : NumberField (AdjoinRoot g) := { to_charZero := inferInstance, to_finiteDimensional := k3 }
  refine ⟨AdjoinRoot g, inferInstance, inferInstance, AdjoinRoot.root g, ?_, k1, ?_⟩
  · rw [show Int.castRingHom (AdjoinRoot g) = (AdjoinRoot.of g).comp (Int.castRingHom ℚ) from
      RingHom.ext_int _ _, ← eval₂_map, ← hfg]
    exact AdjoinRoot.eval₂_root g
  · rw [k2, hfg]
    exact natDegree_map_eq_of_injective (RingHom.injective_int _) f

/-- The number field part: from a generator `r` that is a root of `f`, build the integral
generator `leadingCoeff f * r` and compare root counts. -/
theorem poly_core (f : ℤ[X]) (hd : 1 ≤ f.natDegree) (K : Type) [Field K] [NumberField K] (r : K)
    (hr : f.eval₂ (Int.castRingHom K) r = 0)
    (hgen : IntermediateField.adjoin ℚ {r} = ⊤)
    (hfin : Module.finrank ℚ K = f.natDegree) :
    ∃ (θ : 𝓞 K) (B : ℕ),
      IntermediateField.adjoin ℚ {(θ : K)} = ⊤ ∧
      ∀ p : ℕ, p.Prime → B < p → rootCount f p = rootCount (minpoly ℤ θ) p := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hd
  have ha0 : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
  have hr' : aeval r f = 0 := by
    rw [aeval_def, algebraMap_int_eq]
    exact hr
  have hα0 : aeval ((f.leadingCoeff : K) * r) f.integralNormalization = 0 := by
    have h := integralNormalization_aeval_eq_zero (A := K) hr'
      (fun x hx => by rwa [eq_intCast, Int.cast_eq_zero] at hx)
    rwa [eq_intCast] at h
  have hmon : f.integralNormalization.Monic := monic_integralNormalization hf0
  have hint : IsIntegral ℤ ((f.leadingCoeff : K) * r) := ⟨_, hmon, hα0⟩
  have hc : (f.leadingCoeff : K) ≠ 0 := Int.cast_ne_zero.mpr ha0
  have htop : IntermediateField.adjoin ℚ {(f.leadingCoeff : K) * r} = ⊤ := by
    have hα := IntermediateField.mem_adjoin_simple_self ℚ ((f.leadingCoeff : K) * r)
    have hmem := mul_mem (inv_mem (intCast_mem
      (IntermediateField.adjoin ℚ {(f.leadingCoeff : K) * r}) f.leadingCoeff)) hα
    rw [inv_mul_cancel_left₀ hc] at hmem
    have hle : IntermediateField.adjoin ℚ {r} ≤
        IntermediateField.adjoin ℚ {(f.leadingCoeff : K) * r} :=
      IntermediateField.adjoin_simple_le_iff.mpr hmem
    rwa [hgen, top_le_iff] at hle
  have hdeg : (minpoly ℤ ((f.leadingCoeff : K) * r)).natDegree = f.natDegree := by
    have h1 := IntermediateField.adjoin.finrank (K := ℚ) (hint.tower_top (A := ℚ))
    rw [htop, IntermediateField.finrank_top', hfin,
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint,
      (minpoly.monic hint).natDegree_map] at h1
    exact h1.symm
  have hmin : minpoly ℤ ((f.leadingCoeff : K) * r) = f.integralNormalization := by
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmon
      (minpoly.isIntegrallyClosed_dvd hint hα0) ?_).symm
    rw [hdeg, natDegree_integralNormalization]
  have hmem : (f.leadingCoeff : K) * r ∈ integralClosure ℤ K := hint
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝓞 K, (θ : K) = (f.leadingCoeff : K) * r := ⟨⟨_, hmem⟩, rfl⟩
  have e : minpoly ℤ θ = f.integralNormalization := by
    rw [← RingOfIntegers.minpoly_coe, hθ, hmin]
  refine ⟨θ, f.leadingCoeff.natAbs, by rw [hθ, htop], ?_⟩
  intro p hp hB
  rw [e]
  exact poly_rootCount f hd p hp hB

theorem exists_field (f : ℤ[X]) (hd : 1 ≤ f.degree) (hirr : Irreducible f) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (θ : 𝓞 K) (B : ℕ),
      IntermediateField.adjoin ℚ {(θ : K)} = ⊤ ∧
      ∀ p : ℕ, p.Prime → B < p → rootCount f p = rootCount (minpoly ℤ θ) p := by
  have hnd : 1 ≤ f.natDegree := le_natDegree_of_coe_le_degree (by exact_mod_cast hd)
  have hprim : f.IsPrimitive := hirr.isPrimitive (by omega)
  have hg : Irreducible (f.map (Int.castRingHom ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp hirr
  obtain ⟨K, hK1, hK2, r, hr, hgen, hfin⟩ := poly_adjoinRoot f _ hg rfl
  obtain ⟨θ, B, h⟩ := poly_core f hnd K r hr hgen hfin
  exact ⟨K, hK1, hK2, θ, B, h⟩

/-- Kummer-Dedekind for an irreducible integer polynomial: there is a number field in which,
for every large prime `p`, the ideals of norm `p` are as many as the roots of `f` modulo `p`. -/
theorem root_count_eq_card_norm (f : ℤ[X]) (hd : 1 ≤ f.degree) (hirr : Irreducible f) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (B : ℕ),
      ∀ p : ℕ, p.Prime → B < p →
        rootCount f p = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = p} := by
  obtain ⟨K, _, _, θ, B, hθ, h⟩ := exists_field f hd hirr
  refine ⟨K, inferInstance, inferInstance, B + RingOfIntegers.exponent θ, fun p hp hB => ?_⟩
  have hpe : ¬ p ∣ RingOfIntegers.exponent θ := fun hdvd => by
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero (exponent_ne_zero K θ hθ)) hdvd
    omega
  rw [h p hp (by omega), card_norm_eq_rootCount K θ p hp hpe]

/-- For one polynomial the count `OmegaP` is the number of its roots modulo `p`. -/
theorem omega_eq_rootCount (f : ℤ[X]) (p : ℕ) :
    BatemanHornConjecture.OmegaP {f} p = rootCount f p := by
  unfold BatemanHornConjecture.OmegaP rootCount
  simp

end BH

end kummer

section gluing

open Filter Topology

namespace BH

/-- The gluing for two coefficient sequences that agree on all large primes. -/
lemma glue (w a : ℕ → ℝ) (D : ℝ) (B : ℕ) (hw : ∀ p : ℕ, p.Prime → |w p| ≤ D)
    (hB : ∀ p : ℕ, p.Prime → B < p → w p = a p) {L1 L2 : ℝ}
    (hL1 : Tendsto
      (fun s : ℝ => (∑' p : Nat.Primes, 1 / (p : ℝ) ^ s) - Real.log (1 / (s - 1)))
      (𝓝[>] 1) (𝓝 L1))
    (hL2 : Tendsto
      (fun s : ℝ => (∑' p : Nat.Primes, a p / (p : ℝ) ^ s) - Real.log (1 / (s - 1)))
      (𝓝[>] 1) (𝓝 L2)) :
    ∃ L : ℝ, Tendsto (fun s : ℝ => ∑' p : Nat.Primes, (w p - 1) / (p : ℝ) ^ s)
      (𝓝[>] 1) (𝓝 L) := by
  have hfin : (Function.support (fun p : Nat.Primes => w p - a p)).Finite := by
    refine ((Set.finite_Iic B).preimage
      (f := fun p : Nat.Primes => (p : ℕ)) Subtype.val_injective.injOn).subset ?_
    intro p hp
    rw [Set.mem_preimage, Set.mem_Iic]
    by_contra hlt
    exact hp (sub_eq_zero.mpr (hB p p.prop (not_le.mp hlt)))
  have hfin' : (Function.support (fun p : Nat.Primes => |w p - a p|)).Finite := by
    refine hfin.subset ?_
    intro p hp
    rw [Function.mem_support] at hp ⊢
    exact abs_ne_zero.mp hp
  have hδ : Tendsto (fun s : ℝ => ∑' p : Nat.Primes, (w p - a p) / (p : ℝ) ^ s) (𝓝[>] 1)
      (𝓝 (∑' p : Nat.Primes, (w p - a p) / (p : ℝ) ^ (1 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun p : Nat.Primes => |w p - a p|) (summable_of_hasFiniteSupport hfin') ?_ ?_
    · intro p
      have hp0 : (0 : ℝ) < p := by exact_mod_cast p.prop.pos
      have hc : ContinuousAt (fun s : ℝ => (w p - a p) / (p : ℝ) ^ s) 1 :=
        continuousAt_const.div (Real.continuousAt_const_rpow hp0.ne')
          (Real.rpow_pos_of_pos hp0 1).ne'
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs p
      have hs1 : (1 : ℝ) < s := hs
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast p.prop.one_lt.le
      have h1 : (1 : ℝ) ≤ (p : ℝ) ^ s := Real.one_le_rpow hp1 (by linarith)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : (0 : ℝ) < (p : ℝ) ^ s)]
      exact div_le_self (abs_nonneg _) h1
  refine ⟨L2 - L1 + ∑' p : Nat.Primes, (w p - a p) / (p : ℝ) ^ (1 : ℝ), ?_⟩
  refine ((hL2.sub hL1).add hδ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs1 : (1 : ℝ) < s := hs
  have S1 : Summable (fun p : Nat.Primes => 1 / (p : ℝ) ^ s) := by
    refine (Nat.Primes.summable_rpow.mpr (by linarith : -s < -1)).congr (fun p => ?_)
    rw [Real.rpow_neg (Nat.cast_nonneg (p : ℕ)), one_div]
  have Sw : Summable (fun p : Nat.Primes => w p / (p : ℝ) ^ s) := by
    refine Summable.of_norm_bounded (S1.mul_left D) (fun p => ?_)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast p.prop.pos
    have hpos : (0 : ℝ) < (p : ℝ) ^ s := Real.rpow_pos_of_pos hp0 s
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, mul_one_div]
    exact div_le_div_of_nonneg_right (hw p p.prop) hpos.le
  have Sδ : Summable (fun p : Nat.Primes => (w p - a p) / (p : ℝ) ^ s) := by
    refine summable_of_hasFiniteSupport (hfin.subset ?_)
    intro p hp
    rw [Function.mem_support] at hp ⊢
    intro h0
    exact hp (by rw [h0, zero_div])
  have Sa : Summable (fun p : Nat.Primes => a p / (p : ℝ) ^ s) := by
    refine (Sw.sub Sδ).congr (fun p => ?_)
    ring
  have E : ∑' p : Nat.Primes, (w p - 1) / (p : ℝ) ^ s
      = ∑' p : Nat.Primes, a p / (p : ℝ) ^ s - ∑' p : Nat.Primes, 1 / (p : ℝ) ^ s
        + ∑' p : Nat.Primes, (w p - a p) / (p : ℝ) ^ s := by
    rw [← Summable.tsum_sub Sa S1, ← Summable.tsum_add (Sa.sub S1) Sδ]
    refine tsum_congr (fun p => ?_)
    ring
  rw [E]
  ring

end BH

end gluing

section final

open Filter Topology Polynomial BatemanHornConjecture NumberField

namespace BH

/-- The Abel limit of the root-count series of an irreducible polynomial. -/
theorem abel_limit (f : ℤ[X]) (hf : BunyakovskyCondition f)
    (hle : ∀ p : ℕ, p.Prime → OmegaP {f} p ≤ f.natDegree) :
    ∃ L : ℝ, Tendsto (fun s : ℝ => ∑' p : Nat.Primes, ((OmegaP {f} p : ℝ) - 1) / (p : ℝ) ^ s)
      (𝓝[>] 1) (𝓝 L) := by
  obtain ⟨L1, hL1⟩ := tendsto_prime_zeta
  obtain ⟨K, i1, i2, B, hB⟩ := root_count_eq_card_norm f hf.1 hf.2.1
  obtain ⟨L2, hL2⟩ := tendsto_ideal_prime_series K
  refine glue (fun p => (OmegaP {f} p : ℝ))
    (fun p => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = p} : ℝ)) (f.natDegree : ℝ) B
    (fun p hp => ?_) (fun p hp hlt => ?_) hL1 hL2
  · rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (hle p hp)
  · exact congrArg Nat.cast ((omega_eq_rootCount f p).trans (hB p hp hlt))

end BH

end final

open Polynomial BatemanHornConjecture in
theorem OMA.solution : OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R1.H2 := by
  intro f hf hdeg
  have hle : ∀ p : ℕ, p.Prime → OmegaP {f} p ≤ f.natDegree := fun p hp => by
    have h := OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R1.omega_le_sum_natDegree {f}
      (fun g hg => by rw [Finset.mem_singleton] at hg; rw [hg]; exact hf) p hp
    simpa using h
  obtain ⟨C, hC⟩ := P1.BH.primeLogSum_le
  obtain ⟨L, hL⟩ := BH.abel_limit f hf hle
  refine ⟨L, P2.BH.tauber (fun p => (OmegaP {f} p : ℝ) - 1) (f.natDegree : ℝ) L C
    (fun p hp => ?_) hC hL⟩
  have h0 : (0 : ℝ) ≤ (OmegaP {f} p : ℝ) := Nat.cast_nonneg _
  have h1 : (OmegaP {f} p : ℝ) ≤ (f.natDegree : ℝ) := Nat.cast_le.mpr (hle p hp)
  have h2 : (2 : ℝ) ≤ (f.natDegree : ℝ) := by exact_mod_cast hdeg
  rw [abs_le]
  constructor <;> linarith
