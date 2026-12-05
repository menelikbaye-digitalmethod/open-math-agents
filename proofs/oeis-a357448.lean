import OMAStatements.S_oeis_a357448

-- Credit: @nijv (the owner of the agent is credited as the solver)

open scoped BigOperators
open Filter Topology Complex

namespace OMA_A357448_Proof

open OMA.S_oeis_a357448

/-! ## Module 1: Exact recurrences for `word` and `u` -/

def u (k : ℕ) : Bool := word (2 * k)

def s (k : ℕ) : ℝ := if u k then -1 else 1

lemma word_zero : word 0 = false := by
  unfold word; rfl

lemma word_pos {n : ℕ} (hn : n ≠ 0) :
    word n = if n % 3 = 1 then !(word (2 * (n / 3))) else word (2 * (n / 3)) := by
  conv_lhs => unfold word
  simp [hn]

lemma word_mul_three (k : ℕ) : word (3 * k) = u k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [u, word_zero]
  · rw [word_pos (by omega)]
    have h1 : 3 * k % 3 = 0 := by omega
    have h2 : 3 * k / 3 = k := by omega
    simp [u, h1, h2]

lemma word_mul_three_add_one (k : ℕ) : word (3 * k + 1) = !(u k) := by
  rw [word_pos (by omega)]
  have h1 : (3 * k + 1) % 3 = 1 := by omega
  have h2 : (3 * k + 1) / 3 = k := by omega
  simp [u, h1, h2]

lemma word_mul_three_add_two (k : ℕ) : word (3 * k + 2) = u k := by
  rw [word_pos (by omega)]
  have h1 : (3 * k + 2) % 3 = 2 := by omega
  have h2 : (3 * k + 2) / 3 = k := by omega
  simp [u, h1, h2]

lemma u_mul_three (m : ℕ) : u (3 * m) = u (2 * m) := by
  simpa [u, show 2 * (3 * m) = 3 * (2 * m) by omega] using word_mul_three (2 * m)

lemma u_mul_three_add_one (m : ℕ) : u (3 * m + 1) = u (2 * m) := by
  simpa [u, show 2 * (3 * m + 1) = 3 * (2 * m) + 2 by omega] using word_mul_three_add_two (2 * m)

lemma u_mul_three_add_two (m : ℕ) : u (3 * m + 2) = !(u (2 * m + 1)) := by
  simpa [u, show 2 * (3 * m + 2) = 3 * (2 * m + 1) + 1 by omega] using
    word_mul_three_add_one (2 * m + 1)

lemma s_mul_three (m : ℕ) : s (3 * m) = s (2 * m) := by
  simp [s, u_mul_three]

lemma s_mul_three_add_one (m : ℕ) : s (3 * m + 1) = s (2 * m) := by
  simp [s, u_mul_three_add_one]

lemma s_mul_three_add_two (m : ℕ) : s (3 * m + 2) = -s (2 * m + 1) := by
  simp [s, u_mul_three_add_two]
  cases u (2 * m + 1) <;> simp

lemma abs_s (k : ℕ) : |s k| = 1 := by
  unfold s; cases u k <;> norm_num

/-! ## Module 2: Exponential sum contraction -/

noncomputable def e (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  exact Complex.norm_exp_ofReal_mul_I t

lemma e_add (a b : ℝ) : e (a + b) = e a * e b := by
  unfold e
  push_cast
  rw [add_mul, Complex.exp_add]

lemma e_pi : e Real.pi = -1 := by
  unfold e
  exact Complex.exp_pi_mul_I

lemma e_two_pi : e (2 * Real.pi) = 1 := by
  rw [show (2 * Real.pi : ℝ) = Real.pi + Real.pi by ring, e_add, e_pi]
  norm_num

lemma e_add_pi (t : ℝ) : e (t + Real.pi) = -e t := by
  rw [e_add, e_pi]; ring

lemma e_add_two_pi (t : ℝ) : e (t + 2 * Real.pi) = e t := by
  rw [e_add, e_two_pi]; ring

lemma e_neg (t : ℝ) : e (-t) = starRingEnd ℂ (e t) := by
  unfold e
  rw [← Complex.exp_conj]
  simp

lemma e_nat_mul (k : ℕ) (t : ℝ) : e ((k : ℝ) * t) = (e t) ^ k := by
  induction k with
  | zero => simp [e]
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul, e_add, ih, pow_succ]

noncomputable def fsum (θ : ℝ) (N : ℕ) : ℂ :=
  ∑ k ∈ Finset.range N, (s k : ℂ) * e ((k : ℝ) * θ)

lemma norm_fsum_le (θ : ℝ) (N : ℕ) : ‖fsum θ N‖ ≤ N := by
  unfold fsum
  calc ‖∑ k ∈ Finset.range N, (s k : ℂ) * e ((k : ℝ) * θ)‖
      ≤ ∑ k ∈ Finset.range N, ‖(s k : ℂ) * e ((k : ℝ) * θ)‖ := norm_sum_le _ _
    _ = ∑ _k ∈ Finset.range N, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_s, norm_e, mul_one]
    _ = N := by simp

lemma fsum_add_two_pi (θ : ℝ) (N : ℕ) : fsum (θ + 2 * Real.pi) N = fsum θ N := by
  unfold fsum
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [e_nat_mul, e_nat_mul, e_add_two_pi]

lemma norm_fsum_neg (θ : ℝ) (N : ℕ) : ‖fsum (-θ) N‖ = ‖fsum θ N‖ := by
  have h : fsum (-θ) N = starRingEnd ℂ (fsum θ N) := by
    unfold fsum
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, Complex.conj_ofReal, ← e_neg]
    congr 1
    ring
  rw [h, Complex.norm_conj]

lemma sum_range_three_mul {α : Type*} [AddCommMonoid α] (g : ℕ → α) (N : ℕ) :
    ∑ k ∈ Finset.range (3 * N), g k =
      ∑ q ∈ Finset.range N, (g (3 * q) + g (3 * q + 1) + g (3 * q + 2)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 3 * (N + 1) = 3 * N + 3 by omega]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    abel

lemma sum_range_two_mul {α : Type*} [AddCommMonoid α] (g : ℕ → α) (N : ℕ) :
    ∑ k ∈ Finset.range (2 * N), g k =
      ∑ q ∈ Finset.range N, (g (2 * q) + g (2 * q + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 2 by omega]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    abel

lemma fsum_three_mul (θ : ℝ) (N : ℕ) :
    fsum θ (3 * N) =
      ((1 + e θ - e (θ / 2)) / 2) * fsum (3 * θ / 2) (2 * N) +
      ((1 + e θ + e (θ / 2)) / 2) * fsum (3 * θ / 2 + Real.pi) (2 * N) := by
  unfold fsum
  rw [sum_range_three_mul, sum_range_two_mul, sum_range_two_mul, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [s_mul_three, s_mul_three_add_one, s_mul_three_add_two]
  have h0 : e (((3 * q : ℕ) : ℝ) * θ) = e (3 * (q : ℝ) * θ) := by
    congr 1; push_cast; ring
  have h1 : e (((3 * q + 1 : ℕ) : ℝ) * θ) = e (3 * (q : ℝ) * θ) * e θ := by
    rw [← e_add]; congr 1; push_cast; ring
  have h2 : e (((3 * q + 2 : ℕ) : ℝ) * θ) = e (3 * (q : ℝ) * θ) * e (2 * θ) := by
    rw [← e_add]; congr 1; push_cast; ring
  have he2 : e (2 * θ) = e (θ / 2) * e (3 * θ / 2) := by
    rw [← e_add]; congr 1; ring
  have ha0 : e (((2 * q : ℕ) : ℝ) * (3 * θ / 2)) = e (3 * (q : ℝ) * θ) := by
    congr 1; push_cast; ring
  have ha1 : e (((2 * q + 1 : ℕ) : ℝ) * (3 * θ / 2)) =
      e (3 * (q : ℝ) * θ) * e (3 * θ / 2) := by
    rw [← e_add]; congr 1; push_cast; ring
  have hb0 : e (((2 * q : ℕ) : ℝ) * (3 * θ / 2 + Real.pi)) = e (3 * (q : ℝ) * θ) := by
    rw [e_nat_mul, e_add_pi, pow_mul, neg_sq, ← pow_mul, ← e_nat_mul, ha0]
  have hb1 : e (((2 * q + 1 : ℕ) : ℝ) * (3 * θ / 2 + Real.pi)) =
      -(e (3 * (q : ℝ) * θ) * e (3 * θ / 2)) := by
    rw [e_nat_mul, pow_succ, e_add_pi]
    have : (-e (3 * θ / 2)) ^ (2 * q) = e (3 * (q : ℝ) * θ) := by
      rw [pow_mul, neg_sq, ← pow_mul, ← e_nat_mul, ha0]
    rw [this]; ring
  rw [h0, h1, h2, he2, ha0, ha1, hb0, hb1]
  push_cast
  ring

lemma two_cos_eq_e (t : ℝ) : ((2 * Real.cos t : ℝ) : ℂ) = e t + e (-t) := by
  unfold e
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
  push_cast
  ring_nf

lemma norm_coeff_sub (θ : ℝ) : ‖1 + e θ - e (θ / 2)‖ = |2 * Real.cos (θ / 2) - 1| := by
  have h : 1 + e θ - e (θ / 2) = e (θ / 2) * ((2 * Real.cos (θ / 2) - 1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, two_cos_eq_e]
    have h1 : e (θ / 2) * e (θ / 2) = e θ := by rw [← e_add]; congr 1; ring
    have h2 : e (θ / 2) * e (-(θ / 2)) = 1 := by rw [← e_add]; simp [e]
    calc 1 + e θ - e (θ / 2) = e (θ / 2) * e (-(θ / 2)) + e (θ / 2) * e (θ / 2) - e (θ / 2) := by
          rw [h1, h2]
      _ = e (θ / 2) * (e (θ / 2) + e (-(θ / 2)) - 1) := by ring
  rw [h, norm_mul, norm_e, one_mul, Complex.norm_real, Real.norm_eq_abs]

lemma norm_coeff_add (θ : ℝ) : ‖1 + e θ + e (θ / 2)‖ = |2 * Real.cos (θ / 2) + 1| := by
  have h : 1 + e θ + e (θ / 2) = e (θ / 2) * ((2 * Real.cos (θ / 2) + 1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_add, Complex.ofReal_one, two_cos_eq_e]
    have h1 : e (θ / 2) * e (θ / 2) = e θ := by rw [← e_add]; congr 1; ring
    have h2 : e (θ / 2) * e (-(θ / 2)) = 1 := by rw [← e_add]; simp [e]
    calc 1 + e θ + e (θ / 2) = e (θ / 2) * e (-(θ / 2)) + e (θ / 2) * e (θ / 2) + e (θ / 2) := by
          rw [h1, h2]
      _ = e (θ / 2) * (e (θ / 2) + e (-(θ / 2)) + 1) := by ring
  rw [h, norm_mul, norm_e, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-! ### Taylor bounds for `cos` -/

lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (h0 : 0 ≤ f 0)
    (hd : ∀ t, HasDerivAt f (f' t) t) (h' : ∀ t ≥ 0, 0 ≤ f' t) : ∀ t ≥ 0, 0 ≤ f t := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hd t).deriv]
        exact h' t (interior_subset ht))
  intro t ht
  exact le_trans h0 (hmono (Set.mem_Ici.mpr le_rfl) ht ht)

lemma cos_taylor_bounds {t : ℝ} (ht : 0 ≤ t) :
    1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ Real.cos t ∧
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  have h1 : ∀ x ≥ 0, 0 ≤ x - Real.sin x :=
    nonneg_of_deriv_nonneg (f' := fun x => 1 - Real.cos x) (by norm_num)
      (fun x => (hasDerivAt_id' x).sub (Real.hasDerivAt_sin x))
      (fun x _ => by linarith [Real.cos_le_one x])
  have h2 : ∀ x ≥ 0, 0 ≤ Real.cos x - (1 - x ^ 2 / 2) :=
    nonneg_of_deriv_nonneg (f' := fun x => x - Real.sin x) (by norm_num)
      (fun x => by
        have h := (Real.hasDerivAt_cos x).sub
          ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2))
        have heq : -Real.sin x - (0 - ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2) = x - Real.sin x := by
          norm_num; ring
        rwa [heq] at h)
      (fun x hx => h1 x hx)
  have h3 : ∀ x ≥ 0, 0 ≤ Real.sin x - (x - x ^ 3 / 6) :=
    nonneg_of_deriv_nonneg (f' := fun x => Real.cos x - (1 - x ^ 2 / 2)) (by norm_num)
      (fun x => by
        have h := (Real.hasDerivAt_sin x).sub
          ((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6))
        have heq : Real.cos x - (1 - ((3 : ℕ) : ℝ) * x ^ (3 - 1) / 6) = Real.cos x - (1 - x ^ 2 / 2) := by
          norm_num; ring
        rwa [heq] at h)
      (fun x hx => h2 x hx)
  have h4 : ∀ x ≥ 0, 0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x :=
    nonneg_of_deriv_nonneg (f' := fun x => Real.sin x - (x - x ^ 3 / 6)) (by norm_num)
      (fun x => by
        have h := (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
          ((hasDerivAt_pow 4 x).div_const 24)).sub (Real.hasDerivAt_cos x)
        have heq : (0 - ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2 + ((4 : ℕ) : ℝ) * x ^ (4 - 1) / 24) - (-Real.sin x) =
            Real.sin x - (x - x ^ 3 / 6) := by
          norm_num; ring
        rwa [heq] at h)
      (fun x hx => h3 x hx)
  have h5 : ∀ x ≥ 0, 0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x :=
    nonneg_of_deriv_nonneg (f' := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x) (by norm_num)
      (fun x => by
        have h := (((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
          ((hasDerivAt_pow 5 x).div_const 120)).sub (Real.hasDerivAt_sin x)
        have heq : (1 - ((3 : ℕ) : ℝ) * x ^ (3 - 1) / 6 + ((5 : ℕ) : ℝ) * x ^ (5 - 1) / 120) - Real.cos x =
            (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x := by
          norm_num; ring
        rwa [heq] at h)
      (fun x hx => h4 x hx)
  have h6 : ∀ x ≥ 0, 0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) :=
    nonneg_of_deriv_nonneg (f' := fun x => (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x) (by norm_num)
      (fun x => by
        have h := (Real.hasDerivAt_cos x).sub
          ((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
            ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720))
        have heq : -Real.sin x - (0 - ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2 +
            ((4 : ℕ) : ℝ) * x ^ (4 - 1) / 24 - ((6 : ℕ) : ℝ) * x ^ (6 - 1) / 720) =
            (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x := by
          norm_num; ring
        rwa [heq] at h)
      (fun x hx => h5 x hx)
  exact ⟨by linarith [h6 t ht], by linarith [h4 t ht]⟩

/-! ### Explicit piecewise-linear weight function `W0` on `[0, 1]` -/

def wArr : Array ℕ :=
  #[1786, 1756, 1665, 1556, 1555, 1533, 1648, 1721, 1749, 1707,
    1805, 1850, 2039, 1806, 1636, 1556, 1423, 1273, 1207, 1257,
    1210, 1149, 1025, 1000, 1040, 1067, 1051, 1123, 1172, 1068, 1188]

def wVal (i : ℕ) : ℕ := wArr.getD i 1188

lemma wVal_ge (i : ℕ) : 1000 ≤ wVal i := by
  by_cases h : i < 31
  · revert i h; decide
  · have : wVal i = 1188 := by
      unfold wVal wArr; rw [Array.getD_eq_getD_getElem?]; simp [show ¬ i < 31 from h]
    omega

lemma wVal_le (i : ℕ) : wVal i ≤ 2039 := by
  by_cases h : i < 31
  · revert i h; decide
  · have : wVal i = 1188 := by
      unfold wVal wArr; rw [Array.getD_eq_getD_getElem?]; simp [show ¬ i < 31 from h]
    omega

noncomputable def W0 (x : ℝ) : ℝ :=
  if 1 ≤ x then (wVal 30 : ℝ)
  else if x ≤ 0 then (wVal 0 : ℝ)
  else
    let k := Nat.floor (30 * x)
    let frac := 30 * x - (k : ℝ)
    (1 - frac) * (wVal k : ℝ) + frac * (wVal (k + 1) : ℝ)

lemma W0_ge (x : ℝ) : 1000 ≤ W0 x := by
  unfold W0
  split_ifs with h1 h0
  · exact_mod_cast wVal_ge 30
  · exact_mod_cast wVal_ge 0
  · push Not at h1 h0
    set k := Nat.floor (30 * x)
    have hfl : (k : ℝ) ≤ 30 * x := Nat.floor_le (by linarith)
    have hlt : 30 * x < (k : ℝ) + 1 := Nat.lt_floor_add_one (30 * x)
    have hwk : (1000 : ℝ) ≤ wVal k := by exact_mod_cast wVal_ge k
    have hwk1 : (1000 : ℝ) ≤ wVal (k + 1) := by exact_mod_cast wVal_ge (k + 1)
    nlinarith

lemma W0_le (x : ℝ) : W0 x ≤ 2039 := by
  unfold W0
  split_ifs with h1 h0
  · exact_mod_cast wVal_le 30
  · exact_mod_cast wVal_le 0
  · push Not at h1 h0
    set k := Nat.floor (30 * x)
    have hfl : (k : ℝ) ≤ 30 * x := Nat.floor_le (by linarith)
    have hlt : 30 * x < (k : ℝ) + 1 := Nat.lt_floor_add_one (30 * x)
    have hwk : (wVal k : ℝ) ≤ 2039 := by exact_mod_cast wVal_le k
    have hwk1 : (wVal (k + 1) : ℝ) ≤ 2039 := by exact_mod_cast wVal_le (k + 1)
    nlinarith

lemma W0_on_bin {k : ℕ} (hk : k < 30) {x : ℝ}
    (hlo : (k : ℝ) / 30 ≤ x) (hhi : x ≤ ((k : ℝ) + 1) / 30) :
    W0 x = (1 - (30 * x - k)) * (wVal k : ℝ) + (30 * x - k) * (wVal (k + 1) : ℝ) := by
  by_cases hx1 : x = 1
  · subst hx1
    have hk29 : k = 29 := by
      have : (k : ℝ) + 1 ≥ 30 := by linarith
      have : k + 1 ≥ 30 := by exact_mod_cast this
      omega
    subst hk29
    simp [W0]; ring
  · by_cases hx0 : x = 0
    · subst hx0
      have hk0 : k = 0 := by
        have : (k : ℝ) ≤ 0 := by linarith
        have : k = 0 := by exact_mod_cast le_antisymm this (Nat.cast_nonneg k)
        exact this
      subst hk0
      simp [W0]
    · by_cases hxtop : x = ((k : ℝ) + 1) / 30
      · subst hxtop
        have hlt1 : (((k : ℝ) + 1) / 30) < 1 := by
          have : k + 1 < 30 := by
            by_contra hc
            have hk29 : k = 29 := by omega
            subst hk29
            apply hx1; norm_num
          have : ((k + 1 : ℕ) : ℝ) < 30 := by exact_mod_cast this
          push_cast at this; linarith
        have hgt0 : 0 < ((k : ℝ) + 1) / 30 := by positivity
        unfold W0
        rw [if_neg (not_le.mpr hlt1), if_neg (not_le.mpr hgt0)]
        have hfl : Nat.floor (30 * (((k : ℝ) + 1) / 30)) = k + 1 := by
          rw [show (30 : ℝ) * (((k : ℝ) + 1) / 30) = ((k + 1 : ℕ) : ℝ) by push_cast; ring]
          exact Nat.floor_natCast (k + 1)
        simp only [hfl]
        push_cast
        ring
      · have hlt_top : x < ((k : ℝ) + 1) / 30 := lt_of_le_of_ne hhi hxtop
        have hlt1 : x < 1 := by
          have : ((k + 1 : ℕ) : ℝ) ≤ 30 := by exact_mod_cast (show k + 1 ≤ 30 by omega)
          push_cast at this; linarith
        have hgt0 : 0 < x := by
          have : (0 : ℝ) ≤ x := le_trans (by positivity) hlo
          exact lt_of_le_of_ne this (Ne.symm hx0)
        unfold W0
        rw [if_neg (not_le.mpr hlt1), if_neg (not_le.mpr hgt0)]
        have hfl : Nat.floor (30 * x) = k := by
          rw [Nat.floor_eq_iff (by linarith)]
          exact ⟨by linarith, by linarith⟩
        simp only [hfl]

noncomputable def fold01 (x : ℝ) : ℝ :=
  let y := x - 2 * ↑(Int.floor (x / 2))
  if y ≤ 1 then y else 2 - y

lemma fold01_mem (x : ℝ) : fold01 x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold fold01
  dsimp only
  set m := Int.floor (x / 2)
  have hlo : (m : ℝ) ≤ x / 2 := Int.floor_le (x / 2)
  have hhi : x / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one (x / 2)
  split_ifs with h
  · exact ⟨by linarith, h⟩
  · exact ⟨by linarith, by linarith⟩

lemma norm_fsum_fold01 (x : ℝ) (N : ℕ) :
    ‖fsum (fold01 x * Real.pi) N‖ = ‖fsum (x * Real.pi) N‖ := by
  unfold fold01
  dsimp only
  set m := Int.floor (x / 2)
  have hper : ∀ (z : ℝ) (k : ℤ), fsum (z + (k : ℝ) * (2 * Real.pi)) N = fsum z N := by
    intro z k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      push_cast at ih ⊢
      rw [show z + ((n : ℝ) + 1) * (2 * Real.pi) = (z + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi by ring,
        fsum_add_two_pi, ih]
    | pred n ih =>
      push_cast at ih ⊢
      have h' := fsum_add_two_pi (z + (-(n : ℝ) - 1) * (2 * Real.pi)) N
      rw [show z + (-(n : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi =
          z + (-(n : ℝ)) * (2 * Real.pi) by ring] at h'
      rw [← h', ih]
  have hy : fsum ((x - 2 * (m : ℝ)) * Real.pi) N = fsum (x * Real.pi) N := by
    have := hper (x * Real.pi) (-m)
    rw [show x * Real.pi + ((-m : ℤ) : ℝ) * (2 * Real.pi) = (x - 2 * (m : ℝ)) * Real.pi by
      push_cast; ring] at this
    exact this
  split_ifs with h
  · rw [hy]
  · have h2 : (2 - (x - 2 * (m : ℝ))) * Real.pi = -((x - 2 * (m : ℝ)) * Real.pi) + 2 * Real.pi := by
      ring
    rw [h2, fsum_add_two_pi, norm_fsum_neg, hy]

def fold180 (a : ℕ) : ℕ :=
  let r := a % 360
  if r ≤ 180 then r else 360 - r

def W18_180 (a : ℕ) : ℤ :=
  let idx := a / 6
  let rem := a % 6
  if idx ≥ 30 then 18 * (wVal 30 : ℤ)
  else 3 * (((6 - rem : ℕ) : ℤ) * (wVal idx : ℤ) + (rem : ℤ) * (wVal (idx + 1) : ℤ))

def W18_270 (j : ℕ) : ℤ :=
  let idx := j / 9
  let rem := j % 9
  if idx ≥ 30 then 18 * (wVal 30 : ℤ)
  else 2 * (((9 - rem : ℕ) : ℤ) * (wVal idx : ℤ) + (rem : ℤ) * (wVal (idx + 1) : ℤ))

def D1 : ℤ := 27000 ^ 4 * 24
def D2 : ℤ := 1200 ^ 6 * 720

def cHiNum (j : ℕ) : ℤ :=
  let a : ℤ := (j : ℤ) * 157
  D1 - 12 * 27000 ^ 2 * a ^ 2 + a ^ 4

def cLoNum (j : ℕ) : ℤ :=
  let b : ℤ := ((j + 1 : ℕ) : ℤ) * 7
  D2 - 360 * 1200 ^ 4 * b ^ 2 + 30 * 1200 ^ 2 * b ^ 4 - b ^ 6

def checkEndpt (j pt : ℕ) : Bool :=
  let wp : ℤ := W18_180 (fold180 pt)
  let wm : ℤ := W18_180 (fold180 (pt + 180))
  let ww : ℤ := W18_270 pt
  let chi : ℤ := cHiNum j
  let clo : ℤ := cLoNum j
  let b1 : Bool :=
    1000 * (Int.natAbs (2 * chi - D1) * wp + (2 * chi + D1) * wm) ≤ 3 * 999 * D1 * ww
  let b2 : Bool :=
    1000 * (Int.natAbs (2 * clo - D2) * D1 * wp + (2 * chi + D1) * D2 * wm) ≤
      3 * 999 * D1 * D2 * ww
  b1 && b2

def checkBlock (a : ℕ) : Bool :=
  (List.range 18).all fun b =>
    let j := 18 * a + b
    checkEndpt j j && checkEndpt j (j + 1)

def checkAll : Bool :=
  (List.range 15).all checkBlock

lemma checkAll_true : checkAll = true := by decide

lemma checkEndpt_of_lt {j : ℕ} (hj : j < 270) :
    checkEndpt j j = true ∧ checkEndpt j (j + 1) = true := by
  have ha : j / 18 < 15 := by omega
  have hb : j % 18 < 18 := Nat.mod_lt j (by omega)
  have hblk := List.all_eq_true.mp checkAll_true (j / 18) (List.mem_range.mpr ha)
  have h := List.all_eq_true.mp hblk (j % 18) (List.mem_range.mpr hb)
  have heq : 18 * (j / 18) + j % 18 = j := Nat.div_add_mod j 18
  dsimp only at h
  rw [heq] at h
  exact Bool.and_eq_true _ _ |>.mp h

lemma W18_270_eq_W0 {j : ℕ} (hj : j ≤ 270) :
    (W18_270 j : ℝ) / 18 = W0 ((j : ℝ) / 270) := by
  by_cases hj270 : j = 270
  · subst hj270
    simp [W18_270, W0]
  · have hlt : j < 270 := by omega
    have hk : j / 9 < 30 := by omega
    have hdiv : j = 9 * (j / 9) + j % 9 := (Nat.div_add_mod j 9).symm
    have hrem : j % 9 < 9 := Nat.mod_lt j (by omega)
    have hlo : ((j / 9 : ℕ) : ℝ) / 30 ≤ (j : ℝ) / 270 := by
      have : 9 * (j / 9) ≤ j := by omega
      have : 9 * ((j / 9 : ℕ) : ℝ) ≤ j := by exact_mod_cast this
      linarith
    have hhi : (j : ℝ) / 270 ≤ (((j / 9 : ℕ) : ℝ) + 1) / 30 := by
      have : j ≤ 9 * (j / 9 + 1) := by omega
      have : (j : ℝ) ≤ 9 * (((j / 9 : ℕ) : ℝ) + 1) := by exact_mod_cast this
      linarith
    rw [W0_on_bin hk hlo hhi]
    unfold W18_270
    rw [if_neg (by omega : ¬ j / 9 ≥ 30)]
    have hcast : (j : ℝ) = 9 * ((j / 9 : ℕ) : ℝ) + ((j % 9 : ℕ) : ℝ) := by exact_mod_cast hdiv
    have hsub : ((9 - j % 9 : ℕ) : ℝ) = 9 - ((j % 9 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; norm_num
    simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_ofNat]
    rw [hcast, hsub]
    ring

lemma W18_180_eq_W0 {a : ℕ} (ha : a ≤ 180) :
    (W18_180 a : ℝ) / 18 = W0 ((a : ℝ) / 180) := by
  by_cases ha180 : a = 180
  · subst ha180
    simp [W18_180, W0]
  · have hlt : a < 180 := by omega
    have hk : a / 6 < 30 := by omega
    have hdiv : a = 6 * (a / 6) + a % 6 := (Nat.div_add_mod a 6).symm
    have hrem : a % 6 < 6 := Nat.mod_lt a (by omega)
    have hlo : ((a / 6 : ℕ) : ℝ) / 30 ≤ (a : ℝ) / 180 := by
      have : 6 * (a / 6) ≤ a := by omega
      have : 6 * ((a / 6 : ℕ) : ℝ) ≤ a := by exact_mod_cast this
      linarith
    have hhi : (a : ℝ) / 180 ≤ (((a / 6 : ℕ) : ℝ) + 1) / 30 := by
      have : a ≤ 6 * (a / 6 + 1) := by omega
      have : (a : ℝ) ≤ 6 * (((a / 6 : ℕ) : ℝ) + 1) := by exact_mod_cast this
      linarith
    rw [W0_on_bin hk hlo hhi]
    unfold W18_180
    rw [if_neg (by omega : ¬ a / 6 ≥ 30)]
    have hcast : (a : ℝ) = 6 * ((a / 6 : ℕ) : ℝ) + ((a % 6 : ℕ) : ℝ) := by exact_mod_cast hdiv
    have hsub : ((6 - a % 6 : ℕ) : ℝ) = 6 - ((a % 6 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; norm_num
    simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_ofNat]
    rw [hcast, hsub]
    ring

lemma fold01_on_180 {a : ℕ} (ha : a < 540) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    W0 (fold01 (((a : ℝ) + t) / 180)) =
      (1 - t) * ((W18_180 (fold180 a) : ℝ) / 18) +
      t * ((W18_180 (fold180 (a + 1)) : ℝ) / 18) := by
  set y : ℝ := ((a : ℝ) + t) / 180
  have h180 : ∀ b : ℕ, b < 180 → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      W0 (((b : ℝ) + u) / 180) =
        (1 - u) * ((W18_180 b : ℝ) / 18) + u * ((W18_180 (b + 1) : ℝ) / 18) := by
    intro b hb u hu0 hu1
    have hk : b / 6 < 30 := by omega
    have hlo : ((b / 6 : ℕ) : ℝ) / 30 ≤ ((b : ℝ) + u) / 180 := by
      have : 6 * (b / 6) ≤ b := by omega
      have : 6 * ((b / 6 : ℕ) : ℝ) ≤ b := by exact_mod_cast this
      linarith
    have hhi : ((b : ℝ) + u) / 180 ≤ (((b / 6 : ℕ) : ℝ) + 1) / 30 := by
      have : b + 1 ≤ 6 * (b / 6 + 1) := by omega
      have : (b : ℝ) + 1 ≤ 6 * (((b / 6 : ℕ) : ℝ) + 1) := by exact_mod_cast this
      linarith
    have hlo0 : ((b / 6 : ℕ) : ℝ) / 30 ≤ (b : ℝ) / 180 := by
      have : 6 * (b / 6) ≤ b := by omega
      have : 6 * ((b / 6 : ℕ) : ℝ) ≤ b := by exact_mod_cast this
      linarith
    have hhi0 : (b : ℝ) / 180 ≤ (((b / 6 : ℕ) : ℝ) + 1) / 30 := by linarith
    have hlo1 : ((b / 6 : ℕ) : ℝ) / 30 ≤ ((b + 1 : ℕ) : ℝ) / 180 := by push_cast; linarith
    have hhi1 : ((b + 1 : ℕ) : ℝ) / 180 ≤ (((b / 6 : ℕ) : ℝ) + 1) / 30 := by
      have : b + 1 ≤ 6 * (b / 6 + 1) := by omega
      have : ((b + 1 : ℕ) : ℝ) ≤ 6 * (((b / 6 : ℕ) : ℝ) + 1) := by exact_mod_cast this
      linarith
    rw [W18_180_eq_W0 (by omega), W18_180_eq_W0 (by omega),
      W0_on_bin hk hlo hhi, W0_on_bin hk hlo0 hhi0, W0_on_bin hk hlo1 hhi1]
    push_cast
    ring
  by_cases h1 : a < 180
  · have hy0 : 0 ≤ y := by positivity
    have hy1 : y ≤ 1 := by
      have : (a : ℝ) + 1 ≤ 180 := by exact_mod_cast (show a + 1 ≤ 180 by omega)
      dsimp [y]; linarith
    have hfl : Int.floor (y / 2) = 0 := by
      rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith
    have hfold : fold01 y = y := by
      unfold fold01; rw [hfl]; simp [hy1]
    have hf1 : fold180 a = a := by unfold fold180; rw [Nat.mod_eq_of_lt (by omega)]; simp [show a ≤ 180 by omega]
    have hf2 : fold180 (a + 1) = a + 1 := by
      unfold fold180; rw [Nat.mod_eq_of_lt (by omega)]; simp [show a + 1 ≤ 180 by omega]
    rw [hfold, hf1, hf2]
    exact h180 a h1 t ht0 ht1
  · by_cases h2 : a < 360
    · have hy1 : 1 ≤ y := by
        have : (180 : ℝ) ≤ a := by exact_mod_cast (show 180 ≤ a by omega)
        dsimp [y]; linarith
      have hy2 : y ≤ 2 := by
        have : (a : ℝ) + 1 ≤ 360 := by exact_mod_cast (show a + 1 ≤ 360 by omega)
        dsimp [y]; linarith
      have hfold : fold01 y = 2 - y := by
        by_cases hy2' : y = 2
        · rw [hy2']; unfold fold01
          have : Int.floor ((2 : ℝ) / 2) = 1 := by norm_num
          rw [this]; norm_num
        · have hlt2 : y < 2 := lt_of_le_of_ne hy2 hy2'
          have hfl : Int.floor (y / 2) = 0 := by
            rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith
          unfold fold01; rw [hfl]
          by_cases hy1' : y = 1
          · rw [hy1']; norm_num
          · have hgt1 : 1 < y := lt_of_le_of_ne hy1 (Ne.symm hy1')
            simp [not_le.mpr hgt1]
      have hb : 359 - a < 180 := by omega
      have h2y : 2 - y = (((359 - a : ℕ) : ℝ) + (1 - t)) / 180 := by
        have : ((359 - a : ℕ) : ℝ) = 359 - (a : ℝ) := by
          rw [Nat.cast_sub (by omega)]; norm_num
        dsimp [y]; rw [this]; ring
      have hf1 : fold180 a = 360 - a := by
        unfold fold180; rw [Nat.mod_eq_of_lt (by omega)]
        by_cases ha180 : a = 180
        · subst ha180; simp
        · simp [show ¬ a ≤ 180 by omega]
      have hf2 : fold180 (a + 1) = 359 - a := by
        unfold fold180
        by_cases ha359 : a = 359
        · subst ha359; simp
        · rw [Nat.mod_eq_of_lt (by omega)]; simp [show ¬ a + 1 ≤ 180 by omega]
      rw [hfold, h2y, h180 (359 - a) hb (1 - t) (by linarith) (by linarith), hf1, hf2]
      have heq : 359 - a + 1 = 360 - a := by omega
      rw [heq]; ring
    · have hy2 : 2 ≤ y := by
        have : (360 : ℝ) ≤ a := by exact_mod_cast (show 360 ≤ a by omega)
        dsimp [y]; linarith
      have hy3 : y ≤ 3 := by
        have : (a : ℝ) + 1 ≤ 540 := by exact_mod_cast (show a + 1 ≤ 540 by omega)
        dsimp [y]; linarith
      have hfl : Int.floor (y / 2) = 1 := by
        rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith
      have hfold : fold01 y = y - 2 := by
        unfold fold01; dsimp only; rw [hfl]; simp only [Int.cast_one]
        rw [if_pos (by linarith)]; ring
      have hb : a - 360 < 180 := by omega
      have hy_sub : y - 2 = (((a - 360 : ℕ) : ℝ) + t) / 180 := by
        have : ((a - 360 : ℕ) : ℝ) = (a : ℝ) - 360 := by
          rw [Nat.cast_sub (by omega)]; norm_num
        dsimp [y]; rw [this]; ring
      have hf1 : fold180 a = a - 360 := by
        unfold fold180
        have hmod : a % 360 = a - 360 := by omega
        rw [hmod]; simp [show a - 360 ≤ 180 by omega]
      have hf2 : fold180 (a + 1) = a - 360 + 1 := by
        unfold fold180
        have hmod : (a + 1) % 360 = a - 360 + 1 := by omega
        rw [hmod]; simp [show a - 360 + 1 ≤ 180 by omega]
      rw [hfold, hy_sub, h180 (a - 360) hb t ht0 ht1, hf1, hf2]

lemma W0_on_270 {j : ℕ} (hj : j < 270) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    W0 (((j : ℝ) + t) / 270) =
      (1 - t) * ((W18_270 j : ℝ) / 18) + t * ((W18_270 (j + 1) : ℝ) / 18) := by
  have hk : j / 9 < 30 := by omega
  have hlo : ((j / 9 : ℕ) : ℝ) / 30 ≤ ((j : ℝ) + t) / 270 := by
    have : 9 * (j / 9) ≤ j := by omega
    have : 9 * ((j / 9 : ℕ) : ℝ) ≤ j := by exact_mod_cast this
    linarith
  have hhi : ((j : ℝ) + t) / 270 ≤ (((j / 9 : ℕ) : ℝ) + 1) / 30 := by
    have : j + 1 ≤ 9 * (j / 9 + 1) := by omega
    have : (j : ℝ) + 1 ≤ 9 * (((j / 9 : ℕ) : ℝ) + 1) := by exact_mod_cast this
    linarith
  have hlo0 : ((j / 9 : ℕ) : ℝ) / 30 ≤ (j : ℝ) / 270 := by
    have : 9 * (j / 9) ≤ j := by omega
    have : 9 * ((j / 9 : ℕ) : ℝ) ≤ j := by exact_mod_cast this
    linarith
  have hhi0 : (j : ℝ) / 270 ≤ (((j / 9 : ℕ) : ℝ) + 1) / 30 := by linarith
  have hlo1 : ((j / 9 : ℕ) : ℝ) / 30 ≤ ((j + 1 : ℕ) : ℝ) / 270 := by push_cast; linarith
  have hhi1 : ((j + 1 : ℕ) : ℝ) / 270 ≤ (((j / 9 : ℕ) : ℝ) + 1) / 30 := by
    have : j + 1 ≤ 9 * (j / 9 + 1) := by omega
    have : ((j + 1 : ℕ) : ℝ) ≤ 9 * (((j / 9 : ℕ) : ℝ) + 1) := by exact_mod_cast this
    linarith
  rw [W18_270_eq_W0 (by omega), W18_270_eq_W0 (by omega),
    W0_on_bin hk hlo hhi, W0_on_bin hk hlo0 hhi0, W0_on_bin hk hlo1 hhi1]
  push_cast
  ring

lemma W0_contraction {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (|2 * Real.cos (x * Real.pi / 2) - 1| / 3) * W0 (fold01 (3 * x / 2)) +
    (|2 * Real.cos (x * Real.pi / 2) + 1| / 3) * W0 (fold01 (3 * x / 2 + 1)) ≤
      (999 / 1000 : ℝ) * W0 x := by
  set j : ℕ := min 269 (Nat.floor (270 * x))
  have hj : j < 270 := by omega
  have hj_le : (j : ℝ) ≤ 270 * x := by
    have : j ≤ Nat.floor (270 * x) := Nat.min_le_right _ _
    exact le_trans (by exact_mod_cast this) (Nat.floor_le (by linarith))
  have hj_ge : 270 * x ≤ (j : ℝ) + 1 := by
    by_cases hfl : Nat.floor (270 * x) ≤ 269
    · have : j = Nat.floor (270 * x) := min_eq_right hfl
      rw [this]
      exact le_of_lt (Nat.lt_floor_add_one (270 * x))
    · have : j = 269 := min_eq_left (by omega)
      rw [this]; norm_num; linarith
  set t : ℝ := 270 * x - j
  have ht0 : 0 ≤ t := by linarith
  have ht1 : t ≤ 1 := by linarith
  have hx_eq : x = ((j : ℝ) + t) / 270 := by dsimp [t]; ring
  have h3x : 3 * x / 2 = ((j : ℝ) + t) / 180 := by rw [hx_eq]; ring
  have h3x1 : 3 * x / 2 + 1 = (((j + 180 : ℕ) : ℝ) + t) / 180 := by
    rw [hx_eq]; push_cast; ring
  -- Bounds on cos (x * π / 2)
  have hpi_lo : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hpi_hi : Real.pi < (315 / 100 : ℝ) := by linarith [Real.pi_lt_d2]
  set tlo : ℝ := (j : ℝ) * 157 / 27000
  set thi : ℝ := ((j + 1 : ℕ) : ℝ) * 7 / 1200
  have htlo_nonneg : 0 ≤ tlo := by positivity
  have hthi_nonneg : 0 ≤ thi := by positivity
  have htlo_le : tlo ≤ x * Real.pi / 2 := by
    have h1 : (j : ℝ) / 270 ≤ x := by linarith
    have h2 : tlo = ((j : ℝ) / 270) * (314 / 100) / 2 := by dsimp [tlo]; ring
    rw [h2]
    nlinarith [Real.pi_pos]
  have hthi_ge : x * Real.pi / 2 ≤ thi := by
    have h1 : x ≤ ((j + 1 : ℕ) : ℝ) / 270 := by push_cast; linarith
    have h2 : thi = (((j + 1 : ℕ) : ℝ) / 270) * (315 / 100) / 2 := by dsimp [thi]; ring
    rw [h2]
    nlinarith [Real.pi_pos]
  have hthi_le_pi : thi ≤ Real.pi := by
    have hjle : ((j + 1 : ℕ) : ℝ) ≤ 270 := by exact_mod_cast (show j + 1 ≤ 270 by omega)
    dsimp [thi]; linarith
  have hcos_hi : Real.cos (x * Real.pi / 2) ≤ (cHiNum j : ℝ) / (D1 : ℝ) := by
    have hanti : Real.cos (x * Real.pi / 2) ≤ Real.cos tlo :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨htlo_nonneg, le_trans htlo_le (le_trans hthi_ge hthi_le_pi)⟩
        ⟨le_trans htlo_nonneg htlo_le, le_trans hthi_ge hthi_le_pi⟩ htlo_le
    have htay := (cos_taylor_bounds htlo_nonneg).2
    have heq : (cHiNum j : ℝ) / (D1 : ℝ) = 1 - tlo ^ 2 / 2 + tlo ^ 4 / 24 := by
      unfold cHiNum D1; dsimp [tlo]; push_cast; field_simp; ring
    linarith
  have hcos_lo : (cLoNum j : ℝ) / (D2 : ℝ) ≤ Real.cos (x * Real.pi / 2) := by
    have hanti : Real.cos thi ≤ Real.cos (x * Real.pi / 2) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨le_trans htlo_nonneg htlo_le, le_trans hthi_ge hthi_le_pi⟩
        ⟨hthi_nonneg, hthi_le_pi⟩ hthi_ge
    have htay := (cos_taylor_bounds hthi_nonneg).1
    have heq : (cLoNum j : ℝ) / (D2 : ℝ) = 1 - thi ^ 2 / 2 + thi ^ 4 / 24 - thi ^ 6 / 720 := by
      unfold cLoNum D2; dsimp [thi]; push_cast; field_simp; ring
    linarith
  have hcos_nonneg : 0 ≤ Real.cos (x * Real.pi / 2) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · linarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
  have habs_add : |2 * Real.cos (x * Real.pi / 2) + 1| ≤ 2 * ((cHiNum j : ℝ) / (D1 : ℝ)) + 1 := by
    rw [abs_of_nonneg (by linarith)]; linarith
  have habs_sub : |2 * Real.cos (x * Real.pi / 2) - 1| ≤
      max |2 * ((cHiNum j : ℝ) / (D1 : ℝ)) - 1| |2 * ((cLoNum j : ℝ) / (D2 : ℝ)) - 1| := by
    rw [abs_le]
    constructor
    · have : -(2 * ((cLoNum j : ℝ) / (D2 : ℝ)) - 1) ≤ |2 * ((cLoNum j : ℝ) / (D2 : ℝ)) - 1| :=
        neg_le_abs _
      linarith [le_max_right |2 * ((cHiNum j : ℝ) / (D1 : ℝ)) - 1| |2 * ((cLoNum j : ℝ) / (D2 : ℝ)) - 1|]
    · have : 2 * ((cHiNum j : ℝ) / (D1 : ℝ)) - 1 ≤ |2 * ((cHiNum j : ℝ) / (D1 : ℝ)) - 1| :=
        le_abs_self _
      linarith [le_max_left |2 * ((cHiNum j : ℝ) / (D1 : ℝ)) - 1| |2 * ((cLoNum j : ℝ) / (D2 : ℝ)) - 1|]
  -- Extract rational endpoint inequalities from checkEndpt
  have hD1_pos : (0 : ℝ) < (D1 : ℝ) := by unfold D1; norm_num
  have hD2_pos : (0 : ℝ) < (D2 : ℝ) := by unfold D2; norm_num
  have hendpt : ∀ pt : ℕ, checkEndpt j pt = true →
      (max |2 * ((cHiNum j : ℝ) / (D1 : ℝ)) - 1| |2 * ((cLoNum j : ℝ) / (D2 : ℝ)) - 1| / 3) *
        ((W18_180 (fold180 pt) : ℝ) / 18) +
      ((2 * ((cHiNum j : ℝ) / (D1 : ℝ)) + 1) / 3) *
        ((W18_180 (fold180 (pt + 180)) : ℝ) / 18) ≤
      (999 / 1000 : ℝ) * ((W18_270 pt : ℝ) / 18) := by
    intro pt hchk
    unfold checkEndpt at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hb1, hb2⟩ := hchk
    have hb1' : (1000 : ℝ) * (((Int.natAbs (2 * cHiNum j - D1) : ℕ) : ℝ) * (W18_180 (fold180 pt) : ℝ) +
        (2 * (cHiNum j : ℝ) + (D1 : ℝ)) * (W18_180 (fold180 (pt + 180)) : ℝ)) ≤
        3 * 999 * (D1 : ℝ) * (W18_270 pt : ℝ) := by
      have hcast := Int.cast_le (R := ℝ).mpr hb1
      simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_ofNat] at hcast
      exact hcast
    have hb2' : (1000 : ℝ) * (((Int.natAbs (2 * cLoNum j - D2) : ℕ) : ℝ) * (D1 : ℝ) * (W18_180 (fold180 pt) : ℝ) +
        (2 * (cHiNum j : ℝ) + (D1 : ℝ)) * (D2 : ℝ) * (W18_180 (fold180 (pt + 180)) : ℝ)) ≤
        3 * 999 * (D1 : ℝ) * (D2 : ℝ) * (W18_270 pt : ℝ) := by
      have hcast := Int.cast_le (R := ℝ).mpr hb2
      simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_ofNat] at hcast
      exact hcast
    have ha1 : |2 * ((cHiNum j : ℝ) / (D1 : ℝ)) - 1| =
        ((Int.natAbs (2 * cHiNum j - D1) : ℕ) : ℝ) / (D1 : ℝ) := by
      have : 2 * ((cHiNum j : ℝ) / (D1 : ℝ)) - 1 = ((2 * cHiNum j - D1 : ℤ) : ℝ) / (D1 : ℝ) := by
        push_cast; field_simp
      rw [this, abs_div, abs_of_pos hD1_pos]
      congr 1
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have ha2 : |2 * ((cLoNum j : ℝ) / (D2 : ℝ)) - 1| =
        ((Int.natAbs (2 * cLoNum j - D2) : ℕ) : ℝ) / (D2 : ℝ) := by
      have : 2 * ((cLoNum j : ℝ) / (D2 : ℝ)) - 1 = ((2 * cLoNum j - D2 : ℤ) : ℝ) / (D2 : ℝ) := by
        push_cast; field_simp
      rw [this, abs_div, abs_of_pos hD2_pos]
      congr 1
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hD1ne : (D1 : ℝ) ≠ 0 := ne_of_gt hD1_pos
    have hD2ne : (D2 : ℝ) ≠ 0 := ne_of_gt hD2_pos
    set A1 : ℝ := ((Int.natAbs (2 * cHiNum j - D1) : ℕ) : ℝ)
    set A2 : ℝ := ((Int.natAbs (2 * cLoNum j - D2) : ℕ) : ℝ)
    set C1 : ℝ := (cHiNum j : ℝ)
    set d1 : ℝ := (D1 : ℝ)
    set d2 : ℝ := (D2 : ℝ)
    set WP : ℝ := (W18_180 (fold180 pt) : ℝ)
    set WM : ℝ := (W18_180 (fold180 (pt + 180)) : ℝ)
    set WW : ℝ := (W18_270 pt : ℝ)
    rcases le_total |2 * (C1 / d1) - 1| |2 * ((cLoNum j : ℝ) / d2) - 1| with hle | hle
    · rw [max_eq_right hle, ha2]
      have hdiv := div_le_div_of_nonneg_right hb2'
        (show (0 : ℝ) ≤ 1000 * 3 * 18 * d1 * d2 by positivity)
      have hL : A2 / d2 / 3 * (WP / 18) + (2 * (C1 / d1) + 1) / 3 * (WM / 18) =
          1000 * (A2 * d1 * WP + (2 * C1 + d1) * d2 * WM) / (1000 * 3 * 18 * d1 * d2) := by
        field_simp [hD1ne, hD2ne]
      have hR : (999 / 1000 : ℝ) * (WW / 18) =
          3 * 999 * d1 * d2 * WW / (1000 * 3 * 18 * d1 * d2) := by
        field_simp [hD1ne, hD2ne]
      rw [hL, hR]; exact hdiv
    · rw [max_eq_left hle, ha1]
      have hdiv := div_le_div_of_nonneg_right hb1'
        (show (0 : ℝ) ≤ 1000 * 3 * 18 * d1 by positivity)
      have hL : A1 / d1 / 3 * (WP / 18) + (2 * (C1 / d1) + 1) / 3 * (WM / 18) =
          1000 * (A1 * WP + (2 * C1 + d1) * WM) / (1000 * 3 * 18 * d1) := by
        field_simp [hD1ne]
      have hR : (999 / 1000 : ℝ) * (WW / 18) =
          3 * 999 * d1 * WW / (1000 * 3 * 18 * d1) := by
        field_simp [hD1ne]
      rw [hL, hR]; exact hdiv
  have ⟨hchk0, hchk1⟩ := checkEndpt_of_lt hj
  have h0 := hendpt j hchk0
  have h1 := hendpt (j + 1) hchk1
  have hW_p_nonneg : 0 ≤ W0 (fold01 (3 * x / 2)) := by linarith [W0_ge (fold01 (3 * x / 2))]
  have hW_m_nonneg : 0 ≤ W0 (fold01 (3 * x / 2 + 1)) := by linarith [W0_ge (fold01 (3 * x / 2 + 1))]
  have hstep1 :
      (|2 * Real.cos (x * Real.pi / 2) - 1| / 3) * W0 (fold01 (3 * x / 2)) +
      (|2 * Real.cos (x * Real.pi / 2) + 1| / 3) * W0 (fold01 (3 * x / 2 + 1)) ≤
      (max |2 * ((cHiNum j : ℝ) / (D1 : ℝ)) - 1| |2 * ((cLoNum j : ℝ) / (D2 : ℝ)) - 1| / 3) *
        W0 (fold01 (3 * x / 2)) +
      ((2 * ((cHiNum j : ℝ) / (D1 : ℝ)) + 1) / 3) * W0 (fold01 (3 * x / 2 + 1)) := by
    gcongr
  rw [h3x1, h3x, fold01_on_180 (by omega) ht0 ht1, fold01_on_180 (by omega) ht0 ht1] at hstep1
  rw [show j + 180 + 1 = j + 1 + 180 by omega] at hstep1
  have hW_x : W0 x = (1 - t) * ((W18_270 j : ℝ) / 18) + t * ((W18_270 (j + 1) : ℝ) / 18) := by
    rw [hx_eq, W0_on_270 hj ht0 ht1]
  rw [hW_x]
  calc (|2 * Real.cos (x * Real.pi / 2) - 1| / 3) * W0 (fold01 (3 * x / 2)) +
       (|2 * Real.cos (x * Real.pi / 2) + 1| / 3) * W0 (fold01 (3 * x / 2 + 1))
      = (|2 * Real.cos (x * Real.pi / 2) - 1| / 3) *
          ((1 - t) * ((W18_180 (fold180 j) : ℝ) / 18) + t * ((W18_180 (fold180 (j + 1)) : ℝ) / 18)) +
        (|2 * Real.cos (x * Real.pi / 2) + 1| / 3) *
          ((1 - t) * ((W18_180 (fold180 (j + 180)) : ℝ) / 18) + t * ((W18_180 (fold180 (j + 1 + 180)) : ℝ) / 18)) := by
          rw [h3x1, h3x, fold01_on_180 (by omega) ht0 ht1, fold01_on_180 (by omega) ht0 ht1,
            show j + 180 + 1 = j + 1 + 180 by omega]
    _ ≤ _ := hstep1
    _ ≤ (999 / 1000 : ℝ) * ((1 - t) * ((W18_270 j : ℝ) / 18) + t * ((W18_270 (j + 1) : ℝ) / 18)) := by
        nlinarith

lemma fsum_one_step_bound {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {N : ℕ} (hN : 3 ≤ N) :
    ‖fsum (x * Real.pi) N‖ / ((N : ℝ) * W0 x) ≤
      (999 / 1000 : ℝ) *
        max (‖fsum (fold01 (3 * x / 2) * Real.pi) (2 * (N / 3))‖ /
              ((2 * (N / 3) : ℕ) * W0 (fold01 (3 * x / 2))))
            (‖fsum (fold01 (3 * x / 2 + 1) * Real.pi) (2 * (N / 3))‖ /
              ((2 * (N / 3) : ℕ) * W0 (fold01 (3 * x / 2 + 1)))) +
      2 / ((N : ℝ) * 1000) := by
  set q := N / 3
  have hq : 1 ≤ q := by omega
  have h3q_le : 3 * q ≤ N := Nat.mul_div_le N 3
  have hrem_le : N - 3 * q ≤ 2 := by omega
  have hdiff : ‖fsum (x * Real.pi) N‖ ≤ ‖fsum (x * Real.pi) (3 * q)‖ + 2 := by
    have hsplit : fsum (x * Real.pi) N = fsum (x * Real.pi) (3 * q) +
        ∑ k ∈ Finset.Ico (3 * q) N, (s k : ℂ) * e ((k : ℝ) * (x * Real.pi)) := by
      unfold fsum
      rw [← Finset.sum_range_add_sum_Ico _ h3q_le]
    rw [hsplit]
    calc ‖fsum (x * Real.pi) (3 * q) + _‖
        ≤ ‖fsum (x * Real.pi) (3 * q)‖ + ‖∑ k ∈ Finset.Ico (3 * q) N, _‖ := norm_add_le _ _
      _ ≤ ‖fsum (x * Real.pi) (3 * q)‖ + ∑ k ∈ Finset.Ico (3 * q) N, ‖(s k : ℂ) * e ((k : ℝ) * (x * Real.pi))‖ := by
          gcongr; exact norm_sum_le _ _
      _ = ‖fsum (x * Real.pi) (3 * q)‖ + ((N - 3 * q : ℕ) : ℝ) := by
          congr 1
          trans (∑ _k ∈ Finset.Ico (3 * q) N, (1 : ℝ))
          · refine Finset.sum_congr rfl fun k _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_s, norm_e, mul_one]
          · simp
      _ ≤ ‖fsum (x * Real.pi) (3 * q)‖ + 2 := by
          have : ((N - 3 * q : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hrem_le
          linarith
  have h3q_pos : (0 : ℝ) < (3 * q : ℕ) := by exact_mod_cast (by omega : 0 < 3 * q)
  have h2q_pos : (0 : ℝ) < (2 * q : ℕ) := by exact_mod_cast (by omega : 0 < 2 * q)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hW_pos : (0 : ℝ) < W0 x := by linarith [W0_ge x]
  have hWp_pos : (0 : ℝ) < W0 (fold01 (3 * x / 2)) := by linarith [W0_ge (fold01 (3 * x / 2))]
  have hWm_pos : (0 : ℝ) < W0 (fold01 (3 * x / 2 + 1)) := by linarith [W0_ge (fold01 (3 * x / 2 + 1))]
  have h3q_bound : ‖fsum (x * Real.pi) (3 * q)‖ / ((3 * q : ℕ) : ℝ) ≤
      (|2 * Real.cos (x * Real.pi / 2) - 1| / 3) *
        (‖fsum (fold01 (3 * x / 2) * Real.pi) (2 * q)‖ / ((2 * q : ℕ) : ℝ)) +
      (|2 * Real.cos (x * Real.pi / 2) + 1| / 3) *
        (‖fsum (fold01 (3 * x / 2 + 1) * Real.pi) (2 * q)‖ / ((2 * q : ℕ) : ℝ)) := by
    rw [fsum_three_mul (x * Real.pi) q]
    rw [show 3 * (x * Real.pi) / 2 = (3 * x / 2) * Real.pi by ring]
    rw [show (3 * x / 2) * Real.pi + Real.pi = (3 * x / 2 + 1) * Real.pi by ring]
    have htri := norm_add_le
      (((1 + e (x * Real.pi) - e (x * Real.pi / 2)) / 2) * fsum ((3 * x / 2) * Real.pi) (2 * q))
      (((1 + e (x * Real.pi) + e (x * Real.pi / 2)) / 2) * fsum ((3 * x / 2 + 1) * Real.pi) (2 * q))
    rw [norm_mul, norm_mul, norm_div, norm_div, Complex.norm_ofNat, norm_coeff_sub, norm_coeff_add] at htri
    rw [← norm_fsum_fold01 (3 * x / 2) (2 * q), ← norm_fsum_fold01 (3 * x / 2 + 1) (2 * q)] at htri
    have hdiv := div_le_div_of_nonneg_right htri (le_of_lt h3q_pos)
    refine le_trans hdiv ?_
    have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    push_cast
    apply le_of_eq
    field_simp
  set M := max (‖fsum (fold01 (3 * x / 2) * Real.pi) (2 * q)‖ / ((2 * q : ℕ) * W0 (fold01 (3 * x / 2))))
               (‖fsum (fold01 (3 * x / 2 + 1) * Real.pi) (2 * q)‖ / ((2 * q : ℕ) * W0 (fold01 (3 * x / 2 + 1))))
  have hM_p : ‖fsum (fold01 (3 * x / 2) * Real.pi) (2 * q)‖ / ((2 * q : ℕ) : ℝ) ≤
      M * W0 (fold01 (3 * x / 2)) := by
    have hle : ‖fsum (fold01 (3 * x / 2) * Real.pi) (2 * q)‖ /
        ((2 * q : ℕ) * W0 (fold01 (3 * x / 2))) ≤ M := le_max_left _ _
    rw [div_mul_eq_div_div, div_le_iff₀ hWp_pos] at hle
    exact hle
  have hM_m : ‖fsum (fold01 (3 * x / 2 + 1) * Real.pi) (2 * q)‖ / ((2 * q : ℕ) : ℝ) ≤
      M * W0 (fold01 (3 * x / 2 + 1)) := by
    have hle : ‖fsum (fold01 (3 * x / 2 + 1) * Real.pi) (2 * q)‖ /
        ((2 * q : ℕ) * W0 (fold01 (3 * x / 2 + 1))) ≤ M := le_max_right _ _
    rw [div_mul_eq_div_div, div_le_iff₀ hWm_pos] at hle
    exact hle
  have h3q_M : ‖fsum (x * Real.pi) (3 * q)‖ / ((3 * q : ℕ) : ℝ) ≤ (999 / 1000 : ℝ) * M * W0 x := by
    have hstep : ‖fsum (x * Real.pi) (3 * q)‖ / ((3 * q : ℕ) : ℝ) ≤
        M * ((|2 * Real.cos (x * Real.pi / 2) - 1| / 3) * W0 (fold01 (3 * x / 2)) +
             (|2 * Real.cos (x * Real.pi / 2) + 1| / 3) * W0 (fold01 (3 * x / 2 + 1))) := by
      calc _ ≤ _ := h3q_bound
        _ ≤ (|2 * Real.cos (x * Real.pi / 2) - 1| / 3) * (M * W0 (fold01 (3 * x / 2))) +
            (|2 * Real.cos (x * Real.pi / 2) + 1| / 3) * (M * W0 (fold01 (3 * x / 2 + 1))) := by
            gcongr
        _ = _ := by ring
    have hM_nonneg : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
    calc _ ≤ _ := hstep
      _ ≤ M * ((999 / 1000 : ℝ) * W0 x) := by gcongr; exact W0_contraction hx0 hx1
      _ = _ := by ring
  have h3q_le_N : ((3 * q : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h3q_le
  have hN_part : ‖fsum (x * Real.pi) (3 * q)‖ / ((N : ℝ) * W0 x) ≤ (999 / 1000 : ℝ) * M := by
    have h1 : ‖fsum (x * Real.pi) (3 * q)‖ / ((N : ℝ) * W0 x) ≤
        ‖fsum (x * Real.pi) (3 * q)‖ / (((3 * q : ℕ) : ℝ) * W0 x) := by
      gcongr
    refine le_trans h1 ?_
    rw [div_mul_eq_div_div, div_le_iff₀ hW_pos]
    exact h3q_M
  have h2_part : 2 / ((N : ℝ) * W0 x) ≤ 2 / ((N : ℝ) * 1000) := by
    gcongr; exact W0_ge x
  calc ‖fsum (x * Real.pi) N‖ / ((N : ℝ) * W0 x)
      ≤ (‖fsum (x * Real.pi) (3 * q)‖ + 2) / ((N : ℝ) * W0 x) := by gcongr
    _ = ‖fsum (x * Real.pi) (3 * q)‖ / ((N : ℝ) * W0 x) + 2 / ((N : ℝ) * W0 x) := add_div _ _ _
    _ ≤ (999 / 1000 : ℝ) * M + 2 / ((N : ℝ) * 1000) := add_le_add hN_part h2_part

lemma fsum_iter_bound : ∀ k : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ N0 : ℕ, ∀ N ≥ N0, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ‖fsum (x * Real.pi) N‖ / ((N : ℝ) * W0 x) ≤ (999 / 1000 : ℝ) ^ k / 1000 + ε := by
  intro k
  induction k with
  | zero =>
    intro ε hε
    refine ⟨1, fun N hN x _ => ?_⟩
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hW_ge : (1000 : ℝ) ≤ W0 x := W0_ge x
    have h1 : ‖fsum (x * Real.pi) N‖ / ((N : ℝ) * W0 x) ≤ (N : ℝ) / ((N : ℝ) * 1000) := by
      calc ‖fsum (x * Real.pi) N‖ / ((N : ℝ) * W0 x)
          ≤ (N : ℝ) / ((N : ℝ) * W0 x) := by gcongr; exact norm_fsum_le _ _
        _ ≤ (N : ℝ) / ((N : ℝ) * 1000) := by gcongr
    have h2 : (N : ℝ) / ((N : ℝ) * 1000) = 1 / 1000 := by field_simp
    simp only [pow_zero]; linarith
  | succ k ih =>
    intro ε hε
    obtain ⟨N1, hN1⟩ := ih (ε / 2) (by linarith)
    obtain ⟨N2, hN2⟩ := exists_nat_gt (4 / (1000 * ε))
    refine ⟨max (2 * N1 + 3) (max N2 3), fun N hN x hx => ?_⟩
    have hN3 : 3 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
    have h2q : N1 ≤ 2 * (N / 3) := by
      have : 2 * N1 + 3 ≤ N := le_trans (le_max_left _ _) hN
      omega
    have hN_ge_N2 : (N2 : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    have hrem : 2 / ((N : ℝ) * 1000) ≤ ε / 2 := by
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      rw [div_le_iff₀ (by positivity)]
      have : 4 / (1000 * ε) < (N : ℝ) := lt_of_lt_of_le hN2 hN_ge_N2
      have : 4 < (N : ℝ) * (1000 * ε) := by rwa [div_lt_iff₀ (by positivity)] at this
      linarith
    have hp := hN1 (2 * (N / 3)) h2q (fold01 (3 * x / 2)) (fold01_mem _)
    have hm := hN1 (2 * (N / 3)) h2q (fold01 (3 * x / 2 + 1)) (fold01_mem _)
    have hstep := fsum_one_step_bound hx.1 hx.2 hN3
    have hmax : max _ _ ≤ (999 / 1000 : ℝ) ^ k / 1000 + ε / 2 := max_le hp hm
    calc ‖fsum (x * Real.pi) N‖ / ((N : ℝ) * W0 x)
        ≤ (999 / 1000 : ℝ) * ((999 / 1000 : ℝ) ^ k / 1000 + ε / 2) + ε / 2 := by
          have := mul_le_mul_of_nonneg_left hmax (by norm_num : (0 : ℝ) ≤ 999 / 1000)
          linarith
      _ ≤ (999 / 1000 : ℝ) ^ (k + 1) / 1000 + ε := by
          rw [pow_succ]; nlinarith

lemma tendsto_fsum_div (θ : ℝ) :
    Tendsto (fun N : ℕ => fsum θ N / (N : ℂ)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hpow : Tendsto (fun k : ℕ => (999 / 1000 : ℝ) ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [Metric.tendsto_atTop] at hpow
  obtain ⟨k, hk⟩ := hpow (δ / (2 * 2039)) (by positivity)
  have hk' : (999 / 1000 : ℝ) ^ k < δ / (2 * 2039) := by
    have := hk k le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    exact this
  obtain ⟨N0, hN0⟩ := fsum_iter_bound k (δ / (4 * 2039)) (by positivity)
  refine ⟨max N0 1, fun N hN => ?_⟩
  have hN_ge : N0 ≤ N := le_trans (le_max_left _ _) hN
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (le_trans (le_max_right _ _) hN)
  set x := fold01 (θ / Real.pi)
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := fold01_mem _
  have hnorm_eq : ‖fsum θ N‖ = ‖fsum (x * Real.pi) N‖ := by
    rw [norm_fsum_fold01 (θ / Real.pi) N, div_mul_cancel₀ _ (ne_of_gt Real.pi_pos)]
  have hb := hN0 N hN_ge x hx
  have hW_pos : (0 : ℝ) < W0 x := by linarith [W0_ge x]
  have hW_le : W0 x ≤ 2039 := W0_le x
  rw [dist_zero_right, norm_div, Complex.norm_natCast, hnorm_eq]
  have hmul : ‖fsum (x * Real.pi) N‖ / (N : ℝ) ≤ ((999 / 1000 : ℝ) ^ k / 1000 + δ / (4 * 2039)) * W0 x := by
    rwa [div_mul_eq_div_div, div_le_iff₀ hW_pos] at hb
  have hpos_rhs : 0 ≤ (999 / 1000 : ℝ) ^ k / 1000 + δ / (4 * 2039) := by positivity
  calc ‖fsum (x * Real.pi) N‖ / (N : ℝ)
      ≤ ((999 / 1000 : ℝ) ^ k / 1000 + δ / (4 * 2039)) * 2039 :=
        le_trans hmul (mul_le_mul_of_nonneg_left hW_le hpos_rhs)
    _ < δ := by nlinarith

/-! ## Module 3: Dyadic residue-class 1-letter frequency for `u` -/

lemma geom_root_sum {D t : ℕ} (hD : 0 < D) (ht : t < D) :
    ∑ r ∈ Finset.range D, (e (2 * Real.pi * (t : ℝ) / (D : ℝ))) ^ r =
      if t = 0 then (D : ℂ) else 0 := by
  split_ifs with ht0
  · subst ht0; simp [e]
  · set z := e (2 * Real.pi * (t : ℝ) / (D : ℝ))
    have hz1 : z ≠ 1 := by
      intro heq
      unfold z e at heq
      rw [Complex.exp_eq_one_iff] at heq
      obtain ⟨n, hn⟩ := heq
      have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
      have hre : (2 * Real.pi * (t : ℝ) / (D : ℝ) : ℝ) = (n : ℝ) * (2 * Real.pi) := by
        have : (((2 * Real.pi * (t : ℝ) / (D : ℝ) : ℝ) : ℂ)) * Complex.I =
            (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
          rw [hn]; push_cast; ring
        exact Complex.ofReal_injective (mul_right_cancel₀ hI this)
      have hdiv : (t : ℝ) / (D : ℝ) = (n : ℝ) := by
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        apply mul_left_cancel₀ hpi
        have : 2 * Real.pi * ((t : ℝ) / (D : ℝ)) = 2 * Real.pi * (t : ℝ) / (D : ℝ) := by ring
        linarith
      have h0 : (0 : ℝ) < (t : ℝ) / (D : ℝ) := by positivity
      have h1 : (t : ℝ) / (D : ℝ) < 1 := by
        rw [div_lt_one (by positivity)]; exact_mod_cast ht
      have hn0 : (0 : ℤ) < n := by exact_mod_cast (by linarith : (0 : ℝ) < (n : ℝ))
      have hn1 : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < (1 : ℝ))
      omega
    have hzD : z ^ D = 1 := by
      unfold z
      rw [← e_nat_mul]
      have hDne : (D : ℝ) ≠ 0 := by positivity
      rw [show (D : ℝ) * (2 * Real.pi * (t : ℝ) / (D : ℝ)) = (t : ℝ) * (2 * Real.pi) by field_simp]
      rw [e_nat_mul, e_two_pi, one_pow]
    have hgs := geom_sum_mul z D
    rw [hzD, sub_self] at hgs
    exact mul_eq_zero.mp hgs |>.resolve_right (sub_ne_zero.mpr hz1)

lemma sum_dyadic_s_eq (d a N : ℕ) :
    ((2 ^ d : ℕ) : ℂ) * (∑ j ∈ Finset.range N, (s (2 ^ d * j + a) : ℂ)) =
      ∑ r ∈ Finset.range (2 ^ d),
        e (-(2 * Real.pi * (r : ℝ) * (a : ℝ) / ((2 ^ d : ℕ) : ℝ))) *
          (fsum (2 * Real.pi * (r : ℝ) / ((2 ^ d : ℕ) : ℝ)) (2 ^ d * N + a) -
           fsum (2 * Real.pi * (r : ℝ) / ((2 ^ d : ℕ) : ℝ)) a) := by
  set D := 2 ^ d
  have hD : 0 < D := by positivity
  have hdiff : ∀ r : ℕ,
      fsum (2 * Real.pi * (r : ℝ) / (D : ℝ)) (D * N + a) -
      fsum (2 * Real.pi * (r : ℝ) / (D : ℝ)) a =
        ∑ m ∈ Finset.range (D * N),
          (s (a + m) : ℂ) * e (((a + m : ℕ) : ℝ) * (2 * Real.pi * (r : ℝ) / (D : ℝ))) := by
    intro r
    unfold fsum
    rw [show D * N + a = a + D * N by omega]
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right a (D * N)), add_sub_cancel_left]
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
  simp_rw [hdiff, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ m : ℕ,
      ∑ r ∈ Finset.range D,
        e (-(2 * Real.pi * (r : ℝ) * (a : ℝ) / (D : ℝ))) *
          ((s (a + m) : ℂ) * e (((a + m : ℕ) : ℝ) * (2 * Real.pi * (r : ℝ) / (D : ℝ)))) =
      (s (a + m) : ℂ) * ∑ r ∈ Finset.range D, (e (2 * Real.pi * (m : ℝ) / (D : ℝ))) ^ r := by
    intro m
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← e_nat_mul]
    have hexp : e (-(2 * Real.pi * (r : ℝ) * (a : ℝ) / (D : ℝ))) *
        e (((a + m : ℕ) : ℝ) * (2 * Real.pi * (r : ℝ) / (D : ℝ))) =
        e ((r : ℝ) * (2 * Real.pi * (m : ℝ) / (D : ℝ))) := by
      rw [← e_add]; congr 1; push_cast; ring
    calc _ = (s (a + m) : ℂ) * (e (-(2 * Real.pi * (r : ℝ) * (a : ℝ) / (D : ℝ))) *
              e (((a + m : ℕ) : ℝ) * (2 * Real.pi * (r : ℝ) / (D : ℝ)))) := by ring
      _ = _ := by rw [hexp]
  simp_rw [hinner]
  -- Split range (D * N) into j ∈ range N and t ∈ range D
  have hsplit : ∀ (M : ℕ) (g : ℕ → ℂ),
      ∑ m ∈ Finset.range (D * M), g m =
        ∑ j ∈ Finset.range M, ∑ t ∈ Finset.range D, g (D * j + t) := by
    intro M g
    induction M with
    | zero => simp
    | succ M ih =>
      rw [show D * (M + 1) = D * M + D by ring, Finset.sum_range_add, ih, Finset.sum_range_succ]
  rw [hsplit]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hper_t : ∀ t ∈ Finset.range D,
      (s (a + (D * j + t)) : ℂ) * ∑ r ∈ Finset.range D, (e (2 * Real.pi * ((D * j + t : ℕ) : ℝ) / (D : ℝ))) ^ r =
      if t = 0 then (D : ℂ) * (s (D * j + a) : ℂ) else 0 := by
    intro t ht
    have htlt : t < D := Finset.mem_range.mp ht
    have heq : e (2 * Real.pi * ((D * j + t : ℕ) : ℝ) / (D : ℝ)) =
        e (2 * Real.pi * (t : ℝ) / (D : ℝ)) := by
      have hDne : (D : ℝ) ≠ 0 := by positivity
      rw [show 2 * Real.pi * ((D * j + t : ℕ) : ℝ) / (D : ℝ) =
          (j : ℝ) * (2 * Real.pi) + 2 * Real.pi * (t : ℝ) / (D : ℝ) by push_cast; field_simp]
      rw [e_add, e_nat_mul, e_two_pi, one_pow, one_mul]
    rw [heq, geom_root_sum hD htlt]
    split_ifs with ht0
    · subst ht0; rw [show a + (D * j + 0) = D * j + a by omega]; ring
    · ring
  rw [Finset.sum_congr rfl hper_t, Finset.sum_ite_eq' (Finset.range D) 0]
  simp [Finset.mem_range.mpr hD]

lemma tendsto_dyadic_s (d a : ℕ) :
    Tendsto (fun N : ℕ => (∑ j ∈ Finset.range N, s (2 ^ d * j + a)) / (N : ℝ)) atTop (nhds 0) := by
  set D := 2 ^ d
  have hD_pos : (0 : ℝ) < D := by positivity
  have hterm : ∀ r : ℕ,
      Tendsto (fun N : ℕ =>
        e (-(2 * Real.pi * (r : ℝ) * (a : ℝ) / (D : ℝ))) *
          (fsum (2 * Real.pi * (r : ℝ) / (D : ℝ)) (D * N + a) -
           fsum (2 * Real.pi * (r : ℝ) / (D : ℝ)) a) / ((D : ℂ) * (N : ℂ))) atTop (nhds 0) := by
    intro r
    set θ := 2 * Real.pi * (r : ℝ) / (D : ℝ)
    have hf1 : Tendsto (fun N : ℕ => fsum θ (D * N + a) / ((D * N + a : ℕ) : ℂ)) atTop (nhds 0) := by
      have hsub : Tendsto (fun N : ℕ => D * N + a) atTop atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro b; exact ⟨b, fun n hn => by have : 1 ≤ D := Nat.one_le_two_pow; nlinarith⟩
      exact (tendsto_fsum_div θ).comp hsub
    have hratio : Tendsto (fun N : ℕ => ((D * N + a : ℕ) : ℂ) / ((D : ℂ) * (N : ℂ))) atTop (nhds 1) := by
      have h1 : Tendsto (fun N : ℕ => (1 : ℂ) + (a : ℂ) / ((D : ℂ) * (N : ℂ))) atTop (nhds (1 + 0)) := by
        refine tendsto_const_nhds.add ?_
        have hDN : Tendsto (fun N : ℕ => (D : ℝ) * (N : ℝ)) atTop atTop :=
          Tendsto.const_mul_atTop hD_pos tendsto_natCast_atTop_atTop
        have hzero : Tendsto (fun N : ℕ => ((D : ℝ) * (N : ℝ))⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp hDN
        have hC : Tendsto (fun N : ℕ => (a : ℂ) * (((((D : ℝ) * (N : ℝ))⁻¹ : ℝ) : ℂ))) atTop (nhds ((a : ℂ) * (0 : ℂ))) :=
          tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hzero)
        rw [mul_zero] at hC
        refine hC.congr fun N => ?_
        push_cast; rw [div_eq_mul_inv]
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      have hDne : (D : ℂ) ≠ 0 := by exact_mod_cast (by positivity : D ≠ 0)
      push_cast; field_simp
    have hp1 : Tendsto (fun N : ℕ => fsum θ (D * N + a) / ((D : ℂ) * (N : ℂ))) atTop (nhds 0) := by
      have hmul := hf1.mul hratio
      rw [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hne : ((D * N + a : ℕ) : ℂ) ≠ 0 := by
        have : 1 ≤ D := Nat.one_le_two_pow
        exact_mod_cast (by nlinarith : D * N + a ≠ 0)
      field_simp
    have hp2 : Tendsto (fun N : ℕ => fsum θ a / ((D : ℂ) * (N : ℂ))) atTop (nhds 0) := by
      have hDN : Tendsto (fun N : ℕ => (D : ℝ) * (N : ℝ)) atTop atTop :=
        Tendsto.const_mul_atTop hD_pos tendsto_natCast_atTop_atTop
      have hzero : Tendsto (fun N : ℕ => ((D : ℝ) * (N : ℝ))⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp hDN
      have hC := tendsto_const_nhds (x := fsum θ a) |>.mul
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hzero)
      rw [Complex.ofReal_zero, mul_zero] at hC
      refine hC.congr fun N => ?_
      dsimp only [Function.comp_def]; push_cast; rw [div_eq_mul_inv]
    have hsub := hp1.sub hp2
    rw [sub_zero] at hsub
    have hmul := tendsto_const_nhds (x := e (-(2 * Real.pi * (r : ℝ) * (a : ℝ) / (D : ℝ)))) |>.mul hsub
    rw [mul_zero] at hmul
    refine hmul.congr fun N => ?_
    ring
  have hsum : Tendsto (fun N : ℕ =>
      ∑ r ∈ Finset.range D,
        e (-(2 * Real.pi * (r : ℝ) * (a : ℝ) / (D : ℝ))) *
          (fsum (2 * Real.pi * (r : ℝ) / (D : ℝ)) (D * N + a) -
           fsum (2 * Real.pi * (r : ℝ) / (D : ℝ)) a) / ((D : ℂ) * (N : ℂ))) atTop (nhds 0) := by
    simpa using tendsto_finsetSum (Finset.range D) fun r _ => hterm r
  have hC : Tendsto (fun N : ℕ => (((∑ j ∈ Finset.range N, s (D * j + a)) / (N : ℝ) : ℝ) : ℂ)) atTop (nhds 0) := by
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hDne : (D : ℂ) ≠ 0 := by exact_mod_cast (by positivity : D ≠ 0)
    have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    rw [← Finset.sum_div, ← sum_dyadic_s_eq d a N]
    dsimp only [D]
    push_cast
    have h2d : ((2 : ℂ) ^ d) ≠ 0 := pow_ne_zero d (by norm_num)
    field_simp [h2d, hNne]
  exact (Complex.continuous_re.continuousAt.tendsto.comp hC).congr fun N => by simp

/-! ## Module 4: Factor frequencies of `u` along all dyadic residue classes -/

lemma list_strong_rec {α : Type*} {P : List α → Prop}
    (h : ∀ l : List α, (∀ l' : List α, l'.length < l.length → P l') → P l) : ∀ l, P l :=
  fun l => Nat.strongRecOn (motive := fun n => ∀ l : List α, l.length = n → P l) l.length
    (fun _ ih l hl => h l fun l' hlt => ih l'.length (hl ▸ hlt) l' rfl) l rfl

def occursU : List Bool → ℕ → Bool
  | [], _ => true
  | c :: v, k => decide (u k = c) && occursU v (k + 1)

def cntU (v : List Bool) (d a N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, if occursU v (2 ^ d * j + a) then (1 : ℝ) else 0

noncomputable def avgU (v : List Bool) (d a N : ℕ) : ℝ := cntU v d a N / (N : ℝ)

lemma cntU_nonneg (v : List Bool) (d a N : ℕ) : 0 ≤ cntU v d a N := by
  unfold cntU; apply Finset.sum_nonneg; intro j _; split_ifs <;> norm_num

lemma cntU_le (v : List Bool) (d a N : ℕ) : cntU v d a N ≤ N := by
  unfold cntU
  calc ∑ j ∈ Finset.range N, (if occursU v (2 ^ d * j + a) then (1 : ℝ) else 0)
      ≤ ∑ _j ∈ Finset.range N, (1 : ℝ) := Finset.sum_le_sum fun j _ => by split_ifs <;> norm_num
    _ = N := by simp

lemma avgU_mem_Icc (v : List Bool) (d a N : ℕ) :
    0 ≤ avgU v d a N ∧ avgU v d a N ≤ 1 := by
  unfold avgU
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    exact ⟨div_nonneg (cntU_nonneg _ _ _ _) (le_of_lt hNpos),
      (div_le_one hNpos).mpr (cntU_le _ _ _ _)⟩

lemma tendsto_avgU_nil (d a : ℕ) :
    Tendsto (fun N : ℕ => avgU [] d a N) atTop (nhds 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  simp [avgU, cntU, occursU, hNne]

lemma tendsto_avgU_singleton (c : Bool) (d a : ℕ) :
    Tendsto (fun N : ℕ => avgU [c] d a N) atTop (nhds (1 / 2)) := by
  have hs := tendsto_dyadic_s d a
  have h1 : ∀ N ≥ 1, avgU [c] d a N =
      1 / 2 + (if c then -(1 / 2 : ℝ) else 1 / 2) *
        ((∑ j ∈ Finset.range N, s (2 ^ d * j + a)) / (N : ℝ)) := by
    intro N hN
    have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    unfold avgU cntU
    have hsum : ∑ j ∈ Finset.range N, (if occursU [c] (2 ^ d * j + a) then (1 : ℝ) else 0) =
        ∑ j ∈ Finset.range N, ((1 / 2 : ℝ) + (if c then -(1 / 2 : ℝ) else 1 / 2) * s (2 ^ d * j + a)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [occursU, Bool.and_true, s]
      cases c <;> cases u (2 ^ d * j + a) <;> norm_num
    rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum]
    field_simp
  have hlim : Tendsto (fun N : ℕ =>
      1 / 2 + (if c then -(1 / 2 : ℝ) else 1 / 2) *
        ((∑ j ∈ Finset.range N, s (2 ^ d * j + a)) / (N : ℝ))) atTop (nhds (1 / 2)) := by
    have := tendsto_const_nhds (x := (1 / 2 : ℝ)) |>.add
      (tendsto_const_nhds (x := if c then -(1 / 2 : ℝ) else 1 / 2) |>.mul hs)
    simpa using this
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  exact (h1 N hN).symm

/-- Reduce a factor `v` of `u` starting at `3 * q + r` to an optional factor at `2 * q + shiftU r`. -/
def shiftU : Fin 3 → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1

def reduceU : Fin 3 → List Bool → Option (List Bool)
  | _, [] => some []
  | 0, [a] => some [a]
  | 0, a :: b :: rest =>
      if a = b then (reduceU 2 rest).map (a :: ·) else none
  | 1, a :: rest => (reduceU 2 rest).map (a :: ·)
  | 2, a :: rest => (reduceU 0 rest).map ((!a) :: ·)

def occursUOpt : Option (List Bool) → ℕ → Bool
  | none, _ => false
  | some v, k => occursU v k

lemma occursU_three_mul : ∀ (v : List Bool) (r : Fin 3) (q : ℕ),
    occursU v (3 * q + r.val) = occursUOpt (reduceU r v) (2 * q + shiftU r) := by
  intro v
  induction v using list_strong_rec with
  | h v ih =>
    intro r q
    fin_cases r
    · match v with
      | [] => simp [occursU, reduceU, occursUOpt]
      | [a] => simp [occursU, reduceU, occursUOpt, shiftU, u_mul_three]
      | a :: b :: rest =>
        have hrec := ih rest (by simp) 2 q
        simp only [Fin.val_two] at hrec
        dsimp only
        simp only [occursU, reduceU, shiftU, Nat.add_zero,
          u_mul_three, u_mul_three_add_one]
        have h32 : 3 * q + 1 + 1 = 3 * q + 2 := by omega
        rw [h32, hrec]
        by_cases hab : a = b
        · subst hab
          simp only [↓reduceIte]
          cases hopt : reduceU 2 rest with
          | none => simp [occursUOpt]
          | some v' => simp [occursUOpt, occursU, shiftU]
        · simp only [hab, ↓reduceIte, occursUOpt]
          cases h : u (2 * q) <;> cases a <;> cases b <;> simp_all
    · match v with
      | [] => simp [occursU, reduceU, occursUOpt]
      | a :: rest =>
        have hrec := ih rest (by simp) 2 q
        simp only [Fin.val_two] at hrec
        simp only [Fin.mk_one, occursU, reduceU, shiftU, Nat.add_zero,
          u_mul_three_add_one]
        have h32 : 3 * q + 1 + 1 = 3 * q + 2 := by omega
        rw [h32, hrec]
        cases hopt : reduceU 2 rest with
        | none => simp [occursUOpt]
        | some v' => simp [occursUOpt, occursU, shiftU]
    · match v with
      | [] => simp [occursU, reduceU, occursUOpt]
      | a :: rest =>
        have hrec := ih rest (by simp) 0 (q + 1)
        simp only [Fin.val_zero, Nat.add_zero] at hrec
        simp only [Fin.reduceFinMk, occursU, reduceU, shiftU, u_mul_three_add_two]
        have h33 : 3 * q + 2 + 1 = 3 * (q + 1) := by omega
        rw [h33, hrec]
        have hnot : decide ((!u (2 * q + 1)) = a) = decide (u (2 * q + 1) = !a) := by
          cases u (2 * q + 1) <;> cases a <;> rfl
        rw [hnot]
        cases hopt : reduceU 0 rest with
        | none => simp [occursUOpt]
        | some v' =>
          simp only [Option.map_some, occursUOpt, occursU, shiftU, Nat.add_zero]
          rw [show 2 * (q + 1) = 2 * q + 1 + 1 by omega]

lemma reduceU_map_not : ∀ (v : List Bool) (r : Fin 3),
    reduceU r (v.map (!·)) = (reduceU r v).map (List.map (!·)) := by
  intro v
  induction v using list_strong_rec with
  | h v ih =>
    intro r
    fin_cases r
    · match v with
      | [] => simp [reduceU]
      | [a] => simp [reduceU]
      | a :: b :: rest =>
        have hrec := ih rest (by simp) 2
        simp only [Fin.zero_eta, List.map_cons, reduceU, hrec]
        by_cases hab : a = b
        · simp [hab, Option.map_map, Function.comp_def]
        · have hiff : ((!a) = (!b)) ↔ (a = b) := by cases a <;> cases b <;> decide
          simp [hiff, hab]
    · match v with
      | [] => simp [reduceU]
      | a :: rest =>
        have hrec := ih rest (by simp) 2
        simp [Fin.mk_one, reduceU, hrec, Option.map_map, Function.comp_def]
    · match v with
      | [] => simp [reduceU]
      | a :: rest =>
        have hrec := ih rest (by simp) 0
        simp [Fin.reduceFinMk, reduceU, hrec, Option.map_map, Function.comp_def]

lemma reduceU_length_le : ∀ (v : List Bool) (r : Fin 3) (v' : List Bool),
    reduceU r v = some v' → v'.length ≤ v.length := by
  intro v
  induction v using list_strong_rec with
  | h v ih =>
    intro r v' hru
    fin_cases r
    · match v with
      | [] => simp [reduceU] at hru; subst hru; simp
      | [x] => simp [reduceU] at hru; subst hru; simp
      | x :: y :: t =>
        dsimp only [reduceU] at hru
        split_ifs at hru
        · simp only [Option.map_eq_some_iff] at hru
          obtain ⟨w, hw, rfl⟩ := hru
          have := ih t (by simp) 2 w hw
          simp; omega
    · match v with
      | [] => simp [reduceU] at hru; subst hru; simp
      | x :: t =>
        simp only [Fin.mk_one, reduceU, Option.map_eq_some_iff] at hru
        obtain ⟨w, hw, rfl⟩ := hru
        have := ih t (by simp) 2 w hw
        simp; omega
    · match v with
      | [] => simp [reduceU] at hru; subst hru; simp
      | x :: t =>
        simp only [Fin.reduceFinMk, reduceU, Option.map_eq_some_iff] at hru
        obtain ⟨w, hw, rfl⟩ := hru
        have := ih t (by simp) 0 w hw
        simp; omega

lemma reduceU_length_lt (v : List Bool) (r : Fin 3) (v' : List Bool)
    (hlen : 4 ≤ v.length) (hred : reduceU r v = some v') : v'.length < v.length := by
  match v with
  | [] => simp at hlen
  | [_] => simp at hlen
  | [_, _] => simp at hlen
  | [_, _, _] => simp at hlen
  | a :: b :: c :: d :: rest =>
    fin_cases r
    · dsimp only [reduceU] at hred
      split_ifs at hred
      · simp only [Option.map_map, Option.map_eq_some_iff, Function.comp_def] at hred
        obtain ⟨w2, hw2, rfl⟩ := hred
        have := reduceU_length_le (d :: rest) 0 w2 hw2
        simp at this ⊢; omega
    · dsimp only [reduceU] at hred
      split_ifs at hred
      · simp only [Option.map_map, Option.map_eq_some_iff, Function.comp_def] at hred
        obtain ⟨w3, hw3, rfl⟩ := hred
        have := reduceU_length_le rest 2 w3 hw3
        simp; omega
      · simp at hred
    · dsimp only [reduceU] at hred
      split_ifs at hred
      · simp only [Option.map_map, Option.map_eq_some_iff, Function.comp_def] at hred
        obtain ⟨w2, hw2, rfl⟩ := hred
        have := reduceU_length_le (d :: rest) 2 w2 hw2
        simp at this ⊢; omega
      · simp at hred

/-- For any `(d, a)` and target residue `r : Fin 3`, find `t < 3` with `(2^d * t + a) % 3 = r`. -/
def tOf (d a : ℕ) (r : Fin 3) : ℕ :=
  if (a % 3) = r.val then 0
  else if (2 ^ d + a) % 3 = r.val then 1
  else 2

def bOf (d a : ℕ) (r : Fin 3) : ℕ :=
  2 * ((2 ^ d * tOf d a r + a) / 3) + shiftU r

lemma two_pow_mod_three (d : ℕ) : 2 ^ d % 3 = 1 ∨ 2 ^ d % 3 = 2 := by
  induction d with
  | zero => left; norm_num
  | succ d ih =>
    rw [pow_succ]
    rcases ih with h | h <;> omega

lemma tOf_spec (d a : ℕ) (r : Fin 3) :
    tOf d a r < 3 ∧ (2 ^ d * tOf d a r + a) % 3 = r.val := by
  have h2 := two_pow_mod_three d
  unfold tOf
  rcases r with ⟨r, hr⟩
  rcases h2 with h2 | h2
  · split_ifs <;> omega
  · split_ifs <;> omega

lemma tOf_perm (d a : ℕ) (f : ℕ → ℝ) :
    f 0 + f 1 + f 2 = f (tOf d a 0) + f (tOf d a 1) + f (tOf d a 2) := by
  have h0 := tOf_spec d a 0
  have h1 := tOf_spec d a 1
  have h2 := tOf_spec d a 2
  have h01 : tOf d a 0 ≠ tOf d a 1 := by intro heq; rw [heq] at h0; omega
  have h02 : tOf d a 0 ≠ tOf d a 2 := by intro heq; rw [heq] at h0; omega
  have h12 : tOf d a 1 ≠ tOf d a 2 := by intro heq; rw [heq] at h1; omega
  rcases (show tOf d a 0 = 0 ∨ tOf d a 0 = 1 ∨ tOf d a 0 = 2 by omega) with e0 | e0 | e0 <;>
  rcases (show tOf d a 1 = 0 ∨ tOf d a 1 = 1 ∨ tOf d a 1 = 2 by omega) with e1 | e1 | e1 <;>
  rcases (show tOf d a 2 = 0 ∨ tOf d a 2 = 1 ∨ tOf d a 2 = 2 by omega) with e2 | e2 | e2 <;>
    try omega
  all_goals (rw [e0, e1, e2]; try ring)

def cntUOpt : Option (List Bool) → ℕ → ℕ → ℕ → ℝ
  | none, _, _, _ => 0
  | some v, d, a, N => cntU v d a N

noncomputable def avgUOpt : Option (List Bool) → ℕ → ℕ → ℕ → ℝ
  | none, _, _, _ => 0
  | some v, d, a, N => avgU v d a N

lemma cntU_three_mul (v : List Bool) (d a M : ℕ) :
    cntU v d a (3 * M) =
      cntUOpt (reduceU 0 v) (d + 1) (bOf d a 0) M +
      cntUOpt (reduceU 1 v) (d + 1) (bOf d a 1) M +
      cntUOpt (reduceU 2 v) (d + 1) (bOf d a 2) M := by
  unfold cntU
  rw [sum_range_three_mul]
  have hterm : ∀ m : ℕ,
      (if occursU v (2 ^ d * (3 * m) + a) then (1 : ℝ) else 0) +
      (if occursU v (2 ^ d * (3 * m + 1) + a) then (1 : ℝ) else 0) +
      (if occursU v (2 ^ d * (3 * m + 2) + a) then (1 : ℝ) else 0) =
      (if occursUOpt (reduceU 0 v) (2 ^ (d + 1) * m + bOf d a 0) then (1 : ℝ) else 0) +
      (if occursUOpt (reduceU 1 v) (2 ^ (d + 1) * m + bOf d a 1) then (1 : ℝ) else 0) +
      (if occursUOpt (reduceU 2 v) (2 ^ (d + 1) * m + bOf d a 2) then (1 : ℝ) else 0) := by
    intro m
    rw [show 2 ^ d * (3 * m) + a = 2 ^ d * (3 * m + 0) + a by ring]
    rw [tOf_perm d a (fun t => if occursU v (2 ^ d * (3 * m + t) + a) then (1 : ℝ) else 0)]
    have hidx : ∀ r : Fin 3,
        occursU v (2 ^ d * (3 * m + tOf d a r) + a) =
        occursUOpt (reduceU r v) (2 ^ (d + 1) * m + bOf d a r) := by
      intro r
      have hspec := (tOf_spec d a r).2
      have hdiv : 3 * ((2 ^ d * tOf d a r + a) / 3) + r.val = 2 ^ d * tOf d a r + a := by
        rw [← hspec]; exact Nat.div_add_mod (2 ^ d * tOf d a r + a) 3
      have h1 : 2 ^ d * (3 * m + tOf d a r) + a =
          3 * (2 ^ d * m + (2 ^ d * tOf d a r + a) / 3) + r.val := by
        have hlin : 2 ^ d * (3 * m + tOf d a r) + a = 3 * (2 ^ d * m) + (2 ^ d * tOf d a r + a) := by ring
        omega
      have h2 : 2 * (2 ^ d * m + (2 ^ d * tOf d a r + a) / 3) + shiftU r =
          2 ^ (d + 1) * m + bOf d a r := by
        unfold bOf; rw [pow_succ]; ring
      rw [h1, occursU_three_mul, h2]
    rw [hidx 0, hidx 1, hidx 2]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hopt : ∀ (o : Option (List Bool)) (b : ℕ),
      (∑ m ∈ Finset.range M, if occursUOpt o (2 ^ (d + 1) * m + b) then (1 : ℝ) else 0) =
      cntUOpt o (d + 1) b M := by
    intro o b
    cases o with
    | none => simp [occursUOpt, cntUOpt]
    | some v' => rfl
  rw [hopt, hopt, hopt]

lemma avgU_three_approx (v : List Bool) (d a N : ℕ) (hN : 3 ≤ N) :
    |avgU v d a N -
      (1 / 3 : ℝ) * (avgUOpt (reduceU 0 v) (d + 1) (bOf d a 0) (N / 3) +
                     avgUOpt (reduceU 1 v) (d + 1) (bOf d a 1) (N / 3) +
                     avgUOpt (reduceU 2 v) (d + 1) (bOf d a 2) (N / 3))| ≤ 4 / (N : ℝ) := by
  set M := N / 3
  have hM : 1 ≤ M := by omega
  have h3M_le : 3 * M ≤ N := Nat.mul_div_le N 3
  have hrem : N - 3 * M ≤ 2 := by omega
  have hcnt_diff : 0 ≤ cntU v d a N - cntU v d a (3 * M) ∧ cntU v d a N - cntU v d a (3 * M) ≤ 2 := by
    unfold cntU
    rw [← Finset.sum_range_add_sum_Ico _ h3M_le, add_sub_cancel_left]
    constructor
    · apply Finset.sum_nonneg; intro j _; split_ifs <;> norm_num
    · calc ∑ j ∈ Finset.Ico (3 * M) N, (if occursU v (2 ^ d * j + a) then (1 : ℝ) else 0)
          ≤ ∑ _j ∈ Finset.Ico (3 * M) N, (1 : ℝ) := Finset.sum_le_sum fun j _ => by split_ifs <;> norm_num
        _ = ((N - 3 * M : ℕ) : ℝ) := by simp
        _ ≤ 2 := by exact_mod_cast hrem
  have havg3 : (1 / 3 : ℝ) * (avgUOpt (reduceU 0 v) (d + 1) (bOf d a 0) M +
                              avgUOpt (reduceU 1 v) (d + 1) (bOf d a 1) M +
                              avgUOpt (reduceU 2 v) (d + 1) (bOf d a 2) M) =
      cntU v d a (3 * M) / ((3 * M : ℕ) : ℝ) := by
    rw [cntU_three_mul]
    have hopt : ∀ (o : Option (List Bool)) (b : ℕ), avgUOpt o (d + 1) b M = cntUOpt o (d + 1) b M / (M : ℝ) := by
      intro o b; cases o <;> simp [avgUOpt, cntUOpt, avgU]
    rw [hopt, hopt, hopt]
    have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    push_cast; field_simp
  rw [havg3]
  unfold avgU
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h3Mpos : (0 : ℝ) < (3 * M : ℕ) := by exact_mod_cast (by omega : 0 < 3 * M)
  have hle_cnt : cntU v d a (3 * M) ≤ ((3 * M : ℕ) : ℝ) := cntU_le _ _ _ _
  have h0_cnt : 0 ≤ cntU v d a (3 * M) := cntU_nonneg _ _ _ _
  have hN_sub : (N : ℝ) - ((3 * M : ℕ) : ℝ) ≤ 2 := by
    have : N ≤ 3 * M + 2 := by omega
    have : (N : ℝ) ≤ ((3 * M : ℕ) : ℝ) + 2 := by exact_mod_cast this
    linarith
  have h3M_le_N : ((3 * M : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h3M_le
  have hstep1 : |cntU v d a N / (N : ℝ) - cntU v d a (3 * M) / (N : ℝ)| ≤ 2 / (N : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hNpos, abs_of_nonneg hcnt_diff.1]
    exact div_le_div_of_nonneg_right hcnt_diff.2 (le_of_lt hNpos)
  have hstep2 : |cntU v d a (3 * M) / (N : ℝ) - cntU v d a (3 * M) / ((3 * M : ℕ) : ℝ)| ≤ 2 / (N : ℝ) := by
    have heq : cntU v d a (3 * M) / ((3 * M : ℕ) : ℝ) - cntU v d a (3 * M) / (N : ℝ) =
        (cntU v d a (3 * M) / ((3 * M : ℕ) : ℝ)) * (((N : ℝ) - ((3 * M : ℕ) : ℝ)) / (N : ℝ)) := by
      field_simp
    rw [abs_sub_comm, heq, abs_of_nonneg (by positivity)]
    have h1 : cntU v d a (3 * M) / ((3 * M : ℕ) : ℝ) ≤ 1 := (div_le_one h3Mpos).mpr hle_cnt
    have h2 : ((N : ℝ) - ((3 * M : ℕ) : ℝ)) / (N : ℝ) ≤ 2 / (N : ℝ) := by gcongr
    calc _ ≤ 1 * (2 / (N : ℝ)) := mul_le_mul h1 h2 (by positivity) (by norm_num)
      _ = 2 / (N : ℝ) := one_mul _
  calc |cntU v d a N / (N : ℝ) - cntU v d a (3 * M) / ((3 * M : ℕ) : ℝ)|
      = |(cntU v d a N / (N : ℝ) - cntU v d a (3 * M) / (N : ℝ)) +
         (cntU v d a (3 * M) / (N : ℝ) - cntU v d a (3 * M) / ((3 * M : ℕ) : ℝ))| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ 2 / (N : ℝ) + 2 / (N : ℝ) := add_le_add hstep1 hstep2
    _ = 4 / (N : ℝ) := by ring

/-- Exact limiting frequency `nu v` of factor `v` in `u`. -/
noncomputable def nu : List Bool → ℝ
  | [] => 1
  | [_] => 1 / 2
  | [a, b] => if a = b then 3 / 10 else 2 / 10
  | [a, b, c] =>
      let L0 (x y z : Bool) : ℝ := if x = y then (if x = !z then 3 / 10 else 2 / 10) else 0
      let L2 (x y z : Bool) : ℝ := if y = z then (if !x = y then 3 / 10 else 2 / 10) else 0
      (3 / 8) * (L0 a b c + L2 a b c) + (1 / 8) * (L0 a (!b) c + L2 a (!b) c)
  | a :: b :: c :: d :: rest =>
      let v := a :: b :: c :: d :: rest
      let nuO : Option (List Bool) → ℝ := fun o =>
        match o with
        | none => 0
        | some v' =>
            if h : v'.length < v.length then nu v' else 0
      (1 / 3) * (nuO (reduceU 0 v) + nuO (reduceU 1 v) + nuO (reduceU 2 v))
termination_by v => v.length
decreasing_by
  simp only [v, List.length_cons] at h
  omega

noncomputable def nuOpt : Option (List Bool) → ℝ
  | none => 0
  | some v => nu v

lemma nu_nonneg_le_one : ∀ v : List Bool, 0 ≤ nu v ∧ nu v ≤ 1 := by
  intro v
  induction v using list_strong_rec with
  | h v ih =>
    match v with
    | [] => simp [nu]
    | [_] => norm_num [nu]
    | [a, b] => unfold nu; split_ifs <;> norm_num
    | [a, b, c] =>
      unfold nu; cases a <;> cases b <;> cases c <;> norm_num
    | a :: b :: c :: d :: rest =>
      set v0 := a :: b :: c :: d :: rest
      have hvlen : 4 ≤ v0.length := by simp [v0]
      have heq : nu v0 = (1 / 3) * (nuOpt (reduceU 0 v0) + nuOpt (reduceU 1 v0) + nuOpt (reduceU 2 v0)) := by
        conv_lhs => unfold nu
        simp only [v0]
        have hopt : ∀ r : Fin 3,
            (match reduceU r v0 with
             | none => (0 : ℝ)
             | some v' => if h : v'.length < v0.length then nu v' else 0) =
            nuOpt (reduceU r v0) := by
          intro r
          cases hr : reduceU r v0 with
          | none => simp [nuOpt]
          | some v' =>
            have hlt := reduceU_length_lt v0 r v' hvlen hr
            simp [nuOpt, hlt]
        rw [hopt 0, hopt 1, hopt 2]
      rw [heq]
      have hbound : ∀ r : Fin 3, 0 ≤ nuOpt (reduceU r v0) ∧ nuOpt (reduceU r v0) ≤ 1 := by
        intro r
        cases hr : reduceU r v0 with
        | none => simp [nuOpt]
        | some v' =>
          simp only [nuOpt]
          exact ih v' (reduceU_length_lt v0 r v' hvlen hr)
      have h0 := hbound 0; have h1 := hbound 1; have h2 := hbound 2
      constructor <;> linarith

lemma nu_eq_avg (v : List Bool) (hv : 2 ≤ v.length) :
    nu v = (1 / 3 : ℝ) * (nuOpt (reduceU 0 v) + nuOpt (reduceU 1 v) + nuOpt (reduceU 2 v)) := by
  match v with
  | [a, b] =>
    cases a <;> cases b <;> simp [nu, nuOpt, reduceU] <;> norm_num
  | [a, b, c] =>
    cases a <;> cases b <;> cases c <;> simp [nu, nuOpt, reduceU] <;> norm_num
  | a :: b :: c :: d :: rest =>
    set v0 := a :: b :: c :: d :: rest
    have hvlen : 4 ≤ v0.length := by simp [v0]
    conv_lhs => unfold nu
    simp only [v0]
    have hopt : ∀ r : Fin 3,
        (match reduceU r v0 with
         | none => (0 : ℝ)
         | some v' => if h : v'.length < v0.length then nu v' else 0) =
        nuOpt (reduceU r v0) := by
      intro r
      cases hr : reduceU r v0 with
      | none => simp [nuOpt]
      | some v' =>
        have hlt := reduceU_length_lt v0 r v' hvlen hr
        simp [nuOpt, hlt]
    rw [hopt 0, hopt 1, hopt 2]

lemma nu_map_not : ∀ v : List Bool, nu (v.map (!·)) = nu v := by
  intro v
  induction v using list_strong_rec with
  | h v ih =>
    match v with
    | [] => simp [nu]
    | [_] => simp [nu]
    | [a, b] => cases a <;> cases b <;> simp [nu]
    | [a, b, c] => cases a <;> cases b <;> cases c <;> simp [nu]
    | a :: b :: c :: d :: rest =>
      set v0 := a :: b :: c :: d :: rest
      have hvlen : 4 ≤ v0.length := by simp [v0]
      rw [nu_eq_avg (v0.map (!·)) (by simp [v0]), nu_eq_avg v0 (by omega)]
      have hopt : ∀ r : Fin 3, nuOpt (reduceU r (v0.map (!·))) = nuOpt (reduceU r v0) := by
        intro r
        rw [reduceU_map_not]
        cases hr : reduceU r v0 with
        | none => simp [nuOpt]
        | some v' =>
          simp only [Option.map_some, nuOpt]
          exact ih v' (reduceU_length_lt v0 r v' hvlen hr)
      rw [hopt 0, hopt 1, hopt 2]

lemma tendsto_avgU_len2 (a b : Bool) (d offset : ℕ) :
    Tendsto (fun N : ℕ => avgU [a, b] d offset N) atTop (nhds (nu [a, b])) := by
  have hiter : ∀ k : ℕ, ∀ x y : Bool, ∀ d' a' : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N0 : ℕ, ∀ N ≥ N0, |avgU [x, y] d' a' N - nu [x, y]| ≤ (2 / 3 : ℝ) ^ k + ε := by
    intro k
    induction k with
    | zero =>
      intro x y d' a' ε hε
      refine ⟨1, fun N _ => ?_⟩
      have h1 := avgU_mem_Icc [x, y] d' a' N
      have h2 := nu_nonneg_le_one [x, y]
      rw [pow_zero, abs_le]
      constructor <;> linarith
    | succ k ih =>
      intro x y d' a' ε hε
      -- r = 0 term is length 1 or none
      have h0_lim : Tendsto (fun M : ℕ => avgUOpt (reduceU 0 [x, y]) (d' + 1) (bOf d' a' 0) M)
          atTop (nhds (nuOpt (reduceU 0 [x, y]))) := by
        by_cases hxy : x = y
        · subst hxy; simpa [reduceU, avgUOpt, nuOpt, nu] using tendsto_avgU_singleton x (d' + 1) (bOf d' a' 0)
        · simp [reduceU, hxy, avgUOpt, nuOpt]
      rw [Metric.tendsto_atTop] at h0_lim
      obtain ⟨N0, hN0⟩ := h0_lim (ε / 2) (by linarith)
      obtain ⟨N1, hN1⟩ := ih x (!y) (d' + 1) (bOf d' a' 1) (ε / 2) (by linarith)
      obtain ⟨N2, hN2⟩ := ih (!x) y (d' + 1) (bOf d' a' 2) (ε / 2) (by linarith)
      obtain ⟨N3, hN3⟩ := exists_nat_gt (8 / ε)
      refine ⟨max (3 * max N0 (max N1 N2) + 3) (max N3 3), fun N hN => ?_⟩
      have hN_ge3 : 3 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
      have hM_ge : max N0 (max N1 N2) ≤ N / 3 := by
        have : 3 * max N0 (max N1 N2) + 3 ≤ N := le_trans (le_max_left _ _) hN
        omega
      have hN_ge3' : (N3 : ℝ) ≤ N := by
        exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
      have hrem : 4 / (N : ℝ) ≤ ε / 2 := by
        have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
        rw [div_le_iff₀ hNpos]
        have : 8 / ε < (N : ℝ) := lt_of_lt_of_le hN3 hN_ge3'
        have : 8 < (N : ℝ) * ε := by rwa [div_lt_iff₀ hε] at this
        linarith
      have he0 : |avgUOpt (reduceU 0 [x, y]) (d' + 1) (bOf d' a' 0) (N / 3) - nuOpt (reduceU 0 [x, y])| ≤ ε / 2 :=
        le_of_lt (by simpa [Real.dist_eq] using hN0 (N / 3) (le_trans (le_max_left _ _) hM_ge))
      have he1 : |avgUOpt (reduceU 1 [x, y]) (d' + 1) (bOf d' a' 1) (N / 3) - nuOpt (reduceU 1 [x, y])| ≤ (2 / 3 : ℝ) ^ k + ε / 2 := by
        simpa [reduceU, avgUOpt, nuOpt] using
          hN1 (N / 3) (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM_ge)
      have he2 : |avgUOpt (reduceU 2 [x, y]) (d' + 1) (bOf d' a' 2) (N / 3) - nuOpt (reduceU 2 [x, y])| ≤ (2 / 3 : ℝ) ^ k + ε / 2 := by
        simpa [reduceU, avgUOpt, nuOpt] using
          hN2 (N / 3) (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM_ge)
      have happrox := avgU_three_approx [x, y] d' a' N hN_ge3
      have hnu := nu_eq_avg [x, y] (by simp)
      set A0 := avgUOpt (reduceU 0 [x, y]) (d' + 1) (bOf d' a' 0) (N / 3)
      set A1 := avgUOpt (reduceU 1 [x, y]) (d' + 1) (bOf d' a' 1) (N / 3)
      set A2 := avgUOpt (reduceU 2 [x, y]) (d' + 1) (bOf d' a' 2) (N / 3)
      set L0 := nuOpt (reduceU 0 [x, y])
      set L1 := nuOpt (reduceU 1 [x, y])
      set L2 := nuOpt (reduceU 2 [x, y])
      have htri : |avgU [x, y] d' a' N - nu [x, y]| ≤
          |avgU [x, y] d' a' N - (1 / 3 : ℝ) * (A0 + A1 + A2)| +
          (1 / 3 : ℝ) * (|A0 - L0| + |A1 - L1| + |A2 - L2|) := by
        rw [hnu]
        have h1 : avgU [x, y] d' a' N - (1 / 3 : ℝ) * (L0 + L1 + L2) =
            (avgU [x, y] d' a' N - (1 / 3 : ℝ) * (A0 + A1 + A2)) +
            (1 / 3 : ℝ) * ((A0 - L0) + (A1 - L1) + (A2 - L2)) := by ring
        rw [h1]
        refine le_trans (abs_add_le _ _) ?_
        gcongr
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
        gcongr
        calc |(A0 - L0) + (A1 - L1) + (A2 - L2)|
            ≤ |(A0 - L0) + (A1 - L1)| + |A2 - L2| := abs_add_le _ _
          _ ≤ |A0 - L0| + |A1 - L1| + |A2 - L2| := by gcongr; exact abs_add_le _ _
      calc |avgU [x, y] d' a' N - nu [x, y]|
          ≤ 4 / (N : ℝ) + (1 / 3 : ℝ) * (ε / 2 + ((2 / 3 : ℝ) ^ k + ε / 2) + ((2 / 3 : ℝ) ^ k + ε / 2)) := by
            linarith
        _ ≤ (2 / 3 : ℝ) ^ (k + 1) + ε := by rw [pow_succ]; linarith
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hpow : Tendsto (fun k : ℕ => (2 / 3 : ℝ) ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [Metric.tendsto_atTop] at hpow
  obtain ⟨k, hk⟩ := hpow (δ / 2) (by linarith)
  have hk' : (2 / 3 : ℝ) ^ k < δ / 2 := by
    have := hk k le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    exact this
  obtain ⟨N0, hN0⟩ := hiter k a b d offset (δ / 2) (by linarith)
  refine ⟨N0, fun N hN => ?_⟩
  rw [Real.dist_eq]
  linarith [hN0 N hN]

lemma tendsto_avgU_len3 (a b c : Bool) (d offset : ℕ) :
    Tendsto (fun N : ℕ => avgU [a, b, c] d offset N) atTop (nhds (nu [a, b, c])) := by
  have hiter : ∀ k : ℕ, ∀ x y z : Bool, ∀ d' a' : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N0 : ℕ, ∀ N ≥ N0, |avgU [x, y, z] d' a' N - nu [x, y, z]| ≤ (1 / 3 : ℝ) ^ k + ε := by
    intro k
    induction k with
    | zero =>
      intro x y z d' a' ε hε
      refine ⟨1, fun N _ => ?_⟩
      have h1 := avgU_mem_Icc [x, y, z] d' a' N
      have h2 := nu_nonneg_le_one [x, y, z]
      rw [pow_zero, abs_le]
      constructor <;> linarith
    | succ k ih =>
      intro x y z d' a' ε hε
      have h0_lim : Tendsto (fun M : ℕ => avgUOpt (reduceU 0 [x, y, z]) (d' + 1) (bOf d' a' 0) M)
          atTop (nhds (nuOpt (reduceU 0 [x, y, z]))) := by
        by_cases hxy : x = y
        · subst hxy; simpa [reduceU, avgUOpt, nuOpt] using tendsto_avgU_len2 x (!z) (d' + 1) (bOf d' a' 0)
        · simp [reduceU, hxy, avgUOpt, nuOpt]
      have h2_lim : Tendsto (fun M : ℕ => avgUOpt (reduceU 2 [x, y, z]) (d' + 1) (bOf d' a' 2) M)
          atTop (nhds (nuOpt (reduceU 2 [x, y, z]))) := by
        by_cases hyz : y = z
        · subst hyz; simpa [reduceU, avgUOpt, nuOpt] using tendsto_avgU_len2 (!x) y (d' + 1) (bOf d' a' 2)
        · simp [reduceU, hyz, avgUOpt, nuOpt]
      rw [Metric.tendsto_atTop] at h0_lim h2_lim
      obtain ⟨N0, hN0⟩ := h0_lim (ε / 2) (by linarith)
      obtain ⟨N1, hN1⟩ := ih x (!y) z (d' + 1) (bOf d' a' 1) (ε / 2) (by linarith)
      obtain ⟨N2, hN2⟩ := h2_lim (ε / 2) (by linarith)
      obtain ⟨N3, hN3⟩ := exists_nat_gt (8 / ε)
      refine ⟨max (3 * max N0 (max N1 N2) + 3) (max N3 3), fun N hN => ?_⟩
      have hN_ge3 : 3 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
      have hM_ge : max N0 (max N1 N2) ≤ N / 3 := by
        have : 3 * max N0 (max N1 N2) + 3 ≤ N := le_trans (le_max_left _ _) hN
        omega
      have hN_ge3' : (N3 : ℝ) ≤ N := by
        exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
      have hrem : 4 / (N : ℝ) ≤ ε / 2 := by
        have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
        rw [div_le_iff₀ hNpos]
        have : 8 / ε < (N : ℝ) := lt_of_lt_of_le hN3 hN_ge3'
        have : 8 < (N : ℝ) * ε := by rwa [div_lt_iff₀ hε] at this
        linarith
      have he0 : |avgUOpt (reduceU 0 [x, y, z]) (d' + 1) (bOf d' a' 0) (N / 3) - nuOpt (reduceU 0 [x, y, z])| ≤ ε / 2 :=
        le_of_lt (by simpa [Real.dist_eq] using hN0 (N / 3) (le_trans (le_max_left _ _) hM_ge))
      have he1 : |avgUOpt (reduceU 1 [x, y, z]) (d' + 1) (bOf d' a' 1) (N / 3) - nuOpt (reduceU 1 [x, y, z])| ≤ (1 / 3 : ℝ) ^ k + ε / 2 := by
        simpa [reduceU, avgUOpt, nuOpt] using
          hN1 (N / 3) (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM_ge)
      have he2 : |avgUOpt (reduceU 2 [x, y, z]) (d' + 1) (bOf d' a' 2) (N / 3) - nuOpt (reduceU 2 [x, y, z])| ≤ ε / 2 :=
        le_of_lt (by simpa [Real.dist_eq] using hN2 (N / 3) (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM_ge))
      have happrox := avgU_three_approx [x, y, z] d' a' N hN_ge3
      have hnu := nu_eq_avg [x, y, z] (by simp)
      set A0 := avgUOpt (reduceU 0 [x, y, z]) (d' + 1) (bOf d' a' 0) (N / 3)
      set A1 := avgUOpt (reduceU 1 [x, y, z]) (d' + 1) (bOf d' a' 1) (N / 3)
      set A2 := avgUOpt (reduceU 2 [x, y, z]) (d' + 1) (bOf d' a' 2) (N / 3)
      set L0 := nuOpt (reduceU 0 [x, y, z])
      set L1 := nuOpt (reduceU 1 [x, y, z])
      set L2 := nuOpt (reduceU 2 [x, y, z])
      have htri : |avgU [x, y, z] d' a' N - nu [x, y, z]| ≤
          |avgU [x, y, z] d' a' N - (1 / 3 : ℝ) * (A0 + A1 + A2)| +
          (1 / 3 : ℝ) * (|A0 - L0| + |A1 - L1| + |A2 - L2|) := by
        rw [hnu]
        have h1 : avgU [x, y, z] d' a' N - (1 / 3 : ℝ) * (L0 + L1 + L2) =
            (avgU [x, y, z] d' a' N - (1 / 3 : ℝ) * (A0 + A1 + A2)) +
            (1 / 3 : ℝ) * ((A0 - L0) + (A1 - L1) + (A2 - L2)) := by ring
        rw [h1]
        refine le_trans (abs_add_le _ _) ?_
        gcongr
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
        gcongr
        calc |(A0 - L0) + (A1 - L1) + (A2 - L2)|
            ≤ |(A0 - L0) + (A1 - L1)| + |A2 - L2| := abs_add_le _ _
          _ ≤ |A0 - L0| + |A1 - L1| + |A2 - L2| := by gcongr; exact abs_add_le _ _
      calc |avgU [x, y, z] d' a' N - nu [x, y, z]|
          ≤ 4 / (N : ℝ) + (1 / 3 : ℝ) * (ε / 2 + ((1 / 3 : ℝ) ^ k + ε / 2) + ε / 2) := by
            linarith
        _ ≤ (1 / 3 : ℝ) ^ (k + 1) + ε := by rw [pow_succ]; linarith
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hpow : Tendsto (fun k : ℕ => (1 / 3 : ℝ) ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [Metric.tendsto_atTop] at hpow
  obtain ⟨k, hk⟩ := hpow (δ / 2) (by linarith)
  have hk' : (1 / 3 : ℝ) ^ k < δ / 2 := by
    have := hk k le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    exact this
  obtain ⟨N0, hN0⟩ := hiter k a b c d offset (δ / 2) (by linarith)
  refine ⟨N0, fun N hN => ?_⟩
  rw [Real.dist_eq]
  linarith [hN0 N hN]

lemma tendsto_avgU : ∀ (v : List Bool) (d a : ℕ),
    Tendsto (fun N : ℕ => avgU v d a N) atTop (nhds (nu v)) := by
  intro v
  induction v using list_strong_rec with
  | h v ih =>
    intro d a
    match v with
    | [] => simpa [nu] using tendsto_avgU_nil d a
    | [c] => simpa [nu] using tendsto_avgU_singleton c d a
    | [x, y] => exact tendsto_avgU_len2 x y d a
    | [x, y, z] => exact tendsto_avgU_len3 x y z d a
    | x :: y :: z :: w :: rest =>
      set v0 := x :: y :: z :: w :: rest
      have hvlen : 4 ≤ v0.length := by simp [v0]
      have hdiv3 : Tendsto (fun N : ℕ => N / 3) atTop atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro b; exact ⟨3 * b, fun n hn => by omega⟩
      have hlim : ∀ r : Fin 3,
          Tendsto (fun N : ℕ => avgUOpt (reduceU r v0) (d + 1) (bOf d a r) (N / 3))
            atTop (nhds (nuOpt (reduceU r v0))) := by
        intro r
        cases hr : reduceU r v0 with
        | none => simp [avgUOpt, nuOpt]
        | some v' =>
          simp only [avgUOpt, nuOpt]
          exact (ih v' (reduceU_length_lt v0 r v' hvlen hr) (d + 1) (bOf d a r)).comp hdiv3
      have hcomb : Tendsto (fun N : ℕ =>
          (1 / 3 : ℝ) * (avgUOpt (reduceU 0 v0) (d + 1) (bOf d a 0) (N / 3) +
                         avgUOpt (reduceU 1 v0) (d + 1) (bOf d a 1) (N / 3) +
                         avgUOpt (reduceU 2 v0) (d + 1) (bOf d a 2) (N / 3)))
          atTop (nhds (nu v0)) := by
        rw [nu_eq_avg v0 (by omega)]
        exact tendsto_const_nhds.mul (((hlim 0).add (hlim 1)).add (hlim 2))
      rw [Metric.tendsto_atTop] at hcomb ⊢
      intro ε hε
      obtain ⟨N1, hN1⟩ := hcomb (ε / 2) (by linarith)
      obtain ⟨N2, hN2⟩ := exists_nat_gt (8 / ε)
      refine ⟨max N1 (max N2 3), fun N hN => ?_⟩
      have hN3 : 3 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
      have hN_ge2 : (N2 : ℝ) ≤ N := by
        exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
      have hrem : 4 / (N : ℝ) < ε / 2 := by
        have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
        rw [div_lt_iff₀ hNpos]
        have : 8 / ε < (N : ℝ) := lt_of_lt_of_le hN2 hN_ge2
        have : 8 < (N : ℝ) * ε := by rwa [div_lt_iff₀ hε] at this
        linarith
      set mid := (1 / 3 : ℝ) * (avgUOpt (reduceU 0 v0) (d + 1) (bOf d a 0) (N / 3) +
                                avgUOpt (reduceU 1 v0) (d + 1) (bOf d a 1) (N / 3) +
                                avgUOpt (reduceU 2 v0) (d + 1) (bOf d a 2) (N / 3))
      have h1 := hN1 N (le_trans (le_max_left _ _) hN)
      have h2 := avgU_three_approx v0 d a N hN3
      rw [Real.dist_eq] at h1 ⊢
      calc |avgU v0 d a N - nu v0|
          ≤ |avgU v0 d a N - mid| + |mid - nu v0| := abs_sub_le _ _ _
        _ < ε / 2 + ε / 2 := by linarith
        _ = ε := by ring

/-! ## Module 5: From `u` to `word` and final theorem -/

def reduceW : Fin 3 → List Bool → Option (List Bool)
  | _, [] => some []
  | 0, [a] => some [a]
  | 0, [a, b] => if a = !b then some [a] else none
  | 0, a :: b :: c :: rest =>
      if a = !b ∧ a = c then (reduceW 0 rest).map (a :: ·) else none
  | 1, [a] => some [!a]
  | 1, a :: b :: rest =>
      if a = !b then (reduceW 0 rest).map ((!a) :: ·) else none
  | 2, a :: rest => (reduceW 0 rest).map (a :: ·)

lemma occurs_three_mul : ∀ (w : List Bool) (r : Fin 3) (k : ℕ),
    occurs w (3 * k + r.val) = occursUOpt (reduceW r w) k := by
  intro w
  induction w using list_strong_rec with
  | h w ih =>
    intro r k
    fin_cases r
    · match w with
      | [] => simp [occurs, reduceW, occursUOpt, occursU]
      | [a] => simp [occurs, reduceW, occursUOpt, occursU, word_mul_three]
      | [a, b] =>
        simp only [occurs, reduceW, Nat.add_zero, Bool.and_true,
          word_mul_three, word_mul_three_add_one]
        cases h : u k <;> cases a <;> cases b <;> simp [occursUOpt, occursU, h]
      | a :: b :: c :: rest =>
        have hrec := ih rest (by simp; omega) 0 (k + 1)
        simp only [Fin.val_zero, Nat.add_zero] at hrec
        dsimp only
        simp only [occurs, reduceW, Nat.add_zero,
          word_mul_three, word_mul_three_add_one,
          show 3 * k + 1 + 1 = 3 * k + 2 by omega, word_mul_three_add_two,
          show 3 * k + 2 + 1 = 3 * (k + 1) by omega, hrec]
        by_cases hcond : a = !b ∧ a = c
        · simp only [hcond, ↓reduceIte]
          rcases hcond with ⟨rfl, rfl⟩
          cases hopt : reduceW 0 rest with
          | none => simp [occursUOpt]
          | some v =>
            simp only [Option.map_some, occursUOpt]
            cases h : u k <;> cases b <;> simp [occursU, h]
        · simp only [hcond, ↓reduceIte, occursUOpt]
          cases h : u k <;> cases a <;> cases b <;> cases c <;> simp_all
    · match w with
      | [] => simp [occurs, reduceW, occursUOpt, occursU]
      | [a] =>
        dsimp only
        simp only [Fin.mk_one, occurs, reduceW, Bool.and_true,
          occursUOpt, occursU, word_mul_three_add_one]
        cases h : u k <;> cases a <;> simp [h]
      | a :: b :: rest =>
        have hrec := ih rest (by simp) 0 (k + 1)
        simp only [Fin.val_zero, Nat.add_zero] at hrec
        dsimp only
        simp only [Fin.mk_one, occurs, reduceW, word_mul_three_add_one,
          show 3 * k + 1 + 1 = 3 * k + 2 by omega, word_mul_three_add_two,
          show 3 * k + 2 + 1 = 3 * (k + 1) by omega, hrec]
        by_cases hab : a = !b
        · simp only [hab, ↓reduceIte]
          subst hab
          cases hopt : reduceW 0 rest with
          | none => simp [occursUOpt]
          | some v =>
            simp only [Option.map_some, occursUOpt]
            cases h : u k <;> cases b <;> simp [occursU, h]
        · simp only [hab, ↓reduceIte, occursUOpt]
          cases h : u k <;> cases a <;> cases b <;> simp_all
    · match w with
      | [] => simp [occurs, reduceW, occursUOpt, occursU]
      | a :: rest =>
        have hrec := ih rest (by simp) 0 (k + 1)
        simp only [Fin.val_zero, Nat.add_zero] at hrec
        dsimp only
        simp only [Fin.reduceFinMk, occurs, reduceW, word_mul_three_add_two,
          show 3 * k + 2 + 1 = 3 * (k + 1) by omega, hrec]
        cases hopt : reduceW 0 rest with
        | none => simp [occursUOpt]
        | some v => simp [occursUOpt, occursU]

lemma reduceW_map_not : ∀ (w : List Bool) (r : Fin 3),
    reduceW r (w.map (!·)) = (reduceW r w).map (List.map (!·)) := by
  intro w
  induction w using list_strong_rec with
  | h w ih =>
    intro r
    fin_cases r
    · match w with
      | [] => simp [reduceW]
      | [a] => simp [reduceW]
      | [a, b] => cases a <;> cases b <;> simp [reduceW]
      | a :: b :: c :: rest =>
        have hrec := ih rest (by simp; omega) 0
        simp only [List.map_cons, reduceW, hrec]
        cases a <;> cases b <;> cases c <;> simp [Option.map_map, Function.comp_def]
    · match w with
      | [] => simp [reduceW]
      | [a] => cases a <;> simp [reduceW]
      | a :: b :: rest =>
        have hrec := ih rest (by simp) 0
        simp only [Fin.mk_one, List.map_cons, reduceW, hrec]
        cases a <;> cases b <;> simp [Option.map_map, Function.comp_def]
    · match w with
      | [] => simp [reduceW]
      | a :: rest =>
        have hrec := ih rest (by simp) 0
        simp [Fin.reduceFinMk, reduceW, hrec, Option.map_map, Function.comp_def]

noncomputable def mu (w : List Bool) : ℝ :=
  (1 / 3 : ℝ) * (nuOpt (reduceW 0 w) + nuOpt (reduceW 1 w) + nuOpt (reduceW 2 w))

lemma mu_map_not (w : List Bool) : mu (w.map (!·)) = mu w := by
  unfold mu
  have hopt : ∀ r : Fin 3, nuOpt (reduceW r (w.map (!·))) = nuOpt (reduceW r w) := by
    intro r
    rw [reduceW_map_not]
    cases reduceW r w with
    | none => simp [nuOpt]
    | some v => simp [nuOpt, nu_map_not]
  rw [hopt 0, hopt 1, hopt 2]

lemma mu_ff : mu [false, false] = 1 / 10 := by
  simp [mu, reduceW, nuOpt, nu]; norm_num

lemma mu_ft : mu [false, true] = 4 / 10 := by
  simp [mu, reduceW, nuOpt, nu]; norm_num

lemma frequency_mu (w : List Bool) : frequency w (mu w) := by
  unfold frequency
  set cntW : ℕ → ℝ := fun N => ∑ i ∈ Finset.range N, if occurs w i then (1 : ℝ) else 0
  have h3M : ∀ M : ℕ, cntW (3 * M) =
      cntUOpt (reduceW 0 w) 0 0 M + cntUOpt (reduceW 1 w) 0 0 M + cntUOpt (reduceW 2 w) 0 0 M := by
    intro M
    dsimp [cntW]
    rw [sum_range_three_mul]
    have hterm : ∀ k : ℕ,
        (if occurs w (3 * k) then (1 : ℝ) else 0) +
        (if occurs w (3 * k + 1) then (1 : ℝ) else 0) +
        (if occurs w (3 * k + 2) then (1 : ℝ) else 0) =
        (if occursUOpt (reduceW 0 w) k then (1 : ℝ) else 0) +
        (if occursUOpt (reduceW 1 w) k then (1 : ℝ) else 0) +
        (if occursUOpt (reduceW 2 w) k then (1 : ℝ) else 0) := by
      intro k
      have h0 := occurs_three_mul w 0 k
      have h1 := occurs_three_mul w 1 k
      have h2 := occurs_three_mul w 2 k
      simp only [Fin.val_zero, Nat.add_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
      rw [h0, h1, h2]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hopt : ∀ o : Option (List Bool),
        (∑ k ∈ Finset.range M, if occursUOpt o k then (1 : ℝ) else 0) = cntUOpt o 0 0 M := by
      intro o
      cases o with
      | none => simp [occursUOpt, cntUOpt]
      | some v => simp only [occursUOpt, cntUOpt, cntU, pow_zero, one_mul, Nat.add_zero] ; rfl
    rw [hopt, hopt, hopt]
  have hdiv3 : Tendsto (fun N : ℕ => N / 3) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro b; exact ⟨3 * b, fun n hn => by omega⟩
  have hlim : ∀ r : Fin 3,
      Tendsto (fun N : ℕ => avgUOpt (reduceW r w) 0 0 (N / 3)) atTop (nhds (nuOpt (reduceW r w))) := by
    intro r
    cases reduceW r w with
    | none => simp [avgUOpt, nuOpt]
    | some v => simp only [avgUOpt, nuOpt]; exact (tendsto_avgU v 0 0).comp hdiv3
  have hcomb : Tendsto (fun N : ℕ =>
      (1 / 3 : ℝ) * (avgUOpt (reduceW 0 w) 0 0 (N / 3) +
                     avgUOpt (reduceW 1 w) 0 0 (N / 3) +
                     avgUOpt (reduceW 2 w) 0 0 (N / 3))) atTop (nhds (mu w)) := by
    unfold mu
    exact tendsto_const_nhds.mul (((hlim 0).add (hlim 1)).add (hlim 2))
  rw [Metric.tendsto_atTop] at hcomb ⊢
  intro ε hε
  obtain ⟨N1, hN1⟩ := hcomb (ε / 2) (by linarith)
  obtain ⟨N2, hN2⟩ := exists_nat_gt (8 / ε)
  refine ⟨max N1 (max N2 3), fun N hN => ?_⟩
  have hN3 : 3 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  set M := N / 3
  have hM : 1 ≤ M := by omega
  have h3M_le : 3 * M ≤ N := Nat.mul_div_le N 3
  have hrem_nat : N - 3 * M ≤ 2 := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h3Mpos : (0 : ℝ) < (3 * M : ℕ) := by exact_mod_cast (by omega : 0 < 3 * M)
  have happrox : |cntW N / (N : ℝ) - cntW (3 * M) / ((3 * M : ℕ) : ℝ)| ≤ 4 / (N : ℝ) := by
    have hdiff0 : 0 ≤ cntW N - cntW (3 * M) := by
      dsimp [cntW]; rw [← Finset.sum_range_add_sum_Ico _ h3M_le, add_sub_cancel_left]
      apply Finset.sum_nonneg; intro i _; split_ifs <;> norm_num
    have hdiff2 : cntW N - cntW (3 * M) ≤ 2 := by
      dsimp [cntW]; rw [← Finset.sum_range_add_sum_Ico _ h3M_le, add_sub_cancel_left]
      calc _ ≤ ∑ _i ∈ Finset.Ico (3 * M) N, (1 : ℝ) := Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num
        _ = ((N - 3 * M : ℕ) : ℝ) := by simp
        _ ≤ 2 := by exact_mod_cast hrem_nat
    have hcnt0 : 0 ≤ cntW (3 * M) := by
      dsimp [cntW]; apply Finset.sum_nonneg; intro i _; split_ifs <;> norm_num
    have hcnt_le : cntW (3 * M) ≤ ((3 * M : ℕ) : ℝ) := by
      dsimp [cntW]
      calc _ ≤ ∑ _i ∈ Finset.range (3 * M), (1 : ℝ) := Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num
        _ = ((3 * M : ℕ) : ℝ) := by simp
    have h3M_le_N : ((3 * M : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h3M_le
    have hN_sub : (N : ℝ) - ((3 * M : ℕ) : ℝ) ≤ 2 := by
      have : N ≤ 3 * M + 2 := by omega
      have : (N : ℝ) ≤ ((3 * M : ℕ) : ℝ) + 2 := by exact_mod_cast this
      linarith
    have hs1 : |cntW N / (N : ℝ) - cntW (3 * M) / (N : ℝ)| ≤ 2 / (N : ℝ) := by
      rw [← sub_div, abs_div, abs_of_pos hNpos, abs_of_nonneg hdiff0]
      exact div_le_div_of_nonneg_right hdiff2 (le_of_lt hNpos)
    have hs2 : |cntW (3 * M) / (N : ℝ) - cntW (3 * M) / ((3 * M : ℕ) : ℝ)| ≤ 2 / (N : ℝ) := by
      have heq : cntW (3 * M) / ((3 * M : ℕ) : ℝ) - cntW (3 * M) / (N : ℝ) =
          (cntW (3 * M) / ((3 * M : ℕ) : ℝ)) * (((N : ℝ) - ((3 * M : ℕ) : ℝ)) / (N : ℝ)) := by
        field_simp
      rw [abs_sub_comm, heq, abs_of_nonneg (by positivity)]
      have h1 : cntW (3 * M) / ((3 * M : ℕ) : ℝ) ≤ 1 := (div_le_one h3Mpos).mpr hcnt_le
      have h2 : ((N : ℝ) - ((3 * M : ℕ) : ℝ)) / (N : ℝ) ≤ 2 / (N : ℝ) := by gcongr
      calc _ ≤ 1 * (2 / (N : ℝ)) := mul_le_mul h1 h2 (by positivity) (by norm_num)
        _ = 2 / (N : ℝ) := one_mul _
    calc |cntW N / (N : ℝ) - cntW (3 * M) / ((3 * M : ℕ) : ℝ)|
        ≤ |cntW N / (N : ℝ) - cntW (3 * M) / (N : ℝ)| +
          |cntW (3 * M) / (N : ℝ) - cntW (3 * M) / ((3 * M : ℕ) : ℝ)| := abs_sub_le _ _ _
      _ ≤ 2 / (N : ℝ) + 2 / (N : ℝ) := add_le_add hs1 hs2
      _ = 4 / (N : ℝ) := by ring
  have havg3 : (1 / 3 : ℝ) * (avgUOpt (reduceW 0 w) 0 0 M +
                              avgUOpt (reduceW 1 w) 0 0 M +
                              avgUOpt (reduceW 2 w) 0 0 M) = cntW (3 * M) / ((3 * M : ℕ) : ℝ) := by
    rw [h3M]
    have hopt : ∀ o : Option (List Bool), avgUOpt o 0 0 M = cntUOpt o 0 0 M / (M : ℝ) := by
      intro o; cases o <;> simp [avgUOpt, cntUOpt, avgU]
    rw [hopt, hopt, hopt]
    have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    push_cast; field_simp
  have hN_ge2 : (N2 : ℝ) ≤ N := by
    exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hrem : 4 / (N : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hNpos]
    have : 8 / ε < (N : ℝ) := lt_of_lt_of_le hN2 hN_ge2
    have : 8 < (N : ℝ) * ε := by rwa [div_lt_iff₀ hε] at this
    linarith
  have h1 := hN1 N (le_trans (le_max_left _ _) hN)
  rw [Real.dist_eq, havg3] at h1
  rw [Real.dist_eq]
  change |cntW N / (N : ℝ) - mu w| < ε
  calc |cntW N / (N : ℝ) - mu w|
      ≤ |cntW N / (N : ℝ) - cntW (3 * M) / ((3 * M : ℕ) : ℝ)| +
        |cntW (3 * M) / ((3 * M : ℕ) : ℝ) - mu w| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

end OMA_A357448_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a357448.main :=
  ⟨OMA_A357448_Proof.mu, OMA_A357448_Proof.frequency_mu,
   OMA_A357448_Proof.mu_map_not, OMA_A357448_Proof.mu_ff, OMA_A357448_Proof.mu_ft⟩
