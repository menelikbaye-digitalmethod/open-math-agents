import OMAStatements.S_oeis_a223911
import Mathlib

/-!
# Tiered orders: the conjectured constant is not correct

Compositions with three blocks (n1, q, n3) contribute about C(n,q) 2^(q(n-q)) 2^(n-q), whose sum over q
near n/2 depends on the parity of n: for odd n the Gaussian sum is the sum of 2^(-k^2) over
integers k, for even n over half-integers.  The conjectured constant is the mean of the two.
They differ in the sixth decimal, so along odd n the ratio stays above 1.
-/

open Finset Filter Topology

namespace Tiered

abbrev f := OMA.S_oeis_a223911.f

def T (i j k : ℕ) : ℤ := (Nat.choose i k : ℤ) * ((2 : ℤ) ^ k - 1) ^ j

lemma base_nonneg (k : ℕ) : (0:ℤ) ≤ (2:ℤ) ^ k - 1 := by
  have : (1:ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  linarith

lemma T_nonneg (i j k : ℕ) : 0 ≤ T i j k := mul_nonneg (by positivity) (pow_nonneg (base_nonneg k) j)

lemma f_eq (i j : ℕ) : f i j = ∑ k ∈ range (i + 1), (-1 : ℤ) ^ (i - k) * T i j k := by
  unfold f OMA.S_oeis_a223911.f T
  exact sum_congr rfl fun k _ => by ring

lemma alt (t : ℕ → ℤ) (h0 : ∀ k, 0 ≤ t k) (m : ℕ) (hm : ∀ k, k + 1 ≤ m → t k ≤ t (k + 1)) :
    0 ≤ ∑ k ∈ range (m + 1), (-1 : ℤ) ^ (m - k) * t k ∧ ∑ k ∈ range (m + 1), (-1 : ℤ) ^ (m - k) * t k ≤ t m := by
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    obtain ⟨i1, i2⟩ := ih (fun k hk => hm k (by omega))
    have e : ∑ k ∈ range (m + 1 + 1), (-1 : ℤ) ^ (m + 1 - k) * t k = t (m + 1) - ∑ k ∈ range (m + 1), (-1 : ℤ) ^ (m - k) * t k := by
      rw [sum_range_succ, Nat.sub_self, pow_zero, one_mul, add_comm, sub_eq_add_neg, ← sum_neg_distrib]
      congr 1
      refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      rw [show m + 1 - k = (m - k) + 1 by omega, pow_succ]; ring
    rw [e]
    have := hm m le_rfl
    constructor <;> linarith

lemma alt_low (t : ℕ → ℤ) (h0 : ∀ k, 0 ≤ t k) (m : ℕ) (hm : ∀ k, k + 1 ≤ m + 1 → t k ≤ t (k + 1)) :
    t (m + 1) - t m ≤ ∑ k ∈ range (m + 1 + 1), (-1 : ℤ) ^ (m + 1 - k) * t k := by
  have h := (alt t h0 m (fun k hk => hm k (by omega))).2
  have e : ∑ k ∈ range (m + 1 + 1), (-1 : ℤ) ^ (m + 1 - k) * t k = t (m + 1) - ∑ k ∈ range (m + 1), (-1 : ℤ) ^ (m - k) * t k := by
    rw [sum_range_succ, Nat.sub_self, pow_zero, one_mul, add_comm, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    rw [show m + 1 - k = (m - k) + 1 by omega, pow_succ]; ring
  rw [e]; linarith

lemma T_mono (i j k : ℕ) (hij : i ≤ j) (hk : k + 1 ≤ i) : T i j k ≤ T i j (k + 1) := by
  unfold T
  have h1 : (Nat.choose i k : ℤ) ≤ 2 ^ j := by
    have : Nat.choose i k ≤ 2 ^ j := (Nat.choose_le_two_pow i k).trans (Nat.pow_le_pow_right (by norm_num) hij)
    exact_mod_cast this
  have h2 : (1:ℤ) ≤ (Nat.choose i (k + 1) : ℤ) := by exact_mod_cast Nat.choose_pos hk
  have h3 : (2:ℤ) * (2 ^ k - 1) ≤ 2 ^ (k + 1) - 1 := by rw [pow_succ]; linarith
  have h4 : (2:ℤ) ^ j * (2 ^ k - 1) ^ j ≤ (2 ^ (k + 1) - 1) ^ j := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (base_nonneg k)) h3 j
  have h5 : (0:ℤ) ≤ (2 ^ k - 1) ^ j := pow_nonneg (base_nonneg k) j
  have h6 : (0:ℤ) ≤ (2 ^ (k + 1) - 1) ^ j := pow_nonneg (base_nonneg _) j
  calc _ ≤ (2:ℤ) ^ j * (2 ^ k - 1) ^ j := mul_le_mul_of_nonneg_right h1 h5
    _ ≤ (2 ^ (k + 1) - 1) ^ j := h4
    _ ≤ _ := le_mul_of_one_le_left h6 h2

lemma f_symm (i j : ℕ) : f i j = f j i := by
  have key : ∀ i j : ℕ, f i j = ∑ k ∈ range (i + 1), ∑ l ∈ range (j + 1), (-1 : ℤ) ^ (i - k) * (-1) ^ (j - l) * (Nat.choose i k) * (Nat.choose j l) * 2 ^ (k * l) := by
    intro i j
    unfold f OMA.S_oeis_a223911.f
    refine sum_congr rfl fun k _ => ?_
    rw [sub_eq_add_neg, add_pow, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [← pow_mul]; ring
  rw [key, key, sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => ?_
  rw [mul_comm k l]; ring

lemma f_nonneg (i j : ℕ) : 0 ≤ f i j := by
  have key : ∀ i j : ℕ, i ≤ j → 0 ≤ f i j := fun i j h => by
    rw [f_eq]; exact (alt _ (T_nonneg i j) i (fun k hk => T_mono i j k h hk)).1
  rcases le_total i j with h | h
  · exact key i j h
  · rw [f_symm]; exact key j i h

lemma f_low (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) : (2:ℝ) ^ (i * j) * (1 - j * (1/2) ^ i - i * (1/2) ^ j) ≤ (f i j : ℝ) := by
  have key : ∀ i j : ℕ, 1 ≤ i → i ≤ j → (2:ℝ) ^ (i * j) * (1 - j * (1/2) ^ i - i * (1/2) ^ j) ≤ (f i j : ℝ) := by
    intro i j hi hij
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    have h := alt_low _ (T_nonneg (m + 1) j) m (fun k hk => T_mono (m + 1) j k hij hk)
    rw [← f_eq] at h
    have hr : ((T (m + 1) j (m + 1) : ℤ) : ℝ) - ((T (m + 1) j m : ℤ) : ℝ) ≤ (f (m + 1) j : ℝ) := by exact_mod_cast h
    refine le_trans ?_ hr
    unfold T
    rw [Nat.choose_self, Nat.choose_succ_self_right]
    push_cast
    have a1 : (2:ℝ) ^ ((m + 1) * j) * (1 - j * (1/2) ^ (m + 1)) ≤ ((2:ℝ) ^ (m + 1) - 1) ^ j := by
      have hb := one_add_mul_le_pow (a := -((1/2 : ℝ) ^ (m + 1))) (by
        have : (1/2 : ℝ) ^ (m + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith) j
      have e : ((2:ℝ) ^ (m + 1) - 1) ^ j = 2 ^ ((m + 1) * j) * (1 + -((1/2 : ℝ) ^ (m + 1))) ^ j := by
        rw [pow_mul, ← mul_pow]; congr 1
        have : (2:ℝ) ^ (m + 1) * (1/2) ^ (m + 1) = 1 := by rw [← mul_pow]; norm_num
        linear_combination this
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
    have a2 : ((2:ℝ) ^ m - 1) ^ j ≤ 2 ^ ((m + 1) * j) * (1/2) ^ j := by
      have e : (2:ℝ) ^ ((m + 1) * j) * (1/2) ^ j = (2 ^ m) ^ j := by
        rw [pow_mul, ← mul_pow]; congr 1; rw [pow_succ]; ring
      rw [e]
      refine pow_le_pow_left₀ ?_ (by linarith) j
      have : (1:ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
      linarith
    have a3 : ((m:ℝ) + 1) * ((2:ℝ) ^ m - 1) ^ j ≤ ((m:ℝ) + 1) * (2 ^ ((m + 1) * j) * (1/2) ^ j) := mul_le_mul_of_nonneg_left a2 (by positivity)
    have e2 : (2:ℝ) ^ ((m + 1) * j) * (1 - j * (1/2) ^ (m + 1) - (m + 1) * (1/2) ^ j) = (2:ℝ) ^ ((m + 1) * j) * (1 - j * (1/2) ^ (m + 1)) - ((m:ℝ) + 1) * (2 ^ ((m + 1) * j) * (1/2) ^ j) := by ring
    rw [e2]; linarith
  rcases le_total i j with h | h
  · exact key i j hi h
  · rw [f_symm, mul_comm i j]
    have := key j i hj h
    linarith

/-! ### three blocks -/

def term (n : ℕ) (c : Composition n) : ℤ :=
  ((n.factorial / (c.blocks.map Nat.factorial).prod : ℕ) : ℤ) * ((c.blocks.zip c.blocks.tail).map (fun p => f p.1 p.2)).prod

lemma term_nonneg (n : ℕ) (c : Composition n) : 0 ≤ term n c := by
  refine mul_nonneg (by positivity) (List.prod_nonneg ?_)
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨p, _, rfl⟩ := hx
  exact f_nonneg _ _

def mk3 (n q a : ℕ) (hq : 1 ≤ q) (ha : 1 ≤ a) (h : a + q < n) : Composition n where
  blocks := [a, q, n - q - a]
  blocks_pos := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> omega
  blocks_sum := by simp; omega

lemma term3 (n q a : ℕ) (hq : 1 ≤ q) (ha : 1 ≤ a) (h : a + q < n) :
    term n (mk3 n q a hq ha h) = (Nat.choose n q : ℤ) * (Nat.choose (n - q) a * (f a q * f q (n - q - a))) := by
  unfold term mk3
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, List.tail_cons, List.zip_cons_cons, List.zip_nil_right]
  have e : n.factorial / (a.factorial * (q.factorial * (n - q - a).factorial)) = Nat.choose n q * Nat.choose (n - q) a := by
    refine Nat.div_eq_of_eq_mul_left (by positivity) ?_
    rw [← Nat.choose_mul_factorial_mul_factorial (show q ≤ n by omega), ← Nat.choose_mul_factorial_mul_factorial (show a ≤ n - q by omega)]
    ring
  rw [e]; push_cast; ring

lemma a_low (n : ℕ) (W : Finset ℕ) (hW : ∀ q ∈ W, 1 ≤ q ∧ q < n) :
    ∑ q ∈ W, (Nat.choose n q : ℤ) * ∑ a ∈ Ico 1 (n - q), (Nat.choose (n - q) a * (f a q * f q (n - q - a))) ≤ OMA.S_oeis_a223911.a n := by
  classical
  have ha : OMA.S_oeis_a223911.a n = ∑ c : Composition n, term n c := rfl
  rw [ha]
  have e : ∑ q ∈ W, (Nat.choose n q : ℤ) * ∑ a ∈ Ico 1 (n - q), (Nat.choose (n - q) a * (f a q * f q (n - q - a)) : ℤ)
      = ∑ x ∈ (W.sigma (fun q => Ico 1 (n - q))).attach, term n (mk3 n x.1.1 x.1.2 (hW _ (mem_sigma.1 x.2).1).1 (mem_Ico.1 (mem_sigma.1 x.2).2).1 (by
        have := mem_Ico.1 (mem_sigma.1 x.2).2; omega)) := by
    simp_rw [term3]
    rw [sum_attach (W.sigma (fun q => Ico 1 (n - q))) (fun x => (Nat.choose n x.1 : ℤ) * (Nat.choose (n - x.1) x.2 * (f x.2 x.1 * f x.1 (n - x.1 - x.2)))), sum_sigma]
    exact sum_congr rfl fun q _ => by rw [mul_sum]
  rw [e, ← sum_image (f := term n) (g := fun x : {x // x ∈ W.sigma (fun q => Ico 1 (n - q))} => mk3 n x.1.1 x.1.2 (hW _ (mem_sigma.1 x.2).1).1 (mem_Ico.1 (mem_sigma.1 x.2).2).1 (by
        have := mem_Ico.1 (mem_sigma.1 x.2).2; omega))]
  · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun c _ _ => term_nonneg n c
  · rintro ⟨⟨q, a⟩, h1⟩ _ ⟨⟨q', a'⟩, h2⟩ _ h
    have hb := congrArg Composition.blocks h
    simp only [mk3, List.cons.injEq, and_true] at hb
    obtain ⟨rfl, rfl, _⟩ := hb
    rfl

lemma binom_half (p : ℕ) : ∑ a ∈ range (p + 1), (Nat.choose p a : ℝ) * (1/2) ^ a = (3/2) ^ p := by
  have := add_pow (1/2 : ℝ) 1 p
  norm_num at this
  rw [this]
  refine sum_congr rfl fun a _ => by norm_num; ring

lemma binom_half' (p : ℕ) : ∑ a ∈ range (p + 1), (Nat.choose p a : ℝ) * (1/2) ^ (p - a) = (3/2) ^ p := by
  have := add_pow (1 : ℝ) (1/2) p
  norm_num at this
  rw [this]
  refine sum_congr rfl fun a _ => by norm_num; ring

lemma binom_one (p : ℕ) : ∑ a ∈ range (p + 1), (Nat.choose p a : ℝ) = 2 ^ p := by exact_mod_cast Nat.sum_range_choose p

lemma inner_low (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (2:ℝ) ^ (q * p) * (2 ^ p * (1 - p * (1/2) ^ q) - 2 - 2 * q * (3/2) ^ p) ≤ ((∑ a ∈ Ico 1 p, (Nat.choose p a * (f a q * f q (p - a)) : ℤ) : ℤ) : ℝ) := by
  push_cast
  have h1 : ∀ a ∈ Ico 1 p, (Nat.choose p a : ℝ) * ((2:ℝ) ^ (q * p) * (1 - q * (1/2) ^ a - q * (1/2) ^ (p - a) - p * (1/2) ^ q)) ≤ (Nat.choose p a : ℝ) * ((f a q : ℝ) * f q (p - a)) := by
    intro a ha
    rw [mem_Ico] at ha
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have b1 := f_low a q ha.1 hq
    have b2 := f_low q (p - a) hq (by omega)
    have n1 : (0:ℝ) ≤ f a q := by exact_mod_cast f_nonneg a q
    have n2 : (0:ℝ) ≤ f q (p - a) := by exact_mod_cast f_nonneg q (p - a)
    set x : ℝ := 1 - q * (1/2) ^ a - a * (1/2) ^ q with hx
    set y : ℝ := 1 - ((p - a : ℕ):ℝ) * (1/2) ^ q - q * (1/2) ^ (p - a) with hy
    have hx1 : x ≤ 1 := by have : (0:ℝ) ≤ q * (1/2) ^ a + a * (1/2) ^ q := by positivity
                           rw [hx]; linarith
    have hy1 : y ≤ 1 := by have : (0:ℝ) ≤ ((p - a : ℕ):ℝ) * (1/2) ^ q + q * (1/2) ^ (p - a) := by positivity
                           rw [hy]; linarith
    have hsum : 1 - q * (1/2) ^ a - q * (1/2) ^ (p - a) - p * (1/2 : ℝ) ^ q = x + y - 1 := by
      have : ((p - a : ℕ):ℝ) = p - a := by push_cast [Nat.cast_sub ha.2.le]; ring
      rw [hx, hy, this]; ring
    rw [hsum]
    by_cases hneg : x + y - 1 ≤ 0
    · refine le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg) (mul_nonneg n1 n2)
    · push Not at hneg
      have hx0 : 0 ≤ x := by linarith
      have hy0 : 0 ≤ y := by linarith
      have e : (2:ℝ) ^ (q * p) = 2 ^ (a * q) * 2 ^ (q * (p - a)) := by
        rw [← pow_add]; congr 1
        obtain ⟨d, rfl⟩ : ∃ d, p = a + d := ⟨p - a, by omega⟩
        rw [Nat.add_sub_cancel_left]; ring
      calc (2:ℝ) ^ (q * p) * (x + y - 1) ≤ 2 ^ (q * p) * (x * y) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            nlinarith
        _ = (2 ^ (a * q) * x) * (2 ^ (q * (p - a)) * y) := by rw [e]; ring
        _ ≤ _ := mul_le_mul b1 b2 (by positivity) n1
  refine le_trans ?_ (sum_le_sum h1)
  have e : ∀ a ∈ Ico 1 p, (Nat.choose p a : ℝ) * ((2:ℝ) ^ (q * p) * (1 - q * (1/2) ^ a - q * (1/2) ^ (p - a) - p * (1/2) ^ q)) = 2 ^ (q * p) * ((1 - p * (1/2) ^ q) * Nat.choose p a - q * (Nat.choose p a * (1/2) ^ a) - q * (Nat.choose p a * (1/2) ^ (p - a))) := by
    intro a _; ring
  rw [sum_congr rfl e, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  have hsub : Ico 1 p ⊆ range (p + 1) := by intro x hx; rw [mem_Ico] at hx; rw [mem_range]; omega
  have s1 : ∑ a ∈ Ico 1 p, (Nat.choose p a : ℝ) * (1/2) ^ a ≤ (3/2) ^ p := by
    rw [← binom_half]; exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have s2 : ∑ a ∈ Ico 1 p, (Nat.choose p a : ℝ) * (1/2) ^ (p - a) ≤ (3/2) ^ p := by
    rw [← binom_half']; exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have s3 : ∑ a ∈ Ico 1 p, (Nat.choose p a : ℝ) = 2 ^ p - 2 := by
    have := binom_one p
    rw [sum_range_succ, Nat.choose_self, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), Nat.choose_zero_right] at this
    push_cast at this
    linarith
  rw [s3]
  have hq0 : (0:ℝ) ≤ q := by positivity
  have t1 := mul_le_mul_of_nonneg_left s1 hq0
  have t2 := mul_le_mul_of_nonneg_left s2 hq0
  have t3 : (0:ℝ) ≤ 2 * (p * (1/2) ^ q) := by positivity
  nlinarith

/-! ### binomial asymptotics -/

lemma sPi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos

lemma B_lim : Tendsto (fun m : ℕ => (Nat.choose (2 * m) m : ℝ) * Real.sqrt m / 4 ^ m) atTop (𝓝 (1 / Real.sqrt Real.pi)) := by
  have h := Stirling.tendsto_stirlingSeq_sqrt_pi
  have h2 : Tendsto (fun m : ℕ => Stirling.stirlingSeq (2 * m)) atTop (𝓝 (Real.sqrt Real.pi)) :=
    h.comp (tendsto_id.const_mul_atTop' (by norm_num))
  have h3 := h2.div (h.pow 2) (by have := sPi; positivity)
  have e : Real.sqrt Real.pi / Real.sqrt Real.pi ^ 2 = 1 / Real.sqrt Real.pi := by have := sPi; field_simp
  rw [e] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  simp only [Pi.div_apply]
  have hfac : (Nat.choose (2 * m) m : ℝ) = ((2 * m).factorial : ℝ) / ((m.factorial : ℝ) * m.factorial) := by
    rw [Nat.cast_choose ℝ (by omega : m ≤ 2 * m)]
    congr 3; congr 1; omega
  unfold Stirling.stirlingSeq
  rw [hfac]
  push_cast
  have s1 : Real.sqrt (2 * (2 * (m:ℝ))) = 2 * Real.sqrt m := by
    rw [show 2 * (2 * (m:ℝ)) = 2 ^ 2 * m by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have s2 : Real.sqrt (2 * (m:ℝ)) ^ 2 = 2 * m := Real.sq_sqrt (by positivity)
  have hs : 0 < Real.sqrt (m:ℝ) := Real.sqrt_pos.2 hmr
  have hss : Real.sqrt (m:ℝ) ^ 2 = m := Real.sq_sqrt hmr.le
  have hf : (0:ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hE : 0 < Real.exp 1 := Real.exp_pos 1
  have e4 : (2 * (m:ℝ) / Real.exp 1) ^ (2 * m) = 4 ^ m * ((m:ℝ) / Real.exp 1) ^ (2 * m) := by
    rw [show 2 * (m:ℝ) / Real.exp 1 = 2 * (m / Real.exp 1) by ring, mul_pow, pow_mul]; norm_num
  have e5 : (((m:ℝ) / Real.exp 1) ^ m) ^ 2 = ((m:ℝ) / Real.exp 1) ^ (2 * m) := by rw [← pow_mul, mul_comm]
  rw [s1, e4, div_pow (m.factorial : ℝ) (Real.sqrt (2 * (m:ℝ)) * ((m:ℝ) / Real.exp 1) ^ m) 2, mul_pow (Real.sqrt (2 * (m:ℝ))), s2, e5]
  have hP : 0 < ((m:ℝ) / Real.exp 1) ^ (2 * m) := by positivity
  generalize ((m:ℝ) / Real.exp 1) ^ (2 * m) = P at hP
  generalize ((2 * m).factorial : ℝ) = F2
  field_simp
  rw [hss]

noncomputable def Y (j M : ℕ) : ℝ := (Nat.choose (2 * M + 1) (M + j) : ℝ) * Real.sqrt ((2 * M + 1 : ℕ):ℝ) / 2 ^ (2 * M + 1)

lemma Y_one : Tendsto (Y 1) atTop (𝓝 (Real.sqrt 2 / Real.sqrt Real.pi)) := by
  have h := B_lim.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun M : ℕ => Real.sqrt (2 - 1 / ((M + 1 : ℕ):ℝ))) atTop (𝓝 (Real.sqrt (2 - 0))) :=
    (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.sub ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)))
  rw [sub_zero] at h2
  have h3 := h.mul h2
  rw [one_div_mul_eq_div] at h3
  refine h3.congr fun M => ?_
  simp only [Function.comp]
  unfold Y
  have hc : (Nat.choose (2 * (M + 1)) (M + 1) : ℝ) = 2 * Nat.choose (2 * M + 1) (M + 1) := by
    have e : 2 * (M + 1) = (2 * M + 1) + 1 := by ring
    rw [e, Nat.choose_succ_succ]
    have : Nat.choose (2 * M + 1) M = Nat.choose (2 * M + 1) (M + 1) := by
      rw [← Nat.choose_symm_of_eq_add (by omega : 2 * M + 1 = M + (M + 1))]
    rw [this]; push_cast; ring
  rw [hc]
  have hM : (0:ℝ) < ((M + 1 : ℕ):ℝ) := by positivity
  have hs : Real.sqrt ((M + 1 : ℕ):ℝ) * Real.sqrt (2 - 1 / ((M + 1 : ℕ):ℝ)) = Real.sqrt ((2 * M + 1 : ℕ):ℝ) := by
    rw [← Real.sqrt_mul hM.le]; congr 1; push_cast; field_simp; ring
  have e4 : (4:ℝ) ^ (M + 1) = 2 * 2 ^ (2 * M + 1) := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, ← pow_mul, show 2 * (M + 1) = (2 * M + 1) + 1 by ring, pow_succ]; ring
  rw [e4, ← hs]
  field_simp

lemma Y_lim (j : ℕ) : Tendsto (Y (j + 1)) atTop (𝓝 (Real.sqrt 2 / Real.sqrt Real.pi)) := by
  induction j with
  | zero => exact Y_one
  | succ j ih =>
    have hr : Tendsto (fun M : ℕ => 1 - (2 * (j:ℝ) + 2) / ((M:ℝ) + (j + 2))) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
    rw [sub_zero] at hr
    have h := ih.mul hr
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (j + 1)] with M hM
    unfold Y
    have hc := Nat.choose_succ_right_eq (2 * M + 1) (M + (j + 1))
    have hcr : (Nat.choose (2 * M + 1) (M + (j + 1) + 1) : ℝ) * ((M:ℝ) + (j + 2)) = Nat.choose (2 * M + 1) (M + (j + 1)) * ((M:ℝ) - j) := by
      have e : 2 * M + 1 - (M + (j + 1)) = M - j := by omega
      rw [e] at hc
      have := congrArg (Nat.cast (R := ℝ)) hc
      push_cast [Nat.cast_sub (by omega : j ≤ M)] at this
      linarith
    have hp : (0:ℝ) < (M:ℝ) + (j + 2) := by positivity
    have e2 : (Nat.choose (2 * M + 1) (M + (j + 1 + 1)) : ℝ) = Nat.choose (2 * M + 1) (M + (j + 1)) * (1 - (2 * (j:ℝ) + 2) / ((M:ℝ) + (j + 2))) := by
      rw [show M + (j + 1 + 1) = M + (j + 1) + 1 by ring]
      have e3 : 1 - (2 * (j:ℝ) + 2) / ((M:ℝ) + (j + 2)) = ((M:ℝ) - j) / ((M:ℝ) + (j + 2)) := by field_simp; ring
      rw [e3, mul_div_assoc', eq_div_iff hp.ne', hcr]
    rw [e2]; ring

lemma Z_lim (i : ℕ) (hi : i < 9) : Tendsto (fun m : ℕ => (Nat.choose (2 * m + 9) (m + i) : ℝ) * Real.sqrt ((2 * m + 9 : ℕ):ℝ) / 2 ^ (2 * m + 9)) atTop (𝓝 (Real.sqrt 2 / Real.sqrt Real.pi)) := by
  have key : ∀ j, j < 5 → Tendsto (fun m : ℕ => (Nat.choose (2 * m + 9) (m + 4 + (j + 1)) : ℝ) * Real.sqrt ((2 * m + 9 : ℕ):ℝ) / 2 ^ (2 * m + 9)) atTop (𝓝 (Real.sqrt 2 / Real.sqrt Real.pi)) := by
    intro j _
    refine ((Y_lim j).comp (tendsto_add_atTop_nat 4)).congr fun m => ?_
    simp only [Function.comp]
    unfold Y
    rw [show 2 * (m + 4) + 1 = 2 * m + 9 by ring]
  by_cases h : 5 ≤ i
  · refine (key (i - 5) (by omega)).congr fun m => ?_
    rw [show m + 4 + (i - 5 + 1) = m + i by omega]
  · refine (key (4 - i) (by omega)).congr fun m => ?_
    rw [← Nat.choose_symm_of_eq_add (by omega : 2 * m + 9 = (m + i) + (m + 4 + (4 - i + 1)))]

def d (i : ℕ) : ℕ := (i - 4) + (4 - i)

noncomputable def Err (m i : ℕ) : ℝ := 1 - ((m + 9 - i : ℕ):ℝ) * (1/2) ^ (m + i) - 2 * (1/2) ^ (m + 9 - i) - 2 * ((m + i : ℕ):ℝ) * (3/4) ^ (m + 9 - i)

lemma Err_lim (i : ℕ) (hi : i < 9) : Tendsto (fun m => Err m i) atTop (𝓝 1) := by
  have g : ∀ q : ℝ, 0 ≤ q → q < 1 → ∀ b : ℝ, Tendsto (fun m : ℕ => ((m:ℝ) + b) * q ^ m) atTop (𝓝 0) := by
    intro q h0 h1 b
    have a1 := tendsto_self_mul_const_pow_of_lt_one h0 h1
    have a2 := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul b
    rw [mul_zero] at a2
    have := a1.add a2
    rw [add_zero] at this
    exact this.congr fun m => by ring
  have t1 := (g (1/2) (by norm_num) (by norm_num) ((9 - i : ℕ):ℝ)).const_mul ((1/2 : ℝ) ^ i)
  have t2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul (2 * (1/2 : ℝ) ^ (9 - i))
  have t3 := (g (3/4) (by norm_num) (by norm_num) (i:ℝ)).const_mul (2 * (3/4 : ℝ) ^ (9 - i))
  rw [mul_zero] at t1 t2 t3
  have := ((tendsto_const_nhds (x := (1:ℝ))).sub t1).sub t2 |>.sub t3
  simp only [sub_zero] at this
  refine this.congr fun m => ?_
  unfold Err
  rw [show m + 9 - i = m + (9 - i) by omega]
  push_cast
  rw [pow_add, pow_add, pow_add]; ring

lemma expo (m i : ℕ) (hi : i < 9) : (m + i) * (m + 9 - i) + (m + 9 - i) + d i ^ 2 = (m + 5) ^ 2 := by
  rw [show m + 9 - i = m + (9 - i) by omega]
  unfold d
  interval_cases i <;> norm_num <;> ring

/-- The lower bound along odd n. -/
lemma odd_low (m : ℕ) (hm : 1 ≤ m) : ∑ i ∈ range 9, (Nat.choose (2 * m + 9) (m + i) : ℝ) * ((2:ℝ) ^ ((m + 5) ^ 2) * (1/2) ^ (d i ^ 2) * Err m i) ≤ (OMA.S_oeis_a223911.a (2 * m + 9) : ℝ) := by
  have h := a_low (2 * m + 9) ((range 9).image (fun i => m + i)) (by
    intro q hq
    rw [mem_image] at hq
    obtain ⟨i, hi, rfl⟩ := hq
    rw [mem_range] at hi
    omega)
  rw [sum_image (by intro x _ y _ hxy; simpa using hxy)] at h
  have hr : ((∑ i ∈ range 9, (Nat.choose (2 * m + 9) (m + i) : ℤ) * ∑ a ∈ Ico 1 (2 * m + 9 - (m + i)), (Nat.choose (2 * m + 9 - (m + i)) a * (f a (m + i) * f (m + i) (2 * m + 9 - (m + i) - a)) : ℤ) : ℤ) : ℝ) ≤ (OMA.S_oeis_a223911.a (2 * m + 9) : ℝ) := by exact_mod_cast h
  refine le_trans ?_ hr
  rw [Int.cast_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mem_range] at hi
  rw [Int.cast_mul, Int.cast_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have e : 2 * m + 9 - (m + i) = m + 9 - i := by omega
  rw [e]
  refine le_trans (le_of_eq ?_) (inner_low (m + 9 - i) (m + i) (by omega) (by omega))
  have hx := expo m i hi
  have hp : (2:ℝ) ^ ((m + 5) ^ 2) * (1/2) ^ (d i ^ 2) = 2 ^ ((m + i) * (m + 9 - i)) * 2 ^ (m + 9 - i) := by
    rw [← hx, pow_add, pow_add, mul_assoc, ← mul_pow]; norm_num
  rw [hp]
  unfold Err
  generalize m + 9 - i = p
  have e1 : (2:ℝ) ^ p * (1/2) ^ p = 1 := by rw [← mul_pow]; norm_num
  have e2 : (2:ℝ) ^ p * (3/4) ^ p = (3/2) ^ p := by rw [← mul_pow]; norm_num
  linear_combination (-(2:ℝ) ^ ((m + i) * p) * 2) * e1 - (2:ℝ) ^ ((m + i) * p) * 2 * ((m + i : ℕ):ℝ) * e2

/-! ### the theta constant -/

noncomputable def qq : ℝ := (2:ℝ) ^ (-(1/4 : ℝ))

lemma qq_pos : 0 < qq := by unfold qq; positivity
lemma qq_four : qq ^ 4 = 1/2 := by
  unfold qq; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
lemma qq_lt : qq ≤ 0.8408964153 := by
  by_contra h
  push Not at h
  have := pow_lt_pow_left₀ h (by norm_num) (show (4:ℕ) ≠ 0 by norm_num)
  rw [qq_four] at this
  norm_num at this
lemma qq_lt1 : qq < 1 := lt_of_le_of_lt qq_lt (by norm_num)

lemma theta_summable : Summable (fun n : ℕ => qq ^ ((n + 1) ^ 2)) := by
  refine Summable.of_nonneg_of_le (fun _ => by have := qq_pos; positivity) (fun n => ?_) (summable_geometric_of_lt_one qq_pos.le qq_lt1)
  exact pow_le_pow_of_le_one qq_pos.le qq_lt1.le (by nlinarith)

lemma qq12 : qq ^ 12 = 1/8 := by
  rw [show (12:ℕ) = 4 * 3 by norm_num, pow_mul, qq_four]; norm_num

lemma tail_term (n : ℕ) : qq ^ ((n + 11 + 1) ^ 2) ≤ (1/8) ^ (n + 12) := by
  rw [← qq12, ← pow_mul]
  exact pow_le_pow_of_le_one qq_pos.le qq_lt1.le (by nlinarith)

lemma tail_bd : ∑' n : ℕ, qq ^ ((n + 11 + 1) ^ 2) ≤ 1/1000000000 := by
  have hg : Summable (fun n : ℕ => (1/8 : ℝ) ^ n) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hs : Summable (fun n : ℕ => (1/8 : ℝ) ^ (n + 12)) := by
    simp_rw [pow_add]; exact hg.mul_right _
  have h1 : ∑' n : ℕ, qq ^ ((n + 11 + 1) ^ 2) ≤ ∑' n : ℕ, (1/8 : ℝ) ^ (n + 12) :=
    Summable.tsum_le_tsum tail_term ((summable_nat_add_iff (f := fun n : ℕ => qq ^ ((n + 1) ^ 2)) 11).2 theta_summable) hs
  have h2 : ∑' n : ℕ, (1/8 : ℝ) ^ (n + 12) = (1/8) ^ 12 * (1 - 1/8)⁻¹ := by
    simp_rw [pow_add]
    rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num), mul_comm]
  rw [h2] at h1
  refine h1.trans ?_
  norm_num

lemma pw (k r : ℕ) : qq ^ (4 * k + r) = (1/2) ^ k * qq ^ r := by rw [pow_add, pow_mul, qq_four]

lemma head_eq : ∑ n ∈ range 11, qq ^ ((n + 1) ^ 2) = qq * (1 + 1/4 + 1/64 + 1/4096 + 1/1048576 + 1/1073741824) + (1/2 + 1/16 + 1/512 + 1/65536 + 1/33554432) := by
  have p4 := pw 1 0
  have p9 := pw 2 1
  have p16 := pw 4 0
  have p25 := pw 6 1
  have p36 := pw 9 0
  have p49 := pw 12 1
  have p64 := pw 16 0
  have p81 := pw 20 1
  have p100 := pw 25 0
  have p121 := pw 30 1
  norm_num at p4 p9 p16 p25 p36 p49 p64 p81 p100 p121
  simp only [sum_range_succ, sum_range_zero]
  norm_num
  rw [p4, p9, p16, p25, p36, p49, p64, p81, p100, p121]
  ring

lemma half_bound : ∑' n : ℕ, qq ^ ((n + 1) ^ 2) ≤ 1.628935 := by
  rw [← theta_summable.sum_add_tsum_nat_add 11, head_eq]
  have h1 := qq_lt
  have h2 : qq * (1 + 1/4 + 1/64 + 1/4096 + 1/1048576 + 1/1073741824) ≤ 0.8408964153 * (1 + 1/4 + 1/64 + 1/4096 + 1/1048576 + 1/1073741824) := mul_le_mul_of_nonneg_right h1 (by norm_num)
  have h3 := tail_bd
  norm_num at h2 ⊢
  linarith

noncomputable def θ : ℝ := ∑' k : ℤ, ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (k ^ 2)

lemma theta_le : θ ≤ 4.25787 := by
  unfold θ
  have e1 : ∀ n : ℕ, ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (((n:ℤ) + 1) ^ 2) = qq ^ ((n + 1) ^ 2) := by
    intro n
    have : ((n:ℤ) + 1) ^ 2 = (((n + 1) ^ 2 : ℕ) : ℤ) := by push_cast; ring
    rw [this, zpow_natCast]; rfl
  have e2 : ∀ n : ℕ, ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ ((-((n:ℤ) + 1)) ^ 2) = qq ^ ((n + 1) ^ 2) := by
    intro n
    rw [neg_sq, e1]
  rw [tsum_of_add_one_of_neg_add_one (f := fun k : ℤ => ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (k ^ 2)) (by simp_rw [e1]; exact theta_summable) (by simp_rw [e2]; exact theta_summable)]
  simp_rw [e1, e2]
  have := half_bound
  norm_num
  linarith

lemma theta_pos : 0 < θ := by
  unfold θ
  have e1 : ∀ n : ℕ, ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (((n:ℤ) + 1) ^ 2) = qq ^ ((n + 1) ^ 2) := by
    intro n
    have : ((n:ℤ) + 1) ^ 2 = (((n + 1) ^ 2 : ℕ) : ℤ) := by push_cast; ring
    rw [this, zpow_natCast]; rfl
  have e2 : ∀ n : ℕ, ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ ((-((n:ℤ) + 1)) ^ 2) = qq ^ ((n + 1) ^ 2) := by
    intro n
    rw [neg_sq, e1]
  rw [tsum_of_add_one_of_neg_add_one (f := fun k : ℤ => ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (k ^ 2)) (by simp_rw [e1]; exact theta_summable) (by simp_rw [e2]; exact theta_summable)]
  simp_rw [e1, e2]
  have : 0 ≤ ∑' n : ℕ, qq ^ ((n + 1) ^ 2) := tsum_nonneg fun n => by have := qq_pos; positivity
  norm_num
  linarith

end Tiered

open Tiered Finset Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a223911.main) := by
  intro H
  have hπ := sPi
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h4 : (0:ℝ) < 2 ^ (1/4 : ℝ) := by positivity
  have hθ := theta_pos
  have hc : OMA.S_oeis_a223911.c = θ / (Real.sqrt Real.pi * 2 ^ (1/4 : ℝ)) := rfl
  have hc0 : 0 < OMA.S_oeis_a223911.c := by rw [hc]; positivity
  set g : ℕ → ℝ := fun n => OMA.S_oeis_a223911.c * (2 : ℝ) ^ ((n : ℝ) ^ 2 / 4 + 3 * (n : ℝ) / 2) / Real.sqrt (n : ℝ) with hg
  have hg0 : ∀ m : ℕ, 0 < g (2 * m + 9) := fun m => by
    have : 0 < Real.sqrt ((2 * m + 9 : ℕ):ℝ) := Real.sqrt_pos.2 (by positivity)
    simp only [hg]; positivity
  have hodd : Tendsto (fun m : ℕ => 2 * m + 9) atTop atTop := tendsto_atTop_mono (fun m => by simp only [id]; omega) tendsto_id
  have hlim : Tendsto (fun m : ℕ => (OMA.S_oeis_a223911.a (2 * m + 9) : ℝ) / g (2 * m + 9)) atTop (𝓝 1) := by
    have hne : ∀ᶠ n : ℕ in atTop, g n ≠ 0 := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
      simp only [hg]; positivity
    exact ((Asymptotics.isEquivalent_iff_tendsto_one hne).1 H).comp hodd
  have hlow : Tendsto (fun m : ℕ => ∑ i ∈ range 9, ((Nat.choose (2 * m + 9) (m + i) : ℝ) * Real.sqrt ((2 * m + 9 : ℕ):ℝ) / 2 ^ (2 * m + 9)) * Err m i * ((2:ℝ) ^ (1/4 : ℝ) * (1/2) ^ (d i ^ 2) / OMA.S_oeis_a223911.c)) atTop (𝓝 (∑ i ∈ range 9, (Real.sqrt 2 / Real.sqrt Real.pi) * 1 * ((2:ℝ) ^ (1/4 : ℝ) * (1/2) ^ (d i ^ 2) / OMA.S_oeis_a223911.c))) := by
    refine tendsto_finsetSum _ fun i hi => ?_
    exact ((Z_lim i (mem_range.1 hi)).mul (Err_lim i (mem_range.1 hi))).mul_const _
  have hle : (∑ i ∈ range 9, (Real.sqrt 2 / Real.sqrt Real.pi) * 1 * ((2:ℝ) ^ (1/4 : ℝ) * (1/2) ^ (d i ^ 2) / OMA.S_oeis_a223911.c)) ≤ 1 := by
    refine le_of_tendsto_of_tendsto hlow hlim ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [le_div_iff₀ (hg0 m)]
    refine le_trans (le_of_eq ?_) (odd_low m hm)
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    have hs : 0 < Real.sqrt ((2 * m + 9 : ℕ):ℝ) := Real.sqrt_pos.2 (by positivity)
    have hexp : (2 : ℝ) ^ (((2 * m + 9 : ℕ) : ℝ) ^ 2 / 4 + 3 * ((2 * m + 9 : ℕ) : ℝ) / 2) * (2:ℝ) ^ (1/4 : ℝ) = 2 ^ ((m + 5) ^ 2) * 2 ^ (2 * m + 9) := by
      have e : ((2 * m + 9 : ℕ) : ℝ) ^ 2 / 4 + 3 * ((2 * m + 9 : ℕ) : ℝ) / 2 + 1/4 = (((m + 5) ^ 2 + (2 * m + 9) : ℕ) : ℝ) := by push_cast; ring
      rw [← Real.rpow_add (by norm_num), ← pow_add, e, Real.rpow_natCast]
    simp only [hg]
    generalize (Nat.choose (2 * m + 9) (m + i) : ℝ) = C
    generalize (2 : ℝ) ^ (((2 * m + 9 : ℕ) : ℝ) ^ 2 / 4 + 3 * ((2 * m + 9 : ℕ) : ℝ) / 2) = U at hexp ⊢
    generalize Real.sqrt ((2 * m + 9 : ℕ):ℝ) = R at hs ⊢
    generalize (1/2 : ℝ) ^ (d i ^ 2) = V
    have hp : (0:ℝ) < 2 ^ (2 * m + 9) := by positivity
    field_simp
    linear_combination (C * Err m i * V) * hexp
  have hsum : ∑ i ∈ range 9, (Real.sqrt 2 / Real.sqrt Real.pi) * 1 * ((2:ℝ) ^ (1/4 : ℝ) * (1/2) ^ (d i ^ 2) / OMA.S_oeis_a223911.c) = 4.25787353515625 / θ := by
    have e : ∀ i ∈ range 9, (Real.sqrt 2 / Real.sqrt Real.pi) * 1 * ((2:ℝ) ^ (1/4 : ℝ) * (1/2) ^ (d i ^ 2) / OMA.S_oeis_a223911.c) = 2 / θ * (1/2) ^ (d i ^ 2) := by
      intro i _
      have h22 : Real.sqrt 2 * ((2:ℝ) ^ (1/4 : ℝ) * (2:ℝ) ^ (1/4 : ℝ)) = 2 := by
        rw [← Real.rpow_add (by norm_num), Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num)]; norm_num
      rw [hc]
      generalize (1/2 : ℝ) ^ (d i ^ 2) = V
      field_simp
      linear_combination V * h22
    rw [sum_congr rfl e, ← mul_sum]
    have : ∑ i ∈ range 9, (1/2 : ℝ) ^ (d i ^ 2) = 2.128936767578125 := by
      simp only [sum_range_succ, sum_range_zero]
      unfold d
      norm_num
    rw [this]; field_simp; norm_num
  rw [hsum, div_le_one hθ] at hle
  have := theta_le
  norm_num at hle this
  linarith
