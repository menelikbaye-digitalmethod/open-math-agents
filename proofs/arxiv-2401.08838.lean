import OMAStatements.S_arxiv_2401_08838
import Mathlib

-- Problem: the binary echelon tree uniquely maximizes the stairs2 index (arXiv 2401.08838,
-- Theorem 1 of Currie and Wicke).
-- Upstream: statements/arxiv-2401.08838.lean (declaration OMA.S_arxiv_2401_08838.main)
-- Credit: @marcusbuffett
-- Proof: let E n be the ratio sum of the echelon tree, k the largest power of two below n and
-- j = n - k, so E n = (k - 1) + E j + j / k. By strong induction on n, every split n = a + b with
-- b <= a gives E a + E b + b / a <= E n, with equality only for a = k. If a > k, write a = k + p
-- and use E p + E b <= E j. If a < k, put c = k / 2 and a = c + q; when b < c compare with the
-- split (b, q) of c + j, and when b >= c write b = c + r and use the split (q, r) of j. Each case
-- ends in an elementary inequality between fractions. Structural induction on trees then gives
-- the bound and the uniqueness up to isomorphism.

namespace OMA.P240108838

open OMA.S_arxiv_2401_08838 OMA.S_arxiv_2401_08838.BTree

/-- The largest power of two strictly below `n` (for `n ≥ 2`). -/
def K (n : ℕ) : ℕ := 2 ^ Nat.log 2 (n - 1)

lemma K_pos (n : ℕ) : 0 < K n := Nat.two_pow_pos _

lemma K_spec (n : ℕ) (hn : 2 ≤ n) : K n < n ∧ n ≤ 2 * K n := by
  have h1 := Nat.pow_log_le_self 2 (show n - 1 ≠ 0 by omega)
  have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n - 1)
  unfold K; rw [pow_succ] at h2; constructor <;> omega

lemma be_le_one (n : ℕ) (hn : n ≤ 1) : be n = leaf := by
  rw [be]; simp [hn]

lemma be_eq (n : ℕ) (hn : 2 ≤ n) :
    be n = node (fb (Nat.log 2 (n - 1))) (be (n - K n)) := by
  rw [be]; simp [show ¬ n ≤ 1 by omega, K]

lemma leaves_fb (h : ℕ) : (fb h).leaves = 2 ^ h := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [fb, leaves, ih, pow_succ]; ring

lemma ratioSum_fb (h : ℕ) : (fb h).ratioSum = (2 : ℚ) ^ h - 1 := by
  induction h with
  | zero => simp [fb, ratioSum]
  | succ h ih =>
    simp only [fb, ratioSum, ih, leaves_fb, min_self, max_self]
    rw [div_self (by positivity)]; push_cast; ring

lemma log_eq (e m : ℕ) (h1 : 2 ^ e ≤ m) (h2 : m < 2 ^ (e + 1)) : Nat.log 2 m = e :=
  Nat.log_eq_of_pow_le_of_lt_pow h1 h2

lemma K_of (e m : ℕ) (h1 : 2 ^ e < m) (h2 : m ≤ 2 ^ (e + 1)) : K m = 2 ^ e := by
  unfold K; rw [log_eq e (m - 1) (by omega) (by omega)]

lemma be_pow (e : ℕ) : be (2 ^ e) = fb e := by
  induction e with
  | zero => rw [be_le_one _ (by simp)]; rfl
  | succ e ih =>
    have h2 : 2 ≤ 2 ^ (e + 1) := by
      have := Nat.one_le_two_pow (n := e); rw [pow_succ]; omega
    have hk : K (2 ^ (e + 1)) = 2 ^ e := K_of e _ (by rw [pow_succ]; have := Nat.two_pow_pos e; omega) le_rfl
    rw [be_eq _ h2, hk, show 2 ^ (e + 1) - 2 ^ e = 2 ^ e by rw [pow_succ]; omega, ih]
    have : Nat.log 2 (2 ^ (e + 1) - 1) = e :=
      log_eq e _ (by rw [pow_succ]; have := Nat.two_pow_pos e; omega) (by omega)
    rw [this]; rfl

lemma leaves_pos (T : BTree) : 1 ≤ T.leaves := by
  induction T with
  | leaf => simp [leaves]
  | node l r ihl ihr => simp only [leaves]; omega

lemma leaves_be (n : ℕ) (hn : 1 ≤ n) : (be n).leaves = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · rw [be_le_one n (by omega)]; simp [leaves]; omega
    · have hs := K_spec n h
      rw [be_eq n h, leaves, leaves_fb, ih _ (Nat.sub_lt (by omega) (K_pos n)) (by omega)]
      show K n + (n - K n) = n
      omega

/-- The maximum value of `ratioSum`, attained by the binary echelon tree. -/
noncomputable def E (n : ℕ) : ℚ := (be n).ratioSum

lemma E_zero : E 0 = 0 := by simp [E, be_le_one, ratioSum]

lemma E_one : E 1 = 0 := by simp [E, be_le_one, ratioSum]

lemma E_rec (n : ℕ) (hn : 2 ≤ n) :
    E n = ((K n : ℕ) : ℚ) - 1 + E (n - K n) + ((n - K n : ℕ) : ℚ) / ((K n : ℕ) : ℚ) := by
  have hs := K_spec n hn
  unfold E
  rw [be_eq n hn, ratioSum, ratioSum_fb, leaves_fb, leaves_be _ (by omega)]
  have h1 : (2 : ℕ) ^ Nat.log 2 (n - 1) = K n := rfl
  rw [h1, Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)]
  rw [← h1]; push_cast; ring

lemma E_pow (e : ℕ) : E (2 ^ e) = ((2 ^ e : ℕ) : ℚ) - 1 := by
  unfold E; rw [be_pow, ratioSum_fb]; push_cast; ring

lemma E_add (e r : ℕ) (hr : r ≤ 2 ^ e) :
    E (2 ^ e + r) = ((2 ^ e : ℕ) : ℚ) - 1 + E r + (r : ℚ) / ((2 ^ e : ℕ) : ℚ) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · simp [E_zero, E_pow]
  rcases eq_or_lt_of_le hr with rfl | hrlt
  · rw [show 2 ^ e + 2 ^ e = 2 ^ (e + 1) by rw [pow_succ]; ring, E_pow, E_pow,
      div_self (by positivity)]
    push_cast; ring
  · have hk : K (2 ^ e + r) = 2 ^ e := K_of e _ (by omega) (by rw [pow_succ]; omega)
    rw [E_rec _ (by have := Nat.one_le_two_pow (n := e); omega), hk,
      show 2 ^ e + r - 2 ^ e = r by omega]

lemma E_le (n : ℕ) (hn : 1 ≤ n) : E n ≤ (n : ℚ) - 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · rw [show n = 1 by omega, E_one]; simp
    · have hs := K_spec n h
      have hk := K_pos n
      rw [E_rec n h]
      have h1 := ih (n - K n) (by omega) (by omega)
      have h2 : ((n - K n : ℕ) : ℚ) / ((K n : ℕ) : ℚ) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast hk)]; exact_mod_cast (by omega : n - K n ≤ K n)
      have h3 : ((n - K n : ℕ) : ℚ) = (n : ℚ) - (K n : ℚ) := by
        rw [Nat.cast_sub (by omega)]
      rw [h3] at h1 h2 ⊢
      linarith

/-- The inequality used when the larger part is below `k` and the smaller part below `k / 2`. -/
lemma ineq2 (c q j a b m : ℚ) (hj : 0 < j) (hjq : j < q) (hqc : q < c) (ha : a = c + q)
    (hb : b + q = c + j) (_hba : b ≤ a) (hb0 : 0 < b) (_hbc : b < c)
    (hm : m = min b q / max b q) :
    q / c + b / a + j / c - m < 1 + j / (2 * c) := by
  have hc : 0 < c := by linarith
  have ha0 : 0 < a := by linarith
  have T1 : b / a ≤ j / (2 * c) + 1 - q / c := by
    have : j / (2 * c) + 1 - q / c = (j + 2 * c - 2 * q) / (2 * c) := by field_simp; try ring
    rw [this, div_le_div_iff₀ ha0 (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (show j ≤ 2 * q by linarith) (show 0 ≤ c - q by linarith)]
  have T2 : j / c < m := by
    rw [hm]
    rcases le_total b q with h | h
    · rw [min_eq_left h, max_eq_right h, div_lt_div_iff₀ hc (by linarith)]
      nlinarith
    · rw [min_eq_right h, max_eq_left h, div_lt_div_iff₀ hc hb0]
      nlinarith
  linarith

/-- The inequality used when the larger part is below `k` and the smaller part at least `k / 2`. -/
lemma ineq3 (c q r : ℚ) (hq : 0 < q) (hr : 0 ≤ r) (hrq : r ≤ q) (hqc : q < c) :
    q / c + r / c - r / q + (c + r) / (c + q) < 1 + (q + r) / (2 * c) := by
  have hc : 0 < c := by linarith
  have A : r / c ≤ r / q := div_le_div_of_nonneg_left hr hq hqc.le
  have B : q / c + (c + r) / (c + q) ≤ 1 + (q + r) / (2 * c) := by
    have e1 : 1 + (q + r) / (2 * c) - q / c = (2 * c + r - q) / (2 * c) := by field_simp; try ring
    have : (c + r) / (c + q) ≤ (2 * c + r - q) / (2 * c) := by
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      nlinarith [mul_nonneg (show 0 ≤ q - r by linarith) (show 0 ≤ c - q by linarith)]
    linarith
  rcases eq_or_lt_of_le hr with h0 | h0
  · -- r = 0: the second inequality is strict
    subst h0
    have : (c + 0) / (c + q) < (2 * c + 0 - q) / (2 * c) := by
      rw [div_lt_div_iff₀ (by linarith) (by positivity)]
      nlinarith [mul_pos hq (show 0 < c - q by linarith)]
    have e1 : 1 + (q + 0) / (2 * c) - q / c = (2 * c + 0 - q) / (2 * c) := by field_simp; try ring
    simp only [zero_div, sub_zero, add_zero] at this e1 ⊢
    linarith
  · have A' : r / c < r / q := div_lt_div_of_pos_left h0 hq hqc
    linarith

/-- `Psym n`: every split of `n` into two positive parts is at most the echelon value, with
equality only for the echelon split. -/
def Psym (n : ℕ) : Prop :=
  ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a + b = n →
    E a + E b + ((min a b : ℕ) : ℚ) / ((max a b : ℕ) : ℚ) ≤ E n ∧
      (E a + E b + ((min a b : ℕ) : ℚ) / ((max a b : ℕ) : ℚ) = E n → max a b = K n)

lemma Psym.weak {n : ℕ} (h : Psym n) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b = n) :
    E a + E b ≤ E n := by
  have := (h a b ha hb hab).1
  have : (0 : ℚ) ≤ ((min a b : ℕ) : ℚ) / ((max a b : ℕ) : ℚ) := by positivity
  linarith

lemma Pasym (n : ℕ) (ih : ∀ m < n, Psym m) (a b : ℕ) (hb : 1 ≤ b) (hba : b ≤ a)
    (hab : a + b = n) :
    E a + E b + (b : ℚ) / (a : ℚ) ≤ E n ∧ (E a + E b + (b : ℚ) / (a : ℚ) = E n → a = K n) := by
  have hn : 2 ≤ n := by omega
  obtain ⟨hk1, hk2⟩ := K_spec n hn
  have hkpos := K_pos n
  set k := K n with hkdef
  obtain ⟨e, he⟩ : ∃ e, k = 2 ^ e := ⟨_, rfl⟩
  have hEn := E_rec n hn
  rw [← hkdef] at hEn
  have ha0 : (0 : ℚ) < a := by exact_mod_cast (show 0 < a by omega)
  -- the case `n = 2k`
  rcases eq_or_lt_of_le hk2 with h2k | h2k
  · have hEn' : E n = 2 * (k : ℚ) - 1 := by
      rw [h2k, he, show 2 * 2 ^ e = 2 ^ (e + 1) by ring, E_pow]; push_cast; ring
    have h1 := E_le a (by omega)
    have h2 := E_le b (by omega)
    have hcast : (a : ℚ) + b = 2 * k := by exact_mod_cast (show a + b = 2 * k by omega)
    have h3 : (b : ℚ) / a ≤ 1 := by
      rw [div_le_one ha0]; exact_mod_cast hba
    refine ⟨by linarith, fun heq => ?_⟩
    have h4 : 1 ≤ (b : ℚ) / a := by linarith
    rw [le_div_iff₀ ha0, one_mul] at h4
    have : a ≤ b := by exact_mod_cast h4
    omega
  -- now `n < 2k`, so `j = n - k < k`
  set j := n - k with hj
  have hjk : j < k := by omega
  have hj1 : 1 ≤ j := by omega
  have hjcast : (j : ℚ) = (n : ℚ) - k := by rw [hj, Nat.cast_sub (by omega)]
  rcases lt_trichotomy a k with hlt | heq | hgt
  · -- the larger part is below `k`; then `k = 2c` and `c < a`
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := by
      rcases e with _ | e'
      · simp at he; omega
      · exact ⟨e', rfl⟩
    set c := 2 ^ e' with hc
    have hkc : k = 2 * c := by rw [he, pow_succ]; ring
    have hc1 : 1 ≤ c := Nat.one_le_two_pow
    have hca : c < a := by omega
    set q := a - c with hq
    have hEa : E a = (c : ℚ) - 1 + E q + (q : ℚ) / c := by
      have := E_add e' q (by omega)
      rw [show 2 ^ e' + q = a by omega] at this
      rw [this]
    have hEn2 : E n = 2 * (c : ℚ) - 1 + E j + (j : ℚ) / (2 * c) := by
      rw [hEn, hkc]; push_cast; ring
    have hqc : q < c := by omega
    have hcq : (a : ℚ) = c + q := by exact_mod_cast (show a = c + q by omega)
    have hcpos : (0 : ℚ) < c := by exact_mod_cast (show 0 < c by omega)
    suffices hlt' : E a + E b + (b : ℚ) / (a : ℚ) < E n by
      exact ⟨hlt'.le, fun h => absurd h hlt'.ne⟩
    rcases Nat.lt_or_ge b c with hbc | hbc
    · -- the smaller part is below `c`: compare with the split `(b, q)` of `c + j`
      have hjq : j < q := by omega
      have hP := ih (c + j) (by omega) b q hb (by omega) (by omega)
      have hEcj : E (c + j) = (c : ℚ) - 1 + E j + (j : ℚ) / c := by
        have := E_add e' j (by omega); rw [this]
      have key := ineq2 c q j a b (((min b q : ℕ) : ℚ) / ((max b q : ℕ) : ℚ))
        (by exact_mod_cast (show 0 < j by omega)) (by exact_mod_cast hjq)
        (by exact_mod_cast hqc) hcq
        (by exact_mod_cast (show b + q = c + j by omega)) (by exact_mod_cast hba)
        (by exact_mod_cast (show 0 < b by omega)) (by exact_mod_cast hbc)
        (by push_cast; rfl)
      rw [hEa, hEn2]
      linarith [hP.1]
    · -- the smaller part is at least `c`: compare with the split `(q, r)` of `j`
      set r := b - c with hr
      have hrq : r ≤ q := by omega
      have hjqr : j = q + r := by omega
      have hEb : E b = (c : ℚ) - 1 + E r + (r : ℚ) / c := by
        have := E_add e' r (by omega)
        rw [show 2 ^ e' + r = b by omega] at this
        rw [this]
      have hq0 : (0 : ℚ) < q := by exact_mod_cast (show 0 < q by omega)
      have hPj : E q + E r + (r : ℚ) / q ≤ E j := by
        rcases Nat.eq_zero_or_pos r with h0 | h0
        · rw [h0, E_zero, Nat.cast_zero, zero_div, hjqr, h0, add_zero]; simp
        · have := (ih j (by omega) q r (by omega) h0 hjqr.symm).1
          rwa [Nat.min_eq_right hrq, Nat.max_eq_left hrq] at this
      have key := ineq3 c q r hq0 (by positivity) (by exact_mod_cast hrq)
        (by exact_mod_cast hqc)
      have hbq : (b : ℚ) = c + r := by exact_mod_cast (show b = c + r by omega)
      have hjq' : (j : ℚ) = q + r := by exact_mod_cast hjqr
      rw [hEa, hEb, hEn2, hcq, hbq, hjq']
      linarith
  · -- the echelon split
    have hbj : b = j := by omega
    have hEk : E k = (k : ℚ) - 1 := by rw [he, E_pow]
    have : E a + E b + (b : ℚ) / (a : ℚ) = E n := by
      rw [hEn, heq, hEk, hbj]
    exact ⟨this.le, fun _ => heq⟩
  · -- the larger part is above `k`
    set p := a - k with hp
    have hpj : p < j := by omega
    have hp1 : 1 ≤ p := by omega
    have hEa : E a = (k : ℚ) - 1 + E p + (p : ℚ) / k := by
      have := E_add e p (by omega)
      rw [← he, show k + p = a by omega] at this
      rw [this]
    have hP := (ih j (by omega)).weak p b hp1 hb (by omega)
    have hkq : (0 : ℚ) < k := by exact_mod_cast hkpos
    have hb0 : (0 : ℚ) < b := by exact_mod_cast (show 0 < b by omega)
    have hlt : (b : ℚ) / a < (b : ℚ) / k :=
      div_lt_div_of_pos_left hb0 hkq (by exact_mod_cast hgt)
    have hjpb : (j : ℚ) = p + b := by exact_mod_cast (show j = p + b by omega)
    have hdiv : (j : ℚ) / k = (p : ℚ) / k + (b : ℚ) / k := by rw [hjpb, add_div]
    have hlt' : E a + E b + (b : ℚ) / (a : ℚ) < E n := by
      rw [hEa, hEn]
      linarith
    exact ⟨hlt'.le, fun h => absurd h hlt'.ne⟩

lemma psym_all (n : ℕ) : Psym n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b ha hb hab
    rcases le_total b a with h | h
    · rw [Nat.min_eq_right h, Nat.max_eq_left h]
      exact Pasym n ih a b hb h hab
    · rw [Nat.min_eq_left h, Nat.max_eq_right h]
      have := Pasym n ih b a ha h (by omega)
      rwa [add_comm (E b)] at this

lemma tree_bound (T : BTree) :
    T.ratioSum ≤ E T.leaves ∧ (T.ratioSum = E T.leaves → Iso T (be T.leaves)) := by
  induction T with
  | leaf =>
    refine ⟨by simp [ratioSum, leaves, E_one], fun _ => ?_⟩
    rw [show leaf.leaves = 1 from rfl, be_le_one 1 le_rfl]; exact Iso.leaf
  | node l r ihl ihr =>
    have hl := leaves_pos l
    have hr := leaves_pos r
    have hP := psym_all (l.leaves + r.leaves) l.leaves r.leaves hl hr rfl
    have hsum : (node l r).ratioSum = l.ratioSum + r.ratioSum +
        ((min l.leaves r.leaves : ℕ) : ℚ) / ((max l.leaves r.leaves : ℕ) : ℚ) := rfl
    have hlv : (node l r).leaves = l.leaves + r.leaves := rfl
    rw [hsum, hlv]
    refine ⟨by linarith [ihl.1, ihr.1, hP.1], fun heq => ?_⟩
    have h1 : l.ratioSum = E l.leaves := by linarith [ihl.1, ihr.1, hP.1]
    have h2 : r.ratioSum = E r.leaves := by linarith [ihl.1, ihr.1, hP.1]
    have hmax := hP.2 (by linarith [ihl.1, ihr.1, hP.1])
    have Il := ihl.2 h1
    have Ir := ihr.2 h2
    set n := l.leaves + r.leaves with hn
    have hn2 : 2 ≤ n := by omega
    have hbe : be n = node (be (K n)) (be (n - K n)) := by
      rw [be_eq n hn2, K, be_pow]
    rw [hbe]
    rcases le_total l.leaves r.leaves with h | h
    · rw [Nat.max_eq_right h] at hmax
      have hx : l.leaves = n - K n := by omega
      rw [hx] at Il; rw [hmax] at Ir
      exact Iso.swap Il Ir
    · rw [Nat.max_eq_left h] at hmax
      have hy : r.leaves = n - K n := by omega
      rw [hy] at Ir; rw [hmax] at Il
      exact Iso.node Il Ir

theorem solve : ∀ n : ℕ, 1 ≤ n →
    (be n).leaves = n ∧
      ∀ T : BTree, T.leaves = n →
        T.stairs2 ≤ (be n).stairs2 ∧ (T.stairs2 = (be n).stairs2 → Iso T (be n)) := by
  intro n hn
  refine ⟨leaves_be n hn, fun T hT => ?_⟩
  have hb := tree_bound T
  rw [hT] at hb
  have hbe : (be n).leaves = n := leaves_be n hn
  unfold stairs2
  rw [hT, hbe]
  rcases Nat.lt_or_ge n 2 with h | h
  · have h1 : n = 1 := by omega
    simp only [show n ≤ 1 by omega, if_true, le_refl, true_and]
    intro _
    subst h1
    cases T with
    | leaf => rw [be_le_one 1 le_rfl]; exact Iso.leaf
    | node l r =>
      have := leaves_pos l; have := leaves_pos r
      simp only [leaves] at hT; omega
  · simp only [show ¬ n ≤ 1 by omega, if_false]
    have hpos : (0 : ℚ) < (n : ℚ) - 1 := by
      have : (2 : ℚ) ≤ n := by exact_mod_cast h
      linarith
    refine ⟨div_le_div_of_nonneg_right hb.1 hpos.le, fun heq => hb.2 ?_⟩
    rw [div_left_inj' hpos.ne'] at heq
    exact heq

end OMA.P240108838

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_08838.main := by
  exact OMA.P240108838.solve
