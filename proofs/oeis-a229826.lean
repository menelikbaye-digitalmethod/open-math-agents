import OMAStatements.S_oeis_a229826
import Mathlib

/-!
# OEIS A229826: among multiples of 7 not divisible by 3, odious numbers strictly outnumber evil ones at every cutoff

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. Let t(k) = (-1)^(binary weight of k), so t(2^b q + r) = t(q) t(r) for r < 2^b, and D(X) = sum over k
< X with 7 | k, 3 not dividing k, of t(k) (evil minus odious). With the periodic weights v3(k) =
3[3|k] - 1, v7(k) = 7[7|k] - 1, v21(k) = 7[7|k] - 21[21|k] + 3[3|k] - 1 and F_d(X) = sum_{k<X} t(k)
v_d(k), T(X) = sum_{k<X} t(k): 21 D = -F_3 + 2 F_7 + F_21 + 2T, |T| <= 1. Block identities (finite
checks): over a full block of 4, sum t(u) v3(a+u) = 3 v3(a); over a block of 64, sum t(u) v7(a+u) =
-7 v7(a) and sum t(u) v21(a+u) = -v21(a); partial blocks are bounded by 4, 50, 24. Hence F_3(4q+r) =
3 F_3(q) + O(4), F_7(64q+r) = -7 F_7(q) + O(50), F_21(64q+r) = -F_21(q) + O(24), giving F_3(X) >=
4*3^(m-1) + 2 for 4^m <= X, |F_7(X)| <= (49/3) 3^j 7^K, |F_21(X)| <= 24(K+1) for 64^K 4^j <= X. For
K >= 3 the F_3 term dominates and D(X) < 0; the range X <= 64^3 = 262144 is a finite computation
(largest value of D is -1).
-/

open OMA.S_oeis_a229826

namespace OMA.A229826Proof

def t (n : ℕ) : ℤ := (-1) ^ binaryWeight n

lemma t_zero : t 0 = 1 := by simp [t, binaryWeight]

lemma t_bit (q r : ℕ) (hr : r < 2) : t (2 * q + r) = t q * (-1) ^ r := by
  by_cases h : r = 0 ∧ q = 0
  · rcases h with ⟨rfl, rfl⟩
    simp [t_zero]
  · have hn : r ≠ 0 ∨ q ≠ 0 := by omega
    rw [show 2 * q + r = r + 2 * q by omega]
    simp only [t, binaryWeight, Nat.digits_add 2 (by omega) r q hr hn,
      List.sum_cons, pow_add]
    ring

lemma t_concat (b q r : ℕ) (hr : r < 2 ^ b) :
    t (2 ^ b * q + r) = t q * t r := by
  induction b generalizing q r with
  | zero =>
    have : r = 0 := by simpa using hr
    subst r
    simp [t_zero]
  | succ b ih =>
    have h2 : r % 2 < 2 := Nat.mod_lt _ (by omega)
    have hdiv : r / 2 < 2 ^ b := by
      rw [pow_succ] at hr
      omega
    have he : 2 ^ (b + 1) * q + r = 2 * (2 ^ b * q + r / 2) + r % 2 := by
      rw [pow_succ]
      have := Nat.mod_add_div r 2
      nlinarith
    rw [he, t_bit _ _ h2, ih _ _ hdiv]
    have ht := t_bit (r / 2) (r % 2) h2
    rw [show 2 * (r / 2) + r % 2 = r by omega] at ht
    rw [ht]
    ring

lemma t_abs (n : ℕ) : |t n| = 1 := by simp [t, abs_pow]

def v3 (n : ℕ) : ℤ := 3 * (if n % 3 = 0 then 1 else 0) - 1
def v7 (n : ℕ) : ℤ := 7 * (if n % 7 = 0 then 1 else 0) - 1
def v21 (n : ℕ) : ℤ :=
  7 * (if n % 7 = 0 then 1 else 0) -
  21 * (if n % 21 = 0 then 1 else 0) +
  3 * (if n % 3 = 0 then 1 else 0) - 1

def F (v : ℕ → ℤ) (n : ℕ) : ℤ := ∑ k ∈ Finset.range n, t k * v k
def E (v : ℕ → ℤ) (a r : ℕ) : ℤ := ∑ k ∈ Finset.range r, t k * v (a + k)
def T (n : ℕ) : ℤ := ∑ k ∈ Finset.range n, t k
def D (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n, if 7 ∣ k ∧ ¬ 3 ∣ k then t k else 0

lemma F_succ (v : ℕ → ℤ) (n : ℕ) : F v (n + 1) = F v n + t n * v n := by
  simp [F, Finset.sum_range_succ]

lemma block_sum (v : ℕ → ℤ) (hp : ∀ a k, v (64 * a + k) = v (a + k))
    (q r : ℕ) (hr : r ≤ 64) :
    (∑ k ∈ Finset.range r, t (64 * q + k) * v (64 * q + k)) = t q * E v q r := by
  rw [E, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have ht := t_concat 6 q k (by simpa using (lt_of_lt_of_le (Finset.mem_range.mp hk) hr))
  norm_num at ht
  rw [ht, hp]
  ring

lemma F_block (v : ℕ → ℤ) (c : ℤ)
    (hp : ∀ a k, v (64 * a + k) = v (a + k))
    (hf : ∀ a, E v a 64 = c * v a) (q r : ℕ) (hr : r ≤ 64) :
    F v (64 * q + r) = c * F v q + t q * E v q r := by
  have full : ∀ q, F v (64 * q) = c * F v q := by
    intro q
    induction q with
    | zero => simp [F]
    | succ q ih =>
      rw [show 64 * (q + 1) = 64 * q + 64 by omega]
      rw [F, Finset.sum_range_add]
      rw [block_sum v hp q 64 (by omega), hf]
      change F v (64 * q) + t q * (c * v q) = _
      rw [ih, F_succ]
      ring
  rw [F, Finset.sum_range_add, block_sum v hp q r hr]
  change F v (64 * q) + _ = _
  rw [full]

lemma v3_block (a k : ℕ) : v3 (64 * a + k) = v3 (a + k) := by
  have : (64 * a + k) % 3 = (a + k) % 3 := by omega
  simp only [v3, this]

lemma v7_block (a k : ℕ) : v7 (64 * a + k) = v7 (a + k) := by
  have : (64 * a + k) % 7 = (a + k) % 7 := by omega
  simp only [v7, this]

lemma v21_block (a k : ℕ) : v21 (64 * a + k) = v21 (a + k) := by
  have h3 : (64 * a + k) % 3 = (a + k) % 3 := by omega
  have h7 : (64 * a + k) % 7 = (a + k) % 7 := by omega
  have h21 : (64 * a + k) % 21 = (a + k) % 21 := by omega
  simp only [v21, h3, h7, h21]

lemma v3_mod (a k : ℕ) : v3 (a + k) = v3 (a % 3 + k) := by
  simp [v3, Nat.add_mod]

lemma v7_mod (a k : ℕ) : v7 (a + k) = v7 (a % 7 + k) := by
  simp [v7, Nat.add_mod]

lemma v21_mod (a k : ℕ) : v21 (a + k) = v21 (a % 21 + k) := by
  have h3 : (a + k) % 3 = (a % 21 + k) % 3 := by omega
  have h7 : (a + k) % 7 = (a % 21 + k) % 7 := by omega
  have h21 : (a + k) % 21 = (a % 21 + k) % 21 := by omega
  simp only [v21, h3, h7, h21]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
lemma table3 : ∀ a : Fin 3, E v3 a 64 = 27 * v3 a ∧
    ∀ r : Fin 64, |E v3 a r| ≤ 52 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
lemma table7 : ∀ a : Fin 7, E v7 a 64 = -7 * v7 a ∧
    ∀ r : Fin 64, |E v7 a r| ≤ 50 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
lemma table21 : ∀ a : Fin 21, E v21 a 64 = -v21 a ∧
    ∀ r : Fin 64, |E v21 a r| ≤ 24 := by decide +kernel

lemma E_mod (v : ℕ → ℤ) (d : ℕ)
    (hp : ∀ a k, v (a + k) = v (a % d + k)) (a r : ℕ) :
    E v a r = E v (a % d) r := by
  unfold E
  apply Finset.sum_congr rfl
  intro k hk
  rw [hp]

lemma table3_all (a : ℕ) : E v3 a 64 = 27 * v3 a ∧
    ∀ r < 64, |E v3 a r| ≤ 52 := by
  have h := table3 ⟨a % 3, Nat.mod_lt _ (by omega)⟩
  have hv := v3_mod a 0
  simp only [Nat.add_zero] at hv
  simpa only [E_mod v3 3 v3_mod a, hv] using
    And.intro h.1 (fun r (hr : r < 64) => h.2 ⟨r, hr⟩)

lemma table7_all (a : ℕ) : E v7 a 64 = -7 * v7 a ∧
    ∀ r < 64, |E v7 a r| ≤ 50 := by
  have h := table7 ⟨a % 7, Nat.mod_lt _ (by omega)⟩
  have hv := v7_mod a 0
  simp only [Nat.add_zero] at hv
  simpa only [E_mod v7 7 v7_mod a, hv] using
    And.intro h.1 (fun r (hr : r < 64) => h.2 ⟨r, hr⟩)

lemma table21_all (a : ℕ) : E v21 a 64 = -v21 a ∧
    ∀ r < 64, |E v21 a r| ≤ 24 := by
  have h := table21 ⟨a % 21, Nat.mod_lt _ (by omega)⟩
  have hv := v21_mod a 0
  simp only [Nat.add_zero] at hv
  simpa only [E_mod v21 21 v21_mod a, hv] using
    And.intro h.1 (fun r (hr : r < 64) => h.2 ⟨r, hr⟩)

lemma F3_bound (q r : ℕ) (hr : r < 64) :
    27 * F v3 q - 52 ≤ F v3 (64 * q + r) := by
  rw [F_block v3 27 v3_block (fun a => (table3_all a).1) q r (by omega)]
  have h := (table3_all q).2 r hr
  have ha : |t q * E v3 q r| ≤ 52 := by simpa [abs_mul, t_abs] using h
  have := (abs_le.mp ha).1
  omega

lemma F7_bound (q r : ℕ) (hr : r < 64) :
    |F v7 (64 * q + r)| ≤ 7 * |F v7 q| + 50 := by
  rw [F_block v7 (-7) v7_block (fun a => (table7_all a).1) q r (by omega)]
  have ha := abs_add_le (-7 * F v7 q) (t q * E v7 q r)
  have hb := (table7_all q).2 r hr
  simp only [abs_mul, t_abs, one_mul] at ha
  norm_num at ha ⊢
  omega

lemma F21_bound (q r : ℕ) (hr : r < 64) :
    |F v21 (64 * q + r)| ≤ |F v21 q| + 24 := by
  have hf : ∀ a, E v21 a 64 = -1 * v21 a := by
    intro a
    simpa using (table21_all a).1
  rw [F_block v21 (-1) v21_block hf q r (by omega)]
  have ha := abs_add_le (-1 * F v21 q) (t q * E v21 q r)
  have hb := (table21_all q).2 r hr
  simp only [abs_mul, t_abs, one_mul] at ha
  norm_num at ha ⊢
  omega

lemma T_even (q : ℕ) : T (2 * q) = 0 := by
  induction q with
  | zero => simp [T]
  | succ q ih =>
    rw [show 2 * (q + 1) = 2 * q + 2 by omega, T, Finset.sum_range_add]
    change T (2 * q) + _ = 0
    rw [ih]
    have h0 := t_bit q 0 (by omega)
    have h1 := t_bit q 1 (by omega)
    simp only [Nat.add_zero, pow_zero, mul_one, pow_one, mul_neg, mul_one] at h0 h1
    simp [Finset.sum_range_succ, h0, h1]

lemma T_abs (n : ℕ) : |T n| ≤ 1 := by
  have hmod : n % 2 < 2 := Nat.mod_lt _ (by omega)
  have hn := Nat.mod_add_div n 2
  rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h | h
  · have he : n = 2 * (n / 2) := by omega
    rw [he, T_even]
    norm_num
  · have he : n = 2 * (n / 2) + 1 := by omega
    rw [he, T, Finset.sum_range_succ]
    change |T (2 * (n / 2)) + t (2 * (n / 2))| ≤ 1
    have ht := t_bit (n / 2) 0 (by omega)
    simp only [Nat.add_zero, pow_zero, mul_one] at ht
    rw [T_even, zero_add, ht, t_abs]

lemma D_identity (n : ℕ) :
    21 * D n = -F v3 n + 2 * F v7 n + F v21 n + 2 * T n := by
  simp only [D, F, T, Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have h21 : k % 21 = 0 ↔ k % 3 = 0 ∧ k % 7 = 0 := by omega
  by_cases h3 : k % 3 = 0 <;> by_cases h7 : k % 7 = 0 <;>
    simp [v3, v7, v21, Nat.dvd_iff_mod_eq_zero, h21, h3, h7] <;> ring

def good (a b c : ℤ) : Prop := 3 ≤ a ∧ 179 ≤ 27 * a - 14 * |b| - |c|

instance (a b c : ℤ) : Decidable (good a b c) := inferInstanceAs (Decidable (_ ∧ _))

def check : ℕ → ℕ → ℤ → ℤ → ℤ → ℤ → Bool
  | 0, _, _, _, _, _ => true
  | fuel + 1, n, a, b, c, d =>
    decide (8 ≤ n → good a b c ∧ d < 0) &&
      check fuel (n + 1) (a + t n * v3 n) (b + t n * v7 n)
        (c + t n * v21 n) (d + if 7 ∣ n ∧ ¬ 3 ∣ n then t n else 0)

lemma check_sound (fuel n : ℕ)
    (h : check fuel n (F v3 n) (F v7 n) (F v21 n) (D n) = true) :
    ∀ k, n ≤ k → k < n + fuel → 8 ≤ k →
      good (F v3 k) (F v7 k) (F v21 k) ∧ D k < 0 := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    have hd : D (n + 1) = D n + if 7 ∣ n ∧ ¬ 3 ∣ n then t n else 0 := by
      simp [D, Finset.sum_range_succ]
    have ht : check fuel (n + 1) (F v3 (n + 1)) (F v7 (n + 1))
        (F v21 (n + 1)) (D (n + 1)) = true := by
      simpa only [F_succ, hd] using h.2
    intro k hk hkf hk8
    by_cases he : k = n
    · subst k
      exact h.1 hk8
    · exact ih (n + 1) ht k (by omega) (by omega) hk8

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
lemma finite_check : check 512 0 0 0 0 0 = true := by decide +kernel

lemma finite_bounds (n : ℕ) (h8 : 8 ≤ n) (h512 : n < 512) :
    good (F v3 n) (F v7 n) (F v21 n) ∧ D n < 0 := by
  have h : check 512 0 (F v3 0) (F v7 0) (F v21 0) (D 0) = true := by
    simpa [F, D] using finite_check
  exact check_sound 512 0 h n (by omega) (by omega) h8

lemma cone_step (q r : ℕ) (hr : r < 64)
    (hq : good (F v3 q) (F v7 q) (F v21 q)) :
    8 ≤ F v3 (64 * q + r) ∧
      3 ≤ F v3 (64 * q + r) - 2 * |F v7 (64 * q + r)| - |F v21 (64 * q + r)| := by
  have h3 := F3_bound q r hr
  have h7 := F7_bound q r hr
  have h21 := F21_bound q r hr
  rcases hq with ⟨ha, hb⟩
  constructor <;> omega

lemma good_all (n : ℕ) (hn : 8 ≤ n) : good (F v3 n) (F v7 n) (F v21 n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < 512
    · exact (finite_bounds n hn hsmall).1
    · have hq : 8 ≤ n / 64 := by omega
      have hlt : n / 64 < n := Nat.div_lt_self (by omega) (by omega)
      have hmod : n % 64 < 64 := Nat.mod_lt _ (by omega)
      have he : 64 * (n / 64) + n % 64 = n := by omega
      have hc := cone_step (n / 64) (n % 64) hmod (ih _ hlt hq)
      rw [he] at hc
      have habs := abs_nonneg (F v21 n)
      unfold good
      constructor <;> omega

lemma D_negative (n : ℕ) (hn : 8 ≤ n) : D n < 0 := by
  by_cases hsmall : n < 512
  · exact (finite_bounds n hn hsmall).2
  · have hq : 8 ≤ n / 64 := by omega
    have hmod : n % 64 < 64 := Nat.mod_lt _ (by omega)
    have he : 64 * (n / 64) + n % 64 = n := by omega
    have hc := cone_step (n / 64) (n % 64) hmod (good_all _ hq)
    rw [he] at hc
    have hi := D_identity n
    have ht := (abs_le.mp (T_abs n)).2
    have h7 := le_abs_self (F v7 n)
    have h21 := le_abs_self (F v21 n)
    omega

lemma eligible_range (X : ℕ) :
    eligible X = (Finset.range (X + 1)).filter (fun k => 7 ∣ k ∧ ¬ 3 ∣ k) := by
  ext k
  simp only [eligible, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, hX⟩, hp⟩
    exact ⟨by omega, hp⟩
  · rintro ⟨hX, hp⟩
    have hk : k ≠ 0 := by
      intro he
      subst k
      exact hp.2 (dvd_zero 3)
    exact ⟨⟨by omega, by omega⟩, hp⟩

lemma D_counts (X : ℕ) : D (X + 1) =
    (((eligible X).filter (fun k => Even (binaryWeight k))).card : ℤ) -
    (((eligible X).filter (fun k => Odd (binaryWeight k))).card : ℤ) := by
  have he : (∑ k ∈ eligible X, if Even (binaryWeight k) then (1 : ℤ) else 0) =
      (((eligible X).filter (fun k => Even (binaryWeight k))).card : ℤ) := by
    rw [← Finset.sum_filter]
    simp
  have ho : (∑ k ∈ eligible X, if Odd (binaryWeight k) then (1 : ℤ) else 0) =
      (((eligible X).filter (fun k => Odd (binaryWeight k))).card : ℤ) := by
    rw [← Finset.sum_filter]
    simp
  have hd : D (X + 1) = ∑ k ∈ eligible X, t k := by
    rw [eligible_range, Finset.sum_filter]
    rfl
  rw [hd, ← he, ← ho, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rcases Nat.even_or_odd (binaryWeight k) with h | h
  · have hn : ¬ Odd (binaryWeight k) := Nat.not_odd_iff_even.mpr h
    simp [t, h, hn, h.neg_one_pow]
  · have hn : ¬ Even (binaryWeight k) := Nat.not_even_iff_odd.mpr h
    simp [t, h, hn, h.neg_one_pow]

end OMA.A229826Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a229826.main := by
  intro X hX
  have h := OMA.A229826Proof.D_negative (X + 1) (by omega)
  rw [OMA.A229826Proof.D_counts] at h
  omega
