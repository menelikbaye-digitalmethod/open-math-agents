import OMAStatements.S_oeis_a072939
import Mathlib

/-!
Proof of the four conjectures of OEIS A072939.

* Dynamics. Write `n - 1 = 2^v * m` with `m` odd. While the difference of a consecutive pair is
  divisible by 4 the rule averages twice: `(x, x + 4e) -> (x + 2e, x + 3e)`. After this phase the
  difference is `m` (v even) or `2m` (v odd). If `v` is odd one more average gives a pair
  `(y + m, y)`, which grows forever: `(y + m, y) -> (y + 2m, y + m)`. If `v` is even the pair is
  `(1 + t m, 1 + (t + 1) m)`; the step `(z + m, z + 2m) -> (z, z + m)` brings it to `(1, 1 + m)`,
  then to `(m - 1, m)`, down to `(1, 2)`, and the sequence ends `0, 1, 1, 1, ...`.
  So the terms are the `n ≥ 2` with `padicValNat 2 (n - 1)` odd, i.e. `A036554 + 1`.
* Words. Both `τ` and `σ²` send a letter to a block of 4 whose first letter is the letter itself
  and whose other letters are fixed (`τ`: `_010`, `σ²`: `_101`), so position `p` (0-indexed) of
  the word is decided by the 2-adic valuation of `p`, giving the same positions.
* Limit. With `C(N)` the number of `m < N` with odd valuation, `C(2M) + C(M) + 1 = M`, so
  `|3 C(N) - N| ≤ 5 log₂ N + 1`, which gives `a(n) / n → 3`.
-/

namespace OMA.A072939Proof

open OMA.S_oeis_a072939

theorem c_zero (n : ℕ) : c n 0 = 1 := by simp [c]

theorem c_one (n : ℕ) : c n 1 = n := by simp [c]

theorem c_ss (n k : ℕ) : c n (k + 2) =
    if c n k % 2 = c n (k + 1) % 2 then (c n (k + 1) + c n k) / 2
    else Int.natAbs ((c n (k + 1) : ℤ) - 2 * (c n k : ℤ)) := by
  rw [c]

/-- The pair of consecutive terms at index `k` is `(x, y)`. -/
def P (n k x y : ℕ) : Prop := c n k = x ∧ c n (k + 1) = y

theorem halve {n k x e : ℕ} (h : P n k x (x + 4 * e)) : P n (k + 2) (x + 2 * e) (x + 3 * e) := by
  obtain ⟨h1, h2⟩ := h
  have h3 : c n (k + 2) = x + 2 * e := by
    rw [c_ss, h1, h2, if_pos (by omega)]; omega
  refine ⟨h3, ?_⟩
  rw [show k + 2 + 1 = (k + 1) + 2 by ring, c_ss, h2, show k + 1 + 1 = k + 2 by ring, h3,
    if_pos (by omega)]
  omega

/-- `g j = (4^j - 1) / 3`. -/
def g : ℕ → ℕ
  | 0 => 0
  | j + 1 => 4 * g j + 1

theorem halve_iter {n : ℕ} : ∀ (j k x e : ℕ), P n k x (x + 4 ^ j * e) →
    P n (k + 2 * j) (x + 2 * e * g j) (x + 2 * e * g j + e) := by
  intro j
  induction j with
  | zero => intro k x e h; simpa [g] using h
  | succ j ih =>
    intro k x e h
    have h' : P n k x (x + 4 ^ j * (4 * e)) := by
      rw [show 4 ^ j * (4 * e) = 4 ^ (j + 1) * e by ring]; exact h
    have h2 := halve (ih k x (4 * e) h')
    have e1 : k + 2 * j + 2 = k + 2 * (j + 1) := by ring
    have e2 : x + 2 * (4 * e) * g j + 2 * e = x + 2 * e * g (j + 1) := by simp [g]; ring
    have e3 : x + 2 * (4 * e) * g j + 3 * e = x + 2 * e * g (j + 1) + e := by simp [g]; ring
    rw [e1, e2, e3] at h2
    exact h2

theorem shift {n k z m : ℕ} (hm : m % 2 = 1) (h : P n k (z + m) (z + 2 * m)) :
    P n (k + 2) z (z + m) := by
  obtain ⟨h1, h2⟩ := h
  have h3 : c n (k + 2) = z := by
    rw [c_ss, h1, h2, if_neg (by omega)]
    have : ((z + 2 * m : ℕ) : ℤ) - 2 * ((z + m : ℕ) : ℤ) = -(z : ℤ) := by push_cast; ring
    rw [this, Int.natAbs_neg, Int.natAbs_natCast]
  refine ⟨h3, ?_⟩
  rw [show k + 2 + 1 = (k + 1) + 2 by ring, c_ss, h2, show k + 1 + 1 = k + 2 by ring, h3,
    if_pos (by omega)]
  omega

theorem shift_iter {n z m : ℕ} (hm : m % 2 = 1) : ∀ (t k : ℕ),
    P n k (z + t * m) (z + (t + 1) * m) → P n (k + 2 * t) z (z + m) := by
  intro t
  induction t with
  | zero => intro k h; simpa using h
  | succ t ih =>
    intro k h
    have h1 : P n k ((z + t * m) + m) ((z + t * m) + 2 * m) := by
      have e1 : (z + t * m) + m = z + (t + 1) * m := by ring
      have e2 : (z + t * m) + 2 * m = z + (t + 1 + 1) * m := by ring
      rw [e1, e2]; exact h
    have h2 := ih (k + 2) (by simpa [add_mul, add_assoc] using shift hm h1)
    rw [show k + 2 + 2 * t = k + 2 * (t + 1) by ring] at h2
    exact h2

theorem grow {n k y m : ℕ} (hm : m % 2 = 1) (h : P n k (y + m) y) :
    P n (k + 2) (y + 2 * m) (y + m) := by
  obtain ⟨h1, h2⟩ := h
  have h3 : c n (k + 2) = y + 2 * m := by
    rw [c_ss, h1, h2, if_neg (by omega)]
    have : ((y : ℕ) : ℤ) - 2 * ((y + m : ℕ) : ℤ) = -((y + 2 * m : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.natAbs_neg, Int.natAbs_natCast]
  refine ⟨h3, ?_⟩
  rw [show k + 2 + 1 = (k + 1) + 2 by ring, c_ss, h2, show k + 1 + 1 = k + 2 by ring, h3,
    if_pos (by omega)]
  omega

theorem grow_iter {n k y m : ℕ} (hm : m % 2 = 1) (h : P n k (y + m) y) :
    ∀ i, P n (k + 2 * i) (y + m + i * m) (y + i * m) := by
  intro i
  induction i with
  | zero => simpa using h
  | succ i ih =>
    have h1 : P n (k + 2 * i) ((y + i * m) + m) (y + i * m) := by
      rw [show (y + i * m) + m = y + m + i * m by ring]; exact ih
    have h2 := grow hm h1
    rw [show k + 2 * i + 2 = k + 2 * (i + 1) by ring,
      show y + i * m + 2 * m = y + m + (i + 1) * m by ring,
      show y + i * m + m = y + (i + 1) * m by ring] at h2
    exact h2

theorem tendsto_of_grow {n k y m : ℕ} (hm : m % 2 = 1) (h : P n k (y + m) y) :
    Filter.Tendsto (c n) Filter.atTop Filter.atTop := by
  have hg := grow_iter hm h
  have hm1 : 1 ≤ m := by omega
  rw [Filter.tendsto_atTop_atTop]
  intro B
  refine ⟨k + 2 * B, fun idx hidx => ?_⟩
  obtain ⟨i, r, hr, rfl⟩ : ∃ i r, r < 2 ∧ idx = k + 2 * i + r :=
    ⟨(idx - k) / 2, (idx - k) % 2, Nat.mod_lt _ (by norm_num), by omega⟩
  have hiB : B ≤ i := by omega
  have hi : i ≤ i * m := Nat.le_mul_of_pos_right i hm1
  interval_cases r
  · rw [Nat.add_zero, (hg i).1]; omega
  · rw [(hg i).2]; omega

theorem const {n k : ℕ} (h : P n k 1 1) : ∀ i, P n (k + i) 1 1 := by
  intro i
  induction i with
  | zero => simpa using h
  | succ i ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨by rw [← Nat.add_assoc]; exact h2, ?_⟩
    rw [show k + (i + 1) + 1 = (k + i) + 2 by ring, c_ss, h1, h2]
    simp

theorem not_tendsto_of_const {n k : ℕ} (h : P n k 1 1) :
    ¬ Filter.Tendsto (c n) Filter.atTop Filter.atTop := by
  intro ht
  rw [Filter.tendsto_atTop_atTop] at ht
  obtain ⟨N, hN⟩ := ht 2
  have := hN (N + k) (by omega)
  rw [show N + k = k + N by ring, (const h N).1] at this
  omega

theorem final12 {n k : ℕ} (h : P n k 1 2) : P n (k + 3) 1 1 := by
  obtain ⟨h1, h2⟩ := h
  have h3 : c n (k + 2) = 0 := by rw [c_ss, h1, h2]; simp
  have h4 : c n (k + 3) = 1 := by
    rw [show k + 3 = (k + 1) + 2 by ring, c_ss, h2, show k + 1 + 1 = k + 2 by ring, h3]
    simp
  have h5 : c n (k + 4) = 1 := by
    rw [show k + 4 = (k + 2) + 2 by ring, c_ss, h3, show k + 2 + 1 = k + 3 by ring, h4]
    simp
  exact ⟨h4, h5⟩

theorem final1m {n k m : ℕ} (hm : m % 2 = 1) (h : P n k 1 (1 + m)) :
    ∃ K, P n K 1 1 := by
  rcases Nat.lt_or_ge m 3 with hm3 | hm3
  · have : m = 1 := by omega
    subst this
    exact ⟨k + 3, final12 h⟩
  · obtain ⟨h1, h2⟩ := h
    have h3 : c n (k + 2) = m - 1 := by
      rw [c_ss, h1, h2, if_neg (by omega)]
      have : ((1 + m : ℕ) : ℤ) - 2 * ((1 : ℕ) : ℤ) = ((m - 1 : ℕ) : ℤ) := by push_cast [show 1 ≤ m by omega]; ring
      rw [this, Int.natAbs_natCast]
    have h4 : c n (k + 3) = m := by
      rw [show k + 3 = (k + 1) + 2 by ring, c_ss, h2, show k + 1 + 1 = k + 2 by ring, h3,
        if_pos (by omega)]
      omega
    have hP : P n (k + 2) (1 + (m - 2) * 1) (1 + (m - 2 + 1) * 1) := by
      refine ⟨by rw [h3]; omega, by rw [show k + 2 + 1 = k + 3 by ring, h4]; omega⟩
    have := shift_iter (n := n) (z := 1) (m := 1) (by norm_num) (m - 2) (k + 2) hP
    exact ⟨_, final12 this⟩

theorem padic_two_pow_mul {v m : ℕ} (hm : Odd m) : padicValNat 2 (2 ^ v * m) = v := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  rw [padicValNat.mul (by positivity) hm0, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by rwa [← even_iff_two_dvd, Nat.not_even_iff_odd])]
  simp

/-- The dynamics: `c n → ∞` exactly when `n - 1` is positive with odd 2-adic valuation. -/
theorem tendsto_iff {n : ℕ} (hn : 1 ≤ n) :
    Filter.Tendsto (c n) Filter.atTop Filter.atTop ↔ 0 < n - 1 ∧ Odd (padicValNat 2 (n - 1)) := by
  have h0 : P n 0 1 n := ⟨c_zero n, c_one n⟩
  rcases Nat.eq_or_lt_of_le hn with h1 | h1
  · subst h1
    simp only [Nat.sub_self, lt_irrefl, false_and, iff_false]
    exact not_tendsto_of_const h0
  · obtain ⟨v, m, hm, hD⟩ := Nat.exists_eq_two_pow_mul_odd (n := n - 1) (by omega)
    have hm2 : m % 2 = 1 := Nat.odd_iff.mp hm
    rw [hD, padic_two_pow_mul hm]
    rcases Nat.even_or_odd' v with ⟨j, rfl | rfl⟩
    · -- bounded case
      have hnot : ¬ Odd (2 * j) := by simp [Nat.odd_iff]
      simp only [hnot, and_false, iff_false]
      have hstart : P n 0 1 (1 + 4 ^ j * m) := by
        have : n = 1 + 4 ^ j * m := by rw [pow_mul] at hD; norm_num at hD; omega
        rw [← this]; exact h0
      have h1 := halve_iter j 0 1 m hstart
      have h2 : P n (0 + 2 * j) (1 + (2 * g j) * m) (1 + (2 * g j + 1) * m) := by
        have e1 : 1 + 2 * m * g j = 1 + (2 * g j) * m := by ring
        have e2 : 1 + 2 * m * g j + m = 1 + (2 * g j + 1) * m := by ring
        rw [← e1, ← e2]; exact h1
      have h3 := shift_iter hm2 (2 * g j) _ h2
      obtain ⟨K, hK⟩ := final1m hm2 h3
      exact not_tendsto_of_const hK
    · -- growth case
      have hodd : Odd (2 * j + 1) := ⟨j, rfl⟩
      have hpos : 0 < 2 ^ (2 * j + 1) * m := by have := hm.pos; positivity
      refine iff_of_true ?_ ⟨hpos, hodd⟩
      have hstart : P n 0 1 (1 + 4 ^ j * (2 * m)) := by
        have : n = 1 + 4 ^ j * (2 * m) := by
          rw [pow_succ, pow_mul] at hD; norm_num at hD; rw [← mul_assoc]; omega
        rw [← this]; exact h0
      have h1 := halve_iter j 0 1 (2 * m) hstart
      set x := 1 + 2 * (2 * m) * g j
      obtain ⟨h1a, h1b⟩ := h1
      have h2 : c n (0 + 2 * j + 2) = x + m := by
        rw [c_ss, h1a, show 0 + 2 * j + 1 = 0 + 2 * j + 1 from rfl, h1b, if_pos (by omega)]
        omega
      have hP : P n (0 + 2 * j + 1) ((x + m) + m) (x + m) := by
        refine ⟨by rw [h1b]; ring, by rw [show 0 + 2 * j + 1 + 1 = 0 + 2 * j + 2 by ring, h2]⟩
      exact tendsto_of_grow hm2 hP


/-- Positive with odd 2-adic valuation (the A036554 property, decidable form). -/
def T (m : ℕ) : Prop := 0 < m ∧ padicValNat 2 m % 2 = 1

instance : DecidablePred T := fun m => by unfold T; infer_instance

theorem length_flatMap4 (f : ℕ → List ℕ) (hf : ∀ x, (f x).length = 4) :
    ∀ l : List ℕ, (l.flatMap f).length = 4 * l.length := by
  intro l
  induction l with
  | nil => simp
  | cons x l ih => rw [List.flatMap_cons, List.length_append, ih, hf]; simp; ring

theorem getD_flatMap4 (f : ℕ → List ℕ) (hf : ∀ x, (f x).length = 4) :
    ∀ (l : List ℕ) (q r : ℕ), r < 4 → q < l.length →
      (l.flatMap f).getD (4 * q + r) 0 = (f (l.getD q 0)).getD r 0 := by
  intro l
  induction l with
  | nil => intro q r _ hq; simp at hq
  | cons x l ih =>
    intro q r hr hq
    rw [List.flatMap_cons]
    cases q with
    | zero =>
      rw [List.getD_append _ _ _ _ (by rw [hf]; omega)]
      simp
    | succ q =>
      rw [List.getD_append_right _ _ _ _ (by rw [hf]; omega), hf,
        show 4 * (q + 1) + r - 4 = 4 * q + r by omega, ih q r hr (by simp at hq; omega)]
      simp

theorem T_four_mul {q : ℕ} (hq : 0 < q) : T (4 * q) ↔ T q := by
  unfold T
  rw [padicValNat.mul (by norm_num) (by omega), show (4 : ℕ) = 2 ^ 2 by norm_num,
    padicValNat.prime_pow]
  omega

theorem not_T_odd {p : ℕ} (hp : p % 2 = 1) : ¬ T p := by
  unfold T
  rw [padicValNat.eq_zero_of_not_dvd (by omega)]
  omega

theorem T_four_mul_add_two (q : ℕ) : T (4 * q + 2) := by
  unfold T
  rw [show 4 * q + 2 = 2 ^ 1 * (2 * q + 1) by ring, padic_two_pow_mul ⟨q, rfl⟩]
  omega

theorem tau_length (x : ℕ) : (tau x).length = 4 := by unfold tau; split_ifs <;> rfl

theorem tauWord_length : ∀ k, (tauWord k).length = 4 ^ k
  | 0 => rfl
  | k + 1 => by rw [tauWord, length_flatMap4 _ tau_length, tauWord_length k, pow_succ]; ring

theorem tauWord_getD : ∀ k p, p < 4 ^ k → (tauWord k).getD p 0 = if T p then 1 else 0 := by
  intro k
  induction k with
  | zero =>
    intro p hp
    have : p = 0 := by simpa using hp
    subst this; simp [tauWord, T]
  | succ k ih =>
    intro p hp
    have hq : p / 4 < 4 ^ k := by rw [pow_succ] at hp; omega
    have hpq : p = 4 * (p / 4) + p % 4 := by omega
    rw [tauWord, hpq, getD_flatMap4 _ tau_length _ _ _ (Nat.mod_lt _ (by norm_num))
      (by rw [tauWord_length]; exact hq), ih _ hq]
    have hr : p % 4 < 4 := Nat.mod_lt _ (by norm_num)
    rcases (show p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 by omega) with h | h | h | h
    · rw [h, Nat.add_zero]
      rcases Nat.eq_zero_or_pos (p / 4) with h0 | h0
      · rw [h0]; simp [tau, T]
      · by_cases hT : T (p / 4)
        · rw [if_pos hT, if_pos ((T_four_mul h0).2 hT)]; simp [tau]
        · rw [if_neg hT, if_neg (fun h' => hT ((T_four_mul h0).1 h'))]; simp [tau]
    · rw [h, if_neg (not_T_odd (p := 4 * (p / 4) + 1) (by omega))]
      by_cases hT : T (p / 4) <;> simp [hT, tau]
    · rw [h, if_pos (T_four_mul_add_two (p / 4))]
      by_cases hT : T (p / 4) <;> simp [hT, tau]
    · rw [h, if_neg (not_T_odd (p := 4 * (p / 4) + 3) (by omega))]
      by_cases hT : T (p / 4) <;> simp [hT, tau]

/-- `σ²`. -/
def sigma2 (x : ℕ) : List ℕ := (sigma x).flatMap sigma

theorem sigma2_length (x : ℕ) : (sigma2 x).length = 4 := by
  unfold sigma2 sigma; split_ifs <;> rfl

theorem sigmaWord_two_mul_succ (k : ℕ) :
    sigmaWord (2 * (k + 1)) = (sigmaWord (2 * k)).flatMap sigma2 := by
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, sigmaWord, sigmaWord, List.flatMap_assoc]
  rfl

theorem sigmaWord_length : ∀ k, (sigmaWord (2 * k)).length = 4 ^ k
  | 0 => rfl
  | k + 1 => by
    rw [sigmaWord_two_mul_succ, length_flatMap4 _ sigma2_length, sigmaWord_length k, pow_succ]
    ring

theorem sigmaWord_getD : ∀ k p, p < 4 ^ k →
    (sigmaWord (2 * k)).getD p 0 = if T p then 0 else 1 := by
  intro k
  induction k with
  | zero =>
    intro p hp
    have : p = 0 := by simpa using hp
    subst this; simp [sigmaWord, T]
  | succ k ih =>
    intro p hp
    have hq : p / 4 < 4 ^ k := by rw [pow_succ] at hp; omega
    have hpq : p = 4 * (p / 4) + p % 4 := by omega
    rw [sigmaWord_two_mul_succ, hpq, getD_flatMap4 _ sigma2_length _ _ _
      (Nat.mod_lt _ (by norm_num)) (by rw [sigmaWord_length]; exact hq), ih _ hq]
    rcases (show p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 by omega) with h | h | h | h
    · rw [h, Nat.add_zero]
      rcases Nat.eq_zero_or_pos (p / 4) with h0 | h0
      · rw [h0]; simp [sigma2, sigma, T]
      · by_cases hT : T (p / 4)
        · rw [if_pos hT, if_pos ((T_four_mul h0).2 hT)]; simp [sigma2, sigma]
        · rw [if_neg hT, if_neg (fun h' => hT ((T_four_mul h0).1 h'))]; simp [sigma2, sigma]
    · rw [h, if_neg (not_T_odd (p := 4 * (p / 4) + 1) (by omega))]
      by_cases hT : T (p / 4) <;> simp [hT, sigma2, sigma]
    · rw [h, if_pos (T_four_mul_add_two (p / 4))]
      by_cases hT : T (p / 4) <;> simp [hT, sigma2, sigma]
    · rw [h, if_neg (not_T_odd (p := 4 * (p / 4) + 3) (by omega))]
      by_cases hT : T (p / 4) <;> simp [hT, sigma2, sigma]

/-- The common predicate: `p ≥ 1` and `T (p - 1)`. -/
def Q (p : ℕ) : Prop := 1 ≤ p ∧ T (p - 1)

theorem lt_four_pow (p : ℕ) : p - 1 < 4 ^ p :=
  lt_of_le_of_lt (Nat.sub_le p 1) (Nat.lt_pow_self (by norm_num))

theorem inA_eq : inA = Q := by
  funext n
  apply propext
  unfold inA Q T
  constructor
  · rintro ⟨hn, ht⟩
    have := (tendsto_iff hn).1 ht
    exact ⟨hn, this.1, Nat.odd_iff.mp this.2⟩
  · rintro ⟨hn, h1, h2⟩
    exact ⟨hn, (tendsto_iff hn).2 ⟨h1, Nat.odd_iff.mpr h2⟩⟩

theorem A285384_eq : (fun p => 1 ≤ p ∧ A285384 p = 0) = Q := by
  funext p
  apply propext
  unfold A285384 Q
  constructor
  · rintro ⟨hp, h⟩
    rw [sigmaWord_getD p (p - 1) (lt_four_pow p)] at h
    refine ⟨hp, ?_⟩
    by_contra hT; rw [if_neg hT] at h; exact one_ne_zero h
  · rintro ⟨hp, h⟩
    exact ⟨hp, by rw [sigmaWord_getD p (p - 1) (lt_four_pow p), if_pos h]⟩

theorem A328979_eq : (fun p => 1 ≤ p ∧ A328979 p = 1) = Q := by
  funext p
  apply propext
  unfold A328979 Q
  constructor
  · rintro ⟨hp, h⟩
    rw [tauWord_getD p (p - 1) (lt_four_pow p)] at h
    refine ⟨hp, ?_⟩
    by_contra hT; rw [if_neg hT] at h; exact zero_ne_one h
  · rintro ⟨hp, h⟩
    exact ⟨hp, by rw [tauWord_getD p (p - 1) (lt_four_pow p), if_pos h]⟩

theorem T_infinite : (Set.ofPred T).Infinite :=
  Set.infinite_of_forall_exists_gt fun a => ⟨4 * a + 2, T_four_mul_add_two a, by omega⟩

theorem Q_infinite : (Set.ofPred Q).Infinite :=
  Set.infinite_of_forall_exists_gt fun a => ⟨4 * a + 3,
    ⟨by omega, by rw [show 4 * a + 3 - 1 = 4 * a + 2 by omega]; exact T_four_mul_add_two a⟩,
    by omega⟩

theorem nth_Q (i : ℕ) : Nat.nth Q i = Nat.nth T i + 1 := by
  have hQ0 : ¬ Q 0 := by unfold Q; omega
  have hne : Nat.nth Q i ≠ 0 := by
    intro h
    have := Nat.nth_mem_of_infinite Q_infinite i
    rw [h] at this
    exact hQ0 this
  have hfun : (fun j => Q (j + 1)) = T := by
    funext j; apply propext; unfold Q; simp
  have := Nat.nth_add_one hQ0 hne
  rw [hfun] at this
  exact this.symm

theorem A036554_eq : (fun m => 0 < m ∧ Odd (padicValNat 2 m)) = T := by
  funext m; apply propext; unfold T; rw [Nat.odd_iff]

theorem T_two_mul {M : ℕ} (hM : 0 < M) : T (2 * M) ↔ ¬ T M := by
  unfold T
  rw [padicValNat.mul (by norm_num) (by omega), padicValNat_self]
  omega

theorem count_rec : ∀ M, 1 ≤ M → Nat.count T (2 * M) + Nat.count T M + 1 = M := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => simp [Nat.count_succ, T]
  | succ M hM ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, Nat.count_succ, Nat.count_succ, Nat.count_succ,
      if_neg (not_T_odd (p := 2 * M + 1) (by omega))]
    by_cases hT : T M
    · rw [if_pos hT, if_neg (fun h => (T_two_mul (by omega)).1 h hT)]; omega
    · rw [if_neg hT, if_pos ((T_two_mul (by omega)).2 hT)]; omega

theorem E_bound : ∀ N, 1 ≤ N →
    |3 * (Nat.count T N : ℤ) - N| ≤ 5 * (Nat.log 2 N : ℤ) + 1 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    rcases Nat.eq_or_lt_of_le hN with h1 | h1
    · subst h1; rw [Nat.count_succ, Nat.count_zero]; simp [T]
    · have hM : 1 ≤ N / 2 := by omega
      have hlog : Nat.log 2 N = Nat.log 2 (N / 2) + 1 := Nat.log_of_one_lt_of_le (by norm_num) h1
      have ihM := ih (N / 2) (by omega) hM
      have hrec := count_rec (N / 2) hM
      rw [abs_le] at ihM ⊢
      rcases Nat.even_or_odd' N with ⟨M, hNM | hNM⟩
      · have hMeq : N / 2 = M := by omega
        rw [hMeq] at ihM hrec hlog
        rw [hlog, hNM]
        push_cast
        constructor <;> omega
      · have hMeq : N / 2 = M := by omega
        rw [hMeq] at ihM hrec hlog
        rw [hlog, hNM, Nat.count_succ]
        have hb : (if T (2 * M) then 1 else 0) ≤ 1 := by split_ifs <;> omega
        generalize (if T (2 * M) then 1 else 0) = b at hb ⊢
        push_cast
        constructor <;> omega

theorem count_ge : ∀ i, i + 1 ≤ Nat.count T (4 * i + 3) := by
  intro i
  induction i with
  | zero => simp [Nat.count_succ, T]
  | succ i ih =>
    have hmono : Nat.count T (4 * i + 3) ≤ Nat.count T (4 * (i + 1) + 2) :=
      Nat.count_monotone T (by omega)
    rw [show 4 * (i + 1) + 3 = 4 * (i + 1) + 2 + 1 by ring, Nat.count_succ,
      if_pos (T_four_mul_add_two (i + 1))]
    omega

theorem nth_T_lt (i : ℕ) : Nat.nth T i < 4 * i + 3 :=
  Nat.nth_lt_of_lt_count (by have := count_ge i; omega)

theorem natLog_le_real (n : ℕ) (hn : n ≠ 0) :
    (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := by
  rw [le_div_iff₀ (Real.log_pos (by norm_num))]
  have h := Nat.pow_log_le_self 2 hn
  have h' : ((2 : ℝ) ^ Nat.log 2 n) ≤ n := by exact_mod_cast h
  have := Real.log_le_log (by positivity) h'
  rwa [Real.log_pow] at this

theorem key_bound (k : ℕ) (hk : 1 ≤ k) :
    |(Nat.nth T (k - 1) + 1 : ℝ) / k - 3| ≤ (5 * (Real.log (4 * k) / Real.log 2) + 3) / k := by
  set x := Nat.nth T (k - 1) with hx
  have hxT : T x := Nat.nth_mem_of_infinite T_infinite (k - 1)
  have hx1 : 1 ≤ x := hxT.1
  have hcount : Nat.count T x = k - 1 := Nat.count_nth_of_infinite T_infinite (k - 1)
  have hE := E_bound x hx1
  rw [hcount] at hE
  have hxlt : x < 4 * k := by have := nth_T_lt (k - 1); omega
  have hlogmono : Nat.log 2 x ≤ Nat.log 2 (4 * k) := Nat.log_mono_right hxlt.le
  have hreal := natLog_le_real (4 * k) (by omega)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  rw [abs_le] at hE
  have hE1 : ((3 * (k - 1 : ℕ) : ℤ) : ℝ) - (x : ℝ) ≤ 5 * (Nat.log 2 x : ℝ) + 1 := by
    exact_mod_cast hE.2
  have hE2 : -(5 * (Nat.log 2 x : ℝ) + 1) ≤ ((3 * (k - 1 : ℕ) : ℤ) : ℝ) - (x : ℝ) := by
    exact_mod_cast hE.1
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk]; simp
  push_cast at hE1 hE2
  rw [hk1] at hE1 hE2
  have hlm : (Nat.log 2 x : ℝ) ≤ (Nat.log 2 (4 * k) : ℝ) := by exact_mod_cast hlogmono
  push_cast at hreal
  rw [show ((x : ℝ) + 1) / k - 3 = ((x : ℝ) + 1 - 3 * k) / k by field_simp, abs_div,
    abs_of_pos hkpos, div_le_div_iff_of_pos_right hkpos, abs_le]
  constructor <;> linarith

theorem log_div_tendsto :
    Filter.Tendsto (fun k : ℕ => Real.log k / k) Filter.atTop (nhds 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  simp only [pow_one, one_mul, add_zero] at h
  exact h

theorem bound_tendsto :
    Filter.Tendsto (fun k : ℕ => (5 * (Real.log (4 * k) / Real.log 2) + 3) / k)
      Filter.atTop (nhds 0) := by
  have h1 := log_div_tendsto
  have h2 : Filter.Tendsto (fun k : ℕ => (5 * Real.log 4 / Real.log 2 + 3) / (k : ℝ))
      Filter.atTop (nhds 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have h3 := (h1.const_mul (5 / Real.log 2)).add h2
  rw [mul_zero, zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.log_mul (by norm_num) hk0]
  field_simp
  ring

theorem limit_part :
    Filter.Tendsto (fun k : ℕ => ((Nat.nth T (k - 1) + 1 : ℕ) : ℝ) / k) Filter.atTop (nhds 3) := by
  have h : Filter.Tendsto (fun k : ℕ => ((Nat.nth T (k - 1) + 1 : ℕ) : ℝ) / k - 3)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ bound_tendsto
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    rw [Real.norm_eq_abs]
    push_cast
    exact key_bound k hk
  have := h.add_const 3
  simpa using this

theorem a_eq (k : ℕ) : a k = Nat.nth T (k - 1) + 1 := by
  unfold a; rw [inA_eq, nth_Q]

theorem main_thm : type_of% @OMA.S_oeis_a072939.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k _
    rw [a_eq]; unfold A036554; rw [A036554_eq]
  · intro k _
    rw [A285384_eq]; unfold a; rw [inA_eq]
  · intro k _
    rw [A328979_eq]; unfold a; rw [inA_eq]
  · have := limit_part
    refine this.congr' ?_
    filter_upwards with k
    rw [a_eq]

end OMA.A072939Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a072939.main := OMA.A072939Proof.main_thm
