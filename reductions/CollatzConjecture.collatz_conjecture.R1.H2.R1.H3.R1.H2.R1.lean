import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1

-- Reduction CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R1.H2.R1 of step CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R1.H2
-- Credit: @Twalways

/-!
# Mod-1024 sieve, 100x cutoff lift (`1000 -> 100000`), and 6-digit CF cycle barrier (`k >= 2510`)

From the arithmetic prefix system of `R1.H2.R1.H3.R1.H2`, `main` proves directly inside Lean:

1. **Exact orbit recovery & periodicity**: by induction on `i <= k`,
   `(3 ^ o i * n + c i) / 2 ^ e i = collatzStep^[i] n`, `o i + e i = i`,
   `collatzStep^[k] n = n`, and therefore `n <= collatzStep^[t] n` for EVERY `t : ℕ`
   (preventing any finite stopping time).
2. **Continued-fraction barrier at cutoff 100000**: using the lower convergent
   `1054 / 665 < log_2(3)` (`2^1054 < 3^665`), the upper convergent `log_2(3) < 485 / 306`
   (`3^306 < 2^485`), the unimodular Farey identity `665 * 485 - 1054 * 306 = 1`, and the
   elementary induction bound `(x - d) * (x + 1)^d <= x^(d + 1)`, every cycle minimum `n >= 100000`
   must satisfy `1054 * o k < 665 * e k`, `306 * e k < 485 * o k`, `o k >= 971`, `e k >= 1539`,
   and `k >= 2510` (lifting the period barrier more than 23x from `o k >= 41`).

This splits `R1.H2.R1.H3.R1.H2` cleanly into three steps:

* `H1` (finite mod-1024 stopping-time sieve): every `n >= 1000` with `n % 4 = 3` outside the 64
  surviving mod-1024 classes descends strictly below `n`.
* `H2` (finite stopping-time check, 6189 integers): every `1000 <= n < 100000` in the 64 surviving
  mod-1024 classes descends strictly below `n` (max stopping time 220).
* `H3` (sharpened open arithmetic cycle core): `n >= 100000`, `n % 1024` in the 64 surviving
  classes (`6.25%` of all integers), `o k >= 971`, `e k >= 1539`, `k >= 2510`,
  `1054 * o k < 665 * e k`, and `306 * e k < 485 * o k`.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1

/-- Finite mod-1024 stopping-time sieve: every `n >= 1000` with `n % 4 = 3` outside the 64
surviving mod-1024 classes descends strictly below `n` (within at most 16 steps). -/
def H1 : Prop :=
  ∀ n : ℕ, 1000 ≤ n → n % 4 = 3 →
    n % 1024 ∉ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231,
      239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495,
      511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763,
      767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ) →
    ∃ i : ℕ, collatzStep^[i] n < n

/-- Finite stopping-time check on `[1000, 100000)` in the 64 surviving mod-1024 classes
(6189 integers total; maximum stopping time is 220). -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 ≤ n → n < 100000 →
    n % 1024 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231,
      239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495,
      511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763,
      767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ) →
    ∃ i : ℕ, collatzStep^[i] n < n

/-- Sharpened open arithmetic cycle core: no cycle minimum `n >= 100000` in the 64 surviving
mod-1024 classes with `o k >= 971`, `e k >= 1539`, `k >= 2510`, `1054 * o k < 665 * e k`, and
`306 * e k < 485 * o k` satisfies the arithmetic prefix return equation. -/
def H3 : Prop :=
  ∀ (n k : ℕ) (b : ℕ → Bool) (o e c : ℕ → ℕ), 100000 ≤ n →
    n % 1024 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231,
      239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495,
      511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763,
      767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ) →
    2510 ≤ k → 971 ≤ o k → 1539 ≤ e k →
    1054 * o k < 665 * e k → 306 * e k < 485 * o k →
    o 0 = 0 → e 0 = 0 → c 0 = 0 →
    (∀ i < k, o (i + 1) = o i + (if b i then 1 else 0) ∧
      e (i + 1) = e i + (if b i then 0 else 1) ∧
      c (i + 1) = if b i then 3 * c i + 2 ^ e i else c i) →
    (∀ i ≤ k, let z := 3 ^ o i * n + c i
      2 ^ e i ∣ z ∧ n ≤ z / 2 ^ e i) →
    (∀ i < k, b i = decide (((3 ^ o i * n + c i) / 2 ^ e i) % 2 = 1)) →
    (3 : ℕ) ^ o k < 2 ^ e k → n ^ o k * 2 ^ e k ≤ (3 * n + 1) ^ o k →
    2 ^ e k * n = 3 ^ o k * n + c k → False

lemma bernoulli_pow_bound (x d : ℕ) (hd : d ≤ x) :
    (x - d) * (x + 1) ^ d ≤ x ^ (d + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := ih (by omega)
    have h2 : (x - (d + 1)) * (x + 1) ≤ (x - d) * x := by
      zify [show d + 1 ≤ x by omega, show d ≤ x by omega]
      nlinarith
    calc (x - (d + 1)) * (x + 1) ^ (d + 1)
        = ((x - (d + 1)) * (x + 1)) * (x + 1) ^ d := by rw [pow_succ', mul_assoc]
      _ ≤ ((x - d) * x) * (x + 1) ^ d := Nat.mul_le_mul_right _ h2
      _ = x * ((x - d) * (x + 1) ^ d) := by ring
      _ ≤ x * x ^ (d + 1) := Nat.mul_le_mul_left x h1
      _ = x ^ (d + 1 + 1) := (pow_succ' x (d + 1)).symm

lemma ratio_mono {n M o e : ℕ} (hMn : M ≤ n) (hM : 0 < M)
    (h : n ^ o * 2 ^ e ≤ (3 * n + 1) ^ o) :
    M ^ o * 2 ^ e ≤ (3 * M + 1) ^ o := by
  have h1 : (3 * n + 1) * M ≤ (3 * M + 1) * n := by nlinarith
  have h2 : (3 * n + 1) ^ o * M ^ o ≤ (3 * M + 1) ^ o * n ^ o := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left h1 o
  have h3 : (M ^ o * 2 ^ e) * n ^ o ≤ (3 * M + 1) ^ o * n ^ o := by
    calc (M ^ o * 2 ^ e) * n ^ o
        = (n ^ o * 2 ^ e) * M ^ o := by ring
      _ ≤ (3 * n + 1) ^ o * M ^ o := Nat.mul_le_mul_right _ h
      _ ≤ (3 * M + 1) ^ o * n ^ o := h2
  have hn_pos : 0 < n ^ o := pow_pos (by omega) o
  exact Nat.le_of_mul_le_mul_right h3 hn_pos

lemma lower_conv : 2 ^ 1054 < 3 ^ 665 := by decide +kernel

lemma upper_conv_100k :
    3 * 100000 * 3 ^ 306 < (3 * 100000 - 306) * 2 ^ 485 := by decide +kernel

lemma upper_cutoff_pow_100k :
    (3 * 100000 + 1) ^ 306 < 100000 ^ 306 * 2 ^ 485 := by
  have hb := bernoulli_pow_bound (3 * 100000) 306 (by omega)
  have hpow : (3 * 100000) ^ (306 + 1) =
      (3 * 100000 * 3 ^ 306) * 100000 ^ 306 := by
    rw [pow_succ', mul_pow]
    simp only [mul_assoc]
  rw [hpow] at hb
  have hlt : (3 * 100000 - 306) * (3 * 100000 + 1) ^ 306 <
      (3 * 100000 - 306) * (100000 ^ 306 * 2 ^ 485) := by
    calc (3 * 100000 - 306) * (3 * 100000 + 1) ^ 306
        ≤ (3 * 100000 * 3 ^ 306) * 100000 ^ 306 := hb
      _ < ((3 * 100000 - 306) * 2 ^ 485) * 100000 ^ 306 :=
          Nat.mul_lt_mul_of_pos_right upper_conv_100k (pow_pos (by omega) 306)
      _ = (3 * 100000 - 306) * (100000 ^ 306 * 2 ^ 485) := by ring
  exact Nat.lt_of_mul_lt_mul_left hlt

lemma iterate_mod_of_period {f : ℕ → ℕ} {n k : ℕ} (hk : 0 < k) (hper : f^[k] n = n) :
    ∀ t : ℕ, f^[t] n = f^[t % k] n := by
  intro t
  have hdiv : ∀ q : ℕ, f^[q * k + t % k] n = f^[t % k] n := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show (q + 1) * k + t % k = (q * k + t % k) + k by ring,
          Function.iterate_add_apply, hper, ih]
  have hteq : t = (t / k) * k + t % k := by
    rw [Nat.mul_comm]
    exact (Nat.div_add_mod t k).symm
  conv_lhs => rw [hteq]
  exact hdiv (t / k)

lemma prefix_eq_collatz (n k : ℕ) (b : ℕ → Bool) (o e c : ℕ → ℕ)
    (ho0 : o 0 = 0) (he0 : e 0 = 0) (hc0 : c 0 = 0)
    (hcount : ∀ i < k, o (i + 1) = o i + (if b i then 1 else 0) ∧
      e (i + 1) = e i + (if b i then 0 else 1) ∧
      c (i + 1) = if b i then 3 * c i + 2 ^ e i else c i)
    (hInt : ∀ i ≤ k, let z := 3 ^ o i * n + c i
      2 ^ e i ∣ z ∧ n ≤ z / 2 ^ e i)
    (hParity : ∀ i < k, b i = decide (((3 ^ o i * n + c i) / 2 ^ e i) % 2 = 1)) :
    ∀ i ≤ k, (3 ^ o i * n + c i) / 2 ^ e i = collatzStep^[i] n ∧ o i + e i = i := by
  intro i hi
  induction i with
  | zero =>
    simp [ho0, he0, hc0]
  | succ i ih =>
    have hlt : i < k := by omega
    obtain ⟨hxi, hsum⟩ := ih (by omega)
    obtain ⟨ho, he, hc⟩ := hcount i hlt
    have hdvd : 2 ^ e i ∣ 3 ^ o i * n + c i := (hInt i (by omega)).1
    have hmul : 3 ^ o i * n + c i = 2 ^ e i * collatzStep^[i] n := by
      rw [← hxi]
      exact (Nat.mul_div_cancel' hdvd).symm
    have hpar := hParity i hlt
    rw [hxi] at hpar
    have hstep_eq : collatzStep^[i + 1] n = collatzStep (collatzStep^[i] n) :=
      Function.iterate_succ_apply' collatzStep i n
    cases hb : b i
    · rw [hb] at ho he hc hpar
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at ho he hc
      have heven_mod : collatzStep^[i] n % 2 = 0 := by
        have hne : ¬ (collatzStep^[i] n % 2 = 1) := by
          intro h1
          have : decide (collatzStep^[i] n % 2 = 1) = true := decide_eq_true h1
          rw [this] at hpar
          exact Bool.false_ne_true hpar
        omega
      have heven : Even (collatzStep^[i] n) := Nat.even_iff.mpr heven_mod
      have hcol : collatzStep (collatzStep^[i] n) = collatzStep^[i] n / 2 := by
        simp [collatzStep, heven]
      have hdiv2 : collatzStep^[i] n = 2 * (collatzStep^[i] n / 2) := by omega
      have hnum : 3 ^ o (i + 1) * n + c (i + 1) =
          2 ^ e (i + 1) * (collatzStep^[i] n / 2) := by
        rw [ho, hc, hmul, he, pow_succ, mul_assoc, ← hdiv2]
      refine ⟨?_, by omega⟩
      rw [hstep_eq, hcol, hnum, Nat.mul_div_cancel_left _ (pow_pos (by omega) _)]
    · rw [hb] at ho he hc hpar
      simp only [↓reduceIte, add_zero] at ho he hc
      have hodd_mod : collatzStep^[i] n % 2 = 1 := by
        exact of_decide_eq_true hpar.symm
      have hnot_even : ¬ Even (collatzStep^[i] n) := by
        rw [Nat.even_iff]
        omega
      have hcol : collatzStep (collatzStep^[i] n) = 3 * collatzStep^[i] n + 1 := by
        simp [collatzStep, hnot_even]
      have hnum : 3 ^ o (i + 1) * n + c (i + 1) =
          2 ^ e (i + 1) * (3 * collatzStep^[i] n + 1) := by
        rw [ho, he, hc, pow_succ']
        calc 3 * 3 ^ o i * n + (3 * c i + 2 ^ e i)
            = 3 * (3 ^ o i * n + c i) + 2 ^ e i := by ring
          _ = 3 * (2 ^ e i * collatzStep^[i] n) + 2 ^ e i := by rw [hmul]
          _ = 2 ^ e i * (3 * collatzStep^[i] n + 1) := by ring
      refine ⟨?_, by omega⟩
      rw [hstep_eq, hcol, hnum, Nat.mul_div_cancel_left _ (pow_pos (by omega) _)]

theorem main : H1 → H2 → H3 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 n k b o e c hn hmod hk ho41 ho0 he0 hc0 hcount hInt hParity h32 hbound hret
  have hpre := prefix_eq_collatz n k b o e c ho0 he0 hc0 hcount hInt hParity
  have hper : collatzStep^[k] n = n := by
    have hk_eq := (hpre k le_rfl).1
    rw [← hk_eq, ← hret, Nat.mul_div_cancel_left _ (pow_pos (by omega) _)]
  have hno_drop : ¬ ∃ i : ℕ, collatzStep^[i] n < n := by
    rintro ⟨i, hi⟩
    rw [iterate_mod_of_period hk hper i] at hi
    have hlt : i % k < k := Nat.mod_lt i hk
    have hge := (hInt (i % k) hlt.le).2
    rw [(hpre (i % k) hlt.le).1] at hge
    omega
  by_cases h1024 : n % 1024 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231,
      239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495,
      511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763,
      767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ)
  · by_cases hlt : n < 100000
    · exact hno_drop (h2 n hn hlt h1024)
    · have hn100 : 100000 ≤ n := by omega
      have ho_pos : 0 < o k := by omega
      have hsum : o k + e k = k := (hpre k le_rfl).2
      have h100 : 100000 ^ o k * 2 ^ e k ≤ (3 * 100000 + 1) ^ o k :=
        ratio_mono hn100 (by omega) hbound
      have hlow : 1054 * o k < 665 * e k := by
        have h1' : (2 ^ 1054) ^ o k < (3 ^ 665) ^ o k :=
          Nat.pow_lt_pow_left lower_conv (Nat.ne_of_gt ho_pos)
        have h2' : (3 ^ o k) ^ 665 < (2 ^ e k) ^ 665 :=
          Nat.pow_lt_pow_left h32 (by decide)
        have h3' : 2 ^ (1054 * o k) < 2 ^ (665 * e k) := by
          calc 2 ^ (1054 * o k) = (2 ^ 1054) ^ o k := pow_mul 2 1054 (o k)
            _ < (3 ^ 665) ^ o k := h1'
            _ = 3 ^ (665 * o k) := (pow_mul 3 665 (o k)).symm
            _ = 3 ^ (o k * 665) := by rw [mul_comm]
            _ = (3 ^ o k) ^ 665 := pow_mul 3 (o k) 665
            _ < (2 ^ e k) ^ 665 := h2'
            _ = 2 ^ (e k * 665) := (pow_mul 2 (e k) 665).symm
            _ = 2 ^ (665 * e k) := by rw [mul_comm]
        exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h3'
      have hhigh : 306 * e k < 485 * o k := by
        have h1' : (100000 ^ o k * 2 ^ e k) ^ 306 ≤ ((3 * 100000 + 1) ^ o k) ^ 306 :=
          Nat.pow_le_pow_left h100 306
        have h2' : ((3 * 100000 + 1) ^ 306) ^ o k < (100000 ^ 306 * 2 ^ 485) ^ o k :=
          Nat.pow_lt_pow_left upper_cutoff_pow_100k (Nat.ne_of_gt ho_pos)
        have h3' : 100000 ^ (306 * o k) * 2 ^ (306 * e k) <
            100000 ^ (306 * o k) * 2 ^ (485 * o k) := by
          calc 100000 ^ (306 * o k) * 2 ^ (306 * e k)
              = (100000 ^ o k * 2 ^ e k) ^ 306 := by
                rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (o k) 306, mul_comm (e k) 306]
            _ ≤ ((3 * 100000 + 1) ^ o k) ^ 306 := h1'
            _ = ((3 * 100000 + 1) ^ 306) ^ o k := by
                rw [← pow_mul, ← pow_mul, mul_comm (o k) 306]
            _ < (100000 ^ 306 * 2 ^ 485) ^ o k := h2'
            _ = 100000 ^ (306 * o k) * 2 ^ (485 * o k) := by
                rw [mul_pow, ← pow_mul, ← pow_mul]
        have h4' : 2 ^ (306 * e k) < 2 ^ (485 * o k) := Nat.lt_of_mul_lt_mul_left h3'
        exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h4'
      have ho_ge : 971 ≤ o k := by omega
      have he_ge : 1539 ≤ e k := by omega
      have hk_ge : 2510 ≤ k := by omega
      exact h3 n k b o e c hn100 h1024 hk_ge ho_ge he_ge hlow hhigh ho0 he0 hc0 hcount hInt hParity h32 hbound hret
  · exact hno_drop (h1 n hn hmod h1024)

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1
