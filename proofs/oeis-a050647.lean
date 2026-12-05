import OMAStatements.S_oeis_a050647

namespace OMA.A050647

open OMA.S_oeis_a050647

/-- Exponents e i = (3^i - 1) / 2. -/
def e : ℕ → ℕ
  | 0 => 0
  | n + 1 => 3 * e n + 1

/-- Closed form: A n = a (n + 1) = sum of 10^(e i) for i ≤ n. -/
def A : ℕ → ℕ
  | 0 => 1
  | n + 1 => A n + 10 ^ e (n + 1)

theorem two_e (n : ℕ) : 2 * e n + 1 = 3 ^ n := by
  induction n with
  | zero => simp [e]
  | succ k ih => rw [pow_succ, ← ih]; simp only [e]; ring

theorem A_mod (n : ℕ) : A n % 10 = 1 := by
  induction n with
  | zero => simp [A]
  | succ k ih => simp only [A, e]; rw [pow_succ]; omega

theorem A_lb (n : ℕ) : 10 ^ e n ≤ A n := by
  cases n with
  | zero => simp [A, e]
  | succ k => exact Nat.le_add_left _ _

theorem A_ub (n : ℕ) : A n < 2 * 10 ^ e n := by
  induction n with
  | zero => simp [A, e]
  | succ k ih =>
    have h1 : 10 ^ e k ≤ 10 ^ (3 * e k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 10 ^ e (k + 1) = 10 * 10 ^ (3 * e k) := by simp only [e]; rw [pow_succ]; ring
    simp only [A]
    rw [h2]; omega

theorem len_digits (m k : ℕ) (h1 : 10 ^ k ≤ m) (h2 : m < 10 ^ (k + 1)) :
    (Nat.digits 10 m).length = k + 1 := by
  have hm : m ≠ 0 := by
    have : 0 < 10 ^ k := by positivity
    omega
  rw [Nat.length_digits 10 m (by norm_num) hm, Nat.log_eq_of_pow_le_of_lt_pow h1 h2]

theorem endsWith_iff (x y : ℕ) :
    EndsWith x y ↔ ∃ q, x = y + 10 ^ (Nat.digits 10 y).length * q := by
  unfold EndsWith
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨Nat.ofDigits 10 t, ?_⟩
    have := congrArg (Nat.ofDigits 10) ht
    rw [Nat.ofDigits_append, Nat.ofDigits_digits, Nat.ofDigits_digits] at this
    exact this.symm
  · rintro ⟨q, rfl⟩
    rw [← Nat.digits_append_digits (by norm_num)]
    exact List.prefix_append _ _

theorem key (x y K q : ℕ) (hK : 1 ≤ K) (hy : y % 10 = 1) (hxy : y < x)
    (h : x ^ 3 = y ^ 3 + 10 ^ K * q) : y + 10 ^ K ≤ x := by
  have hy3 : y ^ 3 % 10 = 1 := by rw [Nat.pow_mod, hy]
  have hx3 : x ^ 3 % 10 = 1 := by
    obtain ⟨j, rfl⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
    have h10 : 10 ^ (j + 1) * q = 10 * (10 ^ j * q) := by ring
    rw [h, h10]
    generalize y ^ 3 = u at hy3
    generalize 10 ^ j * q = v
    omega
  have hx : x % 10 = 1 := by
    have hlt := Nat.mod_lt x (show 0 < 10 by norm_num)
    rw [Nat.pow_mod] at hx3
    generalize x % 10 = r at hx3 hlt
    interval_cases r <;> simp_all
  have hN : (x ^ 2 + x * y + y ^ 2) % 10 = 3 := by
    simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hx, hy]
  have hcop : Nat.Coprime (10 ^ K) (x ^ 2 + x * y + y ^ 2) := by
    apply Nat.Coprime.pow_left
    rw [Nat.Coprime, Nat.gcd_rec, hN]
    norm_num
  obtain ⟨d, hd'⟩ : ∃ d, x = y + d := ⟨x - y, by omega⟩
  have hd : d * (x ^ 2 + x * y + y ^ 2) = 10 ^ K * q := by
    have : y ^ 3 + d * (x ^ 2 + x * y + y ^ 2) = y ^ 3 + 10 ^ K * q := by
      rw [← h, hd']; ring
    exact Nat.add_left_cancel this
  have hdvd : 10 ^ K ∣ d := hcop.dvd_of_dvd_mul_right ⟨q, hd⟩
  have := Nat.le_of_dvd (by omega) hdvd
  omega

theorem a_eq (n : ℕ) : a (n + 1) = A n := by
  induction n with
  | zero => simp [a, A]
  | succ k ih =>
    have hlen : (Nat.digits 10 (A k ^ 3)).length = e (k + 1) := by
      simp only [e]
      apply len_digits
      · rw [pow_mul']
        exact Nat.pow_le_pow_left (A_lb k) 3
      · have h7 : A k ^ 3 < (2 * 10 ^ e k) ^ 3 := Nat.pow_lt_pow_left (A_ub k) (by norm_num)
        have h8 : (2 * 10 ^ e k) ^ 3 = 8 * 10 ^ (3 * e k) := by rw [pow_mul']; ring
        have h9 : 10 ^ (3 * e k + 1) = 10 * 10 ^ (3 * e k) := by ring
        rw [h9]; omega
    show sInf {x : ℕ | a (k + 1) < x ∧ EndsWith (x ^ 3) (a (k + 1) ^ 3)} = A (k + 1)
    rw [ih]
    apply IsLeast.csInf_eq
    constructor
    · refine ⟨?_, (endsWith_iff _ _).mpr
        ⟨3 * A k ^ 2 + 3 * A k * 10 ^ e (k + 1) + 10 ^ (2 * e (k + 1)), ?_⟩⟩
      · show A k < A k + 10 ^ e (k + 1)
        have : 0 < 10 ^ e (k + 1) := by positivity
        omega
      · rw [hlen]
        show (A k + 10 ^ e (k + 1)) ^ 3 = _
        ring
    · rintro x ⟨hx1, hx2⟩
      obtain ⟨q, hq⟩ := (endsWith_iff _ _).mp hx2
      rw [hlen] at hq
      exact key x (A k) (e (k + 1)) q (by simp [e]) (A_mod k) hx1 hq

end OMA.A050647

open OMA.S_oeis_a050647 OMA.A050647 in
theorem OMA.solution : type_of% @OMA.S_oeis_a050647.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 : m + 2 - 2 = m := by omega
  have h2 : m + 2 - 1 = m + 1 := by omega
  rw [h1, h2, a_eq, a_eq]
  unfold concat
  have hl : (Nat.digits 10 (A m)).length = e m + 1 :=
    len_digits _ _ (A_lb m) (by have := A_ub m; rw [pow_succ]; omega)
  rw [hl, ← pow_add]
  have h3 : 3 ^ m - 1 + (e m + 1) = e (m + 1) := by
    have := two_e m
    simp only [e]
    omega
  rw [h3]
  show A m + 10 ^ e (m + 1) = _
  ring
