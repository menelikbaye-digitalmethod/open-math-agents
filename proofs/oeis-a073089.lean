import OMAStatements.S_oeis_a073089
import Mathlib

/-!
Proof of the statement for A073089. With c(m) the closed form of a(m+1) (Stephan/Arndt recurrence
on m mod 16), strong induction gives A007400(n) + 2 c(n-1) = 4 + 2 c(n-2) for n ≥ 3, hence
Sum_{k=1..n+1} A007400(k) + 2 c(n) = 4n + 1. For m = 2^e * u (u odd), lcm(m,k)/m = k/gcd(m,k) is odd
iff 2^(e+1) does not divide k, so A057661(m) has the parity of m - floor(u/2), which is compared
with c(m).
-/

namespace OMA.P_oeis_a073089

open OMA.S_oeis_a073089 Finset

/-- Closed form helper: c m is the value of a(m+1). -/
def c (m : ℕ) : ℕ :=
  if h : m = 0 then 0
  else if m % 8 = 0 then c (m / 2)
  else if m % 4 = 3 ∨ m % 8 = 2 ∨ m % 16 = 4 then 1 else 0
termination_by m
decreasing_by all_goals omega

theorem c_eq (m : ℕ) (h : m ≠ 0) : c m = if m % 8 = 0 then c (m / 2)
    else if m % 4 = 3 ∨ m % 8 = 2 ∨ m % 16 = 4 then 1 else 0 := by
  rw [c, dif_neg h]

theorem A_eq (n : ℕ) (h : 3 ≤ n) : A007400 n =
    if n % 8 = 0 ∨ n % 8 = 3 then 2
    else if n % 8 = 4 ∨ n % 8 = 7 ∨ n % 16 = 5 ∨ n % 16 = 14 then 4
    else if n % 16 = 6 ∨ n % 16 = 13 then 6
    else if n % 8 = 1 then A007400 ((n + 1) / 2)
    else A007400 ((n + 2) / 2) := by
  rw [A007400, dif_neg (by omega)]

theorem key (n : ℕ) : 3 ≤ n → A007400 n + 2 * c (n - 1) = 4 + 2 * c (n - 2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h3
    by_cases h1 : n % 8 = 1
    · have hA : A007400 n = A007400 ((n + 1) / 2) := by
        rw [A_eq n h3, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h1]
      have hc1 : c (n - 1) = c ((n - 1) / 2) := by rw [c_eq _ (by omega), if_pos (by omega)]
      have hc2 : c (n - 2) = 1 := by
        rw [c_eq _ (by omega), if_neg (by omega), if_pos (by omega)]
      have ih' := ih ((n + 1) / 2) (by omega) (by omega)
      have e1 : (n + 1) / 2 - 1 = (n - 1) / 2 := by omega
      have hc3 : c ((n + 1) / 2 - 2) = 1 := by
        rw [c_eq _ (by omega), if_neg (by omega), if_pos (by omega)]
      rw [e1, hc3] at ih'
      omega
    · by_cases h2 : n % 8 = 2
      · have hA : A007400 n = A007400 ((n + 2) / 2) := by
          rw [A_eq n h3, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg h1]
        have hc1 : c (n - 1) = 0 := by
          rw [c_eq _ (by omega), if_neg (by omega), if_neg (by omega)]
        have hc2 : c (n - 2) = c ((n - 2) / 2) := by rw [c_eq _ (by omega), if_pos (by omega)]
        have ih' := ih ((n + 2) / 2) (by omega) (by omega)
        have e1 : (n + 2) / 2 - 2 = (n - 2) / 2 := by omega
        have hc3 : c ((n + 2) / 2 - 1) = 0 := by
          rw [c_eq _ (by omega), if_neg (by omega), if_neg (by omega)]
        rw [e1, hc3] at ih'
        omega
      · rw [A_eq n h3, c_eq (n - 1) (by omega), c_eq (n - 2) (by omega)]
        obtain ⟨r, hr, hlt⟩ : ∃ r, n % 16 = r ∧ r < 16 := ⟨_, rfl, Nat.mod_lt _ (by norm_num)⟩
        have a1 : n % 8 = r % 8 := by omega
        have b1 : (n - 1) % 8 = (r + 15) % 8 := by omega
        have b2 : (n - 1) % 4 = (r + 15) % 4 := by omega
        have b3 : (n - 1) % 16 = (r + 15) % 16 := by omega
        have d1 : (n - 2) % 8 = (r + 14) % 8 := by omega
        have d2 : (n - 2) % 4 = (r + 14) % 4 := by omega
        have d3 : (n - 2) % 16 = (r + 14) % 16 := by omega
        interval_cases r <;> first | omega | simp [hr, a1, b1, b2, b3, d1, d2, d3]

theorem sum_eq (n : ℕ) : ∑ k ∈ Icc 1 (n + 1), A007400 k + 2 * c n = 4 * n + 1 := by
  have hA1 : A007400 1 = 1 := by rw [A007400]; simp
  have hA2 : A007400 2 = 4 := by rw [A007400]; simp
  have hc0 : c 0 = 0 := by rw [c]; simp
  have hc1 : c 1 = 0 := by rw [c_eq 1 (by omega)]; simp
  induction n with
  | zero => simp [hA1, hc0]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hA1, hA2, hc1]
    · have := key (n + 1 + 1) (by omega)
      rw [show n + 1 + 1 - 1 = n + 1 by omega, show n + 1 + 1 - 2 = n by omega] at this
      omega

theorem c_odd (u : ℕ) (hu : u % 2 = 1) : c u = if u % 4 = 3 then 1 else 0 := by
  rw [c_eq u (by omega), if_neg (by omega)]
  split_ifs <;> omega

theorem c_even (e u : ℕ) (hu : u % 2 = 1) :
    c (2 ^ (e + 1) * u) = if u % 4 = 1 then 1 else 0 := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    rcases e with _ | _ | e
    · rw [c_eq _ (by omega), if_neg (by omega)]
      split_ifs <;> omega
    · rw [c_eq _ (by omega), if_neg (by omega)]
      split_ifs <;> omega
    · have h8 : 2 ^ (e + 1 + 1 + 1) * u = 8 * (2 ^ e * u) := by ring
      have h4 : 2 ^ (e + 1 + 1) * u = 4 * (2 ^ e * u) := by ring
      have hpos : 0 < 2 ^ e * u := Nat.mul_pos (by positivity) (by omega)
      have ih' := ih (e + 1) (by omega)
      rw [h4] at ih'
      rw [h8, c_eq _ (by omega), if_pos (by omega), show 8 * (2 ^ e * u) / 2 = 4 * (2 ^ e * u) by omega]
      exact ih'

/-- k / gcd(m,k) is odd iff 2^(e+1) does not divide k, where m = 2^e * u with u odd. -/
theorem odd_quot (e u k : ℕ) (hu : u % 2 = 1) :
    Odd (Nat.lcm (2 ^ e * u) k / (2 ^ e * u)) ↔ ¬ 2 ^ (e + 1) ∣ k := by
  set m := 2 ^ e * u with hm
  have hmpos : 0 < m := Nat.mul_pos (by positivity) (by omega)
  have hg : 0 < Nat.gcd m k := Nat.gcd_pos_of_pos_left _ hmpos
  obtain ⟨m', hm'⟩ := Nat.gcd_dvd_left m k
  obtain ⟨k', hk'⟩ := Nat.gcd_dvd_right m k
  have hcop : Nat.Coprime m' k' := by
    have := Nat.coprime_div_gcd_div_gcd hg
    rwa [Nat.div_eq_of_eq_mul_right hg hm', Nat.div_eq_of_eq_mul_right hg hk'] at this
  have hq : Nat.lcm m k / m = k' := by
    apply Nat.div_eq_of_eq_mul_right hmpos
    have h1 := Nat.gcd_mul_lcm m k
    have h2 : Nat.gcd m k * Nat.lcm m k = Nat.gcd m k * (m * k') := by
      rw [h1]; conv_lhs => rw [hk']
      ring
    exact Nat.eq_of_mul_eq_mul_left hg h2
  rw [hq]
  constructor
  · intro hodd hdvd
    rw [hk'] at hdvd
    have hc2 : Nat.Coprime (2 ^ (e + 1)) k' :=
      Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hodd)
    have h1 : 2 ^ (e + 1) ∣ Nat.gcd m k := hc2.dvd_of_dvd_mul_right hdvd
    have h2 : 2 ^ (e + 1) ∣ m := h1.trans (Nat.gcd_dvd_left m k)
    rw [hm, pow_succ] at h2
    have h3 : 2 ∣ u := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2 ^ e) h2
    omega
  · intro hnd
    by_contra hodd
    rw [Nat.not_odd_iff_even] at hodd
    have hm'odd : Odd m' := by
      rw [Nat.odd_iff]
      rcases Nat.mod_two_eq_zero_or_one m' with h | h
      · exfalso
        have : 2 ∣ Nat.gcd m' k' := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) hodd.two_dvd
        rw [hcop] at this
        omega
      · exact h
    have h1 : 2 ^ e ∣ Nat.gcd m k * m' := by rw [← hm']; exact Dvd.intro _ rfl
    have hc2 : Nat.Coprime (2 ^ e) m' := Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hm'odd)
    have h2 : 2 ^ e ∣ Nat.gcd m k := hc2.dvd_of_dvd_mul_right h1
    apply hnd
    rw [hk', pow_succ]
    exact Nat.mul_dvd_mul h2 hodd.two_dvd

theorem odd_S (e u : ℕ) (hu : u % 2 = 1) :
    Odd (A057661 (2 ^ e * u)) ↔ Odd (2 ^ e * u - u / 2) := by
  unfold A057661
  rw [Finset.odd_sum_iff_odd_card_odd]
  have hf : (Icc 1 (2 ^ e * u)).filter (fun k => Odd (Nat.lcm (2 ^ e * u) k / (2 ^ e * u)))
      = (Ioc 0 (2 ^ e * u)).filter (fun k => ¬ 2 ^ (e + 1) ∣ k) := by
    ext k
    simp only [mem_filter, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨by omega, (odd_quot e u k hu).mp h'⟩
    · rintro ⟨h, h'⟩
      exact ⟨by omega, (odd_quot e u k hu).mpr h'⟩
  rw [hf]
  have hcard := Finset.card_filter_add_card_filter_not (s := Ioc 0 (2 ^ e * u))
    (fun k => 2 ^ (e + 1) ∣ k)
  rw [Nat.Ioc_filter_dvd_card_eq_div, Nat.card_Ioc, pow_succ,
    Nat.mul_div_mul_left _ _ (by positivity : 0 < 2 ^ e)] at hcard
  have : #({k ∈ Ioc 0 (2 ^ e * u) | ¬ 2 ^ e * 2 ∣ k}) = 2 ^ e * u - u / 2 := by omega
  rw [pow_succ, this]

theorem c_parity (m : ℕ) (hm : 0 < m) :
    (Even (A057661 m) ∧ c m = 1) ∨ (Odd (A057661 m) ∧ c m = 0) := by
  obtain ⟨e, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : m ≠ 0)
  have hu' : u % 2 = 1 := Nat.odd_iff.mp hu
  have hS := odd_S e u hu'
  rw [← Nat.not_odd_iff_even, hS]
  rcases e with _ | e
  · simp only [pow_zero, one_mul] at *
    rw [c_odd u hu', Nat.odd_iff]
    split_ifs <;> omega
  · rw [c_even e u hu', Nat.odd_iff]
    have hge : u ≤ 2 ^ e * u := Nat.le_mul_of_pos_left _ (by positivity)
    have h2 : 2 ^ (e + 1) * u = 2 * (2 ^ e * u) := by ring
    rw [h2]
    split_ifs <;> omega

end OMA.P_oeis_a073089

theorem OMA.solution : type_of% @OMA.S_oeis_a073089.main := by
  have hsum : ∀ n : ℕ, 1 ≤ n → 2 * OMA.S_oeis_a073089.a n = 2 * (OMA.P_oeis_a073089.c (n - 1) : ℤ)
      ∧ 2 * OMA.S_oeis_a073089.a n
        = 4 * (n : ℤ) - 3 - ∑ k ∈ Finset.Icc 1 n, (OMA.S_oeis_a073089.A007400 k : ℤ) := by
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h := OMA.P_oeis_a073089.sum_eq n
    have h' : ∑ k ∈ Finset.Icc 1 (n + 1), (OMA.S_oeis_a073089.A007400 k : ℤ)
        = 4 * (n : ℤ) + 1 - 2 * (OMA.P_oeis_a073089.c n : ℤ) := by
      rw [← Nat.cast_sum]; omega
    unfold OMA.S_oeis_a073089.a
    rw [h']
    simp only [Nat.add_sub_cancel]
    push_cast
    constructor <;> omega
  intro n hn
  have h1 := (hsum n (by omega)).1
  rcases OMA.P_oeis_a073089.c_parity (n - 1) (by omega) with ⟨hE, hc⟩ | ⟨hO, hc⟩
  · have h2 : OMA.S_oeis_a073089.a n = 1 := by
      rw [hc] at h1; push_cast at h1; omega
    rw [hE.neg_one_pow, h2]; norm_num
  · have h2 : OMA.S_oeis_a073089.a n = 0 := by
      rw [hc] at h1; push_cast at h1; omega
    rw [hO.neg_one_pow, h2]; norm_num
