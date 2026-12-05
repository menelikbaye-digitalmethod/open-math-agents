import OMAStatements.S_oeis_a083476
import Mathlib

-- Problem oeis-a083476: https://oeis.org/A083476
-- Refutation of the conjecture that only finitely many terms of A083476 are not divisible by 10:
-- every number n = 7 * 10^(m+1) + 1 (71, 701, 7001, ...) is a term, i.e. none of the multiples
-- n * k with 1 <= k <= n is a decimal palindrome.
--
-- Sketch.  Put T = 10^(m+1), n = 7T + 1, P = n * k = 7kT + k and suppose P is a palindrome with
-- L digits.  The lowest m+1 digits of P are those of k mod T, and H = P / T = 7k + k / T.
-- * mirror: the digit of P at index i equals the digit at index L - 1 - i;
-- * top_bot: the top m+1 digits and the bottom m+1 digits have the same digit sum, hence the
--   same residue modulo 3.  Since 7 = 10 = 1 (mod 3) this pins down the middle digits modulo 3.
-- Four cases (k short; k < T with H of m+2 digits; k >= T with H of m+2 digits; k >= T with H of
-- m+3 digits) each contradict the equality of the first and the last digit of P.

namespace B5pal

/-- In a base-10 palindrome the digit at index `i` equals the digit at the mirrored index. -/
theorem mirror (x : ℕ) (h : (Nat.digits 10 x).reverse = Nat.digits 10 x) (i : ℕ)
    (hi : i < (Nat.digits 10 x).length) :
    x / 10 ^ i % 10 = x / 10 ^ ((Nat.digits 10 x).length - 1 - i) % 10 := by
  have h1 := Nat.getD_digits x i (b := 10) (by norm_num)
  have h2 := Nat.getD_digits x ((Nat.digits 10 x).length - 1 - i) (b := 10) (by norm_num)
  rw [← h1, ← h2]
  have e1 : (Nat.digits 10 x).getD i 0 = (Nat.digits 10 x).reverse.getD i 0 := by rw [h]
  rw [e1, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse hi]

/-- Digit sums compute residues modulo 3. -/
theorem ds_mod3 (y : ℕ) : ∀ j : ℕ,
    (y % 10 ^ j) % 3 = (∑ i ∈ Finset.range j, y / 10 ^ i % 10) % 3
  | 0 => by simp [Nat.mod_one]
  | j + 1 => by
    have ih := ds_mod3 y j
    have h10 : 10 ^ j % 3 = 1 := by
      rw [Nat.pow_mod]; norm_num
    rw [Finset.sum_range_succ, pow_succ, Nat.mod_mul]
    rw [Nat.add_mod, Nat.mul_mod, h10, ih]
    simp [Nat.add_mod]

/-- For a palindrome, the top `j` digits and the bottom `j` digits agree modulo 3. -/
theorem top_bot (x : ℕ) (h : (Nat.digits 10 x).reverse = Nat.digits 10 x) (j : ℕ)
    (hj : j ≤ (Nat.digits 10 x).length) :
    (x / 10 ^ ((Nat.digits 10 x).length - j)) % 3 = (x % 10 ^ j) % 3 := by
  have hlt : x < 10 ^ (Nat.digits 10 x).length := Nat.lt_base_pow_length_digits (by norm_num)
  have hsmall : x / 10 ^ ((Nat.digits 10 x).length - j) < 10 ^ j := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc x < 10 ^ (Nat.digits 10 x).length := hlt
      _ = 10 ^ j * 10 ^ ((Nat.digits 10 x).length - j) := by
        rw [← pow_add]; congr 1; omega
  have e1 : (x / 10 ^ ((Nat.digits 10 x).length - j)) % 3
      = ((x / 10 ^ ((Nat.digits 10 x).length - j)) % 10 ^ j) % 3 := by
    rw [Nat.mod_eq_of_lt hsmall]
  rw [e1, ds_mod3, ds_mod3]
  congr 1
  rw [← Finset.sum_range_reflect (fun i => x / 10 ^ i % 10) j]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [Nat.div_div_eq_div_mul, ← pow_add]
  have hm := mirror x h (j - 1 - i) (by omega)
  rw [hm]
  congr 3
  omega

/-- Arithmetic core, short multiplier: the mirrored digit is a digit of `k` itself. -/
theorem A1 (k U X : ℕ) (hU : 0 < U) (h1 : U ≤ 7 * k) (h2 : 7 * k < 10 * U)
    (hmm : (7 * k) % 10 = (k / U + 70 * X) % 10) (hbk : 7 * k / U = k % 10) : False := by
  rcases Nat.lt_or_ge k U with hlt | hge
  · rw [Nat.div_eq_of_lt hlt] at hmm
    have hb : 1 ≤ 7 * k / U := (Nat.le_div_iff_mul_le hU).2 (by omega)
    omega
  · have hkU : k / U = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [hkU] at hmm
    have hb3 : 7 * k / U = 3 := by omega
    have h5 : 7 * k < U * (7 * k / U + 1) := Nat.lt_mul_div_succ (7 * k) hU
    rw [hb3] at h5
    omega

/-- Arithmetic core, `k` with as many digits as the block, odd total length. -/
theorem A2 (k T : ℕ) (hT : 0 < T) (hkT : k < T) (hTle : T ≤ 7 * k)
    (htb : (7 * k / 10) % 3 = k % 3) (hbk : 7 * k / T = k % 10) : False := by
  have hb7 : 7 * k / T < 7 := (Nat.div_lt_iff_lt_mul hT).2 (by omega)
  have hb1 : 1 ≤ 7 * k / T := (Nat.le_div_iff_mul_le hT).2 (by omega)
  obtain ⟨d, b, hk, hb⟩ : ∃ d b, k = 10 * d + b ∧ b = k % 10 := ⟨k / 10, k % 10, by omega, rfl⟩
  have hb16 : 1 ≤ b ∧ b ≤ 6 := by omega
  obtain ⟨hb1', hb6⟩ := hb16
  subst hk
  clear hbk hb7 hb1 hTle hkT hb
  interval_cases b <;> omega

/-- In the overflow case with a short quotient block, the overflow is exactly one block. -/
theorem q_one (T q r k : ℕ) (hq1 : 1 ≤ q) (hk : T * q + r = k)
    (h : q + 7 * k < 10 * T) : q = 1 := by
  by_contra hne
  have h2 : 2 ≤ q := by omega
  have h3 : T * 2 ≤ T * q := Nat.mul_le_mul_left T h2
  omega

/-- Arithmetic core, overflow with odd total length. -/
theorem A3 (T r k : ℕ) (hT3 : T % 3 = 1) (hT10 : T % 10 = 0) (hTpos : 0 < T)
    (hk : T + r = k) (hr : r < T) (hlt : 1 + 7 * k < 10 * T)
    (htb : ((1 + 7 * k) / 10) % 3 = r % 3) (hbk : (1 + 7 * k) / T = k % 10) : False := by
  have hb7 : 7 ≤ (1 + 7 * k) / T := (Nat.le_div_iff_mul_le hTpos).2 (by omega)
  have hb10 : (1 + 7 * k) / T < 10 := (Nat.div_lt_iff_lt_mul hTpos).2 (by omega)
  obtain ⟨s, hs⟩ : ∃ s, T = 30 * s + 10 := ⟨T / 30, by omega⟩
  obtain ⟨d, b, hrd, hb⟩ : ∃ d b, r = 10 * d + b ∧ b = r % 10 := ⟨r / 10, r % 10, by omega, rfl⟩
  have hkb : k % 10 = b := by omega
  have hb79 : 7 ≤ b ∧ b ≤ 9 := by omega
  obtain ⟨h7, h9⟩ := hb79
  subst hs hrd
  subst hk
  clear hbk hb7 hb10 hb hkb hT3 hT10 hTpos hr hlt
  interval_cases b <;> omega

set_option maxHeartbeats 4000000 in
/-- Arithmetic core, overflow with even total length. -/
theorem A4 (T q r k : ℕ) (hT3 : T % 3 = 1) (hT10 : T % 10 = 0)
    (hq1 : 1 ≤ q) (hq7 : q ≤ 7) (hk : T * q + r = k) (hr : r < T)
    (hlo : 10 * T ≤ q + 7 * k)
    (htb : ((q + 7 * k) / 100) % 3 = r % 3)
    (hmm : (q + 7 * k) % 10 = ((q + 7 * k) / 10) % 10)
    (hbk : (q + 7 * k) / (10 * T) = k % 10) : False := by
  have hTpos : 0 < 10 * T := by omega
  have h1 : (q + 7 * k) / (10 * T) * (10 * T) ≤ q + 7 * k := Nat.div_mul_le_self _ _
  have h2 : q + 7 * k < (10 * T) * ((q + 7 * k) / (10 * T) + 1) := Nat.lt_mul_div_succ _ hTpos
  have hTq : (T * q) % 10 = 0 := by rw [Nat.mul_mod, hT10, Nat.zero_mul]
  obtain ⟨s, hs⟩ : ∃ s, T = 30 * s + 10 := ⟨T / 30, by omega⟩
  obtain ⟨d, b, hrd, hb⟩ : ∃ d b, r = 10 * d + b ∧ b = r % 10 := ⟨r / 10, r % 10, by omega, rfl⟩
  have hb9 : b ≤ 9 := by omega
  have hkb : k % 10 = b := by omega
  rw [hbk, hkb] at h1 h2
  clear hbk hT3 hT10 hTpos hb hTq hkb
  subst hs hrd
  interval_cases q <;> subst hk <;> interval_cases b <;> omega

set_option maxHeartbeats 1000000 in
/-- No multiple `(7 * 10^(m+1) + 1) * k` with `1 ≤ k ≤ 7 * 10^(m+1) + 1` is a palindrome. -/
theorem no_pal (m k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 7 * 10 ^ (m + 1) + 1)
    (h : (Nat.digits 10 ((7 * 10 ^ (m + 1) + 1) * k)).reverse =
      Nat.digits 10 ((7 * 10 ^ (m + 1) + 1) * k)) : False := by
  obtain ⟨T, hT⟩ : ∃ T, T = 10 ^ (m + 1) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = (7 * 10 ^ (m + 1) + 1) * k := ⟨_, rfl⟩
  rw [← hP] at h
  rw [← hT] at hk2
  obtain ⟨L, hL⟩ : ∃ L, L = (Nat.digits 10 P).length := ⟨_, rfl⟩
  have hTV : T = 10 * 10 ^ m := by rw [hT, pow_succ]; ring
  have hT3 : T % 3 = 1 := by rw [hT, Nat.pow_mod]; norm_num
  have hTpos : 0 < T := by rw [hT]; positivity
  have hT10 : T % 10 = 0 := by omega
  have hTge : 10 ≤ T := by
    have : 1 ≤ 10 ^ m := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hPe : P = k + 7 * k * T := by rw [hP, hT]; ring
  have hkT1 : T ≤ k * T := Nat.le_mul_of_pos_left T hk1
  have hPe' : P = k + 7 * (k * T) := by rw [hPe]; ring
  have hPpos : P ≠ 0 := by omega
  have hlt : P < 10 ^ L := by rw [hL]; exact Nat.lt_base_pow_length_digits (by norm_num)
  have hge : 10 ^ L ≤ 10 * P := by
    rw [hL]; exact Nat.base_pow_length_digits_le 10 P (by norm_num) hPpos
  have hLm : m + 2 ≤ L := by
    by_contra hc
    have h1 : L ≤ m + 1 := by omega
    have h2 : 10 ^ L ≤ T := by rw [hT]; exact Nat.pow_le_pow_right (by norm_num) h1
    omega
  obtain ⟨e, he⟩ : ∃ e, L = m + 2 + e := ⟨L - (m + 2), by omega⟩
  obtain ⟨U, hU⟩ : ∃ U, U = 10 ^ e := ⟨_, rfl⟩
  have hUpos : 0 < U := by rw [hU]; positivity
  have hLpow : 10 ^ L = 10 * (T * U) := by rw [he, hT, hU]; ring
  have hL1 : 10 ^ (L - 1) = T * U := by
    have h1 : L - 1 = (m + 1) + e := by omega
    rw [h1, pow_add, hT, hU]
  have hTUle : T * U ≤ P := by omega
  have hPlt : P < 10 * (T * U) := by omega
  have hH : P / T = k / T + 7 * k := by
    rw [hPe]; exact Nat.add_mul_div_right k (7 * k) hTpos
  have hHlo : U ≤ P / T := by
    rw [Nat.le_div_iff_mul_le hTpos, Nat.mul_comm]; exact hTUle
  have hHhi : P / T < 10 * U := by
    rw [Nat.div_lt_iff_lt_mul hTpos]
    have : 10 * U * T = 10 * (T * U) := by ring
    omega
  have hm0 := mirror P h 0 (by rw [← hL]; omega)
  have hmm := mirror P h (m + 1) (by rw [← hL]; omega)
  rw [← hL] at hm0 hmm
  simp only [pow_zero, Nat.div_one, Nat.sub_zero] at hm0
  rw [hL1, ← Nat.div_div_eq_div_mul] at hm0
  have hem : L - 1 - (m + 1) = e := by omega
  rw [hem, ← hU, ← hT] at hmm
  have hb10 : P / T / U < 10 := (Nat.div_lt_iff_lt_mul hUpos).2 hHhi
  rw [Nat.mod_eq_of_lt hb10] at hm0
  have hPk10 : P % 10 = k % 10 := by
    have : P = k + 70 * (k * 10 ^ m) := by rw [hPe, hTV]; ring
    omega
  have hbk : P / T / U = k % 10 := by omega
  have htb := top_bot P h (m + 1) (by rw [← hL]; omega)
  rw [← hL, ← hT] at htb
  have hPmodT : P % T = k % T := by
    rw [hPe]; exact Nat.add_mul_mod_self_right k (7 * k) T
  rw [hPmodT] at htb
  have hLe : L - (m + 1) = e + 1 := by omega
  rw [hLe] at htb
  clear hm0 hPk10 hb10 hem hLe hPmodT hLpow hL1 hTUle hPlt hlt hge hLm hPpos hPe' hkT1 hL he h hP
  by_cases hkT : k < T
  · have hq0 : k / T = 0 := Nat.div_eq_of_lt hkT
    rw [hq0, Nat.zero_add] at hH
    rw [hH] at hHlo hHhi hmm hbk
    by_cases hem' : e ≤ m
    · obtain ⟨V, hV⟩ : ∃ V, V = 10 ^ (m - e) := ⟨_, rfl⟩
      have hTU : T = (10 * V) * U := by
        have h1 : m + 1 = 1 + (m - e) + e := by omega
        rw [hT, hU, hV, h1, pow_add, pow_add]; ring
      have hPU : P = k + (70 * (k * V)) * U := by rw [hPe, hTU]; ring
      have hPdivU : P / U = k / U + 70 * (k * V) := by
        rw [hPU]; exact Nat.add_mul_div_right k (70 * (k * V)) hUpos
      rw [hPdivU] at hmm
      exact A1 k U (k * V) hUpos hHlo hHhi hmm hbk
    · have heq : e = m + 1 := by
        by_contra hne
        have h2 : m + 2 ≤ e := by omega
        have h3 : 10 ^ (m + 2) ≤ 10 ^ e := Nat.pow_le_pow_right (by norm_num) h2
        have h4 : 10 ^ (m + 2) = 10 * T := by rw [hT]; ring
        rw [← hU] at h3
        omega
      have hUT : U = T := by rw [hU, hT, heq]
      have h5 : 10 ^ (e + 1) = T * 10 := by rw [heq, hT]; ring
      rw [h5, ← Nat.div_div_eq_div_mul, hH, Nat.mod_eq_of_lt hkT] at htb
      rw [hUT] at hbk hHlo
      exact A2 k T hTpos hkT hHlo htb hbk
  · have hkT' : T ≤ k := Nat.le_of_not_lt hkT
    obtain ⟨q, hq⟩ : ∃ q, q = k / T := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, r = k % T := ⟨_, rfl⟩
    have hdm : T * q + r = k := by rw [hq, hr]; exact Nat.div_add_mod k T
    have hrT : r < T := by rw [hr]; exact Nat.mod_lt k hTpos
    have hq1 : 1 ≤ q := by rw [hq]; exact (Nat.le_div_iff_mul_le hTpos).2 (by omega)
    have hq7 : q ≤ 7 := by
      have : k / T < 8 := (Nat.div_lt_iff_lt_mul hTpos).2 (by omega)
      omega
    rw [← hq] at hH
    rw [← hr] at htb
    rw [hH] at hHlo hHhi hmm hbk
    have hqT1 : T ≤ T * q := Nat.le_mul_of_pos_right T hq1
    have hqT7 : T * q ≤ T * 7 := Nat.mul_le_mul_left T hq7
    have he1 : m + 1 ≤ e := by
      by_contra hc
      have h1 : e + 1 ≤ m + 1 := by omega
      have h2 : 10 ^ (e + 1) ≤ 10 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) h1
      have h3 : 10 ^ (e + 1) = 10 * U := by rw [hU]; ring
      rw [← hT] at h2
      omega
    have he2 : e ≤ m + 2 := by
      by_contra hc
      have h1 : m + 3 ≤ e := by omega
      have h2 : 10 ^ (m + 3) ≤ 10 ^ e := Nat.pow_le_pow_right (by norm_num) h1
      have h3 : 10 ^ (m + 3) = 100 * T := by rw [hT]; ring
      rw [← hU] at h2
      omega
    have hcases : e = m + 1 ∨ e = m + 2 := by omega
    rcases hcases with heq | heq
    · have hUT : U = T := by rw [hU, hT, heq]
      have h5 : 10 ^ (e + 1) = T * 10 := by rw [heq, hT]; ring
      rw [h5, ← Nat.div_div_eq_div_mul, hH] at htb
      rw [hUT] at hHhi hbk
      have hqeq : q = 1 := q_one T q r k hq1 hdm hHhi
      subst hqeq
      rw [Nat.mul_one] at hdm
      exact A3 T r k hT3 hT10 hTpos hdm hrT hHhi htb hbk
    · have hUT : U = 10 * T := by rw [hU, hT, heq]; ring
      have h5 : 10 ^ (e + 1) = T * 100 := by rw [heq, hT]; ring
      rw [h5, ← Nat.div_div_eq_div_mul, hH] at htb
      have h6 : P / U = P / T / 10 := by
        rw [hUT, Nat.mul_comm, Nat.div_div_eq_div_mul]
      rw [h6, hH] at hmm
      rw [hUT] at hbk hHlo
      exact A4 T q r k hT3 hT10 hq1 hq7 hdm hrT hHlo htb hmm hbk

/-- The numbers `7 * 10^(m+1) + 1` are terms of A083476 and are not divisible by 10. -/
theorem family_mem (m : ℕ) :
    OMA.S_oeis_a083476.IsA083476 (7 * 10 ^ (m + 1) + 1) ∧ ¬ 10 ∣ (7 * 10 ^ (m + 1) + 1) := by
  refine ⟨?_, ?_⟩
  · unfold OMA.S_oeis_a083476.IsA083476 OMA.S_oeis_a083476.a083475
    refine ⟨Nat.le_add_left 1 _, ?_⟩
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k hk hpal
    rw [Finset.mem_Icc] at hk
    exact no_pal m k hk.1 hk.2 hpal
  · intro hdvd
    have h1 : 7 * 10 ^ (m + 1) + 1 = 10 * (7 * 10 ^ m) + 1 := by rw [pow_succ]; ring
    omega

/-- The set of terms of A083476 that are not divisible by 10 is infinite. -/
theorem not_finite :
    ¬ ({n : ℕ | OMA.S_oeis_a083476.IsA083476 n ∧ ¬ 10 ∣ n}.Finite) := by
  have hinf : {n : ℕ | OMA.S_oeis_a083476.IsA083476 n ∧ ¬ 10 ∣ n}.Infinite := by
    apply Set.infinite_of_injective_forall_mem (f := fun m : ℕ => 7 * 10 ^ (m + 1) + 1)
    · intro a b hab
      have h1 : 10 ^ (a + 1) = 10 ^ (b + 1) := by
        have h2 : 7 * 10 ^ (a + 1) + 1 = 7 * 10 ^ (b + 1) + 1 := hab
        omega
      have h3 : a + 1 = b + 1 := Nat.pow_right_injective (le_refl 2 |>.trans (by norm_num)) h1
      omega
    · intro m
      exact family_mem m
  exact hinf

end B5pal

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a083476.main) := B5pal.not_finite
