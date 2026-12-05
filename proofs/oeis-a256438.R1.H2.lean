import OMAReductions.R_oeis_a256438_R1
import Mathlib

/-! Step oeis-a256438.R1.H2 (a theorem of Kanold): an odd non-square `n` is not superperfect.
For odd non-square `n`, `sigma n` is even (the divisors are odd and pair up as `d, n / d`),
so `sigma n = 2^k * u` with `k ≥ 1`, `u` odd, and `sigma (sigma n) = M * sigma u` with
`M = 2^(k+1) - 1 ≥ 3` odd. From `M * sigma u = 2 * n`: `M ∣ n`, say `n = M * c`, and
`sigma u = 2 * c`, so `u ≠ 1`. As `c` is a proper divisor of `n`,
`2^k * u = sigma n ≥ n + c = 2^(k+1) * c = 2^k * sigma u > 2^k * u`, a contradiction. -/

open ArithmeticFunction

-- The lemmas sigma_ge_add and sigma_two_pow used below are those of reductions/oeis-a256438.R1.lean,
-- used through the import on line 1 (not restated here).
open OMA.R_oeis_a256438_R1 (sigma_ge_add sigma_two_pow)

namespace OMA.A256438H2

lemma sum_mod_two_odd (n : ℕ) (hn : Odd n) :
    (∑ d ∈ n.divisors, d) % 2 = n.divisors.card % 2 := by
  rw [Finset.sum_nat_mod, Finset.card_eq_sum_ones, Finset.sum_nat_mod (s := n.divisors)]
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hdo : Odd d := Odd.of_dvd_nat hn hdvd
  rw [Nat.odd_iff.mp hdo]

lemma card_small_eq_card_large (n : ℕ) (hn : 0 < n) :
    (n.divisors.filter (fun d => d * d < n)).card =
      (n.divisors.filter (fun d => n < d * d)).card := by
  apply Finset.card_bij' (fun d _ => n / d) (fun d _ => n / d)
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
    obtain ⟨⟨hdvd, -⟩, hlt⟩ := hd
    obtain ⟨e, rfl⟩ := hdvd
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    rw [Nat.mul_div_cancel_left e hd0]
    refine ⟨⟨Dvd.intro_left d rfl, by omega⟩, ?_⟩
    have hde : d < e := by
      by_contra h
      push Not at h
      have : d * e ≤ d * d := Nat.mul_le_mul_left d h
      omega
    calc d * e < e * e := Nat.mul_lt_mul_of_pos_right hde (by omega)
      _ = e * e := rfl
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
    obtain ⟨⟨hdvd, -⟩, hlt⟩ := hd
    obtain ⟨e, rfl⟩ := hdvd
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    rw [Nat.mul_div_cancel_left e hd0]
    refine ⟨⟨Dvd.intro_left d rfl, by omega⟩, ?_⟩
    have hde : e < d := by
      by_contra h
      push Not at h
      have : d * d ≤ d * e := Nat.mul_le_mul_left d h
      omega
    have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    calc e * e < d * e := Nat.mul_lt_mul_of_pos_right hde he0
      _ = d * e := rfl
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    exact Nat.div_div_self hd.1.1 (by omega)
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    exact Nat.div_div_self hd.1.1 (by omega)

lemma card_eq_filter_eq (n : ℕ) (hn : 0 < n) :
    (n.divisors.filter (fun d => d * d = n)).card = if IsSquare n then 1 else 0 := by
  split_ifs with h
  · obtain ⟨r, rfl⟩ := h
    rw [Finset.card_eq_one]
    refine ⟨r, ?_⟩
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hd⟩
      exact Nat.mul_self_inj.mp hd
    · rintro rfl
      exact ⟨⟨Dvd.intro _ rfl, by omega⟩, rfl⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro d _ hd
    exact h ⟨d, hd.symm⟩

lemma card_divisors_mod_two (n : ℕ) (hn : 0 < n) :
    n.divisors.card % 2 = if IsSquare n then 1 else 0 := by
  have h1 := Finset.card_filter_add_card_filter_not
    (s := n.divisors) (fun d => d * d < n)
  have h2 := Finset.card_filter_add_card_filter_not
    (s := n.divisors.filter (fun d => ¬ d * d < n)) (fun d => d * d = n)
  rw [Finset.filter_filter, Finset.filter_filter] at h2
  have e1 : n.divisors.filter (fun d => ¬ d * d < n ∧ d * d = n) =
      n.divisors.filter (fun d => d * d = n) := by
    apply Finset.filter_congr
    intro d _
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by omega, h⟩
  have e2 : n.divisors.filter (fun d => ¬ d * d < n ∧ ¬ d * d = n) =
      n.divisors.filter (fun d => n < d * d) := by
    apply Finset.filter_congr
    intro d _
    omega
  rw [e1, e2] at h2
  have h3 := card_small_eq_card_large n hn
  have h4 := card_eq_filter_eq n hn
  split_ifs at h4 with hs <;> simp [hs] <;> omega

lemma sigma_odd_iff (n : ℕ) (hn : Odd n) :
    sigma 1 n % 2 = 1 ↔ IsSquare n := by
  have hpos : 0 < n := hn.pos
  rw [sigma_one_apply, sum_mod_two_odd n hn, card_divisors_mod_two n hpos]
  split_ifs with h <;> simp [h]

theorem odd_nonsquare_not_superperfect (n : ℕ) (hn : Odd n) (hsq : ¬ IsSquare n) :
    sigma 1 (sigma 1 n) ≠ 2 * n := by
  intro heq
  have hnpos : 0 < n := hn.pos
  have hev : sigma 1 n % 2 = 0 := by
    have := (sigma_odd_iff n hn).not.mpr hsq
    omega
  have hs0 : sigma 1 n ≠ 0 := by
    have := sigma_ge_add n 1 hnpos.ne' (one_dvd n)
    by_cases h1 : 1 = n
    · subst h1; exact absurd ⟨1, rfl⟩ hsq
    · have := this h1; omega
  obtain ⟨k, u, hu, hsu⟩ := Nat.exists_eq_two_pow_mul_odd hs0
  have hk : k ≠ 0 := by
    rintro rfl
    rw [hsu, pow_zero, one_mul] at hev
    exact absurd (Nat.odd_iff.mp hu) (by omega)
  have hcop : Nat.Coprime (2 ^ k) u := Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hu)
  have hM : sigma 1 (sigma 1 n) = (2 ^ (k + 1) - 1) * sigma 1 u := by
    rw [hsu, isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_two_pow]
  set M := 2 ^ (k + 1) - 1 with hMdef
  have h2k : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_iff_ne_zero.mpr hk)
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have hM3 : 3 ≤ M := by omega
  have hModd : M % 2 = 1 := by omega
  rw [hM] at heq
  -- M divides n
  have hMn : M ∣ n := by
    have h2 : M ∣ 2 * n := ⟨sigma 1 u, heq.symm⟩
    have hc : Nat.Coprime M 2 := by
      rw [Nat.coprime_two_right]; exact Nat.odd_iff.mpr hModd
    exact hc.dvd_of_dvd_mul_left h2
  obtain ⟨c, hc⟩ := hMn
  have hcpos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h; omega
    · exact h
  have hsig : sigma 1 u = 2 * c := by
    have : M * sigma 1 u = M * (2 * c) := by rw [heq, hc]; ring
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have hu1 : u ≠ 1 := by
    rintro rfl
    simp at hsig
    omega
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hsu_gt : u + 1 ≤ sigma 1 u := sigma_ge_add u 1 hu0 (one_dvd u) (Ne.symm hu1)
  -- c is a proper divisor of n
  have hcn : c ≠ n := by
    intro h
    rw [h] at hc
    have : 1 * n < M * n := Nat.mul_lt_mul_of_pos_right (by omega) hnpos
    omega
  have hbig : n + c ≤ sigma 1 n := sigma_ge_add n c hnpos.ne' ⟨M, by rw [hc]; ring⟩ hcn
  -- n + c = 2^(k+1) * c
  have hnc : n + c = 2 ^ (k + 1) * c := by
    rw [hc, hMdef]
    have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega))]
  rw [hnc, hsu, hpow] at hbig
  -- 2 * 2^k * c ≤ 2^k * u, so 2 * c ≤ u
  have h3 : 2 ^ k * (2 * c) ≤ 2 ^ k * u := by
    calc 2 ^ k * (2 * c) = 2 * 2 ^ k * c := by ring
      _ ≤ 2 ^ k * u := hbig
  have h4 : 2 * c ≤ u := Nat.le_of_mul_le_mul_left h3 (by positivity)
  omega

end OMA.A256438H2

theorem OMA.solution : OMA.R_oeis_a256438_R1.H2 := by
  unfold OMA.R_oeis_a256438_R1.H2
  intro n hn hsq
  exact OMA.A256438H2.odd_nonsquare_not_superperfect n hn hsq
