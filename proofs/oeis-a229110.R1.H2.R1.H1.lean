import OMAReductions.R_oeis_a229110_R1_H2_R1
import Mathlib

/-! Step oeis-a229110.R1.H2.R1.H1: for odd `n`, `sigma(n)` is odd exactly when `n` is a square
(all divisors are odd, and the divisors pair up as `d ↔ n / d` except the square root), while
`k * n` has the parity of `k`; so `IsSquare n ↔ Even k` rules out `sigma(n) = k * n`. -/

namespace OMA.A229110Parity

lemma sigmaFun_eq (n : ℕ) (hn : 0 < n) :
    OMA.S_oeis_a229110.sigmaFun n = ∑ d ∈ n.divisors, d := by
  unfold OMA.S_oeis_a229110.sigmaFun
  congr 1
  ext d
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨Nat.dvd_of_mod_eq_zero h3, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos h1 hn, Nat.le_of_dvd hn h1⟩, Nat.mod_eq_zero_of_dvd h1⟩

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
    OMA.S_oeis_a229110.sigmaFun n % 2 = 1 ↔ IsSquare n := by
  have hpos : 0 < n := hn.pos
  rw [sigmaFun_eq n hpos, sum_mod_two_odd n hn, card_divisors_mod_two n hpos]
  split_ifs with h <;> simp [h]

end OMA.A229110Parity

theorem OMA.solution : OMA.R_oeis_a229110_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a229110_R1_H2_R1.H1
  intro n k hn _ hiff heq
  have hs := OMA.A229110Parity.sigma_odd_iff n hn
  rw [heq] at hs
  have hno : n % 2 = 1 := Nat.odd_iff.mp hn
  rcases Nat.even_or_odd k with he | ho
  · have hk : k % 2 = 0 := Nat.even_iff.mp he
    have : k * n % 2 = 0 := by rw [Nat.mul_mod, hk]; simp
    have hsq := hiff.mpr he
    have := hs.mpr hsq
    omega
  · have hk : k % 2 = 1 := Nat.odd_iff.mp ho
    have h1 : k * n % 2 = 1 := by rw [Nat.mul_mod, hk, hno]
    have hsq := hs.mp h1
    exact (Nat.not_even_iff_odd.mpr ho) (hiff.mp hsq)
