import OMAStatements.S_oeis_a130540
import Mathlib

namespace A130540P

open Finset OMA.S_oeis_a130540

lemma sumT (n : ℕ) (hn : 1 ≤ n) (P : ℕ → Prop) [DecidablePred P] :
    ∑ k ∈ (Icc 1 n).filter P, T n k = ∑ k ∈ n.divisors.filter P, sigma (n / k) := by
  have hsub : n.divisors.filter P ⊆ (Icc 1 n).filter P := by
    intro k hk
    rw [mem_filter, Nat.mem_divisors] at hk
    rw [mem_filter, mem_Icc]
    exact ⟨⟨Nat.pos_of_dvd_of_pos hk.1.1 hn, Nat.le_of_dvd hn hk.1.1⟩, hk.2⟩
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [mem_filter, Nat.mem_divisors] at hk
    simp [T, hk.1.1]
  · intro k hk hk'
    rw [mem_filter] at hk
    have : ¬ k ∣ n := by
      intro h
      apply hk'
      rw [mem_filter, Nat.mem_divisors]
      exact ⟨⟨h, by omega⟩, hk.2⟩
    simp [T, this]

lemma evenSum (n : ℕ) (hn : 1 ≤ n) (f : ℕ → ℕ) :
    ∑ k ∈ n.divisors.filter (fun k => Even k), f k
      = if Even n then ∑ j ∈ (n / 2).divisors, f (2 * j) else 0 := by
  split_ifs with h
  · obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp h
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    have : (2*m).divisors.filter (fun k => Even k) = m.divisors.image (fun j => 2*j) := by
      ext k
      simp only [mem_filter, Nat.mem_divisors, even_iff_two_dvd, mem_image]
      constructor
      · rintro ⟨⟨hk, -⟩, j, rfl⟩
        exact ⟨j, ⟨(Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hk, by omega⟩, rfl⟩
      · rintro ⟨j, ⟨hj, hm0⟩, rfl⟩
        exact ⟨⟨Nat.mul_dvd_mul_left 2 hj, by omega⟩, ⟨j, rfl⟩⟩
    rw [this, Finset.sum_image]
    intro a _ b _ hab
    simpa using hab
  · apply Finset.sum_eq_zero
    intro k hk
    rw [mem_filter, Nat.mem_divisors] at hk
    exact absurd (hk.2.trans_dvd hk.1.1) h

lemma sigma_eq (n : ℕ) : sigma n = invMoebius (fun m => m) n := rfl

lemma A007429_eq (n : ℕ) : A007429 n = ∑ d ∈ n.divisors, sigma d := rfl

lemma evenT (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ (Icc 1 n).filter (fun k => Even k), T n k
      = if Even n then A007429 (n / 2) else 0 := by
  rw [sumT n hn, evenSum n hn]
  split_ifs with h
  · rw [A007429_eq, ← Nat.sum_div_divisors (n / 2) sigma]
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.div_div_eq_div_mul]
  · rfl

lemma allT (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Icc 1 n, T n k = ∑ d ∈ n.divisors, sigma d := by
  have := sumT n hn (fun _ => True)
  simp only [Finset.filter_true] at this
  rw [this, Nat.sum_div_divisors n sigma]

lemma sigma_split (d : ℕ) (hd : 1 ≤ d) :
    sigma d = A000593 d + 2 * (if Even d then sigma (d / 2) else 0) := by
  unfold sigma A000593
  rw [← Finset.sum_filter_add_sum_filter_not d.divisors (fun k => Odd k) (fun k => k)]
  congr 1
  simp_rw [Nat.not_odd_iff_even]
  rw [evenSum d hd]
  split_ifs with h
  · rw [Finset.mul_sum]
  · rfl

lemma A288417_eq (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, sigma d
      = A288417 n + 2 * (if Even n then A007429 (n / 2) else 0) := by
  have h1 : ∑ d ∈ n.divisors, sigma d
      = ∑ d ∈ n.divisors, (A000593 d + 2 * (if Even d then sigma (d / 2) else 0)) := by
    apply Finset.sum_congr rfl
    intro d hd
    exact sigma_split d (Nat.pos_of_mem_divisors hd)
  rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, evenSum n hn]
  congr 1
  · unfold A288417
    rw [Nat.sum_div_divisors n A000593]
  · congr 1
    split_ifs with h
    · rw [A007429_eq]
      apply Finset.sum_congr rfl
      intro j _
      rw [Nat.mul_div_cancel_left j (by norm_num)]
    · rfl

lemma altT (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Icc 1 n, (-1 : ℤ) ^ (k + 1) * (T n k : ℤ)) = (A288417 n : ℤ) := by
  have h1 : ∀ k : ℕ, (-1 : ℤ) ^ (k + 1) * (T n k : ℤ)
      = (T n k : ℤ) - 2 * (if Even k then (T n k : ℤ) else 0) := by
    intro k
    split_ifs with h
    · rw [Odd.neg_one_pow h.add_one]; ring
    · rw [Even.neg_one_pow (Nat.not_even_iff_odd.1 h).add_one]; ring
  rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_filter]
  have h2 := congrArg (Nat.cast : ℕ → ℤ) (evenT n hn)
  have h3 := congrArg (Nat.cast : ℕ → ℤ) (allT n hn)
  have h4 := congrArg (Nat.cast : ℕ → ℤ) (A288417_eq n hn)
  push_cast at h2 h3 h4
  rw [h2, h3, h4]
  ring

lemma inv_one_sub (d : ℕ) (hd : 1 ≤ d) :
    (1 - (PowerSeries.X : PowerSeries ℚ) ^ d)⁻¹
      = PowerSeries.mk (fun m => if d ∣ m then (1 : ℚ) else 0) := by
  symm
  apply (PowerSeries.eq_inv_iff_mul_eq_one (by simp [show d ≠ 0 by omega])).2
  ext m
  simp only [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hm : m = 0
  · subst m; simp [show d ≠ 0 by omega]
  · by_cases hdm : d ≤ m
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hdm
      simp [show d ≠ 0 by omega]
    · have hnd : ¬ d ∣ m := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hm) (by omega)
      simp [hnd, hdm, hm]

lemma cond_iff (n k : ℕ) (hk : 1 ≤ k) :
    (k ≤ n ∧ 2 * k ∣ n - k) ↔ (k ∣ n ∧ Odd (n / k)) := by
  constructor
  · rintro ⟨h1, c, hc⟩
    have hn : n = k * (2 * c + 1) := by
      have : n = (n - k) + k := by omega
      rw [this, hc]; ring
    refine ⟨⟨_, hn⟩, ?_⟩
    rw [hn, Nat.mul_div_cancel_left _ (by omega)]
    exact ⟨c, rfl⟩
  · rintro ⟨⟨q, rfl⟩, hq⟩
    rw [Nat.mul_div_cancel_left _ (by omega)] at hq
    obtain ⟨c, rfl⟩ := hq
    refine ⟨Nat.le_mul_of_pos_right _ (by omega), c, ?_⟩
    have : k * (2 * c + 1) = 2 * k * c + k := by ring
    rw [this, Nat.add_sub_cancel]

lemma coeff_gf (n N : ℕ) (hn : 1 ≤ n) (hN : n ≤ N) :
    PowerSeries.coeff n (gf N)
      = ((∑ k ∈ n.divisors.filter (fun k => Odd (n / k)), sigma k : ℕ) : ℚ) := by
  unfold gf
  rw [map_sum]
  have h1 : ∀ k ∈ Icc 1 N, PowerSeries.coeff n ((sigma k : ℚ) •
      ((PowerSeries.X : PowerSeries ℚ) ^ k * (1 - PowerSeries.X ^ (2 * k))⁻¹))
      = if (k ∣ n ∧ Odd (n / k)) then (sigma k : ℚ) else 0 := by
    intro k hk
    rw [mem_Icc] at hk
    rw [PowerSeries.coeff_smul, inv_one_sub (2 * k) (by omega), PowerSeries.coeff_X_pow_mul',
      ← if_congr (cond_iff n k hk.1) rfl rfl]
    by_cases h : k ≤ n
    · by_cases h' : 2 * k ∣ n - k <;> simp [h, h', PowerSeries.coeff_mk]
    · simp [h]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
  push_cast
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext k
  simp only [mem_filter, mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨⟨h1, by omega⟩, h2⟩
  · rintro ⟨⟨h1, -⟩, h2⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos h1 hn, (Nat.le_of_dvd hn h1).trans hN⟩, h1, h2⟩

lemma oddT (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ (Icc 1 n).filter (fun k => Odd k), T n k
      = ∑ k ∈ n.divisors.filter (fun k => Odd (n / k)), sigma k := by
  rw [sumT n hn, Finset.sum_filter, Finset.sum_filter,
    ← Nat.sum_div_divisors n (fun k => if Odd k then sigma (n / k) else 0)]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (by omega)]

end A130540P

theorem OMA.solution : type_of% @OMA.S_oeis_a130540.main := by
  intro n hn
  refine ⟨?_, A130540P.evenT n hn, A130540P.altT n hn⟩
  intro N hN
  rw [A130540P.coeff_gf n N hn hN, A130540P.oddT n hn]
