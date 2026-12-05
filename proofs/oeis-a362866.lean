import OMAStatements.S_oeis_a362866
import Mathlib

open OMA.S_oeis_a362866

namespace Z

theorem row (j : ℕ) : rowLen j * (rowLen j + 1) ≤ 2 * j ∧ 2 * j < (rowLen j + 1) * (rowLen j + 2) := by
  unfold rowLen
  have h1 := Nat.sqrt_le' (8 * j + 1)
  have h2 := Nat.lt_succ_sqrt' (8 * j + 1)
  generalize Nat.sqrt (8 * j + 1) = s at h1 h2
  have hs1 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h
      simp at h2
    · exact h
  obtain ⟨r, hr⟩ : ∃ r, r = (s - 1) / 2 := ⟨_, rfl⟩
  rw [← hr]
  have a1 : 2 * r + 1 ≤ s := by omega
  have a2 : s + 1 ≤ 2 * r + 3 := by omega
  have b1 := Nat.mul_le_mul a1 a1
  have b2 := Nat.mul_le_mul a2 a2
  simp only [Nat.succ_eq_add_one] at h2
  constructor <;> nlinarith

theorem le (j i : ℕ) : i ≤ rowLen j ↔ i * (i + 1) ≤ 2 * j := by
  obtain ⟨h1, h2⟩ := row j
  constructor
  · intro h
    have := Nat.mul_le_mul h (Nat.succ_le_succ h)
    linarith
  · intro h
    by_contra hc
    have := Nat.mul_le_mul (show rowLen j + 1 ≤ i by omega) (show rowLen j + 2 ≤ i + 1 by omega)
    linarith

theorem ws (n k : ℕ) : width249223 n (k + 1) =
    width249223 n k + (if (k + 1) % 2 = 1 then 1 else -1) * (T237048 n (k + 1) : ℤ) := by
  unfold width249223
  rw [Finset.sum_Icc_succ_top (by omega)]

theorem T01 (n k : ℕ) : T237048 n k = 0 ∨ T237048 n k = 1 := by
  unfold T237048
  split_ifs <;> simp

theorem tv (n : ℕ) (h : 10 ≤ n) : T237048 n 1 = 1 ∧ (T237048 n 2 = 1 ↔ n % 2 = 1) ∧
    (T237048 n 3 = 1 ↔ n % 3 = 0) ∧ (T237048 n 4 = 1 ↔ n % 4 = 2) := by
  unfold T237048
  norm_num
  refine ⟨by omega, ?_, ?_, ?_⟩ <;> omega

theorem w (n : ℕ) (h : 10 ≤ n) : width249223 n 1 = 1 ∧
    width249223 n 2 = 1 - T237048 n 2 ∧ width249223 n 3 = 1 - T237048 n 2 + T237048 n 3 ∧
    width249223 n 4 = 1 - T237048 n 2 + T237048 n 3 - T237048 n 4 := by
  have w0 : width249223 n 0 = 0 := by simp [width249223]
  have := ws n 0
  have := ws n 1
  have := ws n 2
  have := ws n 3
  norm_num at *
  rw [(tv n h).1] at *
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem key (n : ℕ) : isTwoOctagons n ↔
    10 ≤ n ∧ n % 4 = 2 ∧ n % 3 ≠ 0 ∧ ∀ k, 5 ≤ k → k ≤ rowLen n → T237048 n k = 0 := by
  have h4 : 4 ≤ rowLen n ↔ 10 ≤ n := by
    rw [le]
    omega
  unfold isTwoOctagons
  rw [h4]
  constructor
  · rintro ⟨h, hp, hz⟩
    obtain ⟨w1, w2, w3, w4⟩ := w n h
    have t := tv n h
    have p2 := hp 2 (by decide)
    have z4 := hz 4 (Finset.mem_Icc.mpr ⟨le_rfl, h4.mpr h⟩)
    rcases T01 n 2 with a | a <;> rcases T01 n 3 with b | b <;> rcases T01 n 4 with c | c <;>
      rw [a] at w2 w4 t <;> rw [b] at w4 t <;> rw [c] at w4 t <;> norm_num at w2 w4 t z4 p2 <;>
      try omega
    refine ⟨h, by omega, by omega, fun k hk hkr => ?_⟩
    have e := ws n (k - 1)
    rw [show k - 1 + 1 = k from by omega, hz k (Finset.mem_Icc.mpr ⟨by omega, hkr⟩),
      hz (k - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)] at e
    rcases T01 n k with c | c
    · exact c
    · rw [c] at e
      split_ifs at e <;> norm_num at e
  · rintro ⟨h, h2, h3, hr⟩
    obtain ⟨w1, w2, w3, w4⟩ := w n h
    obtain ⟨-, t2, t3, t4⟩ := tv n h
    have a : T237048 n 2 = 0 := by rcases T01 n 2 with a | a <;> [exact a; omega]
    have b : T237048 n 3 = 0 := by rcases T01 n 3 with a | a <;> [exact a; omega]
    have c : T237048 n 4 = 1 := t4.mpr h2
    rw [a] at w2 w3 w4
    rw [b] at w3 w4
    rw [c] at w4
    norm_num at w2 w3 w4
    refine ⟨h, fun k hk => ?_, fun k hk => ?_⟩
    · obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
      interval_cases k <;> omega
    · rw [Finset.mem_Icc] at hk
      induction k, hk.1 using Nat.le_induction with
      | base => exact w4
      | succ k hk4 ih =>
        rw [ws, ih (by omega), hr (k + 1) (by omega) hk.2]
        simp

theorem nd (p d : ℕ) (hp : p.Prime) (h : d ∣ 2 * p) (h3 : 3 ≤ d) (hd : d < p) : False := by
  obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp h
  rcases (Nat.dvd_prime Nat.prime_two).mp ha with rfl | rfl <;>
    rcases (Nat.dvd_prime hp).mp hb with rfl | rfl <;> omega

/-- `T n k = 1` gives a divisor `k` (odd `k`) or `k / 2` (even `k`) of `n`. -/
theorem dv (n k : ℕ) (h : T237048 n k = 1) : (k % 2 = 1 → k ∣ n) ∧ (k % 2 = 0 → k / 2 ∣ n) := by
  unfold T237048 at h
  split_ifs at h with c
  obtain ⟨h1, h2, q, hq⟩ := c
  refine ⟨fun ho => ?_, fun he => ?_⟩
  · obtain ⟨r, rfl⟩ : ∃ r, k = 2 * r + 1 := ⟨k / 2, by omega⟩
    rw [show (2 * r + 1) * (2 * r + 1 - 1) / 2 = (2 * r + 1) * r from by
      rw [Nat.add_sub_cancel, show (2 * r + 1) * (2 * r) = 2 * ((2 * r + 1) * r) from by ring]
      omega] at hq
    rw [show (2 * r + 1) * (2 * r + 1 + 1) / 2 = (2 * r + 1) * (r + 1) from by
      rw [show (2 * r + 1) * (2 * r + 1 + 1) = 2 * ((2 * r + 1) * (r + 1)) from by ring]
      omega] at h2
    have : (2 * r + 1) * r ≤ n := le_trans (Nat.mul_le_mul_left _ (by omega)) h2
    rw [show n = (2 * r + 1) * q + (2 * r + 1) * r from by omega]
    exact Dvd.dvd.add (Dvd.intro _ rfl) (Dvd.intro _ rfl)
  · obtain ⟨r, rfl⟩ : ∃ r, k = 2 * r := ⟨k / 2, by omega⟩
    rw [show 2 * r * (2 * r - 1) / 2 = r * (2 * r - 1) from by
      rw [show 2 * r * (2 * r - 1) = 2 * (r * (2 * r - 1)) from by ring]
      omega] at hq
    rw [show 2 * r * (2 * r + 1) / 2 = r * (2 * r + 1) from by
      rw [show 2 * r * (2 * r + 1) = 2 * (r * (2 * r + 1)) from by ring]
      omega] at h2
    have : r * (2 * r - 1) ≤ n := le_trans (Nat.mul_le_mul_left _ (by omega)) h2
    rw [show 2 * r / 2 = r from by omega, show n = 2 * r * q + r * (2 * r - 1) from by omega]
    exact Dvd.dvd.add (Dvd.intro (2 * q) (by ring)) (Dvd.intro _ rfl)

end Z

theorem OMA.solution : type_of% @OMA.S_oeis_a362866.main := by
  have c2 : ∀ n, isTwoOctagons n ↔ ∃ p : ℕ, Nat.Prime p ∧ 3 < p ∧ n = 2 * p := by
    intro n
    rw [Z.key]
    constructor
    · rintro ⟨h, h2, h3, hr⟩
      refine ⟨n / 2, ?_, by omega, by omega⟩
      by_contra hp
      have hm1 : n / 2 ≠ 1 := by omega
      have a1 := Nat.minFac_dvd (n / 2)
      have a2 := Nat.minFac_sq_le_self (by omega : 0 < n / 2) hp
      have a3 := Nat.minFac_prime hm1
      have a4 : (n / 2).minFac % 2 = 1 := by
        rcases a3.eq_two_or_odd with e | e
        · rw [e] at a1
          omega
        · exact e
      have a5 : (n / 2).minFac ≠ 3 := fun e => by
        rw [e] at a1
        omega
      have a6 : 5 ≤ (n / 2).minFac := by
        have := a3.two_le
        omega
      have a7 := Nat.minFac_le (by omega : 0 < n / 2)
      have hb : (n / 2).minFac * ((n / 2).minFac + 1) ≤ 2 * n := by
        rw [pow_two] at a2
        have : (n / 2).minFac * ((n / 2).minFac + 1) = (n / 2).minFac * (n / 2).minFac + (n / 2).minFac :=
          by ring
        omega
      obtain ⟨r, hr'⟩ : ∃ r, (n / 2).minFac = 2 * r + 1 := ⟨(n / 2).minFac / 2, by omega⟩
      have hd : (n / 2).minFac ∣ n := a1.trans (Nat.div_dvd_of_dvd (by omega : 2 ∣ n))
      have hc : 1 ≤ (n / 2).minFac ∧ (n / 2).minFac * ((n / 2).minFac + 1) / 2 ≤ n ∧
          (n / 2).minFac ∣ n - (n / 2).minFac * ((n / 2).minFac - 1) / 2 := by
        refine ⟨by omega, Nat.div_le_of_le_mul (by linarith), ?_⟩
        rw [hr', Nat.add_sub_cancel, show (2 * r + 1) * (2 * r) / 2 = (2 * r + 1) * r from by
          rw [show (2 * r + 1) * (2 * r) = 2 * ((2 * r + 1) * r) from by ring]
          omega]
        rw [hr'] at hd
        exact Nat.dvd_sub hd (Dvd.intro _ rfl)
      have hT := hr _ a6 ((Z.le n _).mpr hb)
      unfold T237048 at hT
      simp [if_pos hc] at hT
    · rintro ⟨p, hp, h3, rfl⟩
      have ho := hp.eq_two_or_odd
      refine ⟨by omega, by omega, fun h => ?_, fun k hk hkr => ?_⟩
      · rcases (Nat.Prime.dvd_mul Nat.prime_three).mp (Nat.dvd_of_mod_eq_zero h) with h' | h'
        · omega
        · exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h') (by omega)
      · have hkp : k < p := by
          have := (Z.le _ k).mp hkr
          by_contra hc
          nlinarith
        rcases Z.T01 (2 * p) k with c | c
        · exact c
        · obtain ⟨d1, d2⟩ := Z.dv _ _ c
          rcases Nat.mod_two_eq_zero_or_one k with e | e
          · exact (Z.nd p (k / 2) hp (d2 e) (by omega) (by omega)).elim
          · exact (Z.nd p k hp (d1 e) (by omega) hkp).elim
  refine ⟨fun n h k hk => ?_, c2⟩
  obtain ⟨hn, h2, h3, -⟩ := (Z.key n).mp h
  obtain ⟨w1, w2, w3, -⟩ := Z.w n hn
  obtain ⟨-, t2, t3, -⟩ := Z.tv n hn
  have a : T237048 n 2 = 0 := by rcases Z.T01 n 2 with a | a <;> [exact a; omega]
  have b : T237048 n 3 = 0 := by rcases Z.T01 n 3 with a | a <;> [exact a; omega]
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
  interval_cases k <;> simp_all
