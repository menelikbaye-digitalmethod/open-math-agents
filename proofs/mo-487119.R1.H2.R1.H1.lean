import OMAReductions.R_mo_487119_R1_H2_R1

namespace OMA.PrimeWindow

open OMA.S_mo_487119

def step (k : ℕ) (s : ℕ × ℕ) (j : ℕ) : ℕ × ℕ :=
  (s.1 + Nat.gcd (s.1 + s.2) (s.1 - k + (j + 1)),
   s.2 + Nat.gcd (s.1 + k - (j + 1)) (s.2 + (j + 1) - 1))

def state (k j : ℕ) : ℕ × ℕ :=
  (List.range j).foldl (step k) (k, 1)

lemma state_zero (k : ℕ) : state k 0 = (k, 1) := rfl

lemma state_succ (k j : ℕ) : state k (j + 1) = step k (state k j) j := by
  simp [state, List.range_succ, List.foldl_append]

lemma snd_step (k j : ℕ) : (state k (j + 1)).2 =
    (state k j).2 + Nat.gcd ((state k j).1 + k - (j + 1)) ((state k j).2 + j) := by
  rw [state_succ]
  simp [step, ← Nat.add_assoc]

lemma snd_bound (k j : ℕ) : j + 1 ≤ (state k j).2 := by
  induction j with
  | zero => exact le_refl _
  | succ j ih =>
    rw [snd_step]
    have h := Nat.gcd_pos_of_pos_right ((state k j).1 + k - (j + 1))
      (show 0 < (state k j).2 + j by omega)
    omega

lemma snd_prefix (k m : ℕ) (hm : (state k m).2 = m + 1) :
    ∀ j ≤ m, (state k j).2 = j + 1 := by
  induction m with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    rfl
  | succ m ih =>
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · exact hm
    · apply ih _ j (by omega)
      have hlow := snd_bound k m
      have hpos := Nat.gcd_pos_of_pos_right ((state k m).1 + k - (m + 1))
        (show 0 < (state k m).2 + m by omega)
      rw [snd_step] at hm
      omega

lemma fst_shape {k : ℕ} (odd : k % 2 = 1) (prime : k.Prime)
    (hb : ∀ j ≤ k - 1, (state k j).2 = j + 1) (j : ℕ) (hj : j ≤ k - 1) :
    (state k j).1 = if 2 * j < k then k + j else 2 * k + j - 1 := by
  have hk := prime.two_le
  induction j with
  | zero => simp [state_zero, show 0 < k by omega]
  | succ j ih =>
    have hj' : j < k - 1 := by omega
    have ha := ih (by omega)
    rw [state_succ]
    change (state k j).1 + Nat.gcd ((state k j).1 + (state k j).2)
      ((state k j).1 - k + (j + 1)) = _
    rw [hb j (by omega), ha]
    by_cases h : 2 * j < k
    · rw [if_pos h]
      rw [show k + j + (j + 1) = k + (2 * j + 1) by omega,
          show k + j - k + (j + 1) = 2 * j + 1 by omega, Nat.gcd_add_self_left]
      by_cases he : 2 * j + 1 = k
      · rw [he, Nat.gcd_self, if_neg (by omega)]
        omega
      · have hd : ¬ k ∣ 2 * j + 1 := fun hd =>
          (by have := Nat.le_of_dvd (by omega : 0 < 2 * j + 1) hd; omega)
        rw [(prime.coprime_iff_not_dvd.mpr hd).gcd_eq_one, if_pos (by omega)]
        omega
    · rw [if_neg h, if_neg (by omega)]
      rw [show 2 * k + j - 1 + (j + 1) = k + (2 * j + k) by omega,
          show 2 * k + j - 1 - k + (j + 1) = 2 * j + k by omega,
          Nat.gcd_add_self_left, Nat.gcd_add_self_right]
      have hd : ¬ k ∣ 2 * j := by
        intro hd
        rcases prime.dvd_mul.mp hd with hd | hd
        · have := Nat.le_of_dvd (by decide : 0 < 2) hd
          omega
        · have := Nat.le_of_dvd (by omega : 0 < j) hd
          omega
      rw [(prime.coprime_iff_not_dvd.mpr hd).gcd_eq_one]
      omega

lemma window {k : ℕ} (odd : k % 2 = 1) (prime : k.Prime)
    (fin : finalB k = k) (j : ℕ) (hj : j < k - 1) :
    Nat.gcd (if 2 * j < k then 2 * k - 1 else 3 * k - 2) (2 * j + 1) = 1 := by
  have hk := prime.two_le
  change (state k (k - 1)).2 = k at fin
  have hb := snd_prefix k (k - 1) (by rw [fin]; omega)
  have hs := snd_step k j
  rw [hb (j + 1) (by omega), hb j (by omega), fst_shape odd prime hb j (by omega)] at hs
  rw [show j + 1 + j = 2 * j + 1 by omega] at hs
  split_ifs at hs ⊢ with h
  · rw [show k + j + k - (j + 1) = 2 * k - 1 by omega] at hs
    omega
  · rw [show 2 * k + j - 1 + k - (j + 1) = 3 * k - 2 by omega] at hs
    omega

lemma odd_factor {p n : ℕ} (hp : p.Prime) (hn : n % 2 = 1) (hd : p ∣ n) : p % 2 = 1 := by
  rcases hp.eq_two_or_odd with rfl | h
  · omega
  · exact h

lemma first_prime {k : ℕ} (odd : k % 2 = 1) (prime : k.Prime) (fin : finalB k = k) :
    (2 * k - 1).Prime := by
  have hk := prime.two_le
  by_contra hn
  let p := (2 * k - 1).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ 2 * k - 1 := Nat.minFac_dvd _
  have ho := odd_factor hp (by omega) hd
  have hs : p ^ 2 ≤ 2 * k - 1 := Nat.minFac_sq_le_self (by omega) hn
  have h2 := hp.two_le
  have hmul := Nat.mul_le_mul_right p h2
  rw [sq] at hs
  have hlt : p < k := by omega
  have hw := window odd prime fin (p / 2) (by omega)
  rw [if_pos (by omega), show 2 * (p / 2) + 1 = p by omega] at hw
  have hc := Nat.dvd_gcd hd (dvd_refl p)
  rw [hw, Nat.dvd_one] at hc
  omega

lemma odd_multiple {k p : ℕ} (hp : 0 < p) (ho : p % 2 = 1) :
    ∃ m, k < m ∧ m ≤ k + 2 * p ∧ m % 2 = 1 ∧ p ∣ m := by
  let q := k / p
  have hq : q * p ≤ k := Nat.div_mul_le_self _ _
  have hnext : k < (q + 1) * p := by
    have hmod := Nat.mod_lt k hp
    have hdiv := Nat.mod_add_div k p
    dsimp [q]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (k / p)]
    omega
  by_cases h : q % 2 = 0
  · refine ⟨(q + 1) * p, hnext, ?_, ?_, dvd_mul_left _ _⟩
    · rw [Nat.add_mul, Nat.one_mul]
      omega
    · rw [Nat.mul_mod, ho, show (q + 1) % 2 = 1 by omega]
  · refine ⟨(q + 2) * p, ?_, ?_, ?_, dvd_mul_left _ _⟩
    · rw [Nat.add_mul, Nat.one_mul] at hnext
      rw [Nat.add_mul]
      omega
    · rw [Nat.add_mul]
      omega
    · rw [Nat.mul_mod, ho, show (q + 2) % 2 = 1 by omega]

lemma second_prime {k : ℕ} (hk : 23 ≤ k) (odd : k % 2 = 1) (prime : k.Prime)
    (fin : finalB k = k) : (3 * k - 2).Prime := by
  by_contra hn
  let p := (3 * k - 2).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ 3 * k - 2 := Nat.minFac_dvd _
  have ho := odd_factor hp (by omega) hd
  have hs : p ^ 2 ≤ 3 * k - 2 := Nat.minFac_sq_le_self (by omega) hn
  have hlen : 2 * p + 3 ≤ k := by
    by_cases h : 8 ≤ p
    · have := Nat.mul_le_mul_right p h
      rw [sq] at hs
      omega
    · omega
  obtain ⟨m, hm, htop, hmOdd, hmDiv⟩ := odd_multiple (k := k) hp.pos ho
  have hw := window odd prime fin (m / 2) (by omega)
  rw [if_neg (by omega), show 2 * (m / 2) + 1 = m by omega] at hw
  have hc := Nat.dvd_gcd hd hmDiv
  rw [hw, Nat.dvd_one] at hc
  exact hp.ne_one hc

end OMA.PrimeWindow

theorem OMA.solution : OMA.R_mo_487119_R1_H2_R1.H1 := by
  intro k odd prime fin
  by_cases hk : 23 ≤ k
  · exact ⟨OMA.PrimeWindow.first_prime odd prime fin, OMA.PrimeWindow.second_prime hk odd prime fin⟩
  · have hs : ∀ n : Fin 23, n.val % 2 = 1 → n.val.Prime → OMA.S_mo_487119.finalB n.val = n.val →
        (2 * n.val - 1).Prime ∧ (3 * n.val - 2).Prime := by decide
    exact hs ⟨k, by omega⟩ odd prime fin
