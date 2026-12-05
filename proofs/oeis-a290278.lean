import OMAStatements.S_oeis_a290278
import Mathlib

namespace OMA.P_oeis_a290278

open OMA.S_oeis_a290278

theorem d_step (b q r : ℕ) (hb : 2 ≤ b) (hr : r < b) : d b (b * q + r) = d b q + r := by
  unfold d
  by_cases h : r = 0 ∧ q = 0
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · have h' : r ≠ 0 ∨ q ≠ 0 := by tauto
    rw [add_comm (b * q) r, Nat.digits_add b (by omega) r q hr h']
    simp [add_comm]

theorem d_small (b x : ℕ) (hb : 2 ≤ b) (hx : x < b) : d b x = x := by
  have := d_step b 0 x hb hx
  simpa [d] using this

/-- Complement lemma: for 1 ≤ i ≤ b and x < i * b^t. -/
theorem compl (b i : ℕ) (hb : 2 ≤ b) (hi : 0 < i) (hib : i ≤ b) :
    ∀ t x : ℕ, x < i * b ^ t → d b x + d b (i * b ^ t - 1 - x) = t * (b - 1) + (i - 1) := by
  intro t
  induction t with
  | zero =>
    intro x hx
    simp only [pow_zero, mul_one] at hx ⊢
    rw [d_small b x hb (by omega), d_small b (i - 1 - x) hb (by omega)]
    omega
  | succ t ih =>
    intro x hx
    have hxq : x / b < i * b ^ t := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      calc x < i * b ^ (t + 1) := hx
        _ = i * b ^ t * b := by ring
    have hr : x % b < b := Nat.mod_lt _ (by omega)
    have hx' : x = b * (x / b) + x % b := (Nat.div_add_mod x b).symm
    have hc : i * b ^ (t + 1) - 1 - x = b * (i * b ^ t - 1 - x / b) + (b - 1 - x % b) := by
      have e : i * b ^ (t + 1) = b * (i * b ^ t) := by ring
      rw [e]
      obtain ⟨w, hw⟩ : ∃ w, i * b ^ t = x / b + 1 + w := ⟨i * b ^ t - (x / b + 1), by omega⟩
      rw [hw]
      have e2 : x / b + 1 + w - 1 - x / b = w := by omega
      rw [e2]
      have e3 : b * (x / b + 1 + w) = b * (x / b) + b + b * w := by ring
      rw [e3]
      omega
    have h1 : d b x = d b (x / b) + x % b := by
      conv_lhs => rw [hx']
      exact d_step b _ _ hb hr
    rw [hc, d_step b _ _ hb (by omega), h1]
    have := ih (x / b) hxq
    have e4 : (t + 1) * (b - 1) = t * (b - 1) + (b - 1) := by ring
    rw [e4]
    omega

/-- The sum formula for one divisor. -/
theorem key (b i k n : ℕ) (hb : 2 ≤ b) (hi : i ∣ b) (hk : 0 < k) (hn : n ≤ b ^ k - 1) :
    d b (i * n) + d b (i * (b ^ k - 1 - n)) = k * (b - 1) := by
  obtain ⟨c, rfl⟩ := hi
  have hi0 : 0 < i := by
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; omega
    · exact h
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h; omega
    · exact h
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
  set B := i * c with hB
  have hpow : B ^ (t + 1) = c * (i * B ^ t) := by rw [pow_succ, hB]; ring
  have hpos : 0 < i * B ^ t := Nat.mul_pos hi0 (pow_pos (by omega) t)
  have hrc : n % c < c := Nat.mod_lt _ hc0
  have hq : n / c < i * B ^ t := by
    rw [Nat.div_lt_iff_lt_mul hc0]
    have : B ^ (t + 1) = i * B ^ t * c := by rw [hpow]; ring
    have : 0 < B ^ (t + 1) := pow_pos (by omega) _
    omega
  have hn' : n = c * (n / c) + n % c := (Nat.div_add_mod n c).symm
  have hm : B ^ (t + 1) - 1 - n = c * (i * B ^ t - 1 - n / c) + (c - 1 - n % c) := by
    rw [hpow]
    obtain ⟨w, hw⟩ : ∃ w, i * B ^ t = n / c + 1 + w := ⟨i * B ^ t - (n / c + 1), by omega⟩
    rw [hw]
    have e2 : n / c + 1 + w - 1 - n / c = w := by omega
    rw [e2]
    have e3 : c * (n / c + 1 + w) = c * (n / c) + c + c * w := by ring
    rw [e3]
    omega
  have hic : i ≤ B := Nat.le_mul_of_pos_right i hc0
  have hlt : ∀ r, r < c → i * r < B := fun r hr => by
    rw [hB]; exact Nat.mul_lt_mul_of_pos_left hr hi0
  have e1 : d B (i * n) = d B (n / c) + i * (n % c) := by
    have : i * n = B * (n / c) + i * (n % c) := by
      conv_lhs => rw [hn']
      rw [hB]; ring
    rw [this]
    exact d_step B _ _ hb (hlt _ hrc)
  have e2 : d B (i * (B ^ (t + 1) - 1 - n)) =
      d B (i * B ^ t - 1 - n / c) + i * (c - 1 - n % c) := by
    have : i * (B ^ (t + 1) - 1 - n) = B * (i * B ^ t - 1 - n / c) + i * (c - 1 - n % c) := by
      rw [hm, hB]; ring
    rw [this]
    exact d_step B _ _ hb (hlt _ (by omega))
  have h3 := compl B i hb hi0 hic t (n / c) hq
  have e5 : i * (n % c) + i * (c - 1 - n % c) = B - i := by
    rw [← Nat.mul_add, hB]
    have : n % c + (c - 1 - n % c) = c - 1 := by omega
    rw [this, Nat.mul_sub, mul_one]
  have e4 : (t + 1) * (B - 1) = t * (B - 1) + (B - 1) := by ring
  rw [e1, e2, e4]
  omega

end OMA.P_oeis_a290278

theorem OMA.solution : type_of% @OMA.S_oeis_a290278.main := by
  intro b i j k n hb hi hj hk hn
  have h1 := OMA.P_oeis_a290278.key b i k n hb hi hk hn
  have h2 := OMA.P_oeis_a290278.key b j k n hb hj hk hn
  omega
