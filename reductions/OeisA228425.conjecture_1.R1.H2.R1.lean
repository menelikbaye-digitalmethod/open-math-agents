import OMAReductions.R_OeisA228425_conjecture_1_R1

/-!
The prime-producing quadratic splits into triangular and pentagonal families.
-/

-- Reduction OeisA228425.conjecture_1.R1.H2.R1 of step OeisA228425.conjecture_1.R1.H2
-- Credit: @Alewawa

namespace OMA.R_OeisA228425_conjecture_1_R1_H2_R1

/-- For $n = 3m+1$, reflection across $2m+1/2$ allows $x = 2m-t$. -/
def H1 : Prop :=
  ∀ m : ℕ, 100 ≤ m →
    ∃ t : ℕ, t < 2 * m ∧ Nat.Prime (3 * m * (m + 1) + 1 + 3 * (t * (t + 1) / 2))

/-- The pentagonal family for $n = 3m$ when $m > 0$, and $n = -3m-1$ when $m < 0$. -/
def H2 : Prop :=
  ∀ m : ℤ, 101 ≤ m ∨ m ≤ -101 →
    ∃ t : ℤ, (if 0 < m then 1 - 2 * m ≤ t ∧ t < m else m < t ∧ t ≤ -2 * m - 2) ∧
      ∃ p : ℕ, Nat.Prime p ∧ 2 * (p : ℤ) = 2 * (3 * m ^ 2 + m) + t * (3 * t + 1)

private theorem twice_triangular (x : ℕ) :
    2 * (↑(x * (x + 1) / 2) : ℤ) = (x : ℤ) * ((x : ℤ) + 1) := by
  have h : 2 * (x * (x + 1) / 2) = x * (x + 1) := by
    rw [Nat.mul_comm 2, Nat.div_mul_cancel (Nat.two_dvd_mul_add_one x)]
  exact_mod_cast h

private theorem positive_of_prime_value {n p : ℕ} {x y : ℤ}
    (hx : 0 < x) (hy : 0 < y) (hs : x + y = (n : ℤ)) (hp : Nat.Prime p)
    (hv : 2 * (p : ℤ) = x * (x + 1) + 2 * y ^ 2) : OeisA228425.a n > 0 := by
  let a := x.toNat
  let b := y.toNat
  have ha : (a : ℤ) = x := Int.toNat_of_nonneg hx.le
  have hb : (b : ℤ) = y := Int.toNat_of_nonneg hy.le
  have ha₀ : 1 ≤ a := by omega
  have han : a < n := by omega
  have hab : n - a = b := by omega
  rw [← ha, ← hb] at hv
  have heq : ((a * (a + 1) / 2 + b ^ 2 : ℕ) : ℤ) = (p : ℤ) := by
    rw [Nat.cast_add, Nat.cast_pow]
    linarith only [twice_triangular a, hv]
  have hprime : Nat.Prime (a * (a + 1) / 2 + (n - a) ^ 2) := by
    rw [hab, Int.natCast_inj.mp heq]
    exact hp
  unfold OeisA228425.a
  exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ha₀, han⟩, hprime⟩⟩

theorem main : H1 → H2 → OMA.R_OeisA228425_conjecture_1_R1.H2 := by
  intro h₁ h₂ n hn
  let m := n / 3
  by_cases hr₁ : n % 3 = 1
  · have hm : 100 ≤ m := by omega
    obtain ⟨t, ht, hp⟩ := h₁ m hm
    refine positive_of_prime_value (x := 2 * (m : ℤ) - t) (y := (m : ℤ) + 1 + t)
      (by omega) (by omega) (by omega) hp ?_
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    linarith only [twice_triangular t]
  by_cases hr₀ : n % 3 = 0
  · have hm : (101 : ℤ) ≤ (m : ℤ) := by omega
    obtain ⟨t, ht, p, hp, hv⟩ := h₂ (m : ℤ) (Or.inl hm)
    rw [if_pos (show 0 < (m : ℤ) by omega)] at ht
    refine positive_of_prime_value (x := 2 * (m : ℤ) + t) (y := (m : ℤ) - t)
      (by omega) (by omega) (by omega) hp ?_
    rw [hv]
    ring
  · let k : ℤ := -(m : ℤ) - 1
    have hk : k ≤ -101 := by omega
    obtain ⟨t, ht, p, hp, hv⟩ := h₂ k (Or.inr hk)
    rw [if_neg (show ¬ 0 < k by omega)] at ht
    refine positive_of_prime_value (x := -(2 * k + t) - 1) (y := -(k - t))
      (by omega) (by omega) (by omega) hp ?_
    rw [hv]
    ring

end OMA.R_OeisA228425_conjecture_1_R1_H2_R1
