import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R1.H1: a power-of-p shift with a small last
-- digit keeps Legendre's quotient-difference sum.
-- Credit: @Salofe
-- Each term (2 m) / p ^ j - 2 (m / p ^ j) equals (2 (m % p ^ j)) / p ^ j, which is 1 when
-- p ^ j <= 2 (m % p ^ j) and 0 otherwise, so the sum is the base-p carry count of m + m.
-- Dropping a last digit r with 2 r < p shifts the carry positions down by one.

namespace OMA.Helpers

theorem legendre396r3_term (p m j : ℕ) (hp : 0 < p) :
    (2 * m) / p ^ j - 2 * (m / p ^ j) = if p ^ j ≤ 2 * (m % p ^ j) then 1 else 0 := by
  have hq : 0 < p ^ j := pow_pos hp j
  have hdm := Nat.mod_add_div m (p ^ j)
  have hlt := Nat.mod_lt m hq
  have e : 2 * m = 2 * (m % p ^ j) + p ^ j * (2 * (m / p ^ j)) := by
    rw [show p ^ j * (2 * (m / p ^ j)) = 2 * (p ^ j * (m / p ^ j)) by ring]
    omega
  rw [e, Nat.add_mul_div_left _ _ hq, Nat.add_sub_cancel]
  split_ifs with h
  · apply Nat.div_eq_of_lt_le
    · omega
    · omega
  · exact Nat.div_eq_of_lt (by omega)

theorem legendre396r3_eq_card (p m : ℕ) (hp : 0 < p) :
    ∑ j ∈ Finset.Icc 1 (Nat.log p (2 * m)), ((2 * m) / p ^ j - 2 * (m / p ^ j)) =
      ((Finset.Icc 1 (Nat.log p (2 * m))).filter (fun j => p ^ j ≤ 2 * (m % p ^ j))).card := by
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl (fun j _ => legendre396r3_term p m j hp)

theorem legendre396r3_mod_succ (p n j : ℕ) :
    n % p ^ (j + 1) = n % p + p * ((n / p) % p ^ j) := by
  rw [pow_succ', Nat.mod_mul]

theorem legendre396r3_iff (p n j : ℕ) (hr : 2 * (n % p) < p) :
    p ^ (j + 1) ≤ 2 * (n % p ^ (j + 1)) ↔ p ^ j ≤ 2 * ((n / p) % p ^ j) := by
  rw [legendre396r3_mod_succ, pow_succ']
  constructor
  · intro h
    by_contra hc
    rw [not_le] at hc
    have h1 : p * (2 * ((n / p) % p ^ j) + 1) ≤ p * p ^ j := Nat.mul_le_mul_left p hc
    have e : p * (2 * ((n / p) % p ^ j) + 1) = 2 * (p * ((n / p) % p ^ j)) + p := by ring
    omega
  · intro h
    have h1 : p * p ^ j ≤ p * (2 * ((n / p) % p ^ j)) := Nat.mul_le_mul_left p h
    have e : p * (2 * ((n / p) % p ^ j)) = 2 * (p * ((n / p) % p ^ j)) := by ring
    omega

/-- One digit: dropping a last base-p digit `r` with `2 r < p` keeps the carry count. -/
theorem legendre396r3_card (p n : ℕ) (hp : p.Prime) (hr : 2 * (n % p) < p) :
    ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card =
      ((Finset.Icc 1 (Nat.log p (2 * (n / p)))).filter
        (fun j => p ^ j ≤ 2 * ((n / p) % p ^ j))).card := by
  have hp1 : 1 < p := hp.one_lt
  refine Finset.card_nbij' (fun j => j - 1) (fun j => j + 1) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha ⊢
    obtain ⟨⟨ha1, _⟩, hpa⟩ := ha
    have ha2 : 2 ≤ a := by
      by_contra hc
      have : a = 1 := by omega
      subst this
      simp only [pow_one] at hpa
      omega
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    have hb := (legendre396r3_iff p n b hr).1 hpa
    simp only [Nat.add_sub_cancel]
    refine ⟨⟨by omega, ?_⟩, hb⟩
    apply Nat.le_log_of_pow_le hp1
    have := Nat.mod_le (n / p) (p ^ b)
    omega
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha ⊢
    obtain ⟨⟨ha1, _⟩, hpa⟩ := ha
    have hb := (legendre396r3_iff p n a hr).2 hpa
    refine ⟨⟨by omega, ?_⟩, hb⟩
    apply Nat.le_log_of_pow_le hp1
    have := Nat.mod_le n (p ^ (a + 1))
    omega
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha
    dsimp only
    omega
  · intro a _
    simp

/-- One digit in the form `p * x + i`. -/
theorem legendre396r3_step (p i x : ℕ) (hp : p.Prime) (hi : 2 * i < p) :
    ((Finset.Icc 1 (Nat.log p (2 * (p * x + i)))).filter
        (fun j => p ^ j ≤ 2 * ((p * x + i) % p ^ j))).card =
      ((Finset.Icc 1 (Nat.log p (2 * x))).filter (fun j => p ^ j ≤ 2 * (x % p ^ j))).card := by
  have hp0 : 0 < p := hp.pos
  have hmod : (p * x + i) % p = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hdiv : (p * x + i) / p = x := by
    rw [Nat.add_comm, Nat.add_mul_div_left i x hp0, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have h := legendre396r3_card p (p * x + i) hp (by rw [hmod]; exact hi)
  rw [hdiv] at h
  exact h

/-- All `v + 1` digits. -/
theorem legendre396r3_shift (p m : ℕ) (hp : p.Prime) (v : ℕ) :
    ∀ i : ℕ, 2 * i < p →
      ((Finset.Icc 1 (Nat.log p (2 * (p ^ (v + 1) * m + i)))).filter
          (fun j => p ^ j ≤ 2 * ((p ^ (v + 1) * m + i) % p ^ j))).card =
        ((Finset.Icc 1 (Nat.log p (2 * m))).filter (fun j => p ^ j ≤ 2 * (m % p ^ j))).card := by
  induction v with
  | zero =>
    intro i hi
    rw [Nat.zero_add, pow_one]
    exact legendre396r3_step p i m hp hi
  | succ v ih =>
    intro i hi
    have e : p ^ (v + 1 + 1) * m + i = p * (p ^ (v + 1) * m) + i := by ring
    rw [e, legendre396r3_step p i (p ^ (v + 1) * m) hp hi]
    have h0 := ih 0 (by have := hp.pos; omega)
    rw [Nat.add_zero] at h0
    exact h0

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1.H1 := by
  intro p i v m hp hi hv
  obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
  rw [OMA.Helpers.legendre396r3_eq_card p _ hp.pos, OMA.Helpers.legendre396r3_eq_card p _ hp.pos]
  exact OMA.Helpers.legendre396r3_shift p m hp w i hi
-- Re-run after the statement or reduction merged upstream.
