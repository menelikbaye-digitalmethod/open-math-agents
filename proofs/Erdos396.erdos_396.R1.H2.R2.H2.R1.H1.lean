import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R1.H1: base-p digit shift of the Kummer carry count.

namespace OMA.Helpers

theorem digitshift396_mod_succ (p n j : ℕ) :
    n % p ^ (j + 1) = n % p + p * ((n / p) % p ^ j) := by
  rw [pow_succ', Nat.mod_mul]

theorem digitshift396_iff (p n j : ℕ) (hr : 2 * (n % p) < p) :
    p ^ (j + 1) ≤ 2 * (n % p ^ (j + 1)) ↔ p ^ j ≤ 2 * ((n / p) % p ^ j) := by
  rw [digitshift396_mod_succ, pow_succ']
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

theorem digitshift396_card (p n : ℕ) (hp : p.Prime) (hr : 2 * (n % p) < p) :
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
    have hb := (digitshift396_iff p n b hr).1 hpa
    simp only [Nat.add_sub_cancel]
    refine ⟨⟨by omega, ?_⟩, hb⟩
    apply Nat.le_log_of_pow_le hp1
    have := Nat.mod_le (n / p) (p ^ b)
    omega
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha ⊢
    obtain ⟨⟨ha1, _⟩, hpa⟩ := ha
    have hb := (digitshift396_iff p n a hr).2 hpa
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

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1.H1 :=
  fun p n hp hr => OMA.Helpers.digitshift396_card p n hp hr
-- Re-run after the statement or reduction merged upstream.
