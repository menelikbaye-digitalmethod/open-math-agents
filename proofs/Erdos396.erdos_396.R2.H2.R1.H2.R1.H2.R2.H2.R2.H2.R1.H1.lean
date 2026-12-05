import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R2_H2_R1
import Mathlib

/-! Base-`p` strings whose digits are all below `p / 2` number at most `((p + 1) / 2) ^ d`. -/

open Finset Nat

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R2_H2_R1.H1 := by
  intro p d hp
  let S : ℕ → Finset ℕ := fun n =>
    (range (p ^ n)).filter fun c => ∀ r ∈ range n, 2 * ((c / p ^ r) % p) < p
  let A : Finset ℕ := (range p).filter fun a => 2 * a < p
  have hA : A = range ((p + 1) / 2) := by
    ext a
    simp only [mem_filter, mem_range, A]
    constructor
    · rintro ⟨hap, h2⟩
      have hle : a * 2 ≤ p - 1 := by simpa [mul_comm] using (show 2 * a ≤ p - 1 by omega)
      have hdiv : a ≤ (p - 1) / 2 := (le_div_iff_mul_le (by decide : 0 < 2)).2 hle
      have hone : (p - 1) / 2 + 1 = (p + 1) / 2 := by
        have h2n : 2 * ((p - 1) / 2) + (p - 1) % 2 = p - 1 := div_add_mod (p - 1) 2
        omega
      omega
    · intro ha
      have hone : (p - 1) / 2 + 1 = (p + 1) / 2 := by
        have h2n : 2 * ((p - 1) / 2) + (p - 1) % 2 = p - 1 := div_add_mod (p - 1) 2
        omega
      have hdiv : a ≤ (p - 1) / 2 := by omega
      have hle : a * 2 ≤ p - 1 := (le_div_iff_mul_le (by decide : 0 < 2)).1 hdiv
      have h2a : 2 * a ≤ p - 1 := by simpa [mul_comm] using hle
      omega
  have hAcard : A.card = (p + 1) / 2 := by simp [hA]
  have hstep : ∀ n, (S (n + 1)).card ≤ A.card * (S n).card := by
    intro n
    refine le_trans (card_le_card_of_injOn (s := S (n + 1)) (t := A.product (S n))
      (fun c => (c % p, c / p)) ?mem ?inj) (by simp [card_product])
    · intro c hc
      refine Finset.mem_coe.2 (Finset.mem_product.2 ?_)
      have hc' := (mem_filter.mp hc)
      have hlt : c < p ^ (n + 1) := (mem_range.mp hc'.1)
      have hpow : 0 < p := by omega
      have hmod : c % p < p := mod_lt c hpow
      have hdigit0 : 2 * (c % p) < p := by
        have h0 := hc'.2 0 (mem_range.2 (by omega : 0 < n + 1))
        simpa [pow_zero, Nat.div_one] using h0
      refine ⟨mem_filter.mpr ⟨mem_range.mpr hmod, hdigit0⟩, mem_filter.mpr ?_⟩
      refine ⟨mem_range.mpr ?qlt, ?qdig⟩
      · rw [pow_succ] at hlt
        exact (div_lt_iff_lt_mul hpow).2 hlt
      · intro r hr
        have hrn : r < n := mem_range.mp hr
        have hnext := hc'.2 (r + 1) (mem_range.2 (by omega))
        have hdiv : c / p ^ (r + 1) = (c / p) / p ^ r := by
          rw [pow_succ, Nat.div_div_eq_div_mul, mul_comm]
        simpa [hdiv] using hnext
    · intro c hc e he hpair
      have h1 : c % p = e % p := congrArg Prod.fst hpair
      have h2 : c / p = e / p := congrArg Prod.snd hpair
      calc
        c = p * (c / p) + c % p := (div_add_mod c p).symm
        _ = p * (e / p) + e % p := by rw [h1, h2]
        _ = e := div_add_mod e p
  induction d with
  | zero =>
      simp [pow_zero, range_zero, range_one]
  | succ n ih =>
      calc
        (S (n + 1)).card ≤ A.card * (S n).card := hstep n
        _ ≤ ((p + 1) / 2) * ((p + 1) / 2) ^ n := by
          rw [hAcard]
          exact Nat.mul_le_mul_left _ ih
        _ = ((p + 1) / 2) ^ (n + 1) := by rw [pow_succ, mul_comm]
