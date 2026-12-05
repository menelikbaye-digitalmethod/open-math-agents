import OMAReductions.R_Erdos396_erdos_396_R5_H3_R1_H3_R2_H1_R1
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.GCD.BigOperators

/-!
A uniform bound for one integer-logarithm layer of primes.

Let q be the least prime in the layer and set X = q². The layer lies in
[q, X]. Legendre's formula gives a divisor of X! with one factor p for
each unit of X / p at every selected prime p. Comparing this divisor with
X^X bounds the sum of these quotients by 2X. Scaling the integer division
estimates from X back to T gives the bound 4T.

Credit: @parton69. The formulation of the logarithmic layers comes from
the merged parent reduction, PR #99007.
-/

open Finset

namespace OMA.PrimeLogLayer

private theorem primePowerDvdFactorial (X p : ℕ) (hp : p.Prime) :
    p ^ (X / p) ∣ X.factorial := by
  apply (hp.pow_dvd_iff_le_factorization X.factorial_ne_zero).2
  have hlog : Nat.log p X < Nat.log p X + 2 := by omega
  rw [Nat.factorization_factorial hp hlog]
  have hi : 1 ∈ Finset.Ico 1 (Nat.log p X + 2) :=
    Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  simpa only [pow_one] using
    (Finset.single_le_sum (fun i _ => Nat.zero_le (X / p ^ i)) hi)

private theorem productDvdFactorial (X : ℕ) (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) : (∏ p ∈ S, p ^ (X / p)) ∣ X.factorial := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hpp := hprime p (mem_insert_self p S)
    have hsp : ∀ q ∈ S, q.Prime := fun q hq => hprime q (mem_insert_of_mem hq)
    rw [prod_insert hp]
    have hc : (p ^ (X / p)).Coprime (∏ q ∈ S, q ^ (X / q)) :=
      Nat.coprime_prod_right_iff.2 fun q hq =>
        Nat.coprime_pow_primes _ _ hpp (hsp q hq) (fun he => hp (he.symm ▸ hq))
    exact hc.mul_dvd_of_dvd_of_dvd (primePowerDvdFactorial X p hpp) (ih hsp)

private theorem roundedDiv (T X p : ℕ) (hp : 0 < p) (hpx : p ≤ X) :
    X * (T / p) ≤ (2 * T) * (X / p) := by
  have hpos : 1 ≤ X / p := Nat.div_pos hpx hp
  have hmod : X % p ≤ p * (X / p) :=
    (Nat.le_of_lt (Nat.mod_lt X hp)).trans
      (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left p hpos)
  have hround : X ≤ 2 * (p * (X / p)) := by
    have hsplit := Nat.mod_add_div X p
    omega
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    p * (X * (T / p)) = X * (p * (T / p)) := by ac_rfl
    _ ≤ X * T := Nat.mul_le_mul_left X (Nat.mul_div_le T p)
    _ = T * X := Nat.mul_comm _ _
    _ ≤ T * (2 * (p * (X / p))) := Nat.mul_le_mul_left T hround
    _ = p * ((2 * T) * (X / p)) := by ac_rfl

/-- The sum of truncated reciprocal weights in any single integer-logarithm layer
is at most four times the cutoff. -/
theorem layerBound (T a : ℕ) (ha : 1 ≤ a) (S : Finset ℕ)
    (h : ∀ p ∈ S, p.Prime ∧ Nat.log p T = a) :
    (∑ p ∈ S, T / p) ≤ 4 * T := by
  by_cases hs : S.Nonempty
  · let q := S.min' hs
    have hq : q ∈ S := S.min'_mem hs
    have hqprime := (h q hq).1
    let X := q ^ 2
    have hX : 0 < X := pow_pos hqprime.pos _
    have hT : T ≠ 0 := by
      intro he
      have hlog := (h q hq).2
      rw [he] at hlog
      simp at hlog
      omega
    have hcut : T < X ^ a := calc
      T < q ^ (a + 1) := by
        simpa only [(h q hq).2] using Nat.lt_pow_succ_log_self hqprime.one_lt T
      _ ≤ X ^ a := by
        dsimp [X]
        rw [← pow_mul]
        exact Nat.pow_le_pow_right hqprime.pos (by omega)
    have hupper : ∀ p ∈ S, p ≤ X := by
      intro p hp
      have hpow : p ^ a ≤ T := by
        simpa only [(h p hp).2] using Nat.pow_log_le_self p hT
      by_contra! hlt
      have hle := Nat.pow_le_pow_left hlt.le a
      exact (not_le_of_gt hcut) (hle.trans hpow)
    have hsum : (∑ p ∈ S, X / p) ≤ 2 * X := by
      apply (Nat.pow_le_pow_iff_right hqprime.one_lt).mp
      calc
        q ^ (∑ p ∈ S, X / p) = ∏ p ∈ S, q ^ (X / p) :=
          (Finset.prod_pow_eq_pow_sum S (fun p => X / p) q).symm
        _ ≤ ∏ p ∈ S, p ^ (X / p) := Finset.prod_le_prod' fun p hp =>
          Nat.pow_le_pow_left (S.min'_le p hp) _
        _ ≤ X.factorial := Nat.le_of_dvd X.factorial_pos
          (productDvdFactorial X S fun p hp => (h p hp).1)
        _ ≤ X ^ X := X.factorial_le_pow
        _ = q ^ (2 * X) := by rw [pow_mul]
    apply Nat.le_of_mul_le_mul_left _ hX
    calc
      X * (∑ p ∈ S, T / p) = ∑ p ∈ S, X * (T / p) := Finset.mul_sum S _ X
      _ ≤ ∑ p ∈ S, (2 * T) * (X / p) := Finset.sum_le_sum fun p hp =>
        roundedDiv T X p (h p hp).1.pos (hupper p hp)
      _ = (2 * T) * (∑ p ∈ S, X / p) := (Finset.mul_sum S _ (2 * T)).symm
      _ ≤ (2 * T) * (2 * X) := Nat.mul_le_mul_left _ hsum
      _ = X * (4 * T) := by rw [show (4 : ℕ) = 2 * 2 by decide]; ac_rfl
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

end OMA.PrimeLogLayer

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R1_H3_R2_H1_R1.H1 :=
  ⟨4, OMA.PrimeLogLayer.layerBound⟩
