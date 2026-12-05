import OMAReductions.R_mo_322491_R1
import Mathlib

/-!
The quadratic-error step for the prime snake-product follows from the
short-interval theorem of Hoheisel and a general summability criterion
for positive sequences. The two ingredients are stated independently.
The prime-specific argument below passes from a short-interval prime to
the next prime, discards the finite beginning, and selects the gaps used
by the product.
-/

namespace OMA.R_mo_322491_R1_H1_R1

open Filter OMA.S_mo_322491

/-- A fixed power-saving short-interval theorem for primes. -/
def H1 : Prop :=
  ∃ θ : ℝ, θ < 1 ∧ ∃ M : ℕ, ∀ x : ℕ, M ≤ x →
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + (x : ℝ) ^ θ

/-- Power-saving gaps give summable squared relative gaps for any positive sequence. -/
def H2 : Prop :=
  ∀ (p : ℕ → ℝ), (∀ n, 1 ≤ p n) → Monotone p → ∀ θ C : ℝ, θ < 1 → 0 ≤ C →
    (∀ n, p (n + 1) - p n ≤ C * (p n) ^ θ) →
    Summable (fun n : ℕ => ((p (n + 1) - p n) / p n) ^ 2)

theorem main : H1 → H2 → OMA.R_mo_322491_R1.H1 := by
  intro hshort hsummable
  have hprime (n : ℕ) : (Nat.nth Nat.Prime n).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  have hp (n : ℕ) : 1 ≤ q n := by
    unfold q
    exact_mod_cast (hprime n).one_lt.le
  have hmono : Monotone q := by
    intro j k hjk
    unfold q
    exact_mod_cast (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hjk
  have hindex_le (n : ℕ) : n ≤ Nat.nth Nat.Prime n :=
    Nat.le_nth (fun h => (Nat.infinite_setOfPred_prime h).elim)
  obtain ⟨θ, hθ, M, hbound⟩ := hshort
  have hpower (n : ℕ) (hn : M ≤ n) : q (n + 1) - q n ≤ (q n) ^ θ := by
    obtain ⟨p, hpp, hlt, hle⟩ := hbound (Nat.nth Nat.Prime n) (hn.trans (hindex_le n))
    have hnext : Nat.nth Nat.Prime (n + 1) ≤ p := by
      by_contra! h
      exact hlt.not_ge (Nat.le_nth_of_lt_nth_succ h hpp)
    have hnextR : q (n + 1) ≤ (p : ℝ) := by
      unfold q
      exact_mod_cast hnext
    change (p : ℝ) ≤ q n + (q n) ^ θ at hle
    linarith
  have hshift := hsummable (fun n => q (n + M)) (fun n => hp (n + M))
    (fun _ _ h => hmono (Nat.add_le_add_right h M)) θ 1 hθ zero_le_one (fun n => by
      simpa only [Nat.add_right_comm n 1 M, one_mul] using hpower (n + M) (by omega))
  have hfull : Summable (fun n : ℕ => ((q (n + 1) - q n) / q n) ^ 2) := by
    apply (summable_nat_add_iff M).1
    simpa only [show ∀ n : ℕ, n + 1 + M = n + M + 1 from fun n => Nat.add_right_comm _ _ _] using hshift
  have hinj : Function.Injective (fun k : ℕ => 2 * k) := by
    intro a b h
    change 2 * a = 2 * b at h
    omega
  exact hfull.comp_injective hinj

end OMA.R_mo_322491_R1_H1_R1
