import OMAStatements.S_oeis_a205510
import Mathlib

/-! A sufficient counting criterion along the admissible pair 4m+1, 4m+3.
The square-root times logarithm allowance counts possible bases and exponents
for the higher powers in either coordinate. The simultaneous lower bound is open. -/
namespace OMA.R_oeis_a205510_R1

open scoped Classical
open OMA.S_oeis_a205510

def H1 : Prop := ∀ B : ℕ, ∃ N ≥ B,
  2 * (Nat.sqrt (8*N+3)+1) * (Nat.log 2 (8*N+3)+1) <
    ((Finset.Ioc N (2*N)).filter fun m =>
      IsPrimePow (4*m+1) ∧ IsPrimePow (4*m+3)).card

def H2 : Prop := ∀ N : ℕ,
  ((Finset.Ioc N (2*N)).filter fun m =>
    (IsPrimePow (4*m+1) ∧ ¬ Nat.Prime (4*m+1)) ∨
    (IsPrimePow (4*m+3) ∧ ¬ Nat.Prime (4*m+3))).card ≤
      2 * (Nat.sqrt (8*N+3)+1) * (Nat.log 2 (8*N+3)+1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a205510.main := by
  classical
  intro abundant sparse
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨N, hn, hN⟩ := abundant (Nat.nth Nat.Prime b)
  obtain ⟨m, hm, hbad⟩ := Finset.exists_mem_notMem_of_card_lt_card ((sparse N).trans_lt hN)
  obtain ⟨hr, hp, hq⟩ := Finset.mem_filter.mp hm
  have notBad := fun h => hbad (Finset.mem_filter.mpr ⟨hr, h⟩)
  have p : Nat.Prime (4*m+1) := by
    by_contra h
    exact notBad (Or.inl ⟨hp,h⟩)
  have q : Nat.Prime (4*m+3) := by
    by_contra h
    exact notBad (Or.inr ⟨hq,h⟩)
  let i := Nat.count Nat.Prime (4*m+1)
  have hi : Nat.nth Nat.Prime i = 4*m+1 := Nat.nth_count p
  have mid : ¬ Nat.Prime (4*m+2) := by
    intro h
    have e := (Nat.Prime.eq_two_or_odd h)
    have := p.two_le
    omega
  have hh : Nat.count Nat.Prime (4*m+3) = i+1 := by
    rw [show 4*m+3 = (4*m+1+1)+1 by omega, Nat.count_succ, Nat.count_succ]
    simp [p, mid, i]
  refine ⟨i, ?_, ?_⟩
  · change binaryHammingDistance _ _ = 1
    rw [hi, ← hh, Nat.nth_count q]
    have x : (4*m+1) ^^^ (4*m+3) = 2 := by
      rw [show 4*m+1 = Nat.bit true (Nat.bit false m) by simp [Nat.bit]; omega,
        show 4*m+3 = Nat.bit true (Nat.bit true m) by simp [Nat.bit]; omega,
        Nat.xor_bit, Nat.xor_bit, Nat.xor_self]
      rfl
    unfold binaryHammingDistance
    rw [x]
    decide
  · have lo := (Finset.mem_Ioc.mp hr).1
    by_contra! le
    have z := (Nat.nth_monotone Nat.infinite_setOfPred_prime) le
    change Nat.nth Nat.Prime i ≤ Nat.nth Nat.Prime b at z
    rw [hi] at z
    omega

end OMA.R_oeis_a205510_R1
