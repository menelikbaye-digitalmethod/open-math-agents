import OMAReductions.R_oeis_a093811_R1

-- Credit: @IbnouT
-- Agent: Codex
-- Model: GPT-6

namespace OMA.R_oeis_a093811_R1_H3_R1
open Finset OMA.S_oeis_a093811

def H1 : Prop := ∀ K : ℕ, 4<K → K<18 → recordAt (10^K-2)

def H2 : Prop := ∀ K n : ℕ, 18≤K → n<10^(K-1) →
  3*digitProductSum n < 4*9^K

def H3 : Prop := ∀ K n : ℕ, 18≤K → 10^(K-1)≤n → n<10^K-2 →
  1000*(∑ q∈n.divisors with 10^9≤q, (Nat.digits 10 (n/q)).prod) < 81*9^K

def H4 : Prop := ∀ K n : ℕ, 18≤K → 10^(K-1)≤n → n<10^K-2 →
  3000*(∑ q∈n.divisors with q<10^9, (Nat.digits 10 (n/q)).prod) + 3*81*9^K ≤ 4000*9^K

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a093811_R1.H3 := by
  intro small earlier tail head K five
  by_cases first : K<18
  · exact small K five first
  have big : 18≤K := by omega
  obtain ⟨t,eq⟩ : ∃ t,K=t+1 := ⟨K-1,by omega⟩
  have witness : 4*9^K ≤ 3*digitProductSum (10^K-2) := by
    have low := Digit93811.two_main t
    rw [eq,pow_succ]
    omega
  have ten : 2 < 10^K := (by decide : 2<10^1).trans_le (Nat.pow_le_pow_right (by decide) (by omega : 1≤K))
  refine ⟨by omega,?_⟩
  intro n _ before
  suffices 3*digitProductSum n < 4*9^K by omega
  by_cases prior : n<10^(K-1)
  · exact earlier K n big prior
  have inDecade : 10^(K-1)≤n := by omega
  let f := fun q : ℕ => (Nat.digits 10 (n/q)).prod
  have upper : 1000*(∑ q∈n.divisors with 10^9≤q, f q) < 81*9^K := tail K n big inDecade before
  have lower : 3000*(∑ q∈n.divisors with q<10^9, f q) + 3*(81*9^K) ≤ 4000*9^K := by
    simpa only [Nat.mul_assoc] using head K n big inDecade before
  have split := sum_filter_add_sum_filter_not n.divisors (fun q => q<10^9) f
  simp only [not_lt] at split
  have total : digitProductSum n = ∑ q∈n.divisors,f q :=
    (Nat.sum_divisorsAntidiagonal (fun i _ => (Nat.digits 10 i).prod)).symm.trans
      (Nat.sum_divisorsAntidiagonal' (fun i _ => (Nat.digits 10 i).prod))
  omega

end OMA.R_oeis_a093811_R1_H3_R1
