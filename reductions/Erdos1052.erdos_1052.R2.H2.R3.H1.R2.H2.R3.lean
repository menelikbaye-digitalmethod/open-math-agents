import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2
import Mathlib

/-!
# Count Mersenne children by their multiplicative orders

H1 identifies the multiplicative order of 2 modulo a Mersenne prime q
with the exponent in 1+q. The exponent is prime, so the equality follows
from 2^e = 1 modulo q and 2 != 1 modulo q.

H2 bounds the number of distinct multiplicative orders attached to the
simple Mersenne prime divisors of one successor 1+p. H1 makes the order
map injective on those divisors: equal orders give equal exponents, hence
equal primes. Their image and the original child set therefore have the
same cardinality. This changes the remaining arithmetic count to an
order-spectrum count without assuming an upper bound on the parent p.
-/

-- Credit: @weed1231
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3

open scoped Classical

def H1 : Prop :=
  ∀ q : ℕ, q.Prime → ordCompl[2] (1 + q) = 1 →
    orderOf (2 : ZMod q) = (1 + q).factorization 2

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ p ∈ S,
        ((S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p)).image
          (fun q => orderOf (2 : ZMod q))).card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2.H2 := by
  classical
  intro orderBound spectrum c hc powerful
  obtain ⟨L, hL⟩ := spectrum c hc powerful
  refine ⟨L, ?_⟩
  intro a S b u ha hsize hinter support balance p hp
  let M := S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p)
  have hinj : (M : Set ℕ).InjOn (fun q => orderOf (2 : ZMod q)) := by
    intro q hq r hr horder
    change orderOf (2 : ZMod q) = orderOf (2 : ZMod r) at horder
    obtain ⟨hqS, hq3, hqmer, hqdvd⟩ := Finset.mem_filter.mp hq
    obtain ⟨hrS, hr3, hrmer, hrdvd⟩ := Finset.mem_filter.mp hr
    have heq : (1 + q).factorization 2 = (1 + r).factorization 2 := by
      rw [← orderBound q (support q hqS).1 hqmer,
        ← orderBound r (support r hrS).1 hrmer]
      exact horder
    have hqpow := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
    have hrpow := Nat.ordProj_mul_ordCompl_eq_self (1 + r) 2
    rw [hqmer, mul_one] at hqpow
    rw [hrmer, mul_one] at hrpow
    rw [heq] at hqpow
    omega
  have hcard : (M.image (fun q => orderOf (2 : ZMod q))).card = M.card :=
    Finset.card_image_of_injOn hinj
  have bound := hL a S ha hsize hinter support balance p hp
  change (M.image (fun q => orderOf (2 : ZMod q))).card ≤ L at bound
  rw [hcard] at bound
  exact bound

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3
