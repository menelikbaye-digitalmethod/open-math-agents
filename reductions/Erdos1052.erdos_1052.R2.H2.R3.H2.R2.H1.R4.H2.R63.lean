import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R4

/-! A prime divisor of the initial numerator forces primes through the shifted factors
of simple primes. Two shifts requiring the same odd prime cannot both be paid by
a squarefree product away from the core. This sieves entire exponents before
choosing a support or counting terminal edges. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R4_H2_R63
open Finset

def H1 : Prop :=
  ∀ (D u : ℕ) (S : Finset ℕ), (∀ s ∈ S, s.Prime) →
    u * (∏ s ∈ S, (1+s)) = D * ∏ s ∈ S, s →
    ∀ p : ℕ, p.Prime → ¬p ∣ D →
      (p ∣ u ∨ ∃ s ∈ S, p ∣ 1+s) → p ∈ S

def H2 : Prop :=
  ∀ (D u : ℕ) (S : Finset ℕ), (∀ s ∈ S, s.Prime) →
    u * (∏ s ∈ S, (1+s)) = D * ∏ s ∈ S, s →
    ∀ p ∈ S, ∀ r ∈ S, r ≠ p → ∀ t : ℕ, t.Prime →
      t ∣ 1+p → t ∣ 1+r → t ∣ D

def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      (∀ p r t : ℕ, p.Prime → r.Prime → t.Prime → p ≠ 2 → r ≠ 2 → t ≠ 2 → r ≠ p →
        p ∣ u → r ∣ 1+p → t ∣ 1+p → t ∣ 1+r → p ∣ c ∨ r ∣ c ∨ t ∣ c) →
      ∀ S : Finset ℕ,
      let d := fun q : ℕ => ordCompl[2] (1 + q)
      let E := S.filter (fun q => d q ∈ S ∧ 32 ∣ 1 + q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 →
      5 * E.card + u.factorization 2 ≤ a + 1 →
      (E.filter (fun q => d q ∉ E)).card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R4.H2 := by
  intro propagate collide survivors c odd core
  obtain ⟨K,hK⟩ := survivors c odd core
  refine ⟨K, ?_⟩
  intro a S b u d E ha hcard hsub hS bal v budget
  have primeS := fun s hs => (hS s hs).1
  apply hK a ?_ S ha hcard hsub hS bal v budget
  intro p r t pp rp tp p2 r2 t2 ne seed edge left right
  by_contra! bad
  obtain ⟨pc,rc,tc⟩ := bad
  have away (s : ℕ) (sp : s.Prime) (s2 : s ≠ 2) (sc : ¬s ∣ c) : ¬s ∣ 2*b := by
    have nd : ¬s ∣ 2 := fun h => s2 ((Nat.prime_dvd_prime_iff_eq sp Nat.prime_two).mp h)
    intro dvd
    obtain h | h := sp.dvd_mul.mp ((sp.dvd_mul.mp dvd).resolve_left nd)
    · exact nd (sp.dvd_of_dvd_pow h)
    · exact sc h
  have hp := propagate (2*b) u S primeS bal p pp (away p pp p2 pc) (Or.inl seed)
  have hr := propagate (2*b) u S primeS bal r rp (away r rp r2 rc) (Or.inr ⟨p,hp,edge⟩)
  exact away t tp t2 tc (collide (2*b) u S primeS bal p hp r hr ne t tp left right)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R4_H2_R63
