import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R1
import Mathlib

/-! Reduce the supplier branch to a classification of small square cores, an exponent
bound for three fixed cores, large-prime order rigidity, and a residual core power
of exponent at least three. At a large prime the residual exponent must be even. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R2

/-- The core shift and binary seed force all small square bases into three cases. -/
def H1 : Prop :=
  ∀ z a : ℕ, ∀ S : Finset ℕ, z.Prime → 5≤z → z<1577 → 5≤a →
    (∀ p∈S,p.Prime ∧ p≠2) → (∀ p∈S,¬p∣2^a*z^2) →
    (2^a+1)*(z^2+1)*∏ p∈S,(p+1)=2^(a+1)*z^2*∏ p∈S,p →
    z=5 ∨ z=11 ∨ z=181

/-- Bound the binary exponent in each of the three remaining small prime squares. -/
def H2 : Prop :=
  ∀ z a : ℕ, ∀ S : Finset ℕ, (z=5 ∨ z=11 ∨ z=181) → 5≤a →
    (∀ p∈S,p.Prime ∧ p≠2) → (∀ p∈S,¬p∣2^a*z^2) →
    (2^a+1)*(z^2+1)*∏ p∈S,(p+1)=2^(a+1)*z^2*∏ p∈S,p → a≤48

/-- A large prime base has an even core exponent. For a square core the binary exponent satisfies 2a | z-1. -/
def H3 : Prop :=
  ∀ z e a : ℕ, ∀ S : Finset ℕ,z.Prime → 1577≤z → 2≤e → 10≤a →
    (∀ p∈S,p.Prime ∧ p≠2) → (∀ p∈S,¬p∣2^a*z^e) →
    (2^a+1)*(z^e+1)*∏ p∈S,(p+1)=2^(a+1)*z^e*∏ p∈S,p →
    Even e ∧ (e=2 → 2*a∣z-1)

/-- The residual core exponent is at least three. For large bases it is even. -/
def H4 : Prop :=
  ∀ z e : ℕ,z.Prime → 3≤e → (z<1577 ∨ Even e) → let c:=z^e
    ∃ V2b : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card + (1 + c).factorization 2 ≤ a + 1 →
      ∀ p ∈ S, p % 4 = 3 →
        2 ≤ (1 + p).factorization 2 →
        (1 + c).factorization 2 + S.card + (1 + p).factorization 2 ≤ a + 1 →
        (∃ r ∈ S, p < r ∧ r % 4 = 3 ∧ 4 * p ∣ r + 1 ∧ 4 * p ≤ r + 1) →
        (1 + p).factorization 2 ≤ V2b

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro classify small largeCase residual c od powerful card _ minc
  obtain ⟨z,sz⟩ := Finset.card_eq_one.mp card
  have zm : z∈c.primeFactors := by simp [sz]
  have zp := Nat.prime_of_mem_primeFactors zm
  let e:=c.factorization z
  have ep : 2≤e := powerful z zm
  have form : c=z^e := by
    have eq := Nat.prod_factorization_pow_eq_self (by omega : c≠0)
    dsimp only [Finsupp.prod] at eq
    rw [Nat.support_factorization,sz,Finset.prod_singleton] at eq
    exact eq.symm
  by_cases rem : 3≤e ∧ (z<1577 ∨ Even e)
  · obtain ⟨V,hV⟩ := residual z e zp rem.1 rem.2
    refine ⟨V,?_⟩
    simpa only [form] using hV
  refine ⟨max 49 z,?_⟩
  intro a S
  dsimp only
  intro age size sub primes balance budget p ps residue valuation top link
  by_cases largeA : 10≤a
  · have simple : ∀ t∈S,t.Prime ∧ t≠2 := fun t tm =>
      ⟨(primes t tm).1,by have := (Finset.mem_Icc.mp (sub tm)).1; omega⟩
    have ueq := OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1.u_eq_mul_of_single_pow od card age
    dsimp only at ueq
    rw [ueq] at balance
    have eq : (2^a+1)*(c+1)*∏ t∈S,(t+1)=2^(a+1)*c*∏ t∈S,t := by
      simpa only [Nat.add_comm 1,pow_succ',Nat.mul_assoc] using balance
    have outside : ∀ t∈S,¬t∣2^a*c := fun t tm => (primes t tm).2
    by_cases hi : 1577≤z
    · have facts := largeCase z e a S zp hi ep largeA simple (form ▸ outside) (form ▸ eq)
      have es : e=2 := by by_contra ne; exact rem ⟨by omega,Or.inr facts.1⟩
      have bound := Nat.le_of_dvd (by omega : 0<z-1) (facts.2 es)
      exact (show (1+p).factorization 2≤z by omega).trans (le_max_right _ _)
    · have es : e=2 := by by_contra ne; exact rem ⟨by omega,Or.inl (by omega)⟩
      have square : c=z^2 := by simpa only [es] using form
      have lo : 5≤z := by
        by_contra! no
        have := Nat.pow_le_pow_left (by omega : z≤4) 2
        rw [square] at minc
        omega
      rw [square] at eq outside
      have three := classify z a S zp lo (by omega) age simple outside eq
      have bound := small z a S three age simple outside eq
      exact (show (1+p).factorization 2≤49 by omega).trans (le_max_left _ _)
  · exact (show (1+p).factorization 2≤49 by omega).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R2
