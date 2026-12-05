import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R4 of step Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1
-- Credit: @witeg4. Uses @aroth01's squarefree-support argument (notes 77035 and 77475).
-- The single-core chain in @labachevskij's note 216201 motivates the general test.
-- A core failing Compatible has B=0 for every binary exponent. By note 223615,
-- the surviving odd powerful cores have relative natural density zero (paper proof).
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R4

open Finset

/-- An outside prime dividing a component must be simple. A square in
its shift cannot be supported by a second outside prime. -/
theorem impossible {B U q t : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (ht : t.Prime) (hS : ∀ p∈S,p.Prime)
    (qoff : q.Coprime B) (toff : t.Coprime B) (hit : q∣U) (sq : t^2∣1+q)
    (balance : U*(∏ p∈S,(1+p))=B*(∏ p∈S,p)) : False := by
  have lhs := hit.mul_right (∏ p∈S,(1+p))
  rw [balance] at lhs
  have simple := qoff.dvd_of_dvd_mul_left lhs
  obtain ⟨p,hp,dv⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp simple
  have inS : q∈S := ((Nat.prime_dvd_prime_iff_eq hq (hS p hp)).mp dv).symm ▸ hp
  have twice := (sq.trans (dvd_prod_of_mem (fun p : ℕ => 1+p) inS)).mul_left U
  rw [balance] at twice
  have forbidden := (toff.pow_left 2).dvd_of_dvd_mul_left twice
  have sf : Squarefree (∏ p∈S,p) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp r hr different
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS p hp) (hS r hr)).mpr different)
    · exact fun p hp => (Nat.prime_iff.mp (hS p hp)).squarefree
  exact Nat.squarefree_iff_prime_squarefree.mp sf t ht (by simpa only [pow_two] using forbidden)

/-- A square in the original component already violates the support bound. -/
theorem direct {B U t : ℕ} {S : Finset ℕ} (ht : t.Prime) (hS : ∀ p∈S,p.Prime)
    (toff : t.Coprime B) (sq : t^2∣U)
    (balance : U*(∏ p∈S,(1+p))=B*(∏ p∈S,p)) : False := by
  have twice := sq.mul_right (∏ p∈S,(1+p))
  rw [balance] at twice
  have forbidden := (toff.pow_left 2).dvd_of_dvd_mul_left twice
  have sf : Squarefree (∏ p∈S,p) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp r hr different
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS p hp) (hS r hr)).mpr different)
    · exact fun p hp => (Nat.prime_iff.mp (hS p hp)).squarefree
  exact Nat.squarefree_iff_prime_squarefree.mp sf t ht (by simpa only [pow_two] using forbidden)

private theorem external {p a c : ℕ} (hp : p.Prime) (diff : p≠2) (off : ¬p∣c) :
    Nat.Coprime p (2*(2^a*c)) := by
  apply hp.coprime_iff_not_dvd.mpr
  have n2 : ¬p∣2 := fun d => diff ((Nat.dvd_prime Nat.prime_two).mp d |>.resolve_left hp.ne_one)
  exact fun d => (hp.dvd_mul.mp d).elim n2 (fun dv => (hp.dvd_mul.mp dv).elim
    (fun pw => n2 (hp.dvd_of_dvd_pow pw)) off)

private theorem compatible_of_balance {a c : ℕ} {S : Finset ℕ} (odd : Odd c)
    (hS : ∀ p∈S,p.Prime)
    (balance : (∏ p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p)) *
      (∏ p∈S,(1+p)) = (2*(2^a*c))*(∏ p∈S,p)) : (∀ z ∈ c.primeFactors, ∀ q t : ℕ, q.Prime → t.Prime → q≠2 → t≠2 →
    q ∣ 1+z^c.factorization z → (t^2 ∣ 1+z^c.factorization z ∨ t^2 ∣ 1+q) → q∣c ∨ t∣c) := by
  intro z hz q t hq ht q2 t2 hit sq
  by_contra! off
  have zp := Nat.prime_of_mem_primeFactors hz
  have zc := Nat.dvd_of_mem_primeFactors hz
  have cn : c≠0 := by obtain ⟨k,hk⟩ := odd; omega
  have z2 : z≠2 := by
    rintro rfl
    obtain ⟨k,hk⟩ := odd
    omega
  have no2 : ¬z∣2 := fun d => z2 ((Nat.dvd_prime Nat.prime_two).mp d |>.resolve_left zp.ne_one)
  have nod : ¬z∣2^a := fun d => no2 (zp.dvd_of_dvd_pow d)
  have same : (2^a*c).factorization z=c.factorization z := by
    rw [Nat.factorization_mul (by positivity) cn,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nod,zero_add]
  have mem : z∈(2^a*c).primeFactors := Nat.mem_primeFactors.mpr
    ⟨zp,zc.mul_left _,mul_ne_zero (by positivity) cn⟩
  have component := dvd_prod_of_mem (fun p : ℕ => 1+p^(2^a*c).factorization p) mem
  rw [same] at component
  rcases sq with own | shifted
  · exact direct ht hS (external (a:=a) ht t2 off.2) (own.trans component) balance
  · exact impossible hq ht hS (external (a:=a) hq q2 off.1) (external (a:=a) ht t2 off.2)
      (hit.trans component) shifted balance


-- Cores with every prime occurring at least three times.
def H1 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 3 ≤ c.factorization p) →
  (∀ z ∈ c.primeFactors, ∀ q t : ℕ, q.Prime → t.Prime → q≠2 → t≠2 →
    q ∣ 1+z^c.factorization z → (t^2 ∣ 1+z^c.factorization z ∨ t^2 ∣ 1+q) → q∣c ∨ t∣c) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      ∀ q ∈ S, q ∣ 2^a+1 → ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r →
        p*r ∣ 1+q → min p r ≤ B

-- Cores with an exact prime square, after all component divisors survive the test.
def H2 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
  (∃ p ∈ c.primeFactors, c.factorization p=2) → (∀ z ∈ c.primeFactors, ∀ q t : ℕ, q.Prime → t.Prime → q≠2 → t≠2 →
    q ∣ 1+z^c.factorization z → (t^2 ∣ 1+z^c.factorization z ∨ t^2 ∣ 1+q) → q∣c ∨ t∣c) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      ∀ q ∈ S, q ∣ 2^a+1 → ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r →
        p*r ∣ 1+q → min p r ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1.H1 := by
  intro higher square c odd powerful
  by_cases fit : (∀ z ∈ c.primeFactors, ∀ q t : ℕ, q.Prime → t.Prime → q≠2 → t≠2 →
    q ∣ 1+z^c.factorization z → (t^2 ∣ 1+z^c.factorization z ∨ t^2 ∣ 1+q) → q∣c ∨ t∣c)
  · by_cases exactSquare : ∃ p ∈ c.primeFactors, c.factorization p=2
    · exact square c odd powerful exactSquare fit
    · apply higher c odd _ fit
      intro p hp
      have low := powerful p hp
      have different : c.factorization p≠2 := fun h => exactSquare ⟨p,hp,h⟩
      omega
  · refine ⟨0,?_⟩
    intro a S b u _ _ _ hS bal
    exact (fit (compatible_of_balance odd (fun p hp => (hS p hp).1) bal)).elim

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R4
