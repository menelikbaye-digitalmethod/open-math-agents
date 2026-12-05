import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1

/-! Entries into the primes congruent to seven modulo eight are controlled by terminal vertices. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H1_R2
open Finset

/-- Every entrance requires a terminal. A terminal with a least odd divisor outside the ordinary support consumes a factor of the fixed core. -/
def H1 : Prop :=
  ∀ {a c : ℕ} {S V : Finset ℕ}, 0<c → V⊆S →
    (∀ p∈S, p.Prime ∧ ¬p∣2*(2^a*c)) →
    (∏p∈S,(1+p)) ∣ (2*(2^a*c)) * (∏p∈S,p) →
    let o := fun p : ℕ => ordCompl[2] (1+p)
    let q := fun p : ℕ => (o p).minFac
    let L := V.filter (fun p => ∀ r∈V, ¬r∣1+p)
    let M := V.filter (fun p => o p = 1)
    let W := L.filter (fun p => o p ≠ 1 ∧ q p ∈ S)
    ((S \ V).biUnion (fun p => V.filter (fun r => r∣1+p))).card ≤
      c + M.card + (W.image q).card

/-- Bound the terminal primes whose successor is a power of two. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    (¬ (¬7 ∣ c ∧ ¬13 ∣ c ∧
      91 ∣ ∏ p ∈ c.primeFactors, (1+p^c.factorization p))) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
      let V := S.filter (fun r => r%8=7)
      (V.filter (fun p => ordCompl[2] (1+p)=1)).card ≤ K

/-- Bound the distinct least odd factors in the ordinary support at the remaining terminals. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    (¬ (¬7 ∣ c ∧ ¬13 ∣ c ∧
      91 ∣ ∏ p ∈ c.primeFactors, (1+p^c.factorization p))) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
      let V := S.filter (fun r => r%8=7)
      let L := V.filter (fun p => ∀ r∈V, ¬r∣1+p)
      let o := fun p : ℕ => ordCompl[2] (1+p)
      let q := fun p : ℕ => (o p).minFac
      ((L.filter (fun p => o p ≠ 1 ∧ q p ∈ S)).image q).card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1.H1 := by
  intro bound mersenne exits c co core many condition
  obtain ⟨km,hm⟩ := mersenne c co core many condition
  obtain ⟨ke,he⟩ := exits c co core many condition
  refine ⟨c+km+ke,?_⟩
  intro a S
  dsimp only
  intro ha hsize window primes eq
  let V := S.filter (fun r => r%8=7)
  have sub : V ⊆ S := Finset.filter_subset _ _
  have cpos : 0<c := by obtain ⟨k,hk⟩ := co; omega
  have ordinary : ∀ p∈S, p.Prime ∧ ¬p∣2*(2^a*c) := by
    intro p hp
    obtain ⟨pp,nb⟩ := primes p hp
    refine ⟨pp,?_⟩
    intro dv
    rcases pp.dvd_mul.mp dv with even | divides
    · have same := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp even
      have low := (Finset.mem_Icc.mp (window hp)).1
      omega
    · exact nb divides
  have paid : (∏p∈S,(1+p)) ∣ (2*(2^a*c)) * (∏p∈S,p) := by
    rw [←eq]
    exact dvd_mul_left _ _
  have graph := bound cpos sub ordinary paid
  have M := hm a S ha hsize window primes eq
  have X := he a S ha hsize window primes eq
  dsimp only [V] at graph M X
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H1_R2
