import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-! Classify an actual geometric-quotient component at a=bq. Its roots have
exact order q. Without a ternary donor the component satisfies a dyadic
product identity and contains two specified primes. The parent sieve is
@cole-dexter's (#48702). The partition and Mersenne estimates build on
@drdedge's f760c64526, @VestigeClub's normalization, and Graham's chain bound. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-- An actual component of the geometric quotient, with its exact-order roots. -/
def H1 : Prop :=
  ∀n b q : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) →
    800<n.factorization 3 → n.factorization 3%4=2 →
    padicValNat 2 n%4≠2 → padicValNat 2 n%18≠9 →
    q.Prime → 7≤q → padicValNat 2 n=b*q →
    let G := ((2^b)^q+1)/(2^b+1)
    ∃R : Finset ℕ, (R⊆n.primeFactors ∧ (∀p∈R,3<p) ∧ 5∉R ∧
      (∀r, r.Prime → 3<r → r∣G → r∈R) ∧
      (∀p∈R, ∀t, t.Prime → 3<t → t∣p+1 → t∈R) ∧
      (∀p∈R, ¬p∣(2^b+1)*(1+3^(n.factorization 3))) ∧
      (∀p∈R, ∃r∈R, r∣G ∧ orderOf (-(((2:ℕ)^b : ℕ) : ZMod r))=q ∧ q∣r-1 ∧
        Relation.ReflTransGen (fun s t => s∈R ∧ t∈R ∧ t<s ∧ t∣s+1) r p)) ∧
      ((∃p∈R,3∣p+1) ∨ (¬(∃p∈R,3∣p+1) ∧ 12≤b ∧ 4∣b ∧ (b+1).Prime ∧
      2^(b+1)-1∈R ∧ 2^(b+2)-3∈R ∧ (∀k : ℕ, b≠2^k) ∧
      G*(∏p∈R,(p+1))=2^(b*(q-1))*(∏p∈R,p)))

/-- Bound the index of a component containing a ternary donor other than five. -/
def H2 : Prop :=
  ∃U : ℕ, ∀n b q : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) →
    800<n.factorization 3 → n.factorization 3%4=2 →
    padicValNat 2 n%4≠2 → padicValNat 2 n%18≠9 →
    q.Prime → 7≤q → padicValNat 2 n=b*q →
    let G := ((2^b)^q+1)/(2^b+1)
    ∀R : Finset ℕ, (R⊆n.primeFactors ∧ (∀p∈R,3<p) ∧ 5∉R ∧
      (∀r, r.Prime → 3<r → r∣G → r∈R) ∧
      (∀p∈R, ∀t, t.Prime → 3<t → t∣p+1 → t∈R) ∧
      (∀p∈R, ¬p∣(2^b+1)*(1+3^(n.factorization 3))) ∧
      (∀p∈R, ∃r∈R, r∣G ∧ orderOf (-(((2:ℕ)^b : ℕ) : ZMod r))=q ∧ q∣r-1 ∧
        Relation.ReflTransGen (fun s t => s∈R ∧ t∈R ∧ t<s ∧ t∣s+1) r p)) → (∃p∈R,3∣p+1) → q≤U

/-- Bound the index in the component with exact dyadic balance. -/
def H3 : Prop :=
  ∃V : ℕ, ∀n b q : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) →
    800<n.factorization 3 → n.factorization 3%4=2 →
    padicValNat 2 n%4≠2 → padicValNat 2 n%18≠9 →
    q.Prime → 7≤q → padicValNat 2 n=b*q →
    let G := ((2^b)^q+1)/(2^b+1)
    ∀R : Finset ℕ, (R⊆n.primeFactors ∧ (∀p∈R,3<p) ∧ 5∉R ∧
      (∀r, r.Prime → 3<r → r∣G → r∈R) ∧
      (∀p∈R, ∀t, t.Prime → 3<t → t∣p+1 → t∈R) ∧
      (∀p∈R, ¬p∣(2^b+1)*(1+3^(n.factorization 3))) ∧
      (∀p∈R, ∃r∈R, r∣G ∧ orderOf (-(((2:ℕ)^b : ℕ) : ZMod r))=q ∧ q∣r-1 ∧
        Relation.ReflTransGen (fun s t => s∈R ∧ t∈R ∧ t<s ∧ t∣s+1) r p)) → (¬(∃p∈R,3∣p+1) ∧ 12≤b ∧ 4∣b ∧ (b+1).Prime ∧
      2^(b+1)-1∈R ∧ 2^(b+2)-3∈R ∧ (∀k : ℕ, b≠2^k) ∧
      G*(∏p∈R,(p+1))=2^(b*(q-1))*(∏p∈R,p)) → q≤V

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro classify charged pure
  obtain ⟨U,hu⟩ := charged
  obtain ⟨V,hv⟩ := pure
  refine ⟨max 7 (max U V),?_⟩
  intro n e a hn hs he hm _ _ _ sieve _ _ _ _ _ _ _ _ q qp _ divides
  have four : a%4≠2 := sieve 2 (by decide)
  have eighteen : a%18≠9 := sieve 9 (by decide)
  by_cases hq : 7≤q
  · obtain ⟨b,ab⟩ := divides
    rw [Nat.mul_comm] at ab
    obtain ⟨R,layer,donor|balance⟩ := classify n b q hn hs he hm four eighteen qp hq ab
    · have := hu n b q hn hs he hm four eighteen qp hq ab R layer donor
      omega
    · have := hv n b q hn hs he hm four eighteen qp hq ab R layer balance
      omega
  · omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
