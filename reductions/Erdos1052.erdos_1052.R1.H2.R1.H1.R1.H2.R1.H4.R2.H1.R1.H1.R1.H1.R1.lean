import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H1.R1.H1.R1.H1.R1
-- Credit: @RGerhardt-Pressmind

/-!
The parent bounds the power of 257 in the dyadic allocation. After removing
the six fixed primes, the weight is one plus the sum of the remaining
257-adic valuations. A bound on the number of positive summands and a bound
on each contribution bound this sum. The two arithmetic steps retain both
residual equations and the allowed fixed-prime allocations.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H1_R1
open Finset

private theorem bound_contributions {U : Finset ℕ} {C V : ℕ}
    (count : (U.filter (fun r => 257∣r+1)).card≤C)
    (each : ∀ r∈U, (r+1).factorization 257≤V) :
    (∑ r∈U, (r+1).factorization 257)≤C*V := by
  let K := U.filter (fun r => 257∣r+1)
  calc
    (∑ r∈U, (r+1).factorization 257) = ∑ r∈K, (r+1).factorization 257 := by
      symm
      apply sum_subset (filter_subset _ _)
      intro r mem off
      exact Nat.factorization_eq_zero_of_not_dvd (fun div => off (mem_filter.mpr ⟨mem,div⟩))
    _ ≤ ∑ _r∈K, V := sum_le_sum (fun r hr => each r (mem_filter.mp hr).1)
    _ = K.card*V := by simp
    _ ≤ C*V := Nat.mul_le_mul_right V count

/-- Remove the fixed prime factors from the global and dyadic equations. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) →
    padicValNat 2 n % 16=8 → Even (n.factorization 257) → 5∣n →
    let a := padicValNat 2 n
    let e := n.factorization 257
    let P := (n.primeFactors.erase 2).filter (fun p => ¬p∈({257}:Finset ℕ))
    ∀ X ⊆ P, ∀ i j : ℕ,
    (2^a+1)*(∏ p∈X,(p+1)) = 2^i*257^j*(∏ p∈X,p) →
    let F : Finset ℕ := {3,5,7,19,31,223}
    let R := P \ F
    let U := X \ F
    j=1 ∨ 488≤a ∧ ¬257∣a ∧ (∀ s : ℕ, s.Prime → s ∣ a/8 → 61 ≤ s) ∧ 0<e ∧ 1024∣e ∧ 8*j≤a ∧ e=1+∑ r∈R,(r+1).factorization 257 ∧ 178≤j ∧
      ((607∈R ∧ 991∉R) ∨ (607∉R ∧ 991∈R)) ∧
      (∀ r∈R, 607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1) ∧
      j=1+∑ r∈U,(r+1).factorization 257 ∧
      (2^a+1)*(257^e+1)*2^18*(∏ r∈R,(r+1)) = 2^(a+1)*257^e*131347*(∏ r∈R,r) ∧
      ∃ u v : ℕ, (u,v)∈([(0,1),(5,19),(8,223),(5,31),(13,19*223),
        (10,19*31),(13,223*31),(18,131347)] : List (ℕ×ℕ)) ∧
        (2^a+1)*2^u*(∏ r∈U,(r+1)) = 2^i*257^j*v*(∏ r∈U,r)

/-- Bound how many remaining dyadic factors have a successor divisible by 257. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ (a e i j : ℕ) (R U : Finset ℕ),
    a%16=8 → U⊆R → 488≤a → ¬257∣a → (∀ s : ℕ, s.Prime → s ∣ a/8 → 61 ≤ s) → 0<e → 1024∣e →
    8*j≤a → e=1+∑ r∈R,(r+1).factorization 257 →
    178≤j →
    ((607∈R ∧ 991∉R) ∨ (607∉R ∧ 991∈R)) →
    (∀ r∈R, 607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1) →
    j=1+∑ r∈U,(r+1).factorization 257 →
    (2^a+1)*(257^e+1)*2^18*(∏ r∈R,(r+1)) = 2^(a+1)*257^e*131347*(∏ r∈R,r) →
    (∃ u v : ℕ, (u,v)∈([(0,1),(5,19),(8,223),(5,31),(13,19*223),
      (10,19*31),(13,223*31),(18,131347)] : List (ℕ×ℕ)) ∧
      (2^a+1)*2^u*(∏ r∈U,(r+1)) = 2^i*257^j*v*(∏ r∈U,r)) →
    (U.filter (fun r => 257∣r+1)).card≤C

/-- Bound the 257-adic valuation of each remaining dyadic successor. -/
def H3 : Prop :=
  ∃ V : ℕ, ∀ (a e i j : ℕ) (R U : Finset ℕ),
    a%16=8 → U⊆R → 488≤a → ¬257∣a → (∀ s : ℕ, s.Prime → s ∣ a/8 → 61 ≤ s) → 0<e → 1024∣e →
    8*j≤a → e=1+∑ r∈R,(r+1).factorization 257 →
    178≤j →
    ((607∈R ∧ 991∉R) ∨ (607∉R ∧ 991∈R)) →
    (∀ r∈R, 607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1) →
    j=1+∑ r∈U,(r+1).factorization 257 →
    (2^a+1)*(257^e+1)*2^18*(∏ r∈R,(r+1)) = 2^(a+1)*257^e*131347*(∏ r∈R,r) →
    (∃ u v : ℕ, (u,v)∈([(0,1),(5,19),(8,223),(5,31),(13,19*223),
      (10,19*31),(13,223*31),(18,131347)] : List (ℕ×ℕ)) ∧
      (2^a+1)*2^u*(∏ r∈U,(r+1)) = 2^i*257^j*v*(∏ r∈U,r)) →
    ∀ r∈U, (r+1).factorization 257≤V

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1.H1 := by
  rintro norm ⟨C,count⟩ ⟨V,each⟩
  refine ⟨1+C*V,?_⟩
  intro n perfect unique h8 even five
  dsimp only
  intro X sub i j input
  have data := norm n perfect unique h8 even five X sub i j input
  dsimp only at data
  obtain one | ⟨large,nondiv,rough,ep,ed,scale,budget,profile,seventh,pr,total,global,allocation⟩ := data
  · omega
  · let P := (n.primeFactors.erase 2).filter (fun p => ¬p∈({257}:Finset ℕ))
    let F : Finset ℕ := {3,5,7,19,31,223}
    let R := P \ F
    let U := X \ F
    have inside : U⊆R := by
      intro r hr
      obtain ⟨hx,off⟩ := mem_sdiff.mp hr
      exact mem_sdiff.mpr ⟨sub hx,off⟩
    have c := count _ _ i j R U h8 inside large nondiv rough ep ed scale budget profile seventh pr total global allocation
    have v := each _ _ i j R U h8 inside large nondiv rough ep ed scale budget profile seventh pr total global allocation
    rw [total]
    exact Nat.add_le_add_left (bound_contributions c v) 1

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H1_R1
