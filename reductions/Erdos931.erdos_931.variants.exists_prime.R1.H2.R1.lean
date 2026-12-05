import OMAReductions.R_Erdos931_erdos_931_variants_exists_prime_R1

/-!
For the prime-between-blocks variant, use a pair of 100-smooth numbers one or
two apart as a finite witness. Luca and Najman's corrected tables list every
such pair. The gap containing a pair then bounds both blocks. The first three
entries of the later block force a witness at separation at most 100. In the
remaining small spans, occurrences of primes at least 101 must match across
the blocks, leaving a finite list of Pell equations. Only the third hypothesis
retains unbounded spans without a smooth witness.

The cross-difference argument appears in Venkat's work and in the parent
reduction by dk8827. The finite computations and their bounds are on Daniel
Zagaynov's public fork. This file checks the implication in Lean.
-/

open Finset
namespace OMA.R_Erdos931_erdos_931_variants_exists_prime_R1_H2_R1

private theorem factor_bound {n d a b j p : ℕ} (ha : a ≤ d) (hj : j ∈ Icc 1 b)
    (blocks : (∏ i ∈ Icc 1 a, (n + i)).primeFactors =
      (∏ k ∈ Icc 1 b, (n + d + k)).primeFactors)
    (prime : p.Prime) (divides : p ∣ n + d + j) : p < d + j := by
  have right : p ∈ (∏ k ∈ Icc 1 b, (n + d + k)).primeFactors := by
    apply Nat.mem_primeFactors.mpr
    refine ⟨prime, divides.trans (dvd_prod_of_mem (fun k => n + d + k) hj), ?_⟩
    exact prod_ne_zero_iff.mpr fun k hk => by have := (mem_Icc.mp hk).1; omega
  rw [← blocks] at right
  obtain ⟨i, hi, hiDiv⟩ := (prime.prime.dvd_finsetProd_iff _).mp (Nat.mem_primeFactors.mp right).2.1
  obtain ⟨hi₁, hia⟩ := mem_Icc.mp hi
  have hj₁ := (mem_Icc.mp hj).1
  have bound := Nat.le_of_dvd (by omega : 0 < n + d + j - (n + i)) (Nat.dvd_sub divides hiDiv)
  omega

private theorem smooth_neighbors {n d a b : ℕ} (ha : a ≤ d) (hb : 3 ≤ b)
    (blocks : (∏ i ∈ Icc 1 a, (n + i)).primeFactors =
      (∏ k ∈ Icc 1 b, (n + d + k)).primeFactors) :
    (d ≤ 98 → ∀ j ∈ Icc 1 3, (fun m : ℕ => ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 100) (n + d + j)) ∧
    (d ≤ 99 → (fun m : ℕ => ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 100) (n + d + 1) ∧ (fun m : ℕ => ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 100) (n + d + 2)) ∧
    (d ≤ 100 → (fun m : ℕ => ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 100) (n + d + 1) ∧
      ((fun m : ℕ => ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 100) (n + d + 2) ∨ (fun m : ℕ => ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 100) (n + d + 3))) := by
  have bound (j : ℕ) (h₁ : 1 ≤ j) (h₂ : j ≤ 3) (p : ℕ) (hp : p.Prime)
      (hd : p ∣ n + d + j) : p < d + j :=
    factor_bound ha (mem_Icc.mpr ⟨h₁, h₂.trans hb⟩) blocks hp hd
  have small (j : ℕ) (h₁ : 1 ≤ j) (h₂ : j ≤ 3) (h : d+j ≤ 101) : (fun m : ℕ => ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 100) (n+d+j) := by
    intro p hp hd
    have := bound j h₁ h₂ p hp hd
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro hd j hj
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
    exact small j h₁ h₂ (by omega)
  · intro hd
    exact ⟨small 1 (by decide) (by decide) (by omega), small 2 (by decide) (by decide) (by omega)⟩
  · intro hd
    refine ⟨small 1 (by decide) (by decide) (by omega), ?_⟩
    by_cases first : (fun m : ℕ => ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 100) (n + d + 2)
    · exact Or.inl first
    · right
      dsimp only at first
      push Not at first
      obtain ⟨p, hp, hdiv, hbig⟩ := first
      have htop := bound 2 (by decide) (by decide) p hp hdiv
      have heq : p = 101 := by omega
      subst p
      intro q hq hdiv'
      have htop' := bound 3 (by decide) (by decide) q hq hdiv'
      by_contra! large
      have hn : q ≠ 102 := by rintro rfl; exact (by decide : ¬ Nat.Prime 102) hq
      have heq' : q = 101 := by omega
      subst q
      have h01 := Nat.dvd_sub hdiv' hdiv
      rw [show n + d + 3 - (n + d + 2) = 1 by omega] at h01
      exact (by decide : ¬ 101 ∣ 1) h01

/-- A prime-free gap containing a smooth neighbor pair cannot host equal-support blocks. -/
def H1 : Prop :=
  let S := (fun m : ℕ => ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 100)
  ∀ n d a b : ℕ, 3 ≤ b → b ≤ a → a ≤ d →
    (∏ i ∈ Icc 1 a, (n+i)).primeFactors = (∏ j ∈ Icc 1 b, (n+d+j)).primeFactors →
    (∃ x y : ℕ, n ≤ x ∧ x < y ∧ y ≤ x+2 ∧ y ≤ n+d+b ∧ S x ∧ S y) → ∃ q : ℕ, n ≤ q ∧ q ≤ n+d+b ∧ q.Prime

/-- In the remaining bounded-span geometries, equal supports force smooth neighbors. -/
def H2 : Prop :=
  let S := (fun m : ℕ => ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 100)
  ∀ n d a b : ℕ, 3 ≤ b → b ≤ a → a ≤ d →
    (∏ i ∈ Icc 1 a, (n+i)).primeFactors = (∏ j ∈ Icc 1 b, (n+d+j)).primeFactors →
    100 < d → d+b ≤ 198 → ∃ x y : ℕ, n ≤ x ∧ x < y ∧ y ≤ x+2 ∧ y ≤ n+d+b ∧ S x ∧ S y

/-- The unbounded, longer-separation case needs either a prime or smooth neighbors. -/
def H3 : Prop :=
  let S := (fun m : ℕ => ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 100)
  ∀ n d a b : ℕ, 3 ≤ b → b ≤ a → a ≤ d →
    (∏ i ∈ Icc 1 a, (n+i)).primeFactors = (∏ j ∈ Icc 1 b, (n+d+j)).primeFactors →
    100 < d → 198 < d+b → (∃ q : ℕ, n ≤ q ∧ q ≤ n+d+b ∧ q.Prime) ∨ (∃ x y : ℕ, n ≤ x ∧ x < y ∧ y ≤ x+2 ∧ y ≤ n+d+b ∧ S x ∧ S y)

theorem main : H1 → H2 → H3 → OMA.R_Erdos931_erdos_931_variants_exists_prime_R1.H2 := by
  intro anchored finite wide a b n m hba hb disjoint empty _ equal
  let d := m-n
  have ar : a ≤ d := by dsimp [d]; omega
  have align : n+d=m := by dsimp [d]; omega
  have blocks : (∏ i ∈ Icc 1 a, (n+i)).primeFactors =
      (∏ j ∈ Icc 1 b, (n+d+j)).primeFactors := by simpa only [align] using equal
  let S := (fun m : ℕ => ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 100)
  let hit : Prop := ∃ x y : ℕ, n ≤ x ∧ x < y ∧ y ≤ x+2 ∧ y ≤ n+d+b ∧ S x ∧ S y
  have noPrime : ¬(∃ q : ℕ, n ≤ q ∧ q ≤ n+d+b ∧ q.Prime) := by
    rintro ⟨q,h₁,h₂,hq⟩
    rw [align] at h₂
    exact empty q h₁ h₂ hq
  have noHit : ¬hit := fun pair => noPrime (anchored n d a b hb hba ar blocks pair)
  by_cases short : d ≤ 100
  · have h := (smooth_neighbors ar hb blocks).2.2 short
    apply noHit
    rcases h.2 with h₂ | h₃
    · exact ⟨n+d+1,n+d+2,by omega,by omega,by omega,by omega,h.1,h₂⟩
    · exact ⟨n+d+1,n+d+3,by omega,by omega,by omega,by omega,h.1,h₃⟩
  · have hd : 100 < d := by omega
    by_cases span : d+b ≤ 198
    · exact noHit (finite n d a b hb hba ar blocks hd span)
    · exact (wide n d a b hb hba ar blocks hd (by omega)).elim noPrime noHit

end OMA.R_Erdos931_erdos_931_variants_exists_prime_R1_H2_R1
