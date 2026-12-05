import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R15_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R15_H1_R2_H1_R1

open scoped Classical

/-- Bound the number of primes with no smaller predecessor in the support. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, (¬ ∃ k : ℕ, Odd k ∧ a = 2*k) → 5 ≤ a →
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      ∀ S : Finset ℕ, 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
        u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p → (S.filter (fun y => ¬ ∃ x ∈ S, x < y ∧ x ∣ y+1)).card ≤ K

/-- Bound the number of primes reached along ascending successor-divisibility paths. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, (¬ ∃ k : ℕ, Odd k ∧ a = 2*k) → 5 ≤ a →
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      ∀ S : Finset ℕ, 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
        u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
      ∀ x ∈ S, (S.filter fun y => Relation.ReflTransGen
        (fun x y : ℕ => y ∈ S ∧ x < y ∧ x ∣ y+1) x y).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R15_H1_R2.H1 := by
  classical
  intro leaves paths c hc hfac
  obtain ⟨L, hL⟩ := leaves c hc hfac
  obtain ⟨D, hD⟩ := paths c hc hfac
  refine ⟨L * D, ?_⟩
  intro a ha hlo b u S hs hi hp he
  let roots := S.filter (fun y => ¬ ∃ x ∈ S, x < y ∧ x ∣ y+1)
  let edge := fun x y : ℕ => y ∈ S ∧ x < y ∧ x ∣ y+1
  let reach := fun x => S.filter fun y => Relation.ReflTransGen edge x y
  have cover (y : ℕ) : y ∈ S → ∃ x ∈ roots, Relation.ReflTransGen edge x y := by
    induction y using Nat.strong_induction_on with
    | h y ih =>
      intro hy
      by_cases pred : ∃ z ∈ S, z < y ∧ z ∣ y+1
      · obtain ⟨z, hz, hlt, hdvd⟩ := pred
        obtain ⟨x, hx, hpath⟩ := ih z hlt hz
        exact ⟨x, hx, hpath.tail ⟨hy, hlt, hdvd⟩⟩
      · exact ⟨y, Finset.mem_filter.mpr ⟨hy, pred⟩, .refl⟩
  have sub : S ⊆ roots.biUnion reach := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := cover y hy
    exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨hy, hxy⟩⟩
  calc
    S.card ≤ (roots.biUnion reach).card := Finset.card_le_card sub
    _ ≤ ∑ x ∈ roots, (reach x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ roots, D := Finset.sum_le_sum fun x hx =>
      hD a ha hlo S hs hi hp he x (Finset.mem_filter.mp hx).1
    _ = roots.card * D := by simp
    _ ≤ L * D := Nat.mul_le_mul_right D (hL a ha hlo S hs hi hp he)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R15_H1_R2_H1_R1
