import OMAReductions.R_Erdos955_erdos_955_R1

open scoped Classical
namespace OMA.R_Erdos955_erdos_955_R1_H2_R1

/-- Primes and inputs with an aliquot sum no larger than the cube root of
the counting endpoint together have natural density zero. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
  m * ((Finset.range N).filter (fun x => x.Prime ∨ (∑ d ∈ x.properDivisors, d)^3 ≤ N)).card ≤ N

/-- It remains to control only the large-image part of a sparse set,
and only for nonprime inputs. The cutoff grows with the counting endpoint. -/
def H2 : Prop := ∀ A : Set ℕ,
  (∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    m * ((Finset.range N).filter (fun n => n ∈ A)).card ≤ N) →
  ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    m * ((Finset.range N).filter (fun x => ¬ x.Prime ∧ N < (∑ d ∈ x.properDivisors, d)^3 ∧
      (∑ d ∈ x.properDivisors, d) ∈ A)).card ≤ N

theorem main : H1 → H2 → OMA.R_Erdos955_erdos_955_R1.H2 := by
  intro hsmall hlarge A hA m hm
  obtain ⟨N₁, h₁⟩ := hsmall (2*m) (by omega)
  obtain ⟨N₂, h₂⟩ := hlarge A hA (2*m) (by omega)
  refine ⟨max N₁ N₂, fun N hN => ?_⟩
  specialize h₁ N (by omega)
  specialize h₂ N (by omega)
  let s (x : ℕ) := ∑ d ∈ x.properDivisors, d
  let small := (Finset.range N).filter (fun x => x.Prime ∨ s x ^ 3 ≤ N)
  let large := (Finset.range N).filter (fun x => ¬x.Prime ∧ N < s x ^ 3 ∧ s x ∈ A)
  let allHits := (Finset.range N).filter (fun x => s x ∈ A)
  have hsub : allHits ⊆ small ∪ large := by
    intro x hx
    obtain ⟨hr, ha⟩ := Finset.mem_filter.mp hx
    by_cases h : x.Prime ∨ s x^3 ≤ N
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hr, fun hp => h (.inl hp), Nat.lt_of_not_ge (fun hh => h (.inr hh)), ha⟩)
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le small large)
  change 2*m*small.card ≤ N at h₁
  change 2*m*large.card ≤ N at h₂
  change m*allHits.card ≤ N
  nlinarith [Nat.mul_le_mul_left m hc]
end OMA.R_Erdos955_erdos_955_R1_H2_R1
