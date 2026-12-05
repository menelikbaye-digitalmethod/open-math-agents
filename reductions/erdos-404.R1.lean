import OMAStatements.S_erdos_404

/-!
The arithmetic step asks for a finite factorial subsum at every precision, with
the same prime and first index. The second step makes the choices compatible.
The compactness approach is described in Bado's *A p-adic Reduction for Subsums
of Factorials* and in the problem's desk notes.
-/

namespace OMA.R_erdos_404_R1

open Filter

/-- Finite congruence solvability at every precision for one fixed pair. -/
def H1 : Prop :=
  ∃ p : ℕ, p.Prime ∧ ∃ m : ℕ, 1 ≤ m ∧
    ∀ k : ℕ, ∃ A : Finset ℕ,
      A ⊆ Finset.Ico m (m + p * k + 1) ∧ m ∈ A ∧ p ^ k ∣ ∑ i ∈ A, i.factorial

/-- Finite congruence solutions with a fixed first index extend to an infinite sequence. -/
def H2 : Prop :=
  ∀ (p m : ℕ), p.Prime →
    (∀ k : ℕ, ∃ A : Finset ℕ,
      A ⊆ Finset.Ico m (m + p * k + 1) ∧ m ∈ A ∧ p ^ k ∣ ∑ i ∈ A, i.factorial) →
    ∃ a : ℕ → ℕ, StrictMono a ∧ a 0 = m ∧
      Tendsto (fun j : ℕ => padicValNat p (∑ i ∈ Finset.range (j + 1), (a i).factorial))
        atTop atTop

theorem main : H1 → H2 → type_of% @OMA.S_erdos_404.main := by
  rintro ⟨p, hp, m, hm, hfinite⟩ hbridge
  obtain ⟨a, ha, hfirst, htend⟩ := hbridge p m hp hfinite
  exact ⟨p, hp, a, ha, hfirst.symm ▸ hm, htend⟩

end OMA.R_erdos_404_R1
