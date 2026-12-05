import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R3_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R3_H2_R2_H1_R1

/-- A finite family of nonempty closed intervals admits a transversal
of size at most the size of a disjoint subfamily. -/
def H1 : Prop :=
  ∀ F : Finset (ℕ × ℕ), (∀ e ∈ F, e.1 ≤ e.2) →
    ∃ D ⊆ F, ∃ T : Finset ℕ,
      (∀ e ∈ D, ∀ f ∈ D, e ≠ f → e.2 < f.1 ∨ f.2 < e.1) ∧
      T.card ≤ D.card ∧ ∀ e ∈ F, ∃ t ∈ T, e.1 ≤ t ∧ t ≤ e.2

/-- A uniform packing bound for separated pairs of simple odd prime factors
whose smaller member divides the successor of the larger. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    ∀ D : Finset (ℕ × ℕ),
      (∀ e ∈ D, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 < e.2 ∧ e.1 ∣ 1 + e.2) →
      (∀ e ∈ D, ∀ f ∈ D, e ≠ f → e.2 < f.1 ∨ f.2 < e.1) → D.card ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R3_H2_R2.H1 := by
  classical
  rintro h ⟨A, hA⟩
  refine ⟨A, ?_⟩
  intro n hn S
  let F := (S ×ˢ S).filter (fun e => e.1 < e.2 ∧ e.1 ∣ 1 + e.2)
  have memF (e : ℕ × ℕ) : e ∈ F ↔
      e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 < e.2 ∧ e.1 ∣ 1 + e.2 := by
    simp [F, and_assoc]
  obtain ⟨D, hD, T, hsep, hcard, hhit⟩ :=
    h F (fun e he => ((memF e).mp he).2.2.1.le)
  refine ⟨T, hcard.trans (hA n hn D (fun e he => (memF e).mp (hD he)) hsep), ?_⟩
  intro p hp q hq hpq hd
  exact hhit (p, q) ((memF (p, q)).mpr ⟨hp, hq, hpq, hd⟩)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R3_H2_R2_H1_R1
