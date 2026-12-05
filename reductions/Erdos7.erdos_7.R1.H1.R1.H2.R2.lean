import OMAReductions.R_Erdos7_erdos_7_R1_H1_R1

/-! For a prime p, remove all moduli divisible by p whenever their chosen
classes omit a residue modulo p. A missing residue for the remaining
family then lifts by CRT. This reduces the 2-or-3 obstruction to families
that occupy every residue at every prime in their support. -/
namespace OMA.R_Erdos7_erdos_7_R1_H1_R1_H2_R2

def H1 : Prop :=
  ∀ (D : Finset ℕ) (r : ℕ → ℤ) (p : ℕ) (x b : ℤ), p.Prime →
    (∀ d ∈ D, ¬p ∣ d → ¬(d : ℤ) ∣ x-r d) →
    (∀ d ∈ D, p ∣ d → ¬(p : ℤ) ∣ b-r d) →
    ∃ z : ℤ, ∀ d ∈ D, ¬(d : ℤ) ∣ z-r d

def H2 : Prop :=
  ∀ (D : Finset ℕ) (r : ℕ → ℤ),
    (∀ d ∈ D, 1 < d ∧ Odd d ∧ ¬3 ∣ d) →
    (¬∃ (p : ℕ) (b : ℤ), p.Prime ∧ (∃ d ∈ D, p ∣ d) ∧
      ∀ d ∈ D, p ∣ d → ¬(p : ℤ) ∣ b-r d) →
    ∃ z : ℤ, ∀ d ∈ D, ¬(d : ℤ) ∣ z-r d

theorem main : H1 → H2 → OMA.R_Erdos7_erdos_7_R1_H1_R1.H2 := by
  classical
  intro peel hard D
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    intro r good
    by_cases ex : ∃ (p : ℕ) (b : ℤ), p.Prime ∧ (∃ d ∈ D, p ∣ d) ∧
      ∀ d ∈ D, p ∣ d → ¬(p : ℤ) ∣ b-r d
    · obtain ⟨p,b,hp,⟨d,hd,hpd⟩,hb⟩ := ex
      let S := D.filter (fun e => ¬p ∣ e)
      have hSD : S ⊆ D := Finset.filter_subset _ _
      have hlt : S ⊂ D := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hSD, ?_⟩
        intro heq
        exact (Finset.mem_filter.mp (show d ∈ S from heq.symm ▸ hd)).2 hpd
      obtain ⟨x,hx⟩ := ih S hlt r (fun d hd => good d (hSD hd))
      exact peel D r p x b hp (fun e he hpe => hx e (Finset.mem_filter.mpr ⟨he,hpe⟩)) hb
    · exact hard D r good ex

end OMA.R_Erdos7_erdos_7_R1_H1_R1_H2_R2

