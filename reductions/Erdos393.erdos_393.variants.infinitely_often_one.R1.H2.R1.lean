import OMAReductions.R_Erdos393_erdos_393_variants_infinitely_often_one_R1

-- Reduction Erdos393.erdos_393.variants.infinitely_often_one.R1.H2.R1 of step Erdos393.erdos_393.variants.infinitely_often_one.R1.H2
-- Credit: @Alewawa

namespace OMA.R_Erdos393_erdos_393_variants_infinitely_often_one_R1_H2_R1

def H1 : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, ∃ a b : ℕ,
    a < b ∧ a.Coprime b ∧ a * b = n.factorial ∧ b - a ≤ n

def H2 : Prop :=
  ∀ a b : ℕ, a < b → a.Coprime b → (b - a).Coprime (a * b)

theorem main : H1 → H2 → OMA.R_Erdos393_erdos_393_variants_infinitely_often_one_R1.H2 := by
  intro hclose hgap N
  obtain ⟨n, hn, a, b, hab, hcop, hprod, hbound⟩ := hclose N
  have hdvd : b - a ∣ a * b := by
    rw [hprod]
    exact Nat.dvd_factorial (Nat.sub_pos_of_lt hab) hbound
  have hdiff : b - a = 1 := (hgap a b hab hcop).eq_one_of_dvd hdvd
  have hb : b = a + 1 := by omega
  refine ⟨n, hn, 2 * a + 1, ?_⟩
  rw [← hprod, hb]
  ring

end OMA.R_Erdos393_erdos_393_variants_infinitely_often_one_R1_H2_R1
