import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H3_R2_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R2_H1_R1_H1_R1

/-- Quantitative multicolour van der Waerden bound at dyadic lengths. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → 2 ≤ k % 5 → ∃ J : ℕ, ∀ j ≥ J, ∀ f : ℕ → Fin ((j+1)^3),
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a+i*d < 2^j ∧ f (a+i*d) = f a

/-- Cover an interval by translates of a dense block, assigning each point
a covering colour. Offsets are recorded by the image of zero plus a common shift. -/
def H2 : Prop :=
  ∃ B : ℝ, ∀ j : ℕ, ∀ S : Finset ℕ, S ⊆ Finset.Ico (2^j) (2^(j+1)) →
    B * (2:ℝ)^j / ((j:ℝ)+1)^2 < S.card →
    ∃ (f : ℕ → Fin ((j+1)^3)) (t : Fin ((j+1)^3) → ℤ),
      ∀ x < 2^j, ∃ y ∈ S, (y:ℤ) = x + t (f x)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R2_H1_R1.H1 := by
  intro hcolour hcover k hk hm
  obtain ⟨J, hJ⟩ := hcolour k hk hm
  obtain ⟨B, hB⟩ := hcover
  refine ⟨max B (((J:ℝ)+1)^2), ?_⟩
  intro j S hS hfree
  have hp : 0 < ((j:ℝ)+1)^2 := by positivity
  by_cases hj : J ≤ j
  · by_contra! h
    have hlarge := lt_of_le_of_lt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left B (((J:ℝ)+1)^2)) (by positivity)) hp.le) h
    obtain ⟨f,t,ht⟩ := hB j S hS hlarge
    obtain ⟨a,d,hd,ha⟩ := hJ j hj f
    obtain ⟨b,hb,he⟩ := ht a (by simpa using (ha 0 (by omega)).1)
    apply hfree
    refine ⟨b,d,hd,?_⟩
    intro i hi
    obtain ⟨y,hy,hey⟩ := ht _ (ha i hi).1
    rw [(ha i hi).2, Nat.cast_add] at hey
    have heq : y = b+i*d := by omega
    simpa [← heq] using hy
  · have hc : S.card ≤ 2^j := by
      simpa [pow_succ, Nat.mul_two] using Finset.card_le_card hS
    have hj' : (j:ℝ) ≤ J := by exact_mod_cast (show j ≤ J by omega)
    have hs : ((j:ℝ)+1)^2 ≤ ((J:ℝ)+1)^2 := by nlinarith [sq_nonneg ((J:ℝ)-j)]
    apply (le_div_iff₀ hp).2
    calc
      (S.card:ℝ) * ((j:ℝ)+1)^2 ≤ (2:ℝ)^j * ((j:ℝ)+1)^2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hp.le
      _ ≤ (2:ℝ)^j * max B (((J:ℝ)+1)^2) :=
        mul_le_mul_of_nonneg_left (hs.trans (le_max_right _ _)) (by positivity)
      _ = _ := mul_comm _ _

end OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R2_H1_R1_H1_R1
