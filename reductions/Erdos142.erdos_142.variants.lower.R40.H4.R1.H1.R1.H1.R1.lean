import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H4_R1_H1_R1

/-! A translate covering transfers a monochromatic progression into a dense set. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R1_H1_R1_H1_R1

open Filter Erdos142 OMA.R_Erdos142_erdos_142_variants_lower_R40

/-- Quantitative van der Waerden bound for a growing palette. -/
def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∀ᶠ t : ℕ in atTop,
    ∀ c : ℕ → Fin (16 ^ t), ∃ a d : ℕ, 0 < d ∧
      ∀ i < k, a + i * d ∈ Finset.Icc 1 (4 ^ (2 ^ t)) ∧ c (a + i * d) = c a

/-- A dense subset of an interval covers the interval by few integer translates.
The palette allows the logarithmic loss of a greedy covering argument. -/
def H2 : Prop :=
  ∀ᶠ t : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (4 ^ (2 ^ t)) →
    4 ^ (2 ^ t) < 4 ^ t * S.card →
    ∃ b : Fin (16 ^ t) → ℤ, ∀ x ∈ Finset.Icc 1 (4 ^ (2 ^ t) : ℕ),
      ∃ j, ∃ y ∈ S, (y : ℤ) = x + b j

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R1_H1_R1.H1 := by
  classical
  intro hcolor hcover k hk
  filter_upwards [hcolor k hk, hcover] with t hc hb
  obtain ⟨S, hsub, hfree, he⟩ := exists_maximizer (k := k) (by omega) (4 ^ (2 ^ t))
  rw [he]
  by_contra! h
  obtain ⟨b, hcovered⟩ := hb S hsub h
  let c (x : ℕ) : Fin (16 ^ t) :=
    if hx : x ∈ Finset.Icc 1 (4 ^ (2 ^ t) : ℕ) then (hcovered x hx).choose
    else ⟨0, by positivity⟩
  have htranslate (x : ℕ) (hx : x ∈ Finset.Icc 1 (4 ^ (2 ^ t) : ℕ)) :
      ∃ y ∈ S, (y : ℤ) = x + b (c x) := by
    simpa only [c, dif_pos hx] using (hcovered x hx).choose_spec
  obtain ⟨a, d, hd, hterms⟩ := hc c
  have ha := (hterms 0 (by omega)).1
  simp only [zero_mul, add_zero] at ha
  obtain ⟨z, _, hz⟩ := htranslate a ha
  apply (apFree_iff (by omega : 1 < k)).mp hfree
  refine ⟨z, d, hd, ?_⟩
  intro i hi
  obtain ⟨hx, hcol⟩ := hterms i hi
  obtain ⟨y, hy, hey⟩ := htranslate _ hx
  rw [hcol] at hey
  push_cast at hey
  have hzy : z + i * d = y := by omega
  simpa only [hzy, Finset.mem_coe] using hy

end OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R1_H1_R1_H1_R1
