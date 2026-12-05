import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H1_R1

/-! Transfer a quasipolynomial van der Waerden bound to dyadic intervals. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R1_H1_R2

open Filter

/-- The quasipolynomial van der Waerden bound in binary scales.
For sufficiently large s the exponent C absorbs the length-dependent constant
in equation (1.3) of Quasipolynomial Bounds for Arithmetic Progressions. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C : ℕ, ∀ᶠ s : ℕ in atTop,
    ∀ c : ℕ → Fin (2 ^ s), ∃ a d : ℕ, 0 < d ∧
      ∀ i < k, a + i * d ∈ Finset.Icc 1 (2 ^ (s ^ C)) ∧ c (a + i * d) = c a

/-- A binary scale large enough to encode a polynomial palette still has
every fixed power bounded by the dyadic interval exponent. One may take
s equal to p times the ceiling binary logarithm of m+1, plus the threshold. -/
def H2 : Prop :=
  ∀ C p t : ℕ, ∀ᶠ m : ℕ in atTop, ∃ s : ℕ,
    t ≤ s ∧ (m + 1) ^ p ≤ 2 ^ s ∧ s ^ C ≤ m

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R1.H1 := by
  intro hRamsey hscale k hk _
  obtain ⟨C, hC⟩ := hRamsey k hk
  obtain ⟨t, ht⟩ := eventually_atTop.mp hC
  filter_upwards [hscale C 4 t] with m hm
  obtain ⟨s, hts, hcolors, hlength⟩ := hm
  intro c
  obtain ⟨a, d, hd, h⟩ := ht s hts (fun x ↦ Fin.castLE hcolors (c x))
  refine ⟨a, d, hd, ?_⟩
  intro i hi
  obtain ⟨hmem, heq⟩ := h i hi
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hmem
  exact ⟨Finset.mem_Icc.mpr ⟨hl, hu.trans (Nat.pow_le_pow_right (by decide) hlength)⟩,
    Fin.ext (congrArg (fun z : Fin (2 ^ s) ↦ z.val) heq)⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R1_H1_R2
