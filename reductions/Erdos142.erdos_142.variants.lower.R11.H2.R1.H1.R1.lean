import OMAReductions.R_Erdos142_erdos_142_variants_lower_R11_H2_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R1_H1_R1

open Filter

/-- The integer interval bound at a single length for each density. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ D : ℕ, 0 < D ∧ ∀ᶠ m : ℕ in atTop,
    let N := 4 ^ (m ^ D)
    ∀ S : Finset ℕ, S ⊆ Finset.range N → N ≤ 2 ^ m * S.card →
      ∃ b e : ℕ, 0 < e ∧ ∀ i < k, b + i * e ∈ S

/-- Some translated window attains at least the ambient density:
each residue occurs once at each offset as the translate varies. -/
def H2 : Prop :=
  ∀ p N : ℕ, p.Prime → N ≤ p → ∀ A : Finset (ZMod p),
    ∃ t : ZMod p, ∃ S : Finset ℕ, S ⊆ Finset.range N ∧
      N * A.card ≤ p * S.card ∧ ∀ x ∈ S, t + (x : ZMod p) ∈ A

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R1.H1 := by
  intro hinterval hwindow k hk
  obtain ⟨D, hD, hbound⟩ := hinterval k hk
  refine ⟨D, hD, ?_⟩
  filter_upwards [hbound] with m hm
  intro p hp hpN A hA
  let N : ℕ := 4 ^ (m ^ D)
  obtain ⟨t, S, hS, hcard, hmem⟩ := hwindow p N hp hpN A
  have hmul : N * p ≤ (2 ^ m * S.card) * p := calc
    N * p ≤ N * (2 ^ m * A.card) := Nat.mul_le_mul_left _ hA
    _ = 2 ^ m * (N * A.card) := by ring
    _ ≤ 2 ^ m * (p * S.card) := Nat.mul_le_mul_left _ hcard
    _ = _ := by ring
  obtain ⟨b, e, he, hprog⟩ := hm S hS (Nat.le_of_mul_le_mul_right hmul hp.pos)
  have hfirst := Finset.mem_range.mp (hS (hprog 1 (by omega)))
  simp only [one_mul] at hfirst
  have hep : e < p := by change N ≤ p at hpN; change b + e < N at hfirst; omega
  refine ⟨t + (b : ZMod p), (e : ZMod p), ?_, ?_⟩
  · intro hz
    have hv := congrArg ZMod.val hz
    simp [ZMod.val_natCast_of_lt hep] at hv
    omega
  · intro i hi
    simpa only [Nat.cast_add, Nat.cast_mul, add_assoc] using hmem _ (hprog i hi)

end OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R1_H1_R1
