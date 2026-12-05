import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R1
import Mathlib

-- Reduction Erdos1191.erdos_1191.parts.i.R1.H2.R3 of step Erdos1191.erdos_1191.parts.i.R1.H2
-- Credit: @PetrouilFan

/-!
# Set-intersection form of the bounded-annulus step

The target hypothesis counts a Sidon set through dyadic endpoints with the
finset filter cardinality `(S.filter (· ≤ 2 ^ R)).card`, and the extra
annulus count with another filter. Both counts can be written as the
cardinality of the intersection of `S` (as a set) with a predicate, and the
transfer is proved outright from `Set.ncard_coe_finset`.

`H1` states the step in that set-intersection form; it is the genuine open
core and asks for no answer. `H2` is the upstream-proved transfer lemma.
The glue converts the filter-form premise into set form with `H2`, applies
`H1`, and converts the set-form conclusion back to filter form with `H2`.
Neither hypothesis restates the target and neither depends on an answer.
-/

namespace OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R3

open Set

/-- Open core: the step written with set-intersection cardinalities. -/
def H1 : Prop :=
  ∀ L R₀ : ℕ, 16 ≤ R₀ → 1 ≤ L →
    ∃ K : ℕ, 2 * R₀ + L ≤ K ∧
      ∀ S : Finset ℕ, (↑S : Set ℕ) ⊆ Set.Icc 1 (2 ^ K) → IsSidon (↑S : Set ℕ) →
        (∃ R ∈ Set.Icc R₀ (K - L),
          ((↑S : Set ℕ) ∩ {a : ℕ | a ≤ 2 ^ R}).ncard ^ 2 * R ≤ 512 * 2 ^ R) →
        ∃ R ∈ Set.Icc R₀ (K - L),
          ((↑S : Set ℕ) ∩ {a : ℕ | a ≤ 2 ^ R}).ncard ^ 2 * R ≤ 512 * 2 ^ R ∧
          2 ^ L * ((↑S : Set ℕ) ∩ {a : ℕ | 2 ^ R < a ∧ a ≤ 2 ^ (R + L)}).ncard ^ 2 * (R + L) ≤
            2 ^ (R + L)

/-- Upstream-proved bridge: filter cardinality equals set-intersection ncard. -/
def H2 : Prop :=
  ∀ (S : Finset ℕ) (p : ℕ → Prop) [DecidablePred p],
    (S.filter p).card = ((↑S : Set ℕ) ∩ {a : ℕ | p a}).ncard

/-- H2 is proved outright from the mathlib lemma `Set.ncard_coe_finset`. -/
lemma bridge : H2 := by
  intro S p hp
  classical
  rw [← Set.ncard_coe_finset (S.filter p)]
  congr 1
  ext a
  simp

theorem main : H1 → H2 → OMA.R_Erdos1191_erdos_1191_parts_i_R1.H2 := by
  intro hSet hcard L R₀ hR0 hL
  obtain ⟨K, hK, hKprop⟩ := hSet L R₀ hR0 hL
  refine ⟨K, hK, ?_⟩
  intro S hsub hsid hwit
  have hwitSet :
      ∃ R ∈ Set.Icc R₀ (K - L),
        ((↑S : Set ℕ) ∩ {a : ℕ | a ≤ 2 ^ R}).ncard ^ 2 * R ≤ 512 * 2 ^ R := by
    rcases hwit with ⟨R, hR, hc⟩
    refine ⟨R, hR, ?_⟩
    simpa [hcard S (fun a : ℕ => a ≤ 2 ^ R)] using hc
  obtain ⟨R, hRmem, hRbase, hRann⟩ := hKprop S hsub hsid hwitSet
  refine ⟨R, hRmem, ?_, ?_⟩
  · simpa [hcard S (fun a : ℕ => a ≤ 2 ^ R)] using hRbase
  · simpa [hcard S (fun a : ℕ => 2 ^ R < a ∧ a ≤ 2 ^ (R + L))] using hRann

end OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R3
