import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R4
import Mathlib

/-!
# Base change for summability along geometric scales

The target is step H1 of reduction R3.H2.R4 of Erdős 142: the four-term extremal densities
r_4(4^j) / 4^j are summable. The same quantity on the ternary scales, r_4(3^j) / 3^j, is the open
step H1 of the merged reduction R3.H2.R3.H1.R3.H2.R4. This file joins the two cores: summability
on one geometric scale implies summability on any other.

H1 is a general lemma about nonnegative monotone sequences g and bases a, b ≥ 2. Put
m(j) = ⌈log_a b^j⌉ (Nat.clog). Then b^j ≤ a^m(j) < a b^j, so by monotonicity
g(b^j) / b^j ≤ a · g(a^m(j)) / a^m(j). The map j ↦ m(j) need not be injective when a > b, but
m(j + a) > m(j) because b^a > a; so on each residue class j ≡ r mod a it is strictly increasing,
the comparison series is a subseries of the a-adic one, and the b-adic series is summable class
by class.

H2 is the open core: summability on the scales 3^j, character for character the open leaf
R3.H2.R3.H1.R3.H2.R4.H1. It is equivalent to the target, not stronger: H1 with (a, b) = (4, 3)
gives the converse direction (main only uses (a, b) = (3, 4)). Both statements are equivalent to
the convergence of the sum of r_4(n) / n^2, which is beyond the known bounds for r_4.

The monotonicity of r_4 in the length of the interval is proved inline, adapted from the inline
lemma card_le_maxCard of the merged reduction lower.R2 and from our proof of R4.H1.R13.H1.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R31

open Erdos142 Filter

/-- Summability of g(a^j) / a^j along one geometric scale implies it along any other, for every
nonnegative monotone g. -/
def H1 : Prop :=
  ∀ (g : ℕ → ℝ) (a b : ℕ), (∀ n, 0 ≤ g n) → Monotone g → 2 ≤ a → 2 ≤ b →
    Summable (fun j : ℕ ↦ g (a ^ j) / (a : ℝ) ^ j) →
    Summable (fun j : ℕ ↦ g (b ^ j) / (b : ℝ) ^ j)

/-- The four-term extremal densities on the ternary scales 3^j are summable. -/
def H2 : Prop := Summable (fun j : ℕ ↦ (r 4 (3 ^ j) : ℝ) / (3 : ℝ) ^ j)

/-- A progression-free subset of an interval is no larger than the extremal function. -/
lemma card_le_maxCard' {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    S.card ≤ Set.IsAPOfLengthFree.maxCard k N := by
  unfold Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨U, hU, _, rfl⟩
    exact (Finset.card_mono hU).trans_eq (Nat.card_Icc 1 N)
  · exact ⟨S, hS, hfree, rfl⟩

/-- The extremal function is monotone in the length of the interval. -/
lemma maxCard_mono (k : ℕ) : Monotone (fun N : ℕ ↦ (Set.IsAPOfLengthFree.maxCard k N : ℝ)) := by
  apply monotone_nat_of_le_succ
  intro N
  have : Set.IsAPOfLengthFree.maxCard k N ≤ Set.IsAPOfLengthFree.maxCard k (N + 1) := by
    apply csSup_le'
    rintro _ ⟨S, hS, hfree, rfl⟩
    exact card_le_maxCard' (hS.trans (Finset.Icc_subset_Icc_right (Nat.le_succ N))) hfree
  exact_mod_cast this

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4.H1 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  have h3 : Summable (fun j : ℕ ↦ (r 4 (3 ^ j) : ℝ) / ((3 : ℕ) : ℝ) ^ j) := by
    simpa using h2
  have h4 := h1 (fun n ↦ (r 4 n : ℝ)) 3 4 (fun _ ↦ Nat.cast_nonneg _) (maxCard_mono 4)
    (by norm_num) (by norm_num) h3
  show Summable (fun j : ℕ ↦ (r 4 (4 ^ j) : ℝ) / (4 : ℝ) ^ j)
  simpa using h4

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R31
