import OMAReductions.R_oeis_a121571_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace OMA.R_oeis_a121571_R1_H3_R1

open scoped Classical

set_option maxRecDepth 3000 in
private theorem count_by_residue (P : ℕ → Prop) (B : ℕ) [DecidablePred P] :
    {m | m ≤ B ∧ P m}.ncard =
    ∑ r ∈ Finset.range 240,
      ((Finset.range (B / 240 + 1)).filter (fun q => 240*q+r ≤ B ∧ P (240*q+r))).card := by
  classical
  let L := (Finset.range (B+1)).filter P
  let Q (r : ℕ) := (Finset.range (B/240+1)).filter (fun q => 240*q+r ≤ B ∧ P (240*q+r))
  have eqL : {m | m ≤ B ∧ P m} = (↑L : Set ℕ) := by
    ext m
    change (m ≤ B ∧ P m) ↔ m ∈ (Finset.range (B+1)).filter P
    rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  rw [eqL, Set.ncard_coe_finset]
  change L.card = ∑ r ∈ Finset.range 240, (Q r).card
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun m _ => ⟨m%240,m/240⟩) ?_ ?_ ?_
  · intro m hm
    simp only [L, Finset.mem_filter, Finset.mem_range] at hm
    simp only [Finset.mem_sigma, Q, Finset.mem_filter, Finset.mem_range]
    have hx : 240*(m/240)+m%240=m := by omega
    rw [hx]
    exact ⟨by omega, by omega, by omega, hm.2⟩
  · intro a ha b hb eq
    have f := congrArg Sigma.fst eq
    have s := congrArg (fun t : (Σ _ : ℕ, ℕ) => t.2) eq
    change a%240=b%240 at f
    change a/240=b/240 at s
    omega
  · rintro ⟨r,q⟩ h
    simp only [Finset.mem_sigma, Q, Finset.mem_filter, Finset.mem_range] at h
    refine ⟨240*q+r, ?_, ?_⟩
    · simp only [L, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega,h.2.2.2⟩
    · have hr : (240*q+r)%240=r := by omega
      have hq : (240*q+r)/240=q := by omega
      simp [hr,hq]

/-- The 187 remaining residue classes. -/
def H1 : Prop :=
  (∑ r ∈ Finset.range 240, if r ≤ 67 ∨ (90 ≤ r ∧ r ≤ 144) ∨ (154 ≤ r ∧ r ≤ 212) ∨ (235 ≤ r ∧ r ≤ 239) then
      ((Finset.range (340250525752 / 240 + 1)).filter (fun q =>
        240*q+r ≤ 340250525752 ∧ 0 < 240*q+r ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card else 0) = 5484474704

/-- The 26 residue classes counted by large fixed cardinalities. -/
def H2 : Prop :=
  (∑ r ∈ Finset.range 240, if (68 ≤ r ∧ r ≤ 80) ∨ (213 ≤ r ∧ r ≤ 225) then
      ((Finset.range (340250525752 / 240 + 1)).filter (fun q =>
        240*q+r ≤ 340250525752 ∧ 0 < 240*q+r ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card else 0) = 12160353750

/-- The 19 residue classes where the upper and lower cardinalities meet. -/
def H3 : Prop :=
  (∑ r ∈ Finset.range 240, if (81 ≤ r ∧ r ≤ 89) ∨ r = 153 ∨ (226 ≤ r ∧ r ≤ 234) then
      ((Finset.range (340250525752 / 240 + 1)).filter (fun q =>
        240*q+r ≤ 340250525752 ∧ 0 < 240*q+r ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card else 0) = 12307990804

/-- The eight residue classes between 145 and 152. -/
def H4 : Prop :=
  (∑ r ∈ Finset.range 240, if (145 ≤ r ∧ r ≤ 152) then
      ((Finset.range (340250525752 / 240 + 1)).filter (fun q =>
        240*q+r ≤ 340250525752 ∧ 0 < 240*q+r ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card else 0) = 1379519046

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1.H3 := by
  intro h₁ h₂ h₃ h₄
  let count (r : ℕ) : ℕ := ((Finset.range (340250525752 / 240 + 1)).filter (fun q =>
        240*q+r ≤ 340250525752 ∧ 0 < 240*q+r ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card
  have regroup : {m : ℕ | 0 < m ∧ m ≤ 340250525752 ∧ ¬ OMA.S_oeis_a121571.Rep m} =
      {m : ℕ | m ≤ 340250525752 ∧ 0 < m ∧ ¬ OMA.S_oeis_a121571.Rep m} := by
    ext m
    exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩
  unfold OMA.R_oeis_a121571_R1.H3
  rw [regroup, count_by_residue (fun m => 0 < m ∧ ¬ OMA.S_oeis_a121571.Rep m)]
  change (∑ r ∈ Finset.range 240, count r) = 31332338304
  calc
    _ = (∑ r ∈ Finset.range 240, if r ≤ 67 ∨ (90 ≤ r ∧ r ≤ 144) ∨ (154 ≤ r ∧ r ≤ 212) ∨ (235 ≤ r ∧ r ≤ 239) then
      count r else 0) +
      (∑ r ∈ Finset.range 240, if (68 ≤ r ∧ r ≤ 80) ∨ (213 ≤ r ∧ r ≤ 225) then
      count r else 0) +
      (∑ r ∈ Finset.range 240, if (81 ≤ r ∧ r ≤ 89) ∨ r = 153 ∨ (226 ≤ r ∧ r ≤ 234) then
      count r else 0) +
      (∑ r ∈ Finset.range 240, if (145 ≤ r ∧ r ≤ 152) then
      count r else 0) := by
        simp only [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro r hr
        have bound : r < 240 := Finset.mem_range.mp hr
        split_ifs <;> omega
    _ = 31332338304 := by
      change (∑ r ∈ Finset.range 240, if r ≤ 67 ∨ (90 ≤ r ∧ r ≤ 144) ∨ (154 ≤ r ∧ r ≤ 212) ∨ (235 ≤ r ∧ r ≤ 239) then
      count r else 0) = 5484474704 at h₁
      change (∑ r ∈ Finset.range 240, if (68 ≤ r ∧ r ≤ 80) ∨ (213 ≤ r ∧ r ≤ 225) then
      count r else 0) = 12160353750 at h₂
      change (∑ r ∈ Finset.range 240, if (81 ≤ r ∧ r ≤ 89) ∨ r = 153 ∨ (226 ≤ r ∧ r ≤ 234) then
      count r else 0) = 12307990804 at h₃
      change (∑ r ∈ Finset.range 240, if (145 ≤ r ∧ r ≤ 152) then
      count r else 0) = 1379519046 at h₄
      rw [h₁, h₂, h₃, h₄]

end OMA.R_oeis_a121571_R1_H3_R1
