import OMAReductions.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R1

-- Reduction Arxiv.2610.08796.exists_isPolyTime_bayesNash.R1.H3.R1 of step Arxiv.2610.08796.exists_isPolyTime_bayesNash.R1.H3
-- Credit: @Katsurado

namespace OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R1_H3_R1

open ComplexityTheory Arxiv.«2610.08796»

/-- Select two boundary flags per column and a Boolean mask of allowed entries.
The two rational feasibility witnesses are independent once these bits are fixed.
Allowed entries may have zero mass, even an entire column of them. -/
def H1 : Prop :=
  ∃ mask : GameInput → List Bool × List Bool × List (List Bool), IsPolyTime mask ∧ ∀ g : GameInput, g.Valid →
    let positive (t : Fin g.numTargets) := (mask g).1[t.val]?.getD false = true
    let belowOne (t : Fin g.numTargets) := (mask g).2.1[t.val]?.getD false = true
    let allowed (i : Fin g.numTypes) (t : Fin g.numTargets) :=
      ((mask g).2.2[i.val]?.getD [])[t.val]?.getD false = true
    let feasible (y : List (List ℚ)) :=
      let row (i : Fin g.numTypes) := y[i.val]?.getD []
      let mass (i : Fin g.numTypes) (t : Fin g.numTargets) := (row i)[t.val]?.getD 0
      let gain (t : Fin g.numTargets) :=
        (∑ i : Fin g.numTypes, g.prior i * mass i t) *
          ((g.defenderPayoff t).2 - (g.defenderPayoff t).1)
      y.length = g.numTypes ∧
      (∀ i, (row i).length = g.numTargets ∧ (∑ t, mass i t) = 1 ∧ ∀ t, 0 ≤ mass i t) ∧
      (∀ i t, 0 < mass i t → allowed i t) ∧
      ∀ t u, positive t → belowOne u → gain u ≤ gain t
    (∃ x : List ℚ,
      let coord (t : Fin g.numTargets) := x[t.val]?.getD 0
      let value (i : Fin g.numTypes) (t : Fin g.numTargets) :=
        (1 - coord t) * (g.attackerPayoff i t).1 + coord t * (g.attackerPayoff i t).2
      x.length = g.numTargets ∧ (∑ t, coord t) = (g.1 : ℚ) ∧
      (∀ t, 0 ≤ coord t ∧ coord t ≤ 1) ∧
      (∀ t, (positive t ↔ 0 < coord t) ∧ (belowOne t ↔ coord t < 1)) ∧
      ∀ i t u, allowed i t → value i u ≤ value i t) ∧
    ∃ y, feasible y

/-- Refine a feasible mask into the exact support of a stochastic table. The
linear constraints here use row weights and column gains. They require neither
the rational first vector nor the utilities used to compare entries in a row.
The output retains the original column flags. -/
def H2 : Prop :=
  ∀ mask : GameInput → List Bool × List Bool × List (List Bool), IsPolyTime mask →
  ∃ exactMask : GameInput → List Bool × List Bool × List (List Bool), IsPolyTime exactMask ∧ ∀ g : GameInput, g.Valid →
    let positive (t : Fin g.numTargets) := (mask g).1[t.val]?.getD false = true
    let belowOne (t : Fin g.numTargets) := (mask g).2.1[t.val]?.getD false = true
    let allowed (i : Fin g.numTypes) (t : Fin g.numTargets) :=
      ((mask g).2.2[i.val]?.getD [])[t.val]?.getD false = true
    let feasible (y : List (List ℚ)) :=
      let row (i : Fin g.numTypes) := y[i.val]?.getD []
      let mass (i : Fin g.numTypes) (t : Fin g.numTargets) := (row i)[t.val]?.getD 0
      let gain (t : Fin g.numTargets) :=
        (∑ i : Fin g.numTypes, g.prior i * mass i t) *
          ((g.defenderPayoff t).2 - (g.defenderPayoff t).1)
      y.length = g.numTypes ∧
      (∀ i, (row i).length = g.numTargets ∧ (∑ t, mass i t) = 1 ∧ ∀ t, 0 ≤ mass i t) ∧
      (∀ i t, 0 < mass i t → allowed i t) ∧
      ∀ t u, positive t → belowOne u → gain u ≤ gain t
    (∃ y, feasible y) →
      (exactMask g).1 = (mask g).1 ∧ (exactMask g).2.1 = (mask g).2.1 ∧
      ∃ y, feasible y ∧ ∀ (i : Fin g.numTypes) (t : Fin g.numTargets),
        (((exactMask g).2.2[i.val]?.getD [])[t.val]?.getD false = true ↔
          0 < (y[i.val]?.getD [])[t.val]?.getD 0)

/-- Any exact support selector supplies the weaker mask and both witnesses. -/
theorem mask_of_exact (h : OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R1.H3) : H1 := by
  obtain ⟨mask, hpoly, hmask⟩ := h
  refine ⟨mask, hpoly, ?_⟩
  intro g hg
  obtain ⟨⟨x,y⟩, heq, hbits⟩ := hmask g hg
  obtain ⟨hxlen, hylen, hxsum, hbounds, hrows, hbest, horder⟩ := heq
  constructor
  · refine ⟨x, hxlen, hxsum, hbounds, ?_, ?_⟩
    · intro t
      exact ⟨(hbits t).1, (hbits t).2.1⟩
    · intro i t u ht
      exact hbest i t u (((hbits t).2.2 i).mp ht)
  · refine ⟨y, hylen, hrows, ?_, ?_⟩
    · intro i t ht
      exact ((hbits t).2.2 i).mpr ht
    · intro t u ht hu
      exact horder t u ((hbits t).1.mp ht) ((hbits u).2.1.mp hu)

theorem main : H1 → H2 → OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R1.H3 := by
  intro select refineMask
  obtain ⟨mask, hpoly, hselect⟩ := select
  obtain ⟨exactMask, hexactPoly, hrefine⟩ := refineMask mask hpoly
  refine ⟨exactMask, hexactPoly, ?_⟩
  intro g hg
  obtain ⟨⟨x, hxlen, hxsum, hbounds, hflags, hbest⟩, hyExists⟩ := hselect g hg
  obtain ⟨hpos, hbelow, y, hy, hsupport⟩ := hrefine g hg hyExists
  obtain ⟨hylen, hrows, hallowed, horder⟩ := hy
  refine ⟨(x,y), ?_, ?_⟩
  · refine ⟨hxlen, hylen, hxsum, hbounds, hrows, ?_, ?_⟩
    · intro i t u ht
      exact hbest i t u (hallowed i t ht)
    · intro t u ht hu
      exact horder t u ((hflags t).1.mpr ht) ((hflags u).2.mpr hu)
  · intro t
    refine ⟨?_, ?_, fun i => hsupport i t⟩
    · rw [hpos]
      exact (hflags t).1
    · rw [hbelow]
      exact (hflags t).2

end OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R1_H3_R1
