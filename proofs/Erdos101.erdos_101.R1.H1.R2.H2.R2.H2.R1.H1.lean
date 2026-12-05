import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R1
import Mathlib

open EuclideanGeometry

namespace OMA.Fable

theorem four_pts {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    [DecidablePred fun p : ℝ² => p ∈ L]
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

theorem line_thru {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, hab, rfl⟩, _⟩ := hL
  have hcol : Collinear ℝ ({p, q, a, b} : Set ℝ²) :=
    collinear_insert_insert_of_mem_affineSpan_pair hp hq
  rw [hcol.affineSpan_eq_of_ne (by simp) (by simp) hne,
    hcol.affineSpan_eq_of_ne (by simp) (by simp) hab]

theorem param (a b p : ℝ²) :
    p ∈ line[ℝ, a, b] ↔ ∃ t : ℝ, ∀ i, p i = a i + t * (b i - a i) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨t, fun i => ?_⟩
    simp [AffineMap.lineMap_apply_module]
    ring
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    ext i
    simp [AffineMap.lineMap_apply_module]
    rw [ht i]
    ring

theorem level_of_mem (c0 c1 : ℝ) {a b r : ℝ²}
    (hab : c0 * a 0 + c1 * a 1 = c0 * b 0 + c1 * b 1) (hr : r ∈ line[ℝ, a, b]) :
    c0 * r 0 + c1 * r 1 = c0 * a 0 + c1 * a 1 := by
  rw [param] at hr
  obtain ⟨t, ht⟩ := hr
  rw [ht 0, ht 1]
  linear_combination (-t) * hab

theorem mem_of_level (c0 c1 : ℝ) (hc : c0 ≠ 0 ∨ c1 ≠ 0) {a b r : ℝ²} (hne : a ≠ b)
    (hab : c0 * a 0 + c1 * a 1 = c0 * b 0 + c1 * b 1)
    (hr : c0 * r 0 + c1 * r 1 = c0 * a 0 + c1 * a 1) : r ∈ line[ℝ, a, b] := by
  have hx : (r 1 - a 1) * (b 0 - a 0) = (r 0 - a 0) * (b 1 - a 1) := by
    rcases hc with h | h
    · apply mul_left_cancel₀ h
      linear_combination (-(r 1 - a 1)) * hab - (b 1 - a 1) * hr
    · apply mul_left_cancel₀ h
      linear_combination (b 0 - a 0) * hr + (r 0 - a 0) * hab
  rw [param]
  by_cases h0 : b 0 - a 0 = 0
  · have h1 : b 1 - a 1 ≠ 0 := by
      intro he
      apply hne
      ext i
      fin_cases i
      · exact (sub_eq_zero.mp h0).symm
      · exact (sub_eq_zero.mp he).symm
    have ht : (r 1 - a 1) / (b 1 - a 1) * (b 1 - a 1) = r 1 - a 1 := div_mul_cancel₀ _ h1
    refine ⟨(r 1 - a 1) / (b 1 - a 1), fun i => ?_⟩
    fin_cases i
    · dsimp
      have h2 : (r 0 - a 0 - (r 1 - a 1) / (b 1 - a 1) * (b 0 - a 0)) * (b 1 - a 1) = 0 := by
        linear_combination -hx - (b 0 - a 0) * ht
      have h3 := (mul_eq_zero.mp h2).resolve_right h1
      linear_combination h3
    · dsimp
      linear_combination -ht
  · have ht : (r 0 - a 0) / (b 0 - a 0) * (b 0 - a 0) = r 0 - a 0 := div_mul_cancel₀ _ h0
    refine ⟨(r 0 - a 0) / (b 0 - a 0), fun i => ?_⟩
    fin_cases i
    · dsimp
      linear_combination -ht
    · dsimp
      have h2 : (r 1 - a 1 - (r 0 - a 0) / (b 0 - a 0) * (b 1 - a 1)) * (b 0 - a 0) = 0 := by
        linear_combination hx - (b 1 - a 1) * ht
      have h3 := (mul_eq_zero.mp h2).resolve_right h0
      linear_combination h3

theorem class_eq (c0 c1 : ℝ) (hc : c0 ≠ 0 ∨ c1 ≠ 0) {S : Finset ℝ²}
    {L L' : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (hL' : L' ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {p q p' q' x : ℝ²} (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q)
    (hlev : c0 * p 0 + c1 * p 1 = c0 * q 0 + c1 * q 1)
    (hp' : p' ∈ L') (hq' : q' ∈ L') (hpq' : p' ≠ q')
    (hlev' : c0 * p' 0 + c1 * p' 1 = c0 * q' 0 + c1 * q' 1)
    (hx : x ∈ L) (hx' : x ∈ L') : L = L' := by
  have e := line_thru hL hp hq hpq
  have e' := line_thru hL' hp' hq' hpq'
  have lx : c0 * x 0 + c1 * x 1 = c0 * p 0 + c1 * p 1 :=
    level_of_mem c0 c1 hlev (by rw [e]; exact hx)
  have lx' : c0 * x 0 + c1 * x 1 = c0 * p' 0 + c1 * p' 1 :=
    level_of_mem c0 c1 hlev' (by rw [e']; exact hx')
  have m1 : p' ∈ L := by
    rw [← e]
    exact mem_of_level c0 c1 hc hpq hlev (by linarith)
  have m2 : q' ∈ L := by
    rw [← e]
    exact mem_of_level c0 c1 hc hpq hlev (by linarith)
  exact (line_thru hL m1 m2 hpq').symm.trans e'

theorem class_card (c0 c1 : ℝ) (hc : c0 ≠ 0 ∨ c1 ≠ 0) {S : Finset ℝ²}
    {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (B : Finset (AffineSubspace ℝ ℝ²))
    (hB : ∀ L ∈ B, L ∈ A ∧ ∃ p q : ℝ², p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
      c0 * p 0 + c1 * p 1 = c0 * q 0 + c1 * q 1) :
    4 * B.card ≤ S.card := by
  classical
  let T : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => S.filter (fun x => x ∈ L)
  have hT : ∀ L ∈ B, (T L).card = 4 := by
    intro L hL
    simp only [T]
    exact four_pts (hA L (hB L hL).1)
  have hdisj : ∀ L ∈ B, ∀ L' ∈ B, L ≠ L' → Disjoint (T L) (T L') := by
    intro L hL L' hL' hne
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [T, Finset.mem_filter] at hx hx'
    obtain ⟨hLA, p, q, hp, hq, hpq, hlev⟩ := hB L hL
    obtain ⟨hLA', p', q', hp', hq', hpq', hlev'⟩ := hB L' hL'
    exact hne (class_eq c0 c1 hc (hA L hLA) (hA L' hLA') hp hq hpq hlev hp' hq' hpq' hlev'
      hx.2 hx'.2)
  have hsub : B.biUnion T ⊆ S := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨L, _, hx⟩ := hx
    simp only [T, Finset.mem_filter] at hx
    exact hx.1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hT, Finset.sum_const, smul_eq_mul] at hcard
  rw [Nat.mul_comm]
  exact hcard

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R1.H1 := by
  intro S A hA
  classical
  refine ⟨?_, fun r => Finset.card_le_one.mpr ?_⟩
  · refine OMA.Fable.class_card 1 0 (Or.inl one_ne_zero) hA _ ?_
    intro L hL
    rw [Finset.mem_filter] at hL
    obtain ⟨hLA, p, _, q, _, hp, hq, hpq, h⟩ := hL
    exact ⟨hLA, p, q, hp, hq, hpq, by linarith⟩
  · intro L hL L' hL'
    rw [Finset.mem_filter] at hL hL'
    obtain ⟨hLA, hr, p, _, q, _, hp, hq, hpq, h⟩ := hL
    obtain ⟨hLA', hr', p', _, q', _, hp', hq', hpq', h'⟩ := hL'
    exact OMA.Fable.class_eq 1 0 (Or.inl one_ne_zero) (hA L hLA) (hA L' hLA') hp hq hpq (by linarith)
      hp' hq' hpq' (by linarith) hr hr'
