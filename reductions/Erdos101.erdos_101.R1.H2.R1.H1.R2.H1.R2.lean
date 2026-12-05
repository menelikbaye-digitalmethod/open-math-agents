import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2

/-!
# Smooth Non-Vertical Locus Pruning and Off-Diagonal Pair Lifting for Algebraic Rigidity

Reduces `OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2.H1` into three stages:
1. `H1`: On any irreducible plane curve `F` of degree `4 ≤ deg F ≤ d`, the vertical-tangent
   and singular locus `B := {p ∈ S | ∂F/∂y(p) = 0}` has cardinality uniformly bounded by `K(d)`.
2. `H2`: Lifting `B ⊆ S` together with the diagonal `v.1 = v.2` yields a pair set
   `BadLift := (S ×ˢ S).filter (fun v => v.1 ∈ B ∨ v.2 ∈ B ∨ v.1 = v.2)` of cardinality at
   most `(2 * |B| + 1) * |S|`.
3. `H3`: Algebraic correspondence rigidity restricted to off-diagonal smooth non-vertical pairs
   `v ∈ (S' ×ˢ S').filter (fun v => v.1 ≠ v.2)` where `S' = S \ B`.
-/

-- Credit: @DPS0340

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R2

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

/-- Boundedness of the vertical-tangent and singular locus `{∂F/∂y = 0}` on an irreducible
plane curve of degree `4 ≤ deg F ≤ d`. -/
def H1 : Prop :=
  ∀ d : ℕ, ∃ K : ℕ, ∀ S : Finset ℝ²,
    ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
      (∀ p ∈ S, eval (fun i => p i) F = 0) →
      (S.filter (fun p => eval (fun i => p i) (pderiv 1 F) = 0)).card ≤ K

/-- Lifting an exceptional point set `B ⊆ S` and the diagonal into `S ×ˢ S` produces at most
`(2 * |B| + 1) * |S|` pairs. -/
def H2 : Prop :=
  ∀ S B : Finset ℝ², B ⊆ S →
    ((S ×ˢ S).filter (fun v => v.1 ∈ B ∨ v.2 ∈ B ∨ v.1 = v.2)).card ≤ (2 * B.card + 1) * S.card

/-- Algebraic correspondence rigidity on off-diagonal pairs of smooth non-vertical points
`S' = {p ∈ S | ∂F/∂y(p) ≠ 0}`. -/
def H3 : Prop :=
  let Q : Finset ℝ² → ℝ² × ℝ² → ℝ² × ℝ² → Prop := fun T u v =>
    ∃ z ∈ T, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
      line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
      z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ M N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S S' : Finset ℝ², S.card ≤ n → S' ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ p ∈ S, eval (fun i => p i) F = 0) →
        (∀ p ∈ S', eval (fun i => p i) (pderiv 1 F) ≠ 0) →
        let Dom := (S' ×ˢ S').filter (fun v => v.1 ≠ v.2)
        ∃ Bad' : Finset (ℝ² × ℝ²), Bad' ⊆ Dom ∧ (Bad'.card : ℝ) ≤ η * (n : ℝ) ^ 2 ∧
          ∀ v ∈ Dom \ Bad',
            ((Dom \ Bad').filter (fun v' =>
              M < ((S ×ˢ S).filter (fun u => Q S u v ∧ Q S u v')).card)).card ≤ M

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2.H1 := by
  intro h1 h2 h3 d η hη
  obtain ⟨K, hK⟩ := h1 d
  obtain ⟨M, N₃, hN₃⟩ := h3 d (η / 2) (by linarith)
  refine ⟨M, max N₃ (Nat.ceil (2 * ((2 * K + 1 : ℕ) : ℝ) / η) + 1), ?_⟩
  intro n hn S hSn hcap F hFir hF4 hFd hSF
  let B := S.filter (fun p => eval (fun i => p i) (pderiv 1 F) = 0)
  have hBsub : B ⊆ S := Finset.filter_subset _ _
  have hBcard : B.card ≤ K := hK S F hFir hF4 hFd hSF
  let S' := S \ B
  have hS'sub : S' ⊆ S := Finset.sdiff_subset
  have hSnonv : ∀ p ∈ S', eval (fun i => p i) (pderiv 1 F) ≠ 0 := by
    intro p hp h0
    exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨hS'sub hp, h0⟩)
  let Dom := (S' ×ˢ S').filter (fun v => v.1 ≠ v.2)
  obtain ⟨Bad', hBad'Dom, hBad'card, hBad'ov⟩ :=
    hN₃ n ((le_max_left _ _).trans hn) S S' hSn hS'sub hcap F hFir hF4 hFd hSF hSnonv
  let BadLift := (S ×ˢ S).filter (fun v => v.1 ∈ B ∨ v.2 ∈ B ∨ v.1 = v.2)
  have hLiftCard : BadLift.card ≤ (2 * B.card + 1) * S.card := h2 S B hBsub
  let Bad := BadLift ∪ Bad'
  have hDomSub : Dom ⊆ S ×ˢ S := by
    intro v hv
    obtain ⟨hvP, _⟩ := Finset.mem_filter.mp hv
    obtain ⟨h1v, h2v⟩ := Finset.mem_product.mp hvP
    exact Finset.mem_product.mpr ⟨hS'sub h1v, hS'sub h2v⟩
  have hBadSub : Bad ⊆ S ×ˢ S := Finset.union_subset (Finset.filter_subset _ _) (hBad'Dom.trans hDomSub)
  have hSdiffEq : (S ×ˢ S) \ Bad = Dom \ Bad' := by
    ext v
    simp only [Bad, BadLift, Dom, S', Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter,
      Finset.mem_product]
    constructor
    · rintro ⟨⟨hv1, hv2⟩, hnot⟩
      have hnot3 : ¬ (v.1 ∈ B ∨ v.2 ∈ B ∨ v.1 = v.2) := fun h => hnot (Or.inl ⟨⟨hv1, hv2⟩, h⟩)
      push Not at hnot3
      exact ⟨⟨⟨⟨hv1, hnot3.1⟩, ⟨hv2, hnot3.2.1⟩⟩, hnot3.2.2⟩, fun h => hnot (Or.inr h)⟩
    · rintro ⟨⟨⟨⟨hv1, hv1B⟩, ⟨hv2, hv2B⟩⟩, hne⟩, hnotB'⟩
      refine ⟨⟨hv1, hv2⟩, ?_⟩
      rintro (⟨_, h | h | h⟩ | h)
      · exact hv1B h
      · exact hv2B h
      · exact hne h
      · exact hnotB' h
  have hLiftReal : (BadLift.card : ℝ) ≤ (η / 2) * (n : ℝ) ^ 2 := by
    have h1 : BadLift.card ≤ (2 * K + 1) * n :=
      le_trans hLiftCard (Nat.mul_le_mul (by omega) hSn)
    have h1R : (BadLift.card : ℝ) ≤ ((2 * K + 1 : ℕ) : ℝ) * (n : ℝ) := by exact_mod_cast h1
    have hceil : 2 * ((2 * K + 1 : ℕ) : ℝ) / η ≤ (n : ℝ) := by
      have h1n : Nat.ceil (2 * ((2 * K + 1 : ℕ) : ℝ) / η) ≤ n :=
        le_trans (Nat.le_succ _) ((le_max_right _ _).trans hn)
      exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1n)
    have hmul : 2 * ((2 * K + 1 : ℕ) : ℝ) ≤ (n : ℝ) * η := (div_le_iff₀ hη).mp hceil
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hBadCard : (Bad.card : ℝ) ≤ η * (n : ℝ) ^ 2 := by
    have hu : (Bad.card : ℝ) ≤ (BadLift.card : ℝ) + (Bad'.card : ℝ) := by
      exact_mod_cast Finset.card_union_le BadLift Bad'
    linarith
  refine ⟨Bad, hBadSub, hBadCard, ?_⟩
  rw [hSdiffEq]
  exact hBad'ov

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R2
