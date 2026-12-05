import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2

/-!
# Off-Diagonal Reduction for Algebraic Correspondence Rigidity

Every diagonal pair `v = (y, y)` has zero non-degenerate collinear-quadruple neighbors, so
it automatically satisfies the overlap bound with every other pair and can never exceed `M`
common neighbors with any `v'`. Thus `OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2.H1` reduces
to restricting the exceptional set and overlap check to off-diagonal pairs `v.1 ≠ v.2`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Every diagonal pair `v = (y, y)` has zero non-degenerate collinear-quadruple neighbors. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (v : ℝ² × ℝ²), v.1 = v.2 →
    ((S ×ˢ S).filter (fun u =>
      ∃ z ∈ S, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
        line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
        z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2])).card = 0

/-- Algebraic correspondence rigidity restricted to off-diagonal pairs
`Off := (S ×ˢ S).filter (fun v => v.1 ≠ v.2)`. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ M N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ p ∈ S, eval (fun i => p i) F = 0) →
        let Off := (S ×ˢ S).filter (fun v => v.1 ≠ v.2)
        ∃ Bad : Finset (ℝ² × ℝ²), Bad ⊆ Off ∧ (Bad.card : ℝ) ≤ η * (n : ℝ) ^ 2 ∧
          ∀ v ∈ Off \ Bad,
            ((Off \ Bad).filter (fun v' =>
              M < ((S ×ˢ S).filter (fun u =>
                (∃ z ∈ S, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
                  line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
                  z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]) ∧
                (∃ z ∈ S, u.1 ≠ v'.1 ∧ u.2 ≠ v'.2 ∧ z ≠ u.1 ∧ z ≠ v'.1 ∧ z ≠ u.2 ∧ z ≠ v'.2 ∧
                  line[ℝ, u.1, v'.1] ≠ line[ℝ, u.2, v'.2] ∧
                  z ∈ line[ℝ, u.1, v'.1] ∧ z ∈ line[ℝ, u.2, v'.2]))).card)).card ≤ M

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2.H1 := by
  intro h1 h2 d η hη
  obtain ⟨M, N, hN⟩ := h2 d η hη
  refine ⟨M, N, ?_⟩
  intro n hn S hSn hcap F hF hF4 hFd hvan
  obtain ⟨Bad, hBadSub, hBadCard, hBadOv⟩ := hN n hn S hSn hcap F hF hF4 hFd hvan
  let Off := (S ×ˢ S).filter (fun v => v.1 ≠ v.2)
  have hOffSub : Off ⊆ S ×ˢ S := Finset.filter_subset _ (S ×ˢ S)
  refine ⟨Bad, hBadSub.trans hOffSub, hBadCard, ?_⟩
  intro v hv
  have hdiag_zero : ∀ w : ℝ² × ℝ², w.1 = w.2 → ∀ w' : ℝ² × ℝ²,
      ¬ (M < ((S ×ˢ S).filter (fun u =>
        (∃ z ∈ S, u.1 ≠ w.1 ∧ u.2 ≠ w.2 ∧ z ≠ u.1 ∧ z ≠ w.1 ∧ z ≠ u.2 ∧ z ≠ w.2 ∧
          line[ℝ, u.1, w.1] ≠ line[ℝ, u.2, w.2] ∧
          z ∈ line[ℝ, u.1, w.1] ∧ z ∈ line[ℝ, u.2, w.2]) ∧
        (∃ z ∈ S, u.1 ≠ w'.1 ∧ u.2 ≠ w'.2 ∧ z ≠ u.1 ∧ z ≠ w'.1 ∧ z ≠ u.2 ∧ z ≠ w'.2 ∧
          line[ℝ, u.1, w'.1] ≠ line[ℝ, u.2, w'.2] ∧
          z ∈ line[ℝ, u.1, w'.1] ∧ z ∈ line[ℝ, u.2, w'.2]))).card) := by
    intro w hw w' hgt
    have hle : ((S ×ˢ S).filter (fun u =>
        (∃ z ∈ S, u.1 ≠ w.1 ∧ u.2 ≠ w.2 ∧ z ≠ u.1 ∧ z ≠ w.1 ∧ z ≠ u.2 ∧ z ≠ w.2 ∧
          line[ℝ, u.1, w.1] ≠ line[ℝ, u.2, w.2] ∧
          z ∈ line[ℝ, u.1, w.1] ∧ z ∈ line[ℝ, u.2, w.2]) ∧
        (∃ z ∈ S, u.1 ≠ w'.1 ∧ u.2 ≠ w'.2 ∧ z ≠ u.1 ∧ z ≠ w'.1 ∧ z ≠ u.2 ∧ z ≠ w'.2 ∧
          line[ℝ, u.1, w'.1] ≠ line[ℝ, u.2, w'.2] ∧
          z ∈ line[ℝ, u.1, w'.1] ∧ z ∈ line[ℝ, u.2, w'.2]))).card ≤
      ((S ×ˢ S).filter (fun u =>
        ∃ z ∈ S, u.1 ≠ w.1 ∧ u.2 ≠ w.2 ∧ z ≠ u.1 ∧ z ≠ w.1 ∧ z ≠ u.2 ∧ z ≠ w.2 ∧
          line[ℝ, u.1, w.1] ≠ line[ℝ, u.2, w.2] ∧
          z ∈ line[ℝ, u.1, w.1] ∧ z ∈ line[ℝ, u.2, w.2])).card := by
      apply Finset.card_le_card
      intro u hu
      have hu' : u ∈ (S ×ˢ S) ∧
          (∃ z ∈ S, u.1 ≠ w.1 ∧ u.2 ≠ w.2 ∧ z ≠ u.1 ∧ z ≠ w.1 ∧ z ≠ u.2 ∧ z ≠ w.2 ∧
            line[ℝ, u.1, w.1] ≠ line[ℝ, u.2, w.2] ∧
            z ∈ line[ℝ, u.1, w.1] ∧ z ∈ line[ℝ, u.2, w.2]) ∧
          (∃ z ∈ S, u.1 ≠ w'.1 ∧ u.2 ≠ w'.2 ∧ z ≠ u.1 ∧ z ≠ w'.1 ∧ z ≠ u.2 ∧ z ≠ w'.2 ∧
            line[ℝ, u.1, w'.1] ≠ line[ℝ, u.2, w'.2] ∧
            z ∈ line[ℝ, u.1, w'.1] ∧ z ∈ line[ℝ, u.2, w'.2]) := by
        simpa only [Finset.mem_filter] using hu
      exact Finset.mem_filter.mpr ⟨hu'.1, hu'.2.1⟩
    rw [h1 S w hw] at hle
    omega
  by_cases hveq : v.1 = v.2
  · have hemp : (((S ×ˢ S) \ Bad).filter (fun v' =>
        M < ((S ×ˢ S).filter (fun u =>
          (∃ z ∈ S, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
            line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
            z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]) ∧
          (∃ z ∈ S, u.1 ≠ v'.1 ∧ u.2 ≠ v'.2 ∧ z ≠ u.1 ∧ z ≠ v'.1 ∧ z ≠ u.2 ∧ z ≠ v'.2 ∧
            line[ℝ, u.1, v'.1] ≠ line[ℝ, u.2, v'.2] ∧
            z ∈ line[ℝ, u.1, v'.1] ∧ z ∈ line[ℝ, u.2, v'.2]))).card)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro v' _
      convert hdiag_zero v hveq v'
    have hcard0 : (((S ×ˢ S) \ Bad).filter (fun v' =>
        M < ((S ×ˢ S).filter (fun u =>
          (∃ z ∈ S, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
            line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
            z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]) ∧
          (∃ z ∈ S, u.1 ≠ v'.1 ∧ u.2 ≠ v'.2 ∧ z ≠ u.1 ∧ z ≠ v'.1 ∧ z ≠ u.2 ∧ z ≠ v'.2 ∧
            line[ℝ, u.1, v'.1] ≠ line[ℝ, u.2, v'.2] ∧
            z ∈ line[ℝ, u.1, v'.1] ∧ z ∈ line[ℝ, u.2, v'.2]))).card)).card ≤ M := by
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le M
    convert hcard0
  · have hvOff : v ∈ Off \ Bad := by
      obtain ⟨hvSS, hvNot⟩ := Finset.mem_sdiff.mp hv
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hvSS, hveq⟩, hvNot⟩
    have hstep : (((S ×ˢ S) \ Bad).filter (fun v' =>
        M < ((S ×ˢ S).filter (fun u =>
          (∃ z ∈ S, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
            line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
            z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]) ∧
          (∃ z ∈ S, u.1 ≠ v'.1 ∧ u.2 ≠ v'.2 ∧ z ≠ u.1 ∧ z ≠ v'.1 ∧ z ≠ u.2 ∧ z ≠ v'.2 ∧
            line[ℝ, u.1, v'.1] ≠ line[ℝ, u.2, v'.2] ∧
            z ∈ line[ℝ, u.1, v'.1] ∧ z ∈ line[ℝ, u.2, v'.2]))).card)).card ≤ M := by
      refine (Finset.card_le_card ?_).trans (by convert hBadOv v hvOff)
      intro v' hv'
      obtain ⟨hv'S, hgt⟩ := Finset.mem_filter.mp hv'
      obtain ⟨hv'SS, hv'Not⟩ := Finset.mem_sdiff.mp hv'S
      have hv'ne : v'.1 ≠ v'.2 := by
        intro hv'eq
        have hgt' : M < ((S ×ˢ S).filter (fun u =>
            (∃ z ∈ S, u.1 ≠ v'.1 ∧ u.2 ≠ v'.2 ∧ z ≠ u.1 ∧ z ≠ v'.1 ∧ z ≠ u.2 ∧ z ≠ v'.2 ∧
              line[ℝ, u.1, v'.1] ≠ line[ℝ, u.2, v'.2] ∧
              z ∈ line[ℝ, u.1, v'.1] ∧ z ∈ line[ℝ, u.2, v'.2]) ∧
            (∃ z ∈ S, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
              line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
              z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]))).card := by
          refine lt_of_lt_of_le hgt (Finset.card_le_card ?_)
          intro u hu
          have hu' : u ∈ (S ×ˢ S) ∧
              (∃ z ∈ S, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
                line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
                z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]) ∧
              (∃ z ∈ S, u.1 ≠ v'.1 ∧ u.2 ≠ v'.2 ∧ z ≠ u.1 ∧ z ≠ v'.1 ∧ z ≠ u.2 ∧ z ≠ v'.2 ∧
                line[ℝ, u.1, v'.1] ≠ line[ℝ, u.2, v'.2] ∧
                z ∈ line[ℝ, u.1, v'.1] ∧ z ∈ line[ℝ, u.2, v'.2]) := by
            simpa only [Finset.mem_filter] using hu
          simpa only [Finset.mem_filter] using ⟨hu'.1, hu'.2.2, hu'.2.1⟩
        exact hdiag_zero v' hv'eq v hgt'
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hv'SS, hv'ne⟩, hv'Not⟩, hgt⟩
    convert hstep

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1
