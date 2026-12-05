import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2

/-!
# Non-Vertical Chord Excision and Heavy-Pair Degree Bucketing

Reduces `OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2.H2` into three stages:
1. `H1`: Under `NonCollinearFor 5 S`, at most `128 * |S|^2` quadruple incidences involve a
   vertical chord (`u.1 0 = v.1 0` or `u.2 0 = v.2 0`).
2. `H2`: Any family `Good ⊆ S ×ˢ S` with `c * n^3` non-vertical quadruple incidences contains
   a quadratic-size heavy subfamily `Good' ⊆ Good` (`|Good'| ≥ (c / 32) * n^2`) in which every
   pair `v ∈ Good'` has linear non-vertical quadruple degree `≥ (c / 2) * n`.
3. `H3`: No quadratic-size heavy subfamily on `Z(F) × Z(F)` (`4 ≤ deg F ≤ d`) can simultaneously
   have bounded overlap `≤ M` and linear non-vertical quadruple degree for all large `n`.
-/

-- Credit: @DPS0340

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R2

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

/-- Vertical-chord excision: removing quadruple incidences with a vertical secant drops at
most `128 * |S|^2` incidences. -/
def H1 : Prop :=
  let Q : Finset ℝ² → ℝ² × ℝ² → ℝ² × ℝ² → Prop := fun T u v =>
    ∃ z ∈ T, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
      line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
      z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
    ∀ Good : Finset (ℝ² × ℝ²), Good ⊆ S ×ˢ S →
      (∑ v ∈ Good, ((S ×ˢ S).filter (fun u => Q S u v)).card) ≤
        (∑ v ∈ Good, ((S ×ˢ S).filter (fun u => Q S u v ∧ u.1 0 ≠ v.1 0 ∧ u.2 0 ≠ v.2 0)).card) +
        128 * S.card ^ 2

/-- Heavy-pair degree bucketing: cubic total non-vertical quadruple incidences force a
quadratic-size subfamily of pairs each having linear non-vertical quadruple degree. -/
def H2 : Prop :=
  let QNV : Finset ℝ² → ℝ² × ℝ² → ℝ² × ℝ² → Prop := fun T u v =>
    (∃ z ∈ T, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
      line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
      z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]) ∧ u.1 0 ≠ v.1 0 ∧ u.2 0 ≠ v.2 0
  ∀ n : ℕ, ∀ c : ℝ, 0 < c →
    ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ Good : Finset (ℝ² × ℝ²), Good ⊆ S ×ˢ S →
        c * (n : ℝ) ^ 3 ≤ ((∑ v ∈ Good, ((S ×ˢ S).filter (fun u => QNV S u v)).card : ℕ) : ℝ) →
        ∃ Good' ⊆ Good,
          (c / 32) * (n : ℝ) ^ 2 ≤ (Good'.card : ℝ) ∧
          ∀ v ∈ Good', (c / 2) * (n : ℝ) ≤ (((S ×ˢ S).filter (fun u => QNV S u v)).card : ℝ)

/-- Impossibility of a quadratic-size bounded-overlap family of pairs on `Z(F) × Z(F)` all
having linear non-vertical quadruple degree. -/
def H3 : Prop :=
  let QNV : Finset ℝ² → ℝ² × ℝ² → ℝ² × ℝ² → Prop := fun T u v =>
    (∃ z ∈ T, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
      line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
      z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]) ∧ u.1 0 ≠ v.1 0 ∧ u.2 0 ≠ v.2 0
  ∀ d M : ℕ, ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ p ∈ S, eval (fun i => p i) F = 0) →
        ∀ Good' : Finset (ℝ² × ℝ²), Good' ⊆ S ×ˢ S →
          (∀ v ∈ Good',
            (Good'.filter (fun v' =>
              M < ((S ×ˢ S).filter (fun u => QNV S u v ∧ QNV S u v')).card)).card ≤ M) →
          c * (n : ℝ) ^ 2 ≤ (Good'.card : ℝ) →
          (∀ v ∈ Good', c * (n : ℝ) ≤ (((S ×ˢ S).filter (fun u => QNV S u v)).card : ℝ)) →
          False

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2.H2 := by
  intro h1 h2 h3 d M η hη
  let Q : Finset ℝ² → ℝ² × ℝ² → ℝ² × ℝ² → Prop := fun T u v =>
    ∃ z ∈ T, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
      line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
      z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]
  let QNV : Finset ℝ² → ℝ² × ℝ² → ℝ² × ℝ² → Prop := fun T u v =>
    Q T u v ∧ u.1 0 ≠ v.1 0 ∧ u.2 0 ≠ v.2 0
  obtain ⟨N₃, hN₃⟩ := h3 d M (η / 64) (by linarith)
  refine ⟨max N₃ (Nat.ceil (256 / η) + 1), ?_⟩
  intro n hn S hSn hcap F hFir hF4 hFd hSF Good hGood hOv
  change ((∑ v ∈ Good, ((S ×ˢ S).filter (fun u => Q S u v)).card : ℕ) : ℝ) ≤ η * (n : ℝ) ^ 3
  by_contra hgt
  push Not at hgt
  have h1nat := h1 S hcap Good hGood
  have h1real : ((∑ v ∈ Good, ((S ×ˢ S).filter (fun u => Q S u v)).card : ℕ) : ℝ) ≤
      ((∑ v ∈ Good, ((S ×ˢ S).filter (fun u => QNV S u v)).card : ℕ) : ℝ) +
      128 * (S.card : ℝ) ^ 2 := by
    exact_mod_cast h1nat
  have hSreal : (S.card : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hSn
  have hnn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have hn_pos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hceil : 256 / η ≤ (n : ℝ) := by
    have h1n : Nat.ceil (256 / η) ≤ n := le_trans (Nat.le_succ _) ((le_max_right _ _).trans hn)
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1n)
  have h256 : 256 ≤ η * (n : ℝ) := by
    have := (div_le_iff₀ hη).mp hceil
    linarith
  have hsq : (S.card : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := sq_le_sq' (by linarith) hSreal
  have htail : 128 * (S.card : ℝ) ^ 2 ≤ (η / 2) * (n : ℝ) ^ 3 := by
    have hsqnn : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  have hNV : (η / 2) * (n : ℝ) ^ 3 ≤
      ((∑ v ∈ Good, ((S ×ˢ S).filter (fun u => QNV S u v)).card : ℕ) : ℝ) := by
    linarith
  obtain ⟨Good', hGood'G, hGood'card, hGood'deg⟩ := h2 n (η / 2) (by linarith) S hSn hcap Good hGood hNV
  have hOv' : ∀ v ∈ Good',
      (Good'.filter (fun v' =>
        M < ((S ×ˢ S).filter (fun u => QNV S u v ∧ QNV S u v')).card)).card ≤ M := by
    intro v hv
    refine le_trans (Finset.card_le_card ?_) (hOv v (hGood'G hv))
    intro v' hv'
    obtain ⟨hv'G', hgt'⟩ := Finset.mem_filter.mp hv'
    refine Finset.mem_filter.mpr ⟨hGood'G hv'G', lt_of_lt_of_le hgt' (Finset.card_le_card ?_)⟩
    intro u hu
    obtain ⟨huP, hq1, hq2⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨huP, hq1.1, hq2.1⟩
  have hcard64 : (η / 64) * (n : ℝ) ^ 2 ≤ (Good'.card : ℝ) := by linarith
  have hdeg64 : ∀ v ∈ Good', (η / 64) * (n : ℝ) ≤
      (((S ×ˢ S).filter (fun u => QNV S u v)).card : ℝ) := by
    intro v hv
    have hv' := hGood'deg v hv
    nlinarith
  exact hN₃ n ((le_max_left _ _).trans hn) S hSn hcap F hFir hF4 hFd hSF
    Good' (hGood'G.trans hGood) hOv' hcard64 hdeg64

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R2
