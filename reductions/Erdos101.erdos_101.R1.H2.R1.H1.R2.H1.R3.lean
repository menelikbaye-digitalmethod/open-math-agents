import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2

/-!
# Vertical-Pair Excision and Active High-Degree Filtering for Algebraic Rigidity

Reduces `OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2.H1` into three stages:
1. `H1`: Low-degree overlap vacuity: any pair `v` whose quadruple-neighbor set has cardinality
   at most `M` shares strictly more than `M` common quadruple neighbors with zero pairs `v'`,
   and similarly cannot be a high-overlap partner of any pair.
2. `H2`: Vertical-pair excision: under `NonCollinearFor 5 S`, at most `4 * |S|` pairs
   `v ∈ S ×ˢ S` satisfy `v.1 0 = v.2 0`.
3. `H3`: Algebraic correspondence rigidity restricted to active non-vertical pairs
   `Active := (S ×ˢ S).filter (fun v => v.1 0 ≠ v.2 0 ∧ M < deg_Q(v))`.
-/

-- Credit: @DPS0340

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R3

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

/-- Low-degree pairs (`deg_Q(v) ≤ M`) cannot participate in any `> M` common-neighbor overlap. -/
def H1 : Prop :=
  let Q : Finset ℝ² → ℝ² × ℝ² → ℝ² × ℝ² → Prop := fun T u v =>
    ∃ z ∈ T, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
      line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
      z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]
  ∀ M : ℕ, ∀ S : Finset ℝ², ∀ v v' : ℝ² × ℝ²,
    M < ((S ×ˢ S).filter (fun u => Q S u v ∧ Q S u v')).card →
    M < ((S ×ˢ S).filter (fun u => Q S u v)).card ∧
    M < ((S ×ˢ S).filter (fun u => Q S u v')).card

/-- Under `NonCollinearFor 5 S`, at most `4 * |S|` ordered pairs in `S ×ˢ S` share the same
first coordinate. -/
def H2 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
    ((S ×ˢ S).filter (fun v => v.1 0 = v.2 0)).card ≤ 4 * S.card

/-- Algebraic correspondence rigidity restricted to active non-vertical pairs whose quadruple
degree strictly exceeds `M`. -/
def H3 : Prop :=
  let Q : Finset ℝ² → ℝ² × ℝ² → ℝ² × ℝ² → Prop := fun T u v =>
    ∃ z ∈ T, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
      line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
      z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ M N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ p ∈ S, eval (fun i => p i) F = 0) →
        let Active := (S ×ˢ S).filter (fun v => v.1 0 ≠ v.2 0 ∧
          M < ((S ×ˢ S).filter (fun u => Q S u v)).card)
        ∃ Bad' : Finset (ℝ² × ℝ²), Bad' ⊆ Active ∧ (Bad'.card : ℝ) ≤ η * (n : ℝ) ^ 2 ∧
          ∀ v ∈ Active \ Bad',
            ((Active \ Bad').filter (fun v' =>
              M < ((S ×ˢ S).filter (fun u => Q S u v ∧ Q S u v')).card)).card ≤ M

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2.H1 := by
  intro h1 h2 h3 d η hη
  let Q : Finset ℝ² → ℝ² × ℝ² → ℝ² × ℝ² → Prop := fun T u v =>
    ∃ z ∈ T, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
      line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
      z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]
  obtain ⟨M, N₃, hN₃⟩ := h3 d (η / 2) (by linarith)
  refine ⟨M, max N₃ (Nat.ceil (8 / η) + 1), ?_⟩
  intro n hn S hSn hcap F hFir hF4 hFd hSF
  let Vert := (S ×ˢ S).filter (fun v => v.1 0 = v.2 0)
  let Active := (S ×ˢ S).filter (fun v => v.1 0 ≠ v.2 0 ∧
    M < ((S ×ˢ S).filter (fun u => Q S u v)).card)
  obtain ⟨Bad', hBad'Act, hBad'card, hBad'ov⟩ :=
    hN₃ n ((le_max_left _ _).trans hn) S hSn hcap F hFir hF4 hFd hSF
  let Bad := Vert ∪ Bad'
  have hBadSub : Bad ⊆ S ×ˢ S :=
    Finset.union_subset (Finset.filter_subset _ _) (hBad'Act.trans (Finset.filter_subset _ _))
  have hVertCard : Vert.card ≤ 4 * S.card := h2 S hcap
  have hVertReal : (Vert.card : ℝ) ≤ (η / 2) * (n : ℝ) ^ 2 := by
    have h1nat : Vert.card ≤ 4 * n := le_trans hVertCard (Nat.mul_le_mul_left 4 hSn)
    have h1R : (Vert.card : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast h1nat
    have hceil : 8 / η ≤ (n : ℝ) := by
      have h1n : Nat.ceil (8 / η) ≤ n := le_trans (Nat.le_succ _) ((le_max_right _ _).trans hn)
      exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1n)
    have hmul : 8 ≤ (n : ℝ) * η := (div_le_iff₀ hη).mp hceil
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hBadCard : (Bad.card : ℝ) ≤ η * (n : ℝ) ^ 2 := by
    have hu : (Bad.card : ℝ) ≤ (Vert.card : ℝ) + (Bad'.card : ℝ) := by
      exact_mod_cast Finset.card_union_le Vert Bad'
    linarith
  refine ⟨Bad, hBadSub, hBadCard, ?_⟩
  intro v hv
  obtain ⟨hvS, hvNotBad⟩ := Finset.mem_sdiff.mp hv
  have hvNV : v.1 0 ≠ v.2 0 := fun h0 => hvNotBad (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvS, h0⟩))
  have hvNotBad' : v ∉ Bad' := fun h => hvNotBad (Finset.mem_union_right _ h)
  by_cases hdeg : M < ((S ×ˢ S).filter (fun u => Q S u v)).card
  · have hvAct : v ∈ Active \ Bad' :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hvS, hvNV, hdeg⟩, hvNotBad'⟩
    refine le_trans (Finset.card_le_card ?_) (hBad'ov v hvAct)
    intro v' hv'
    obtain ⟨hv'Sdiff, hgt⟩ := Finset.mem_filter.mp hv'
    obtain ⟨hv'S, hv'NotBad⟩ := Finset.mem_sdiff.mp hv'Sdiff
    have hv'NV : v'.1 0 ≠ v'.2 0 :=
      fun h0 => hv'NotBad (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv'S, h0⟩))
    have hv'deg : M < ((S ×ˢ S).filter (fun u => Q S u v')).card := (h1 M S v v' hgt).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨hv'S, hv'NV, hv'deg⟩,
       fun h => hv'NotBad (Finset.mem_union_right _ h)⟩, hgt⟩
  · have hempty : (((S ×ˢ S) \ Bad).filter (fun v' =>
        M < ((S ×ˢ S).filter (fun u => Q S u v ∧ Q S u v')).card)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro v' _ hgt
      exact hdeg (h1 M S v v' hgt).1
    change (((S ×ˢ S) \ Bad).filter (fun v' =>
      M < ((S ×ˢ S).filter (fun u => Q S u v ∧ Q S u v')).card)).card ≤ M
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le M

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R3
