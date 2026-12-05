import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2

/-!
# Smooth Non-Vertical Locus Pruning for Quadruple Correspondence Incidences

Reduces `OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2.H2` into three stages:
1. `H1`: On any irreducible plane curve `F` of degree `4 ≤ deg F ≤ d`, the vertical-tangent
   and singular locus `{p ∈ S | ∂F/∂y(p) = 0}` has cardinality uniformly bounded by `K(d)`.
2. `H2`: Excising any subset `B ⊆ S` removes at most `80 * |B| * |S|^2` quadruple incidences.
3. `H3`: The real curve-surface quadruple incidence bound restricted to smooth non-vertical
   point sets satisfying `∀ p ∈ S, ∂F/∂y(p) ≠ 0`.
-/

-- Credit: @DPS0340

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R1

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

/-- Boundedness of the vertical-tangent and singular locus `{∂F/∂y = 0}` on an irreducible
plane curve of degree `4 ≤ deg F ≤ d`. -/
def H1 : Prop :=
  ∀ d : ℕ, ∃ K : ℕ, ∀ S : Finset ℝ²,
    ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
      (∀ p ∈ S, eval (fun i => p i) F = 0) →
      (S.filter (fun p => eval (fun i => p i) (pderiv 1 F) = 0)).card ≤ K

/-- Excising a subset `B ⊆ S` removes at most `80 * |B| * |S|^2` quadruple incidences. -/
def H2 : Prop :=
  let Q : Finset ℝ² → ℝ² × ℝ² → ℝ² × ℝ² → Prop := fun T u v =>
    ∃ z ∈ T, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
      line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
      z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]
  ∀ S B : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) → B ⊆ S →
    ∀ Good : Finset (ℝ² × ℝ²), Good ⊆ S ×ˢ S →
      (∑ v ∈ Good, ((S ×ˢ S).filter (fun u => Q S u v)).card) ≤
        (∑ v ∈ Good.filter (fun v => v.1 ∈ S \ B ∧ v.2 ∈ S \ B),
          (((S \ B) ×ˢ (S \ B)).filter (fun u => Q (S \ B) u v)).card) +
        80 * B.card * S.card ^ 2

/-- Bounded-overlap quadruple incidence bound restricted to smooth non-vertical point sets
where `∂F/∂y(p) ≠ 0` for every `p ∈ S`. -/
def H3 : Prop :=
  let Q : Finset ℝ² → ℝ² × ℝ² → ℝ² × ℝ² → Prop := fun T u v =>
    ∃ z ∈ T, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
      line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
      z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]
  ∀ d M : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ p ∈ S, eval (fun i => p i) F = 0) →
        (∀ p ∈ S, eval (fun i => p i) (pderiv 1 F) ≠ 0) →
        ∀ Good : Finset (ℝ² × ℝ²), Good ⊆ S ×ˢ S →
          (∀ v ∈ Good,
            (Good.filter (fun v' =>
              M < ((S ×ˢ S).filter (fun u => Q S u v ∧ Q S u v')).card)).card ≤ M) →
          ((∑ v ∈ Good, ((S ×ˢ S).filter (fun u => Q S u v)).card : ℕ) : ℝ) ≤ η * (n : ℝ) ^ 3

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2.H2 := by
  intro h1 h2 h3 d M η hη
  let Q : Finset ℝ² → ℝ² × ℝ² → ℝ² × ℝ² → Prop := fun T u v =>
    ∃ z ∈ T, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
      line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
      z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]
  obtain ⟨K, hK⟩ := h1 d
  obtain ⟨N₃, hN₃⟩ := h3 d M (η / 2) (by linarith)
  refine ⟨max N₃ (Nat.ceil (160 * (K : ℝ) / η) + 1), ?_⟩
  intro n hn S hSn hcap F hFir hF4 hFd hSF Good hGood hOv
  let B := S.filter (fun p => eval (fun i => p i) (pderiv 1 F) = 0)
  have hBsub : B ⊆ S := Finset.filter_subset _ _
  have hBcard : B.card ≤ K := hK S F hFir hF4 hFd hSF
  let S' := S \ B
  have hS'sub : S' ⊆ S := Finset.sdiff_subset
  have hS'card : S'.card ≤ n := le_trans (Finset.card_le_card hS'sub) hSn
  have hcap' : NonCollinearFor 5 (S' : Set ℝ²) := fun T hTS' =>
    hcap T (hTS'.trans (Finset.coe_subset.mpr hS'sub))
  have hSF' : ∀ p ∈ S', eval (fun i => p i) F = 0 := fun p hp => hSF p (hS'sub hp)
  have hSnonv : ∀ p ∈ S', eval (fun i => p i) (pderiv 1 F) ≠ 0 := by
    intro p hp h0
    have hpS : p ∈ S := hS'sub hp
    have hpB : p ∈ B := Finset.mem_filter.mpr ⟨hpS, h0⟩
    exact (Finset.mem_sdiff.mp hp).2 hpB
  let Good' := Good.filter (fun v => v.1 ∈ S' ∧ v.2 ∈ S')
  have hGood'sub : Good' ⊆ S' ×ˢ S' := by
    intro v hv
    obtain ⟨_, h1v, h2v⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_product.mpr ⟨h1v, h2v⟩
  have hGood'Good : Good' ⊆ Good := Finset.filter_subset _ _
  have hQmono : ∀ u v, Q S' u v → Q S u v := by
    rintro u v ⟨z, hz, rest⟩
    exact ⟨z, hS'sub hz, rest⟩
  have hOv' : ∀ v ∈ Good',
      (Good'.filter (fun v' =>
        M < ((S' ×ˢ S').filter (fun u => Q S' u v ∧ Q S' u v')).card)).card ≤ M := by
    intro v hv
    refine le_trans (Finset.card_le_card ?_) (hOv v (hGood'Good hv))
    intro v' hv'
    obtain ⟨hv'G', hgt⟩ := Finset.mem_filter.mp hv'
    refine Finset.mem_filter.mpr ⟨hGood'Good hv'G', lt_of_lt_of_le hgt (Finset.card_le_card ?_)⟩
    intro u hu
    obtain ⟨huP, huQ1, huQ2⟩ := Finset.mem_filter.mp hu
    obtain ⟨hu1, hu2⟩ := Finset.mem_product.mp huP
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hS'sub hu1, hS'sub hu2⟩,
      hQmono u v huQ1, hQmono u v' huQ2⟩
  have h3bound := hN₃ n ((le_max_left _ _).trans hn) S' hS'card hcap' F hFir hF4 hFd
    hSF' hSnonv Good' hGood'sub hOv'
  have h2bound := h2 S B hcap hBsub Good hGood
  have h2real : ((∑ v ∈ Good, ((S ×ˢ S).filter (fun u => Q S u v)).card : ℕ) : ℝ) ≤
      ((∑ v ∈ Good', ((S' ×ˢ S').filter (fun u => Q S' u v)).card : ℕ) : ℝ) +
      80 * (B.card : ℝ) * (S.card : ℝ) ^ 2 := by
    exact_mod_cast h2bound
  have hKreal : (B.card : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hBcard
  have hSreal : (S.card : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hSn
  have hnn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have hn_pos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hceil : 160 * (K : ℝ) / η ≤ (n : ℝ) := by
    have h1n : Nat.ceil (160 * (K : ℝ) / η) ≤ n := le_trans (Nat.le_succ _) ((le_max_right _ _).trans hn)
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1n)
  have h160 : 160 * (K : ℝ) ≤ η * (n : ℝ) := by
    have := (div_le_iff₀ hη).mp hceil
    linarith
  have htail : 80 * (B.card : ℝ) * (S.card : ℝ) ^ 2 ≤ (η / 2) * (n : ℝ) ^ 3 := by
    have hBS : 80 * (B.card : ℝ) * (S.card : ℝ) ^ 2 ≤ 80 * (K : ℝ) * (n : ℝ) ^ 2 := by
      have hsq : (S.card : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := sq_le_sq' (by linarith) hSreal
      nlinarith
    have hKn : 80 * (K : ℝ) * (n : ℝ) ^ 2 ≤ (η / 2) * (n : ℝ) ^ 3 := by
      have hsqnn : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    exact le_trans hBS hKn
  change ((∑ v ∈ Good, ((S ×ˢ S).filter (fun u => Q S u v)).card : ℕ) : ℝ) ≤ η * (n : ℝ) ^ 3
  linarith

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R1
