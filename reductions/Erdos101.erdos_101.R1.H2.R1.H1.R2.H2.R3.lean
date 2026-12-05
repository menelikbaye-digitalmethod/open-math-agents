import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2

/-!
# Five-Partite Rainbow Quadruple Extraction and Linear Part-Size Forcing

Reduces `OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2.H2` into three stages:
1. `H1`: Since every quadruple incidence involves five pairwise distinct points
   `(u.1, v.1, u.2, v.2, z)`, averaging over 5-colorings `S → Fin 5` extracts pairwise disjoint
   subsets `A, B, C, D, Z ⊆ S` capturing at least `1 / 3125` of all quadruple incidences.
2. `H2`: Under `NonCollinearFor 5 S`, cubic rainbow quadruple incidences force all five parts
   `A, B, C, D, Z` to have linear cardinality `≥ (c / 16) * n`.
3. `H3`: Five-partite rainbow bounded-overlap quadruple incidence bound on linear-size parts
   inside `Z(F)`.
-/

-- Credit: @DPS0340

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R3

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

/-- Five-coloring rainbow averaging: there exist five pairwise disjoint subsets `A, B, C, D, Z`
of `S` retaining at least `1 / 3125` of all quadruple incidences. -/
def H1 : Prop :=
  let Q : Finset ℝ² → ℝ² × ℝ² → ℝ² × ℝ² → Prop := fun T u v =>
    ∃ z ∈ T, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
      line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
      z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]
  ∀ S : Finset ℝ², ∀ Good : Finset (ℝ² × ℝ²), Good ⊆ S ×ˢ S →
    ∃ A B C D Z : Finset ℝ²,
      A ⊆ S ∧ B ⊆ S ∧ C ⊆ S ∧ D ⊆ S ∧ Z ⊆ S ∧
      Pairwise (Function.onFun Disjoint ![A, B, C, D, Z]) ∧
      (∑ v ∈ Good, ((S ×ˢ S).filter (fun u => Q S u v)).card) ≤
        3125 * (∑ v ∈ Good.filter (fun v => v.1 ∈ B ∧ v.2 ∈ D),
          ((A ×ˢ C).filter (fun u => Q Z u v)).card)

/-- Linear part-size forcing: cubic five-partite rainbow quadruple incidences force all five
parts `A, B, C, D, Z` to have size at least `(c / 16) * n`. -/
def H2 : Prop :=
  let Q : Finset ℝ² → ℝ² × ℝ² → ℝ² × ℝ² → Prop := fun T u v =>
    ∃ z ∈ T, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
      line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
      z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]
  ∀ n : ℕ, ∀ c : ℝ, 0 < c →
    ∀ S A B C D Z : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      A ⊆ S → B ⊆ S → C ⊆ S → D ⊆ S → Z ⊆ S →
      ∀ Good : Finset (ℝ² × ℝ²), Good ⊆ B ×ˢ D →
        c * (n : ℝ) ^ 3 ≤ ((∑ v ∈ Good, ((A ×ˢ C).filter (fun u => Q Z u v)).card : ℕ) : ℝ) →
        (c / 16) * (n : ℝ) ≤ (A.card : ℝ) ∧ (c / 16) * (n : ℝ) ≤ (B.card : ℝ) ∧
        (c / 16) * (n : ℝ) ≤ (C.card : ℝ) ∧ (c / 16) * (n : ℝ) ≤ (D.card : ℝ) ∧
        (c / 16) * (n : ℝ) ≤ (Z.card : ℝ)

/-- Five-partite rainbow bounded-overlap quadruple incidence bound on linear-size disjoint
parts of `Z(F)`. -/
def H3 : Prop :=
  let Q : Finset ℝ² → ℝ² × ℝ² → ℝ² × ℝ² → Prop := fun T u v =>
    ∃ z ∈ T, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
      line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
      z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]
  ∀ d M : ℕ, ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S A B C D Z : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      A ⊆ S → B ⊆ S → C ⊆ S → D ⊆ S → Z ⊆ S →
      Pairwise (Function.onFun Disjoint ![A, B, C, D, Z]) →
      (c / 16) * (n : ℝ) ≤ (A.card : ℝ) → (c / 16) * (n : ℝ) ≤ (B.card : ℝ) →
      (c / 16) * (n : ℝ) ≤ (C.card : ℝ) → (c / 16) * (n : ℝ) ≤ (D.card : ℝ) →
      (c / 16) * (n : ℝ) ≤ (Z.card : ℝ) →
      ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ p ∈ S, eval (fun i => p i) F = 0) →
        ∀ Good : Finset (ℝ² × ℝ²), Good ⊆ B ×ˢ D →
          (∀ v ∈ Good,
            (Good.filter (fun v' =>
              M < ((A ×ˢ C).filter (fun u => Q Z u v ∧ Q Z u v')).card)).card ≤ M) →
          ((∑ v ∈ Good, ((A ×ˢ C).filter (fun u => Q Z u v)).card : ℕ) : ℝ) ≤ c * (n : ℝ) ^ 3

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2.H2 := by
  intro h1 h2 h3 d M η hη
  let Q : Finset ℝ² → ℝ² × ℝ² → ℝ² × ℝ² → Prop := fun T u v =>
    ∃ z ∈ T, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
      line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
      z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]
  obtain ⟨N₃, hN₃⟩ := h3 d M (η / 3125) (by linarith)
  refine ⟨N₃, ?_⟩
  intro n hn S hSn hcap F hFir hF4 hFd hSF Good hGood hOv
  change ((∑ v ∈ Good, ((S ×ˢ S).filter (fun u => Q S u v)).card : ℕ) : ℝ) ≤ η * (n : ℝ) ^ 3
  obtain ⟨A, B, C, D, Z, hAS, hBS, hCS, hDS, hZS, hdisj, hrb⟩ := h1 S Good hGood
  let Good' := Good.filter (fun v => v.1 ∈ B ∧ v.2 ∈ D)
  have hGood'BD : Good' ⊆ B ×ˢ D := by
    intro v hv
    obtain ⟨_, h1v, h2v⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_product.mpr ⟨h1v, h2v⟩
  have hGood'G : Good' ⊆ Good := Finset.filter_subset _ _
  have hrb_real : ((∑ v ∈ Good, ((S ×ˢ S).filter (fun u => Q S u v)).card : ℕ) : ℝ) ≤
      3125 * ((∑ v ∈ Good', ((A ×ˢ C).filter (fun u => Q Z u v)).card : ℕ) : ℝ) := by
    exact_mod_cast hrb
  by_cases hsmall : ((∑ v ∈ Good', ((A ×ˢ C).filter (fun u => Q Z u v)).card : ℕ) : ℝ) ≤
      (η / 3125) * (n : ℝ) ^ 3
  · linarith
  · push Not at hsmall
    obtain ⟨hAl, hBl, hCl, hDl, hZl⟩ := h2 n (η / 3125) (by linarith) S A B C D Z hSn hcap
      hAS hBS hCS hDS hZS Good' hGood'BD (le_of_lt hsmall)
    have hOv' : ∀ v ∈ Good',
        (Good'.filter (fun v' =>
          M < ((A ×ˢ C).filter (fun u => Q Z u v ∧ Q Z u v')).card)).card ≤ M := by
      intro v hv
      refine le_trans (Finset.card_le_card ?_) (hOv v (hGood'G hv))
      intro v' hv'
      obtain ⟨hv'G', hgt⟩ := Finset.mem_filter.mp hv'
      refine Finset.mem_filter.mpr ⟨hGood'G hv'G', lt_of_lt_of_le hgt (Finset.card_le_card ?_)⟩
      intro u hu
      obtain ⟨huP, ⟨z1, hz1, r1⟩, ⟨z2, hz2, r2⟩⟩ := Finset.mem_filter.mp hu
      obtain ⟨hu1, hu2⟩ := Finset.mem_product.mp huP
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hAS hu1, hCS hu2⟩,
        ⟨z1, hZS hz1, r1⟩, ⟨z2, hZS hz2, r2⟩⟩
    have h3le := hN₃ n hn S A B C D Z hSn hcap hAS hBS hCS hDS hZS hdisj
      hAl hBl hCl hDl hZl F hFir hF4 hFd hSF Good' hGood'BD hOv'
    linarith

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R3
