import OMAReductions.R_Erdos865_erdos_865_variants_sos_R1_H2_R1

/-!
# Reduction of step Erdos865.erdos_865.variants.sos.R1.H2.R1.H2

Reduces the Erdos-Sos induction step (for every k >= 4, the upper bound for k implies
the upper bound for k + 1) to two independent parts:
* H1: the dense-doubles clique theorem for k + 1 (if A subset [1, N] has at least delta * N
  elements a with 2a in A, then for large N it contains a (k + 1)-sum-clique);
* H2: the induction step restricted to double-free sets B subset [1, N] (x in B -> 2x not in B).
-/

namespace OMA.R_Erdos865_erdos_865_variants_sos_R1_H2_R1_H2_R1

open Filter Finset

/-- Dense simultaneous doubles force a (k + 1)-sum-clique for every k >= 4. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ δ : ℝ, 0 < δ → ∀ᶠ (N : ℕ) in atTop,
    ∀ A ⊆ Icc 1 N,
      δ * (N : ℝ) ≤ ((A.filter (fun a => 2 * a ≤ N ∧ 2 * a ∈ A)).card : ℝ) →
      ∃ S ⊆ A, S.card = k + 1 ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x + y ∈ A

/-- The induction step from k to k + 1 restricted to double-free sets B subset [1, N]. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ (N : ℕ) in atTop,
      ∀ A ⊆ Icc 1 N,
        ((1 / 2 : ℝ) * (1 + ∑ r ∈ Icc 1 (k - 2), (1 / 4 : ℝ) ^ r) + ε) * N ≤ A.card →
        ∃ S ⊆ A, S.card = k ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x + y ∈ A) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ (N : ℕ) in atTop,
      ∀ B ⊆ Icc 1 N, (∀ x ∈ B, 2 * x ∉ B) →
        ((1 / 2 : ℝ) * (1 + ∑ r ∈ Icc 1 (k + 1 - 2), (1 / 4 : ℝ) ^ r) + ε) * N ≤ B.card →
        ∃ S ⊆ B, S.card = k + 1 ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x + y ∈ B)

theorem main : H1 → H2 → OMA.R_Erdos865_erdos_865_variants_sos_R1_H2_R1.H2 := by
  classical
  intro h1 h2 k hk ih ε hε
  have hε2 : (0 : ℝ) < ε / 2 := by positivity
  filter_upwards [h1 k hk (ε / 2) hε2, h2 k hk ih (ε / 2) hε2] with N hN1 hN2 A hA hcard
  let D := A.filter (fun a => 2 * a ≤ N ∧ 2 * a ∈ A)
  by_cases hD : (ε / 2) * (N : ℝ) ≤ (D.card : ℝ)
  · exact hN1 A hA hD
  · push_neg at hD
    let B := A \ D
    have hBA : B ⊆ A := sdiff_subset
    have hBIcc : B ⊆ Icc 1 N := hBA.trans hA
    have hDF : ∀ x ∈ B, 2 * x ∉ B := by
      intro x hx h2x
      have hxA : x ∈ A := (mem_sdiff.mp hx).1
      have hxNotD : x ∉ D := (mem_sdiff.mp hx).2
      have h2xA : 2 * x ∈ A := hBA h2x
      have h2xN : 2 * x ≤ N := (mem_Icc.mp (hA h2xA)).2
      exact hxNotD (mem_filter.mpr ⟨hxA, h2xN, h2xA⟩)
    have hsum : B.card + D.card = A.card := card_sdiff_add_card_eq_card (filter_subset _ _)
    have hsumR : (B.card : ℝ) + (D.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hsum
    have hsplit :
        ((1 / 2 : ℝ) * (1 + ∑ r ∈ Icc 1 (k + 1 - 2), (1 / 4 : ℝ) ^ r) + ε) * (N : ℝ) =
        ((1 / 2 : ℝ) * (1 + ∑ r ∈ Icc 1 (k + 1 - 2), (1 / 4 : ℝ) ^ r) + ε / 2) * (N : ℝ) +
          (ε / 2) * (N : ℝ) := by
      ring
    have hBcard :
        ((1 / 2 : ℝ) * (1 + ∑ r ∈ Icc 1 (k + 1 - 2), (1 / 4 : ℝ) ^ r) + ε / 2) * (N : ℝ) ≤
          (B.card : ℝ) := by
      linarith
    obtain ⟨S, hSB, hScard, hSsum⟩ := hN2 B hBIcc hDF hBcard
    exact ⟨S, hSB.trans hBA, hScard, fun x hx y hy hxy => hBA (hSsum x hx y hy hxy)⟩

end OMA.R_Erdos865_erdos_865_variants_sos_R1_H2_R1_H2_R1
