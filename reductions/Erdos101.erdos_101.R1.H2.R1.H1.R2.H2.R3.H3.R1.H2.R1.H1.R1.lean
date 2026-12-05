import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R3_H3_R1_H2_R1

/-!
# Collinear triples on a curve: split by absolute irreducibility

The step bounds the three-colour collinear-triple sum on a real-irreducible curve `F = 0` of
degree between 4 and `d` by `η n ^ 2`. We split on whether `F` stays irreducible over `ℂ`.

1. `H1` (absolutely irreducible case): the same bound, with the extra hypothesis that the
   complexification of `F` is irreducible. This is the Elekes–Szabó / Raz–Sharir–de Zeeuw
   collinear-triple theorem for irreducible noncubic curves.
2. `H2` (complex-reducible case): if `F` is irreducible over `ℝ` but its complexification is not,
   then `F` has boundedly many real zeros (in terms of `d`). Indeed `F = c G conj(G)` over `ℂ` with
   coprime factors, every real zero lies on both, and Bézout gives at most `d ^ 2` points.

`main` splits on irreducibility over `ℂ`. In the second case `|S| ≤ B`, the sum is at most
`|D| |Z| |C| ≤ B ^ 3`, which is at most `η n ^ 2` once `n ≥ B ^ 3 / η + 1`.
-/

-- Credit: @idyllize

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R3_H3_R1_H2_R1_H1_R1

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical

/-- The absolutely irreducible case. -/
def H1 : Prop :=
  ∀ d : ℕ, ∀ η : ℝ, 0<η → ∃ N : ℕ, ∀ n ≥ N,
    ∀ S C D Z : Finset ℝ², S.card≤n → NonCollinearFor 5 (S : Set ℝ²) →
    C ⊆ S → D ⊆ S → Z ⊆ S → Disjoint C D → Disjoint C Z → Disjoint D Z →
    ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F →
    Irreducible (MvPolynomial.map (algebraMap ℝ ℂ) F) →
    4 ≤ F.totalDegree → F.totalDegree ≤ d →
    (∀ p ∈ S, eval (fun i => p i) F = 0) →
    ((∑ d ∈ D, ∑ z ∈ Z, (C.filter fun c => c ∈ line[ℝ,d,z]).card : ℕ) : ℝ) ≤ η*(n:ℝ)^2

/-- The real-irreducible, complex-reducible case: few real zeros. -/
def H2 : Prop :=
  ∀ d : ℕ, ∃ B : ℕ, ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → F.totalDegree ≤ d →
    ¬ Irreducible (MvPolynomial.map (algebraMap ℝ ℂ) F) →
    ∀ S : Finset ℝ², (∀ p ∈ S, eval (fun i => p i) F = 0) → S.card ≤ B

lemma sum_le_cube {S C D Z : Finset ℝ²} (hC : C ⊆ S) (hD : D ⊆ S) (hZ : Z ⊆ S) :
    (∑ d ∈ D, ∑ z ∈ Z, (C.filter fun c => c ∈ line[ℝ,d,z]).card : ℕ) ≤ S.card ^ 3 := by
  calc (∑ d ∈ D, ∑ z ∈ Z, (C.filter fun c => c ∈ line[ℝ,d,z]).card : ℕ)
      ≤ ∑ _d ∈ D, ∑ _z ∈ Z, C.card :=
        sum_le_sum fun _ _ => sum_le_sum fun _ _ => card_filter_le _ _
    _ = D.card * (Z.card * C.card) := by simp
    _ ≤ S.card * (S.card * S.card) :=
        Nat.mul_le_mul (card_le_card hD) (Nat.mul_le_mul (card_le_card hZ) (card_le_card hC))
    _ = S.card ^ 3 := by ring

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R3_H3_R1_H2_R1.H1 := by
  intro h1 h2 d η hη
  obtain ⟨N₁, hN₁⟩ := h1 d η hη
  obtain ⟨B, hB⟩ := h2 d
  refine ⟨max N₁ (⌈(B : ℝ) ^ 3 / η⌉₊ + 1), ?_⟩
  intro n hn S C D Z hS cap hC hD hZ hCD hCZ hDZ F hF hdeg4 hdeg hzero
  by_cases hirr : Irreducible (MvPolynomial.map (algebraMap ℝ ℂ) F)
  · exact hN₁ n (le_trans (le_max_left _ _) hn) S C D Z hS cap hC hD hZ hCD hCZ hDZ F hF hirr
      hdeg4 hdeg hzero
  · have hSB : S.card ≤ B := hB F hF hdeg hirr S hzero
    have hsum := sum_le_cube (D := D) (Z := Z) hC hD hZ
    have h3 : ((∑ d ∈ D, ∑ z ∈ Z, (C.filter fun c => c ∈ line[ℝ,d,z]).card : ℕ) : ℝ)
        ≤ (B : ℝ) ^ 3 := by
      have : (∑ d ∈ D, ∑ z ∈ Z, (C.filter fun c => c ∈ line[ℝ,d,z]).card : ℕ) ≤ B ^ 3 :=
        hsum.trans (Nat.pow_le_pow_left hSB 3)
      exact_mod_cast this
    have hn' : (⌈(B : ℝ) ^ 3 / η⌉₊ + 1 : ℕ) ≤ n := le_trans (le_max_right _ _) hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hceil : (B : ℝ) ^ 3 / η ≤ n := by
      have := Nat.le_ceil ((B : ℝ) ^ 3 / η)
      have h4 : ⌈(B : ℝ) ^ 3 / η⌉₊ ≤ n := by omega
      have : ((⌈(B : ℝ) ^ 3 / η⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast h4
      linarith
    have hB3 : (B : ℝ) ^ 3 ≤ η * n := by
      rw [div_le_iff₀ hη] at hceil; linarith
    calc _ ≤ (B : ℝ) ^ 3 := h3
      _ ≤ η * n := hB3
      _ ≤ η * (n : ℝ) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hη.le
        nlinarith

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R3_H3_R1_H2_R1_H1_R1
