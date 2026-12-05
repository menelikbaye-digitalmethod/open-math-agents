import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R2

/-! Transfer a quantitative bound in the primes to arbitrary dyadic intervals. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R2_H1_R2

open Erdos142 OMA.R_Erdos142_erdos_142_variants_lower_R42

/-- A quantitative relative progression estimate in the primes up to four dyadic units. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 1 → ∃ B : ℝ, ∀ (j : ℕ) (P : Finset ℕ),
    (∀ p ∈ P, p.Prime ∧ p ≤ 4 * 2 ^ j) → (P : Set ℕ).IsAPOfLengthFree k →
    (P.card : ℝ) * ((j : ℝ) + 1) ^ 3 ≤ B * (2 : ℝ) ^ j

/-- Averaging shifts captures a reciprocal-logarithmic fraction of any set in the primes. -/
def H2 : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ (j : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 (2 ^ j) →
    ∃ (t : ℕ) (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ p ≤ 4 * 2 ^ j ∧
      ∃ s ∈ S, p = t + s) ∧ (S.card : ℝ) ≤ D * P.card * ((j : ℝ) + 1)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R2.H1 := by
  intro hprime havg k hk ho
  obtain ⟨B, hB⟩ := hprime k hk ho
  obtain ⟨D, hD, hshift⟩ := havg
  refine ⟨D * B, fun j => ?_⟩
  obtain ⟨S, hS, hf, he⟩ := exists_maximizer (k := k) (by omega) (2 ^ j)
  obtain ⟨t, P, hp, hc⟩ := hshift j S hS
  have hfree : (P : Set ℕ).IsAPOfLengthFree k := by
    rw [apFree_iff (by omega)] at hf ⊢
    rintro ⟨a, d, hd, ha⟩
    obtain ⟨s, _, hs⟩ := (hp a (by simpa using ha 0 (by omega))).2.2
    apply hf
    refine ⟨s, d, hd, fun i hi => ?_⟩
    obtain ⟨u, hu, heq⟩ := (hp _ (ha i hi)).2.2
    have : s + i * d = u := by omega
    rw [this]
    exact hu
  have hb := hB j P (fun p h => ⟨(hp p h).1, (hp p h).2.1⟩) hfree
  rw [he, le_div_iff₀ (by positivity)]
  calc
    _ ≤ (D * P.card * ((j : ℝ) + 1)) * ((j : ℝ) + 1) ^ 2 :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = D * (P.card * ((j : ℝ) + 1) ^ 3) := by ring
    _ ≤ D * (B * (2 : ℝ) ^ j) := mul_le_mul_of_nonneg_left hb hD
    _ = _ := by ring

end OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R2_H1_R2
