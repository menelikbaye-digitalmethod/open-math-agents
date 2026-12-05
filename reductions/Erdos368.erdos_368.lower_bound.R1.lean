import FormalConjectures.ErdosProblems.«368»

/-!
# Frontier-reducer split of Erdos368.erdos_368.lower_bound (template b)

H1 is the eventual bound F(n) ≥ c (log n)^2 with its own constant; H2 is positivity of F on n ≥ 1. The finite initial range is absorbed by shrinking c. H2 is easy; nearly all difficulty stays in H1.
-/
namespace OMA.R_Erdos368_erdos_368_lower_bound_R1

open Filter Erdos368

lemma fin_pos (P : ℕ → Prop) (g : ℕ → ℝ) (h : ∀ n, P n → 0 < g n) (N : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n, n < N → P n → δ ≤ g n := by
  induction N with
  | zero => exact ⟨1, one_pos, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
  | succ N ih =>
    obtain ⟨δ, hδ, hb⟩ := ih
    by_cases hP : P N
    · refine ⟨min δ (g N), lt_min hδ (h N hP), fun n hn hPn => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with h' | h'
      · exact (min_le_left _ _).trans (hb n h' hPn)
      · subst h'; exact min_le_right _ _
    · refine ⟨δ, hδ, fun n hn hPn => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with h' | h'
      · exact hb n h' hPn
      · subst h'; exact absurd hPn hP

def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, 1 ≤ n → c * Real.log n ^ 2 ≤ (F n : ℝ)

def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → 0 < (F n : ℝ)

theorem main : H1 → H2 → type_of% @Erdos368.erdos_368.lower_bound := by
  rintro ⟨c, hc, hev⟩ hpos
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  obtain ⟨δ, hδ, hb⟩ := fin_pos (fun n : ℕ => 1 ≤ n) (fun n : ℕ => (F n : ℝ) / (Real.log n ^ 2 + 1))
    (fun n hn => div_pos (hpos n hn) (by positivity)) N
  refine ⟨min c δ, lt_min hc hδ, fun n hn => ?_⟩
  have hG : 0 ≤ Real.log n ^ 2 := by positivity
  rcases lt_or_ge n N with h | h
  · have h1 : δ ≤ (F n : ℝ) / (Real.log n ^ 2 + 1) := hb n h hn
    have h2 : δ * (Real.log n ^ 2 + 1) ≤ (F n : ℝ) := (le_div_iff₀ (by positivity)).mp h1
    have h3 : min c δ * Real.log n ^ 2 ≤ δ * Real.log n ^ 2 := mul_le_mul_of_nonneg_right (min_le_right _ _) hG
    nlinarith
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hG).trans (hN n h hn)

end OMA.R_Erdos368_erdos_368_lower_bound_R1
