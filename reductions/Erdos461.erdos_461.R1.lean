import FormalConjectures.ErdosProblems.«461»

/-!
# Frontier-reducer split of Erdos461.erdos_461 (template b)

H1 is the bound f(n,t) ≥ c t for all large t, uniformly in n; H2 is f(n,t) ≥ 1 for t ≥ 1. Small t is absorbed by c' = min(c, 1/(T+1)). H2 is easy; nearly all difficulty stays in H1.
-/
namespace OMA.R_Erdos461_erdos_461_R1

open Filter Erdos461


def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in atTop, ∀ n : ℕ, c * (t : ℝ) ≤ (f n t : ℝ)

def H2 : Prop :=
  ∀ n t : ℕ, 0 < t → 0 < f n t

theorem main : H1 → H2 → type_of% @Erdos461.erdos_461 := by
  rintro ⟨c, hc, hev⟩ hpos
  obtain ⟨T, hT⟩ := eventually_atTop.mp hev
  refine ⟨min c (1 / ((T : ℝ) + 1)), lt_min hc (by positivity), fun n t => ?_⟩
  rcases le_or_gt T t with h | h
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (hT t h n)
  · rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0; simp
    · have h1 : (1 : ℝ) ≤ (f n t : ℝ) := by exact_mod_cast hpos n t h0
      have ht : (t : ℝ) ≤ T + 1 := by exact_mod_cast (by omega : t ≤ T + 1)
      have h2 : min c (1 / ((T : ℝ) + 1)) * t ≤ 1 / ((T : ℝ) + 1) * t :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      have h3 : 1 / ((T : ℝ) + 1) * t ≤ 1 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; exact ht
      linarith

end OMA.R_Erdos461_erdos_461_R1
