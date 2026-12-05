import FormalConjectures.Books.BugeaudDistributionModuloOne.IntDistanceDistribution

/-!
# Frontier-reducer split of Bugeaud01.waldschmidt (template b)

H1 is the eventual Waldschmidt bound ||e^n|| > n^(-c) for large n; H2 is that e^n is never an integer for n ≥ 2 (irrationality of e^n, a classical theorem, not trivial in Lean). The finite range is absorbed by raising c. The open difficulty is in H1.
-/
namespace OMA.R_Bugeaud01_waldschmidt_R1

open Filter Bugeaud01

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
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-c) < distToNearestInt (Real.exp n)

def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → 0 < distToNearestInt (Real.exp n)

theorem main : H1 → H2 → type_of% @Bugeaud01.waldschmidt := by
  rintro ⟨c, hc, hev⟩ hpos
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  obtain ⟨δ, hδ, hb⟩ := fin_pos (fun n : ℕ => 2 ≤ n) (fun n : ℕ => distToNearestInt (Real.exp n)) hpos N
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨max c m, lt_max_of_lt_left hc, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rcases lt_or_ge n N with h | h
  · have h1 : δ ≤ distToNearestInt (Real.exp n) := hb n h hn
    have h2 : (n : ℝ) ^ (-(max c (m : ℝ))) ≤ (n : ℝ) ^ (-(m : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (le_max_right _ _))
    have h3 : (n : ℝ) ^ (-(m : ℝ)) ≤ (2 : ℝ) ^ (-(m : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hn2 (by simp)
    have h4 : (2 : ℝ) ^ (-(m : ℝ)) = (1 / 2 : ℝ) ^ m := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
    linarith
  · exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (le_max_left _ _))) (hN n h)

end OMA.R_Bugeaud01_waldschmidt_R1
