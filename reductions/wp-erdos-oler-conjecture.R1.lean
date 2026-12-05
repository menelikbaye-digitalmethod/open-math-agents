import OMAStatements.S_wp_erdos_oler_conjecture

-- Reduction wp-erdos-oler-conjecture.R1 of Erdős–Oler conjecture
-- Credit: @kaitsbox37-pixel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Erdős–Oler: Oler's theorem plus a lower bound for one circle fewer

Write `T = k (k + 1) / 2` and `c = 2 (k - 1) + 2 √3`, the side of the triangle around the
triangular arrangement of `T` unit circles.

* `H1` is Oler's theorem (1961): the optimal side for `T` unit circles is exactly `c`.
* `H2` is the first case of the conjecture in concrete form: two unit circles do not fit in a
  triangle of side less than `2 + 2 √3`.
* `H3` is the remaining open part in concrete form, with no infimum: for `k ≥ 3`, a triangle
  holding `T - 1` unit circles has side at least `c`.

The reduction proves the rest: a packing of `T` circles restricts to one of `T - 1` circles, so
`optSide (T - 1) ≤ optSide T` (the set for `T` is nonempty because its infimum `c` is not `0`),
and the lower bounds `H2`, `H3` give `c ≤ optSide (T - 1)`.
-/

namespace OMA.R_wp_erdos_oler_conjecture_R1

open OMA.S_wp_erdos_oler_conjecture

/-- Oler's theorem: the optimal side for a triangular number of unit circles. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → optSide (k * (k + 1) / 2) = 2 * ((k : ℝ) - 1) + 2 * Real.sqrt 3

/-- Two unit circles need a triangle of side at least `2 + 2 √3`. -/
def H2 : Prop :=
  ∀ a : ℝ, 0 ≤ a → Packs 2 a → 2 + 2 * Real.sqrt 3 ≤ a

/-- For `k ≥ 3`, one circle fewer than the triangular number still needs side `2 (k - 1) + 2 √3`. -/
def H3 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ a : ℝ, 0 ≤ a → Packs (k * (k + 1) / 2 - 1) a →
    2 * ((k : ℝ) - 1) + 2 * Real.sqrt 3 ≤ a

/-- A packing of `n` circles restricts to a packing of fewer circles. -/
lemma packs_mono {m n : ℕ} (h : m ≤ n) {a : ℝ} (hp : Packs n a) : Packs m a := by
  obtain ⟨c, hc1, hc2⟩ := hp
  refine ⟨fun i => c (Fin.castLE h i), fun i => hc1 _, fun i j hij => hc2 _ _ ?_⟩
  intro h'
  exact hij (Fin.castLE_injective h h')

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_erdos_oler_conjecture.main := by
  intro h1 h2 h3 k hk
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hT := h1 k hk
  have hne : {a : ℝ | 0 ≤ a ∧ Packs (k * (k + 1) / 2) a}.Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty] at hem
    have h0 : optSide (k * (k + 1) / 2) = 0 := by
      unfold optSide
      rw [hem]
      exact Real.sInf_empty
    rw [h0] at hT
    nlinarith
  have hsub : {a : ℝ | 0 ≤ a ∧ Packs (k * (k + 1) / 2) a} ⊆
      {a : ℝ | 0 ≤ a ∧ Packs (k * (k + 1) / 2 - 1) a} :=
    fun a ha => ⟨ha.1, packs_mono (Nat.sub_le _ _) ha.2⟩
  have hbdd : BddBelow {a : ℝ | 0 ≤ a ∧ Packs (k * (k + 1) / 2 - 1) a} :=
    ⟨0, fun a ha => ha.1⟩
  apply le_antisymm
  · exact csInf_le_csInf hbdd hne hsub
  · rw [hT]
    apply le_csInf (hne.mono hsub)
    intro a ha
    rcases Nat.lt_or_ge k 3 with hk3 | hk3
    · have hk2 : k = 2 := by omega
      subst hk2
      have hp : Packs 2 a := ha.2
      have := h2 a ha.1 hp
      push_cast
      linarith
    · exact h3 k hk3 a ha.1 ha.2

end OMA.R_wp_erdos_oler_conjecture_R1
