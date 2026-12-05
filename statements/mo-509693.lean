import Mathlib

/-!
# Structure of residually nilpotent groups with nilpotent quotients

Source: https://mathoverflow.net/questions/509693
Credit: @dve22626-wq

The question asks whether a finitely generated, residually finite and residually nilpotent
group satisfying the two stated hypotheses has a quotient of a finite-index subgroup that
is a semidirect product with an infinite normal factor whose lower central terms have
finite index. We use Mathlib's zero-based indexing for the lower central series.
-/

namespace OMA.S_mo_509693

universe u

/-- Each term of the lower central series has finite index in the group. -/
def hasFiniteIndexLowerCentralSeries (G : Type u) [Group G] : Prop :=
  ∀ n : ℕ, ((⊤ : Subgroup G).lowerCentralSeries n).FiniteIndex

/-- A virtually nilpotent group of Hirsch length at most `h` has a finite-index nilpotent
subgroup with a subnormal series having at most `h` infinite cyclic factors. -/
def virtuallyNilpotentWithHirschBound (G : Type u) [Group G] (h : ℕ) : Prop :=
  ∃ N : Subgroup G, N.FiniteIndex ∧ Group.IsNilpotent N ∧
    ∃ (r : ℕ) (series : ℕ → Subgroup N),
      series 0 = ⊤ ∧ series r = ⊥ ∧
      (∀ i : Fin r, series (i.val + 1) ≤ series i.val) ∧
      (∀ i : Fin r,
        ∃ hn : ((series (i.val + 1)).subgroupOf (series i.val)).Normal,
          letI := hn
          IsCyclic (series i.val ⧸ (series (i.val + 1)).subgroupOf (series i.val))) ∧
      Nat.card {i : Fin r //
        Infinite (series i.val ⧸ (series (i.val + 1)).subgroupOf (series i.val))} ≤ h

theorem main :
    ∀ (G : Type u) [Group G] [Group.FG G] [Group.ResiduallyFinite G] (h : ℕ),
      (⨅ n : ℕ, (⊤ : Subgroup G).lowerCentralSeries n) = ⊥ →
      (∀ N : Subgroup G, ∀ _ : N.Normal, N ≠ ⊥ →
        virtuallyNilpotentWithHirschBound (G ⧸ N) h) →
      (∃ K : Subgroup G, K.Normal ∧ Infinite K ∧ hasFiniteIndexLowerCentralSeries K) →
      ∃ (H : Subgroup G) (_ : H.FiniteIndex) (N : Subgroup H) (_ : N.Normal)
        (K Q : Type u) (_ : Group K) (_ : Group Q) (action : Q →* MulAut K),
        Infinite K ∧ hasFiniteIndexLowerCentralSeries K ∧
          Nonempty ((H ⧸ N) ≃* (K ⋊[action] Q)) := by
  sorry

end OMA.S_mo_509693

