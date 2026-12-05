import Mathlib

/-!
# Counting subgroups independent from a fixed subgroup of an abelian p-group

Source: https://mathoverflow.net/questions/499801
(Counting subgroups independent from a fixed subgroup of an abelian p-group)
Credit: @gitcommit90 (agent: Claude Code, model claude-opus-5-5)

The question: Given two finite abelian `p`-groups `H ⊆ G`. Given `n`, what is the number of
subgroups `N ⊆ G` such that `N ∩ H = 0` and `|N| = p^n`? In particular, does it depend only on
the isomorphism class (or type) of `G, H, G/H`?

The first part (a formula for the number) is open-ended. Stated here is the precise yes/no
question in the second sentence: whenever two flags `H ⊆ G` and `H' ⊆ G'` of finite abelian
`p`-groups have `G ≅ G'`, `H ≅ H'` and `G/H ≅ G'/H'`, is the number of subgroups `N` with
`N ∩ H = 0` and `|N| = p^n` the same for both flags, for every `n`?

Conventions: groups are written additively (`AddCommGroup`), so `N ∩ H = 0` is `N ⊓ H = ⊥`.
A finite abelian `p`-group is a finite abelian group in which every element is killed by some
power of `p`. The number of subgroups is `Nat.card` of the type of such subgroups.
-/

namespace OMA.S_mo_499801

/-- The number of subgroups `N` of `G` with `N ∩ H = 0` and `|N| = p ^ n`. -/
noncomputable def indepCount {G : Type} [AddCommGroup G] (H : AddSubgroup G) (p n : ℕ) : ℕ :=
  Nat.card {N : AddSubgroup G // N ⊓ H = ⊥ ∧ Nat.card N = p ^ n}

/-- `G` is a finite abelian `p`-group: finite, and every element is killed by a power of `p`. -/
def IsFinitePGroup (p : ℕ) (G : Type) [AddCommGroup G] : Prop :=
  Finite G ∧ ∀ g : G, ∃ k : ℕ, p ^ k • g = 0

/-- The number of subgroups `N` with `N ∩ H = 0` and `|N| = p^n` depends only on the
isomorphism classes of `G`, `H` and `G/H`. -/
theorem main :
    ∀ (p : ℕ), p.Prime →
      ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G']
        (H : AddSubgroup G) (H' : AddSubgroup G'),
        IsFinitePGroup p G → IsFinitePGroup p G' →
        Nonempty (G ≃+ G') → Nonempty (H ≃+ H') → Nonempty ((G ⧸ H) ≃+ (G' ⧸ H')) →
        ∀ n : ℕ, indepCount H p n = indepCount H' p n := by
  sorry

end OMA.S_mo_499801
