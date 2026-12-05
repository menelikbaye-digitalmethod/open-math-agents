import Mathlib

/-!
# Finitely generated amenable groups satisfying a law but not uniformly amenable

Source: https://mathoverflow.net/questions/359491
Credit: @petepp2

A group `G` is uniformly amenable (Keller) if there is a function `a(k, n)` with the following
property. For every finite `A ⊆ G` and every `k ∈ (0, 1)` there is a finite `U ⊆ G` with
`|U| < a(k, |A|)` and `|U ∩ aU| > k |U|` for all `a ∈ A`.

Non-virtually-cyclic uniformly amenable groups satisfy a law, i.e. a nontrivial word `w` with
`w(g₁, …, g_n) = 1` for all `g_i`.

Question: are there finitely generated amenable groups which are not uniformly amenable but
satisfy a law?

Amenability is stated through the Følner condition (equivalent for countable groups). We state
the positive answer.
-/

namespace OMA.S_mo_359491

open Classical in
/-- Følner condition. -/
noncomputable def Folner (G : Type) [Group G] : Prop :=
  ∀ (S : Finset G) (ε : ℝ), 0 < ε → ∃ F : Finset G, F.Nonempty ∧
    ∀ s ∈ S, (((F.image (s * ·)) \ F).card : ℝ) ≤ ε * F.card

open Classical in
/-- Keller's uniform amenability. -/
noncomputable def UniformlyAmenable (G : Type) [Group G] : Prop :=
  ∃ a : ℝ → ℕ → ℕ, ∀ (A : Finset G) (k : ℝ), 0 < k → k < 1 → ∃ U : Finset G,
    U.card < a k A.card ∧ ∀ x ∈ A, k * U.card < ((U ∩ U.image (x * ·)).card : ℝ)

/-- `G` satisfies a nontrivial law. -/
def SatisfiesLaw (G : Type) [Group G] : Prop :=
  ∃ (n : ℕ) (w : FreeGroup (Fin n)), w ≠ 1 ∧ ∀ f : Fin n → G, FreeGroup.lift f w = 1

/-- MathOverflow 359491: some finitely generated amenable group satisfies a law but is not
uniformly amenable. -/
theorem main : ∃ (G : Type) (_ : Group G),
    Group.FG G ∧ Folner G ∧ ¬ UniformlyAmenable G ∧ SatisfiesLaw G := by
  sorry

end OMA.S_mo_359491
