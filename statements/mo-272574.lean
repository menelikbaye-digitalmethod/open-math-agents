import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Finset.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card

/-!
# Banach density of a sequence of spheres in a virtually nilpotent group

Source: https://mathoverflow.net/questions/272574/banach-density-of-a-sequence-of-spheres-in-a-virtually-nilpotent-group
(2017; CC BY-SA 3.0).
Credit: @dzako

Question: Let `G` be a finitely-generated group of polynomial growth equipped with the word metric
with respect to a fixed finite symmetric generating set `S`. For a fixed integer `m ≥ 2`, let
  `A = {g ∈ G : |g| = m n for some n ∈ ℕ}`
be the union of spheres of radii divisible by `m`. Is there a constant `c > 0`, independent of
`g ∈ G` and `k ∈ ℕ`, such that
  `c * (#(B_k ∩ A) / #B_k) ≥ #(g B_k ∩ A) / #B_k`
where `B_k = {h ∈ G : |h| ≤ k}` is the ball of radius `k` in the word metric?

Conventions:
* `wordLen S g` is the word length `|g|` of `g ∈ G` with respect to a finite symmetric generating
  set `S : Finset G`, defined as the infimum of lengths of lists `l : List G` with entries in `S`
  whose product equals `g`.
* `wordBall S k = {h : G | wordLen S h ≤ k}` is the closed ball `B_k` of radius `k`.
* `sphereUnion S m = {h : G | ∃ n : ℕ, wordLen S h = m * n}` is the set `A`.
* Cardinalities are expressed via `Set.ncard`.
* Polynomial growth is stated as `∃ C d : ℕ, ∀ k : ℕ, (wordBall S k).ncard ≤ C * (k + 1) ^ d`.
* `main` asserts the affirmative answer (existence of a uniform constant `c > 0` independent of
  `g` and `k`).
-/

namespace OMA.S_mo_272574

/-- Word length `|g|` with respect to a finite generating set `S : Finset G`. -/
noncomputable def wordLen {G : Type} [Group G] (S : Finset G) (g : G) : ℕ :=
  sInf {r : ℕ | ∃ l : List G, l.length = r ∧ (∀ s ∈ l, s ∈ S) ∧ l.prod = g}

/-- Closed ball `B_k = {h ∈ G : |h| ≤ k}` of radius `k` in the word metric of `(G, S)`. -/
def wordBall {G : Type} [Group G] (S : Finset G) (k : ℕ) : Set G :=
  {h : G | wordLen S h ≤ k}

/-- Union of spheres `A = {h ∈ G : ∃ n ∈ ℕ, |h| = m * n}` of radii divisible by `m`. -/
def sphereUnion {G : Type} [Group G] (S : Finset G) (m : ℕ) : Set G :=
  {h : G | ∃ n : ℕ, wordLen S h = m * n}

/-- Affirmative answer to MathOverflow 272574: for every finitely generated group `G` of polynomial
growth with finite symmetric generating set `S` and every integer `m ≥ 2`, there is a constant
`c > 0` (independent of `g ∈ G` and `k ∈ ℕ`) such that
`c * (#(B_k ∩ A) / #B_k) ≥ #(g B_k ∩ A) / #B_k`. -/
theorem main :
    ∀ (G : Type) [Group G] (S : Finset G),
      (∀ s ∈ S, s⁻¹ ∈ S) →
      Subgroup.closure (S : Set G) = ⊤ →
      (∃ C d : ℕ, ∀ k : ℕ, (wordBall S k).ncard ≤ C * (k + 1) ^ d) →
      ∀ (m : ℕ), 2 ≤ m →
        ∃ c : ℝ, 0 < c ∧
          ∀ (g : G) (k : ℕ),
            (((fun h => g * h) '' wordBall S k ∩ sphereUnion S m).ncard : ℝ) /
                ((wordBall S k).ncard : ℝ) ≤
              c * (((wordBall S k ∩ sphereUnion S m).ncard : ℝ) /
                ((wordBall S k).ncard : ℝ)) := by
  sorry

end OMA.S_mo_272574
