import Mathlib

/-!
# Følner sequences of amenable groups of exponential growth

Source: https://mathoverflow.net/questions/43964
Credit: @ssepic

The question (as asked): let `G` be an amenable group of exponential growth and `S` a finite
symmetric generating set; let `B_k` be the closed ball of radius `k` about the identity in the
Cayley graph and `b_k = |B_k|`. If `lim b_{k+1}/b_k` exists, then no subsequence of the `B_k` is a
Følner sequence. Is this also true for those amenable groups of exponential growth for which
`lim b_{k+1}/b_k` does not exist?

`main` states the affirmative answer: whenever `lim b_{k+1}/b_k` does not exist, no subsequence of
the balls is a Følner sequence. (The answer on the page reports the question as open in general.)

Conventions:
* `G` is a discrete group, `S` a finite subset with `S⁻¹ = S` generating `G`. The closed ball of
  radius `k` is `B_k = ({1} ∪ S)^k`, the set of products of at most `k` elements of `S`.
* Amenable: there is a left-invariant finitely additive probability mean on all subsets of `G`.
* Exponential growth: `b_k ≥ c^k` for all `k`, for some `c > 1`. (Since `b` is submultiplicative,
  `lim b_k^{1/k} = inf b_k^{1/k}`, so this is the same as `lim b_k^{1/k} > 1`; it does not depend
  on `S`.)
* "`lim b_{k+1}/b_k` exists": the real sequence `b_{k+1}/b_k` converges to a real number. (It is
  bounded by `|S| + 1`, so it cannot tend to `+∞`.)
* A sequence `F_n` of nonempty finite sets is Følner when `|gF_n ∆ F_n| / |F_n| → 0` for every
  `g ∈ G`; a subsequence of the balls is `n ↦ B_{φ n}` with `φ` strictly increasing. (The balls
  are symmetric, so the left and right Følner conditions agree on them.)
-/

namespace OMA.S_mo_43964

open Filter Topology Pointwise

/-- Amenability of a discrete group: a left-invariant finitely additive probability mean. -/
def IsAmenable (G : Type*) [Group G] : Prop :=
  ∃ m : Set G → ℝ, (∀ s, 0 ≤ m s) ∧ m Set.univ = 1 ∧
    (∀ s t : Set G, Disjoint s t → m (s ∪ t) = m s + m t) ∧ ∀ (g : G) (s : Set G), m (g • s) = m s

/-- The closed ball of radius `k` about `1` in the Cayley graph of `(G, S)`. -/
def ball {G : Type*} [Group G] [DecidableEq G] (S : Finset G) (k : ℕ) : Finset G :=
  (insert 1 S) ^ k

/-- A Følner sequence of finite sets. -/
def IsFolner {G : Type*} [Group G] [DecidableEq G] (F : ℕ → Finset G) : Prop :=
  (∀ n, (F n).Nonempty) ∧
    ∀ g : G, Tendsto (fun n => ((symmDiff (g • F n) (F n)).card : ℝ) / (F n).card) atTop (𝓝 0)

theorem main :
    ∀ (G : Type) [Group G] [DecidableEq G] (S : Finset G),
      S⁻¹ = S → Subgroup.closure (S : Set G) = ⊤ → IsAmenable G →
      (∃ c : ℝ, 1 < c ∧ ∀ k : ℕ, c ^ k ≤ ((ball S k).card : ℝ)) →
      (¬ ∃ L : ℝ, Tendsto (fun k => ((ball S (k + 1)).card : ℝ) / (ball S k).card) atTop (𝓝 L)) →
      ∀ φ : ℕ → ℕ, StrictMono φ → ¬ IsFolner (fun n => ball S (φ n)) := by
  sorry

end OMA.S_mo_43964
