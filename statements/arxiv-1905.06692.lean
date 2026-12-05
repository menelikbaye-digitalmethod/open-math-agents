import Mathlib

/-!
# Log-concavity of the antichain generating polynomial of a Peck poset

Source: Jian Ding and Chao-Ping Dong, Antichain generating polynomials of posets,
arXiv:1905.06692, Conjecture C. Credit: @mjkang-estrella

Conjecture C of the source: let `Q` be a connected finite Peck poset. Then the polynomial
`N_Q(x)` is log-concave (hence unimodal).

Definitions of the source (Section 1), in the order used below.

* A finite poset `Q` is graded if every maximal chain of `Q` has the same length
  (Stanley, Enumerative Combinatorics 1, p. 244). Then there is a unique rank function
  `r : Q → ℤ_{>0}` such that all minimal elements have rank `1` and `r(x) = r(y) + 1` if `x`
  covers `y`. `Q_i` is the set of elements of rank `i` (a rank level) and `d` is the maximum
  of `r`.
* `Q` is rank symmetric if `|Q_i| = |Q_{d+1-i}|` for `1 ≤ i ≤ d/2`, and rank unimodal if
  `|Q_1| ≤ ⋯ ≤ |Q_k| ≥ |Q_{k+1}| ≥ ⋯ ≥ |Q_d|` for some `1 ≤ k ≤ d`.
* `Q` is strongly Sperner if for every `k ≥ 1` no union of `k` antichains contains more
  elements than the union of the `k` largest rank levels of `Q` does. `Q` is Peck if it is
  strongly Sperner, rank symmetric and rank unimodal.
* `N_Q(x) = ∑_A x^{|A|}`, the sum over all antichains `A` of `Q` (subsets of mutually
  incomparable elements; the empty set and the singletons are antichains).
* A polynomial `f(x) = ∑_{i=0}^{n} a_i x^i` of degree `n` with positive coefficients is
  log-concave if `a_i^2 ≥ a_{i-1} a_{i+1}` for `1 ≤ i ≤ n - 1`.

Encoding choices.

* `IsGraded` is the literal condition on maximal chains (`IsMaxChain`, length = number of
  elements, which differs from Stanley's length by the constant `1`).
* `IsRankFunction r` says minimal elements have rank `1` and rank goes up by `1` along a cover
  (`y ⋖ x`). On a finite poset such an `r` is unique when it exists, so `IsPeck` asks for the
  existence of a rank function with the three properties.
* `IsConnectedPoset`: the poset is nonempty and any two elements are joined by a finite
  sequence of pairwise comparable elements (the comparability graph is connected).
* `topRank r` is `d`, `levelCard r i` is `|Q_i|`. Rank symmetry is stated for `1 ≤ i` and
  `2 * i ≤ d`, exactly the range `1 ≤ i ≤ d/2` of the source.
* Strongly Sperner: a union of `k` antichains is `⋃_j A j` for a family `A : Fin k → Finset Q`
  of antichains (repetitions and empty members allowed, which does not change the notion).
  The union of the `k` largest rank levels has `max_S ∑_{i ∈ S} |Q_i|` elements, the maximum
  over sets `S` of `k` ranks; when `k` exceeds the number of rank levels this is all of `Q`.
  Both cases are covered by asking for a set `S` of at most `k` ranks with
  `|⋃_j A j| ≤ ∑_{i ∈ S} |Q_i|` (adding ranks to `S` never decreases the sum).
* `antichainPoly Q` is `N_Q(x)` as a polynomial with natural number coefficients; its degree
  is the largest size of an antichain and all its coefficients up to the degree are positive.
  `LogConcave f` is the source's condition with `n = f.natDegree`.
-/

namespace OMA.S_arxiv_1905_06692

/-- `Q` is graded: every maximal chain has the same number of elements. -/
def IsGraded (Q : Type) [PartialOrder Q] : Prop :=
  ∀ c₁ c₂ : Set Q, IsMaxChain (· ≤ ·) c₁ → IsMaxChain (· ≤ ·) c₂ → c₁.ncard = c₂.ncard

/-- `r` is the rank function of the source: minimal elements have rank `1`, and
`r x = r y + 1` whenever `x` covers `y`. -/
def IsRankFunction {Q : Type} [PartialOrder Q] (r : Q → ℕ) : Prop :=
  (∀ x : Q, IsMin x → r x = 1) ∧ ∀ x y : Q, y ⋖ x → r x = r y + 1

/-- `Q` is connected: nonempty, and any two elements are joined by a finite sequence in which
consecutive elements are comparable. -/
def IsConnectedPoset (Q : Type) [PartialOrder Q] : Prop :=
  Nonempty Q ∧ ∀ x y : Q, Relation.ReflTransGen (fun a b : Q => a ≤ b ∨ b ≤ a) x y

/-- `|Q_i|`: the number of elements of rank `i`. -/
def levelCard {Q : Type} [Fintype Q] (r : Q → ℕ) (i : ℕ) : ℕ :=
  (Finset.univ.filter fun x : Q => r x = i).card

/-- `d`: the maximum of the rank function. -/
def topRank {Q : Type} [Fintype Q] (r : Q → ℕ) : ℕ :=
  Finset.univ.sup r

/-- Rank symmetric: `|Q_i| = |Q_{d+1-i}|` for `1 ≤ i ≤ d/2`. -/
def RankSymmetric {Q : Type} [Fintype Q] (r : Q → ℕ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → 2 * i ≤ topRank r → levelCard r i = levelCard r (topRank r + 1 - i)

/-- Rank unimodal: `|Q_1| ≤ ⋯ ≤ |Q_k| ≥ ⋯ ≥ |Q_d|` for some `1 ≤ k ≤ d`. -/
def RankUnimodal {Q : Type} [Fintype Q] (r : Q → ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ topRank r ∧
    (∀ i : ℕ, 1 ≤ i → i < k → levelCard r i ≤ levelCard r (i + 1)) ∧
    (∀ i : ℕ, k ≤ i → i < topRank r → levelCard r (i + 1) ≤ levelCard r i)

open Classical in
/-- Strongly Sperner: for every `k ≥ 1`, no union of `k` antichains has more elements than
the union of the `k` largest rank levels (all rank levels if there are fewer than `k`). -/
def StronglySperner {Q : Type} [PartialOrder Q] [Fintype Q] (r : Q → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ A : Fin k → Finset Q, (∀ j, IsAntichain (· ≤ ·) (A j : Set Q)) →
    ∃ S : Finset ℕ, S.card ≤ k ∧ (Finset.univ.biUnion A).card ≤ ∑ i ∈ S, levelCard r i

/-- `Q` is Peck: its rank function is rank symmetric, rank unimodal and strongly Sperner. -/
def IsPeck (Q : Type) [PartialOrder Q] [Fintype Q] : Prop :=
  ∃ r : Q → ℕ, IsRankFunction r ∧ RankSymmetric r ∧ RankUnimodal r ∧ StronglySperner r

open Classical in
/-- The antichain generating polynomial `N_Q(x) = ∑_A x^{|A|}` over all antichains `A`. -/
noncomputable def antichainPoly (Q : Type) [PartialOrder Q] [Fintype Q] : Polynomial ℕ :=
  ∑ A ∈ (Finset.univ : Finset (Finset Q)).filter
      (fun A : Finset Q => IsAntichain (· ≤ ·) (A : Set Q)), Polynomial.X ^ A.card

/-- Log-concavity of `f = ∑_{i=0}^{n} a_i x^i`: `a_i^2 ≥ a_{i-1} a_{i+1}` for
`1 ≤ i ≤ n - 1`, where `n` is the degree. -/
def LogConcave (f : Polynomial ℕ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i + 1 ≤ f.natDegree → f.coeff (i - 1) * f.coeff (i + 1) ≤ f.coeff i ^ 2

/-- Conjecture C of Ding and Dong: the antichain generating polynomial of every connected
finite Peck poset is log-concave. -/
theorem main : ∀ (Q : Type) [PartialOrder Q] [Fintype Q],
    IsConnectedPoset Q → IsGraded Q → IsPeck Q → LogConcave (antichainPoly Q) := by
  sorry

end OMA.S_arxiv_1905_06692
