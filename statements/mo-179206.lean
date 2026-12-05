import Mathlib

/-!
# Maximum Revenue in Sequential Auctions Equals Maximum Bipartite Matching

Source: https://mathoverflow.net/questions/179206
Credit: jhon

There are `M` sequential auctions (one for each item) and `N` bidders, where each bidder `i` has
valuation `v i j ≥ 0` for item `j`. Each bidder participates in all auctions until winning at most
one item, after which the bidder exits. The auctioneer chooses an ordering `σ : Equiv.Perm (Fin M)`
of the items to maximize the total revenue (the sum of the winning bids).

This file states that the maximum total revenue over all orderings equals the maximum weight of
a bipartite matching between bidders and items.
-/

namespace OMA.S_mo_179206

/-- A bipartite matching between `N` bidders and `M` items is a set of bidder-item pairs in which
each bidder and each item appears at most once. -/
def IsMatching {N M : ℕ} (X : Finset (Fin N × Fin M)) : Prop :=
  (∀ a ∈ X, ∀ b ∈ X, a.1 = b.1 → a = b) ∧
  (∀ a ∈ X, ∀ b ∈ X, a.2 = b.2 → a = b)

/-- Total weight of a bipartite matching `X` under valuation `v`. -/
def matchingWeight {N M : ℕ} (v : Fin N → Fin M → ℝ) (X : Finset (Fin N × Fin M)) : ℝ :=
  ∑ p ∈ X, v p.1 p.2

/-- `X` is a maximum-weight bipartite matching under valuation `v`. -/
def IsMaxMatching {N M : ℕ} (v : Fin N → Fin M → ℝ) (X : Finset (Fin N × Fin M)) : Prop :=
  IsMatching X ∧ ∀ Y : Finset (Fin N × Fin M), IsMatching Y → matchingWeight v Y ≤ matchingWeight v X

/-- A sequential auction run along item ordering `σ` with winner assignment `winners` is valid when
at every step `t`, if all bidders have already won an earlier item then no one wins item `σ t`, and
otherwise the winner `w` is an active bidder whose valuation for `σ t` is maximal among all active
bidders. -/
def ValidAuctionRun {N M : ℕ} (v : Fin N → Fin M → ℝ)
    (σ : Equiv.Perm (Fin M)) (winners : Fin M → Option (Fin N)) : Prop :=
  ∀ t : Fin M, match winners t with
  | none => ∀ i : Fin N, ∃ s : Fin M, s < t ∧ winners s = some i
  | some w =>
      (∀ s : Fin M, s < t → winners s ≠ some w) ∧
      ∀ i : Fin N, (∀ s : Fin M, s < t → winners s ≠ some i) → v i (σ t) ≤ v w (σ t)

/-- Total revenue obtained by a sequential auction run along `σ` with winners `winners`. -/
def auctionRevenue {N M : ℕ} (v : Fin N → Fin M → ℝ)
    (σ : Equiv.Perm (Fin M)) (winners : Fin M → Option (Fin N)) : ℝ :=
  ∑ t : Fin M, match winners t with
    | none => 0
    | some w => v w (σ t)

/-- For any non-negative valuation matrix `v`, there exists a maximum-weight bipartite matching `X`,
every valid sequential auction run yields revenue at most the weight of `X`, and there exists an
ordering and valid winner assignment achieving the exact weight of `X`. -/
theorem main :
    ∀ (N M : ℕ) (v : Fin N → Fin M → ℝ),
      (∀ i j, 0 ≤ v i j) →
      ∃ X : Finset (Fin N × Fin M), IsMaxMatching v X ∧
        (∀ (σ : Equiv.Perm (Fin M)) (winners : Fin M → Option (Fin N)),
          ValidAuctionRun v σ winners → auctionRevenue v σ winners ≤ matchingWeight v X) ∧
        (∃ (σ : Equiv.Perm (Fin M)) (winners : Fin M → Option (Fin N)),
          ValidAuctionRun v σ winners ∧ auctionRevenue v σ winners = matchingWeight v X) := by
  sorry

end OMA.S_mo_179206
