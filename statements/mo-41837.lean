import Mathlib

/-!
# Opening bids in the permutation auction game

https://mathoverflow.net/questions/41837

The prizes are a permutation of the integers from 1 through n. Both players
start with the same integer budget. Each auction opens with an affordable bid,
possibly zero, and the other player may pass or make a strictly higher
affordable bid. The winner pays their bid, receives the prize as points, and
opens the next auction. The conjecture restricts winning opening bids to the
first prize or one less.
-/

namespace OMA.S_mo_41837

-- Each settlement predicate says whether the first player can force a strict
-- win after the indicated player buys the current prize at the given bid.
def resolveBid (settleFirst settleSecond : ℕ → Bool) (firstBudget secondBudget : ℕ) :
    ℕ → Bool → ℕ → Bool
  | 0, firstLeads, bid => if firstLeads then settleFirst bid else settleSecond bid
  | fuel + 1, true, bid =>
      settleFirst bid &&
        (List.range' (bid + 1) (secondBudget - bid)).all
          (resolveBid settleFirst settleSecond firstBudget secondBudget fuel false)
  | fuel + 1, false, bid =>
      settleSecond bid ||
        (List.range' (bid + 1) (firstBudget - bid)).any
          (resolveBid settleFirst settleSecond firstBudget secondBudget fuel true)

def canForceWin : List ℕ → ℕ → ℕ → ℤ → Bool → Bool
  | [], _, _, scoreDifference, _ => decide (0 < scoreDifference)
  | prize :: rest, firstBudget, secondBudget, scoreDifference, firstOpens =>
      let settleFirst bid :=
        canForceWin rest (firstBudget - bid) secondBudget (scoreDifference + prize) true
      let settleSecond bid :=
        canForceWin rest firstBudget (secondBudget - bid) (scoreDifference - prize) false
      let result firstLeads bid :=
        resolveBid settleFirst settleSecond firstBudget secondBudget
          (max firstBudget secondBudget - bid) firstLeads bid
      if firstOpens then
        (List.range (firstBudget + 1)).any (result true)
      else
        (List.range (secondBudget + 1)).all (result false)

def winningOpeningBid (firstPrize : ℕ) (rest : List ℕ) (budget bid : ℕ) : Bool :=
  resolveBid
    (fun price => canForceWin rest (budget - price) budget firstPrize true)
    (fun price => canForceWin rest budget (budget - price) (-(firstPrize : ℤ)) false)
    budget budget (budget - bid) true bid

theorem main : ∀ (n budget p : ℕ) (rest : List ℕ) (bid : ℕ),
    (p :: rest).Perm (List.range' 1 n) →
    bid ≤ budget → winningOpeningBid p rest budget bid = true →
    bid = p ∨ bid = p - 1 := by
  sorry

end OMA.S_mo_41837
