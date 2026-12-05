import Mathlib

/-!
# An analytic game and Ramsey's theorem

Source: https://mathoverflow.net/questions/336896
Credit: @BlackCatAndWhiteRabbit

The final description of the games gives Player S the positive payoff in both games.
We use that convention for the implication in the question.
-/

namespace OMA.S_mo_336896

/-- An infinite subsequence of the positive integers is represented by its range. -/
abbrev InfiniteSubsequence := {s : Set ℕ+ // s.Infinite}

/-- The two choices Player I makes on a turn. The point belongs to the subsequence
offered by Player S. -/
structure Reply where
  subsequence : InfiniteSubsequence
  point : ℕ+

abbrev SubsequenceStrategy := (n : ℕ) → (Fin n → Reply) → InfiniteSubsequence

/-- The allowed finite pairs, indexed by their common length. -/
abbrev AllowedPairs := (n : ℕ) → (Fin n → ℕ+) → (Fin n → ℕ+) → Prop

def LegalReply (offered : InfiniteSubsequence) (reply : Reply) : Prop :=
  reply.subsequence.val ⊆ offered.val ∧ reply.point ∈ offered.val

/-- After every legal finite history, Player S must select a subsequence of the
last reply's subsequence, with all its elements above that reply's point. -/
def LegalStrategy (choose : SubsequenceStrategy) : Prop :=
  ∀ (n : ℕ) (history : Fin (n + 1) → Reply),
    (∀ i : Fin (n + 1),
      LegalReply (choose i.val fun j => history (Fin.castLE (Nat.le_of_lt i.isLt) j))
        (history i)) →
    let last := history (Fin.last n)
    let offered := (choose (n + 1) history).val
    offered ⊆ last.subsequence.val ∧ ∀ k ∈ offered, last.point < k

def LegalPlay (choose : SubsequenceStrategy) (replies : ℕ → Reply) : Prop :=
  ∀ n, LegalReply (choose n fun j => replies j.val) (replies n)

def Payoff (T : AllowedPairs) (replies : ℕ → Reply) (m : ℕ → ℕ+) : Prop :=
  StrictMono m ∧
    ∀ n > 0, T n (fun j => (replies j.val).point) (fun j => m j.val)

/-- Player S may choose the entire second sequence after the play. -/
def WinsFirstGame (T : AllowedPairs) : Prop :=
  ∃ choose : SubsequenceStrategy, LegalStrategy choose ∧
    ∀ replies, LegalPlay choose replies → ∃ m, Payoff T replies m

/-- Player S chooses the next entry of the second sequence after the current reply. -/
def WinsSecondGame (T : AllowedPairs) : Prop :=
  ∃ (choose : SubsequenceStrategy) (chooseM : (n : ℕ) → (Fin (n + 1) → Reply) → ℕ+),
    LegalStrategy choose ∧ ∀ replies, LegalPlay choose replies →
      Payoff T replies (fun n => chooseM n fun j => replies j.val)

theorem main :
    ∀ (T : AllowedPairs)
      (_inP : ∀ n l m, T n l m → 0 < n ∧ StrictMono l ∧ StrictMono m)
      (_upward : ∀ n l m k, T n l m → StrictMono k → (∀ i, m i ≤ k i) → T n l k)
      (_hereditary : ∀ {t s : ℕ} (l m : Fin t → ℕ+) (r : Fin s ↪o Fin t),
        0 < s → T t l m → T s (l ∘ r) (m ∘ r)),
    WinsFirstGame T → WinsSecondGame T := by
  sorry

end OMA.S_mo_336896
