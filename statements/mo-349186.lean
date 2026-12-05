import Mathlib

/-!
# Large computably unsimplifiable well-orderings

Source: https://mathoverflow.net/questions/349186 (Noah Schweber, 2019-12-26; CC BY-SA).
Credit: @Toolbloxindex

Is there any computable well-ordering $X$ such that there are $X$-unsimplifiable computable well-orderings of ordertype arbitrarily large below $\omega_1^{CK}$?
Here $A$ is $X$-unsimplifiable when no computable well-ordering of strictly smaller order type admits a computable winning Duplicator strategy against $A$ in the game with clock $X$.

Conventions: A presentation has a computable subset of the natural numbers as its domain
and a computable strict comparison on that domain, encoded by total Boolean functions.
The domains may be empty or finite. Mathlib's `Computable`, `IsWellOrder` and `Ordinal.type`
express computability, well-ordering and order type. The Church–Kleene ordinal is the
supremum of the order types of these presentations. Arbitrarily large below it means
strictly above each ordinal bound below it and still strictly below it.
Each round records Challenger's clock value, a Boolean selecting one of the two domains,
Challenger's element, and Duplicator's response on the opposite side. The Boolean tag
distinguishes the domains even when their natural-number codes overlap. Histories store
completed rounds with the newest first. The clock moves strictly below every previous
clock value. Duplicator's total computable response function takes the history and current
challenge, and must give a legal response at every reachable legal challenge. At a terminal
history the paired tuples must agree on all equalities and strict comparisons.

Not stated here: The suggested sufficient bound on the order type of $X$, the variant
allowing arbitrary Duplicator strategies, and the finite-order observations in the comments.
-/

namespace OMA.S_mo_349186

/-- Boolean membership and strict comparison data on natural-number codes. -/
structure OrderData where
  contains : ℕ → Bool
  precedes : ℕ × ℕ → Bool

/-- The elements of a presentation are exactly the codes accepted by its membership predicate. -/
def OrderData.Domain (A : OrderData) :=
  {n : ℕ // A.contains n = true}

/-- The strict comparison restricted to codes in the presentation's domain. -/
def OrderData.lt (A : OrderData) (a b : A.Domain) : Prop :=
  A.precedes (a.val, b.val) = true

/-- A computable presentation of a strict well-order, allowing finite and empty domains. -/
structure ComputableWellOrder where
  order : OrderData
  computableContains : Computable order.contains
  computablePrecedes : Computable order.precedes
  wellOrder : IsWellOrder order.Domain order.lt

/-- The ordinal order type of the presented well-order. -/
noncomputable def ComputableWellOrder.orderType (A : ComputableWellOrder) : Ordinal.{0} :=
  letI := A.wellOrder
  Ordinal.type A.order.lt

/-- The Church–Kleene ordinal, the supremum of all computably presented order types. -/
noncomputable def churchKleene : Ordinal.{0} :=
  ⨆ A : ComputableWellOrder, A.orderType

/-- A clock value, a side tag (true for the first order), and Challenger's element. -/
abbrev Challenge := ℕ × Bool × ℕ

/-- Completed rounds, newest first, with Duplicator's element after each challenge. -/
abbrev History := List (Challenge × ℕ)

/-- Challenger must choose a clock value below all earlier values and an element on the chosen side. -/
def legalChallenge (X A B : OrderData) (history : History) (move : Challenge) : Bool :=
  let (clock, inA, element) := move
  X.contains clock &&
    history.all (fun round => X.precedes (clock, round.1.1)) &&
    (if inA then A else B).contains element

/-- Duplicator must respond with an element on the opposite side. -/
def legalReply (A B : OrderData) (move : Challenge) (response : ℕ) : Bool :=
  (if move.2.1 then B else A).contains response

/-- The two elements of a round, ordered with the first presentation's element first. -/
def pairedElements (round : Challenge × ℕ) : ℕ × ℕ :=
  let ((_, inA, element), response) := round
  if inA then (element, response) else (response, element)

/-- The paired tuples agree on every atomic equality and strict comparison. -/
def agreesOnAtoms (A B : OrderData) (history : History) : Bool :=
  history.all fun first =>
    history.all fun second =>
      let (a₁, b₁) := pairedElements first
      let (a₂, b₂) := pairedElements second
      ((a₁ == a₂) == (b₁ == b₂)) &&
        (A.precedes (a₁, a₂) == B.precedes (b₁, b₂))

/-- Histories obtained by legal challenges and legal replies supplied by the strategy. -/
inductive Follows (X A B : OrderData) (strategy : History × Challenge → ℕ) : History → Prop
  | start : Follows X A B strategy []
  | next {history : History} {move : Challenge} :
      (Follows X A B strategy history →
        legalChallenge X A B history move = true →
        legalReply A B move (strategy (history, move)) = true →
        Follows X A B strategy ((move, strategy (history, move)) :: history))

/-- A computable Duplicator strategy that can answer every reachable legal challenge and wins
at every reachable history at which Challenger has no legal move. -/
def hasComputableWin (X A B : OrderData) : Prop :=
  ∃ strategy : History × Challenge → ℕ,
    Computable strategy ∧
      ∀ history : History,
        (Follows X A B strategy history →
          (∀ move : Challenge,
            (legalChallenge X A B history move = true →
              legalReply A B move (strategy (history, move)) = true)) ∧
          ((¬ ∃ move : Challenge, legalChallenge X A B history move = true) →
            agreesOnAtoms A B history = true))

/-- The order has no strictly smaller computable presentation against which Duplicator
has a computable winning strategy for the given clock. -/
def unsimplifiable (X A : ComputableWellOrder) : Prop :=
  ¬ ∃ B : ComputableWellOrder,
    B.orderType < A.orderType ∧ hasComputableWin X.order A.order B.order

theorem main :
    ∃ X : ComputableWellOrder, ∀ bound : Ordinal.{0},
      (bound < churchKleene →
        ∃ A : ComputableWellOrder,
          bound < A.orderType ∧ A.orderType < churchKleene ∧ unsimplifiable X A) := by
  sorry

end OMA.S_mo_349186
