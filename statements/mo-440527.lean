import Mathlib

/-!
# Orders of simple groups that are products of orders of other simple groups

Source: https://mathoverflow.net/questions/440527
Credit: @petepp2

Is it true that the order of a nonabelian finite simple group `G` can be written as the product of
the orders of two or more other nonabelian finite simple groups if and only if `G` is an
alternating group of degree greater than `8`, or one of the `8` sporadic groups `J₂`, `Suz`,
`Fi₂₂`, `Th`, `Fi₂₃`, `Co₁`, `B`, `M`? (E.g. `|A₉| = |A₆| · |PSL(2,8)|`.)

We state the positive answer. Since Mathlib has no sporadic groups, the eight sporadic groups are
identified by their orders (`604800`, …), which are not orders of any other nonabelian finite
simple group. A product of two or more orders of nonabelian simple groups is automatically a product
of orders of groups other than `G`.
-/

namespace OMA.S_mo_440527

/-- Orders of nonabelian finite simple groups. -/
def simpleOrders : Set ℕ :=
  {m | ∃ (H : Type) (_ : Group H) (_ : Finite H), IsSimpleGroup H ∧ (∃ a b : H, a * b ≠ b * a) ∧
    Nat.card H = m}

/-- `m` is a product of two or more orders of nonabelian finite simple groups. -/
def IsProductOfSimpleOrders (m : ℕ) : Prop :=
  ∃ l : List ℕ, 2 ≤ l.length ∧ (∀ k ∈ l, k ∈ simpleOrders) ∧ l.prod = m

/-- The orders of `J₂`, `Suz`, `Fi₂₂`, `Th`, `Fi₂₃`, `Co₁`, `B`, `M`. -/
def sporadicOrders : Set ℕ :=
  {604800, 448345497600, 64561751654400, 90745943887872000, 4089470473293004800,
    4157776806543360000, 4154781481226426191177580544000000,
    808017424794512875886459904961710757005754368000000000}

/-- MathOverflow 440527. -/
theorem main : ∀ (G : Type) [Group G] [Finite G], IsSimpleGroup G → (∃ a b : G, a * b ≠ b * a) →
    (IsProductOfSimpleOrders (Nat.card G) ↔
      (∃ n : ℕ, 9 ≤ n ∧ Nonempty (G ≃* alternatingGroup (Fin n))) ∨ Nat.card G ∈ sporadicOrders) := by
  sorry

end OMA.S_mo_440527
