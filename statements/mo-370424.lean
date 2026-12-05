import Mathlib

/-!
# Periods of Coxeter transformation associated to root posets

Source: https://mathoverflow.net/questions/370424
Credit: @zarnab222-dev

For the root poset P of a simple Lie algebra, L = L(P) is the distributive lattice of order
ideals of P and the Coxeter matrix of L is -C^(-1) C^T, where c_(I,J) = 1 if I <= J and 0
otherwise. The source states: For A_n it is 2n+4 for n = 2,3,4,5,6 but for A_1 it is 3, and
For B_2 it is 10, and For G_2 it is 14 (the period being the smallest t >= 1 with Co_L^t = id). This states the cases
A_1 (period 3), A_2 (period 8), B_2 (period 10) and G_2 (period 14). The positive roots of A_n
are e_i - e_j (0 <= i < j <= n), encoded by the pair (i, j), with root order given by interval
containment; the positive roots of B_2 are a1, a2, a1+a2, a1+2a2 (indices 0, 1, 2, 3) with
a1, a2 < a1+a2 < a1+2a2; the positive roots of G_2 are a, b, a+b, 2a+b, 3a+b, 3a+2b
(indices 0 to 5) with a, b < a+b < 2a+b < 3a+b < 3a+2b. Order ideals are lower sets, ordered by inclusion; matrices are
integer matrices and the inverse is Mathlib's matrix inverse.
-/

namespace OMA.S_mo_370424

/-- Order ideals (lower sets) of a finite poset given by its order relation `le`. -/
def IsIdeal {α : Type} [Fintype α] (le : α → α → Bool) (I : Finset α) : Prop :=
  ∀ x ∈ I, ∀ y : α, le y x = true → y ∈ I

instance {α : Type} [Fintype α] [DecidableEq α] (le : α → α → Bool) (I : Finset α) :
    Decidable (IsIdeal le I) := by
  unfold IsIdeal
  infer_instance

/-- The lattice L(P) of order ideals. -/
abbrev Ideals {α : Type} [Fintype α] [DecidableEq α] (le : α → α → Bool) : Type :=
  {I : Finset α // IsIdeal le I}

/-- The matrix C of L(P): c_(I,J) = 1 if I <= J, else 0. -/
def C {α : Type} [Fintype α] [DecidableEq α] (le : α → α → Bool) :
    Matrix (Ideals le) (Ideals le) ℤ :=
  fun I J => if I.val ⊆ J.val then 1 else 0

/-- The Coxeter matrix -C^(-1) C^T of L(P). -/
noncomputable def Cox {α : Type} [Fintype α] [DecidableEq α] (le : α → α → Bool) :
    Matrix (Ideals le) (Ideals le) ℤ :=
  -(C le)⁻¹ * (C le).transpose

/-- t is the period of M: M^t = 1 and M^s is not 1 for 0 < s < t. -/
def IsPeriod {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) (t : ℕ) : Prop :=
  0 < t ∧ M ^ t = 1 ∧ ∀ s : ℕ, 0 < s → s < t → M ^ s ≠ 1

/-- Positive roots of A_n: e_i - e_j with i < j, encoded by (i, j). -/
abbrev RootA (n : ℕ) : Type := {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2}

/-- Root order of A_n: e_i - e_j <= e_k - e_l iff k <= i and j <= l. -/
def leA (n : ℕ) (a b : RootA n) : Bool := decide (b.val.1 ≤ a.val.1 ∧ a.val.2 ≤ b.val.2)

/-- Root order of B_2 on a1, a2, a1+a2, a1+2a2 (indices 0, 1, 2, 3). -/
def leB2 (i j : Fin 4) : Bool := decide (i = j ∨ (i.val < 2 ∧ 2 ≤ j.val) ∨ (i.val = 2 ∧ j.val = 3))

/-- Root order of G_2 on a, b, a+b, 2a+b, 3a+b, 3a+2b (indices 0 to 5). -/
def leG2 (i j : Fin 6) : Bool := decide (i = j ∨ (i.val < 2 ∧ 2 ≤ j.val) ∨ (2 ≤ i.val ∧ i < j))

theorem main : IsPeriod (Cox (leA 1)) 3 ∧ IsPeriod (Cox (leA 2)) 8 ∧
    IsPeriod (Cox leB2) 10 ∧ IsPeriod (Cox leG2) 14 := by
  sorry

end OMA.S_mo_370424
