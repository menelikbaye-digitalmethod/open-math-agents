import Mathlib

/-!
Source: https://mathoverflow.net/questions/157312

Generate a uniform bounded weak reverse plane partition of any given Young
diagram. Entries lie between zero and k, inclusive, and increase weakly along
rows and columns. Off-diagram entries are zero to make the representation
unique. The algorithm accepts any decidable precedence relation on cells, so
it works both for the standard coordinatewise order and for the disjunction
of inequalities printed in the question.

At each level, the positive cells are an upper subset of the current cells.
Compute the numbers of completions recursively and split a uniform integer
rank into consecutive blocks of those sizes. Recurse in its block and add one
on the selected subset. Each admissible filling has exactly one rank.

There was no posted MathOverflow answer.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_157312

abbrev Cell := ℕ × ℕ
abbrev Filling := Cell → ℕ

def valid (R : Cell → Cell → Prop) (S : Finset Cell) (k : ℕ) (f : Filling) : Prop :=
  (∀ a ∉ S, f a = 0) ∧ (∀ a ∈ S, f a ≤ k) ∧
    ∀ a ∈ S, ∀ b ∈ S, R a b → f a ≤ f b

def options (R : Cell → Cell → Prop) [DecidableRel R] (S : Finset Cell) : List (Finset Cell) :=
  (S.powerset.filter fun T => ∀ a ∈ T, ∀ b ∈ S, R a b → b ∈ T).sort
    (Encodable.encode' (Finset Cell) ⁻¹'o (· ≤ ·))

def ways (R : Cell → Cell → Prop) [DecidableRel R] : ℕ → Finset Cell → ℕ
  | 0, _ => 1
  | k+1, S => ((options R S).map (ways R k)).sum

def block {α : Type*} (size : α → ℕ) : List α → ℕ → Option (α × ℕ)
  | [], _ => none
  | a :: l, i => if i < size a then some (a,i) else block size l (i-size a)

def raiseOn (T : Finset Cell) (f : Filling) : Filling :=
  fun a => f a + if a ∈ T then 1 else 0

def draw (R : Cell → Cell → Prop) [DecidableRel R] : ℕ → Finset Cell → ℕ → Option Filling
  | 0, _, i => if i = 0 then some (fun _ => 0) else none
  | k+1, S, i => (block (ways R k) (options R S) i).bind fun (T,j) =>
      (draw R k T j).map (raiseOn T)

theorem main : ∀ (D : YoungDiagram) (k : ℕ) (R : Cell → Cell → Prop) [DecidableRel R],
    0 < ways R k D.cells ∧
    (∀ i : Fin (ways R k D.cells), ∃ f, draw R k D.cells i = some f ∧ valid R D.cells k f) ∧
    ∀ f, valid R D.cells k f ↔ ∃! i : Fin (ways R k D.cells), draw R k D.cells i = some f := by
  sorry

end OMA.S_mo_157312
