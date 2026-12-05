import Mathlib.Init

/-! OEIS A345716, https://oeis.org/A345716 (Connor Mason Weisburg and contributors).
Credit: @my-other-github-account. Offset 1: write the positive even side as 2k.
Reflecting two axes of the source board gives x+y+z<n. A rook covers its own cell.
For even n, the Fort–Hedlund formula for C(n+1,3,2) is the natural quotient
(n*(n+1)+5)/6. When n is 0 or 2 modulo 6, no rounding is necessary.
We express the conjectured minimum by attainment and comparison with legal placements. -/
namespace OMA.S_oeis_a345716
abbrev Cell := Nat × Nat × Nat
def onBoard (n : Nat) (p : Cell) : Prop := p.1+p.2.1+p.2.2<n
def sameLine (p q : Cell) : Prop :=
  (p.1=q.1 ∧ p.2.1=q.2.1) ∨ (p.1=q.1 ∧ p.2.2=q.2.2) ∨ (p.2.1=q.2.1 ∧ p.2.2=q.2.2)
def placement (n : Nat) (s : List Cell) : Prop :=
  (∀ p ∈ s, onBoard n p) ∧ s.Pairwise (fun p q => ¬ sameLine p q) ∧
  ∀ p, onBoard n p → ∃ q ∈ s, sameLine q p

theorem main : ∀ k : Nat, 0 < k → ∃ s : List Cell,
    placement (2*k) s ∧ s.length = ((2*k)*(2*k+1)+5)/6 ∧
    ∀ t : List Cell, placement (2*k) t → s.length ≤ t.length := by sorry
end OMA.S_oeis_a345716
