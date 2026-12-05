import Mathlib
namespace OMA.S_oeis_a358035

/-- Distance of an integer index to the nearest of the two central indices -1,0. -/
def mag (z : ℤ) : ℤ := max z (-z-1)
/-- After translating both axes by one half, these are precisely the centers of
the squares in the Aztec diamond of order n. -/
abbrev V (n : ℕ) := {p : ℤ × ℤ // mag p.1 + mag p.2 < (n : ℤ)}
def taxi (u v : ℤ × ℤ) : ℤ := |u.1-v.1| + |u.2-v.2|
def graph (n : ℕ) : SimpleGraph (V n) where
  Adj a b := taxi a.val b.val = 1
  symm := ⟨by intro a b h; change |b.val.1-a.val.1|+|b.val.2-a.val.2|=1; rwa [abs_sub_comm b.val.1,abs_sub_comm b.val.2]⟩
  loopless := ⟨by intro a; simp [taxi]⟩

def Order {n : ℕ} (l : List (V n)) := l.Nodup ∧ ∀ v : V n, v∈l
noncomputable def lengthFrom {α : Type*} (d : α → α → ℕ) (v : α) : List α → ℕ
  | [] => 0
  | w::t => d v w + lengthFrom d w t
noncomputable def length {α : Type*} (d : α → α → ℕ) : List α → ℕ
  | [] => 0
  | v::t => lengthFrom d v t

def Statement : Prop :=
  (∀ (n : ℕ) (u v : V n), ((graph n).dist u v : ℤ)=taxi u.val v.val) ∧
  ∀ n : ℕ, 1≤n → IsGreatest
    {m : ℕ | ∃ l : List (V n), Order l ∧ length (graph n).dist l=m}
    ((8*n^3+12*n^2+4*n)/3-3)

theorem main : Statement := by sorry
end OMA.S_oeis_a358035
