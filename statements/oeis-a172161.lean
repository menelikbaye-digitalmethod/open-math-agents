import Mathlib

/-! Warren D. Smith's greedy sequence starts at 0,1. The list p k stores
the prefix after k further choices, in reverse order. Each occurrence of
an element is either unused or put in exactly one of three disjoint bins.
A common positive sum is equivalent to three nonempty disjoint subsets of
equal sum, since the set contains just one zero. -/
namespace OMA.S_oeis_a172161
open Filter
open scoped Topology

inductive Bins : List ℕ → ℕ → ℕ → ℕ → Prop
  | nil : Bins [] 0 0 0
  | skip {l a b c} (x : ℕ) : Bins l a b c → Bins (x::l) a b c
  | left {l a b c} (x : ℕ) : Bins l a b c → Bins (x::l) (x+a) b c
  | middle {l a b c} (x : ℕ) : Bins l a b c → Bins (x::l) a (x+b) c
  | right {l a b c} (x : ℕ) : Bins l a b c → Bins (x::l) a b (x+c)

def good (l : List ℕ) : Prop := ∀ s : ℕ, 0<s → ¬ Bins l s s s
def admissible (l : List ℕ) (x : ℕ) : Prop := x∉l ∧ good (x::l)
noncomputable def pick (l : List ℕ) : ℕ := sInf {x | admissible l x}
noncomputable def p : ℕ → List ℕ
  | 0 => [1,0]
  | n+1 => pick (p n)::p n
noncomputable def a : ℕ → ℕ
  | 0 | 1 => 0
  | 2 => 1
  | n+3 => pick (p n)

/-- Partial sums of McRae's A120134, whose first term is 4. -/
def mcSum : ℕ → ℕ
  | 0 => 0
  | n+1 => mcSum n + (4+mcSum n/2)

def Statement : Prop :=
  (∀ k, IsLeast {x | admissible (p k) x} (pick (p k))) ∧
  (∀ k ≥ 2, a (k+3) = (p k).sum/2+1) ∧
  (∀ n, a (n+5)=4+mcSum n/2) ∧
  ∃ K : ℝ, 0 < K ∧ Tendsto (fun n : ℕ => (a n:ℝ)/(3/2:ℝ)^n) atTop (𝓝 K)

theorem main : Statement := by sorry
end OMA.S_oeis_a172161
