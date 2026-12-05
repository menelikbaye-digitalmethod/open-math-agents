import Mathlib

/-!
# The two bouncing Dyck path conjectures of MathOverflow 372054

Source: https://mathoverflow.net/questions/372054
Path convention and data: https://www.findstat.org/StatisticsDatabase/St001594/
Interval model: https://arxiv.org/abs/1811.05846, Section 2.
Credit: René Marczinzik (question), @i-qedaudit (formalization).

The two explicit enumerative predictions in the question concern linear Nakayama
algebras with n simples. A bouncing path of semilength n-1 is a composition of
n-1. Each of the n-2 gaps is either cut or left uncut. In the FindStat word
convention, the first part is at the sink end of the right-module quiver.

In the interval model a part of b edges runs from vertex s to s+b. A projective
starting at s+d ends at s+b and has injective envelope [s,s+b]. The envelope
has dimension b+1, and its quotient by the projective has dimension d. By
exactness this is the alternating dimension of the rest of the coresolution.
An offset d=0 cannot satisfy the UC inequality. For a positive offset the
simple at s+d has injective dimension one precisely when d≥2 or the block
starts at the source. Indeed the cokernel of that simple in its injective
envelope is nonzero injective precisely when the two consecutive injectives
have the same initial vertex. At a shared endpoint the projective belongs to
the next block, so d=b is included only at the sink.

The target states both proposed sequences using their Fibonacci formulas,
OEIS A027934(n-2) and A027973(n-4), respectively. Adding the Fibonacci terms
to the counts avoids truncated natural subtraction.
-/

namespace OMA.S_mo_372054

/-- Block sizes minus one, starting at the sink. Even the empty cut word has one block. -/
def blocks : List Bool → ℕ × List ℕ
  | [] => (0, [])
  | true :: w => (0, (blocks w).1 :: (blocks w).2)
  | false :: w => ((blocks w).1 + 1, (blocks w).2)

/-- A projective at offset d satisfying the injective-dimension and dimension tests. -/
def blockWitness (b : ℕ) (sink source : Bool) : Prop :=
  ∃ d : ℕ, 0 < d ∧ (d < b ∨ (sink = true ∧ d = b)) ∧
    (2 ≤ d ∨ source = true) ∧ b + 1 ≤ 2 * d

/-- Test the blocks in path order. Only the last block starts at the source. -/
def hasWitness : Bool → List ℕ → Prop
  | _, [] => False
  | sink, h :: t => blockWitness (h + 1) sink t.isEmpty ∨ hasWitness false t

def rightUC (w : List Bool) : Prop :=
  hasWitness true ((blocks w).1 :: (blocks w).2)

/-- Duality reverses the order of the parts. -/
def bothUC (w : List Bool) : Prop := rightUC w ∧ rightUC w.reverse

/-- Sum over every word with exactly n binary cuts, counting each once. -/
def wordSum : ℕ → (List Bool → ℕ) → ℕ
  | 0, f => f []
  | n + 1, f => wordSum n (fun w => f (true :: w)) + wordSum n (fun w => f (false :: w))

noncomputable def indicator (p : Prop) : ℕ := by
  classical
  exact if p then 1 else 0

theorem main :
    (∀ n : ℕ, 3 ≤ n →
      wordSum (n - 2) (fun w => indicator (rightUC w)) + Nat.fib (n - 1) = 2 ^ (n - 2)) ∧
    (∀ n : ℕ, 4 ≤ n →
      wordSum (n - 2) (fun w => indicator (bothUC w)) +
        Nat.fib (n - 3) + Nat.fib (n - 1) = 2 ^ (n - 2)) := by
  sorry

end OMA.S_mo_372054
