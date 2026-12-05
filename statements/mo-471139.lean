import Mathlib

/-!
# Kurkov’s block recursion for shifted excedance-set counts

Source: https://mathoverflow.net/questions/471139
Credit: Mikhail Kurkov (question), @NOELOO6 (formalization).

This states the updated version of the question, which replaces the old unspecified
coefficients by a recurrence for W. For a nonterminal word the parameters s and g are
its positive leading one-run and following zero-run lengths, and t consists of the
remaining bits. Its index is t+(2^s-1)*2^(size t+g). The terminal all-ones values
are a(2^m*(2^s-1)+q). Substituting the proposed values a(2^m*u+q) into the recursive
step gives exactly the equality below. Every argument on the right is smaller.
The source states no restriction on q relative to m. Its numerical example uses
q<2^m. The version with that additional suffix hypothesis is treated in the proof file.
-/

namespace OMA.S_mo_471139
open Finset

/-- Exact excedance-set definition of OEIS A329369. -/
def countExcedance (n : ℕ) : ℕ :=
  let m := Nat.size n + 1
  (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
    (Finset.univ.filter fun z : Fin m => z < σ z).image (fun z => z.val+1) =
      ((Finset.Ico 1 m).filter fun i => n.testBit (i-1)).image (fun i => m-i)).card

/-- W(n,k,m) from the updated question, with m written first and out-of-range k set to zero. -/
def weight : ℕ → ℕ → ℤ → ℤ
  | 0, _, _ => 0
  | m+1, 0, k => if k=0 then 1 else 0
  | m+1, n+1, k =>
    if 0≤k ∧ k≤n+1 then (k+m+1)*weight (m+1) n k +
      ((n:ℤ)+1-k)*weight (m+1) n (k-1) + weight m (n+1) k else 0
termination_by m n _ => m+n

def shifted (m q u : ℕ) : ℚ := countExcedance (2^m*u+q)

def block (s g t : ℕ) : ℕ := t+(2^s-1)*2^t.size*2^g

def coefficient (s k i : ℕ) : ℚ :=
  ((s-k).factorial:ℚ)*(weight (i+1) (s-i) ((k:ℤ)-i):ℚ)

def rowSum (s k t m q : ℕ) : ℚ :=
  ∑ i ∈ range (k+1), shifted m q (block i 0 t)*coefficient s k i

def proposal (s g t m q : ℕ) : ℚ :=
  ∑ i ∈ range (s+1), rowSum s (s-i) t m q / (i.factorial:ℚ) *
    ∑ j ∈ range (i+1), ((s-j+1:ℕ):ℚ)^g*(i.choose j:ℚ)*(-1:ℚ)^j

theorem main : ∀ (m q s g t : ℕ), 0<s → 0<g →
    shifted m q (block s g t) = proposal s g t m q := by
  sorry

end OMA.S_mo_471139
