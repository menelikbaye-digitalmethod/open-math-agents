import Mathlib

/-!
# A330155: last card removed after k middle-card removals with bottom-to-top moves

Source: https://oeis.org/A330155

Name (from the entry): "Triangle read by rows. Given n enumerated cards in a stack, with 1
at the top and n at the bottom, repeat the following process k times: remove the card in
the middle (at position (size of the stack)/2, rounding up), and move the card at the
bottom of the stack to the top. T(n,k) is the number of the last card removed."

Conjecture (from the formula section of the entry):
"Each diagonal forms a unique sequence S. Let S(m) be the m-th diagonal in T, for example
with m=2, S(2) = 1,3,3,2,1,7,...; then T(n,k) = k-th element in S(n-k+1).
Let z = ceiling(m/2); the first z elements in S(m) are z,z-1,z-2,...,1.
Let G(x) = 3*((x-2)/2)+2 if x even, 3*((x-1)/2)+1 otherwise.
Let B(x) = Sum_{i=0..x-1} 2*G(m)*3^i.
Let C(x) = z if x=0, B(x)+z otherwise.
C(x)-th element in S(m) is 1, for all x >= 0.
Let D(x) = G(m)*3^(x-1), with x > 0.
Let y = minimum x such that k <= C(x).
Finally S(m) = z-k+1 if z >= k, D(y)+1 if C(y)-k >= D(y), C(y)-k+1 otherwise.
for all k. Then T(n,k) = k-th element in S(n-k+1)."

Formalization notes.
* Offset 1: rows n >= 1, columns 1 <= k <= n. The stack is a list, head = top card.
  `step` removes the card at position ceiling(size/2) (list index (size+1)/2 - 1) and then
  moves the last (bottom) card to the front. `T n k` is the card removed in the k-th round,
  i.e. the middle card of the stack after k - 1 rounds.
* The m-th diagonal S(m) is k |-> T(m+k-1, k) (k >= 1), so that T(n,k) is the k-th element
  of S(n-k+1). "Each diagonal forms a unique sequence S" only names these sequences.
* The conjecture is the conjunction, for every m >= 1, of: the first z elements of S(m) are
  z, z-1, ..., 1; the C(x)-th element of S(m) is 1 for every x >= 0; and the closed form
  for the k-th element of S(m), k >= 1. In the closed form, k <= C(y) by the choice of y,
  so C(y) - k is an exact difference. G, B, C, D are as in the entry (G(m) >= 1 for m >= 1,
  and (x-2)/2, (x-1)/2 are exact for x even resp. odd).
-/

namespace OMA.S_oeis_a330155

/-- One round: remove the middle card (position ceiling(size/2)), then move the bottom card
to the top. -/
def step (l : List ℕ) : List ℕ :=
  match (l.eraseIdx ((l.length + 1) / 2 - 1)).reverse with
  | [] => []
  | b :: rest => b :: rest.reverse

/-- T(n,k): the card removed in round k, starting from the stack 1, 2, ..., n. -/
def T (n k : ℕ) : ℕ :=
  let l := step^[k - 1] (List.range' 1 n)
  l.getD ((l.length + 1) / 2 - 1) 0

/-- z = ceiling(m/2). -/
def z (m : ℕ) : ℕ := (m + 1) / 2

def G (x : ℕ) : ℕ := if x % 2 = 0 then 3 * ((x - 2) / 2) + 2 else 3 * ((x - 1) / 2) + 1

def B (m x : ℕ) : ℕ := ∑ i ∈ Finset.range x, 2 * G m * 3 ^ i

def C (m x : ℕ) : ℕ := if x = 0 then z m else B m x + z m

def D (m x : ℕ) : ℕ := G m * 3 ^ (x - 1)

/-- y = minimum x such that k <= C(x). -/
noncomputable def y (m k : ℕ) : ℕ := sInf {x : ℕ | k ≤ C m x}

/-- The conjectured k-th element of S(m). -/
noncomputable def S (m k : ℕ) : ℕ :=
  if k ≤ z m then z m - k + 1
  else if D m (y m k) ≤ C m (y m k) - k then D m (y m k) + 1
  else C m (y m k) - k + 1

theorem main : ∀ m : ℕ, 1 ≤ m →
    (∀ k : ℕ, 1 ≤ k → k ≤ z m → T (m + k - 1) k = z m - k + 1) ∧
    (∀ x : ℕ, T (m + C m x - 1) (C m x) = 1) ∧
    (∀ k : ℕ, 1 ≤ k → T (m + k - 1) k = S m k) := by
  sorry

end OMA.S_oeis_a330155
