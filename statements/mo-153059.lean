import Mathlib

/-!
# Balanced ternary: c · (1, 3, ..., 3^(n-1)) + (1 + 3 + ... + 3^(n-1)) runs once over 0, ..., 3^n - 1

Title of the post: 'Distribution of the evaluation (at a non-trivial root of -1) of polynomials with small
coefficients'.

Source: https://mathoverflow.net/questions/153059

The posing sentences, quoted from the post (TeX as posted):

'Let us write $\vec{z} = (1,z,\dotsb,z^{n-1})$ and $\vec{c} = (c_0,\dotsb,c_{n-1})$.'

'This result is easy to prove, if $c_i \in \{-1,0,1\}$ and if $3$ is a root of $-1$. For $z=3$,
$\vec{c} \cdot \vec{z} + (1+z+\dotsb+z^{n-1})$ (without reduction modulo $q$) is a random integer between $0$ and
$3^n-1$, because $(c_0 \dotsb c_{n-1})$ represents this number in base $3$.'

Reading choices.
* n is any natural number and c ranges over the vectors in {-1, 0, 1}^n, `Fin n → ℤ` with every entry in
  {-1, 0, 1}.
* 'is a random integer between 0 and 3^n - 1' (for c uniform in {-1, 0, 1}^n) is read as the exact statement
  behind it: the map c ↦ ∑ c_i 3^i + ∑ 3^i is a bijection from {-1, 0, 1}^n onto {0, 1, ..., 3^n - 1}, so it
  carries the uniform distribution to the uniform distribution. The sum is taken in ℤ, without reduction
  modulo q.
* The post's question (bounds on the bias of c · z modulo a prime q for a general n-th root z of -1) and its
  other claims are not formalized.

When this statement was written the page had no answers.
-/

namespace OMA.S_mo_153059

theorem main : ∀ n : ℕ,
    Set.BijOn (fun c : Fin n → ℤ => ∑ i, c i * 3 ^ (i : ℕ) + ∑ i : Fin n, (3 : ℤ) ^ (i : ℕ))
      {c | ∀ i, c i ∈ ({-1, 0, 1} : Set ℤ)} (Set.Ico 0 (3 ^ n)) := by
  sorry

end OMA.S_mo_153059
