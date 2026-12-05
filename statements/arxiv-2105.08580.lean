import Mathlib

/-!
# Charged hook lengths of the multipartitions (2, 1, 1.1) and (3.1, 2.1.1)

Source: https://arxiv.org/abs/2105.08580 (Maria Chlouveraki, Nicolas Jacon, Defect in cyclotomic
Hecke algebras, Section 3.5 (Charged hook lengths and abaci): the Examples with TeX labels
second abacus and firstabacusprime; Section 3.6 (Residue classes of charged hook lengths): the two
Examples after the Proposition with TeX label nu)

> Let l=3, λ=(2,1,1.1) and s=(0,1,2). [...] We obtain
> H(λ)={−2,−1,1,1,1,1,1,1,1,2,2,2,2,2,3}.
> [...]
> Let l=2, λ=(3.1,2.1.1) and s=(0,2). [...] We obtain
> H(λ)={−2,0,0,1,1,1,1,2,2,2,3,3,3,4,4,5}.
> [...]
> Let us look at the Example [λ=(2,1,1.1), s=(0,1,2)] [...] 0 ∉ H(λ). Take e=2. [...] We deduce
> that the total number of even charged hook lengths in H(λ) is equal to 6. Take e=3. [...] the
> number of charged hook lengths in H(λ) congruent to 0 modulo 3 is equal to 1. For e>3, we have no
> charged hook lengths congruent to 0 modulo e.
> [...]
> Let us look at the Example [λ=(3.1,2.1.1), s=(0,2)]. [...] the number of charged hook lengths
> equal to 0 is [...] 2. Take e=2. [...] the number of even charged hook lengths in H(λ) is equal
> to 8.

What is stated: exactly these worked examples. For the multipartition (2, 1, 1.1) with multicharge
(0, 1, 2): the multiset H of charged hook lengths is the displayed one, 0 is not in it, it has 6 even
elements, 1 element divisible by 3, and no element divisible by e for every integer e > 3. For the
multipartition (3.1, 2.1.1) with multicharge (0, 2): H is the displayed multiset, 0 occurs twice and
H has 8 even elements. (The examples are computed in the paper with the abacus / β-number method;
here H is defined directly from the paper's definition of charged hook lengths.)

Conventions: a partition is given by the list of its nonzero parts, λ = (λ_1 ≥ λ_2 ≥ ...), and
`part la i` = λ_i (1-indexed, 0 beyond the length). The conjugate is λ'_j = #{i ≥ 1 | λ_i ≥ j}
(`conj`). The nodes are [λ] = {(i, j) | i ≥ 1, 1 ≤ j ≤ λ_i} (`nodes`). An l-multipartition
λ = (λ^0, ..., λ^{l−1}) is a function `Fin l → List ℕ` (the paper writes components separated by
commas and parts separated by dots, so (2,1,1.1) has λ^0 = (2), λ^1 = (1), λ^2 = (1,1)), and a
multicharge is `Fin l → ℤ`. The s-charged hook length of (c, d) ∈ [λ^a] with respect to
(λ^a, λ^b) is ch = λ^a_c − c + (λ^b)'_d − d + 1 + s_a − s_b (generalised hook length plus
s_a − s_b), and H(λ) is the multiset of all ch over a, b ∈ {0, ..., l−1} and (c, d) ∈ [λ^a]
(`H`, a `Multiset ℤ`, multiset union = sum). Congruent to 0 modulo e means divisible by e.
-/

namespace OMA.S_arxiv_2105_08580

/-- `part la i` is the i-th part λ_i (1-indexed) of the partition with parts `la`, 0 beyond. -/
def part (la : List ℕ) (i : ℕ) : ℕ := la.getD (i - 1) 0

/-- The conjugate partition: λ'_j = #{i ≥ 1 | λ_i ≥ j}. -/
def conj (la : List ℕ) (j : ℕ) : ℕ := (la.filter (fun p => decide (j ≤ p))).length

/-- The nodes [λ] = {(i, j) | i ≥ 1, 1 ≤ j ≤ λ_i} of the Young diagram. -/
def nodes (la : List ℕ) : List (ℕ × ℕ) :=
  (List.range la.length).flatMap
    (fun i => (List.range (la.getD i 0)).map (fun j => (i + 1, j + 1)))

/-- The charged hook length ch_{c,d}^{λ^a,λ^b} = λ^a_c − c + (λ^b)'_d − d + 1 + s_a − s_b. -/
def ch (la mu : List ℕ) (sa sb : ℤ) (c d : ℕ) : ℤ :=
  (part la c : ℤ) - c + (conj mu d : ℤ) - d + 1 + sa - sb

/-- The multiset H(λ) of all charged hook lengths of the l-multipartition `lam` with
multicharge `s`. -/
def H (l : ℕ) (lam : Fin l → List ℕ) (s : Fin l → ℤ) : Multiset ℤ :=
  ∑ a : Fin l, ∑ b : Fin l,
    (((nodes (lam a)).map (fun x => ch (lam a) (lam b) (s a) (s b) x.1 x.2) : List ℤ) :
      Multiset ℤ)

theorem main :
    H 3 ![[2], [1], [1, 1]] ![0, 1, 2] = {-2, -1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3} ∧
    (0 : ℤ) ∉ H 3 ![[2], [1], [1, 1]] ![0, 1, 2] ∧
    ((H 3 ![[2], [1], [1, 1]] ![0, 1, 2]).filter (fun h => (2 : ℤ) ∣ h)).card = 6 ∧
    ((H 3 ![[2], [1], [1, 1]] ![0, 1, 2]).filter (fun h => (3 : ℤ) ∣ h)).card = 1 ∧
    (∀ e : ℤ, 3 < e → ((H 3 ![[2], [1], [1, 1]] ![0, 1, 2]).filter (fun h => e ∣ h)).card = 0) ∧
    H 2 ![[3, 1], [2, 1, 1]] ![0, 2] = {-2, 0, 0, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 5} ∧
    (H 2 ![[3, 1], [2, 1, 1]] ![0, 2]).count 0 = 2 ∧
    ((H 2 ![[3, 1], [2, 1, 1]] ![0, 2]).filter (fun h => (2 : ℤ) ∣ h)).card = 8 := by
  sorry

end OMA.S_arxiv_2105_08580
