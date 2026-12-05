import Mathlib

/-!
# Reversibility of the multiset operations ↑ and ↓

Source: https://arxiv.org/abs/1910.04459 (Seung Jin Lee, *Crystal structure on King tableaux and
semistandard oscillating tableaux*, Lemma 3.2)

> For a multiset A of integers and an integer n, let −A be the set {−x | x ∈ A} and A+n be the set
> {x+n | x ∈ A}. For two multisets A and B of integers, define a multiset A∩B so that the number of n
> in the multiset A∩B is the mininum of the number of n in A,B. Define a multset A⊎B by a disjoint
> union of A and B. We also define a multiset A∖B so that the number of i in A∖B is the maximum
> between zero and (the number of i in A minus the number of i in B). [...]
> Define the multiset A↑B by (A∖B)⊎(A∩B+1) and A↓B by (A∖B)⊎(A∩B−1). The operations ↑ and ↓ can
> be reversible in a following way:
>
> Lemma 3.2. For multisets A,B,C,D of integers, C=A↑B, D=B↑A if and only if A=C↓D, B=D↓C.

What is stated: exactly Lemma 3.2, for arbitrary finite multisets A, B, C, D of integers.

Conventions: multisets of integers are `Multiset ℤ`. The paper's A∖B (truncated difference of
multiplicities) is Mathlib's `A - B` (`Multiset.count_sub`), A∩B (minimum of multiplicities) is
`A ∩ B` (`Multiset.count_inter`), the disjoint union A⊎B (sum of multiplicities) is `A + B`, and the
shifted multiset A+n = {x+n | x ∈ A} (with multiplicities) is `A.map (fun x => x + n)`.
-/

namespace OMA.S_arxiv_1910_04459

/-- `A ↑ B = (A ∖ B) ⊎ (A ∩ B + 1)`. -/
def up (A B : Multiset ℤ) : Multiset ℤ := (A - B) + (A ∩ B).map (fun x => x + 1)

/-- `A ↓ B = (A ∖ B) ⊎ (A ∩ B − 1)`. -/
def down (A B : Multiset ℤ) : Multiset ℤ := (A - B) + (A ∩ B).map (fun x => x - 1)

theorem main :
    ∀ A B C D : Multiset ℤ, (C = up A B ∧ D = up B A) ↔ (A = down C D ∧ B = down D C) := by
  sorry

end OMA.S_arxiv_1910_04459
