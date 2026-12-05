import Mathlib

/-!
# Descent order is compatible with restriction to a subset and its complement

Source: https://arxiv.org/abs/2509.24252 (Raymond Chou, Mitsuki Hanada, A descent basis for the
Delta-Springer modules, Definition 2.9 (def: descent-order) and Lemma 2.10 (lem: descent-order-subset);
numbering may differ slightly between versions)

> Let a = (a_1,...,a_n) in Z_{>=0}^n. Define sort(a) := (a_{i_1} >= ... >= a_{i_n}) to be the unique
> way to write the entries of a in weakly decreasing order. Then, we say that a <_des b if:
> sort(a) <_lex sort(b) or, sort(a) = sort(b) and a <_lex b.
>
> Lemma. Let A ⊂ [n] with complement A'. If α is a composition, denote
> α|_A := (α_{i_1},...,α_{i_s}), where A = {i_1 < ... < i_s}. Then, we have
> α|_A ≤_des β|_A, α|_{A'} ≤_des β|_{A'} ⟹ α ≤_des β

What is stated: exactly this lemma, for all n, all subsets A of the index set and all words
α, β with nonnegative integer entries.

Conventions: the index set [n] is `Fin n` (0-based), words are functions `Fin n → ℕ`, and the word itself
as a list is `List.ofFn α`. `restr α A` is the list of the values α_i for i in A, in increasing order of i.
`sortDesc` sorts a list of naturals in weakly decreasing order. `<_lex` is the standard lexicographic
order `<` on `List ℕ` (first differing entry decides; all lists compared here have equal length).
`desLE a b` is a ≤_des b, i.e. a <_des b or a = b, unfolded as:
sort(a) <_lex sort(b), or sort(a) = sort(b) and (a <_lex b or a = b).
-/

namespace OMA.S_arxiv_2509_24252

/-- Entries in weakly decreasing order. -/
def sortDesc (l : List ℕ) : List ℕ := l.insertionSort (· ≥ ·)

/-- The restriction α|_A: the entries of α at the indices of A, in increasing order of index. -/
def restr {n : ℕ} (α : Fin n → ℕ) (A : Finset (Fin n)) : List ℕ :=
  ((List.finRange n).filter (fun i => decide (i ∈ A))).map α

/-- a ≤_des b in the descent order. -/
def desLE (a b : List ℕ) : Prop :=
  sortDesc a < sortDesc b ∨ (sortDesc a = sortDesc b ∧ (a < b ∨ a = b))

theorem main : ∀ (n : ℕ) (A : Finset (Fin n)) (α β : Fin n → ℕ),
    desLE (restr α A) (restr β A) → desLE (restr α Aᶜ) (restr β Aᶜ) →
    desLE (List.ofFn α) (List.ofFn β) := by
  sorry

end OMA.S_arxiv_2509_24252
