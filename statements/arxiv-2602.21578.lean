import Mathlib

/-!
# Equivariant log concavity for configuration spaces

Conjecture 1.1 of Benjamin Homan, https://arxiv.org/html/2602.21578.

By the equivalence of categories in Theorem 2.24, the two inclusions of FI-sharp
modules are equivalent to equivariant injections on their zeroth FI-homology
at every finite set. In the Arnold and Cohen presentations of the cohomology
rings, that homology of a tensor product is computed by killing all pairs of
monomials that together omit a label. The algebra presentations are described
in https://arxiv.org/html/1505.04196#S9 and in equation (1.2) of
https://www-users.cse.umn.edu/~reiner/Papers/LiftsNote.pdf.
-/

namespace OMA.S_arxiv_2602_21578

abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev Word (n : ℕ) := List (Edge n)
abbrev WordPair (n i j : ℕ) :=
  {w : Word n × Word n // w.1.length = i ∧ w.2.length = j}
abbrev FreeSpace (n i j : ℕ) := WordPair n i j →₀ ℚ

/-- The local relations for the cohomology ring, with one letter per degree-one
generator for dimension two and per degree-two generator for dimension three. -/
def RingRelation (anticommuting : Bool) (n : ℕ) : List (ℚ × Word n) → Prop
  | terms =>
    (∃ a, terms = [(1, [(a, a)])]) ∨
    (∃ e : Edge n, terms = [(1, [e, e])]) ∨
    (∃ a b, terms = [(1, [(a, b)]), (if anticommuting then -1 else 1, [(b, a)])]) ∨
    (∃ e f : Edge n, terms = [(1, [e, f]), (if anticommuting then 1 else -1, [f, e])]) ∨
    (∃ a b c, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
      terms = [(1, [(a, b), (b, c)]), (1, [(b, c), (c, a)]), (1, [(c, a), (a, b)])])

def UsesLabel {n : ℕ} (a : Fin n) (word : Word n) : Prop :=
  ∃ e ∈ word, a = e.1 ∨ a = e.2

noncomputable def wordPairVector (n i j : ℕ) (left right : Word n) : FreeSpace n i j :=
  if h : left.length = i ∧ right.length = j then Finsupp.single ⟨(left, right), h⟩ 1
  else 0

/-- Relations from either tensor factor, and the images of proper subsets of labels. -/
noncomputable def relationSpace (anticommuting : Bool) (n i j : ℕ) :
    Submodule ℚ (FreeSpace n i j) :=
  Submodule.span ℚ {r |
    (∃ left right : Word n, (∃ a : Fin n, ¬ UsesLabel a (left ++ right)) ∧
       r = wordPairVector n i j left right) ∨
    (∃ before after right : Word n, ∃ terms, RingRelation anticommuting n terms ∧
       r = (terms.map fun (q, w) => q • wordPairVector n i j (before ++ w ++ after) right).sum) ∨
    (∃ left before after : Word n, ∃ terms, RingRelation anticommuting n terms ∧
       r = (terms.map fun (q, w) => q • wordPairVector n i j left (before ++ w ++ after)).sum)}

abbrev FIHomology (anticommuting : Bool) (n i j : ℕ) :=
  FreeSpace n i j ⧸ relationSpace anticommuting n i j

def permuteWordPair {n i j : ℕ} (σ : Equiv.Perm (Fin n)) (w : WordPair n i j) :
    WordPair n i j :=
  ⟨(w.val.1.map (fun e => (σ e.1, σ e.2)), w.val.2.map (fun e => (σ e.1, σ e.2))),
    by simpa only [List.length_map] using w.property⟩

noncomputable def permuteFree {n i j : ℕ} (σ : Equiv.Perm (Fin n)) :
    FreeSpace n i j →ₗ[ℚ] FreeSpace n i j :=
  Finsupp.lmapDomain ℚ ℚ (permuteWordPair σ)

/-- Equivariance on the quotient, expressed on representatives in the free spaces. -/
def HasEquivariantInjection (anticommuting : Bool) (n i j k l : ℕ) : Prop :=
  let source := relationSpace anticommuting n i l
  let target := relationSpace anticommuting n j k
  ∃ f : FIHomology anticommuting n i l →ₗ[ℚ] FIHomology anticommuting n j k,
    Function.Injective f ∧
      ∀ (σ : Equiv.Perm (Fin n)) (v : FreeSpace n i l) (w : FreeSpace n j k),
        f (source.mkQ v) = target.mkQ w →
        f (source.mkQ (permuteFree σ v)) = target.mkQ (permuteFree σ w)

theorem main : ∀ i j k l : ℕ, 0 < i → i < j → j ≤ k → k < l → i + l = j + k →
    ∀ n : ℕ, HasEquivariantInjection true n i j k l ∧ HasEquivariantInjection false n i j k l := by
  sorry

end OMA.S_arxiv_2602_21578
