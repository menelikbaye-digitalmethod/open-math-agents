import Mathlib

/-!
# Is TREE(n) prime for some n > 2?

Source: https://mathoverflow.net/questions/510733
Credit: Sudharsan Rajendiran

Conjecture 1 of the asker: there exists n > 2 such that TREE(n) is prime.

TREE(n) is the maximum length of a sequence T₁, T₂, … of finite rooted trees whose vertices are
coloured with n colours, such that T_k has at most k vertices and no earlier tree T_i embeds into a
later tree T_j (i < j). Embeddings are Friedman's (Kruskal's) inf-preserving, colour-preserving
embeddings, characterised recursively: s embeds into t iff s embeds into the subtree at some child
of t, or s and t have roots of the same colour and the children subtrees of s embed into pairwise
distinct children subtrees of t. TREE(n) is finite by Kruskal's tree theorem.

Formalization conventions:
* Trees are `CTree n`: a root colour in Fin n and a list of children (the order of the list plays
  no role in `Emb`, so trees are effectively unordered).
* TREE n is the supremum (`sSup` in ℕ) of the lengths m of admissible sequences Fin m → CTree n;
  the k-th tree (1-indexed) is `T i` with i + 1 = k.
* Sanity check (Python, same recursive embedding): TREE(1) = 1 and TREE(2) = 3, as in the question.
-/

namespace OMA.S_mo_510733

/-- Finite rooted trees with vertices coloured by Fin n. -/
inductive CTree (n : ℕ) : Type
  | node : Fin n → List (CTree n) → CTree n

mutual
/-- Number of vertices. -/
def CTree.size {n : ℕ} : CTree n → ℕ
  | .node _ ts => 1 + CTree.sizeList ts
/-- Total number of vertices of a list of trees. -/
def CTree.sizeList {n : ℕ} : List (CTree n) → ℕ
  | [] => 0
  | t :: ts => t.size + CTree.sizeList ts
end

/-- Colour-preserving inf-preserving (homeomorphic) embedding of rooted trees. -/
inductive Emb {n : ℕ} : CTree n → CTree n → Prop
  | child {s : CTree n} {c : Fin n} {ts : List (CTree n)} {t : CTree n} :
      t ∈ ts → Emb s t → Emb s (.node c ts)
  | root {c : Fin n} {ss ts : List (CTree n)} (f : Fin ss.length → Fin ts.length) :
      Function.Injective f → (∀ i, Emb (ss.get i) (ts.get (f i))) →
        Emb (.node c ss) (.node c ts)

/-- An admissible sequence of length m: the k-th tree has at most k vertices and no earlier tree
embeds into a later one. -/
def Admissible {n : ℕ} {m : ℕ} (T : Fin m → CTree n) : Prop :=
  (∀ i : Fin m, (T i).size ≤ (i : ℕ) + 1) ∧ ∀ i j : Fin m, i < j → ¬ Emb (T i) (T j)

/-- Friedman's TREE function. -/
noncomputable def TREE (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ T : Fin m → CTree n, Admissible T}

theorem main : ∃ n : ℕ, 2 < n ∧ (TREE n).Prime := by
  sorry

end OMA.S_mo_510733
