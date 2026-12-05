import Mathlib

/-!
Conjecture 4.4 of arXiv:2303.15362, with monomials represented by their exponent
vectors in the order x_n, y_n, ..., x_1, y_1.

The graph hypotheses use Characterization 1.12. For a very well-covered graph
with the indicated matching, each minimal cover chooses exactly one endpoint
from every matched pair. All generators of any fixed power have the same degree.

For an equigenerated monomial ideal with linear quotients, the minimal mapping
cone has one shift u * ∏ i ∈ A, X_i for each generator u and each k-element
subset A of the variables generating its predecessor colon. This description
follows by iterating the extension by the shifted Koszul resolution of each
colon, with minimality by the degree difference. The conjecture asserts linear
quotients also at k = 0, so the conjunction using these shift sets is equivalent
to the original assertion about all homological shift ideals, over any field.
-/

namespace OMA.S_arxiv_2303_15362

def allIn {α : Type*} [DecidableEq α] (S : Finset α) (p : α → Bool) : Bool :=
  decide (∀ a ∈ S, p a = true)

def anyIn {α : Type*} [DecidableEq α] (S : Finset α) (p : α → Bool) : Bool :=
  decide (∃ a ∈ S, p a = true)

abbrev Vertex (n : ℕ) := Fin n ⊕ Fin n

def adj {n : ℕ} (xx xy : Fin n → Fin n → Bool) : Vertex n → Vertex n → Bool
  | .inl i, .inl j => xx i j
  | .inl i, .inr j => xy i j
  | .inr i, .inl j => xy j i
  | .inr _, .inr _ => false

def isCover {n : ℕ} (xx xy : Fin n → Fin n → Bool) (S : Finset (Vertex n)) : Bool :=
  allIn Finset.univ fun i => allIn Finset.univ fun j =>
    !adj xx xy i j || decide (i ∈ S ∨ j ∈ S)

def isMinCover {n : ℕ} (xx xy : Fin n → Fin n → Bool) (S : Finset (Vertex n)) : Bool :=
  isCover xx xy S && allIn S (fun i => !isCover xx xy (S.erase i))

def veryWellCovered {n : ℕ} (xx xy : Fin n → Fin n → Bool) : Bool :=
  allIn (Finset.univ : Finset (Vertex n)).powerset fun S =>
    !isMinCover xx xy S || decide (S.card = n)

def validGraph {n : ℕ} (xx xy : Fin n → Fin n → Bool) : Bool :=
  allIn (Finset.univ : Finset (Fin n)) (fun i =>
    !xx i i && xy i i &&
    allIn Finset.univ (fun j =>
      decide (xx i j = xx j i) &&
      (!xy i j || (decide (i ≤ j) && !xx i j)) &&
      allIn Finset.univ (fun k =>
        !decide (i ≠ j ∧ j ≠ k ∧ i ≠ k) ||
        !xy k j || ((!xx i j || xx i k) && (!xy j i || xy k i))))) &&
  veryWellCovered xx xy

abbrev Mono := List ℕ

def covers {n : ℕ} (xx xy : Fin n → Fin n → Bool) : Finset Mono :=
  ((Finset.univ : Finset (Fin n)).powerset.filter fun Y =>
    allIn (Finset.univ : Finset (Fin n)) fun i => allIn Finset.univ fun j =>
      (!xx i j || decide (i ∉ Y ∨ j ∉ Y)) &&
      (!xy i j || decide (i ∉ Y ∨ j ∈ Y))).image fun Y =>
    ((List.finRange n).reverse).flatMap fun i => if i ∈ Y then [0, 1] else [1, 0]

def powers (d : ℕ) (R : Finset Mono) : ℕ → Finset Mono
  | 0 => {List.replicate d 0}
  | k + 1 => R.biUnion fun a => (powers d R k).image fun b => List.zipWith (· + ·) a b

def ratio (u v : Mono) : Mono := List.zipWith (· - ·) u v

def xvar (d i : ℕ) : Mono := (List.range d).map fun j => if j = i then 1 else 0

def lexBefore (u v : Mono) : Bool := decide (List.Lex (· < ·) v u)

def colonVars (d : ℕ) (G : Finset Mono) (v : Mono) : Finset ℕ :=
  (Finset.range d).filter fun i => anyIn G fun u =>
    lexBefore u v && decide (ratio u v = xvar d i)

def lexQuotients (d : ℕ) (G : Finset Mono) : Bool :=
  allIn G fun v => allIn G fun u =>
    !lexBefore u v || anyIn (colonVars d G v) fun i => decide (0 < (ratio u v)[i]!)

def shifts (d k : ℕ) (G : Finset Mono) : Finset Mono :=
  G.biUnion fun u => ((colonVars d G u).powersetCard k).image fun A =>
    List.zipWith (· + ·) u ((List.range d).map fun i => if i ∈ A then 1 else 0)

theorem main :
    ∀ (n : ℕ) (xx xy : Fin n → Fin n → Bool), 0 < n → validGraph xx xy = true →
      ∀ l : ℕ, 0 < l →
        let d := 2 * n
        let G := powers d (covers xx xy) l
        lexQuotients d G = true ∧ ∀ k : ℕ, lexQuotients d (shifts d k G) = true := by
  sorry

end OMA.S_arxiv_2303_15362
