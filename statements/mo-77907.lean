import Mathlib

/-! # Converting constructive multicolor Ramsey lower bounds
Source: https://mathoverflow.net/questions/77907
Credit: @Venkat-RJ (Venkateshwar Reddy Jambula, with Codex assistance).

Vor asks how to turn a many-color lower-bound witness into a witness with
fewer colors, allowing a larger forbidden clique. We register a general
color-partition and lexicographic-power construction and a concrete three-to-two
color family. The seed is the classical sixteen-vertex construction of Greenwood
and Gleason (1955), https://doi.org/10.4153/CJM-1955-001-4. Clique numbers are
exact maxima over finite subsets; the diagonal of each edge coloring is ignored.
-/

namespace OMA.S_mo_77907
open Finset

/-- The diagonal is ignored in a coloring of unordered edges. -/
def PairwiseOn {V : Type*} (P : V → V → Prop) (S : Finset V) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → P x y

def Mono {V C : Type*} (f : V → V → C) (c : C) (S : Finset V) :=
  PairwiseOn (fun x y => f x y = c) S

/-- One less than the usual binomial upper bound on a two-color Ramsey number.
The two inputs bound red and blue clique sizes. -/
def two : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | a+1,b+1 => 1 + two a (b+1) + two (a+1) b

/-- A coloring using at most q original colors in one new bucket, with all
original monochromatic cliques of size at most s, has at most this many vertices. -/
def bucketBound : ℕ → ℕ → ℕ
  | 0, _ => 1
  | q+1, s => two s (bucketBound q s)


/-- The transformed coloring just replaces each color with its bucket label. -/
def regroup {V C D : Type*} (f : V → V → C) (g : C → D) := fun x y => g (f x y)


/-- Maximum size of an all-c clique, including the empty clique. -/
noncomputable def cliqueNumber {V C : Type*} [Fintype V] (f : V → V → C) (c : C) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Finset V)).filter (Mono f c)).sup Finset.card


/-- Lexicographic product. Edges choose the first differing coordinate. -/
def productColor {V W C : Type*} [DecidableEq V] (f : V → V → C) (g : W → W → C)
    (x y : V × W) : C := if x.1 = y.1 then g x.2 y.2 else f x.1 y.1


universe u

/-- Tuples are constructed recursively to make the first differing coordinate explicit. -/

def Words (V : Type u) : ℕ → Type u
  | 0 => PUnit
  | t+1 => V × Words V t

instance wordsFinite (V : Type*) [Fintype V] : (t : ℕ) → Fintype (Words V t)
  | 0 => inferInstanceAs (Fintype PUnit)
  | t+1 => letI := wordsFinite V t; inferInstanceAs (Fintype (V × Words V t))

def powerColor {V C : Type*} [DecidableEq V] (f : V → V → C) (diagonal : C) :
    (t : ℕ) → Words V t → Words V t → C
  | 0 => fun _ _ => diagonal
  | t+1 => productColor f (powerColor f diagonal t)


/-- A Greenwood–Gleason three-color witness on the additive group of 16 elements.
Coordinates are four-bit words; the three color classes partition their nonzero differences. -/
def base (x y : Fin 16) : Fin 3 :=
  let e := x.val ^^^ y.val
  if e ∈ ([1,2,4,8,15] : List ℕ) then 0 else
  if e ∈ ([3,5,7,10,11] : List ℕ) then 1 else 2

def merge (c : Fin 3) : Bool := c ≠ 0

def merged := regroup base merge

/-- Convert any many-color finite witness and enlarge it, with exact clique
sizes when the clique sizes after regrouping are known. The final clause
exhibits the resulting two-color family from a classical three-color witness. -/
theorem main :
    (∀ r k₁ k₂ s (f : Fin r → Fin r → Fin k₁), (∀ x y, f x y = f y x) →
      (∀ c T, Mono f c T → T.card ≤ s) → ∀ (g : Fin k₁ → Fin k₂) (d : Fin k₂) t,
      Fintype.card (Words (Fin r) t) = r^t ∧
      (∀ x y : Words (Fin r) t, powerColor (regroup f g) d t x y = powerColor (regroup f g) d t y x) ∧
      ∀ c, cliqueNumber (powerColor (regroup f g) d t) c = (cliqueNumber (regroup f g) c)^t ∧
        cliqueNumber (powerColor (regroup f g) d t) c ≤
          (bucketBound ((Finset.univ.filter (fun j => g j = c)).card) s)^t) ∧
    (∀ c T, Mono base c T → T.card ≤ 2) ∧
    (∀ t, Fintype.card (Words (Fin 16) t) = 16^t ∧
      (∀ x y : Words (Fin 16) t, powerColor merged false t x y = powerColor merged false t y x) ∧
      cliqueNumber (powerColor merged false t) false = 2^t ∧
      cliqueNumber (powerColor merged false t) true = 5^t) := by
  sorry

end OMA.S_mo_77907
