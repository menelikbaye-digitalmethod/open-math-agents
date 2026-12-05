import Mathlib

/-!
# Recognizing cubic graphs decomposable into a 2-factor of prescribed cycle type
Source: https://mathoverflow.net/questions/241958
Credit: @RGerhardt-Pressmind

The input type lists all cycle lengths, including multiplicities. Fixing one
finite list already fixes the graph order, so an asymptotic complexity
classification must refer to families of types. The source does not specify a
syntax for these families. Here its dichotomy question is read uniformly over
polynomial-time recognizable families of valid cycle types. P and NP-complete
are conventional nonexclusive alternatives. We use binary strings, a finite
multitape Turing machine, and polynomial-time many-one reductions. Invalid
encodings are negative instances. A cubic bridgeless input need not be connected.
-/

namespace OMA.S_mo_241958

section Graphs

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def Triangle (t : Finset V) : Prop :=
  t.card = 3 ∧ ∀ x ∈ t, ∀ y ∈ t, x ≠ y → G.Adj x y

def Subcubic : Prop := ∀ v, (G.neighborFinset v).card ≤ 3

/-- Each vertex names its triangular block. Agreement on that block means
that these triangles partition S. -/
def TriangleCover (S : Finset V) : Prop :=
  ∃ block : V → Finset V, ∀ v ∈ S, Triangle G (block v) ∧ v ∈ block v ∧
    block v ⊆ S ∧ ∀ u ∈ block v, block u = block v

def LocalTest (S : Finset V) : Prop :=
  ∀ v ∈ S, ∃! t : Finset V, Triangle G t ∧ t ⊆ S ∧ v ∈ t

/-- Cycles are genuine cyclic walks with no repeated vertices outside the
closing vertex. Their vertex sets may have chords. -/
def CycleOn (length : ℕ) (t : Finset V) : Prop :=
  ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = length ∧ p.support.toFinset = t

def ChosenCycles (lengths : List ℕ) (blocks : List (Finset V)) : Prop :=
  List.Forall₂ (CycleOn G) lengths blocks ∧ blocks.Pairwise Disjoint

def remaining (blocks : List (Finset V)) : Finset V :=
  Finset.univ \ blocks.foldr (· ∪ ·) ∅

/-- For a requested list of nontriangle cycle lengths, all remaining vertices
must be covered by disjoint triangles. -/
def MixedFactor (lengths : List ℕ) : Prop :=
  ∃ blocks, ChosenCycles G lengths blocks ∧ TriangleCover G (remaining blocks)


end Graphs

/-- Ports of K₂,₃ are 0,1,2. The two other vertices are 3,4.
Each Hamilton path below uses the designated edge {0,3}. -/
def witness (u v : Fin 3) : List (Fin 5) :=
  if u = 0 then
    if v = 1 then [0,3,2,4,1] else [0,3,1,4,2]
  else [1,3,0,4,2]

def checkPortPair (u v : Fin 3) : Prop :=
  let p := witness u v
  let edges := p.zip p.tail
  p.head? = some (u.castLE (by decide)) ∧ p.getLast? = some (v.castLE (by decide)) ∧
  p.Nodup ∧ p.toFinset = Finset.univ ∧
  (∀ e ∈ edges, (e.1 < 3 ∧ 3 ≤ e.2) ∨ (e.2 < 3 ∧ 3 ≤ e.1)) ∧
  ((0,3) ∈ edges ∨ (3,0) ∈ edges)

instance (u v : Fin 3) : Decidable (checkPortPair u v) := by
  unfold checkPortPair
  infer_instance

variable {V : Type*} {t : ℕ}

/-- A triangle-free core and t disjoint triangles are joined by a matching.
The embedding locates the distinct attachment vertex of each triangle corner. -/
def edge (G : SimpleGraph V) (loc : (Fin t × Fin 3) ↪ V) :
    (V ⊕ (Fin t × Fin 3)) → (V ⊕ (Fin t × Fin 3)) → Prop
  | .inl x, .inl y => G.Adj x y
  | .inl x, .inr p => loc p = x
  | .inr p, .inl x => loc p = x
  | .inr p, .inr q => p.1 = q.1 ∧ p.2 ≠ q.2


abbrev Word := List Bool
abbrev TypeFamily := List ℕ → Prop

def InP (A : Set Word) : Prop :=
  ∃ d : Word → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id (fun b : Bool => [b]) d) ∧
    ∀ x, d x = true ↔ x ∈ A

/-- Prefix-free code for a natural number. Cycle lengths sum to the vertex
count, so unary lengths cost only linear space on valid graph instances. -/
def unary (n : ℕ) : Word := List.replicate n true ++ [false]

def encodeType (lengths : List ℕ) : Word := lengths.flatMap unary

def pairWords (x y : Word) : Word := unary x.length ++ x ++ y

def InNP (A : Set Word) : Prop :=
  ∃ (d : Word → Bool) (k : ℕ),
    Nonempty (Turing.TM2ComputableInPolyTime id (fun b : Bool => [b]) d) ∧
    ∀ x, x ∈ A ↔ ∃ y : Word, y.length ≤ (x.length + 2)^k ∧ d (pairWords x y) = true

def polyManyOne (A B : Set Word) : Prop :=
  ∃ f : Word → Word, Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧
    ∀ x, x ∈ A ↔ f x ∈ B

def NPComplete (A : Set Word) : Prop :=
  InNP A ∧ ∀ B : Set Word, InNP B → polyManyOne B A

def normalized (lengths : List ℕ) : Prop :=
  lengths.Pairwise (· ≤ ·) ∧ ∀ k ∈ lengths, 3 ≤ k

def typeLanguage (F : TypeFamily) : Set Word :=
  {w | ∃ lengths, w = encodeType lengths ∧ normalized lengths ∧ F lengths}

noncomputable def encodeGraph (n : ℕ) (G : SimpleGraph (Fin n)) (lengths : List ℕ) : Word := by
  classical
  exact unary n ++ (List.ofFn fun i : Fin n => List.ofFn fun j : Fin n =>
    decide (G.Adj i j)).flatten ++ encodeType lengths

def admissible {n : ℕ} (G : SimpleGraph (Fin n)) : Prop := by
  classical
  exact (∀ v, G.degree v = 3) ∧ ∀ e ∈ G.edgeSet, ¬ G.IsBridge e

/-- Disjoint graph cycles on all vertices, of exactly the input lengths. -/
def specifiedFactor {n : ℕ} (G : SimpleGraph (Fin n)) (lengths : List ℕ) : Prop :=
  ∃ blocks, ChosenCycles G lengths blocks ∧ remaining blocks = ∅

def factorLanguage (F : TypeFamily) : Set Word :=
  {w | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (lengths : List ℕ),
    w = encodeGraph n G lengths ∧ normalized lengths ∧ lengths.sum = n ∧
    F lengths ∧ admissible G ∧ specifiedFactor G lengths}

def boundedExceptional (B : ℕ) : TypeFamily :=
  fun lengths => (lengths.filter (fun k => k ≠ 3)).sum ≤ B

def trianglesAndOne (t : ℕ) : TypeFamily :=
  fun lengths => ∃ k : ℕ, 3 < k ∧ lengths = List.replicate t 3 ++ [k]

/-- Local structure on the polynomial side of the partial classification. -/
def recognitionLemmas : Prop :=
  (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], Subcubic G →
    ∀ S, TriangleCover G S ↔ LocalTest G S) ∧
  (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], Subcubic G →
    ∀ ls, MixedFactor G ls ↔ ∃ blocks, ChosenCycles G ls blocks ∧ LocalTest G (remaining blocks))

/-- The two local facts used in the fixed-t hardness construction. -/
def hardnessLemmas : Prop :=
  (∀ u v : Fin 3, u < v → checkPortPair u v) ∧
  (∀ (n t : ℕ) (G : SimpleGraph (Fin n)) (loc : (Fin t × Fin 3) ↪ Fin n),
    (∀ x y z, G.Adj x y → G.Adj y z → G.Adj z x → False) →
    ∀ x y z, edge G loc x y → edge G loc y z → edge G loc z x →
    ∃ (i : Fin t) (a b c : Fin 3), x = .inr (i,a) ∧ y = .inr (i,b) ∧ z = .inr (i,c) ∧
      a ≠ b ∧ b ≠ c ∧ c ≠ a)

theorem main : ∀ F : TypeFamily, InP (typeLanguage F) →
    InP (factorLanguage F) ∨ NPComplete (factorLanguage F) := by
  sorry

end OMA.S_mo_241958
