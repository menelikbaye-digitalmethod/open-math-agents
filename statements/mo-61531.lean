import Mathlib

/-!
# Equal-order disjoint 2-regular subgraphs of cubic graphs

Source: https://mathoverflow.net/questions/61531
Credit: @romechenko

A 2-factor in the question is a nonempty 2-regular subgraph on its
own vertex set. The two vertex sets are disjoint and have the same
size. The two decision languages use cubic graphs and planar cubic
bipartite graphs respectively. NP-completeness uses polynomial-time
many-one reductions of Boolean strings.
-/

namespace OMA.S_mo_61531

def pairCode (x y : List Bool) : List Bool :=
  List.replicate x.length true ++ [false] ++ x ++ y

def PolyTime {A : Type} (encode : A → List Bool) (f : List Bool → A) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime id encode f)

def InNP (L : Set (List Bool)) : Prop :=
  ∃ (p : Polynomial ℕ) (accept : List Bool → Bool),
    PolyTime (fun b => [b]) accept ∧
    ∀ x, x ∈ L ↔ ∃ y : List Bool, y.length ≤ p.eval x.length ∧ accept (pairCode x y) = true

def IsNPComplete (L : Set (List Bool)) : Prop :=
  InNP L ∧ ∀ K : Set (List Bool), InNP K →
    ∃ reduce : List Bool → List Bool, PolyTime id reduce ∧ ∀ x, x ∈ K ↔ reduce x ∈ L

noncomputable def graphCode {n : ℕ} (G : SimpleGraph (Fin n)) : List Bool := by
  classical
  exact List.replicate n true ++ [false] ++
    (List.ofFn fun i : Fin n => List.ofFn fun j : Fin n => decide (G.Adj i j)).flatten

def Regular {V : Type*} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ x, (G.neighborSet x).ncard = d

def PairedFactors {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ S T : Finset (Fin n), S.Nonempty ∧ Disjoint S T ∧ S.card = T.card ∧
    (∃ F : SimpleGraph (↥(S : Set (Fin n))), F ≤ G.induce (S : Set (Fin n)) ∧ Regular F 2) ∧
    (∃ F : SimpleGraph (↥(T : Set (Fin n))), F ≤ G.induce (T : Set (Fin n)) ∧ Regular F 2)

def Planar {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ p : Fin n → ℝ × ℝ, Function.Injective p ∧
    (∀ a b v, G.Adj a b → v ≠ a → v ≠ b → p v ∉ segment ℝ (p a) (p b)) ∧
    ∀ a b c d, G.Adj a b → G.Adj c d → s(a, b) ≠ s(c, d) →
      Disjoint (openSegment ℝ (p a) (p b)) (openSegment ℝ (p c) (p d))

def Bipartite {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Fin n → Bool, ∀ a b, G.Adj a b → f a ≠ f b

theorem main :
    IsNPComplete {x | ∃ (n : ℕ) (G : SimpleGraph (Fin n)), x = graphCode G ∧
      Regular G 3 ∧ PairedFactors G} ∧
    IsNPComplete {x | ∃ (n : ℕ) (G : SimpleGraph (Fin n)), x = graphCode G ∧
      Regular G 3 ∧ Planar G ∧ Bipartite G ∧ PairedFactors G} := by
  sorry

end OMA.S_mo_61531
