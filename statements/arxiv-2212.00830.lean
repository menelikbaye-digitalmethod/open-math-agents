import Mathlib

/-!
Alon and Goresky, "Morse theory for discrete magnetic operators and nodal count
distribution for graphs" (https://arxiv.org/abs/2212.00830), §1.2 Conjecture.

Edges are recorded once, with their smaller endpoint first. Negative weights
parameterize the Schrödinger operators; each signing flips an arbitrary subset
of those weights. For a simple eigenvalue with a nowhere-zero eigenvector the
first column of the adjugate of the characteristic matrix is a nowhere-zero
multiple of the eigenvector. Cramer's rule gives this column.
-/

open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace OMA.S_arxiv_2212_00830

abbrev Params {n : ℕ} (E : Finset (Fin n × Fin n)) (R : Type) :=
  (Fin n → R) × (E → R)

abbrev Signing {n : ℕ} (E : Finset (Fin n × Fin n)) := E → Bool

def graph {n : ℕ} (E : Finset (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ((i,j) ∈ E ∨ (j,i) ∈ E)
  symm := ⟨fun _ _ hij => ⟨Ne.symm hij.1, hij.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def domain {n : ℕ} (E : Finset (Fin n × Fin n)) : Set (Params E ℝ) :=
  {h | ∀ e, h.2 e < 0}

def entry {n : ℕ} {E : Finset (Fin n × Fin n)} {R : Type} [Ring R]
    (h : Params E R) (s : Signing E) (i j : Fin n) : R :=
  if i = j then h.1 i else
    if he : (min i j, max i j) ∈ E then
      if s ⟨_, he⟩ then -h.2 ⟨_, he⟩ else h.2 ⟨_, he⟩
    else 0

def signedMatrix {n : ℕ} {E : Finset (Fin n × Fin n)} {R : Type} [Ring R]
    (h : Params E R) (s : Signing E) : Matrix (Fin n) (Fin n) R :=
  Matrix.of (entry h s)

def characteristic {n : ℕ} {E : Finset (Fin n × Fin n)} {R : Type} [Ring R]
    (h : Params E R) (s : Signing E) (x : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.scalar _ x - signedMatrix h s

def cofactorVector {n : ℕ} {R : Type} [CommRing R] (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    Fin (n + 1) → R :=
  Matrix.cramer A (Pi.single 0 1)

def Spectrum {n : ℕ} {E : Finset (Fin (n + 1) × Fin (n + 1))}
    (h : Params E ℝ) (roots : Signing E → Fin (n + 1) → ℝ) : Prop :=
  ∀ s, StrictMono (roots s) ∧ ∀ k,
    (characteristic h s (roots s k)).det = 0 ∧
    ∀ j, cofactorVector (characteristic h s (roots s k)) j ≠ 0

noncomputable def surplus {n : ℕ} {E : Finset (Fin (n + 1) × Fin (n + 1))}
    (h : Params E ℝ) (s : Signing E) (k : Fin (n + 1)) (x : ℝ) : ℤ :=
  let v := cofactorVector (characteristic h s x)
  let count := (E.attach.filter fun e =>
    0 < v e.1.1 * entry h s e.1.1 e.1.2 * v e.1.2).card
  (count : ℤ) - k.val

noncomputable def counts {n : ℕ} {E : Finset (Fin (n + 1) × Fin (n + 1))}
    (h : Params E ℝ) (roots : Signing E → Fin (n + 1) → ℝ) (j : ℤ) : ℕ :=
  (Finset.univ.filter fun p : Signing E × Fin (n + 1) =>
    surplus h p.1 p.2 (roots p.1 p.2) = j).card

noncomputable def mass {n : ℕ} {E : Finset (Fin (n + 1) × Fin (n + 1))}
    (h : Params E ℝ) (roots : Signing E → Fin (n + 1) → ℝ) (j : ℤ) : ℝ :=
  (counts h roots j : ℝ) / (2 ^ E.card * (n + 1))

def betti {n : ℕ} (E : Finset (Fin (n + 1) × Fin (n + 1))) : ℕ := E.card - n

noncomputable def variance {n : ℕ} {E : Finset (Fin (n + 1) × Fin (n + 1))}
    (h : Params E ℝ) (roots : Signing E → Fin (n + 1) → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (betti E + 1), mass h roots j * ((j : ℝ) - betti E / 2) ^ 2

def Conjecture : Prop :=
  ∃ Good : ∀ (n : ℕ) (E : Finset (Fin (n + 1) × Fin (n + 1))), Set (Params E ℝ),
    (∀ n E, (∀ e ∈ E, e.1 < e.2) → (graph E).Connected →
      Good n E ⊆ domain E ∧ IsOpen (Good n E) ∧ domain E ⊆ closure (Good n E) ∧
      volume (domain E \ Good n E) = 0 ∧
      ∀ h ∈ Good n E, ∃ roots, Spectrum h roots ∧
        ∀ j : ℤ, counts h roots j = counts h roots ((betti E : ℤ) - j) ) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ B : ℕ,
      ∀ n E, (∀ e ∈ E, e.1 < e.2) → (graph E).Connected → B ≤ betti E →
      ∀ h ∈ Good n E, ∀ roots, Spectrum h roots →
        c * betti E ≤ variance h roots ∧ variance h roots ≤ C * betti E) ∧
    (∀ f : BoundedContinuousFunction ℝ ℝ, ∀ ε : ℝ, 0 < ε → ∃ B : ℕ,
      ∀ n E, (∀ e ∈ E, e.1 < e.2) → (graph E).Connected → B ≤ betti E →
      ∀ h ∈ Good n E, ∀ roots, Spectrum h roots →
        |(∑ j ∈ Finset.range (betti E + 1), mass h roots j *
          f (((j : ℝ) - betti E / 2) / Real.sqrt (variance h roots))) -
          ∫ x, f x ∂ProbabilityTheory.gaussianReal 0 1| < ε)

theorem main : Conjecture := by
  sorry

end OMA.S_arxiv_2212_00830
