import Mathlib

/-! # Two Hamiltonian cycles of different homotopy lengths

Source: https://mathoverflow.net/questions/72124
Credit: @Venkat-RJ (Venkateshwar Reddy Jambula, with Codex assistance).

We realize the grid Cayley graph of (Z/4Z)² in the flat square torus. Its
cyclic order is east, north, west, south at each vertex. A cycle is described
by the successive vertices of its lift to the square lattice, starting at zero.
-/
namespace OMA.S_mo_72124

abbrev Lattice := ℤ × ℤ
abbrev Plane := ℝ × ℝ
abbrev Torus (n : ℕ) := AddCircle (n : ℝ) × AddCircle (n : ℝ)

def vertex (n : ℕ) (a : Lattice) : ZMod n × ZMod n := (a.1, a.2)

def neighboring (a b : Lattice) : Bool :=
  decide ((b.1 - a.1).natAbs + (b.2 - a.2).natAbs = 1)

def endpoint (a : Lattice) : List Lattice → Lattice
  | [] => a
  | b :: rest => endpoint b rest

def unitSteps (a : Lattice) : List Lattice → Bool
  | [] => true
  | b :: rest => neighboring a b && unitSteps b rest

/-- Exactly one visit to each vertex before returning to the origin. -/
def Hamiltonian (n : ℕ) (walk : List Lattice) : Prop :=
  unitSteps 0 walk = true ∧ vertex n (endpoint 0 walk) = 0 ∧
  ((0 :: walk).dropLast.map (vertex n)).Nodup ∧ walk.length = n*n

instance (n : ℕ) [NeZero n] (walk : List Lattice) : Decidable (Hamiltonian n walk) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def point (a : Lattice) : Plane := (a.1, a.2)

noncomputable def trace (a : Lattice) : (w : List Lattice) → Path (point a) (point (endpoint a w))
  | [] => Path.refl _
  | b :: rest => (Path.segment (point a) (point b)).trans (trace b rest)

noncomputable def project (n : ℕ) : C(Plane, Torus n) :=
  ⟨fun p => (p.1, p.2), (AddCircle.continuous_mk' _ |>.comp continuous_fst).prodMk
    (AddCircle.continuous_mk' _ |>.comp continuous_snd)⟩

noncomputable def realize (n : ℕ) (w : List Lattice) : C(unitInterval, Torus n) :=
  (project n).comp (trace 0 w).toContinuousMap

noncomputable def meridian (n : ℕ) : C(unitInterval, Torus n) :=
  (project n).comp (Path.segment (0 : Plane) (0,(n : ℝ))).toContinuousMap

/-- The first loop is trivial. The second represents a standard meridian,
which the final clause verifies is nontrivial in the actual topological torus. -/
def HasWitness : Prop := ∃ n : ℕ, 3 ≤ n ∧ ∃ a b : List Lattice,
  Hamiltonian n a ∧ Hamiltonian n b ∧
  (realize n a).HomotopicRel (ContinuousMap.const _ 0) {0,1} ∧
  (realize n b).HomotopicRel (meridian n) {0,1} ∧
  ¬(meridian n).HomotopicRel (ContinuousMap.const _ 0) {0,1}

/-- An embedded finite Cayley graph with Hamiltonian cycles of different
fundamental-group lengths. The standard square tori suffice for existence. -/
theorem main : HasWitness := by
  sorry

end OMA.S_mo_72124
