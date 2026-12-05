import Mathlib

/-!
# Spanning trees on twins of Aztec diamond graphs?

Source: https://mathoverflow.net/questions/512496 (Alexander Chervov).
Formalization and proposed enumeration: @Sparky579, with Codex (gpt-6.2-astra).

The source asks an open-ended enumeration question. We give concrete candidate answers for
its three named Coxeter quotients. The final suggestion about more general parabolics
specifies no particular family or formula. Labels below are zero-based, and n = k + 2.
-/

namespace OMA.S_mo_512496

/-- Count spanning trees on the full vertex type of a finite graph. -/
noncomputable def trees {V : Type} [Finite V] (G : SimpleGraph V) : ℕ :=
  Nat.card {T : SimpleGraph V // T ≤ G ∧ T.IsTree}

/-- Act on both distinguished labels by the same generator. The subtype chooses the orbit. -/
def pairGraph {V : Type} (gens : List (V → V)) (ok : V × V → Prop) :
    SimpleGraph {p : V × V // ok p} :=
  SimpleGraph.fromRel fun x y => ∃ g ∈ gens, (g x.val.1, g x.val.2) = y.val

def adjacent (k : ℕ) : List (Fin (k + 2) × Fin (k + 2)) :=
  List.ofFn fun i : Fin (k + 1) => (i.castSucc, i.succ)

def ordinary (k : ℕ) :=
  pairGraph ((adjacent k).map fun e => (Equiv.swap e.1 e.2 : _ → _))
    (fun p => p.1 ≠ p.2)

/-- The quarter Aztec diamond product with the usual order parameter. -/
noncomputable def quarter (m : ℕ) : ℝ :=
  ∏ r : Fin m, ∏ s : Fin m, if 0 < r.val ∧ r < s then
    4 - 2 * Real.cos (Real.pi * r.val / m) - 2 * Real.cos (Real.pi * s.val / m)
  else 1

abbrev Letter (k : ℕ) := Fin (k + 2) × Bool

/-- A letter is an unsigned index and a sign. Each list gives one generator's disjoint swaps.
The flag is false for type B and true for the fork in type D. -/
def signedSwaps (k : ℕ) (fork : Bool) : List (List (Letter k × Letter k)) :=
  let ordinarySwaps := (adjacent k).map fun (i, j) =>
    [((i, false), (j, false)), ((i, true), (j, true))]
  ordinarySwaps ++ [if fork then [((0, false), (1, true)), ((0, true), (1, false))]
                    else [((0, false), (0, true))]]

def applySwaps {V : Type} [DecidableEq V] (edges : List (V × V)) (x : V) : V :=
  edges.foldr (fun e a => Equiv.swap e.1 e.2 a) x

def signed (k : ℕ) (fork : Bool) :=
  pairGraph ((signedSwaps k fork).map applySwaps) (fun p => p.1.1 ≠ p.2.1)

def delta {V : Type} [DecidableEq V] (x y : V) : ℚ := if x = y then 1 else 0

def singleLap (k : ℕ) (fork : Bool) : Matrix (Letter k) (Letter k) ℚ :=
  fun x y => ((signedSwaps k fork).map fun e => delta x y - delta (applySwaps e x) y).sum

abbrev Square (k : ℕ) := Letter k × Letter k

/-- The invertible one-particle Kronecker sum with its constant mode set to one. -/
def stabilized (k : ℕ) (fork : Bool) : Matrix (Square k) (Square k) ℚ :=
  let L := singleLap k fork
  let m : ℚ := 2 * (k + 2 : ℕ)
  fun x y => L x.1 y.1 * delta x.2 y.2 + delta x.1 y.1 * L x.2 y.2 + 1 / m^2

def incidence {V : Type} [DecidableEq V] (e : V × V) (x : V) : ℚ :=
  delta x e.1 - delta x e.2

/-- One tensor incidence column for each ordered pair of disjoint-swap factors
from the same generator, including a factor paired with itself. -/
def columns (k : ℕ) (fork : Bool) : List (Square k → ℚ) :=
  (signedSwaps k fork).flatMap fun edges => edges.flatMap fun a =>
    edges.map fun b x => incidence a x.1 * incidence b x.2

abbrev Column (k : ℕ) (fork : Bool) := Fin (columns k fork).length ⊕ Bool

/-- The last two columns are the indicators of equal and opposite letters. -/
def updateMatrix (k : ℕ) (fork : Bool) : Matrix (Square k) (Column k fork) ℚ :=
  fun x i => match i with
    | .inl j => (columns k fork).get j x
    | .inr false => delta x.1 x.2
    | .inr true => delta x.1 (x.2.1, !x.2.2)

noncomputable def signedCount (k : ℕ) (fork : Bool) : ℚ :=
  let m : ℚ := 2 * (k + 2 : ℕ)
  let N := m * (m - 2)
  let t : ℚ := if fork then 4 else 1
  let H := stabilized k fork
  let R := updateMatrix k fork
  let J : Matrix (Column k fork) (Column k fork) ℚ :=
    Matrix.diagonal (fun i => match i with | .inl _ => -1 | .inr _ => 1)
  H.det * (1 + J * R.transpose * H⁻¹ * R).det / ((m * t)^2 * N^2)

/-- Counts for S_n/S_{n-2}, B_n/B_{n-2} (n ≥ 2), and D_n/D_{n-2} (n ≥ 4). -/
theorem main :
    (∀ k : ℕ, (trees (ordinary k) : ℝ) =
      ((k + 2 : ℕ) : ℝ) / 2 * quarter (k + 1) * quarter (k + 2)) ∧
    (∀ k : ℕ, (trees (signed k false) : ℚ) = signedCount k false) ∧
    (∀ k : ℕ, 2 ≤ k → (trees (signed k true) : ℚ) = signedCount k true) := by
  sorry

end OMA.S_mo_512496
