import Mathlib

/-!
# The degree-two Reeb calculus on the type D₄ quantum contact flag

Source: https://arxiv.org/abs/2610.40076v1 (Proposition 3.8 and the conjecture in the abstract).
Credit: @marcusbuffett

The conjecture says that, for a nonzero parameter q that is not a root of
unity, the homogeneous degree k of the maximal prolongation has dimension
the kth binomial coefficient for nine generators.

The model uses matrix coefficients of finite-dimensional type-1 modules.
Right invariance under the Levi means that the input vector is fixed by the
Cartan group and killed by the six outer Chevalley operators. Matrix
coefficients and their products give the quantised contact flag algebra.
Only their restrictions to words in the positive Chevalley generators are
needed for the quadratic relation space.

The first eight framing generators are the commutators in Proposition 3.1.
The last generator is an upstairs lift of 25 times the generator of
Proposition 3.8. The two lifts agree on right-invariant coefficients, by
the Serre relation for two central generators and one outer generator, and
because words ending in an outer generator annihilate right-invariants.
For the lift divided by 25, the coproduct has the two endpoint terms and
one term for each subset S of the three outer nodes. The first factor is
the q-bracket indexed by S. The second is the inverse-q bracket indexed by
the complementary subset U, multiplied on the right by the Cartan factor
of the first bracket and by (−q)^|U| (1−q²)/(q(q²+1)²). This follows by
expanding the coproduct of the simple generators and reducing by Serre
relations. The first factors therefore give a framing right coideal. Thus the quadratic
relation space is the image of the classifying ideal under equation (19),
using the framing identification of Theorem 2.19. The coordinates of that
image are the evaluations on the 81 ordered products of framing generators.
-/

namespace OMA.S_arxiv_2610_40076

open scoped BigOperators Matrix

abbrev Node := Fin 4
abbrev Word := List Node
abbrev Index := Fin 9 × Fin 9

def cartan (i j : Node) : ℤ :=
  if i = j then 2 else if i = 1 ∨ j = 1 then -1 else 0

structure WeightModule (K : Type*) (X : Type*) where
  weight : Node → X → ℤ
  pos : Node → X → List (X × K)
  neg : Node → X → List (X × K)

def WeightModule.act {K : Type*} [Semiring K] {X : Type*}
    (a : X → List (X × K)) (v : X → K) (x : X) : K :=
  ((a x).map fun (y, c) => c * v y).sum

def basisVector {K : Type*} [Semiring K] {X : Type*} [DecidableEq X] (y : X) (z : X) : K :=
  if z = y then 1 else 0

def WeightModule.typeOne {K : Type*} [Field K] {X : Type*}
    [DecidableEq X] (V : WeightModule K X) (q : K := 2) : Prop :=
  let P := fun i => WeightModule.act (V.pos i)
  let N := fun i => WeightModule.act (V.neg i)
  (∀ t : Node × Node × X × X, let (i, j, x, y) := t
    P j (basisVector y) x ≠ 0 → V.weight i x = V.weight i y + cartan i j) ∧
  (∀ t : Node × Node × X × X, let (i, j, x, y) := t
    N j (basisVector y) x ≠ 0 → V.weight i x = V.weight i y - cartan i j) ∧
  (∀ t : Node × Node × X × X, let (i, j, x, y) := t
    let b := basisVector y
    P i (N j b) x - N j (P i b) x =
      if i = j ∧ x = y then
        (q ^ V.weight i x - q ^ (-V.weight i x)) / (q - q⁻¹) else 0) ∧
  (∀ t : Node × Node × X × X, let (i, j, x, y) := t
    let b := basisVector y
    cartan i j = 0 → P i (P j b) x = P j (P i b) x ∧ N i (N j b) x = N j (N i b) x) ∧
  (∀ t : Node × Node × X × X, let (i, j, x, y) := t
    let b := basisVector y
    cartan i j = -1 →
      P i (P i (P j b)) x - (q + q⁻¹) * P i (P j (P i b)) x + P j (P i (P i b)) x = 0 ∧
      N i (N i (N j b)) x - (q + q⁻¹) * N i (N j (N i b)) x + N j (N i (N i b)) x = 0)

def WeightModule.tensor {K : Type*} [Field K] {X Y : Type*}
    (V : WeightModule K X) (W : WeightModule K Y) (q : K := 2) : WeightModule K (X × Y) where
  weight i x := V.weight i x.1 + W.weight i x.2
  pos i x :=
    ((V.pos i x.1).map fun (y, c) => ((y, x.2), c * q ^ W.weight i x.2)) ++
      ((W.pos i x.2).map fun (y, c) => ((x.1, y), c))
  neg i x :=
    ((V.neg i x.1).map fun (y, c) => ((y, x.2), c)) ++
      ((W.neg i x.2).map fun (y, c) => ((x.1, y), c * q ^ (-V.weight i x.1)))

def WeightModule.leviFixed {K : Type*} [Field K] {X : Type*}
    (V : WeightModule K X) (v : X → K) : Prop :=
  (∀ i x, v x ≠ 0 → V.weight i x = 0) ∧
  ∀ i, i ≠ 1 → ∀ x, WeightModule.act (V.pos i) v x = 0 ∧
    WeightModule.act (V.neg i) v x = 0

def WeightModule.coeff {K : Type*} [Semiring K] {X : Type*}
    (V : WeightModule K X) (v : X → K) : Word → X → K
  | [] => v
  | i :: w => WeightModule.act (V.pos i) (V.coeff v w)

def flagCoeff (q : ℂ) : Set (Word → ℂ) :=
  {c | ∃ (n m : ℕ) (A : WeightModule ℂ (Fin n)) (B : WeightModule ℂ (Fin m)),
    A.typeOne q ∧ B.typeOne q ∧ ∃ (v : Fin n × Fin m → ℂ) (x : Fin n × Fin m),
      (A.tensor B q).leviFixed v ∧ c = fun w => (A.tensor B q).coeff v w x}

def products (q : ℂ) : Set (Word → ℂ) :=
  {c | ∃ (n m p r : ℕ) (A : WeightModule ℂ (Fin n)) (B : WeightModule ℂ (Fin m))
      (C : WeightModule ℂ (Fin p)) (D : WeightModule ℂ (Fin r)),
    A.typeOne q ∧ B.typeOne q ∧ C.typeOne q ∧ D.typeOne q ∧
    ∃ (v : Fin n × Fin m → ℂ) (u : Fin p × Fin r → ℂ)
      (x : (Fin n × Fin m) × (Fin p × Fin r)),
      (A.tensor B q).leviFixed v ∧ (C.tensor D q).leviFixed u ∧
      c = fun w => ((A.tensor B q).tensor (C.tensor D q) q).coeff (fun y => v y.1 * u y.2) w x}

noncomputable def coefficients (q : ℂ := 2) : Submodule ℂ (Word → ℂ) :=
  Submodule.span ℂ (flagCoeff q ∪ products q)

/-- The coefficient n q^e divided by a power of q + q⁻¹. -/
structure Coefficient where
  n : ℤ
  exponent : ℤ := 0
  denominatorPower : ℕ := 0

def Coefficient.value {K : Type*} [Field K] (q : K) (c : Coefficient) : K :=
  (c.n : K) * q ^ c.exponent / (q + q⁻¹) ^ c.denominatorPower

abbrev Expansion := List (Word × Coefficient)

def bracket (p : Expansion) (i : Node) : Expansion :=
  (p.map fun (w, c) => (w ++ [i], c)) ++
    (p.map fun (w, c) => (i :: w, { c with n := -c.n, exponent := c.exponent + 1 }))

def reeb : Expansion :=
  [([0, 1, 3, 2, 1], ⟨-25, 0, 1⟩), ([1, 0, 1, 3, 2], ⟨50, 0, 2⟩),
   ([1, 2, 0, 1, 3], ⟨-25, 0, 1⟩), ([1, 3, 0, 1, 2], ⟨-25, 0, 1⟩),
   ([1, 3, 2, 0, 1], ⟨25, 0, 0⟩), ([1, 3, 2, 1, 0], ⟨-25, 0, 1⟩),
   ([2, 1, 0, 1, 3], ⟨50, 0, 2⟩), ([2, 1, 3, 0, 1], ⟨-25, 0, 1⟩),
   ([3, 1, 0, 1, 2], ⟨50, 0, 2⟩), ([3, 1, 2, 0, 1], ⟨-25, 0, 1⟩),
   ([3, 2, 1, 0, 1], ⟨50, 0, 2⟩)]

def frame (i : Fin 9) : Expansion :=
  if i = 8 then reeb else
    ((![[], [0], [2], [3], [0, 2], [0, 3], [2, 3], [0, 2, 3], []] :
      Fin 9 → List Node) i).foldl bracket [([1], ⟨1, 0, 0⟩)]

def pairExpansion (ij : Index) : Expansion :=
  (frame ij.1).flatMap fun (a, c) => (frame ij.2).map fun (b, d) =>
    (a ++ b, ⟨c.n * d.n, c.exponent + d.exponent, c.denominatorPower + d.denominatorPower⟩)

def pairing {K : Type*} [Field K] (f : Word → K) (p : Expansion) (q : K := 2) : K :=
  (p.map fun (w, c) => c.value q * f w).sum

noncomputable def evaluate (p : Expansion) (q : ℂ) : (Word → ℂ) →ₗ[ℂ] ℂ where
  toFun f := pairing f p q
  map_add' f g := by
    induction p with
    | nil => simp [pairing]
    | cons a r ih =>
      simp only [pairing, List.map_cons, List.sum_cons, Pi.add_apply] at ih ⊢
      rw [ih, mul_add]
      abel
  map_smul' a f := by
    induction p with
    | nil => simp [pairing]
    | cons x r ih =>
      simp only [pairing, List.map_cons, List.sum_cons, Pi.smul_apply,
        smul_eq_mul, RingHom.id_apply] at ih ⊢
      rw [ih]
      ring

noncomputable def classifying (q : ℂ := 2) : Submodule ℂ (Word → ℂ) :=
  coefficients q ⊓ (evaluate [([], ⟨1, 0, 0⟩)] q).ker ⊓ ⨅ i, (evaluate (frame i) q).ker

noncomputable def quadraticMap (q : ℂ := 2) : (Word → ℂ) →ₗ[ℂ] (Index → ℂ) :=
  LinearMap.pi fun ij => evaluate (pairExpansion ij) q

noncomputable def relations (q : ℂ := 2) : Submodule ℂ (Index → ℂ) :=
  (classifying q).map (quadraticMap q)

/-- The degree-k part of the two-sided tensor ideal generated by the quadratic
relations, in word coordinates. -/
noncomputable def tensorIdeal (q : ℂ) (k : ℕ) :
    Submodule ℂ ((Fin k → Fin 9) → ℂ) := by
  classical
  exact Submodule.span ℂ {v | ∃ (i : Fin k) (hi : i.val + 1 < k)
      (fixed : Fin k → Fin 9) (r : Index → ℂ),
    r ∈ relations q ∧ v = fun w =>
      if ∀ j : Fin k, j.val ≠ i.val → j.val ≠ i.val + 1 → w j = fixed j
      then r (w i, w ⟨i.val + 1, hi⟩) else 0}

theorem main :
    ∀ q : ℂ, q ≠ 0 → (∀ n : ℕ, 0 < n → q ^ n ≠ 1) →
      Module.finrank ℂ ((Index → ℂ) ⧸ relations q) = 36 ∧
      ∀ k : ℕ, k ≠ 2 →
        Module.finrank ℂ (((Fin k → Fin 9) → ℂ) ⧸ tensorIdeal q k) = Nat.choose 9 k := by sorry

end OMA.S_arxiv_2610_40076
