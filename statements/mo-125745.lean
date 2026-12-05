import Mathlib

/-!
# Computing degree-zero topological K-groups of finite simplicial complexes

Source: https://mathoverflow.net/questions/125745
Credit: @tomkimberlin

Hahn asks about computability, polynomial time, and possible hardness, separately
for real K-theory, complex K-theory, and prime-adically completed K-theory. The
question leaves the encoding open. We list every face explicitly and compute the
invariant factors of the additive group. This agrees with the comparison in the
question to computing cohomology over a field by boundary matrices. Encoding
only maximal faces can change the complexity. The prime is fixed before the
algorithm is chosen. We take the usual prime-adically completed complex theory.

For each theory the positive polynomial-time assertion is
`HasPolynomialAlgorithm k`. The main statement asks whether such an algorithm
exists for at least one of the listed theories. The independent computability
and hardness questions are recorded as predicates below.
-/

/-!
The Grothendieck group of finite projective modules over `C(X,ℝ)` or `C(X,ℂ)`
models unreduced topological K-theory for compact Hausdorff `X`. See R. Swan,
*Vector bundles and projective modules*, Trans. AMS 105 (1962), 264–277,
https://doi.org/10.1090/S0002-9947-1962-0143225-6.
-/
namespace OMA.S_mo_125745

/-- An idempotent acting on a finite free module. Its image is a finite projective module. -/
structure Projector (R : Type*) [Ring R] where
  size : ℕ
  mat : Matrix (Fin size) (Fin size) R
  idem : mat * mat = mat

variable {R : Type*} [Ring R]

/-- Rectangular factorizations identify idempotents whose images are isomorphic. -/
def EquivalentMatrices {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Matrix ι ι R) (Q : Matrix κ κ R) : Prop :=
  ∃ (A : Matrix ι κ R) (B : Matrix κ ι R), A * B = P ∧ B * A = Q

/-- Isomorphism and direct sum relations on the free abelian group of projectors. -/
def projectiveRelations (R : Type*) [Ring R] : Set (FreeAbelianGroup (Projector R)) :=
  {v | (∃ P Q : Projector R, EquivalentMatrices P.mat Q.mat ∧
        v = FreeAbelianGroup.of P - FreeAbelianGroup.of Q) ∨
       (∃ P Q S : Projector R, EquivalentMatrices (Matrix.fromBlocks P.mat 0 0 Q.mat) S.mat ∧
        v = FreeAbelianGroup.of S - FreeAbelianGroup.of P - FreeAbelianGroup.of Q)}

/-- The additive Grothendieck group of finite projective modules over `R`. -/
abbrev ProjectiveKZero (R : Type*) [Ring R] :=
  FreeAbelianGroup (Projector R) ⧸ AddSubgroup.closure (projectiveRelations R)

/-- Unreduced real K⁰ on a compact Hausdorff space, using the Serre–Swan description. -/
abbrev RealKZero (X : Type*) [TopologicalSpace X] := ProjectiveKZero C(X, ℝ)

/-- Unreduced complex K⁰ on a compact Hausdorff space, using the Serre–Swan description. -/
abbrev ComplexKZero (X : Type*) [TopologicalSpace X] := ProjectiveKZero C(X, ℂ)

/-- The inverse limit of the additive quotients `A / pⁿ A` for a prime `p`. -/
abbrev PCompletion (p : ℕ) (A : Type*) [AddCommGroup A] :=
  AdicCompletion (Ideal.span ({(p : ℤ)} : Set ℤ)) A

end OMA.S_mo_125745

namespace OMA.S_mo_125745

/-- An explicit list of all nonempty faces. Vertex labels in each face are distinct
and increasing, and all labels from zero to vertices − 1 occur. The empty complex
is allowed. Input lists can specify the faces in any order. -/
structure ComplexInput where
  vertices : ℕ
  faces : List (List (Fin vertices))
  distinct : faces.Nodup
  ordered : ∀ f ∈ faces, f.Pairwise (· < ·)
  nonempty : ∀ f ∈ faces, f ≠ []
  singleton : ∀ i, [i] ∈ faces
  closed : ∀ f ∈ faces, ∀ g, List.Sublist g f → g ≠ [] → g ∈ faces

/-- Barycentric realization with the subspace topology inherited from Euclidean space. -/
def ComplexInput.Realization (X : ComplexInput) :=
  {v : Fin X.vertices → ℝ //
    (∀ i, 0 ≤ v i) ∧ (∑ i, v i) = 1 ∧
    ∃ f ∈ X.faces, ∀ i, i ∉ f → v i = 0}

instance (X : ComplexInput) : TopologicalSpace X.Realization := by
  unfold ComplexInput.Realization
  infer_instance

/-- Each payload bit is escaped with a leading one. A zero terminates the binary numeral. -/
def naturalField (n : ℕ) : List Bool :=
  (Computability.encodeNat n).flatMap (fun b => [true, b]) ++ [false]

def encodeInput (X : ComplexInput) : List Bool :=
  naturalField X.vertices ++ naturalField X.faces.length ++
    X.faces.flatMap (fun f => naturalField f.length ++ f.flatMap (fun i => naturalField i.val))

structure InvariantFactors where
  rank : ℕ
  torsion : List ℕ

def encodeOutput (v : InvariantFactors) : List Bool :=
  naturalField v.rank ++ naturalField v.torsion.length ++ v.torsion.flatMap naturalField

def InvariantFactors.Ordered (v : InvariantFactors) : Prop :=
  (∀ d ∈ v.torsion, 2 ≤ d) ∧ v.torsion.Pairwise (· ∣ ·)

/-- The group with the displayed free rank and finite cyclic invariant factors. -/
abbrev InvariantFactors.Group (v : InvariantFactors) :=
  (Fin v.rank → ℤ) × ((i : Fin v.torsion.length) → ZMod (v.torsion.get i))

inductive Theory
  | real
  | complex
  | completed (p : ℕ) (hp : p.Prime)

/-- For p-adic complex K-theory, report the free p-adic rank and only p-power
torsion factors. On finite complexes completion commutes with taking K⁰. -/
def Correct (k : Theory) (X : ComplexInput) (v : InvariantFactors) : Prop :=
  v.Ordered ∧ match k with
    | .real => Nonempty (RealKZero X.Realization ≃+ v.Group)
    | .complex => Nonempty (ComplexKZero X.Realization ≃+ v.Group)
    | .completed p _ =>
      (∀ d ∈ v.torsion, ∃ j : ℕ, d = p ^ j) ∧
      Nonempty (PCompletion p (ComplexKZero X.Realization) ≃+ PCompletion p v.Group)

def HasAlgorithm (k : Theory) : Prop :=
  ∃ f, (∀ X, Correct k X (f X)) ∧ Nonempty (Turing.TM2Computable encodeInput encodeOutput f)

def HasPolynomialAlgorithm (k : Theory) : Prop :=
  ∃ f, (∀ X, Correct k X (f X)) ∧
    Nonempty (Turing.TM2ComputableInPolyTime encodeInput encodeOutput f)

end OMA.S_mo_125745

/-!
# Polynomial-time Cook hardness for a function on promised bit strings

The oracle interface takes an encoded finite complex and returns an encoded tuple of
invariants. There can be multiple valid replies. The reduction must decide correctly for
every reply. It can submit several adaptive queries.

The ordinary machine below has finitely many bit stacks, including input, query, and answer
stacks. Two work stacks suffice to simulate a two-way work tape. A finite transition table
sees only the current top symbol (or the empty marker) of each stack; a work step pushes or
pops a single bit. An oracle step passes the query stack to the oracle, clears that stack,
and places the chosen reply on the answer stack. The reply is subsequently accessible
one bit at a time. Thus the number of bits in every submitted query is at most the number
of preceding work steps. The clock bounds all ordinary steps and oracle calls as a
polynomial in the original bit length. The source languages have polynomially bounded certificates and polynomial-time verifiers.
-/

namespace OMA.S_mo_125745

abbrev DecisionLanguage := List Bool → Bool

/-- Escape the first word, then append a separator and the second word. -/
def encodeWitness (xw : List Bool × List Bool) : List Bool :=
  xw.1.flatMap (fun b => [true,b]) ++ [false] ++ xw.2

def InNP (L : DecisionLanguage) : Prop :=
  ∃ (p : Polynomial ℕ) (verify : List Bool × List Bool → Bool),
    Nonempty (Turing.TM2ComputableInPolyTime encodeWitness (fun b => [b]) verify) ∧
    ∀ x, L x = true ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ verify (x,w) = true

namespace Cook

inductive Stack (n : ℕ) where
  | input | query | answer | work (i : Fin n)
  deriving DecidableEq

abbrev Stacks (n : ℕ) := Stack n → List Bool

/-- A table entry in the finite control of an oracle stack machine. -/
inductive Instruction (n states : ℕ) where
  | push (stack : Stack n) (bit : Bool) (next : Fin states)
  | pop (stack : Stack n) (next : Fin states)
  | ask (next : Fin states)
  | stop (answer : Bool)

structure Machine where
  workStacks : ℕ
  states : ℕ
  start : Fin states
  table : Fin states → (Stack workStacks → Option Bool) → Instruction workStacks states

def initial {n : ℕ} (x : List Bool) : Stacks n
  | .input => x
  | _ => []

def installReply {n : ℕ} (s : Stacks n) (r : List Bool) : Stacks n
  | .query => []
  | .answer => r
  | k => s k

/-- The promised oracle must admit a reply at every query actually reached.
The finite decision tree is universally quantified over those replies. -/
def decidesWithin (m : Machine) (validInput : List Bool → Prop)
    (validReply : List Bool → List Bool → Prop) (expected : Bool) :
    ℕ → Fin m.states → Stacks m.workStacks → Prop
  | 0, q, s => m.table q (fun k => (s k).head?) = .stop expected
  | fuel+1, q, s =>
    match m.table q (fun k => (s k).head?) with
    | .stop actual => actual = expected
    | .push k b q' => decidesWithin m validInput validReply expected fuel q'
        (Function.update s k (b :: s k))
    | .pop k q' => decidesWithin m validInput validReply expected fuel q'
        (Function.update s k (s k).tail)
    | .ask q' => validInput (s .query) ∧ (∃ r, validReply (s .query) r) ∧
        ∀ r, validReply (s .query) r →
          decidesWithin m validInput validReply expected fuel q' (installReply s r)

/-- A polynomial-time, adaptive reduction from a bit-string language to the promise oracle. -/
def Reduces (language : DecisionLanguage) (validInput : List Bool → Prop)
    (validReply : List Bool → List Bool → Prop) : Prop :=
  ∃ (m : Machine) (time : Polynomial ℕ), ∀ x : List Bool,
    decidesWithin m validInput validReply (language x) (time.eval x.length) m.start (initial x)

end Cook

/-- Decision-to-function hardness under polynomial-time Cook reductions. -/
def NPHardToCompute (validInput : List Bool → Prop) (validReply : List Bool → List Bool → Prop) : Prop :=
  ∀ L : DecisionLanguage, InNP L → Cook.Reduces L validInput validReply

end OMA.S_mo_125745

namespace OMA.S_mo_125745

/-- Can every NP language be decided in polynomial time using the exact
invariant-factor computation for this theory as an oracle? -/
def HardnessQuestion (k : Theory) : Prop :=
  NPHardToCompute (fun b => ∃ X, encodeInput X = b)
    (fun b r => ∃ X v, encodeInput X = b ∧ encodeOutput v = r ∧ Correct k X v)

/-- The affirmative polynomial-time question for any one of Hahn's theories. -/
theorem main :
    ∃ k : Theory, HasPolynomialAlgorithm k := by
  sorry

end OMA.S_mo_125745
