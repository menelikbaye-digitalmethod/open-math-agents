import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic

/-!
# Finding a plane numerically

Source: Anton Petrunin, https://mathoverflow.net/questions/332061/finding-a-plane-numerically
Credit: @flash631

Each of the three input lists has one coordinate reading per point, in arbitrary order.
A pairing tells which entries of the second and third lists go with each entry of the first.
The plane is affine. We use the open dense chart of planes of the form `z = a*x + b*y + c`.
On that chart the generating parameters are the three coefficients and the first two coordinates
of each point. Generic means outside the zero set of a nonzero polynomial in those parameters.

The source asks for a numerical method and gives no quantitative noise model. We require exact
recovery on clean data and local recovery under sufficiently small errors in each reading.
The error radius may depend on the clean sample, how the readings are ordered, and the
required accuracy of the plane. We model computation by counting elementary steps of a single
finite program with exact real arithmetic and comparisons. To capture the request to avoid
exhaustive pairing, the step budget grows more slowly than the `(n!)²` full pairings.
The problem of naming or finding prior work on the method is a literature question.
-/

namespace OMA.S_mo_332061

structure Coordinates (R : Type*) (n : ℕ) where
  x : Fin n → R
  y : Fin n → R
  z : Fin n → R

structure Plane (R : Type*) where
  a : R
  b : R
  c : R

def Plane.height {R : Type*} [Add R] [Mul R] (p : Plane R) (x y : R) : R :=
  p.a * x + p.b * y + p.c

inductive Instruction where
  | left | right
  | load | store
  | zero | one
  | add | sub | mul | div
  | branchLt (target : ℕ)
  | branchZero (target : ℕ)
  | jump (target : ℕ)
  | halt

abbrev Program := Array Instruction

structure State (R : Type*) where
  pc : ℕ
  head : ℤ
  accumulator : R
  tape : ℤ → R

/--
Arithmetic uses the accumulator as the first operand and the current cell as the second.
Division by zero takes Lean's field value of zero. A conditional jump compares the
accumulator to the current cell or tests whether that cell is zero.
-/
private def step {R : Type*} [Field R] [LinearOrder R] (state : State R)
    (instruction : Instruction) : State R :=
  let next := {state with pc := state.pc + 1}
  let value := state.tape state.head
  match instruction with
  | .left => {next with head := state.head - 1}
  | .right => {next with head := state.head + 1}
  | .load => {next with accumulator := value}
  | .store =>
      {next with tape := fun address =>
        if address = state.head then state.accumulator else state.tape address}
  | .zero => {next with accumulator := 0}
  | .one => {next with accumulator := 1}
  | .add => {next with accumulator := state.accumulator + value}
  | .sub => {next with accumulator := state.accumulator - value}
  | .mul => {next with accumulator := state.accumulator * value}
  | .div => {next with accumulator := state.accumulator / value}
  | .branchLt target => if state.accumulator < value then {next with pc := target} else next
  | .branchZero target => if value = 0 then {next with pc := target} else next
  | .jump target => {next with pc := target}
  | .halt => state

/-- Each instruction costs one step. Timeout or an invalid program counter returns no tape. -/
def run {R : Type*} [Field R] [LinearOrder R] (program : Program) :
    ℕ → State R → Option (ℤ → R)
  | 0, _ => none
  | fuel + 1, state =>
      match program[state.pc]? with
      | none => none
      | some .halt => some state.tape
      | some instruction => run program fuel (step state instruction)

/--
Cell 0 holds n. The x, y, and z readings occupy consecutive blocks of n cells starting
at cell 1. The remaining cells start at zero. The head starts at cell 0.
-/
def initialState {R : Type*} [NatCast R] [Zero R] {n : ℕ} (data : Coordinates R n) :
    State R :=
  ⟨0, 0, 0, fun address =>
    if address < 0 then 0 else
      match address.toNat with
      | 0 => (n : R)
      | i + 1 =>
        if h : i < n then data.x ⟨i, h⟩
        else if h : i - n < n then data.y ⟨i - n, h⟩
        else if h : i - 2 * n < n then data.z ⟨i - 2 * n, h⟩
        else 0⟩

/--
On halt, cell −1 must hold 1 to report recovery. Cells −2 through −4 hold the coefficients
a, b, c. Starting at cell −5 and moving left, two blocks of n cells give the zero-based
indices in the y and z input lists for each x entry.
-/
def Recovers {n : ℕ} (program : Program) (budget : ℕ) (data : Coordinates ℝ n)
    (plane : Plane ℝ) (pairedY pairedZ : Equiv.Perm (Fin n)) : Prop :=
  ∃ tape, run program budget (initialState data) = some tape ∧
    tape (-1) = 1 ∧ tape (-2) = plane.a ∧ tape (-3) = plane.b ∧ tape (-4) = plane.c ∧
    ∀ i : Fin n,
      tape (-5 - (i.val : ℤ)) = ((pairedY i).val : ℝ) ∧
      tape (-5 - (n : ℤ) - (i.val : ℤ)) = ((pairedZ i).val : ℝ)

abbrev Parameter (n : ℕ) := Fin 3 ⊕ (Fin n ⊕ Fin n)

def generatingPlane {n : ℕ} (parameters : Parameter n → ℝ) : Plane ℝ :=
  ⟨parameters (.inl 0), parameters (.inl 1), parameters (.inl 2)⟩

def cleanData {n : ℕ} (parameters : Parameter n → ℝ)
    (orderX orderY orderZ : Equiv.Perm (Fin n)) : Coordinates ℝ n :=
  let x i := parameters (.inr (.inl i))
  let y i := parameters (.inr (.inr i))
  let z i := (generatingPlane parameters).height (x i) (y i)
  ⟨x ∘ orderX.symm, y ∘ orderY.symm, z ∘ orderZ.symm⟩

def readingsWithin {n : ℕ} (observed clean : Coordinates ℝ n) (error : ℝ) : Prop :=
  ∀ i, |observed.x i - clean.x i| < error ∧ |observed.y i - clean.y i| < error ∧
    |observed.z i - clean.z i| < error

def coefficientsWithin (recovered target : Plane ℝ) (error : ℝ) : Prop :=
  |recovered.a - target.a| < error ∧ |recovered.b - target.b| < error ∧
    |recovered.c - target.c| < error

theorem main :
  ∃ (program : Program) (budget : ℕ → ℕ),
    (∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ n ≥ N, k * budget n < n.factorial ^ 2) ∧
    (∀ n : ℕ, 4 ≤ n →
      ∃ exceptional : MvPolynomial (Parameter n) ℝ, exceptional ≠ 0 ∧
        ∀ parameters, MvPolynomial.eval parameters exceptional ≠ 0 →
          ∀ orderX orderY orderZ : Equiv.Perm (Fin n),
            let clean := cleanData parameters orderX orderY orderZ
            let plane := generatingPlane parameters
            let pairedY := orderX.symm.trans orderY
            let pairedZ := orderX.symm.trans orderZ
            Recovers program (budget n) clean plane pairedY pairedZ ∧
            (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
              ∀ observed, readingsWithin observed clean δ →
                ∃ recovered, Recovers program (budget n) observed recovered pairedY pairedZ ∧
                  coefficientsWithin recovered plane ε) ∧
            (∀ (otherY otherZ : Equiv.Perm (Fin n)) (u v w d : ℝ),
              (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) →
              (∀ i, u * clean.x i + v * clean.y (otherY i) + w * clean.z (otherZ i) = d) →
                otherY = pairedY ∧ otherZ = pairedZ ∧ w ≠ 0 ∧
                  (⟨-u / w, -v / w, d / w⟩ : Plane ℝ) = plane)) := by
  sorry

end OMA.S_mo_332061
