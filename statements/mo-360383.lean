import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.NoncommRing
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin

/-!
# Arithmetic complexity of the two structured trace problems

MathOverflow 360383, CComp. https://mathoverflow.net/questions/360383 (CC BY-SA).

Arithmetic means scalar addition, subtraction, multiplication, or negation over the reals.
The upper algorithms use seven-product multiplication on powers of two and blocked
contractions, with zero padding for every original dimension. Given dyadic width 2^k ≥ r
and b*2^k ≥ d, their respective costs are O(b*7^k) and O(b²*7^k) when b ≥ 1.
For the reverse bounds, one pass over any addition/subtraction/multiplication straight-line
program for either original objective produces the full corresponding rectangular product.
The reduction for the second objective uses only unit lower triangular matrices.

The use of fast matrix multiplication was suggested in the original comments by user44191.
We use Strassen's seven products and a division-free version of Baur–Strassen reverse
differentiation. A uniform O(dr) circuit for the tall trace would give the corresponding
linear-in-input-size rectangular product bound. Fixed r gives linear growth in d already.
-/

namespace OMA.S_mo_360383
open Matrix
open scoped Matrix
abbrev Mat (ι κ : Type*) := Matrix ι κ ℝ

def objective {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    (U V : Mat ι κ) (F : Mat ι ν) : ℝ :=
  (U * V.transpose * F * F.transpose).trace

def pairing {ι κ : Type*} [Fintype ι] [Fintype κ] (X Y : Mat ι κ) : ℝ :=
  ∑ i, ∑ j, X i j * Y i j

def stack {ι κ ν : Type*} (X : Mat ι ν) (Y : Mat κ ν) : Mat (ι ⊕ κ) ν :=
  fun a => Sum.elim X Y a

def shear {ι : Type*} [DecidableEq ι] (A : Mat ι ι) : Mat (ι ⊕ ι) (ι ⊕ ι) :=
  fromBlocks 1 0 A 1

/-- The usual row order after concatenating the two row blocks. -/
def rowBefore {d : ℕ} (i j : Fin d ⊕ Fin d) : Prop :=
  match i,j with
  | .inl i, .inl j | .inr i, .inr j => i < j
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False

end OMA.S_mo_360383

namespace OMA.S_mo_360383.Circuit
open Finset Matrix

abbrev Reg (n : ℕ) := Fin n → ℝ

inductive Gate (n : ℕ) where
  | constant (a : ℝ)
  | copy (i : Fin n)
  | add (i j : Fin n)
  | sub (i j : Fin n)
  | mul (i j : Fin n)

inductive Program : ℕ → Type where
  | output {n : ℕ} (i : Fin n) : Program n
  | step {n : ℕ} (g : Gate n) (rest : Program (n+1)) : Program n

noncomputable section

def Gate.eval {n : ℕ} (g : Gate n) (x : Reg n) : ℝ :=
  match g with
  | .constant c => c | .copy i => x i | .add i j => x i+x j
  | .sub i j => x i-x j | .mul i j => x i*x j

/-- Insert a computed register at the head and continue the same straight-line program. -/
def Program.eval {n : ℕ} (p : Program n) (x : Reg n) : ℝ :=
  match p with
  | .output i => x i
  | .step g rest => rest.eval (Fin.cons (g.eval x) x)

def Program.nodes {n : ℕ} : Program n → ℕ
  | .output _ => 0 | .step _ p => p.nodes+1

end
end OMA.S_mo_360383.Circuit

namespace OMA.S_mo_360383.Circuit
open Matrix
noncomputable section

/-- Scalars and register files carry the exact number of scalar arithmetic operations that
produced them. Wire routing and reads/writes do no scalar arithmetic. -/
structure Tally (α : Type) where
  value : α
  ops : ℕ

namespace Tally
def pure {α : Type} (x : α) : Tally α := ⟨x,0⟩
def bind {α β : Type} (x : Tally α) (f : α → Tally β) : Tally β :=
  let z := f x.value
  ⟨z.value,x.ops+z.ops⟩

def add (a b : ℝ) : Tally ℝ := ⟨a+b,1⟩
def sub (a b : ℝ) : Tally ℝ := ⟨a-b,1⟩
def mul (a b : ℝ) : Tally ℝ := ⟨a*b,1⟩
def neg (a : ℝ) : Tally ℝ := ⟨-a,1⟩

def accumulate {n : ℕ} (w : Reg n) (i : Fin n) (c : ℝ) : Tally (Reg n) :=
  (add (w i) c).bind fun x => pure (Function.update w i x)
end Tally

def Gate.runForward {n : ℕ} (g : Gate n) (x : Reg n) : Tally ℝ :=
  match g with
  | .constant c => .pure c
  | .copy i => .pure (x i)
  | .add i j => .add (x i) (x j)
  | .sub i j => .sub (x i) (x j)
  | .mul i j => .mul (x i) (x j)

def Gate.runReverse {n : ℕ} (g : Gate n) (x : Reg n) (u : Reg (n+1)) : Tally (Reg n) :=
  let w : Reg n := fun i => u i.succ
  let h := u 0
  match g with
  | .constant _ => .pure w
  | .copy i => Tally.accumulate w i h
  | .add i j => (Tally.accumulate w i h).bind fun w' => Tally.accumulate w' j h
  | .sub i j => (Tally.accumulate w i h).bind fun w' =>
      (Tally.neg h).bind fun v => Tally.accumulate w' j v
  | .mul i j => (Tally.mul h (x j)).bind fun v =>
      (Tally.accumulate w i v).bind fun w' =>
      (Tally.mul h (x i)).bind fun z => Tally.accumulate w' j z

/-- An explicit scalar interpreter produces the value and every input adjoint in one run.
All additions, subtractions, products and negations are supplied by the counted primitives. -/
def Program.run {n : ℕ} (p : Program n) (x : Reg n) : Tally (ℝ × Reg n) :=
  match p with
  | .output i => .pure (x i, Pi.single i 1)
  | .step g rest =>
      (g.runForward x).bind fun gx =>
      (rest.run (Fin.cons gx x)).bind fun result =>
      (g.runReverse x result.2).bind fun adjoints =>
      .pure (result.1,adjoints)

end
end OMA.S_mo_360383.Circuit

namespace OMA.S_mo_360383
open Matrix Circuit

abbrev Inputs (ι κ ν : Type*) := (ι × κ) ⊕ ((ι × κ) ⊕ (ι × ν))

def pack {ι κ ν : Type*} {N : ℕ} (e : Inputs ι κ ν ≃ Fin N)
    (U V : Mat ι κ) (F : Mat ι ν) : Reg N :=
  fun i => match e.symm i with
  | .inl (a,b) => U a b
  | .inr (.inl (a,b)) => V a b
  | .inr (.inr (a,b)) => F a b

def ComputesTall {ι κ : Type*} [Fintype ι] [Fintype κ] {N : ℕ}
    (e : Inputs ι κ κ ≃ Fin N) (p : Program N) : Prop :=
  ∀ U V F, p.eval (pack e U V F) = objective U V F

def ComputesTriangular {d : ℕ} {κ : Type*} [Fintype κ] {N : ℕ}
    (e : Inputs (Fin d ⊕ Fin d) κ (Fin d ⊕ Fin d) ≃ Fin N)
    (p : Program N) : Prop :=
  ∀ U V F, (∀ i j, rowBefore i j → F i j = 0) → (∀ i, 0 < F i i) →
    p.eval (pack e U V F) = objective U V F

def tallBase {ι κ : Type*} [DecidableEq κ] {N : ℕ} (e : Inputs (ι ⊕ κ) κ κ ≃ Fin N)
    (X Y : Mat ι κ) : Reg N :=
  pack e (stack X (0 : Mat κ κ)) 0 (stack Y 1)

def triangularBase {d : ℕ} {κ : Type*} {N : ℕ}
    (e : Inputs (Fin d ⊕ Fin d) κ (Fin d ⊕ Fin d) ≃ Fin N)
    (A : Mat (Fin d) (Fin d)) (V : Mat (Fin d) κ) : Reg N :=
  pack e 0 (stack V (0 : Mat (Fin d) κ)) (shear A)

end OMA.S_mo_360383

namespace OMA.S_mo_360383.Strassen
open Matrix

/-- A dyadic index has exactly 2^k positions; its constructors specify the two equal blocks. -/
abbrev Index : ℕ → Type
  | 0 => Unit
  | k+1 => Sum (Index k) (Index k)

instance finiteIndex : (k : ℕ) → Fintype (Index k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k+1 =>
    let := finiteIndex k
    inferInstanceAs (Fintype (Sum (Index k) (Index k)))

abbrev Square (k : ℕ) := Matrix (Index k) (Index k) ℝ

end OMA.S_mo_360383.Strassen

namespace OMA.S_mo_360383.Strassen
open Matrix Circuit
noncomputable section

/-- One Strassen level evaluates each recursive call once and sums the seven measured
costs. Ten input and eight output block additions each touch exactly |Index k|² entries. -/
def countedBlock {k : ℕ} (mult : Square k → Square k → Tally (Square k))
    (A B : Square (k+1)) : Tally (Square (k+1)) :=
  let a := A.toBlocks₁₁
  let b := A.toBlocks₁₂
  let c := A.toBlocks₂₁
  let d := A.toBlocks₂₂
  let e := B.toBlocks₁₁
  let f := B.toBlocks₁₂
  let g := B.toBlocks₂₁
  let h := B.toBlocks₂₂
  let p1 := mult (a+d) (e+h)
  let p2 := mult (c+d) e
  let p3 := mult a (f-h)
  let p4 := mult d (g-e)
  let p5 := mult (a+b) h
  let p6 := mult (c-a) (e+f)
  let p7 := mult (b-d) (g+h)
  ⟨fromBlocks (p1.value+p4.value-p5.value+p7.value) (p3.value+p5.value)
      (p2.value+p4.value) (p1.value-p2.value+p3.value+p6.value),
   p1.ops+p2.ops+p3.ops+p4.ops+p5.ops+p6.ops+p7.ops+18*Fintype.card (Index k)^2⟩

def countedMultiply (k : ℕ) : Square k → Square k → Tally (Square k) :=
  match k with
  | 0 => fun A B => ⟨fun _ _ => A () ()*B () (),1⟩
  | k+1 => countedBlock (countedMultiply k)

end
end OMA.S_mo_360383.Strassen

namespace OMA.S_mo_360383
open Matrix Circuit

section
variable {β ι : Type} [Fintype β] [Fintype ι]

def rows (X : Mat (β × ι) ι) (b : β) : Mat ι ι := fun i j => X (b,i) j

def block (M : Mat (β × ι) (β × ι)) (b c : β) : Mat ι ι :=
  fun i j => M (b,i) (c,j)

/-- Accumulate the product on each block. The count charges one addition per entry
per update, including the initial addition to zero. -/
def blockDot (f : β → Tally (Mat ι ι)) : Tally (Mat ι ι) :=
  ⟨∑ b, (f b).value, ∑ b, ((f b).ops + Fintype.card ι ^ 2)⟩

def pairTally (P Q : Tally (Mat ι ι)) : Tally ℝ :=
  ⟨pairing P.value Q.value, P.ops + Q.ops + 2 * Fintype.card ι ^ 2⟩

def gramBlocks (mm : Mat ι ι → Mat ι ι → Tally (Mat ι ι))
    (F U : Mat (β × ι) ι) : Tally (Mat ι ι) :=
  blockDot fun b => mm (rows F b).transpose (rows U b)

def panel (mm : Mat ι ι → Mat ι ι → Tally (Mat ι ι))
    (M : Mat (β × ι) (β × ι)) (U : Mat (β × ι) ι) (a : β) : Tally (Mat ι ι) :=
  blockDot fun b => mm (block M b a).transpose (rows U b)

def tallAlgorithm (mm : Mat ι ι → Mat ι ι → Tally (Mat ι ι))
    (U V F : Mat (β × ι) ι) : Tally ℝ := pairTally (gramBlocks mm F U) (gramBlocks mm F V)

def triangularAlgorithm (mm : Mat ι ι → Mat ι ι → Tally (Mat ι ι))
    (U V : Mat (β × ι) ι) (M : Mat (β × ι) (β × ι)) : Tally ℝ :=
  let onePanel := fun a => pairTally (panel mm M U a) (panel mm M V a)
  ⟨∑ a, (onePanel a).value, ∑ a, ((onePanel a).ops + 1)⟩

end
end OMA.S_mo_360383

namespace OMA.S_mo_360383
open Matrix Circuit Strassen

noncomputable def pad {ι κ I K : Type} (e : ι ↪ I) (f : κ ↪ K) (X : Mat ι κ) : Mat I K := by
  classical
  exact fun i j => if hi : i ∈ Set.range e then
    if hj : j ∈ Set.range f then X hi.choose hj.choose else 0 else 0

noncomputable def countedSquare (k : ℕ) (X Y : Square k) : Tally (Square k) :=
  countedMultiply k X Y

end OMA.S_mo_360383

namespace OMA.S_mo_360383
open Circuit Strassen Matrix

noncomputable def thinRun {d r b : ℕ} (k : ℕ) (e : Fin d ↪ Fin b × Index k)
    (f : Fin r ↪ Index k) (U V F : Mat (Fin d) (Fin r)) : Tally ℝ :=
  tallAlgorithm (countedSquare k) (pad e f U) (pad e f V) (pad e f F)

noncomputable def squareRun {d r b : ℕ} (k : ℕ) (e : Fin d ↪ Fin b × Index k)
    (f : Fin r ↪ Index k) (U V : Mat (Fin d) (Fin r)) (M : Mat (Fin d) (Fin d)) : Tally ℝ :=
  triangularAlgorithm (countedSquare k) (pad e f U) (pad e f V) (pad e e M)

end OMA.S_mo_360383

namespace OMA.S_mo_360383
open Circuit Strassen Matrix

theorem main :
    (∀ (d r b k : ℕ) (_hd : d ≤ b*2^k) (_hr : r ≤ 2^k),
∃ (e : Fin d ↪ Fin b × Index k) (f : Fin r ↪ Index k),
    (∀ U V F : Mat (Fin d) (Fin r),
      (thinRun k e f U V F).value = objective U V F ∧
      (thinRun k e f U V F).ops ≤ 2*b*(7^(k+1)+(2^k)^2)+2*(2^k)^2) ∧
    (∀ (U V : Mat (Fin d) (Fin r)) (M : Mat (Fin d) (Fin d)),
      (squareRun k e f U V M).value = objective U V M ∧
      (squareRun k e f U V M).ops ≤ b*(2*b*(7^(k+1)+(2^k)^2)+2*(2^k)^2+1)))
    ∧ (∀ (d r N : ℕ) (e : Inputs (Fin d ⊕ Fin r) (Fin r) (Fin r) ≃ Fin N)
    (p : Program N) (_hp : ComputesTall e p) (X Y : Mat (Fin d) (Fin r)),
(p.run (tallBase e X Y)).ops ≤ 5*p.nodes ∧
    ∀ i j, (p.run (tallBase e X Y)).value.2 (e (.inr (.inl (.inr i,j)))) =
      (Y.transpose * X) i j)
    ∧ (∀ (d r N : ℕ) (e : Inputs (Fin d ⊕ Fin d) (Fin r) (Fin d ⊕ Fin d) ≃ Fin N)
    (p : Program N) (_hp : ComputesTriangular e p)
    (A : Mat (Fin d) (Fin d)) (V : Mat (Fin d) (Fin r)),
(p.run (triangularBase e A V)).ops ≤ 5*p.nodes ∧
    ∀ i j, (p.run (triangularBase e A V)).value.2 (e (.inl (.inr i,j))) =
      (A * V) i j) := by
  sorry
end OMA.S_mo_360383
