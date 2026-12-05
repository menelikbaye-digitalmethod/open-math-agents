import Mathlib

namespace OMA.S_oeis_a063909

/-- The graph of an increasing sequence can be finite. There is no default
value beyond the final term. -/
abbrev Stream := ℕ → ℕ → Prop

noncomputable def below (P : ℕ → Prop) (x : ℕ) : Finset ℕ := by
  classical exact (Finset.range x).filter P

/-- Read the OEIS sequence with predicate P and original offset o at n+s,
where n is the zero-based index on Sequence Machine. -/
def read (P : ℕ → Prop) (o s : ℕ) : Stream :=
  fun n x => P x ∧ n+s = (below P x).card+o

def mapValues (f : ℕ → ℕ) (S : Stream) : Stream :=
  fun n x => ∃ y, S n y ∧ f y = x

def occurs (S : Stream) (x : ℕ) : Prop := ∃ n, S n x

def selectPrimes (S : Stream) : Stream :=
  read (fun x => Nat.Prime x ∧ occurs S x) 0 0

def intersect (S T : Stream) : Stream :=
  read (fun x => occurs S x ∧ occurs T x) 0 0

def target (p : ℕ) := p.Prime ∧ (2*p-5).Prime
def a145471 (q : ℕ) := q.Prime ∧ ∃ p : ℕ, 2*p=q+5 ∧ p.Prime
def a145487 (k : ℕ) := (6*k+5).Prime ∧ (12*k+5).Prime
def a089255 (p : ℕ) := p%2=1 ∧ (2*p-5).Prime
def a119681 (u : ℕ) := u%2=1 ∧ (2*u-1).Prime
def a005098 (k : ℕ) := (4*k+1).Prime
def a002144 (q : ℕ) := q.Prime ∧ q%4=1
def a042988 (p : ℕ) := p.Prime ∧ p%7≠6
def a003627 (p : ℕ) := p.Prime ∧ p%3=2
def a007528 (p : ℕ) := p.Prime ∧ p%6=5
def cubePrimes (a p : ℕ) := p.Prime ∧ ∃ x : ZMod p, x^3=(a : ZMod p)

def A : Stream := read target 1 1
def oddInput : Stream := read a089255 1 1

/-- Eleven OEIS cubic solvability sequences, in the order on Sequence Machine:
A040028, A040036, A040044, A040046, A040049, A040054, A040060,
A040062, A040065, A040078, A040083. -/
def parameters : List ℕ := [2,3,5,6,7,10,11,12,13,17,19]

/-- The twenty displayed Sequence Machine equations cited by A063909. -/
def Statement : Prop :=
  A = mapValues (fun q => (q+5)/2) (read a145471 1 1) ∧
  A = mapValues (fun k => 6*k+5) (read a145487 1 1) ∧
  A = selectPrimes oddInput ∧
  A = selectPrimes (mapValues (fun u => u+2) (read a119681 1 1)) ∧
  A = selectPrimes (mapValues (fun k => 2*k+3) (read a005098 1 1)) ∧
  A = selectPrimes (mapValues (fun q => (q+5)/2) (read a002144 1 1)) ∧
  A = intersect oddInput (read a042988 0 0) ∧
  A = intersect (read a003627 1 1) oddInput ∧
  A = intersect (read a007528 1 1) oddInput ∧
  ∀ a ∈ parameters, A = intersect (read (cubePrimes a) 1 1) oddInput

theorem main : Statement := by sorry

end OMA.S_oeis_a063909
