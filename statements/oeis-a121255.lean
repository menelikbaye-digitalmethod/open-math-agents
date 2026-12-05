import Mathlib

/-!
# Conjugated 10-circuits in the periodic naphthalene strip
Source: https://oeis.org/A121255 , with the nanotube geometry from
Lukovits et al., https://doi.org/10.1021/ci034240k (Table 2).
Each transverse cut records the two rail occupancies of each of two perfect
matchings. Each successive rail pair has lengths one and three, then three
and one. The rung is forced by covering its two vertices once. Closed walks
on this fixed labelled strip enumerate ordered matching pairs by their
symmetric-difference length; at six and ten, it is one alternating cycle.
The origin n=0 extends the positive-index count by zero at those lengths.
The series identity clears its denominator.
-/

namespace OMA.S_oeis_a121255

open Finset

abbrev Rail := Fin 4

abbrev Pair := Fin 16

abbrev Degree := Fin 11

def upper (i : Rail) : Bool := i.val%2==1

def lower (i : Rail) : Bool := i.val/2==1

def outgoing (i : Rail) : List Rail :=
  if i=0 then [0,3] else [⟨3-i.val,by omega⟩]

def valid (i j : Rail) (rung : Bool) : Prop :=
  (upper i).toNat + (upper j).toNat + rung.toNat=1 ∧
  (lower i).toNat + (lower j).toNat + rung.toNat=1

def pair (a b : Rail) : Pair := ⟨4*a.val+b.val,by omega⟩

def first (s : Pair) : Rail := ⟨s.val/4,by omega⟩

def second (s : Pair) : Rail := ⟨s.val%4,by omega⟩

def rung (i j : Rail) : Bool := i==0 && j==0

def cost (phase : Bool) (a b c d : Rail) : ℕ :=
  (rung a c != rung b d).toNat +
    (upper c != upper d).toNat * (if phase then 3 else 1) +
    (lower c != lower d).toNat * (if phase then 1 else 3)

def slice (phase : Bool) (s : Pair) : List (Pair × ℕ) :=
  (outgoing (first s)).flatMap fun c =>
    (outgoing (second s)).map fun d => (pair c d,cost phase (first s) (second s) c d)

def unitSteps (s : Pair) : List (Pair × ℕ) :=
  (slice false s).flatMap fun u => (slice true u.1).map fun v => (v.1,u.2+v.2)

def walks (n : ℕ) (s : Pair) : List (Pair × ℕ) :=
  match n with
  | 0 => [(s,0)]
  | n+1 => (unitSteps s).flatMap fun u => (walks n u.1).map fun v => (v.1,u.2+v.2)

def circuits (n d : ℕ) : ℤ :=
  ∑ s : Pair,((walks n s).count (s,d):ℤ)

def difference (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  f (n+4)-6*f (n+3)+11*f (n+2)-6*f (n+1)+f n

def stride (r n : ℕ) : ℤ := Nat.fib (2*n+r)

def formula (r : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => 4*(n+1:ℤ)*stride r n

def weightedFib (n : ℕ) : ℕ := ∑ k∈range (n+1),n.choose k*k*Nat.fib k

open PowerSeries

abbrev S := PowerSeries ℤ

noncomputable def series (d : ℕ) : S := PowerSeries.mk (fun n => circuits n d)

theorem main :
    (∀ n : ℕ,difference (fun m => circuits m 10) n=0) ∧
    (series 10*(1-3*X+X^2)^2=4*X^2*(2-3*X)) ∧
    ((fun n => circuits n 10)=formula 0) := by
  sorry

end OMA.S_oeis_a121255
