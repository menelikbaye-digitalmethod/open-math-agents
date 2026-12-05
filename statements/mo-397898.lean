import Mathlib
/-! # Projective planes over algebraically closed fields
https://mathoverflow.net/questions/397898

Use an affine grid: label the two pencils of coordinate parallels by the
same labels using the diagonal, with origin and unit marked. `g` is the
intersection grid and `d` the diagonal's point at infinity.
-/
namespace OMA.S_mo_397898
inductive Pt (K : Type*)
| aff (x y : K) | dir (m : K) | vert
inductive Ln (K : Type*)
| graph (m b : K) | vert (c : K) | infinity

def on {K : Type*} [Field K] : Pt K → Ln K → Prop
| .aff x y, .graph m b => y = m*x+b
| .aff x _, .vert c => x = c
| .dir s, .graph m _ => s = m
| .vert, .vert _ | .vert, .infinity | .dir _, .infinity => True
| _, _ => False

def triple {P L : Type*} (I : P → L → Prop) (p q r : P) := ∃ l, I p l ∧ I q l ∧ I r l

def steps {A P L : Type*} (I : P → L → Prop) (g : A → A → P) (d : P) (z u x : A) : List A → A → Prop
| [], v => v = u
| b :: bs, v => ∃ t w, steps I g d z u x bs t ∧ triple I (g z z) (g u t) (g x w) ∧ triple I d (g z b) (g w v)

def test {A P L : Type*} (I : P → L → Prop) (g : A → A → P) (d : P) (z u : A) := ∀ (b : A) (bs : List A), ∃ x, steps I g d z u x (b :: bs) z

theorem main : ∀ (K : Type*) [Field K], IsAlgClosed K ↔ test (on (K := K)) Pt.aff (.dir 1) 0 1 := by sorry
end OMA.S_mo_397898
