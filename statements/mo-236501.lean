import Mathlib

/-!
# Intrinsic orders on reflections of the A₂ Coxeter interval
Source: https://mathoverflow.net/questions/236501
Credit: @Venkat-RJ (Venkateshwar Reddy Jambula, with Codex assistance).

Jeanne Scott asks whether the positive-root order can be constructed on the
reflections using only the Coxeter element, and clarifies that the ideal
structure should come exclusively from the Coxeter interval. Any construction
on those data must be invariant under automorphisms preserving the data.

The case S₃ with c=(123) is an obstruction. The interval consists of 1, c
and the three transpositions. Conjugation by c preserves the interval and
cycles the three reflections. Every invariant partial order on them therefore
has eight ideals. The actual positive roots e₀-e₁,e₁-e₂,e₀-e₂ have five
ideals in coordinatewise simple-root order. The final clause also exhibits
the positive-root order when a simple generating system is distinguished.
The two readings distinguish intrinsic reconstruction from arbitrary labeling.
-/

namespace OMA.S_mo_236501

abbrev Index := Fin 3

abbrev W := Equiv.Perm Index

def simple₁ : W := Equiv.swap 0 1

def simple₂ : W := Equiv.swap 1 2

def coxeter : W := simple₁ * simple₂

def reflection : Index → W := ![simple₁,simple₂,Equiv.swap 2 0]

def conjugate (w : W) : W := coxeter * w * coxeter⁻¹

def refls : Finset W := {simple₁,simple₂,Equiv.swap 2 0}

def length (w : W) : ℕ := if w=1 then 0 else if w∈refls then 1 else 2

def below (u v : W) : Prop := length u + length (u⁻¹*v) = length v

instance : DecidableRel below := fun u v => inferInstanceAs (Decidable (length u + length (u⁻¹*v) = length v))

def root : Index → ℕ × ℕ := ![(1,0),(0,1),(1,1)]

def rootLE (i j : Index) : Prop := (root i).1 ≤ (root j).1 ∧ (root i).2 ≤ (root j).2

instance : DecidableRel rootLE := fun i j => inferInstanceAs (Decidable ((root i).1 ≤ (root j).1 ∧ (root i).2 ≤ (root j).2))

def Ideal (R : Index → Index → Prop) (s : Finset Index) : Prop :=
  ∀ a b, R a b → b ∈ s → a ∈ s

instance (R : Index → Index → Prop) [DecidableRel R] (s : Finset Index) : Decidable (Ideal R s) :=
  inferInstanceAs (Decidable (∀ a b, R a b → b ∈ s → a ∈ s))

def ideals (R : Index → Index → Prop) [DecidableRel R] : Finset (Finset Index) :=
  Finset.univ.filter (Ideal R)

def difference (i j k : Index) : ℤ := (if k=i then 1 else 0) - (if k=j then 1 else 0)

def expand (p : ℕ × ℕ) : Index → ℤ := ![(p.1:ℤ),(p.2:ℤ)-p.1,-(p.2:ℤ)]

def Intrinsic (R : W → W → Prop) : Prop :=
  (∀ a ∈ refls, R a a) ∧
  (∀ a ∈ refls, ∀ b ∈ refls, ∀ d ∈ refls, R a b → R b d → R a d) ∧
  (∀ a ∈ refls, ∀ b ∈ refls, R a b → R b a → a=b) ∧
  (∀ a ∈ refls, ∀ b ∈ refls, R a b → R (conjugate a) (conjugate b))

def onIndices (R : W → W → Prop) (a b : Index) : Prop := R (reflection a) (reflection b)

instance (R : W → W → Prop) [d : DecidableRel R] : DecidableRel (onIndices R) :=
  fun a b => d (reflection a) (reflection b)

def labeled (u v : W) : Prop := ∃ i j, reflection i=u ∧ reflection j=v ∧ rootLE i j

instance : DecidableRel labeled := fun u v =>
  inferInstanceAs (Decidable (∃ i j, reflection i=u ∧ reflection j=v ∧ rootLE i j))

noncomputable def idealCount (R : Index → Index → Prop) : ℕ := by
  classical
  exact (ideals R).card

theorem main :
    (∀ w : W, below 1 w ∧ below w coxeter ↔ w=1 ∨ w∈refls ∨ w=coxeter) ∧
    (∀ R : W → W → Prop, Intrinsic R → idealCount (onIndices R) = 8) ∧
    idealCount rootLE = 5 ∧
    (∀ i j, onIndices labeled i j ↔ rootLE i j) ∧ ¬ Intrinsic labeled := by
  sorry

end OMA.S_mo_236501
