import OMAStatements.S_oeis_a399358
import Mathlib

/-! Write a=84t+7, p=a²-a+1 and q=a²-3a+3. The following separates a
prime-pair problem from a binomial congruence; neither hypothesis refers
to elliptic curves. The elementary curve identities are uniform in p.
The modulus p and the orbit count modulo 3 determine the exact order. -/
namespace OMA.R_oeis_a399358_R1
open OMA.S_oeis_a399358

def H1 : Prop := ∀ B : ℕ, ∃ t : ℕ, B < t ∧
  (7056*t^2+1092*t+43).Prime ∧ (7056*t^2+924*t+31).Prime

def H2 : Prop := ∀ t : ℕ, let p := 7056*t^2+1092*t+43
  p.Prime → Nat.ModEq p ((Nat.choose ((p-1)/2) ((p-1)/3))*7^((p-1)/6)) (168*t+13)

def H3 : Prop := ∀ p : ℕ, p.Prime → p%6=1 → 3 < p →
  Nat.ModEq p (pointCount p + (Nat.choose ((p-1)/2) ((p-1)/3))*7^((p-1)/6)) 1

def H4 : Prop := ∀ p : ℕ, p.Prime → p%84=43 →
  pointCount p ≤ 2*p+1 ∧ pointCount p%3=1

theorem recover (p q N : ℕ) (big : 3<p) (small : q<p)
    (p3 : p%3=1) (q3 : q%3=1) (n3 : N%3=1) (size : N≤2*p+1)
    (h : Nat.ModEq p N q) : N=q := by
  have modp : N%p=q := by simpa only [Nat.ModEq,Nat.mod_eq_of_lt small] using h
  have klt : N/p < 3 := (Nat.div_lt_iff_lt_mul (by omega : 0<p)).mpr (by omega)
  have E := Nat.mod_add_div N p
  rw [modp] at E
  have smallCases (j : ℕ) (hj : j<3) : j=0 ∨ j=1 ∨ j=2 := by omega
  have cases := smallCases (N/p) klt
  rcases cases with k|k|k <;> rw [k] at E <;> omega

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a399358.main := by
  intro pairs binomial hw orbit
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨t,large,pt,qt⟩ := pairs B
  let p := 7056*t^2+1092*t+43
  let q := 7056*t^2+924*t+31
  let z := (Nat.choose ((p-1)/2) ((p-1)/3))*7^((p-1)/6)
  let L := 168*t+13
  have eqn : q+L=p+1 := by dsimp [p,q,L]; ring
  have big : 3<p := by dsimp [p]; omega
  have res : p%84=43 := by dsimp [p]; omega
  have p3 : p%3=1 := by dsimp [p]; omega
  have q3 : q%3=1 := by dsimp [q]; omega
  have h1 : Nat.ModEq p z L := binomial t pt
  have h2 : Nat.ModEq p (pointCount p+z) 1 := hw p pt (by dsimp [p]; omega) big
  have h3 : Nat.ModEq p (q+L) 1 := by
    rw [eqn]
    exact Nat.modulus_add_modEq_iff.mpr Nat.ModEq.rfl
  have h4 := h1.add_right_cancel (h2.trans h3.symm)
  obtain ⟨size,n3⟩ := orbit p pt res
  have eq := recover p q (pointCount p) big (by dsimp [p,q]; omega) p3 q3 n3 size h4
  refine ⟨p,⟨pt,big,by dsimp [p]; omega,?_⟩,by dsimp [p]; omega⟩
  rwa [eq]

end OMA.R_oeis_a399358_R1
