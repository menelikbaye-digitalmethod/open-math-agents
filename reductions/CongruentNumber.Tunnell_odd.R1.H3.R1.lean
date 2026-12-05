import OMAReductions.R_CongruentNumber_Tunnell_odd_R1
import Mathlib

/-! For odd squarefree twists the central value of the actual L-series vanishes
exactly when a finite Jacobi-weighted sum of Gaussian modular symbols vanishes.
The table is determined by two elementary row operations on integer matrices
with determinant one. This converts the positive-sign comparison into a
question about finite sums and ternary representations. For residues 5 and 7
the registered central value and the signed count both vanish independently.
The conductor-32 eta form and its transformations use @ysanatomic's merged
Tunnell developments (#1189, #1240, #1485, #8470). -/
namespace OMA.R_CongruentNumber_Tunnell_odd_R1_H3_R1
noncomputable section
open scoped Classical

/-- Both vanishing statements on the two odd negative-sign classes. -/
def H1 : Prop := ∀ n:ℕ, Squarefree n → (n%8=5 ∨ n%8=7) →
  ∃ L:ℂ→ℂ, Differentiable ℂ L ∧
      (∀ s:ℂ, 2<s.re → L s=(⟨0,0,0,-(n:ℚ)^2,0⟩:WeierstrassCurve ℚ).LSeries s) ∧
    L 1=0 ∧ 2*(CongruentNumber.A n).ncard=(CongruentNumber.B n).ncard

/-- The Gaussian modular-symbol table and its central-value test.
The two recurrences determine the table on every admissible matrix by
the Euclidean algorithm. The numerical test sums over the units modulo n. -/
def H2 : Prop := ∃ M:ℤ→ℤ→ℤ→ℤ→ℂ, ((∀ a b d:ℤ, a*d=1 → M a b 0 d=Complex.I^(b*d)) ∧
    ∀ a b c d:ℤ, a*d-2*b*c=1 → ∀ j:ℤ,
      M (a+2*j*c) (b+j*d) c d=Complex.I^j*M a b c d ∧
      M a b (c+j*a) (d+2*j*b)=1+Complex.I^(-j)*(M a b c d-1)) ∧
  ∀ n:ℕ, ∀ hs:Squarefree n, Odd n →
    letI : NeZero n := ⟨hs.ne_zero⟩
    ∃ L:ℂ→ℂ, Differentiable ℂ L ∧
      (∀ s:ℂ, 2<s.re → L s=(⟨0,0,0,-(n:ℚ)^2,0⟩:WeierstrassCurve ℚ).LSeries s) ∧
      (L 1=0 ↔ (∑ u:(ZMod n)ˣ, let a := (u:ZMod n).val
        (jacobiSym (a:ℤ) n:ℂ)*M (Nat.gcdA n (8*a)) (4*(a:ℤ)) (-(Nat.gcdB n (8*a))) n)=0)

/-- The finite arithmetic comparison on the positive-sign twists. -/
def H3 : Prop := ∀ M:ℤ→ℤ→ℤ→ℤ→ℂ, ((∀ a b d:ℤ, a*d=1 → M a b 0 d=Complex.I^(b*d)) ∧
    ∀ a b c d:ℤ, a*d-2*b*c=1 → ∀ j:ℤ,
      M (a+2*j*c) (b+j*d) c d=Complex.I^j*M a b c d ∧
      M a b (c+j*a) (d+2*j*b)=1+Complex.I^(-j)*(M a b c d-1)) →
  ∀ n:ℕ, ∀ hs:Squarefree n, (n%8=1 ∨ n%8=3) →
    letI : NeZero n := ⟨hs.ne_zero⟩
    ((∑ u:(ZMod n)ˣ, let a := (u:ZMod n).val
        (jacobiSym (a:ℤ) n:ℂ)*M (Nat.gcdA n (8*a)) (4*(a:ℤ)) (-(Nat.gcdB n (8*a))) n)=0 ↔ 2*(CongruentNumber.A n).ncard=(CongruentNumber.B n).ncard)

theorem main : H1 → H2 → H3 → OMA.R_CongruentNumber_Tunnell_odd_R1.H3 := by
  intro h₁ h₂ h₃ n hs ho
  letI : NeZero n := ⟨hs.ne_zero⟩
  let D : ℂ := 2*((CongruentNumber.A n).ncard:ℂ)-(CongruentNumber.B n).ncard
  have hcount : D=0 ↔ 2*(CongruentNumber.A n).ncard=(CongruentNumber.B n).ncard := by
    change ((2:ℂ)*_ - _=0) ↔ _
    rw [sub_eq_zero]
    exact_mod_cast Iff.rfl
  by_cases hn : n%8=5 ∨ n%8=7
  · obtain ⟨L,hL,hc,hz,hb⟩ := h₁ n hs hn
    refine ⟨L,1,hL,hc,one_ne_zero,?_⟩
    change L 1=1*D^2
    simp [hz,hcount.mpr hb]
  obtain ⟨M,hm,ha⟩ := h₂
  obtain ⟨L,hL,hc,hv⟩ := ha n hs ho
  have hn' : n%8=1 ∨ n%8=3 := by have := Nat.odd_iff.mp ho; omega
  have he : L 1=0 ↔ D=0 := hv.trans ((h₃ M hm n hs hn').trans hcount.symm)
  by_cases h : D=0
  · refine ⟨L,1,hL,hc,one_ne_zero,?_⟩
    change L 1=1*D^2
    simp [h,he.mpr h]
  · exact ⟨L,L 1/D^2,hL,hc,div_ne_zero (mt he.mp h) (pow_ne_zero _ h),
      (div_mul_cancel₀ _ (pow_ne_zero _ h)).symm⟩
end
end OMA.R_CongruentNumber_Tunnell_odd_R1_H3_R1
