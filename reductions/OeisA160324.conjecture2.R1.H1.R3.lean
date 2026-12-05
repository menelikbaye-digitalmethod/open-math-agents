import OMAReductions.R_OeisA160324_conjecture2_R1
import Mathlib.Tactic

/-!
Mixing all three coordinates of the norm 24*x^2+r^2+3*s^2 gives a
dilation-13 correction from signed to natural polygonal indices.
Strong induction removes the full progression n=28 modulo 169.
The remaining hypotheses retain dimension three off that progression
and the separate dimensions four through six.

The binary-sector approach and polygonal conversions were shared by
davidNbreslauer in team notes 479727, 479734, 479737, and 479738.
The ternary matrices and their four congruence-sector covers are new here.
No unmerged reduction or external signed-universality theorem is assumed.
-/

namespace OMA.R_OeisA160324_conjecture2_R1_H1_R3


lemma integral_lift (x r s A R S : ℤ)
    (hN : 24*A^2 + R^2 + 3*S^2 = 4*169*(24*x^2+r^2+3*s^2))
    (hR : 0 ≤ R) (hS : 0 ≤ S)
    (divA : A%2=0) (divR : (R+2)%12=0) (divS : (S+2)%8=0) :
    ∃ X Y Z : ℕ, 24*(X:ℤ)^2+(6*(Y:ℤ)-1)^2+3*(4*(Z:ℤ)-1)^2 =
      169*(24*x^2+r^2+3*s^2) := by
  let u := A/2
  let v := (R+2)/12
  let w := (S+2)/8
  have eqA : 2*u=A := by dsimp [u]; omega
  have eqR : 2*(6*v-1)=R := by dsimp [v]; omega
  have eqS : 2*(4*w-1)=S := by dsimp [w]; omega
  have hv : 0≤v := by dsimp [v]; omega
  have hw : 0≤w := by dsimp [w]; omega
  refine ⟨u.natAbs,v.toNat,w.toNat,?_⟩
  rw [Int.natCast_natAbs,sq_abs,Int.toNat_of_nonneg hv,Int.toNat_of_nonneg hw]
  rw [←eqA,←eqR,←eqS] at hN
  nlinarith only [hN]

private lemma sector_0 (x y z : ℤ) (hx : 0≤x)
    (hres : (y+2*z)%4=0) :
    ∃ X Y Z : ℕ, 24*(X:ℤ)^2+(6*(Y:ℤ)-1)^2+3*(4*(Z:ℤ)-1)^2 =
      169*(24*x^2+(6*y-1)^2+3*(4*z-1)^2) := by
  let r := 6*y-1
  let s := 4*z-1
  have cover : (0≤((96)*x+(17)*r+(-3)*s) ∧ 0≤((48)*x+(-11)*r+(5)*s)) ∨
      (0≤((120)*x+(8)*r+(-6)*s) ∧ 0≤((-24)*x+(14)*r+(-4)*s)) ∨
      (0≤((120)*x+(-7)*r+(9)*s) ∧ 0≤((-24)*x+(-9)*r+(19)*s)) ∨
      (0≤((0)*x+(-1)*r+(-45)*s) ∧ 0≤((0)*x+(-15)*r+(1)*s)) := by dsimp [r,s]; omega
  rcases cover with h|h|h|h
  · apply integral_lift x r s ((-2)*x+(1)*r+(9)*s) ((96)*x+(17)*r+(-3)*s) ((48)*x+(-11)*r+(5)*s)
      (by ring) h.1 h.2 <;> dsimp [r,s] at * <;> omega
  · apply integral_lift x r s ((-2)*x+(-1)*r+(-9)*s) ((120)*x+(8)*r+(-6)*s) ((-24)*x+(14)*r+(-4)*s)
      (by ring) h.1 h.2 <;> dsimp [r,s] at * <;> omega
  · apply integral_lift x r s ((-2)*x+(-4)*r+(-6)*s) ((120)*x+(-7)*r+(9)*s) ((-24)*x+(-9)*r+(19)*s)
      (by ring) h.1 h.2 <;> dsimp [r,s] at * <;> omega
  · apply integral_lift x r s ((-26)*x+(0)*r+(0)*s) ((0)*x+(-1)*r+(-45)*s) ((0)*x+(-15)*r+(1)*s)
      (by ring) h.1 h.2 <;> dsimp [r,s] at * <;> omega

private lemma sector_1 (x y z : ℤ) (hx : 0≤x)
    (hres : (y+2*z)%4=1) :
    ∃ X Y Z : ℕ, 24*(X:ℤ)^2+(6*(Y:ℤ)-1)^2+3*(4*(Z:ℤ)-1)^2 =
      169*(24*x^2+(6*y-1)^2+3*(4*z-1)^2) := by
  let r := 6*y-1
  let s := 4*z-1
  have cover : (0≤((96)*x+(17)*r+(3)*s) ∧ 0≤((48)*x+(-11)*r+(-5)*s)) ∨
      (0≤((-24)*x+(8)*r+(42)*s) ∧ 0≤((72)*x+(2)*r+(4)*s)) ∨
      (0≤((120)*x+(-1)*r+(-15)*s) ∧ 0≤((-24)*x+(-5)*r+(-23)*s)) ∨
      (0≤((0)*x+(-1)*r+(45)*s) ∧ 0≤((0)*x+(-15)*r+(-1)*s)) ∨
      (0≤((-24)*x+(8)*r+(-42)*s) ∧ 0≤((72)*x+(2)*r+(-4)*s)) := by dsimp [r,s]; omega
  rcases cover with h|h|h|h|h
  · apply integral_lift x r s ((-2)*x+(1)*r+(-9)*s) ((96)*x+(17)*r+(3)*s) ((48)*x+(-11)*r+(-5)*s)
      (by ring) h.1 h.2 <;> dsimp [r,s] at * <;> omega
  · apply integral_lift x r s ((-2)*x+(5)*r+(-3)*s) ((-24)*x+(8)*r+(42)*s) ((72)*x+(2)*r+(4)*s)
      (by ring) h.1 h.2 <;> dsimp [r,s] at * <;> omega
  · apply integral_lift x r s ((-2)*x+(5)*r+(-3)*s) ((120)*x+(-1)*r+(-15)*s) ((-24)*x+(-5)*r+(-23)*s)
      (by ring) h.1 h.2 <;> dsimp [r,s] at * <;> omega
  · apply integral_lift x r s ((-26)*x+(0)*r+(0)*s) ((0)*x+(-1)*r+(45)*s) ((0)*x+(-15)*r+(-1)*s)
      (by ring) h.1 h.2 <;> dsimp [r,s] at * <;> omega
  · apply integral_lift x r s ((-2)*x+(5)*r+(3)*s) ((-24)*x+(8)*r+(-42)*s) ((72)*x+(2)*r+(-4)*s)
      (by ring) h.1 h.2 <;> dsimp [r,s] at * <;> omega

private lemma sector_2 (x y z : ℤ) (hx : 0≤x)
    (hres : (y+2*z)%4=2) :
    ∃ X Y Z : ℕ, 24*(X:ℤ)^2+(6*(Y:ℤ)-1)^2+3*(4*(Z:ℤ)-1)^2 =
      169*(24*x^2+(6*y-1)^2+3*(4*z-1)^2) := by
  let r := 6*y-1
  let s := 4*z-1
  have cover : (0≤((96)*x+(-10)*r+(24)*s) ∧ 0≤((48)*x+(8)*r+(-14)*s)) ∨
      (0≤((-24)*x+(17)*r+(33)*s) ∧ 0≤((72)*x+(1)*r+(5)*s)) ∨
      (0≤((96)*x+(-10)*r+(-24)*s) ∧ 0≤((-48)*x+(-8)*r+(-14)*s)) ∨
      (0≤((0)*x+(-1)*r+(-45)*s) ∧ 0≤((0)*x+(15)*r+(-1)*s)) ∨
      (0≤((0)*x+(-13)*r+(39)*s) ∧ 0≤((0)*x+(-13)*r+(-13)*s)) := by dsimp [r,s]; omega
  rcases cover with h|h|h|h|h
  · apply integral_lift x r s ((-2)*x+(4)*r+(6)*s) ((96)*x+(-10)*r+(24)*s) ((48)*x+(8)*r+(-14)*s)
      (by ring) h.1 h.2 <;> dsimp [r,s] at * <;> omega
  · apply integral_lift x r s ((-2)*x+(-4)*r+(6)*s) ((-24)*x+(17)*r+(33)*s) ((72)*x+(1)*r+(5)*s)
      (by ring) h.1 h.2 <;> dsimp [r,s] at * <;> omega
  · apply integral_lift x r s ((-2)*x+(4)*r+(-6)*s) ((96)*x+(-10)*r+(-24)*s) ((-48)*x+(-8)*r+(-14)*s)
      (by ring) h.1 h.2 <;> dsimp [r,s] at * <;> omega
  · apply integral_lift x r s ((-26)*x+(0)*r+(0)*s) ((0)*x+(-1)*r+(-45)*s) ((0)*x+(15)*r+(-1)*s)
      (by ring) h.1 h.2 <;> dsimp [r,s] at * <;> omega
  · apply integral_lift x r s ((-26)*x+(0)*r+(0)*s) ((0)*x+(-13)*r+(39)*s) ((0)*x+(-13)*r+(-13)*s)
      (by ring) h.1 h.2 <;> dsimp [r,s] at * <;> omega

private lemma sector_3 (x y z : ℤ) (hx : 0≤x)
    (hres : (y+2*z)%4=3) :
    ∃ X Y Z : ℕ, 24*(X:ℤ)^2+(6*(Y:ℤ)-1)^2+3*(4*(Z:ℤ)-1)^2 =
      169*(24*x^2+(6*y-1)^2+3*(4*z-1)^2) := by
  let r := 6*y-1
  let s := 4*z-1
  have cover : (0≤((96)*x+(-10)*r+(24)*s) ∧ 0≤((48)*x+(8)*r+(-14)*s)) ∨
      (0≤((-24)*x+(-25)*r+(9)*s) ∧ 0≤((72)*x+(-3)*r+(-1)*s)) ∨
      (0≤((-24)*x+(17)*r+(-33)*s) ∧ 0≤((72)*x+(1)*r+(-5)*s)) ∨
      (0≤((-24)*x+(8)*r+(42)*s) ∧ 0≤((72)*x+(2)*r+(4)*s)) := by dsimp [r,s]; omega
  rcases cover with h|h|h|h
  · apply integral_lift x r s ((-2)*x+(4)*r+(6)*s) ((96)*x+(-10)*r+(24)*s) ((48)*x+(8)*r+(-14)*s)
      (by ring) h.1 h.2 <;> dsimp [r,s] at * <;> omega
  · apply integral_lift x r s ((-2)*x+(-1)*r+(-9)*s) ((-24)*x+(-25)*r+(9)*s) ((72)*x+(-3)*r+(-1)*s)
      (by ring) h.1 h.2 <;> dsimp [r,s] at * <;> omega
  · apply integral_lift x r s ((-2)*x+(-4)*r+(-6)*s) ((-24)*x+(17)*r+(-33)*s) ((72)*x+(1)*r+(-5)*s)
      (by ring) h.1 h.2 <;> dsimp [r,s] at * <;> omega
  · apply integral_lift x r s ((-2)*x+(5)*r+(-3)*s) ((-24)*x+(8)*r+(42)*s) ((72)*x+(2)*r+(4)*s)
      (by ring) h.1 h.2 <;> dsimp [r,s] at * <;> omega

theorem ternary_lift_13 (x y z : ℤ) :
    ∃ X Y Z : ℕ, 24*(X:ℤ)^2+(6*(Y:ℤ)-1)^2+3*(4*(Z:ℤ)-1)^2 =
      169*(24*x^2+(6*y-1)^2+3*(4*z-1)^2) := by
  have hres : (y+2*z)%4=0 ∨ (y+2*z)%4=1 ∨ (y+2*z)%4=2 ∨ (y+2*z)%4=3 := by omega
  have h : ∃ X Y Z : ℕ, 24*(X:ℤ)^2+(6*(Y:ℤ)-1)^2+3*(4*(Z:ℤ)-1)^2 =
      169*(24*|x|^2+(6*y-1)^2+3*(4*z-1)^2) := by
    rcases hres with hres|hres|hres|hres
    · exact sector_0 |x| y z (abs_nonneg x) hres
    · exact sector_1 |x| y z (abs_nonneg x) hres
    · exact sector_2 |x| y z (abs_nonneg x) hres
    · exact sector_3 |x| y z (abs_nonneg x) hres
  simpa only [sq_abs] using h

theorem signed_lift_169 (n : ℕ) (x y z : ℤ)
    (ht : 2*(n:ℤ)=2*x^2+(3*y^2-y)+2*(2*z^2-z)) :
    ∃ X Y Z : ℕ, 2*(169*(n:ℤ)+28)=
      2*(X:ℤ)^2+(3*(Y:ℤ)^2-Y)+2*(2*(Z:ℤ)^2-Z) := by
  obtain ⟨X,Y,Z,h⟩ := ternary_lift_13 x y z
  refine ⟨X,Y,Z,?_⟩
  nlinarith only [h,ht]

open OeisA160324

-- The polygonal-number conversions follow team note 479734 by davidNbreslauer.
lemma twice_poly (c v : ℕ) :
    2*(polygonalNumber (c+2) v : ℕ) = c*(v*(v-1))+2*v := by
  obtain ⟨a,ha⟩ := Nat.two_dvd_mul_sub_one v
  simp [polygonalNumber,ha]
  ring

lemma twice_cast (c v : ℕ) :
    2*(polygonalNumber (c+2) v : ℤ) = (c:ℤ)*(v:ℤ)*((v:ℤ)-1)+2*v := by
  have e := congrArg (fun a : ℕ => (a:ℤ)) (twice_poly c v)
  cases v <;> push_cast at * <;> simp at * <;> nlinarith

lemma progression_169 (n : ℕ) (x y z : ℤ)
    (ht : 2*(n:ℤ)=2*x^2+(3*y^2-y)+2*(2*z^2-z)) :
    ∃ w : Fin 3 → ℕ, 169*n+28 =
      ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) := by
  obtain ⟨X,Y,Z,e⟩ := signed_lift_169 n x y z ht
  refine ⟨![X,Y,Z],?_⟩
  rw [Fin.sum_univ_three]
  change 169*n+28 = polygonalNumber 4 X+polygonalNumber 5 Y+polygonalNumber 6 Z
  have h4 := twice_cast 2 X
  have h5 := twice_cast 3 Y
  have h6 := twice_cast 4 Z
  norm_num1 at h4 h5 h6
  zify
  nlinarith only [h4,h5,h6,e]

lemma natural_lift_169 {n : ℕ}
    (h : ∃ w : Fin 3 → ℕ, n = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i)) :
    ∃ w : Fin 3 → ℕ, 169*n+28 =
      ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) := by
  obtain ⟨w,ew⟩ := h
  rw [Fin.sum_univ_three] at ew
  let X := w 0
  let Y := w 1
  let Z := w 2
  change n = polygonalNumber 4 X+polygonalNumber 5 Y+polygonalNumber 6 Z at ew
  apply progression_169 n X Y Z
  have h4 := twice_cast 2 X
  have h5 := twice_cast 3 Y
  have h6 := twice_cast 4 Z
  norm_num1 at h4 h5 h6
  zify at ew
  nlinarith only [h4,h5,h6,ew]

/-- Dimension three away from the progression removed by the ternary construction. -/
def H1 : Prop :=
  ∀ n : ℕ, n%169 ≠ 28 →
    ∃ w : Fin 3 → ℕ, n = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i)

/-- The separate dimensions four through six. -/
def H2 : Prop :=
  ∀ m : ℕ, 4 ≤ m → m < 7 → ∀ n : ℕ,
    ∃ w : Fin m → ℕ, n = ∑ i : Fin m, polygonalNumber (m+(i:ℕ)+1) (w i)

theorem main : H1 → H2 → OMA.R_OeisA160324_conjecture2_R1.H1 := by
  intro rest higher m hm hm' n
  by_cases hthree : m=3
  · subst m
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hr : n%169=28
      · have he := Nat.mod_add_div n 169
        rw [hr] at he
        have hsmall : n/169 < n := by omega
        have h := natural_lift_169 (ih (n/169) hsmall)
        have heq : 169*(n/169)+28=n := by omega
        rw [heq] at h
        exact h
      · exact rest n hr
  · exact higher m (by omega) hm' n

end OMA.R_OeisA160324_conjecture2_R1_H1_R3
