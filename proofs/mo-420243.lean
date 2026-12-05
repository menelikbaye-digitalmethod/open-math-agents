import OMAStatements.S_mo_420243
import Mathlib
open OMA.S_mo_420243
 theorem OMA.solution : type_of% @OMA.S_mo_420243.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c z w h hz
    have hn : z-a ≠ 0 := sub_ne_zero.mpr hz
    dsimp [cubic] at h
    dsimp [quartic, X, Y, Z, W]
    constructor
    · field_simp [hn]
      linear_combination (-256*(z-a)^3)*h
    constructor <;> field_simp [hn] <;> ring
  · intro a b c x y h hn
    dsimp [quartic] at h
    have hz : Z a x y ≠ a := by
      dsimp [Z]
      intro he
      apply hn
      linear_combination 2*he
    have hn' := sub_ne_zero.mpr hz
    refine ⟨?_, hz, ?_, ?_⟩
    · dsimp [cubic, Z, W]
      linear_combination ((y-x^2+3*a)/2)*h
    · unfold X
      field_simp [hn']
      unfold W Z
      ring
    · unfold Y
      field_simp [hn']
      unfold W Z
      ring
  · intro a b c z w dz dw h hz ht
    have hn : z-a ≠ 0 := sub_ne_zero.mpr hz
    dsimp [cubic] at h
    dsimp [Y]
    field_simp [hn]
    linear_combination 2*(z-a)*ht - 2*dz*h
  · intro a b c z w h hz hw
    unfold X
    field_simp [sub_ne_zero.mpr hz, hw]
    unfold cubic at h
    linear_combination h
  · intro a b c x y h hx
    dsimp
    constructor
    · unfold quartic at h
      field_simp [hx]
      linear_combination h
    · intro dx
      by_cases hy : y=0
      · simp [hy]
      · field_simp [hx, hy]
  · intro a b c
    simp [H]
    have h : HasDerivAt (fun t : ℂ => t^2-c*t^4) (2*(0:ℂ)^1*1-c*(4*(0:ℂ)^3*1)) 0 :=
      ((hasDerivAt_id (0:ℂ)).pow 2).sub (((hasDerivAt_id (0:ℂ)).pow 4).const_mul c)
    simpa using h.deriv
