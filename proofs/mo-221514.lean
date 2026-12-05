import OMAStatements.S_mo_221514
import Mathlib
open OMA.S_mo_221514
theorem OMA.solution : type_of% @OMA.S_mo_221514.main := by
  intro U _ _ I t
  constructor
  · intro L S p q
    constructor
    · rintro ⟨f,hf,h⟩
      obtain ⟨i,hi⟩ := S.separates f hf
      refine ⟨i, (mul_eq_zero.mp ?_).resolve_right hi⟩
      have H := congrArg (S.coeff i) h
      simp [S.diagonal] at H
      linear_combination H
    · rintro ⟨i,hi⟩
      obtain ⟨f,hf,e⟩ := S.modes i
      refine ⟨f,hf,?_⟩
      simp only [e,map_smul,smul_smul,← add_smul]
      rw [← sq,hi,zero_smul]
  · intro V _ _ d c S a b ha hb
    constructor
    · rintro ⟨u,v,hn,h,k⟩
      have hu : u ≠ 0 := by
        rintro rfl
        have hv : c v = 0 := by simpa using h.symm
        simp [hv,hb] at k
        simp [k] at hn
      obtain ⟨i,hi⟩ := S.separates u hu
      have diag (x : U) : S.coeff i (c (d x)) = t i * S.coeff i x := S.diagonal i x
      have H := congrArg (S.coeff i) h
      have K := congrArg (fun x => S.coeff i (c x)) k
      simp [diag] at H K
      have eq : (t i + a) * (t i + b) = 4 * t i := by
        apply sub_eq_zero.mp
        apply (mul_eq_zero.mp ?_).resolve_right hi
        linear_combination (t i + b) * H + 2 * K
      refine ⟨i, lt_of_le_of_ne (S.nonneg i) ?_,eq⟩
      rintro e
      simp [← e,ha,hb] at eq
    · rintro ⟨i,ht,h⟩
      obtain ⟨u,hu,e⟩ := S.modes i
      change c (d u) = t i • u at e
      let r := (t i + a) / (2 * t i)
      have H : t i + a = 2 * (r * t i) := by dsimp [r]; field_simp [ht.ne']; <;> ring
      have K : r * t i + b * r = 2 := by dsimp [r]; field_simp [ht.ne']; nlinarith
      refine ⟨u,r • d u,Or.inl hu,?_,?_⟩ <;> simp only [map_smul,e,smul_smul,← add_smul,H,K]
