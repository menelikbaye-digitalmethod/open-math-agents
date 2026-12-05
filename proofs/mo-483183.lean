import OMAStatements.S_mo_483183
import Mathlib
open OMA.S_mo_483183
private lemma descend (x : K) (h : x^5 = x) : ∃ b : k, algebraMap k K b = x := by
  have h5 : (5 : K) = 0 := CharP.cast_eq_zero K 5
  have hz : x*(x-1)*(x+1)*(x-2)*(x+2) = 0 := by linear_combination h + (-x^3+x)*h5
  simp only [mul_eq_zero] at hz
  rcases hz with (((p|p)|p)|p)|p
  · exact ⟨0, by simp [p]⟩
  · exact ⟨1, by simp; linear_combination -p⟩
  · exact ⟨-1, by simp; linear_combination -p⟩
  · exact ⟨1+1, by rw [map_add,map_one]; linear_combination -p⟩
  · exact ⟨-(1+1), by rw [map_neg,map_add,map_one]; linear_combination -p⟩
private lemma fixed (A : M K) : F A = A ↔ ∃ B : M k, A = liftM B := by
  constructor
  · intro h
    have hh (i j : Fin 4) := descend (A i j) (congrFun (congrFun h i) j)
    choose B hb using hh
    exact ⟨B, Matrix.ext fun i j => (hb i j).symm⟩
  · rintro ⟨B,rfl⟩
    ext i j
    change (algebraMap k K (B i j))^5 = algebraMap k K (B i j)
    rw [← map_pow, ZMod.pow_card]
private lemma dl (B : M k) : (liftM B).det = algebraMap k K B.det := (RingHom.map_det _ _).symm
private lemma posrep (A : M K) : (A.det = 1 ∧ F A = A) ↔ ∃ B : M k, B.det = 1 ∧ A = liftM B := by
  rw [fixed]; constructor
  · rintro ⟨h,B,rfl⟩
    exact ⟨B,(algebraMap k K).injective (by simpa [dl] using h),rfl⟩
  · rintro ⟨B,h,rfl⟩; exact ⟨by simp [dl,h],B,rfl⟩
theorem OMA.solution : type_of% @OMA.S_mo_483183.main := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (n := 4) (by decide)
  have hn : t ≠ 0 := by intro h; simp [h] at ht
  have ht5 : t^5 = -t := by rw [pow_succ,ht]; ring
  refine ⟨t,ht,?_,posrep⟩
  intro A
  constructor
  · rintro ⟨hd,ha|ha⟩
    · exact Or.inl ((posrep A).mp ⟨hd,ha⟩)
    · have hf : F (t⁻¹ • A) = t⁻¹ • A := by
        ext i j
        change (t⁻¹ * A i j)^5 = t⁻¹ * A i j
        have h : A i j ^5 = -A i j := congrFun (congrFun ha i) j
        rw [mul_pow,inv_pow,ht5,h,inv_neg,neg_mul_neg]
      obtain ⟨B,hB⟩ := (fixed _).mp hf
      have he : A = t • liftM B := by rw [← hB,smul_smul,mul_inv_cancel₀ hn,one_smul]
      right; refine ⟨B, (algebraMap k K).injective ?_, he⟩
      rw [he,Matrix.det_smul] at hd
      simp [ht,dl] at hd
      simpa using congrArg Neg.neg hd
  · rintro (h|⟨B,h,rfl⟩)
    · obtain ⟨hd,hf⟩ := (posrep A).mpr h; exact ⟨hd,Or.inl hf⟩
    · refine ⟨by simp [ht,dl,h],Or.inr ?_⟩
      ext i j
      change (t * algebraMap k K (B i j))^5 = -(t * algebraMap k K (B i j))
      rw [mul_pow,ht5,← map_pow,ZMod.pow_card,neg_mul]
