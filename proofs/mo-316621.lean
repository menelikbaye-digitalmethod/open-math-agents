import OMAStatements.S_mo_316621
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_316621.main := by
  intro p hp W _ rec f c hinj
  let t := rec (-1)
  have ht : t * t = 1 := by simp [t, ← map_mul]
  have hf : f t * f t = 1 := by rw [← map_mul, ht, map_one]
  have hf' : f t = 1 := by
    change Multiplicative.toAdd (f t) + Multiplicative.toAdd (f t) = 0 at hf
    change Multiplicative.toAdd (f t) = 0
    omega
  have hc : c t * c t = 1 := by rw [← map_mul, ht, map_one]
  have hc' : ((c t : (ℤ_[p])ˣ) : ℤ_[p]) ^ 2 = 1 := by simpa [pow_two] using congrArg Units.val hc
  have hminus : c t = -1 := by
    rcases sq_eq_one_iff.mp hc' with h | h
    · have h1 : c t = 1 := Units.ext h
      have he : t = 1 := hinj (by simp [hf', h1])
      have he' : (-1 : (ℚ_[p])ˣ) = 1 := rec.injective (by simpa [t] using he)
      have hx := congrArg Units.val he'
      norm_num at hx
    · exact Units.ext h
  intro w
  constructor
  · rintro rfl
    exact ⟨hf', hminus⟩
  · rintro ⟨h1,h2⟩
    apply hinj
    exact Prod.ext (h1.trans hf'.symm) (h2.trans hminus.symm)
