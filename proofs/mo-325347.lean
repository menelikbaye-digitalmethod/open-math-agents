import OMAStatements.S_mo_325347
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_325347.main := by
  intro G E _ _ p i hi ker cen s sec c law a b t e f ht
  have pi (v : ℤˣ) : p (i v) = 1 := (ker _).2 ⟨v,rfl⟩
  have cross (u x y : G) (hu : u*x = y*u) :
      s u * s x = i (c u x / c y u) * (s y * s u) := by
    rw [law, law, hu, ← mul_assoc, ← map_mul, div_mul_cancel]
  let w (h : G) := s t * s h
  let d (h : G) := e * (c t a / c b t) * (c h a / c a h)
  have slide (h : G) (hh : h*a = a*h) :
      w h * (i e * s a) = (i (d h) * s b) * w h := by
    calc
      _ = i e * (s t * (s h * s a)) := by rw [← mul_assoc, ← cen, mul_assoc]; simp [w,mul_assoc]
      _ = i e * (i (c h a / c a h) * ((s t * s a) * s h)) := by
        rw [cross h a a hh, ← mul_assoc (s t), ← cen, mul_assoc, mul_assoc (s t)]
      _ = _ := by
        rw [cross t a b ht]
        simp only [w, d, map_mul, mul_assoc]
        rw [← mul_assoc (i (c h a / c a h)), ← map_mul, mul_comm (c h a / c a h), map_mul, mul_assoc]
  rw [isConj_iff]
  constructor
  · rintro ⟨u, hu⟩
    have eqn : u * (i e * s a) = (i f * s b) * u := eq_mul_of_mul_inv_eq hu
    have base := congrArg p eqn
    simp only [map_mul, pi, sec, one_mul] at base
    let h := t⁻¹ * p u
    have th : t*h = p u := by simp [h]
    have hh : h*a = a*h := by
      apply mul_left_cancel (a := t)
      rw [← mul_assoc, th, base, ← mul_assoc, ht, mul_assoc, th]
    refine ⟨h,hh,?_⟩
    have pw : p (w h) = p u := by simpa [w,sec] using th
    obtain ⟨v,hv⟩ := (ker (u*(w h)⁻¹)).1 (by simp [pw])
    have uv : u = i v * w h := by simp [hv]
    rw [uv, mul_assoc, slide h hh, ← mul_assoc (i v), cen v (i (d h) * s b), mul_assoc, ← uv] at eqn
    exact (hi (mul_right_cancel (mul_right_cancel eqn))).symm
  · rintro ⟨h,hh,hf⟩
    refine ⟨w h, ?_⟩
    rw [slide h hh, hf]; simp [d]
