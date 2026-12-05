import OMAStatements.S_mo_242232
import Mathlib
open OMA.S_mo_242232
private def tr (t : ℤ) : Mat := !![1,t;0,1]
private lemma shift (N p m : ℕ) (t : ℤ) (g : Mat) (hg : g ∈ G N) : g * tr t ∈ G N := by
  obtain ⟨hd,hc⟩ := hg
  constructor
  · simp [Matrix.det_mul, hd, tr, Matrix.det_fin_two]
  · simpa [Matrix.mul_apply, tr, Fin.sum_univ_two] using hc
private lemma eqcos (N p m : ℕ) : cos N (B p m) = cos N (B p 0) := by
  ext X
  constructor
  · rintro ⟨g,hg,rfl⟩
    refine ⟨g * tr (-(m:ℤ)), shift N p m _ _ hg, ?_⟩
    rw [Matrix.mul_assoc]; congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, tr, B, Fin.sum_univ_two]
  · rintro ⟨g,hg,rfl⟩
    refine ⟨g * tr (m:ℤ), shift N p m _ _ hg, ?_⟩
    rw [Matrix.mul_assoc]; congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, tr, B, Fin.sum_univ_two]
theorem OMA.solution : type_of% @OMA.S_mo_242232.main := by
  intro N p hN hp hdiv
  refine ⟨fun m _ => eqcos N p m, ?_⟩
  let h : Mat := !![1,0;(N:ℤ),1]
  refine ⟨B p 0 * h, ⟨1, ?_, h, ?_, by simp⟩, ?_⟩
  · constructor <;> simp
  · constructor <;> simp [h, Matrix.det_fin_two]
  · intro m hm
    rw [eqcos]
    rintro ⟨g,hg,he⟩
    have he' := congrArg (fun A : Mat => A 1 0) he
    simp [B,h,Matrix.mul_apply,Fin.sum_univ_two] at he'
    obtain ⟨k,hk⟩ := hg.2
    rw [hk] at he'
    have hn : (N:ℤ) > 0 := by exact_mod_cast hN
    have hh : (N:ℤ) * (k * p - 1) = 0 := by nlinarith only [he']
    have hk' := (mul_eq_zero.mp hh).resolve_left (ne_of_gt hn)
    have hd : (p:ℤ) ∣ 1 := ⟨k, by nlinarith only [hk']⟩
    have hd' : p ∣ 1 := by exact_mod_cast hd
    exact hp.not_dvd_one hd'
