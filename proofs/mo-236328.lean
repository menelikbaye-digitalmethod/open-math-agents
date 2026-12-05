import OMAStatements.S_mo_236328
import Mathlib
open OMA.S_mo_236328 MeasureTheory
private def v {n : ℕ} (d : ℕ) (i k : Fin n) : ℝ := if k = i then d else 0
private theorem constant_exp {n d : ℕ} (i : Fin n) : exponent (fun _ : Fin d => i) = v d i := by
  funext k
  by_cases h : k = i <;> simp [exponent, v, h, Ne.symm]
theorem OMA.solution : type_of% @OMA.S_mo_236328.main := by
  classical
  intro n d hn hd P hP _ hp μ hμ
  have hv (i : Fin n) : v d i ∈ P := by
    let e : Sphere n := ⟨fun k => if k = i then 1 else 0, by simp⟩
    have h := hp e
    by_contra hi
    have hz (w : Fin d → Fin n) : (if exponent w ∈ P then ∏ j, e.val (w j) ^ 2 else 0) = 0 := by
      split_ifs with hw
      · by_cases hc : ∀ j, w j = i
        · have he : w = fun _ => i := funext hc
          exact (hi (by simpa [he, constant_exp] using hw)).elim
        · push Not at hc
          obtain ⟨j, hj⟩ := hc
          exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [e, hj])
      · rfl
    simpa [value, hz] using h
  have hall (w : Fin d → Fin n) : exponent w ∈ P := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have hm := hP.centerMass_mem (t := Finset.univ) (w := fun _ : Fin d => (1 : ℝ)) (z := fun j => v d (w j)) (by simp) (by simpa using hd') (fun j _ => hv (w j))
    convert hm using 1
    funext k
    simp [Finset.centerMass, exponent, v, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, eq_comm, Finset.sum_ite] <;> field_simp
  have he (x : Sphere n) : value d P x.val = 1 := by
    unfold value
    simp only [if_pos (hall _)]
    have hx := Finset.sum_pow' Finset.univ (fun i => x.val i ^ 2) d
    simpa [x.property] using congrArg Real.sqrt hx.symm
  simp [he]
