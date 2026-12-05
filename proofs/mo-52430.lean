import OMAStatements.S_mo_52430
import Mathlib
open Polynomial OMA.S_mo_52430

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_52430.main) := by
  rintro ⟨F, hcomp, hdom, hconst⟩
  let s : E := aeval (-X : A)
  let e : E := aeval (0 : A)
  have hs : s.comp s = AlgHom.id ℚ A := by apply Polynomial.algHom_ext; simp [s]
  have hi : Function.Injective s := by
    intro a b h
    have ha := AlgHom.congr_fun hs a
    have hb := AlgHom.congr_fun hs b
    change s (s a) = a at ha
    change s (s b) = b at hb
    simpa [ha, hb] using congrArg s h
  have hes : e.comp s = e := by apply Polynomial.algHom_ext; simp [e,s]
  let x := u (X : A) X_ne_zero
  let m := u (C (-1 : ℚ)) (C_ne_zero.mpr (by norm_num))
  have hx : F s x = m * x := by
    rw [show x = u (X : A) X_ne_zero from rfl, hdom s hi]
    apply Units.ext
    simp [u,m,s]
  have hm : F e m = m := hconst e (-1) (by norm_num)
  have hh := hcomp e s x
  rw [hes, hx, map_mul, hm] at hh
  have h1 : m = 1 := by exact mul_right_cancel (show m * F e x = 1 * F e x by simpa using hh.symm)
  have h2 := congrArg (fun z : Kˣ => (z : K)) h1
  have h3 : algebraMap A K (C (-1 : ℚ)) = algebraMap A K (C (1 : ℚ)) := by simpa [m,u] using h2
  have h4 := Polynomial.C_injective ((IsFractionRing.injective A K) h3)
  norm_num at h4
