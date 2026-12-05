import OMAStatements.S_mo_332858
import Mathlib

open OMA.S_mo_332858 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_332858.main := by
  let f : E → ℂ := fun p => p.1 * p.2
  let A := ContinuousLinearMap.fst ℂ ℂ ℂ
  let B := ContinuousLinearMap.snd ℂ ℂ ℂ
  have ha (p : E) : HasFDerivAt Prod.fst A p := hasFDerivAt_fst
  have hb (p : E) : HasFDerivAt Prod.snd B p := hasFDerivAt_snd
  have hd (p : E) : HasFDerivAt f (p.1 • B + p.2 • A) p := (ha p).mul (hb p)
  have hf : fderiv ℂ f = fun p : E => p.1 • B + p.2 • A := funext fun p => (hd p).fderiv
  have he (p w : E) : fderiv ℂ f p w = p.1 * w.2 + p.2 * w.1 := by rw [hf]; rfl
  have hn (v : E) (h : ∀ w : E, v.1 * w.2 + v.2 * w.1 = 0) : v = 0 :=
    Prod.ext (by simpa using h (0, 1)) (by simpa using h (1, 0))
  have hh : HasFDerivAt (fderiv ℂ f) (A.smulRight B + B.smulRight A) 0 := by
    rw [hf]
    exact ((ha 0).smul_const B).add ((hb 0).smul_const A)
  refine ⟨f, fun p => (hd p).differentiableAt, ?_, isCompact_singleton,
    hh.differentiableAt, ?_, ?_⟩
  · ext p
    change fderiv ℂ f p = 0 ↔ p = 0
    constructor
    · intro h
      apply hn
      intro w
      rw [← he, h]; rfl
    · rintro rfl
      apply ContinuousLinearMap.ext
      intro w
      rw [he]
      change (0 : ℂ) * w.2 + 0 * w.1 = 0
      simp
  · intro v h
    apply hn
    intro w
    have q := h w
    rw [hh.fderiv] at q
    exact q
  · rintro ⟨U, V, hU, h0, hV, hne, ht⟩
    have d := (hV.differentiableAt (hU.mem_nhds h0)).hasFDerivAt
    have dp := ((ha 0).mul d.snd).add ((hb 0).mul d.fst)
    have eq0 : (fun p : E => p.1 * (V p).2 + p.2 * (V p).1) =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
      filter_upwards [hU.mem_nhds h0] with p hp
      rw [← he]
      exact ht p hp
    have dz := dp.unique
      ((hasFDerivAt_const (𝕜 := ℂ) (0 : ℂ) (x := (0 : E))).congr_of_eventuallyEq eq0)
    apply hne
    apply Prod.ext
    · have t := congrArg (fun L : E →L[ℂ] ℂ => L (0, 1)) dz
      simpa [A, B] using t
    · have t := congrArg (fun L : E →L[ℂ] ℂ => L (1, 0)) dz
      simpa [A, B] using t
