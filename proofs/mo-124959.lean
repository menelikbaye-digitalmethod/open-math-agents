import OMAStatements.S_mo_124959
import Mathlib

namespace OMA.P124959

open Polynomial

theorem mem_pb (z : Polynomial ℤ × ZMod 2) :
    z ∈ OMA.S_mo_124959.pullback ↔
      Polynomial.map (Int.castRingHom (ZMod 2)) z.1 = Polynomial.C z.2 := by
  show _ = _ ↔ _
  rfl

noncomputable def J : Ideal OMA.S_mo_124959.pullback where
  carrier := {z | ∃ h : Polynomial ℤ, (z : Polynomial ℤ × ZMod 2).1 = 2 * h}
  add_mem' := by
    rintro a b ⟨h1, e1⟩ ⟨h2, e2⟩
    refine ⟨h1 + h2, ?_⟩
    simp only [Subring.coe_add, Prod.fst_add, e1, e2]
    ring
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c x ⟨h, e⟩
    refine ⟨(c : Polynomial ℤ × ZMod 2).1 * h, ?_⟩
    simp only [smul_eq_mul, Subring.coe_mul, Prod.fst_mul, e]
    ring

theorem not_noeth : ¬ IsNoetherianRing OMA.S_mo_124959.pullback := by
  intro hN
  classical
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian J : J.FG)
  let hf : OMA.S_mo_124959.pullback → Polynomial ℤ := fun z =>
    if hz : ∃ h : Polynomial ℤ, (z : Polynomial ℤ × ZMod 2).1 = 2 * h then hz.choose else 0
  let N := S.sup (fun z => (Polynomial.map (Int.castRingHom (ZMod 2)) (hf z)).natDegree)
  have key : ∀ z ∈ J, ∃ h : Polynomial ℤ, (z : Polynomial ℤ × ZMod 2).1 = 2 * h ∧
      (Polynomial.map (Int.castRingHom (ZMod 2)) h).natDegree ≤ N := by
    intro z hz
    rw [← hS] at hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      have hxJ : x ∈ J := hS ▸ Submodule.subset_span hx
      have hz : ∃ h : Polynomial ℤ, (x : Polynomial ℤ × ZMod 2).1 = 2 * h := hxJ
      refine ⟨hf x, ?_, ?_⟩
      · simp only [hf, dif_pos hz]
        exact hz.choose_spec
      · exact Finset.le_sup (f := fun z =>
          (Polynomial.map (Int.castRingHom (ZMod 2)) (hf z)).natDegree) hx
    | zero => exact ⟨0, by simp, by simp⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨h1, e1, d1⟩ := ihx
      obtain ⟨h2, e2, d2⟩ := ihy
      refine ⟨h1 + h2, ?_, ?_⟩
      · simp only [Subring.coe_add, Prod.fst_add, e1, e2]
        ring
      · rw [Polynomial.map_add]
        exact (Polynomial.natDegree_add_le _ _).trans (max_le d1 d2)
    | smul c x _ ih =>
      obtain ⟨h, e, d⟩ := ih
      refine ⟨(c : Polynomial ℤ × ZMod 2).1 * h, ?_, ?_⟩
      · simp only [smul_eq_mul, Subring.coe_mul, Prod.fst_mul, e]
        ring
      · rw [Polynomial.map_mul, (mem_pb _).mp c.2]
        exact (Polynomial.natDegree_C_mul_le _ _).trans d
  have hw : ((2 * X ^ (N + 1) : Polynomial ℤ), (0 : ZMod 2)) ∈ OMA.S_mo_124959.pullback := by
    rw [mem_pb]
    simp
    exact CharTwo.two_eq_zero
  obtain ⟨h, e, d⟩ := key ⟨_, hw⟩ ⟨X ^ (N + 1), rfl⟩
  have e' : (2 : Polynomial ℤ) * X ^ (N + 1) = 2 * h := e
  have : h = X ^ (N + 1) := (mul_left_cancel₀ two_ne_zero e').symm
  rw [this, Polynomial.map_pow, Polynomial.map_X, Polynomial.natDegree_X_pow] at d
  omega

end OMA.P124959

theorem OMA.solution : type_of% @OMA.S_mo_124959.main := OMA.P124959.not_noeth
