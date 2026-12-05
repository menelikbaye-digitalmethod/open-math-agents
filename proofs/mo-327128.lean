import OMAStatements.S_mo_327128
import Mathlib

/-!
Proof of mo-327128 (the negative answer). Take the symplectic plane `V = ℂ²` with
`ω(x, y) = x₀ y₁ - x₁ y₀`, the trivial representation (so `e = f = 0` and `s` acts as the
identity), `n = 1` and the flag `V ⊇ L ⊇ 0` with the Lagrangian line `L = {x₁ = 0}`. All
hypotheses hold, but for `i = -1` the map `V ∩ s(L) = L → V / L` is zero on the nonzero line `L`,
so it is not injective.
Credit: @yhay81
-/

open OMA.S_mo_327128

private abbrev V2 := Fin 2 → ℂ

private noncomputable def omega : V2 →ₗ[ℂ] V2 →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun x y => x 0 * y 1 - x 1 * y 0)
    (fun x y z => by simp; ring) (fun c x y => by simp; ring)
    (fun x y z => by simp; ring) (fun c x y => by simp; ring)

private def Lline : Submodule ℂ V2 where
  carrier := {x | x 1 = 0}
  add_mem' := by intro a b ha hb; simp_all
  zero_mem' := by simp
  smul_mem' := by intro c x hx; simp_all

private def flag (i : ℤ) : Submodule ℂ V2 :=
  if i < 0 then ⊤ else if i = 0 then Lline else ⊥

private def e0 : V2 := ![1, 0]

theorem OMA.solution : type_of% @OMA.S_mo_327128.main := by
  intro h
  have hom : ∀ x y : V2, omega x y = x 0 * y 1 - x 1 * y 0 := fun x y => rfl
  have key := h V2 omega 1 0 0 1 flag
    (by intro x y; simp only [hom]; ring)
    (by
      intro x hx
      have h1 := hx ![1, 0]
      have h2 := hx ![0, 1]
      simp [hom] at h1 h2
      funext i
      fin_cases i
      · simpa using h2
      · simpa using h1)
    (by intro g x y; rfl)
    (by
      intro v l
      refine ⟨MvPolynomial.C (l v), fun g => ?_⟩
      simp)
    (by
      intro v l
      simp only [MonoidHom.one_apply, LinearMap.zero_apply, map_zero]
      exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩)
    (by simp [flag]) (by simp [flag])
    (by
      intro i hi1 hi2
      have : i = -1 ∨ i = 0 := by omega
      rcases this with rfl | rfl <;> simp [flag])
    (by
      intro i hi1 hi2 v
      have : i = -1 ∨ i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl | rfl
      · simp only [flag]
        norm_num
        constructor
        · intro hv; simp [hv]
        · intro hv
          have h1 := hv ![1, 0]
          have h2 := hv ![0, 1]
          simp [hom] at h1 h2
          funext i
          fin_cases i
          · simpa using h2
          · simpa using h1
      · simp only [flag]
        norm_num
        constructor
        · intro hv w hw
          change w 1 = 0 at hw
          change v 1 = 0 at hv
          simp [hom, hv, hw]
        · intro hv
          have h1 := hv ![1, 0] (by simp [Lline])
          simp [hom] at h1
          exact h1
      · simp [flag])
    (by intro i _ _ v _; simp)
    (by intro i _ _ v _; simp)
    (-1) (by norm_num) (by norm_num)
  have hmem : e0 ∈ flag (-1) ⊓ (flag (-(-1) - 1)).map
      ((1 : Matrix.SpecialLinearGroup (Fin 2) ℂ →* (V2 ≃ₗ[ℂ] V2)) reflection).toLinearMap := by
    refine ⟨by simp [flag], ?_⟩
    refine ⟨e0, ?_, ?_⟩
    · show e0 ∈ flag 0
      simp [flag, Lline, e0]
    · rfl
  have hne : (⟨e0, hmem⟩ : ↥(flag (-1) ⊓ (flag (-(-1) - 1)).map
      ((1 : Matrix.SpecialLinearGroup (Fin 2) ℂ →* (V2 ≃ₗ[ℂ] V2)) reflection).toLinearMap)) ≠ 0 := by
    intro h0
    have := congrArg (fun z => (z.1 : V2) 0) h0
    simp [e0] at this
  apply hne
  apply key.1
  simp only [Submodule.mkQ_apply]
  rw [(Submodule.Quotient.mk_eq_zero _).2, (Submodule.Quotient.mk_eq_zero _).2]
  · exact Submodule.zero_mem _
  · show e0 ∈ flag (-1 + 1)
    simp [flag, Lline, e0]
