import OMAStatements.S_mo_215585
import Mathlib
open OMA.S_mo_215585
private def charOf {P : Type*} [Group P] [TopologicalSpace P] (f : P → F) (hc : Continuous f)
    (hm : ∀ x y, f (x*y) = f x + f y) : P →ₜ* C :=
  ⟨MonoidHom.mk' (fun x => Multiplicative.ofAdd (f x)) hm, hc⟩

theorem OMA.solution : type_of% @OMA.S_mo_215585.main := by
  intro P _ _ _ _ _ _ a b h
  obtain ⟨u, hu, _⟩ := h C (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 0)
  obtain ⟨v, hv, _⟩ := h C (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 1)
  let U := fun x => (u x).toAdd
  let V := fun x => (v x).toAdd
  have cU : Continuous U := u.continuous
  have cV : Continuous V := v.continuous
  have mU : ∀ x y, U (x*y) = U x + U y := u.map_mul
  have mV : ∀ x y, V (x*y) = V x + V y := v.map_mul
  have ua : U a = 1 := congrArg Multiplicative.toAdd hu.1
  have ub : U b = 0 := congrArg Multiplicative.toAdd hu.2
  have va : V a = 0 := congrArg Multiplicative.toAdd hv.1
  have vb : V b = 1 := congrArg Multiplicative.toAdd hv.2
  let E := fun x y => U x * V y - V x * U y
  refine ⟨E, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [E]; fun_prop
  · intro x y z; simp only [E, mU, mV]; ring
  · intro x y z; simp only [E, mU, mV]; ring
  · intro x; dsimp only [E]; ring
  · simp [E, ua, ub, va, vb]
  · have expand (f : P → F) (hc : Continuous f) (hm : ∀ x y, f (x*y) = f x + f y) (x : P) :
        f x = f a * U x + f b * V x := by
      let g := fun y => f a * U y + f b * V y
      have cg : Continuous g := by dsimp [g]; fun_prop
      have mg : ∀ x y, g (x*y) = g x + g y := by intro x y; simp only [g,mU,mV]; ring
      have eq := (h C (Multiplicative.ofAdd (f a)) (Multiplicative.ofAdd (f b))).unique
        (y₁ := charOf f hc hm) (y₂ := charOf g cg mg) ⟨rfl,rfl⟩ (by
          change g a = f a ∧ g b = f b
          simp [g, ua, ub, va, vb])
      exact congrArg (fun (k : P →ₜ* C) => (k x).toAdd) eq
    have tr (s : P ≃ₜ* P) (x y : P) : E (s x) (s y) = E (s a) (s b) * E x y := by
      have us := expand (fun t => U (s t)) (cU.comp (map_continuous s)) (by intro i j; rw [map_mul, mU])
      have vs := expand (fun t => V (s t)) (cV.comp (map_continuous s)) (by intro i j; rw [map_mul, mV])
      dsimp only [E]
      rw [us x, vs y, vs x, us y]
      ring
    intro s x y
    have inv := tr s.symm (s a) (s b)
    simp only [ContinuousMulEquiv.symm_apply_apply] at inv
    have eab : E a b = 1 := by simp [E,ua,ub,va,vb]
    rw [eab] at inv
    have nz : E (s a) (s b) ≠ 0 := by intro hz; rw [hz,mul_zero] at inv; exact one_ne_zero inv
    have dich : ∀ i : F, i = 0 ∨ i = 1 := by decide
    rw [tr, (dich _).resolve_left nz, one_mul]
