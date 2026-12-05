import OMAStatements.S_mo_495152
import Mathlib
open Equiv
private abbrev D := Σ n : ℕ, Matrix.GeneralLinearGroup (Fin n) ℂ
private abbrev X := Option (Set D)
private abbrev G := Perm X
private noncomputable def s (a : Set D) : G := swap none (some a)
private lemma transport (a b c d : Set D) (hab : a ≠ b) (hcd : c ≠ d) : ∃ p : Perm (Set D), p a = c ∧ p b = d := by
  classical
  let q := swap a c
  have qa : q a = c := by simp [q]
  have h : q b ≠ c := qa ▸ q.injective.ne hab.symm
  refine ⟨q.trans (swap (q b) d), ?_, ?_⟩
  · simp [qa, swap_apply_of_ne_of_ne h.symm hcd]
  · simp
private lemma conjS (p : Perm (Set D)) (a : Set D) : p.optionCongr * s a * p.optionCongr⁻¹ = s (p a) := by
  classical
  unfold s
  rw [Equiv.mul_swap_eq_swap_mul, mul_inv_cancel_right]
  rfl
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495152.main) := by
  classical
  intro h
  letI : TopologicalSpace G := ⊥
  letI : DiscreteTopology G := ⟨rfl⟩
  haveI : Infinite D := Infinite.of_injective (fun n : ℕ => (⟨n,1⟩ : D)) (fun _ _ e => congrArg Sigma.fst e)
  let c : Set D := ∅
  let d : Set D := Set.univ
  have hcd : c ≠ d := Set.empty_ne_univ
  have hs : s c ≠ s d := by
    intro e
    apply hcd
    simpa [s] using congrArg (fun p : G => p none) e
  obtain ⟨n,ρ,hr⟩ := h G (s c * (s d)⁻¹) (by simpa [mul_inv_eq_one] using hs)
  let f (a : Set D) : D := ⟨n,ρ (s a)⟩
  have hn : ¬ Function.Injective f := Function.cantor_injective f
  obtain ⟨a,b,e,hab⟩ := Function.not_injective_iff.mp hn
  have eqρ : ρ (s a) = ρ (s b) := by simpa [f] using e
  obtain ⟨p,pa,pb⟩ := transport a b c d hab hcd
  have eq' := congrArg (fun x => ρ p.optionCongr * x * (ρ p.optionCongr)⁻¹) eqρ
  have eqc : ρ (s c) = ρ (s d) := by simpa only [← map_inv, ← map_mul, conjS, pa, pb] using eq'
  exact hr (by simp [eqc])
