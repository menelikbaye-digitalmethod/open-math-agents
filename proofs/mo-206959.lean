import OMAStatements.S_mo_206959
import Mathlib
open Polynomial Set

lemma grid_inj (n : ℕ) (hn : 0 < n) : Function.Injective (OMA.S_mo_206959.grid (n := n)) := by
  intro a b h
  unfold OMA.S_mo_206959.grid at h
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [div_left_inj' hn'] at h
  ext; exact_mod_cast (by linarith : (a.val : ℝ) = b.val)

lemma poly_eq (n : ℕ) (hn : 0 < n) (p q : Polynomial (Polynomial ℝ))
    (hp : OMA.S_mo_206959.Admissible n p) (hq : OMA.S_mo_206959.Admissible n q)
    (h : ∀ a b : Fin n, OMA.S_mo_206959.evaluate p (OMA.S_mo_206959.grid a) (OMA.S_mo_206959.grid b) =
      OMA.S_mo_206959.evaluate q (OMA.S_mo_206959.grid a) (OMA.S_mo_206959.grid b)) : p = q := by
  have hg := grid_inj n hn
  have hb : ∀ b : Fin n, p.map (evalRingHom (OMA.S_mo_206959.grid b)) =
      q.map (evalRingHom (OMA.S_mo_206959.grid b)) := by
    intro b
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ hg
    · intro a; exact h a b
    · rw [Fintype.card_fin]
      exact max_lt (lt_of_le_of_lt (natDegree_map_le) hp.1) (lt_of_le_of_lt (natDegree_map_le) hq.1)
  ext1 k
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ hg
  · intro b
    have := congrArg (fun r => Polynomial.coeff r k) (hb b)
    simpa [Polynomial.coeff_map] using this
  · rw [Fintype.card_fin]
    exact max_lt (hp.2.1 k) (hq.2.1 k)

theorem OMA.solution : type_of% @OMA.S_mo_206959.main := by
  intro n hn
  rintro ⟨⟨p, hp⟩, π⟩ ⟨⟨q, hq⟩, σ⟩ h
  simp only at h
  have hdiag : ∀ i, OMA.S_mo_206959.evaluate p (OMA.S_mo_206959.grid (π i)) (OMA.S_mo_206959.grid (π i)) =
      OMA.S_mo_206959.evaluate q (OMA.S_mo_206959.grid (σ i)) (OMA.S_mo_206959.grid (σ i)) := by
    intro i
    have := congrFun (congrFun h i) i
    simpa [OMA.S_mo_206959.observed] using this
  have hF := hp.2.2.1
  have hG := hq.2.2.1
  -- ρ = σ ∘ π⁻¹ is strictly monotone
  have hρ : StrictMono (fun a : Fin n => σ (π.symm a)) := by
    intro a b hab
    have h1 := hF hab
    simp only at h1
    have ea := hdiag (π.symm a)
    have eb := hdiag (π.symm b)
    simp only [Equiv.apply_symm_apply] at ea eb
    rw [ea, eb] at h1
    exact (hG.lt_iff_lt (a := σ (π.symm a)) (b := σ (π.symm b))).mp h1
  have hρs : Function.Surjective (fun a : Fin n => σ (π.symm a)) :=
    σ.surjective.comp π.symm.surjective
  have hid : ∀ a, σ (π.symm a) = a := by
    intro a
    have := congrArg (fun e : Fin n ≃o Fin n => e a)
      (Subsingleton.elim (StrictMono.orderIsoOfSurjective _ hρ hρs) (OrderIso.refl _))
    simpa using this
  have hπσ : π = σ := by
    ext a
    have := hid (π a)
    simp only [Equiv.symm_apply_apply] at this
    rw [this]
  subst hπσ
  have hall : ∀ a b : Fin n, OMA.S_mo_206959.evaluate p (OMA.S_mo_206959.grid a) (OMA.S_mo_206959.grid b) =
      OMA.S_mo_206959.evaluate q (OMA.S_mo_206959.grid a) (OMA.S_mo_206959.grid b) := by
    intro a b
    have := congrFun (congrFun h (π.symm a)) (π.symm b)
    simpa [OMA.S_mo_206959.observed] using this
  have := poly_eq n hn p q hp hq hall
  subst this
  rfl
