import OMAStatements.S_mo_470238

/-!
Proof of MathOverflow 470238 (Cantor-Bernstein theorem for permutations).

An injective equivariant map `π : X → X` satisfying `π ∘ σ = τ ∘ π` commutes
with all integer powers `σ ^ n`, hence induces an injective map on `ℤ`-orbits
`Quotient (orbitSetoid σ) ↪ Quotient (orbitSetoid τ)` that maps each orbit
bijectively onto its image orbit. Applying the Cantor-Bernstein partition to the
orbit quotients yields a piecewise bijection `f : X → X` conjugating `σ` to `τ`.
-/

namespace OMA.P470238

open OMA.S_mo_470238

private lemma perm_conj_pow_succ {X : Type*} (π : X → X) (σ τ : Equiv.Perm X)
    (h : π ∘ σ = τ ∘ π) : ∀ (n : ℤ) (x : X), π ((σ ^ n) x) = (τ ^ n) (π x) := by
  have h1 : ∀ x : X, π (σ x) = τ (π x) := fun x => congrFun h x
  have hneg : ∀ x : X, π (σ⁻¹ x) = τ⁻¹ (π x) := by
    intro x
    apply τ.injective
    rw [← h1]
    simp
  intro n
  refine Int.induction_on n (fun x => rfl) ?_ ?_
  · intro i ih x
    simp only [zpow_add_one, Equiv.Perm.mul_apply, ih, h1]
  · intro i ih x
    simp only [zpow_sub_one, Equiv.Perm.mul_apply, ih, hneg]

private def orbitSetoid {X : Type*} (σ : Equiv.Perm X) : Setoid X where
  r x y := ∃ n : ℤ, (σ ^ n) x = y
  iseqv :=
    { refl := fun x => ⟨0, rfl⟩
      symm := by
        rintro x y ⟨n, rfl⟩
        refine ⟨-n, ?_⟩
        rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
      trans := by
        rintro x y z ⟨n, rfl⟩ ⟨m, rfl⟩
        refine ⟨m + n, ?_⟩
        rw [zpow_add, Equiv.Perm.mul_apply] }

private def orbitMap {X : Type*} {σ τ : Equiv.Perm X} (π : X → X) (h : π ∘ σ = τ ∘ π) :
    Quotient (orbitSetoid σ) → Quotient (orbitSetoid τ) :=
  Quotient.map π (fun a b ⟨n, hn⟩ => ⟨n, by rw [← perm_conj_pow_succ π σ τ h, hn]⟩)

private lemma orbitMap_injective {X : Type*} {σ τ : Equiv.Perm X} {π : X → X}
    (h : π ∘ σ = τ ∘ π) (hinj : Function.Injective π) :
    Function.Injective (orbitMap π h) := by
  intro q₁ q₂
  refine Quotient.inductionOn₂ q₁ q₂ ?_
  intro a b hab
  simp only [orbitMap, Quotient.map_mk] at hab
  rcases Quotient.exact hab with ⟨n, hn⟩
  rw [← perm_conj_pow_succ π σ τ h] at hn
  exact Quotient.sound ⟨n, hinj hn⟩

private inductive InA {α β : Type*} (g : α → β) (h : β → α) : α → Prop
  | base {a : α} : (¬ ∃ b : β, h b = a) → InA g h a
  | step {a : α} : InA g h a → InA g h (h (g a))

private lemma preimage_of_not_inA {X : Type*} {σ τ : Equiv.Perm X}
    {π₁ π₂ : X → X} (h₁ : π₁ ∘ σ = τ ∘ π₁) (h₂ : π₂ ∘ τ = σ ∘ π₂)
    {x : X} (hx : ¬ InA (orbitMap π₁ h₁) (orbitMap π₂ h₂) ⟦x⟧) :
    ∃ y : X, π₂ y = x := by
  have hex : ∃ o' : Quotient (orbitSetoid τ), orbitMap π₂ h₂ o' = ⟦x⟧ := by
    by_contra hnone
    exact hx (InA.base hnone)
  rcases hex with ⟨o', ho'⟩
  rcases Quotient.exists_rep o' with ⟨y₀, rfl⟩
  simp only [orbitMap, Quotient.map_mk] at ho'
  rcases Quotient.exact ho' with ⟨n, hn⟩
  refine ⟨(τ ^ n) y₀, ?_⟩
  rw [perm_conj_pow_succ π₂ τ σ h₂]
  exact hn

private lemma cant_bernstein_perm {X : Type*} (σ τ : Equiv.Perm X)
    (h12 : PermEmbed σ τ) (h21 : PermEmbed τ σ) :
    ∃ h : Equiv.Perm X, h * σ * h⁻¹ = τ := by
  classical
  rcases h12 with ⟨π₁, hinj₁, h₁⟩
  rcases h21 with ⟨π₂, hinj₂, h₂⟩
  let g := orbitMap π₁ h₁
  let h := orbitMap π₂ h₂
  have hh_inj : Function.Injective h := orbitMap_injective h₂ hinj₂
  let f : X → X := fun x =>
    if hx : InA g h ⟦x⟧ then π₁ x else Classical.choose (preimage_of_not_inA h₁ h₂ hx)
  have hf_not : ∀ {x : X} (hx : ¬ InA g h ⟦x⟧), π₂ (f x) = x := by
    intro x hx
    simp only [f, dif_neg hx]
    exact Classical.choose_spec (preimage_of_not_inA h₁ h₂ hx)
  have hf_in : ∀ {x : X} (hx : InA g h ⟦x⟧), f x = π₁ x := by
    intro x hx
    simp only [f, dif_pos hx]
  have hmk_σ : ∀ x : X, (⟦σ x⟧ : Quotient (orbitSetoid σ)) = ⟦x⟧ := by
    intro x
    exact Quotient.sound ⟨-1, by simp⟩
  have hf_equiv : ∀ x : X, f (σ x) = τ (f x) := by
    intro x
    by_cases hx : InA g h ⟦x⟧
    · have hsx : InA g h ⟦σ x⟧ := (hmk_σ x).symm ▸ hx
      rw [hf_in hsx, hf_in hx]
      exact congrFun h₁ x
    · have hsx : ¬ InA g h ⟦σ x⟧ := (hmk_σ x).symm ▸ hx
      apply hinj₂
      have h2f : π₂ (τ (f x)) = σ (π₂ (f x)) := congrFun h₂ (f x)
      rw [hf_not hsx, h2f, hf_not hx]
  have hf_inj : Function.Injective f := by
    intro x₁ x₂ hfeq
    by_cases hx₁ : InA g h ⟦x₁⟧ <;> by_cases hx₂ : InA g h ⟦x₂⟧
    · rw [hf_in hx₁, hf_in hx₂] at hfeq
      exact hinj₁ hfeq
    · exfalso
      have hq : g ⟦x₁⟧ = ⟦f x₁⟧ := by
        rw [hf_in hx₁]
        rfl
      have hq2 : h ⟦f x₂⟧ = ⟦x₂⟧ := by
        change orbitMap π₂ h₂ ⟦f x₂⟧ = ⟦x₂⟧
        simp only [orbitMap, Quotient.map_mk, hf_not hx₂]
      have hstep : InA g h (h (g ⟦x₁⟧)) := InA.step hx₁
      rw [hq, hfeq, hq2] at hstep
      exact hx₂ hstep
    · exfalso
      have hq : g ⟦x₂⟧ = ⟦f x₂⟧ := by
        rw [hf_in hx₂]
        rfl
      have hq1 : h ⟦f x₁⟧ = ⟦x₁⟧ := by
        change orbitMap π₂ h₂ ⟦f x₁⟧ = ⟦x₁⟧
        simp only [orbitMap, Quotient.map_mk, hf_not hx₁]
      have hstep : InA g h (h (g ⟦x₂⟧)) := InA.step hx₂
      rw [hq, ← hfeq, hq1] at hstep
      exact hx₁ hstep
    · rw [← hf_not hx₁, hfeq, hf_not hx₂]
  have hf_surj : Function.Surjective f := by
    intro y
    by_cases hy : InA g h (h ⟦y⟧)
    · generalize hq : h ⟦y⟧ = q at hy
      cases hy with
      | base hno =>
        exact absurd ⟨⟦y⟧, hq⟩ hno
      | @step a₀ ha₀ =>
        have hga : g a₀ = ⟦y⟧ := hh_inj hq.symm
        rcases Quotient.exists_rep a₀ with ⟨x₀, rfl⟩
        simp only [g, orbitMap, Quotient.map_mk] at hga
        rcases Quotient.exact hga with ⟨n, hn⟩
        let x := (σ ^ n) x₀
        have hmx : (⟦x⟧ : Quotient (orbitSetoid σ)) = ⟦x₀⟧ :=
          Quotient.sound ⟨-n, by
            dsimp [x]
            rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
              Equiv.Perm.one_apply]⟩
        have hxin : InA g h ⟦x⟧ := hmx.symm ▸ ha₀
        refine ⟨x, ?_⟩
        rw [hf_in hxin]
        dsimp [x]
        rw [perm_conj_pow_succ π₁ σ τ h₁]
        exact hn
    · refine ⟨π₂ y, ?_⟩
      have hmx : h ⟦y⟧ = ⟦π₂ y⟧ := rfl
      have hxnot : ¬ InA g h ⟦π₂ y⟧ := hmx ▸ hy
      exact hinj₂ (hf_not hxnot)
  let e : Equiv.Perm X := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  refine ⟨e, ?_⟩
  ext y
  change e (σ (e.symm y)) = τ y
  change f (σ (e.symm y)) = τ y
  rw [hf_equiv]
  change τ (e (e.symm y)) = τ y
  rw [e.apply_symm_apply]

end OMA.P470238

open OMA.P470238 OMA.S_mo_470238 in
theorem OMA.solution : type_of% @OMA.S_mo_470238.main :=
  fun _ σ τ h12 h21 => cant_bernstein_perm σ τ h12 h21
