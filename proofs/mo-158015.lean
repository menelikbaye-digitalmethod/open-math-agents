import OMAStatements.S_mo_158015
import Mathlib

namespace OMA.MO158015

open scoped TensorProduct
open OMA.S_mo_158015 (graphicHyperplane graphicArrangement tensorHyperplane tensorArrangement)

/-!
## Disproof of MathOverflow #158015

We take `G₁ = K₄` on `Fin 4` and `G₂ = K₃` on `Fin 3`. Every hyperplane
`H₁ ⊗ V₂ + V₁ ⊗ H₂` of `A(K₄) ⊗ A(K₃)` is the kernel of the tensor product functional
`φ₁ ⊗ φ₂` on `(Fin 4 → ℝ) ⊗[ℝ] (Fin 3 → ℝ)`.

We exhibit four hyperplanes `S₀, S₁, S₂, S₃` and four further hyperplanes `T₀, T₁, T₂, T₃`
of `A(K₄) ⊗ A(K₃)` such that:
1. On `F = S₀ ∩ S₁ ∩ S₂ ∩ S₃`, the four intersections `F ∩ T_k` are pairwise distinct proper
   subspaces of `F` (witnessed by explicit tensors `w₂ - w₁`, `w₁`, `w₂`, `w₂ + w₁` in `F`).
2. `F ∩ T₀ ∩ T₁ ≤ T₂` and `F ∩ T₀ ∩ T₁ ≤ T₃` (witnessed by explicit linear identities among
   the eight functionals).

If `A(K₄) ⊗ A(K₃)` were linearly isomorphic to a graphic arrangement `A(G)` on `Fin m`, then
identifying the four edge pairs for `S₀, ..., S₃` via a quotient `Q` would yield four distinct
non-loop pairs `(a_k, b_k)` in `Q` such that equating `f(a₀) = f(b₀)` and `f(a₁) = f(b₁)`
forces `f(a₂) = f(b₂)` and `f(a₃) = f(b₃)` for every `f : Q → ℝ`, which is impossible since
two edges merge at most a 3-element equivalence class (containing at most 3 distinct pairs).
-/

/-- The tensor product of two linear functionals `φ₁ : V₁ →ₗ[ℝ] ℝ` and `φ₂ : V₂ →ₗ[ℝ] ℝ`. -/
private noncomputable def tensorFunctional {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂]
    (φ₁ : V₁ →ₗ[ℝ] ℝ) (φ₂ : V₂ →ₗ[ℝ] ℝ) : (V₁ ⊗[ℝ] V₂) →ₗ[ℝ] ℝ :=
  TensorProduct.lift (LinearMap.mk₂ ℝ (fun v₁ v₂ => φ₁ v₁ * φ₂ v₂)
    (fun a b c => by simp [add_mul])
    (fun r a b => by simp [mul_assoc])
    (fun a b c => by simp [mul_add])
    (fun r a b => by simp [mul_left_comm]))

private lemma tensorFunctional_tmul {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂]
    (φ₁ : V₁ →ₗ[ℝ] ℝ) (φ₂ : V₂ →ₗ[ℝ] ℝ) (v₁ : V₁) (v₂ : V₂) :
    tensorFunctional φ₁ φ₂ (v₁ ⊗ₜ[ℝ] v₂) = φ₁ v₁ * φ₂ v₂ :=
  rfl

/-- For nonzero linear functionals `φ₁, φ₂`, `ker φ₁ ⊗ V₂ + V₁ ⊗ ker φ₂ = ker (φ₁ ⊗ φ₂)`. -/
private lemma tensorHyperplane_eq_ker {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂]
    (φ₁ : V₁ →ₗ[ℝ] ℝ) (φ₂ : V₂ →ₗ[ℝ] ℝ)
    (h₁ : ∃ u₁, φ₁ u₁ = 1) (h₂ : ∃ u₂, φ₂ u₂ = 1) :
    tensorHyperplane (LinearMap.ker φ₁) (LinearMap.ker φ₂) =
      LinearMap.ker (tensorFunctional φ₁ φ₂) := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rintro _ ⟨w, rfl⟩
      rw [LinearMap.mem_ker]
      refine TensorProduct.induction_on w ?_ ?_ ?_
      · simp
      · rintro ⟨a, ha⟩ b
        simp [TensorProduct.map_tmul, tensorFunctional_tmul, LinearMap.mem_ker.mp ha]
      · intro x y hx hy
        simp [map_add, hx, hy]
    · rintro _ ⟨w, rfl⟩
      rw [LinearMap.mem_ker]
      refine TensorProduct.induction_on w ?_ ?_ ?_
      · simp
      · rintro a ⟨b, hb⟩
        simp [TensorProduct.map_tmul, tensorFunctional_tmul, LinearMap.mem_ker.mp hb]
      · intro x y hx hy
        simp [map_add, hx, hy]
  · obtain ⟨u₁, hu₁⟩ := h₁
    obtain ⟨u₂, hu₂⟩ := h₂
    have hdecomp : ∀ z : V₁ ⊗[ℝ] V₂,
        z - tensorFunctional φ₁ φ₂ z • (u₁ ⊗ₜ[ℝ] u₂) ∈
          tensorHyperplane (LinearMap.ker φ₁) (LinearMap.ker φ₂) := by
      intro z
      refine TensorProduct.induction_on z ?_ ?_ ?_
      · simp
      · intro v₁ v₂
        let a : V₁ := v₁ - φ₁ v₁ • u₁
        let b : V₂ := v₂ - φ₂ v₂ • u₂
        have ha : a ∈ LinearMap.ker φ₁ := by
          simp [a, LinearMap.mem_ker, map_sub, map_smul, hu₁]
        have hb : b ∈ LinearMap.ker φ₂ := by
          simp [b, LinearMap.mem_ker, map_sub, map_smul, hu₂]
        have hmem1 : a ⊗ₜ[ℝ] v₂ ∈
            LinearMap.range (TensorProduct.map (LinearMap.ker φ₁).subtype (LinearMap.id : V₂ →ₗ[ℝ] V₂)) :=
          ⟨⟨a, ha⟩ ⊗ₜ[ℝ] v₂, rfl⟩
        have hmem2 : (φ₁ v₁ • u₁) ⊗ₜ[ℝ] b ∈
            LinearMap.range (TensorProduct.map (LinearMap.id : V₁ →ₗ[ℝ] V₁) (LinearMap.ker φ₂).subtype) :=
          ⟨(φ₁ v₁ • u₁) ⊗ₜ[ℝ] ⟨b, hb⟩, rfl⟩
        have heq : v₁ ⊗ₜ[ℝ] v₂ - tensorFunctional φ₁ φ₂ (v₁ ⊗ₜ[ℝ] v₂) • (u₁ ⊗ₜ[ℝ] u₂) =
            a ⊗ₜ[ℝ] v₂ + (φ₁ v₁ • u₁) ⊗ₜ[ℝ] b := by
          simp only [a, b, tensorFunctional_tmul, TensorProduct.sub_tmul, TensorProduct.tmul_sub,
            TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, mul_comm (φ₂ v₂) (φ₁ v₁)]
          abel
        rw [heq]
        exact Submodule.add_mem_sup hmem1 hmem2
      · intro x y hx hy
        have heq : (x + y) - tensorFunctional φ₁ φ₂ (x + y) • (u₁ ⊗ₜ[ℝ] u₂) =
            (x - tensorFunctional φ₁ φ₂ x • (u₁ ⊗ₜ[ℝ] u₂)) +
              (y - tensorFunctional φ₁ φ₂ y • (u₁ ⊗ₜ[ℝ] u₂)) := by
          rw [map_add, add_smul]
          abel
        rw [heq]
        exact Submodule.add_mem _ hx hy
    intro z hz
    have h := hdecomp z
    rw [LinearMap.mem_ker.mp hz, zero_smul, sub_zero] at h
    exact h

/-- The coordinate-difference functional `x ↦ x i - x j` on `Fin n → ℝ`. -/
private def diffFunc {n : ℕ} (i j : Fin n) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun x := x i - x j
  map_add' x y := by simp; ring
  map_smul' c x := by simp; ring

private lemma graphicHyperplane_eq_ker {n : ℕ} (i j : Fin n) :
    graphicHyperplane i j = LinearMap.ker (diffFunc i j) := by
  ext x
  simp [graphicHyperplane, diffFunc, sub_eq_zero]

private lemma exists_diffFunc_eq_one {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ∃ u : Fin n → ℝ, diffFunc i j u = 1 := by
  refine ⟨Pi.single i (1 : ℝ), ?_⟩
  simp [diffFunc, hij.symm]

/-- Combinatorial obstruction (`U_{2,4}` is not graphic): no four pairwise distinct non-loop
pairs `(a_k, b_k)` on a type `Q` can have both `(a₂, b₂)` and `(a₃, b₃)` forced by equating
`(a₀, b₀)` and `(a₁, b₁)` across all functions `f : Q → ℝ`. -/
private lemma no_four_dependent_pairs {Q : Type*}
    (a b : Fin 4 → Q)
    (hne : ∀ k, a k ≠ b k)
    (hdiff : ∀ j k, j ≠ k → ¬ ((a j = a k ∧ b j = b k) ∨ (a j = b k ∧ b j = a k)))
    (hdep : ∀ f : Q → ℝ, f (a 0) = f (b 0) → f (a 1) = f (b 1) →
      f (a 2) = f (b 2) ∧ f (a 3) = f (b 3)) :
    False := by
  classical
  have hmem : ∀ k : Fin 4, (k = 2 ∨ k = 3) →
      (a k = a 0 ∨ a k = b 0 ∨ a k = a 1 ∨ a k = b 1) ∧
      (b k = a 0 ∨ b k = b 0 ∨ b k = a 1 ∨ b k = b 1) := by
    intro k hk
    have hnot : ∀ x : Q, x ≠ a 0 → x ≠ b 0 → x ≠ a 1 → x ≠ b 1 → a k ≠ x ∧ b k ≠ x := by
      intro x h1 h2 h3 h4
      let f : Q → ℝ := fun q => if q = x then 1 else 0
      have hf0 : f (a 0) = f (b 0) := by simp [f, h1.symm, h2.symm]
      have hf1 : f (a 1) = f (b 1) := by simp [f, h3.symm, h4.symm]
      have hfk : f (a k) = f (b k) := by
        obtain ⟨hf2, hf3⟩ := hdep f hf0 hf1
        rcases hk with rfl | rfl
        · exact hf2
        · exact hf3
      constructor
      · intro heq
        rw [heq] at hfk
        simp only [f, ↓reduceIte] at hfk
        split_ifs at hfk with hb
        · exact hne k (heq.trans hb.symm)
        · norm_num at hfk
      · intro heq
        rw [heq] at hfk
        simp only [f, ↓reduceIte] at hfk
        split_ifs at hfk with ha
        · exact hne k (ha.trans heq.symm)
        · norm_num at hfk
    constructor
    · by_contra h
      push Not at h
      exact (hnot (a k) h.1 h.2.1 h.2.2.1 h.2.2.2).1 rfl
    · by_contra h
      push Not at h
      exact (hnot (b k) h.1 h.2.1 h.2.2.1 h.2.2.2).2 rfl
  obtain ⟨ha2, hb2⟩ := hmem 2 (Or.inl rfl)
  obtain ⟨ha3, hb3⟩ := hmem 3 (Or.inr rfl)
  have htriple : ∀ x y z : Q,
      ((a 0 = x ∧ b 0 = y) ∨ (a 0 = y ∧ b 0 = x)) →
      ((a 1 = x ∧ b 1 = z) ∨ (a 1 = z ∧ b 1 = x)) →
      (a 2 = x ∨ a 2 = y ∨ a 2 = z) → (b 2 = x ∨ b 2 = y ∨ b 2 = z) →
      (a 3 = x ∨ a 3 = y ∨ a 3 = z) → (b 3 = x ∨ b 3 = y ∨ b 3 = z) → False := by
    intro x y z h0 h1 ha2' hb2' ha3' hb3'
    have hforce : ∀ k : Fin 4, k ≠ 0 → k ≠ 1 →
        (a k = x ∨ a k = y ∨ a k = z) → (b k = x ∨ b k = y ∨ b k = z) →
        (a k = y ∧ b k = z) ∨ (a k = z ∧ b k = y) := by
      intro k hk0 hk1 hak hbk
      rcases hak with hax | hay | haz <;> rcases hbk with hbx | hby | hbz
      · exact False.elim (hne k (hax.trans hbx.symm))
      · exfalso; apply hdiff 0 k hk0.symm
        rcases h0 with ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩
        · exact Or.inl ⟨ha0.trans hax.symm, hb0.trans hby.symm⟩
        · exact Or.inr ⟨ha0.trans hby.symm, hb0.trans hax.symm⟩
      · exfalso; apply hdiff 1 k hk1.symm
        rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
        · exact Or.inl ⟨ha1.trans hax.symm, hb1.trans hbz.symm⟩
        · exact Or.inr ⟨ha1.trans hbz.symm, hb1.trans hax.symm⟩
      · exfalso; apply hdiff 0 k hk0.symm
        rcases h0 with ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩
        · exact Or.inr ⟨ha0.trans hbx.symm, hb0.trans hay.symm⟩
        · exact Or.inl ⟨ha0.trans hay.symm, hb0.trans hbx.symm⟩
      · exact False.elim (hne k (hay.trans hby.symm))
      · exact Or.inl ⟨hay, hbz⟩
      · exfalso; apply hdiff 1 k hk1.symm
        rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
        · exact Or.inr ⟨ha1.trans hbx.symm, hb1.trans haz.symm⟩
        · exact Or.inl ⟨ha1.trans haz.symm, hb1.trans hbx.symm⟩
      · exact Or.inr ⟨haz, hby⟩
      · exact False.elim (hne k (haz.trans hbz.symm))
    have h2 := hforce 2 (by decide) (by decide) ha2' hb2'
    have h3 := hforce 3 (by decide) (by decide) ha3' hb3'
    apply hdiff 2 3 (by decide)
    rcases h2 with ⟨ha2y, hb2z⟩ | ⟨ha2z, hb2y⟩ <;> rcases h3 with ⟨ha3y, hb3z⟩ | ⟨ha3z, hb3y⟩
    · exact Or.inl ⟨ha2y.trans ha3y.symm, hb2z.trans hb3z.symm⟩
    · exact Or.inr ⟨ha2y.trans hb3y.symm, hb2z.trans ha3z.symm⟩
    · exact Or.inr ⟨ha2z.trans hb3z.symm, hb2y.trans ha3y.symm⟩
    · exact Or.inl ⟨ha2z.trans ha3z.symm, hb2y.trans hb3y.symm⟩
  by_cases h1 : a 1 = a 0
  · exact htriple (a 0) (b 0) (b 1) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨h1, rfl⟩)
      (by rcases ha2 with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inl (h.trans h1)
          · exact Or.inr (Or.inr h))
      (by rcases hb2 with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inl (h.trans h1)
          · exact Or.inr (Or.inr h))
      (by rcases ha3 with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inl (h.trans h1)
          · exact Or.inr (Or.inr h))
      (by rcases hb3 with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inl (h.trans h1)
          · exact Or.inr (Or.inr h))
  · by_cases h2 : a 1 = b 0
    · exact htriple (b 0) (a 0) (b 1) (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨h2, rfl⟩)
        (by rcases ha2 with h | h | h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inl h
            · exact Or.inl (h.trans h2)
            · exact Or.inr (Or.inr h))
        (by rcases hb2 with h | h | h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inl h
            · exact Or.inl (h.trans h2)
            · exact Or.inr (Or.inr h))
        (by rcases ha3 with h | h | h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inl h
            · exact Or.inl (h.trans h2)
            · exact Or.inr (Or.inr h))
        (by rcases hb3 with h | h | h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inl h
            · exact Or.inl (h.trans h2)
            · exact Or.inr (Or.inr h))
    · by_cases h3 : b 1 = a 0
      · exact htriple (a 0) (b 0) (a 1) (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, h3⟩)
          (by rcases ha2 with h | h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
              · exact Or.inl (h.trans h3))
          (by rcases hb2 with h | h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
              · exact Or.inl (h.trans h3))
          (by rcases ha3 with h | h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
              · exact Or.inl (h.trans h3))
          (by rcases hb3 with h | h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
              · exact Or.inl (h.trans h3))
      · by_cases h4 : b 1 = b 0
        · exact htriple (b 0) (a 0) (a 1) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, h4⟩)
            (by rcases ha2 with h | h | h | h
                · exact Or.inr (Or.inl h)
                · exact Or.inl h
                · exact Or.inr (Or.inr h)
                · exact Or.inl (h.trans h4))
            (by rcases hb2 with h | h | h | h
                · exact Or.inr (Or.inl h)
                · exact Or.inl h
                · exact Or.inr (Or.inr h)
                · exact Or.inl (h.trans h4))
            (by rcases ha3 with h | h | h | h
                · exact Or.inr (Or.inl h)
                · exact Or.inl h
                · exact Or.inr (Or.inr h)
                · exact Or.inl (h.trans h4))
            (by rcases hb3 with h | h | h | h
                · exact Or.inr (Or.inl h)
                · exact Or.inl h
                · exact Or.inr (Or.inr h)
                · exact Or.inl (h.trans h4))
        · -- Disjoint case: `{a 0, b 0}` and `{a 1, b 1}` are disjoint.
          let f : Q → ℝ := fun q => if q = a 0 ∨ q = b 0 then 1 else 0
          have hf0 : f (a 0) = f (b 0) := by simp [f]
          have hf1 : f (a 1) = f (b 1) := by simp [f, h1, h2, h3, h4]
          have hf2 : f (a 2) = f (b 2) := (hdep f hf0 hf1).1
          rcases ha2 with ha2' | ha2' | ha2' | ha2' <;>
            rcases hb2 with hb2' | hb2' | hb2' | hb2'
          · exact hne 2 (ha2'.trans hb2'.symm)
          · exact hdiff 0 2 (by decide) (Or.inl ⟨ha2'.symm, hb2'.symm⟩)
          · simp [f, ha2', hb2', h1, h2] at hf2
          · simp [f, ha2', hb2', h3, h4] at hf2
          · exact hdiff 0 2 (by decide) (Or.inr ⟨hb2'.symm, ha2'.symm⟩)
          · exact hne 2 (ha2'.trans hb2'.symm)
          · simp [f, ha2', hb2', h1, h2] at hf2
          · simp [f, ha2', hb2', h3, h4] at hf2
          · simp [f, ha2', hb2', h1, h2] at hf2
          · simp [f, ha2', hb2', h1, h2] at hf2
          · exact hne 2 (ha2'.trans hb2'.symm)
          · exact hdiff 1 2 (by decide) (Or.inl ⟨ha2'.symm, hb2'.symm⟩)
          · simp [f, ha2', hb2', h3, h4] at hf2
          · simp [f, ha2', hb2', h3, h4] at hf2
          · exact hdiff 1 2 (by decide) (Or.inr ⟨hb2'.symm, ha2'.symm⟩)
          · exact hne 2 (ha2'.trans hb2'.symm)

/-! ### Explicit `K₄ ⊗ K₃` counterexample -/

private abbrev V43 : Type := (Fin 4 → ℝ) ⊗[ℝ] (Fin 3 → ℝ)

private noncomputable def α (i j : Fin 4) (p q : Fin 3) : V43 →ₗ[ℝ] ℝ :=
  tensorFunctional (diffFunc i j) (diffFunc p q)

private noncomputable def H (i j : Fin 4) (p q : Fin 3) : Submodule ℝ V43 :=
  tensorHyperplane (graphicHyperplane i j) (graphicHyperplane p q)

private lemma H_eq_ker {i j : Fin 4} {p q : Fin 3} (hij : i ≠ j) (hpq : p ≠ q) :
    H i j p q = LinearMap.ker (α i j p q) := by
  simp only [H, α, graphicHyperplane_eq_ker]
  exact tensorHyperplane_eq_ker _ _ (exists_diffFunc_eq_one hij) (exists_diffFunc_eq_one hpq)

private lemma H_mem_tensorArrangement {i j : Fin 4} {p q : Fin 3} (hij : i ≠ j) (hpq : p ≠ q) :
    H i j p q ∈ tensorArrangement
      (graphicArrangement (⊤ : SimpleGraph (Fin 4)))
      (graphicArrangement (⊤ : SimpleGraph (Fin 3))) :=
  ⟨graphicHyperplane i j, ⟨i, j, hij, rfl⟩, graphicHyperplane p q, ⟨p, q, hpq, rfl⟩, rfl⟩

/-- The four hyperplanes `S₀, S₁, S₂, S₃` contracted to form the codimension-4 flat `F`. -/
private noncomputable def Sfunc : Fin 4 → (V43 →ₗ[ℝ] ℝ)
  | 0 => α 2 3 0 1
  | 1 => α 0 2 1 2
  | 2 => α 1 3 1 2
  | 3 => α 0 3 0 2

private noncomputable def Shyp : Fin 4 → Submodule ℝ V43
  | 0 => H 2 3 0 1
  | 1 => H 0 2 1 2
  | 2 => H 1 3 1 2
  | 3 => H 0 3 0 2

/-- The four hyperplanes `T₀, T₁, T₂, T₃` forming a `U_{2,4}` configuration on `F`. -/
private noncomputable def Tfunc : Fin 4 → (V43 →ₗ[ℝ] ℝ)
  | 0 => α 0 1 0 1
  | 1 => α 0 1 1 2
  | 2 => α 0 1 0 2
  | 3 => α 1 2 0 2

private noncomputable def Thyp : Fin 4 → Submodule ℝ V43
  | 0 => H 0 1 0 1
  | 1 => H 0 1 1 2
  | 2 => H 0 1 0 2
  | 3 => H 1 2 0 2

private lemma Shyp_eq_ker (r : Fin 4) : Shyp r = LinearMap.ker (Sfunc r) := by
  fin_cases r <;> exact H_eq_ker (by decide) (by decide)

private lemma Thyp_eq_ker (k : Fin 4) : Thyp k = LinearMap.ker (Tfunc k) := by
  fin_cases k <;> exact H_eq_ker (by decide) (by decide)

private lemma Shyp_mem (r : Fin 4) :
    Shyp r ∈ tensorArrangement
      (graphicArrangement (⊤ : SimpleGraph (Fin 4)))
      (graphicArrangement (⊤ : SimpleGraph (Fin 3))) := by
  fin_cases r <;> exact H_mem_tensorArrangement (by decide) (by decide)

private lemma Thyp_mem (k : Fin 4) :
    Thyp k ∈ tensorArrangement
      (graphicArrangement (⊤ : SimpleGraph (Fin 4)))
      (graphicArrangement (⊤ : SimpleGraph (Fin 3))) := by
  fin_cases k <;> exact H_mem_tensorArrangement (by decide) (by decide)

private lemma Tfunc_2_eq : Tfunc 2 = Tfunc 0 + Tfunc 1 := by
  apply TensorProduct.ext'
  intro v₁ v₂
  simp only [Tfunc, α, LinearMap.add_apply, tensorFunctional_tmul, diffFunc,
    LinearMap.coe_mk, AddHom.coe_mk]
  ring

private lemma Tfunc_3_eq :
    Tfunc 3 = Sfunc 3 - Sfunc 0 + Sfunc 1 - Sfunc 2 - Tfunc 0 - (2 : ℝ) • Tfunc 1 := by
  apply TensorProduct.ext'
  intro v₁ v₂
  simp only [Tfunc, Sfunc, α, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, tensorFunctional_tmul, diffFunc, LinearMap.coe_mk, AddHom.coe_mk]
  ring

private def e4 (i : Fin 4) : Fin 4 → ℝ := Pi.single i 1
private def e3 (p : Fin 3) : Fin 3 → ℝ := Pi.single p 1

private noncomputable def w₁ : V43 := e4 1 ⊗ₜ[ℝ] e3 0
private noncomputable def w₂ : V43 := e4 0 ⊗ₜ[ℝ] e3 1 + e4 2 ⊗ₜ[ℝ] (e3 0 + e3 1)

/-- Explicit witness vectors in `F`, with `W j ∈ T_k ↔ j = k`. -/
private noncomputable def W : Fin 4 → V43
  | 0 => w₂ - w₁
  | 1 => w₁
  | 2 => w₂
  | 3 => w₂ + w₁

private lemma alpha_w₁ (i j : Fin 4) (p q : Fin 3) :
    α i j p q w₁ = (e4 1 i - e4 1 j) * (e3 0 p - e3 0 q) := by
  simp [α, w₁, tensorFunctional_tmul, diffFunc]

private lemma alpha_w₂ (i j : Fin 4) (p q : Fin 3) :
    α i j p q w₂ =
      (e4 0 i - e4 0 j) * (e3 1 p - e3 1 q) +
      (e4 2 i - e4 2 j) * ((e3 0 p + e3 1 p) - (e3 0 q + e3 1 q)) := by
  simp only [α, w₂, map_add, tensorFunctional_tmul, diffFunc, LinearMap.coe_mk, AddHom.coe_mk]
  ring

private lemma Sfunc_w₁ (r : Fin 4) : Sfunc r w₁ = 0 := by
  fin_cases r <;> simp [Sfunc, alpha_w₁, e4, e3]

private lemma Sfunc_w₂ (r : Fin 4) : Sfunc r w₂ = 0 := by
  fin_cases r <;> simp [Sfunc, alpha_w₂, e4, e3]

private lemma Sfunc_W (j r : Fin 4) : Sfunc r (W j) = 0 := by
  fin_cases j <;> simp [W, map_add, map_sub, Sfunc_w₁, Sfunc_w₂]

private lemma Tfunc_w₁ :
    Tfunc 0 w₁ = -1 ∧ Tfunc 1 w₁ = 0 ∧ Tfunc 2 w₁ = -1 ∧ Tfunc 3 w₁ = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp [Tfunc, alpha_w₁, e4, e3]; try norm_num)

private lemma Tfunc_w₂ :
    Tfunc 0 w₂ = -1 ∧ Tfunc 1 w₂ = 1 ∧ Tfunc 2 w₂ = 0 ∧ Tfunc 3 w₂ = -1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp [Tfunc, alpha_w₂, e4, e3]; try norm_num)

private lemma Tfunc_W_self (j : Fin 4) : Tfunc j (W j) = 0 := by
  obtain ⟨h10, h11, _, h13⟩ := Tfunc_w₁
  obtain ⟨h20, _, h22, h23⟩ := Tfunc_w₂
  fin_cases j <;> simp [W, map_add, map_sub, h10, h11, h13, h20, h22, h23]

private lemma Tfunc_W_ne {j k : Fin 4} (hjk : j ≠ k) : Tfunc k (W j) ≠ 0 := by
  obtain ⟨h10, h11, h12, h13⟩ := Tfunc_w₁
  obtain ⟨h20, h21, h22, h23⟩ := Tfunc_w₂
  fin_cases j <;> fin_cases k <;>
    first
    | exact absurd rfl hjk
    | (simp [W, map_add, map_sub, h10, h11, h12, h13, h20, h21, h22, h23]; try norm_num)

end OMA.MO158015

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_158015.main) := by
  intro hmain
  obtain ⟨m, G, e, he⟩ :=
    hmain 4 3 (⊤ : SimpleGraph (Fin 4)) (⊤ : SimpleGraph (Fin 3))
  -- Extract edge pairs `(u r, v r)` for `S_r` and `(p k, q k)` for `T_k`.
  have hS_ex : ∀ r : Fin 4, ∃ u v : Fin m,
      Submodule.map e.toLinearMap (OMA.MO158015.Shyp r) = OMA.S_mo_158015.graphicHyperplane u v := by
    intro r
    have hmem : Submodule.map e.toLinearMap (OMA.MO158015.Shyp r) ∈
        OMA.S_mo_158015.graphicArrangement G := by
      rw [← he]
      exact ⟨OMA.MO158015.Shyp r, OMA.MO158015.Shyp_mem r, rfl⟩
    rcases hmem with ⟨u, v, _, huv⟩
    exact ⟨u, v, huv⟩
  have hT_ex : ∀ k : Fin 4, ∃ p q : Fin m,
      Submodule.map e.toLinearMap (OMA.MO158015.Thyp k) = OMA.S_mo_158015.graphicHyperplane p q := by
    intro k
    have hmem : Submodule.map e.toLinearMap (OMA.MO158015.Thyp k) ∈
        OMA.S_mo_158015.graphicArrangement G := by
      rw [← he]
      exact ⟨OMA.MO158015.Thyp k, OMA.MO158015.Thyp_mem k, rfl⟩
    rcases hmem with ⟨p, q, _, hpq⟩
    exact ⟨p, q, hpq⟩
  choose u v huv using hS_ex
  choose p q hpq using hT_ex
  have hS_iff : ∀ (r : Fin 4) (x : OMA.MO158015.V43),
      OMA.MO158015.Sfunc r x = 0 ↔ e x (u r) = e x (v r) := by
    intro r x
    have h1 : OMA.MO158015.Sfunc r x = 0 ↔ x ∈ OMA.MO158015.Shyp r := by
      rw [OMA.MO158015.Shyp_eq_ker, LinearMap.mem_ker]
    have h2 : x ∈ OMA.MO158015.Shyp r ↔ e x ∈ Submodule.map e.toLinearMap (OMA.MO158015.Shyp r) := by
      constructor
      · intro hx; exact ⟨x, hx, rfl⟩
      · rintro ⟨y, hy, hye⟩
        have : y = x := e.injective hye
        rwa [← this]
    rw [h1, h2, huv r]
    rfl
  have hT_iff : ∀ (k : Fin 4) (x : OMA.MO158015.V43),
      OMA.MO158015.Tfunc k x = 0 ↔ e x (p k) = e x (q k) := by
    intro k x
    have h1 : OMA.MO158015.Tfunc k x = 0 ↔ x ∈ OMA.MO158015.Thyp k := by
      rw [OMA.MO158015.Thyp_eq_ker, LinearMap.mem_ker]
    have h2 : x ∈ OMA.MO158015.Thyp k ↔ e x ∈ Submodule.map e.toLinearMap (OMA.MO158015.Thyp k) := by
      constructor
      · intro hx; exact ⟨x, hx, rfl⟩
      · rintro ⟨y, hy, hye⟩
        have : y = x := e.injective hye
        rwa [← this]
    rw [h1, h2, hpq k]
    rfl
  -- Quotient `Fin m` by the four contracted edges `(u r, v r)`.
  let R : Fin m → Fin m → Prop := fun c d => ∃ r : Fin 4, c = u r ∧ d = v r
  let Q := Quot R
  let a : Fin 4 → Q := fun k => Quot.mk R (p k)
  let b : Fin 4 → Q := fun k => Quot.mk R (q k)
  have liftW : ∀ j : Fin 4, ∃ g : Q → ℝ, ∀ c : Fin m, g (Quot.mk R c) = e (OMA.MO158015.W j) c := by
    intro j
    refine ⟨Quot.lift (e (OMA.MO158015.W j)) ?_, fun _ => rfl⟩
    rintro c d ⟨r, rfl, rfl⟩
    exact (hS_iff r (OMA.MO158015.W j)).mp (OMA.MO158015.Sfunc_W j r)
  have hne : ∀ k : Fin 4, a k ≠ b k := by
    intro k hEq
    let j : Fin 4 := if k = 0 then 1 else 0
    have hjk : j ≠ k := by fin_cases k <;> decide
    obtain ⟨g, hg⟩ := liftW j
    have heq : e (OMA.MO158015.W j) (p k) = e (OMA.MO158015.W j) (q k) := by
      rw [← hg (p k), ← hg (q k)]
      exact congrArg g hEq
    exact OMA.MO158015.Tfunc_W_ne hjk ((hT_iff k (OMA.MO158015.W j)).mpr heq)
  have hdiff : ∀ j k : Fin 4, j ≠ k →
      ¬ ((a j = a k ∧ b j = b k) ∨ (a j = b k ∧ b j = a k)) := by
    intro j k hjk hpair
    obtain ⟨g, hg⟩ := liftW j
    have hgj : g (a j) = g (b j) := by
      rw [hg (p j), hg (q j)]
      exact (hT_iff j (OMA.MO158015.W j)).mp (OMA.MO158015.Tfunc_W_self j)
    have hgk : g (a k) = g (b k) := by
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; exact hgj
      · rw [← h2, ← h1]; exact hgj.symm
    have heq : e (OMA.MO158015.W j) (p k) = e (OMA.MO158015.W j) (q k) := by
      rw [← hg (p k), ← hg (q k)]
      exact hgk
    exact OMA.MO158015.Tfunc_W_ne hjk ((hT_iff k (OMA.MO158015.W j)).mpr heq)
  have hdep : ∀ f : Q → ℝ, f (a 0) = f (b 0) → f (a 1) = f (b 1) →
      f (a 2) = f (b 2) ∧ f (a 3) = f (b 3) := by
    intro f hf0 hf1
    let y : Fin m → ℝ := fun c => f (Quot.mk R c)
    let x : OMA.MO158015.V43 := e.symm y
    have hex : e x = y := e.apply_symm_apply y
    have hSx : ∀ r : Fin 4, OMA.MO158015.Sfunc r x = 0 := by
      intro r
      rw [hS_iff r x, hex]
      exact congrArg f (Quot.sound ⟨r, rfl, rfl⟩)
    have hT0 : OMA.MO158015.Tfunc 0 x = 0 := by
      rw [hT_iff 0 x, hex]; exact hf0
    have hT1 : OMA.MO158015.Tfunc 1 x = 0 := by
      rw [hT_iff 1 x, hex]; exact hf1
    have hT2 : OMA.MO158015.Tfunc 2 x = 0 := by
      rw [OMA.MO158015.Tfunc_2_eq, LinearMap.add_apply, hT0, hT1, add_zero]
    have hT3 : OMA.MO158015.Tfunc 3 x = 0 := by
      rw [OMA.MO158015.Tfunc_3_eq]
      simp [hSx 0, hSx 1, hSx 2, hSx 3, hT0, hT1]
    exact ⟨by simpa [y, a, b, hex] using (hT_iff 2 x).mp hT2,
      by simpa [y, a, b, hex] using (hT_iff 3 x).mp hT3⟩
  exact OMA.MO158015.no_four_dependent_pairs a b hne hdiff hdep
