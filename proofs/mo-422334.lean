import OMAStatements.S_mo_422334
import Mathlib

/-!
# The finitary permutations of the real line have no countably infinite normal subgroup

Let `G` be the group of the permutations of `ℝ` that move only finitely many points.

* `G` is uncountable: the transpositions `(0 x)` are pairwise different.
* `G` is locally finite: finitely many elements of `G` move only points of a finite set `U`, and
  the permutations fixing every point outside `U` form a finite subgroup.
* A normal subgroup `N` with an element `g ≠ 1` is uncountable. Take `x` with `g x ≠ x`. For a
  point `z` fixed by `g` and different from `x` and `g x`, the conjugate of `g` by the
  transposition `(x z)` lies in `N` and maps `z` to `g x`, while for another such point `z'` the
  conjugate by `(x z')` fixes `z`. So these conjugates are pairwise different, and there are
  uncountably many such points `z`.

Hence no normal subgroup of `G` is countable and infinite.
-/

open OMA.S_mo_422334

/-- The permutations of the real line that move only finitely many points. -/
def OMA.FSym422334 : Subgroup (Equiv.Perm ℝ) where
  carrier := {σ | {x | σ x ≠ x}.Finite}
  mul_mem' := by
    intro σ τ hσ hτ
    refine (hσ.union hτ).subset ?_
    intro x hx
    by_contra h
    have h1 : τ x = x := by
      by_contra h1
      exact h (Or.inr h1)
    have h2 : σ x = x := by
      by_contra h2
      exact h (Or.inl h2)
    apply hx
    rw [Equiv.Perm.mul_apply, h1, h2]
  one_mem' := by
    show {x : ℝ | (1 : Equiv.Perm ℝ) x ≠ x}.Finite
    simp
  inv_mem' := by
    intro σ hσ
    refine Set.Finite.subset hσ ?_
    intro x hx h
    apply hx
    rw [Equiv.Perm.inv_eq_iff_eq]
    exact h.symm

/-- The transposition of `x` and `z` moves only finitely many points. -/
theorem OMA.sw422334 (x z : ℝ) : Equiv.swap x z ∈ OMA.FSym422334 := by
  show {w : ℝ | Equiv.swap x z w ≠ w}.Finite
  refine Set.Finite.subset ((Set.finite_singleton z).insert x) ?_
  intro w hw
  by_contra h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
  exact hw (Equiv.swap_apply_of_ne_of_ne h.1 h.2)

theorem OMA.unc422334 : ¬ Countable OMA.FSym422334 := by
  intro hc
  have hinj : Function.Injective
      (fun x : ℝ => (⟨Equiv.swap 0 x, OMA.sw422334 0 x⟩ : OMA.FSym422334)) := by
    intro a b hab
    have h1 := congrArg (fun k : OMA.FSym422334 => (k : Equiv.Perm ℝ) 0) hab
    simpa using h1
  have hR : Countable ℝ := hinj.countable
  exact Cardinal.not_countable_real Set.countable_univ

/-- The points moved by some element of `S`. -/
def OMA.U422334 (S : Finset OMA.FSym422334) : Set ℝ :=
  ⋃ σ ∈ S, {x | (σ : Equiv.Perm ℝ) x ≠ x}

/-- The elements fixing every point outside `U S`. -/
def OMA.K422334 (S : Finset OMA.FSym422334) : Subgroup OMA.FSym422334 where
  carrier := {σ | ∀ x, x ∉ OMA.U422334 S → (σ : Equiv.Perm ℝ) x = x}
  mul_mem' := by
    intro σ τ hσ hτ x hx
    rw [Subgroup.coe_mul, Equiv.Perm.mul_apply, hτ x hx, hσ x hx]
  one_mem' := by
    intro x hx
    rfl
  inv_mem' := by
    intro σ hσ x hx
    rw [Subgroup.coe_inv, Equiv.Perm.inv_eq_iff_eq]
    exact (hσ x hx).symm

theorem OMA.lf422334 : IsLocallyFinite OMA.FSym422334 := by
  intro S
  have hU : (OMA.U422334 S).Finite := Set.Finite.biUnion S.finite_toSet (fun σ _ => σ.2)
  have hle : Subgroup.closure (S : Set OMA.FSym422334) ≤ OMA.K422334 S := by
    rw [Subgroup.closure_le]
    intro σ hσ x hx
    by_contra h
    apply hx
    exact Set.mem_biUnion (Finset.mem_coe.mp hσ) h
  have hfix : ∀ σ : OMA.K422334 S, ∀ x, x ∉ OMA.U422334 S →
      ((σ : OMA.FSym422334) : Equiv.Perm ℝ) x = x := fun σ => σ.2
  have hmaps : ∀ σ : OMA.K422334 S, ∀ u : OMA.U422334 S,
      ((σ : OMA.FSym422334) : Equiv.Perm ℝ) u ∈ OMA.U422334 S := by
    intro σ u
    by_contra h
    have h1 := hfix σ _ h
    have h2 := ((σ : OMA.FSym422334) : Equiv.Perm ℝ).injective h1
    rw [h2] at h
    exact h u.2
  have hUf : Finite (OMA.U422334 S) := hU.to_subtype
  have hKf : Finite (OMA.K422334 S) := by
    apply Finite.of_injective
      (fun (σ : OMA.K422334 S) (u : OMA.U422334 S) => (⟨_, hmaps σ u⟩ : OMA.U422334 S))
    intro σ τ hστ
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro x
    by_cases hx : x ∈ OMA.U422334 S
    · exact congrArg Subtype.val (congrFun hστ ⟨x, hx⟩)
    · rw [hfix σ x hx, hfix τ x hx]
  exact Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_422334.main) := by
  intro h
  obtain ⟨N, hN, hNc, hNi⟩ := h OMA.FSym422334 OMA.unc422334 OMA.lf422334
  obtain ⟨g, hg⟩ := exists_ne (1 : N)
  obtain ⟨p, hp⟩ : ∃ p : Equiv.Perm ℝ, p = ((g : OMA.FSym422334) : Equiv.Perm ℝ) := ⟨_, rfl⟩
  have hp1 : p ≠ 1 := by
    intro h1
    apply hg
    apply Subtype.ext
    apply Subtype.ext
    rw [← hp, h1]
    rfl
  obtain ⟨x, hx⟩ : ∃ x, p x ≠ x := by
    by_contra hall
    apply hp1
    apply Equiv.ext
    intro x
    by_contra hx
    exact hall ⟨x, hx⟩
  have hf : ∀ z : ℝ, ∃ k : N, ∀ w : ℝ,
      ((k : OMA.FSym422334) : Equiv.Perm ℝ) w = Equiv.swap x z (p (Equiv.swap x z w)) := by
    intro z
    refine ⟨⟨(⟨Equiv.swap x z, OMA.sw422334 x z⟩ : OMA.FSym422334) * g.1 *
      (⟨Equiv.swap x z, OMA.sw422334 x z⟩ : OMA.FSym422334)⁻¹, hN.conj_mem g.1 g.2 _⟩, ?_⟩
    intro w
    rw [hp]
    simp [Equiv.Perm.mul_apply, Equiv.swap_inv]
  choose f hf using hf
  have hinj : Set.InjOn f {z | p z = z ∧ z ≠ x ∧ z ≠ p x} := by
    intro z hz z' hz' heq
    by_contra hne
    have e1 : ((f z : OMA.FSym422334) : Equiv.Perm ℝ) z = p x := by
      rw [hf, Equiv.swap_apply_right]
      exact Equiv.swap_apply_of_ne_of_ne hx (Ne.symm hz.2.2)
    have e2 : ((f z' : OMA.FSym422334) : Equiv.Perm ℝ) z = z := by
      rw [hf, Equiv.swap_apply_of_ne_of_ne hz.2.1 hne, hz.1,
        Equiv.swap_apply_of_ne_of_ne hz.2.1 hne]
    rw [heq, e2] at e1
    exact hz.2.2 e1
  have hT : {z | p z = z ∧ z ≠ x ∧ z ≠ p x}.Countable :=
    Set.countable_of_injective_of_countable_image hinj (Set.to_countable _)
  have hF : {z | p z ≠ z}.Finite := by
    rw [hp]
    exact g.1.2
  have huniv : (Set.univ : Set ℝ) ⊆
      {z | p z = z ∧ z ≠ x ∧ z ≠ p x} ∪ ({z | p z ≠ z} ∪ {x, p x}) := by
    intro z _
    by_cases h1 : p z = z
    · by_cases h2 : z = x
      · right
        right
        simp [h2]
      · by_cases h3 : z = p x
        · right
          right
          simp [h3]
        · left
          exact ⟨h1, h2, h3⟩
    · right
      left
      exact h1
  exact Cardinal.not_countable_real
    ((hT.union (hF.countable.union ((Set.finite_singleton (p x)).insert x).countable)).mono huniv)
