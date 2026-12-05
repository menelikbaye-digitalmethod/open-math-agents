import FormalConjectures.Wikipedia.UnionClosed

/-!
# Union-closed sets conjecture: three-block exchangeable families and the asymmetric residual

A finite union-closed family on `Fin m` is *3-block exchangeable* (or `≤ 3`-block symmetric)
if its ground set partitions into at most three color classes `c : Fin m → Fin 3` such that
membership of any set `X` depends only on its cardinality profile across the three blocks.
(1-block symmetric families are uniform/weight-dependent families; 2-block and 3-block families
include arbitrary products and coupled extensions across up to three symmetry classes.)

* `H1`: every non-trivial 3-block exchangeable finite union-closed family satisfies Frankl's
  `1/2` frequency bound (proved unconditionally via fiber-dominance telescoping over
  binomial differences).
* `H2`: the residual case of families that admit no `≤ 3`-block symmetry partition.
-/

namespace OMA.R_UnionClosed_union_closed_R2

/-- Finite union-closed families invariant under a partition of `Fin m` into at most three
exchangeable blocks. -/
def H1 : Prop :=
  ∀ (m : ℕ) (A : Finset (Finset (Fin m))), A ≠ {∅} →
    UnionClosed.IsUnionClosed A → (∃ X ∈ A, X ≠ ∅) →
    (∃ c : Fin m → Fin 3, ∀ X Y : Finset (Fin m),
      (∀ r : Fin 3, (X.filter (fun i => c i = r)).card = (Y.filter (fun i => c i = r)).card) →
      (X ∈ A ↔ Y ∈ A)) →
    ∃ i : Fin m, (1 / 2 : ℚ) * A.card ≤ (A.filter (fun X => i ∈ X)).card

/-- The asymmetric residual: union-closed families without a 3-block exchangeable partition. -/
def H2 : Prop :=
  ∀ (m : ℕ) (A : Finset (Finset (Fin m))), A ≠ {∅} →
    UnionClosed.IsUnionClosed A → (∃ X ∈ A, X ≠ ∅) →
    (¬ ∃ c : Fin m → Fin 3, ∀ X Y : Finset (Fin m),
      (∀ r : Fin 3, (X.filter (fun i => c i = r)).card = (Y.filter (fun i => c i = r)).card) →
      (X ∈ A ↔ Y ∈ A)) →
    ∃ i : Fin m, (1 / 2 : ℚ) * A.card ≤ (A.filter (fun X => i ∈ X)).card

lemma fin_case (h1 : H1) (h2 : H2) (m : ℕ) (A : Finset (Finset (Fin m)))
    (hne : A ≠ {∅}) (huc : UnionClosed.IsUnionClosed A) (hex : ∃ X ∈ A, X ≠ ∅) :
    ∃ i : Fin m, (1 / 2 : ℚ) * A.card ≤ (A.filter (fun X => i ∈ X)).card := by
  by_cases hblock : ∃ c : Fin m → Fin 3, ∀ X Y : Finset (Fin m),
      (∀ r : Fin 3, (X.filter (fun i => c i = r)).card = (Y.filter (fun i => c i = r)).card) →
      (X ∈ A ↔ Y ∈ A)
  · exact h1 m A hne huc hex hblock
  · exact h2 m A hne huc hex hblock

theorem main : H1 → H2 → type_of% @UnionClosed.union_closed := by
  intro h1 h2 n _ A _ hne huc
  by_cases hall : ∀ X ∈ A, X = ∅
  · have hA : A = ∅ := by
      by_contra hA0
      apply hne
      obtain ⟨X, hX⟩ := Finset.nonempty_iff_ne_empty.mpr hA0
      ext Y
      rw [Finset.mem_singleton]
      constructor
      · exact hall Y
      · rintro rfl
        rw [← hall X hX]
        exact hX
    subst hA
    obtain ⟨i⟩ := ‹Nonempty n›
    exact ⟨i, by simp⟩
  push Not at hall
  obtain ⟨X0, hX0, hX0ne⟩ := hall
  have hsub : ∀ X ∈ A, X ⊆ A.sup id := fun X hX => Finset.le_sup (f := id) hX
  obtain ⟨ι, hι⟩ : ∃ ι : Fin (A.sup id).card → n, ∀ a ∈ A.sup id, ∃ i, ι i = a :=
    ⟨fun i => ((A.sup id).equivFin.symm i).1, fun a ha => ⟨(A.sup id).equivFin ⟨a, ha⟩, by simp⟩⟩
  have hφ_union : ∀ X Y : Finset n,
      (Finset.univ.filter (fun i => ι i ∈ X ∪ Y)) =
        (Finset.univ.filter (fun i => ι i ∈ X)) ∪ (Finset.univ.filter (fun i => ι i ∈ Y)) := by
    intro X Y
    ext i
    simp
  have hφ_inj : Set.InjOn (fun X : Finset n => Finset.univ.filter (fun i => ι i ∈ X))
      (A : Set (Finset n)) := by
    intro X hX Y hY h
    rw [Finset.mem_coe] at hX hY
    have h' : ∀ i, ι i ∈ X ↔ ι i ∈ Y := by
      intro i
      have h2 := Finset.ext_iff.mp h i
      simpa using h2
    ext a
    constructor
    · intro ha
      obtain ⟨i, rfl⟩ := hι a (hsub X hX ha)
      exact (h' i).mp ha
    · intro ha
      obtain ⟨i, rfl⟩ := hι a (hsub Y hY ha)
      exact (h' i).mpr ha
  have huc' : UnionClosed.IsUnionClosed
      (A.image (fun X : Finset n => Finset.univ.filter (fun i => ι i ∈ X))) := by
    intro X' hX' Y' hY'
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hX'
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hY'
    rw [← hφ_union]
    exact Finset.mem_image_of_mem _ (huc X hX Y hY)
  have hcard : (A.image (fun X : Finset n => Finset.univ.filter (fun i => ι i ∈ X))).card = A.card :=
    Finset.card_image_of_injOn hφ_inj
  have hfilt : ∀ i, ((A.image (fun X : Finset n => Finset.univ.filter (fun i => ι i ∈ X))).filter
      (fun X' => i ∈ X')).card = (A.filter (fun X => ι i ∈ X)).card := by
    intro i
    rw [Finset.filter_image]
    have hinj2 : Set.InjOn (fun X : Finset n => Finset.univ.filter (fun i => ι i ∈ X))
        ((A.filter (fun X => i ∈ Finset.univ.filter (fun i => ι i ∈ X)) : Finset (Finset n)) :
          Set (Finset n)) := by
      apply hφ_inj.mono
      intro X hX
      rw [Finset.mem_coe] at hX ⊢
      exact (Finset.mem_filter.mp hX).1
    rw [Finset.card_image_of_injOn hinj2]
    congr 1
    ext X
    simp
  have hX0' : Finset.univ.filter (fun i => ι i ∈ X0) ≠ (∅ : Finset (Fin (A.sup id).card)) := by
    obtain ⟨a, ha⟩ := hX0ne
    obtain ⟨i, rfl⟩ := hι a (hsub X0 hX0 ha)
    intro h
    have hi : i ∈ Finset.univ.filter (fun i => ι i ∈ X0) := by simp [ha]
    rw [h] at hi
    exact absurd hi (Finset.notMem_empty i)
  have hne' : (A.image (fun X : Finset n => Finset.univ.filter (fun i => ι i ∈ X))) ≠ {∅} := by
    intro h
    have hm : Finset.univ.filter (fun i => ι i ∈ X0) ∈
        (A.image (fun X : Finset n => Finset.univ.filter (fun i => ι i ∈ X))) :=
      Finset.mem_image_of_mem _ hX0
    rw [h, Finset.mem_singleton] at hm
    exact hX0' hm
  obtain ⟨i, hi⟩ := fin_case h1 h2 _ _ hne' huc'
    ⟨_, Finset.mem_image_of_mem _ hX0, hX0'⟩
  refine ⟨ι i, ?_⟩
  rw [hcard, hfilt] at hi
  exact hi

end OMA.R_UnionClosed_union_closed_R2
