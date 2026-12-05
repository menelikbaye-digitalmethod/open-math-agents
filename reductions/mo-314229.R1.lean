import OMAStatements.S_mo_314229

/-! A finite packing certificate for the oblong problem. Each oblong carries a
square label, a local origin and a rotation. Matching the area in every label
removes the need to exhibit a covering rectangle separately for each cell.
All square sides are even since the area of each oblong is even. -/

namespace OMA.R_mo_314229_R1
open OMA.S_mo_314229

/-- Pairwise separated rectangles of full total area tile their containing square. -/
def H1 : Prop :=
  ∀ (s : ℕ) (A : Finset ℕ) (x y : ℕ → ℕ) (r : ℕ → Bool), 0 < s →
    (∀ k ∈ A, x k + wd k (r k) ≤ s ∧ y k + ht k (r k) ≤ s) →
    (∀ k ∈ A, ∀ l ∈ A, k ≠ l →
      x k + wd k (r k) ≤ x l ∨ x l + wd l (r l) ≤ x k ∨
      y k + ht k (r k) ≤ y l ∨ y l + ht l (r l) ≤ y k) →
    (∑ k ∈ A, k * (k+1)) = s*s → Tiles A

/-- Find integer coordinates, labels, and positive even side lengths satisfying
the area, boundary and separation constraints. -/
def H2 : Prop :=
  ∃ (N g : ℕ) (f : ℕ → Fin (g+2)) (t : Fin (g+2) → ℕ)
    (x y : ℕ → ℕ) (r : ℕ → Bool),
    let side := fun i => 2 * (t i + 1)
    (∀ i, (∑ k ∈ (Finset.Icc 1 N).filter (fun k => f k = i), k*(k+1)) = side i * side i) ∧
    (∀ k ∈ Finset.Icc 1 N, x k + wd k (r k) ≤ side (f k) ∧ y k + ht k (r k) ≤ side (f k)) ∧
    (∀ k ∈ Finset.Icc 1 N, ∀ l ∈ Finset.Icc 1 N, k ≠ l → f k = f l →
      x k + wd k (r k) ≤ x l ∨ x l + wd l (r l) ≤ x k ∨
      y k + ht k (r k) ≤ y l ∨ y l + ht l (r l) ≤ y k)

theorem main : H1 → H2 → type_of% @OMA.S_mo_314229.main := by
  rintro cover ⟨N,g,f,t,x,y,r,area,bounds,separate⟩
  let group (i : Fin (g+2)) := (Finset.Icc 1 N).filter (fun k => f k = i)
  have nonempty (i : Fin (g+2)) : (group i).Nonempty := by
    by_contra! h
    have e := area i
    change (∑ k ∈ group i, k*(k+1)) = _ at e
    rw [h] at e
    simp at e
  have inj : Function.Injective group := by
    intro i j h
    obtain ⟨k,hk⟩ := nonempty i
    have hj : k ∈ group j := h ▸ hk
    exact (Finset.mem_filter.mp hk).2.symm.trans (Finset.mem_filter.mp hj).2
  refine ⟨N, Finset.univ.image group, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]
    omega
  · intro A hA
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hA
    refine ⟨Finset.filter_subset _ _, cover (2*(t i+1)) _ x y r (by omega) ?_ ?_ (area i)⟩
    · intro k hk
      obtain ⟨hk,eq⟩ := Finset.mem_filter.mp hk
      simpa only [eq] using bounds k hk
    · intro k hk l hl hne
      obtain ⟨hk,ek⟩ := Finset.mem_filter.mp hk
      obtain ⟨hl,el⟩ := Finset.mem_filter.mp hl
      exact separate k hk l hl hne (ek.trans el.symm)
  · intro k hk
    refine ⟨group (f k), ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩,
      Finset.mem_filter.mpr ⟨hk,rfl⟩⟩, ?_⟩
    rintro A ⟨hA,hkA⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hA
    exact congrArg group (Finset.mem_filter.mp hkA).2.symm

end OMA.R_mo_314229_R1
