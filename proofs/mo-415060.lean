import OMAStatements.S_mo_415060
import Mathlib

open OMA.S_mo_415060

theorem OMA.solution : type_of% @OMA.S_mo_415060.main := by
  classical
  constructor
  · intro inner A B C ha hb _ hab hac
    by_contra h
    have he : A = B := Set.Subset.antisymm hab (by
      intro n hn
      by_contra hna
      exact h ⟨n, hn, hac hna⟩)
    exact ha (he ▸ hb)
  · intro inner A matrix hne hA singleton agree n
    have normalize (D : Set (Set ℕ)) (hneD : D.Nonempty) (bit : Set ℕ → Prop) :
        side matrix D bit ↔
          ∀ x ∈ D, (∀ y ∈ D, ∃ z ∈ D, matrix x y z) → bit x := by
      constructor
      · intro h x hx hall
        obtain ⟨y, hy, hyall⟩ := h x hx
        obtain ⟨z, hz, hm⟩ := hall y hy
        exact (hyall z hz).resolve_left (fun hnm => hnm hm)
      · intro h x hx
        by_cases hb : bit x
        · obtain ⟨y, hy⟩ := hneD
          exact ⟨y, hy, fun _ _ => Or.inr hb⟩
        · have hf : ¬ (∀ y ∈ D, ∃ z ∈ D, matrix x y z) :=
            fun hall => hb (h x hx hall)
          push Not at hf
          obtain ⟨y, hy, hyall⟩ := hf
          exact ⟨y, hy, fun z hz => Or.inl (hyall z hz)⟩
    have ambient (bit : Set ℕ → Prop) : side matrix Set.univ bit ↔ bit A := by
      rw [normalize _ ⟨A, Set.mem_univ A⟩]
      constructor
      · intro h
        have hA' : ∀ y, ∃ z, matrix A y z := (singleton A).mpr rfl
        exact h A (Set.mem_univ A) (by
          intro y _
          obtain ⟨z, hz⟩ := hA' y
          exact ⟨z, Set.mem_univ z, hz⟩)
      · intro hb x _ hall
        have hfull : ∀ y, ∃ z, matrix x y z := by
          intro y
          obtain ⟨z, _, hz⟩ := hall y (Set.mem_univ y)
          exact ⟨z, hz⟩
        exact (singleton x).mp hfull ▸ hb
    have internal (bit : Set ℕ → Prop) : side matrix inner bit := by
      apply (normalize _ hne _).mpr
      intro x hx hall
      have e := (singleton x).mp ((agree x hx).mpr hall)
      exact (hA (e ▸ hx)).elim
    exact ⟨ambient _, ambient _, internal _, internal _⟩
