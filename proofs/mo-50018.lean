import OMAStatements.S_mo_50018

open Pointwise

namespace OMA.X_mo_50018

variable {G : Type} [Group G]

theorem mem_cos (H : Subgroup G) (x z : G) : z ∈ (H : Set G) * {x} ↔ z * x⁻¹ ∈ H := by
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rw [Set.mem_singleton_iff] at hb
    subst hb
    simpa using ha
  · intro h
    exact ⟨z * x⁻¹, h, x, rfl, by group⟩

theorem K1 (Gi Gj Gk : Subgroup G) (y : G) (hj : ∀ g ∈ Gi, g ∈ Gj ∨ g * y ∈ Gk)
    (nj : ¬ Gi ≤ Gj) :
    Gi ⊓ Gj ≤ Gk ∧ ∃ u ∈ Gi, u ∉ Gj ∧ ∀ b ∈ Gi, b ∈ Gk ∨ b * u⁻¹ ∈ Gk := by
  obtain ⟨u, hu, huj⟩ := Set.not_subset.mp nj
  have huy : u * y ∈ Gk := (hj u hu).resolve_left huj
  have h1 : Gi ⊓ Gj ≤ Gk := by
    intro b hb
    have hbu : b * u ∈ Gi := Gi.mul_mem hb.1 hu
    have hbu' : b * u ∉ Gj := by
      intro h
      apply huj
      have := Gj.mul_mem (Gj.inv_mem hb.2) h
      simpa using this
    have := Gk.mul_mem ((hj _ hbu).resolve_left hbu') (Gk.inv_mem huy)
    simpa [mul_assoc] using this
  refine ⟨h1, u, hu, huj, fun b hb => ?_⟩
  by_cases hbj : b ∈ Gj
  · exact Or.inl (h1 ⟨hb, hbj⟩)
  · right
    have := Gk.mul_mem ((hj b hb).resolve_left hbj) (Gk.inv_mem huy)
    simpa [mul_assoc] using this

theorem F (Gi Gj Gk : Subgroup G) (y y' : G) (hj : ∀ g ∈ Gi, g ∈ Gj ∨ g * y ∈ Gk)
    (hk : ∀ g ∈ Gi, g ∈ Gk ∨ g * y' ∈ Gj) (nj : ¬ Gi ≤ Gj) (nk : ¬ Gi ≤ Gk) :
    Gi ⊓ Gj = Gi ⊓ Gk ∧ 2 * Gi.index = (Gi ⊓ Gj).index := by
  obtain ⟨h1, u, hu, huj, hb⟩ := K1 Gi Gj Gk y hj nj
  obtain ⟨h2, -⟩ := K1 Gi Gk Gj y' hk nk
  have heq : Gi ⊓ Gj = Gi ⊓ Gk :=
    le_antisymm (le_inf inf_le_left h1) (le_inf inf_le_left h2)
  refine ⟨heq, ?_⟩
  have huk : u ∉ Gk := fun h => huj (h2 ⟨hu, h⟩)
  have h2i : Gk.relIndex Gi = 2 := by
    rw [Subgroup.relIndex_eq_two_iff]
    refine ⟨u⁻¹, Gi.inv_mem hu, fun b hbi => ?_⟩
    rcases hb b hbi with h | h
    · refine Or.inr ⟨h, fun h' => huk ?_⟩
      have := Gk.mul_mem (Gk.inv_mem h') h
      simpa using this
    · refine Or.inl ⟨h, fun h' => huk ?_⟩
      have := Gk.mul_mem (Gk.inv_mem h) h'
      simpa using this
  rw [heq, ← Subgroup.relIndex_mul_index (inf_le_left : Gi ⊓ Gk ≤ Gi),
    Subgroup.inf_relIndex_left, h2i]

theorem caseA (Gi Gj Gk : Subgroup G)
    (Fi : ¬ Gi ≤ Gj → ¬ Gi ≤ Gk → Gi ⊓ Gj = Gi ⊓ Gk ∧ 2 * Gi.index = (Gi ⊓ Gj).index)
    (Fj : ¬ Gj ≤ Gi → ¬ Gj ≤ Gk → Gj ⊓ Gi = Gj ⊓ Gk ∧ 2 * Gj.index = (Gj ⊓ Gi).index)
    (Fk : ¬ Gk ≤ Gi → ¬ Gk ≤ Gj → Gk ⊓ Gi = Gk ⊓ Gj ∧ 2 * Gk.index = (Gk ⊓ Gi).index)
    (nj : ¬ Gi ≤ Gj) (nk : ¬ Gi ≤ Gk) :
    Gi.index = Gj.index ∨ Gi.index = Gk.index ∨ Gj.index = Gk.index := by
  obtain ⟨hD, hi⟩ := Fi nj nk
  by_cases hj : Gj ≤ Gi
  · by_cases hk : Gk ≤ Gi
    · right; right
      have e1 : Gi ⊓ Gj = Gj := inf_eq_right.mpr hj
      have e2 : Gi ⊓ Gk = Gk := inf_eq_right.mpr hk
      rw [← e1, ← e2, hD]
    · have hkj : ¬ Gk ≤ Gj := fun h => hk (h.trans hj)
      obtain ⟨hE, hk2⟩ := Fk hk hkj
      have e1 : Gi ⊓ Gj = Gj := inf_eq_right.mpr hj
      right; left
      rw [inf_comm, ← hD, e1] at hk2
      rw [e1] at hi
      omega
  · by_cases hk : Gk ≤ Gi
    · have hjk : ¬ Gj ≤ Gk := fun h => hj (h.trans hk)
      obtain ⟨hE, hj2⟩ := Fj hj hjk
      left
      rw [inf_comm] at hj2
      omega
    · by_cases hjk : Gj ≤ Gk
      · by_cases hkj : Gk ≤ Gj
        · right; right; rw [le_antisymm hjk hkj]
        · exfalso
          obtain ⟨hE, -⟩ := Fk hk hkj
          apply hj
          have e : Gk ⊓ Gj = Gj := inf_eq_right.mpr hjk
          rw [e, inf_comm, ← hD, inf_comm] at hE
          rw [← hE]
          exact inf_le_right
      · obtain ⟨hE, hj2⟩ := Fj hj hjk
        left
        rw [inf_comm] at hj2
        omega

end OMA.X_mo_50018

open OMA.X_mo_50018 in
theorem OMA.solution : type_of% @OMA.S_mo_50018.main := by
  intro G _ G₁ G₂ G₃ _ _ _ x₁ x₂ x₃ _ _ _ h1 h2 h3

  have key : ∀ (Gi Gj Gk : Subgroup G) (xj xk : G),
      (Gi : Set G) * ((Gj : Set G) * {xj}) ∪ (Gi : Set G) * ((Gk : Set G) * {xk}) =
        (Gj : Set G) * {xj} ∪ (Gk : Set G) * {xk} →
      ∀ g ∈ Gi, g ∈ Gj ∨ g * (xj * xk⁻¹) ∈ Gk := by
    intro Gi Gj Gk xj xk h g hg
    have hm : g * xj ∈ (Gj : Set G) * {xj} ∪ (Gk : Set G) * {xk} := by
      rw [← h]
      exact Or.inl ⟨g, hg, xj, (mem_cos Gj xj xj).mpr (by simp), rfl⟩
    rcases hm with hm | hm
    · left; simpa using (mem_cos Gj xj _).mp hm
    · right; simpa [mul_assoc] using (mem_cos Gk xk _).mp hm
  have h1' : (G₁ : Set G) * ((G₃ : Set G) * {x₃}) ∪ (G₁ : Set G) * ((G₂ : Set G) * {x₂}) =
      (G₃ : Set G) * {x₃} ∪ (G₂ : Set G) * {x₂} := by
    rw [Set.union_comm, h1, Set.union_comm]
  have h2' : (G₂ : Set G) * ((G₃ : Set G) * {x₃}) ∪ (G₂ : Set G) * ((G₁ : Set G) * {x₁}) =
      (G₃ : Set G) * {x₃} ∪ (G₁ : Set G) * {x₁} := by
    rw [Set.union_comm, h2, Set.union_comm]
  have h3' : (G₃ : Set G) * ((G₂ : Set G) * {x₂}) ∪ (G₃ : Set G) * ((G₁ : Set G) * {x₁}) =
      (G₂ : Set G) * {x₂} ∪ (G₁ : Set G) * {x₁} := by
    rw [Set.union_comm, h3, Set.union_comm]
  have F1 := F G₁ G₂ G₃ _ _ (key _ _ _ _ _ h1) (key _ _ _ _ _ h1')
  have F1' := F G₁ G₃ G₂ _ _ (key _ _ _ _ _ h1') (key _ _ _ _ _ h1)
  have F2 := F G₂ G₁ G₃ _ _ (key _ _ _ _ _ h2) (key _ _ _ _ _ h2')
  have F2' := F G₂ G₃ G₁ _ _ (key _ _ _ _ _ h2') (key _ _ _ _ _ h2)
  have F3 := F G₃ G₁ G₂ _ _ (key _ _ _ _ _ h3) (key _ _ _ _ _ h3')
  have F3' := F G₃ G₂ G₁ _ _ (key _ _ _ _ _ h3') (key _ _ _ _ _ h3)
  by_cases A1 : ¬ G₁ ≤ G₂ ∧ ¬ G₁ ≤ G₃
  · rcases caseA G₁ G₂ G₃ F1 F2 F3 A1.1 A1.2 with h | h | h <;> omega
  by_cases A2 : ¬ G₂ ≤ G₁ ∧ ¬ G₂ ≤ G₃
  · rcases caseA G₂ G₁ G₃ F2 F1 F3' A2.1 A2.2 with h | h | h <;> omega
  by_cases A3 : ¬ G₃ ≤ G₁ ∧ ¬ G₃ ≤ G₂
  · rcases caseA G₃ G₁ G₂ F3 F1' F2' A3.1 A3.2 with h | h | h <;> omega
  have B1 : G₁ ≤ G₂ ∨ G₁ ≤ G₃ := by
    by_contra h; exact A1 ⟨fun x => h (Or.inl x), fun x => h (Or.inr x)⟩
  have B2 : G₂ ≤ G₁ ∨ G₂ ≤ G₃ := by
    by_contra h; exact A2 ⟨fun x => h (Or.inl x), fun x => h (Or.inr x)⟩
  have B3 : G₃ ≤ G₁ ∨ G₃ ≤ G₂ := by
    by_contra h; exact A3 ⟨fun x => h (Or.inl x), fun x => h (Or.inr x)⟩
  have E12 : G₁ ≤ G₂ → G₂ ≤ G₁ → G₁.index = G₂.index := fun a b => by rw [le_antisymm a b]
  have E13 : G₁ ≤ G₃ → G₃ ≤ G₁ → G₁.index = G₃.index := fun a b => by rw [le_antisymm a b]
  have E23 : G₂ ≤ G₃ → G₃ ≤ G₂ → G₂.index = G₃.index := fun a b => by rw [le_antisymm a b]
  rcases B1 with a | a <;> rcases B2 with b | b <;> rcases B3 with c | c
  all_goals first
    | exact Or.inl (E12 a b)
    | exact Or.inl (E12 a (b.trans c))
    | exact Or.inr (Or.inl (E23 b c))
    | exact Or.inr (Or.inr (E13 a c))
    | exact Or.inr (Or.inr (E13 a (c.trans b)))
