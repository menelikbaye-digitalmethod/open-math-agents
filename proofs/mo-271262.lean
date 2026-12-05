import OMAStatements.S_mo_271262
open OMA.S_mo_271262 Function

def baseE : Set (ℕ × ℕ) := {p | p.1 = 0 ∨ p.1 = p.2 + 1}

theorem hall_mono {E F : Set (ℕ × ℕ)} (h : E ⊆ F) (hE : Hall E) : Hall F := fun S =>
  (hE S).trans (Cardinal.mk_le_mk_of_subset fun _ ⟨a, ha, hab⟩ => ⟨a, ha, h hab⟩)

theorem baseE_hall : Hall baseE := by
  intro S
  by_cases h0 : (0 : ℕ) ∈ S
  · have hN : {b : ℕ | ∃ a ∈ S, (a, b) ∈ baseE} = Set.univ := by
      ext b
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact ⟨0, h0, Or.inl rfl⟩
    rw [hN, Cardinal.mk_univ, Cardinal.mk_nat]
    exact Cardinal.mk_le_aleph0
  · have hne : ∀ x : S, x.1 ≠ 0 := fun x hx => h0 (hx ▸ x.2)
    refine Cardinal.mk_le_of_injective
      (f := fun x : S => (⟨x.1 - 1, ⟨x.1, x.2, Or.inr (by have := hne x; simp only; omega)⟩⟩ :
        {b : ℕ | ∃ a ∈ S, (a, b) ∈ baseE})) ?_
    intro x y hxy
    have h1 : x.1 - 1 = y.1 - 1 := congrArg Subtype.val hxy
    have hx := hne x
    have hy := hne y
    exact Subtype.ext (by omega)

theorem baseE_noMarriage : ¬ Marriage baseE := by
  rintro ⟨f, hf, he⟩
  have h1 : ∀ k, f (k + 1) = k := by
    intro k
    rcases he (k + 1) with h | h
    · exact absurd h (Nat.succ_ne_zero k)
    · have h' : k + 1 = f (k + 1) + 1 := h
      omega
  have h2 := hf (h1 (f 0))
  omega

theorem reroute (H : Set (ℕ × ℕ)) (hE : baseE ⊆ H) (i b : ℕ) (f : ℕ → ℕ) (hf : Injective f)
    (hfe : ∀ a, (a, f a) ∈ insert (i + 1, b) H) : Marriage H := by
  classical
  have hrs : ∀ k, (fun j => f (j + 1))^[k + 1] (f 0) = f ((fun j => f (j + 1))^[k] (f 0) + 1) :=
    fun k => Function.iterate_succ_apply' _ _ _
  set r : ℕ → ℕ := fun k => (fun j => f (j + 1))^[k] (f 0) with hr
  have hrs' : ∀ k, r (k + 1) = f (r k + 1) := hrs
  have hinj : ∀ k d, r k ≠ r (k + (d + 1)) := by
    intro k
    induction k with
    | zero =>
      intro d h
      rw [Nat.zero_add, hrs' d] at h
      have := hf h
      omega
    | succ k ih =>
      intro d h
      have e : k + 1 + (d + 1) = (k + (d + 1)) + 1 := by omega
      rw [e, hrs' k, hrs' (k + (d + 1))] at h
      have := hf h
      exact ih d (by omega)
  obtain ⟨t, ht⟩ : ∃ t, ∀ j, r (t + j) ≠ i := by
    by_cases h : ∃ k, r k = i
    · obtain ⟨k, hk⟩ := h
      refine ⟨k + 1, fun j hj => ?_⟩
      have e : k + 1 + j = k + (j + 1) := by omega
      rw [e] at hj
      exact hinj k j (hk.trans hj.symm)
    · exact ⟨0, fun j hj => h ⟨0 + j, hj⟩⟩
  have hT : ∀ a, a ≠ 0 → (∃ j, a - 1 = r (t + j)) → ∃ j, f a = r (t + (j + 1)) := by
    rintro a ha ⟨j, hj⟩
    refine ⟨j, ?_⟩
    have e : t + (j + 1) = (t + j) + 1 := by omega
    rw [e, hrs' (t + j), ← hj]
    congr 1
    omega
  refine ⟨fun a => if a = 0 then r t else if ∃ j, a - 1 = r (t + j) then f a else a - 1, ?_, ?_⟩
  · intro a a' h
    simp only at h
    by_cases ha : a = 0 <;> by_cases ha' : a' = 0
    · rw [ha, ha']
    · rw [if_pos ha, if_neg ha'] at h
      exfalso
      by_cases hT' : ∃ j, a' - 1 = r (t + j)
      · rw [if_pos hT'] at h
        obtain ⟨j, hj⟩ := hT a' ha' hT'
        exact hinj t j (h.trans hj)
      · rw [if_neg hT'] at h
        exact hT' ⟨0, h.symm⟩
    · rw [if_neg ha, if_pos ha'] at h
      exfalso
      by_cases hT' : ∃ j, a - 1 = r (t + j)
      · rw [if_pos hT'] at h
        obtain ⟨j, hj⟩ := hT a ha hT'
        exact hinj t j (h.symm.trans hj)
      · rw [if_neg hT'] at h
        exact hT' ⟨0, h⟩
    · rw [if_neg ha, if_neg ha'] at h
      by_cases h1 : ∃ j, a - 1 = r (t + j) <;> by_cases h2 : ∃ j, a' - 1 = r (t + j)
      · rw [if_pos h1, if_pos h2] at h
        exact hf h
      · rw [if_pos h1, if_neg h2] at h
        exfalso
        obtain ⟨j, hj⟩ := hT a ha h1
        exact h2 ⟨j + 1, h.symm.trans hj⟩
      · rw [if_neg h1, if_pos h2] at h
        exfalso
        obtain ⟨j, hj⟩ := hT a' ha' h2
        exact h1 ⟨j + 1, h.trans hj⟩
      · rw [if_neg h1, if_neg h2] at h
        omega
  · intro a
    simp only
    by_cases ha : a = 0
    · rw [if_pos ha, ha]
      exact hE (Or.inl rfl)
    · rw [if_neg ha]
      by_cases h1 : ∃ j, a - 1 = r (t + j)
      · rw [if_pos h1]
        rcases hfe a with h | h
        · exfalso
          obtain ⟨j, hj⟩ := h1
          have e : a = i + 1 := congrArg Prod.fst h
          exact ht j (by omega)
        · exact h
      · rw [if_neg h1]
        exact hE (Or.inr (by simp only; omega))

theorem OMA.solution : type_of% @OMA.S_mo_271262.main := by
  intro h
  obtain ⟨M, hEM, hMax⟩ := h ℕ ℕ inferInstance inferInstance baseE ⟨baseE_hall, baseE_noMarriage⟩
  have hne : ∃ p : ℕ × ℕ, p ∉ M := by
    by_contra hc
    rw [not_exists] at hc
    exact hMax.prop.2 ⟨id, injective_id, fun a => not_not.mp (hc (a, a))⟩
  obtain ⟨⟨a, b⟩, hab⟩ := hne
  have ha : a ≠ 0 := by
    rintro rfl
    exact hab (hEM (Or.inl rfl))
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
  have hsub : M ⊆ insert (i + 1, b) M := Set.subset_insert _ _
  have hF : Eligible (insert (i + 1, b) M) :=
    ⟨hall_mono hsub hMax.prop.1, fun ⟨f, hf, hfe⟩ =>
      hMax.prop.2 (reroute M hEM i b f hf hfe)⟩
  exact hab (hMax.le_of_ge hF hsub (Set.mem_insert _ _))
