import OMAStatements.S_mo_247822

theorem OMA.solution : type_of% @OMA.S_mo_247822.main := by
  intro S
  constructor
  · rintro ⟨X, hX⟩
    by_contra hnot
    have hcard : 2 ≤ Cardinal.mk S := by
      have hn : ∃ a b : S, a ≠ b := by
        by_contra h
        push Not at h
        exact hnot ⟨h⟩
      rcases hn with ⟨a, b, hab⟩
      have hinj : Function.Injective (fun c : ULift Bool => if c.down then a else b) := by
        intro x y hxy
        rcases x with ⟨x⟩
        rcases y with ⟨y⟩
        cases x <;> cases y <;> simp_all [hab.symm]
      have hle := Cardinal.mk_le_of_injective hinj
      simpa using hle
    have hdesc : ∀ n : ℕ, Cardinal.mk (X (n + 1)) < Cardinal.mk (X n) := by
      intro n
      rcases hX n with ⟨e⟩
      have heq : Cardinal.mk (X n) = Cardinal.mk S ^ Cardinal.mk (X (n + 1)) := by
        simpa using (Cardinal.mk_congr e).trans (Cardinal.mk_arrow _ _)
      rw [heq]
      exact lt_of_lt_of_le (Cardinal.cantor (Cardinal.mk (X (n + 1))))
        (Cardinal.power_le_power_right hcard)
    let s : Set Cardinal := Set.range (fun n => Cardinal.mk (X n))
    have hs : s.Nonempty := ⟨Cardinal.mk (X 0), 0, rfl⟩
    obtain ⟨n, hn⟩ := csInf_mem hs
    have hle : sInf s ≤ Cardinal.mk (X (n + 1)) := csInf_le' ⟨n + 1, rfl⟩
    exact not_lt_of_ge hle (hn ▸ hdesc n)
  · intro hsub
    by_cases hne : Nonempty S
    · rcases hne with ⟨s₀⟩
      refine ⟨fun _ => PUnit, fun _ => ⟨{
        toFun := fun _ _ => s₀
        invFun := fun _ => PUnit.unit
        left_inv := fun x => by cases x; rfl
        right_inv := fun f => by
          funext x
          exact Subsingleton.elim _ _
      }⟩⟩
    · have hempty : IsEmpty S := not_nonempty_iff.mp hne
      let X : ℕ → Type _ := fun n => if Even n then PEmpty else PUnit
      refine ⟨X, fun n => ?_⟩
      by_cases he : Even n
      · have hne' : ¬ Even (n + 1) := by
          rw [Nat.even_add_one]
          exact not_not.mpr he
        simp only [X, he, hne', ↓reduceIte]
        exact ⟨{
          toFun := fun x => PEmpty.elim x
          invFun := fun f => hempty.elim (f PUnit.unit)
          left_inv := fun x => PEmpty.elim x
          right_inv := fun f => hempty.elim (f PUnit.unit)
        }⟩
      · have he' : Even (n + 1) := by
          rw [Nat.even_add_one]
          exact he
        simp only [X, he, he', ↓reduceIte]
        exact ⟨{
          toFun := fun _ x => PEmpty.elim x
          invFun := fun _ => PUnit.unit
          left_inv := fun x => by cases x; rfl
          right_inv := fun f => by
            funext x
            exact PEmpty.elim x
        }⟩
