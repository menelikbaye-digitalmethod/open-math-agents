import OMAStatements.S_arxiv_2306_17787

open OMA.S_arxiv_2306_17787

private theorem unit_inverse {M : Type*} [Monoid M] [Inv M] [IsDedekindFiniteMonoid M]
    (h : InverseLaws M) {x : M} (hx : IsUnit x) : IsUnit x⁻¹ := by
  obtain ⟨u, rfl⟩ := hx
  have he : (↑u : M) * ((↑u : M)⁻¹ * ↑u) = ↑u * 1 := by
    rw [← mul_assoc, h.1, mul_one]
  have he' := u.mul_right_inj.mp he
  exact isUnit_iff_exists_inv.mpr ⟨↑u, he'⟩

private theorem letters_unit {M : Type*} [Monoid M] [IsDedekindFiniteMonoid M]
    (l : List M) (h : IsUnit l.prod) : ∀ x ∈ l, IsUnit x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact isUnit_of_mul_isUnit_left h
    · exact ih (isUnit_of_mul_isUnit_right h) x hx

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_17787.main := by
  intro A M _ _ _ h g rels hp
  classical
  have hgen (a : A) : IsUnit (g a) := by
    by_cases occurs : ∃ w ∈ rels, ∃ b : Bool, (a, b) ∈ w
    · obtain ⟨w, hw, b, hb⟩ := occurs
      have hm : IsUnit (wordValue g w) := by rw [hp.2.1 w hw]; exact isUnit_one
      have hu := letters_unit _ hm _ (List.mem_map_of_mem hb)
      cases b
      · simpa using hu
      · simpa [h.2.1] using unit_inverse h (show IsUnit (g a)⁻¹ from hu)
    · let f (b : A) : Multiplicative ℤ := if b = a then Multiplicative.ofAdd 1 else 1
      have hrel (w : List (A × Bool)) (hw : w ∈ rels) : wordValue f w = 1 := by
        unfold wordValue
        apply List.prod_eq_one
        rintro z hz
        obtain ⟨⟨b, sign⟩, hb, rfl⟩ := List.mem_map.mp hz
        have hba : b ≠ a := by rintro rfl; exact occurs ⟨w, hw, sign, hb⟩
        simp [f, hba]
      have hZ : InverseLaws (Multiplicative ℤ) :=
        ⟨fun x => by simp, fun x => inv_inv x, fun e f _ _ => mul_comm e f⟩
      obtain ⟨F, _, hF⟩ := hp.2.2 (Multiplicative ℤ) hZ f hrel
      have hFa : F (g a) = Multiplicative.ofAdd (1 : ℤ) := by simpa [f] using hF a
      have hinj : Function.Injective (fun n : ℕ => g a ^ n) := by
        intro n m he
        have hz := congrArg (fun x => (F x).toAdd) he
        simpa [map_pow, hFa, toAdd_pow] using hz
      let : Finite ℕ := Finite.of_injective _ hinj
      exact (not_finite ℕ).elim
  intro x
  obtain ⟨w, rfl⟩ := hp.1 x
  unfold wordValue
  apply List.prod_isUnit
  rintro z hz
  obtain ⟨⟨a, sign⟩, _, rfl⟩ := List.mem_map.mp hz
  cases sign
  · exact hgen a
  · exact unit_inverse h (hgen a)
