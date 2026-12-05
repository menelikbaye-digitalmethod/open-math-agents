import OMAStatements.S_mo_306379

open OMA.S_mo_306379

theorem OMA.solution : type_of% @OMA.S_mo_306379.main := by
  intro V E _ _ _ u v C k
  classical
  have pos (A : Finset E) : 0 < components u v A := by
    letI : Nonempty (Quot (EdgeRel u v A)) := Nonempty.map (Quot.mk _) inferInstance
    letI : Finite (Quot (EdgeRel u v A)) := Finite.of_surjective (Quot.mk _) Quot.mk_surjective
    exact Nat.card_pos
  have mono (A : Finset E) : k ≤ components u v A := by
    let f : Quot (EdgeRel u v A) → Quot (EdgeRel u v Finset.univ) :=
      Quot.lift (Quot.mk _) (fun _ _ ⟨e, _, hx, hy⟩ =>
        Quot.sound ⟨e, Finset.mem_univ _, hx, hy⟩)
    apply Nat.card_le_card_of_surjective f
    intro x
    induction x using Quot.ind with
    | _ a => exact ⟨Quot.mk _ a, rfl⟩
  have hcount : C = ∑ A : Finset E, if components u v A = 1 then 1 else 0 := by
    simp [C, connectedSpans, Finset.sum_boole]
  have hmod : (∑ A : Finset E, 2 ^ components u v A) ≡ 2 * C [MOD 4] := by
    rw [hcount, Finset.mul_sum]
    apply Nat.ModEq.sum
    intro A _
    by_cases h : components u v A = 1
    · simp [h, Nat.ModEq]
    · have hp := pos A
      obtain ⟨m, hm⟩ : ∃ m, components u v A = m + 2 := ⟨components u v A - 2, by omega⟩
      simp [h, hm, pow_add, Nat.ModEq]
  refine ⟨hmod, ?_⟩
  split_ifs with h
  · have hf : (∑ A : Finset E, 2 ^ components u v A) = 2 * tutte32 u v := by
      rw [tutte32, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro A _
      change 2 ^ components u v A = 2 * 2 ^ (components u v A - k)
      have ha := pos A
      have he : components u v A = (components u v A - k) + 1 := by omega
      conv_lhs => rw [he, pow_succ']
    rw [hf] at hmod
    change (2 * tutte32 u v) % 4 = (2 * C) % 4 at hmod
    omega
  · have no (A : Finset E) : components u v A ≠ 1 := by
      have h1 := mono A
      have h2 := pos Finset.univ
      change 0 < k at h2
      omega
    simp [hcount, no]
