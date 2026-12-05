import OMAStatements.S_mo_451241

namespace OMA.S_mo_451241

private theorem sigmaProd_preconnected {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (p : X) : PreconnectedSpace (SigmaProd p) := by
  let truncate (N : ℕ) (x : ℕ → X) : SigmaProd p :=
    ⟨fun n => if n < N then x n else p, ⟨N, fun _ hn => if_neg (not_lt_of_ge hn)⟩⟩
  have hTruncate (N : ℕ) : Continuous (truncate N) := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro n
    by_cases hn : n < N
    · simpa [hn] using (continuous_apply n : Continuous (fun x : ℕ → X => x n))
    · simpa [hn] using (continuous_const : Continuous (fun _ : ℕ → X => p))
  let base : SigmaProd p := ⟨fun _ => p, ⟨0, fun _ _ => rfl⟩⟩
  have hCommon : (⋂ N : ℕ, Set.range (truncate N)).Nonempty := by
    refine ⟨base, Set.mem_iInter.mpr (fun N => ⟨fun _ => p, ?_⟩)⟩
    apply Subtype.ext
    funext n
    change (if n < N then p else p) = p
    simp
  have hCover : (⋃ N : ℕ, Set.range (truncate N)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    rcases x.property with ⟨N, hN⟩
    refine Set.mem_iUnion.mpr ⟨N, x.val, ?_⟩
    apply Subtype.ext
    funext n
    change (if n < N then x.val n else p) = x.val n
    by_cases hn : n < N
    · exact if_pos hn
    · rw [if_neg hn, hN n (Nat.le_of_not_gt hn)]
  exact ⟨hCover ▸ isPreconnected_iUnion hCommon (fun N => isPreconnected_range (hTruncate N))⟩

private theorem no_sigmaProd_homeomorph {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (p : X) : ¬ Nonempty (SigmaProd p ≃ₜ ℚ × X) := by
  rintro ⟨h⟩
  have : PreconnectedSpace (SigmaProd p) := sigmaProd_preconnected p
  let f : SigmaProd p → ℚ := fun x => (h x).1
  have hf : Continuous f := continuous_fst.comp h.continuous
  have hRange (q : ℚ) : q ∈ Set.range f :=
    ⟨h.symm (q, p), congrArg Prod.fst (h.apply_symm_apply (q, p))⟩
  exact zero_ne_one ((isPreconnected_range hf).subsingleton (hRange 0) (hRange 1))

private theorem neither_space_has_the_homeomorphism :
    (∀ p : ℕ → unitInterval, ¬ Nonempty (SigmaProd p ≃ₜ ℚ × (ℕ → unitInterval))) ∧
    (∀ p : ℕ → ℝ, ¬ Nonempty (SigmaProd p ≃ₜ ℚ × (ℕ → ℝ))) :=
  ⟨fun p => no_sigmaProd_homeomorph p, fun p => no_sigmaProd_homeomorph p⟩

end OMA.S_mo_451241

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_451241.main) := by
  rintro (⟨p, hp⟩ | ⟨p, hp⟩)
  · exact OMA.S_mo_451241.neither_space_has_the_homeomorphism.1 p hp
  · exact OMA.S_mo_451241.neither_space_has_the_homeomorphism.2 p hp
