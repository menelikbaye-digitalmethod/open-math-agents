import OMAStatements.S_mo_394762

open scoped BigOperators
open InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_394762.main := by
  refine ⟨fun _ _ _ _ _ _ φ X => jacobson_density φ X,
    fun 𝕜 H _ _ _ _ => ⟨fun φ => ?_, fun A hA => ⟨fun _ => ?_, fun n x hx => ?_⟩⟩⟩
  · refine ⟨(toDual 𝕜 H).symm φ, fun x => ?_, fun r hr => ?_⟩
    · exact (congrArg (fun f : StrongDual 𝕜 H => f x) ((toDual 𝕜 H).apply_symm_apply φ)).symm
    · exact (toDual 𝕜 H).injective (by rw [(toDual 𝕜 H).apply_symm_apply]; exact ContinuousLinearMap.ext fun x => (hr x).symm)
  · refine ⟨{ exists_pair_ne := ⟨⊥, ⊤, fun h => let ⟨v, hv⟩ := exists_ne (0 : H); hv ((Submodule.mem_bot _).mp (by rw [h]; exact Submodule.mem_top))⟩
              eq_bot_or_eq_top := fun S => ?_ }, fun f => ?_⟩
    · rw [or_iff_not_imp_left]; intro hS
      obtain ⟨v, hvS, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
      refine eq_top_iff.mpr fun w _ => ?_
      let T : A := ⟨(inner 𝕜 v v)⁻¹ • rankOne 𝕜 w v, A.smul_mem (hA w v) _⟩
      exact (show T • v = w from inv_smul_smul₀ (inner_self_ne_zero.mpr hv0) w) ▸ S.smul_mem T hvS
    · obtain ⟨v, hv⟩ := exists_ne (0 : H)
      refine ⟨(inner 𝕜 v v)⁻¹ * inner 𝕜 v (f v), fun x => ?_⟩
      let T : A := ⟨(inner 𝕜 v v)⁻¹ • rankOne 𝕜 x v, A.smul_mem (hA x v) _⟩
      calc f x = f (T • v) := by rw [show T • v = x from inv_smul_smul₀ (inner_self_ne_zero.mpr hv) x]
        _ = T • f v := map_smul f T v
        _ = ((inner 𝕜 v v)⁻¹ * inner 𝕜 v (f v)) • x := smul_smul _ _ x
  · let S := Submodule.span 𝕜 (Set.range x)
    let b : Module.Basis (Fin n) 𝕜 S := Module.Basis.span hx
    have : FiniteDimensional 𝕜 S := Module.Finite.of_basis b
    have : CompleteSpace S := completeSpace_coe_iff_isComplete.mpr S.complete_of_finiteDimensional
    let u : Fin n → S := fun i => (toDual 𝕜 S).symm (b.coord i).toContinuousLinearMap
    have hu : ∀ i j, inner 𝕜 (u i : H) (x j) = if i = j then 1 else 0 := fun i j => by
      have h1 : inner 𝕜 (u i) (b j) = (b.coord i) (b j) :=
        congrArg (fun f : StrongDual 𝕜 S => f (b j)) ((toDual 𝕜 S).apply_symm_apply _)
      have h2 : (b j : H) = x j := congrArg Subtype.val (Module.Basis.span_apply hx j)
      rw [← h2]; change inner 𝕜 (u i) (b j) = _
      rw [h1, Module.Basis.coord_apply, b.repr_self_apply]
      by_cases hij : i = j
      · subst hij; rfl
      · rw [if_neg (Ne.symm hij), if_neg hij]
    refine ⟨u, hu, fun y => ⟨sum_mem fun i _ => hA (y i) (u i), fun j => ?_⟩⟩
    rw [sum_apply]
    refine (Finset.sum_eq_single j (fun i _ hij => ?_) (fun hm => absurd (Finset.mem_univ j) hm)).trans ?_
    · rw [rankOne_apply, hu i j, if_neg hij, zero_smul]
    · rw [rankOne_apply, hu j j, if_pos rfl, one_smul]
