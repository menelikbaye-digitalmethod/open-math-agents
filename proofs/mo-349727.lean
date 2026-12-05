import OMAStatements.S_mo_349727

namespace OMA.P_mo_349727

open OMA.S_mo_349727

/-- The gluing map on the disjoint union: the identity on `V ∖ Σ` and `τ` on both collars. -/
def glueFun {V S : Type} (τ : S × ℝ → V) : CutPre τ → V :=
  Sum.elim Subtype.val
    (Sum.elim (fun p : S × Set.Iic (0 : ℝ) => τ (p.1, p.2.1))
      (fun p : S × Set.Ici (0 : ℝ) => τ (p.1, p.2.1)))

/-- The gluing map respects the gluing relation, so it descends to the cut. -/
theorem glueFun_resp {V S : Type} (τ : S × ℝ → V) :
    ∀ a b, CutRel τ a b → glueFun τ a = glueFun τ b := by
  intro a b h
  rcases a with v | ⟨s, t⟩ | ⟨s, t⟩ <;> rcases b with w | ⟨s', t'⟩ | ⟨s', t'⟩ <;>
    simp_all [CutRel, glueFun]

/-- The gluing map is continuous on the disjoint union as soon as `τ` is. -/
theorem glueFun_continuous {V S : Type} [TopologicalSpace V] [TopologicalSpace S]
    (τ : S × ℝ → V) (hτ : Continuous τ) : Continuous (glueFun τ) := by
  refine Continuous.sumElim continuous_subtype_val (Continuous.sumElim ?_ ?_)
  · exact hτ.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  · exact hτ.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

/-- Every point of `V` is hit: points off `Σ` by `V ∖ Σ`, points of `Σ` by the left boundary. -/
theorem glueFun_surjective {V S : Type} (τ : S × ℝ → V) : Function.Surjective (glueFun τ) := by
  intro v
  by_cases hv : v ∈ hypersurface τ
  · obtain ⟨s, rfl⟩ := hv
    exact ⟨Sum.inr (Sum.inl (s, ⟨0, Set.mem_Iic.mpr le_rfl⟩)), rfl⟩
  · exact ⟨Sum.inl ⟨v, hv⟩, rfl⟩

/-- `V` is a continuous image of its cut: the cut being compact makes `V` compact. -/
theorem cut_compact_imp {V S : Type} [TopologicalSpace V] [TopologicalSpace S]
    (τ : S × ℝ → V) (hτ : Continuous τ) (h : CompactSpace (CutSpace τ)) : CompactSpace V := by
  refine Function.Surjective.compactSpace
    (f := (Quot.lift (glueFun τ) (glueFun_resp τ) : CutSpace τ → V))
    (continuous_quot_lift _ (glueFun_continuous τ hτ)) ?_
  intro v
  obtain ⟨a, ha⟩ := glueFun_surjective τ v
  exact ⟨Quot.mk _ a, ha⟩

/-- A tag that singles out the left boundary copy of `S`; it is invariant under the gluing. -/
def leftTag {V S : Type} (τ : S × ℝ → V) : CutPre τ → Prop
  | Sum.inr (Sum.inl (_, t)) => t.1 = 0
  | _ => False

theorem leftTag_resp {V S : Type} (τ : S × ℝ → V) :
    ∀ a b, CutRel τ a b → leftTag τ a = leftTag τ b := by
  intro a b h
  rcases a with v | ⟨s, t⟩ | ⟨s, t⟩ <;> rcases b with w | ⟨s', t'⟩ | ⟨s', t'⟩ <;>
    simp [CutRel] at h
  · have ht : ¬ t.1 = 0 := by
      intro h0
      exact w.2 ⟨s, by rw [h, h0]⟩
    exact eq_false ht
  · rfl

/-- Controls on the construction: the two boundary copies of a point `s` of `S` are different
points of the cut, and the gluing map sends both to the point `τ (s, 0)` of `Σ`. -/
theorem controls {V S : Type} (τ : S × ℝ → V) (s : S) :
    (Quot.mk (CutRel τ) (Sum.inr (Sum.inl (s, ⟨0, Set.mem_Iic.mpr le_rfl⟩))) : CutSpace τ) ≠
        Quot.mk (CutRel τ) (Sum.inr (Sum.inr (s, ⟨0, Set.mem_Ici.mpr le_rfl⟩))) ∧
      Quot.lift (glueFun τ) (glueFun_resp τ)
          (Quot.mk (CutRel τ) (Sum.inr (Sum.inl (s, ⟨0, Set.mem_Iic.mpr le_rfl⟩)))) =
        Quot.lift (glueFun τ) (glueFun_resp τ)
          (Quot.mk (CutRel τ) (Sum.inr (Sum.inr (s, ⟨0, Set.mem_Ici.mpr le_rfl⟩)))) := by
  refine ⟨?_, rfl⟩
  intro h
  have := congrArg (Quot.lift (leftTag τ) (leftTag_resp τ)) h
  simp [leftTag] at this

end OMA.P_mo_349727

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_349727.main) := by
  rintro ⟨n, V, tV, cV, S, tS, cS, τ, ⟨_, _, _, hVnc⟩, _, hτ, _, hcpt⟩
  exact hVnc (OMA.P_mo_349727.cut_compact_imp τ hτ.continuous hcpt)
