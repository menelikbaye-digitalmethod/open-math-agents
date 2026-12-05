import OMAStatements.S_mo_424656

open OMA.S_mo_424656 Ordinal Cardinal Set

namespace RathjenCollapse

open scoped Classical

private theorem predCountable (x : Ordinal.{u}) : (Iio x).Countable ↔ x < ω₁ := by
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Iio_ordinal,
    Cardinal.lift_le_aleph0, Cardinal.lt_omega_iff_card_lt, Cardinal.lt_aleph_one_iff]

private noncomputable def nthPred (x : Ordinal.{u}) (n : ℕ) : Ordinal.{u} :=
  if h : ∃ e : ℕ → Iio x, Function.Surjective e then (h.choose n).val else 0

private theorem hitPred {y x : Ordinal.{u}} (hy : y < x) (hx : x < ω₁) :
    ∃ n, nthPred x n = y := by
  classical
  haveI : Countable (Iio x) := ((predCountable x).mpr hx).to_subtype
  haveI : Nonempty (Iio x) := ⟨⟨y, hy⟩⟩
  have h := exists_surjective_nat (Iio x)
  obtain ⟨n, hn⟩ := h.choose_spec ⟨y, hy⟩
  exact ⟨n, by simpa only [nthPred, dif_pos h] using congrArg Subtype.val hn⟩

private inductive Code where
  | zero
  | big
  | add (s t : Code)
  | power (s : Code)
  | earlier (s : Code)
  | pred (s : Code) (n : ℕ)
  deriving Countable

private noncomputable def value {a : Ordinal.{u}} (p : ∀ y, y < a → Ordinal.{u}) :
    Code → Ordinal.{u}
  | .zero => 0
  | .big => ω₁
  | .add s t => value p s + value p t
  | .power s => ω ^ value p s
  | .earlier s => if h : value p s < a then p _ h else 0
  | .pred s n => nthPred (value p s) n

private theorem hasCandidate (a : Ordinal.{u}) (p : ∀ y, y < a → Ordinal.{u}) :
    (Candidates a p).Nonempty := by
  classical
  let S := range (value p)
  let gaps := Iio ω₁ \ S
  have hne : gaps.Nonempty := by
    by_contra hg
    have hsub : Iio ω₁ ⊆ S := by
      intro y hy
      by_contra hn
      exact hg ⟨y, hy, hn⟩
    exact (lt_irrefl _) ((predCountable _).mp ((countable_range (value p)).mono hsub))
  let b := sInf gaps
  have hb : b ∈ gaps := csInf_mem hne
  have below {y} (hy : y < b) : y ∈ S := by
    by_contra h
    have hgap : y ∈ gaps := ⟨hy.trans hb.1, h⟩
    exact hy.not_ge (csInf_le' hgap)
  have includes {y} (h : Hull a b p y) : y ∈ S := by
    induction h with
    | seed hy => exact below hy
    | zero => exact ⟨.zero, rfl⟩
    | big => exact ⟨.big, rfl⟩
    | add _ _ ih jh =>
      obtain ⟨s, rfl⟩ := ih
      obtain ⟨t, rfl⟩ := jh
      exact ⟨.add s t, rfl⟩
    | power _ ih =>
      obtain ⟨s, rfl⟩ := ih
      exact ⟨.power s, rfl⟩
    | earlier hy _ ih =>
      obtain ⟨s, rfl⟩ := ih
      exact ⟨.earlier s, dif_pos hy⟩
  refine ⟨b, hb.1, fun y hy => ⟨fun h => ?_, Hull.seed⟩⟩
  obtain ⟨s, rfl⟩ := includes h
  by_contra! hle
  rcases eq_or_lt_of_le hle with he | hl
  · exact hb.2 ⟨s, he.symm⟩
  · obtain ⟨n, hn⟩ := hitPred hl hy
    exact hb.2 ⟨.pred s n, hn⟩

end RathjenCollapse

theorem OMA.solution : type_of% @OMA.S_mo_424656.main := by
  intro a
  have spec : psi a ∈ Candidates a (fun z _ => psi z) := by
    have hfix : psi a = sInf (Candidates a (fun z _ => psi z)) :=
      WellFounded.fix_eq _ _ _
    rw [hfix]
    exact csInf_mem (RathjenCollapse.hasCandidate _ _)
  refine ⟨spec.1, ?_⟩
  let topPoint : C a (psi a) := ⟨ω₁, Hull.big⟩
  let equiv : Iio topPoint ≃o Iio (psi a) :=
    { toFun := fun y => ⟨y.val.val, (spec.2 _ y.property).mp y.val.property⟩
      invFun := fun y => ⟨⟨y.val, Hull.seed y.property⟩, y.property.trans spec.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact equiv.ordinalType_congr.trans (Ordinal.type_lt_Iio _)
