import OMAStatements.S_mo_66473

open OMA.S_mo_66473

theorem OMA.solution : type_of% @OMA.S_mo_66473.main := by
  intro G A iG iA act fG fA decG decA _hn
  let proj := QuotientAddGroup.mk' (cob G A).range
  have memRow (c z : C2 G A) :
      z ∈ row G A c ↔ ∃ b : G → A, c + d1 G A b = z := by
    simp only [row, Finset.mem_image, Finset.mem_univ, true_and]
  have shift (c : C2 G A) (a : G → A) :
      row G A (c + d1 G A a) = row G A c := by
    apply Finset.ext
    intro z
    rw [memRow, memRow]
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨a + b, by rw [map_add] <;> abel⟩
    · rintro ⟨b, rfl⟩
      exact ⟨b - a, by rw [map_sub] <;> abel⟩
  have key (x y : (d2 G A).ker) :
      proj x = proj y ↔ row G A x.val = row G A y.val := by
    have hk (z : (d2 G A).ker) : proj z = 0 ↔ z ∈ (cob G A).range := by
      first
      | exact QuotientAddGroup.eq_zero_iff z
      | exact QuotientAddGroup.eq_zero_iff
      | change z ∈ (QuotientAddGroup.mk' (cob G A).range).ker ↔ _
        rw [QuotientAddGroup.ker_mk']
    constructor
    · intro h
      have hz : proj (y - x) = 0 := by rw [map_sub, h, sub_self]
      obtain ⟨a, ha⟩ := (hk _).mp hz
      have hd : d1 G A a = y.val - x.val := congrArg Subtype.val ha
      have he : x.val + d1 G A a = y.val := by rw [hd] <;> abel
      exact (shift x.val a).symm.trans (congrArg (row G A) he)
    · intro h
      have hy : y.val ∈ row G A x.val := by
        rw [h, memRow]
        exact ⟨0, by simp⟩
      obtain ⟨a, ha⟩ := (memRow _ _).mp hy
      have he : cob G A a = y - x := by
        apply Subtype.ext
        change d1 G A a = y.val - x.val
        rw [← ha] <;> abel
      have hz := (hk (y - x)).2 ⟨a, he⟩
      rw [map_sub, sub_eq_zero] at hz
      exact hz.symm
  have memRows (s : Finset (C2 G A)) : s ∈ rows G A ↔
      ∃ c : C2 G A, d2 G A c = 0 ∧ row G A c = s := by
    simp only [rows, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  let label (z : (d2 G A).ker) : ↥(rows G A) :=
    ⟨row G A z.val, (memRows _).2 ⟨z.val, z.property, rfl⟩⟩
  let f : H2 G A → ↥(rows G A) := Quotient.lift label (by
    intro x y h
    apply Subtype.ext
    exact (key x y).1 (Quotient.sound h))
  have hf (z : (d2 G A).ker) : (f (proj z)).val = row G A z.val := rfl
  have onto : Function.Surjective proj := by
    intro q
    induction q using Quotient.inductionOn with
    | _ z => exact ⟨z, rfl⟩
  have bij : Function.Bijective f := by
    constructor
    · intro u v
      obtain ⟨x, rfl⟩ := onto u
      obtain ⟨y, rfl⟩ := onto v
      intro h
      exact (key x y).2 (congrArg Subtype.val h)
    · rintro ⟨s, hs⟩
      obtain ⟨c, hc, rfl⟩ := (memRows s).1 hs
      let z : (d2 G A).ker := ⟨c, hc⟩
      exact ⟨proj z, Subtype.ext (hf z)⟩
  refine ⟨Equiv.ofBijective f bij, ?_⟩
  intro u v
  obtain ⟨x, rfl⟩ := onto u
  obtain ⟨y, rfl⟩ := onto v
  change (f (proj x + proj y)).val = addRows G A (f (proj x)).val (f (proj y)).val
  rw [← proj.map_add]
  simp only [hf]
  change row G A (x.val + y.val) = addRows G A (row G A x.val) (row G A y.val)
  apply Finset.ext
  intro z
  simp only [addRows, Finset.mem_biUnion, Finset.mem_image, memRow]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨x.val + d1 G A a, ⟨a, rfl⟩, y.val, ⟨0, by simp⟩, ?_⟩
    abel
  · rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact ⟨a + b, by rw [map_add] <;> abel⟩
