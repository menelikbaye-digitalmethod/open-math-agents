import OMAStatements.S_mo_370799

open OMA.S_mo_370799

/-- Johannes Schürz's descending-chain obstruction for the countable-exception order. -/
private theorem noGapOfUncountable (κ : Cardinal) (hκ : Cardinal.aleph0 < κ) :
    ¬ HasGap κ := by
  classical
  rintro ⟨_, upper, _, upperDecreasing, _, _⟩
  have uncountableIndex : Uncountable κ.ord.ToType := by
    rw [← Cardinal.aleph0_lt_mk_iff, Cardinal.mk_toType, Cardinal.card_ord]
    exact hκ
  let index (n : ℕ) : κ.ord.ToType :=
    Ordinal.ToType.mk ⟨(n : Ordinal),
      (Ordinal.natCast_lt_omega0 n).trans (Cardinal.omega0_lt_ord.mpr hκ)⟩
  have indexStep (n : ℕ) : index n < index (n + 1) := by
    apply Ordinal.ToType.mk.strictMono
    change (n : Ordinal) < ((n + 1 : ℕ) : Ordinal)
    exact_mod_cast Nat.lt_succ_self n
  let bad (n : ℕ) : Set κ.ord.ToType :=
    {x | ¬ upper (index (n + 1)) x < upper (index n) x}
  have badCountable : (⋃ n, bad n).Countable :=
    Set.countable_iUnion fun n => upperDecreasing _ _ (indexStep n)
  have badNotUniv : (⋃ n, bad n) ≠ Set.univ := fun h =>
    Set.not_countable_univ_iff.mpr uncountableIndex (h ▸ badCountable)
  obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem _).mp badNotUniv
  obtain ⟨n, hn⟩ :=
    WellFounded.not_rel_apply_succ (r := (· < ·)) (fun n => upper (index n) x)
  exact hx (Set.mem_iUnion.mpr ⟨n, hn⟩)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370799.main) := fun hasGap =>
  hasGap.elim (noGapOfUncountable _ Cardinal.aleph0_lt_aleph_one)
    (noGapOfUncountable _ Cardinal.aleph0_lt_continuum)
