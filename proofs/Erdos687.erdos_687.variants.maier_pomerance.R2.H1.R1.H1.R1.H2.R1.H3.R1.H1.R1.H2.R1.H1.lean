import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1

/-! # Prefix admission and residual gap under disjoint extension -/

-- Credit: @carterleffen

open Filter Finset Real
open scoped Classical

theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  classical
  intro P Y w hY hP
  dsimp only
  intro u hu hne he
  ext s
  simp only [Finset.mem_filter,Finset.mem_powerset]
  apply and_congr_right
  intro hs
  have hus := Finset.mem_powerset.mp (Finset.mem_filter.mp hu).1
  have hsu : ∀ p∈s, p < u.min' hne := fun p hp => (Finset.mem_filter.mp (hs hp)).2
  have hsP : s ⊆ P := fun _ hp => (Finset.mem_filter.mp (hs hp)).1
  have hd : Disjoint u s := Finset.disjoint_left.mpr fun p hpu hps =>
    (not_lt_of_ge (u.min'_le p hpu)) (hsu p hps)
  have upper (p : ℕ) (hpu : p∈u) :
      (u∪s).filter (p ≤ ·) = u.filter (p ≤ ·) := by
    ext q
    simp only [Finset.mem_filter,Finset.mem_union]
    constructor
    · rintro ⟨hq,hpq⟩
      refine ⟨hq.resolve_right (fun h => (not_lt_of_ge hpq)
        ((hsu q h).trans_le (u.min'_le p hpu))),hpq⟩
    · grind
  have lower (p : ℕ) (hps : p∈s) :
      (u∪s).filter (p ≤ ·) = u ∪ s.filter (p ≤ ·) := by
    ext q
    simp only [Finset.mem_filter,Finset.mem_union]
    constructor
    · grind
    · rintro (hu' | ⟨hs',hle⟩)
      · exact ⟨Or.inl hu',((hsu p hps).trans_le (u.min'_le q hu')).le⟩
      · exact ⟨Or.inr hs',hle⟩
  have hEven (v : Finset ℕ) (hv : v⊆s) :
      Even (u∪v).card ↔ Even v.card := by
    rw [Finset.card_union_of_disjoint (hd.mono_right hv),Nat.even_add]
    simp [he]
  have hn (p : ℕ) (hp : p∈P) : (p:ℝ) ≠ 0 := by exact_mod_cast (hP p hp).ne'
  have gap (v : Finset ℕ) (hv : v⊆s) :
      log (Y/(∏ q∈u∪v,(q:ℝ)))/log w+2-1/100 =
        log (Y/(∏ q∈u,(q:ℝ)))/log w+2-1/100-∑ q∈v,log (q:ℝ)/log w := by
    have hu0 := Finset.prod_ne_zero_iff.mpr (fun p hp => hn p (hus hp))
    have hv0 := Finset.prod_ne_zero_iff.mpr (fun p hp => hn p (hsP (hv hp)))
    rw [Finset.prod_union (hd.mono_right hv),Real.log_div hY.ne' (mul_ne_zero hu0 hv0),
      Real.log_mul hu0 hv0,Real.log_div hY.ne' hu0,Real.log_prod (fun p hp => hn p (hsP (hv hp))),
      ← Finset.sum_div]
    ring
  constructor
  · intro hh p hp hev
    have v := hh.2 p (Finset.mem_union_right _ hp)
    rw [lower p hp] at v
    have hs' := Finset.filter_subset (p ≤ ·) s
    simpa only [gap _ hs'] using v ((hEven _ hs').mpr hev)
  · intro hh
    refine ⟨Finset.union_subset hus hsP,?_⟩
    intro p hp
    rcases Finset.mem_union.mp hp with hup | hsp
    · grind
    · aesop
