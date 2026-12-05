import OMAStatements.S_mo_336246
import Mathlib

open Set Manifold

private lemma subarc_minimizing
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ⊤ M]
    [∀ x : M, ENorm (TangentSpace I x)]
    [∀ x : M, ENormSMulClass ℝ (TangentSpace I x)]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    {γ : ℝ → M} {a b s s' : ℝ}
    (has : a ≤ s) (hss' : s ≤ s') (hs'b : s' ≤ b)
    (hγ : CMDiff[Icc a b] ⊤ γ)
    (hmin : pathELength I γ a b = riemannianEDist I (γ a) (γ b))
    (hne : riemannianEDist I (γ a) (γ b) ≠ ⊤) :
    pathELength I γ s s' = riemannianEDist I (γ s) (γ s') := by
  have hγ1 : CMDiff[Icc a b] 1 γ := hγ.of_le (by simp)
  have h1 : riemannianEDist I (γ a) (γ s) ≤ pathELength I γ a s :=
    riemannianEDist_le_pathELength (hγ1.mono (Icc_subset_Icc_right (hss'.trans hs'b))) rfl rfl has
  have h2 : riemannianEDist I (γ s) (γ s') ≤ pathELength I γ s s' :=
    riemannianEDist_le_pathELength (hγ1.mono (Icc_subset_Icc has hs'b)) rfl rfl hss'
  have h3 : riemannianEDist I (γ s') (γ b) ≤ pathELength I γ s' b :=
    riemannianEDist_le_pathELength (hγ1.mono (Icc_subset_Icc_left (has.trans hss'))) rfl rfl hs'b
  have hadd : pathELength I γ a s + pathELength I γ s s' + pathELength I γ s' b =
      pathELength I γ a b := by
    rw [pathELength_add has hss', pathELength_add (has.trans hss') hs'b]
  have htri : riemannianEDist I (γ a) (γ b) ≤
      riemannianEDist I (γ a) (γ s) + riemannianEDist I (γ s) (γ s') +
      riemannianEDist I (γ s') (γ b) := by
    calc riemannianEDist I (γ a) (γ b)
        ≤ riemannianEDist I (γ a) (γ s') + riemannianEDist I (γ s') (γ b) :=
          riemannianEDist_triangle
      _ ≤ (riemannianEDist I (γ a) (γ s) + riemannianEDist I (γ s) (γ s')) +
            riemannianEDist I (γ s') (γ b) := by
          gcongr
          exact riemannianEDist_triangle
  have hsum_ne : pathELength I γ a s + pathELength I γ s s' + pathELength I γ s' b ≠ ⊤ := by
    rw [hadd, hmin]
    exact hne
  have h1_ne : pathELength I γ a s ≠ ⊤ :=
    fun h => hsum_ne (by simp [h])
  have h3_ne : pathELength I γ s' b ≠ ⊤ :=
    fun h => hsum_ne (by simp [h])
  have hle : pathELength I γ a s + pathELength I γ s s' + pathELength I γ s' b ≤
      riemannianEDist I (γ a) (γ s) + riemannianEDist I (γ s) (γ s') +
      riemannianEDist I (γ s') (γ b) := by
    rw [hadd, hmin]
    exact htri
  have hle2 : pathELength I γ a s + pathELength I γ s s' + pathELength I γ s' b ≤
      pathELength I γ a s + riemannianEDist I (γ s) (γ s') + pathELength I γ s' b := by
    calc pathELength I γ a s + pathELength I γ s s' + pathELength I γ s' b
        ≤ riemannianEDist I (γ a) (γ s) + riemannianEDist I (γ s) (γ s') +
            riemannianEDist I (γ s') (γ b) := hle
      _ ≤ pathELength I γ a s + riemannianEDist I (γ s) (γ s') +
            pathELength I γ s' b := by gcongr
  rw [ENNReal.add_le_add_iff_right h3_ne, ENNReal.add_le_add_iff_left h1_ne] at hle2
  exact le_antisymm hle2 h2

theorem OMA.solution : type_of% @OMA.S_mo_336246.main := by
  intro E _ _ H _ I M _ _ _ _ _ _ _ p q γ a b hab ha hb hγ hmin hne r hr
  let t : Fin (r + 1) → ℝ := fun i => a + (b - a) * (i : ℝ) / (r : ℝ)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have ht0 : t 0 = a := by simp [t]
  have htr : t ⟨r, Nat.lt_succ_self r⟩ = b := by
    simp [t, hr_pos.ne']
  have ht_mono : ∀ i : Fin r, t i.castSucc ≤ t i.succ := by
    intro i
    dsimp [t]
    gcongr
    simp
  have ht_ge : ∀ i : Fin (r + 1), a ≤ t i := by
    intro i
    dsimp [t]
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have : 0 ≤ (b - a) * (i : ℝ) / (r : ℝ) := by positivity
    linarith
  have ht_le : ∀ i : Fin (r + 1), t i ≤ b := by
    intro i
    dsimp [t]
    have hi : (i : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
    have hdiv : (b - a) * (i : ℝ) / (r : ℝ) ≤ b - a := by
      rw [div_le_iff₀ hr_pos]
      nlinarith
    linarith
  refine ⟨t, ht0, htr, ht_mono, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hsub : Icc (t i.castSucc) (t i.succ) ⊆ Icc a b :=
      Icc_subset_Icc (ht_ge i.castSucc) (ht_le i.succ)
    refine ⟨hγ.mono hsub, ?_⟩
    intro s hs s' hs' hss'
    have has : a ≤ s := (ht_ge i.castSucc).trans hs.1
    have hs'b : s' ≤ b := hs'.2.trans (ht_le i.succ)
    exact subarc_minimizing I has hss' hs'b hγ (ha ▸ hb ▸ hmin) (ha ▸ hb ▸ hne)
  · intro i hi
    have hEq : t i.succ = t ⟨i + 1, Nat.lt_succ_of_lt hi⟩ := by
      congr 1
    refine ⟨⟨t i.succ, ⟨ht_mono i, le_rfl⟩, rfl⟩, ?_⟩
    rw [hEq]
    refine ⟨t ⟨i + 1, Nat.lt_succ_of_lt hi⟩, ⟨le_rfl, ?_⟩, rfl⟩
    exact ht_mono ⟨i + 1, hi⟩
  · intro _
    rw [← ha, ← ht0]
    exact ⟨t 0, ⟨le_rfl, ht_mono ⟨0, hr⟩⟩, rfl⟩
  · intro _
    rw [← hb, ← htr]
    have hprev : t ⟨r - 1, Nat.lt_succ_of_lt (Nat.sub_lt hr Nat.one_pos)⟩ ≤
        t ⟨r, Nat.lt_succ_self r⟩ := by
      simpa [Fin.castSucc, Fin.succ, Nat.sub_add_cancel hr] using
        ht_mono ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
    exact ⟨t ⟨r, Nat.lt_succ_self r⟩, ⟨hprev, le_rfl⟩, rfl⟩
  · rw [← image_iUnion]
    congr 1
    apply Subset.antisymm
    · refine iUnion_subset fun i => Icc_subset_Icc (ht_ge i.castSucc) (ht_le i.succ)
    · intro x hx
      by_cases hxb : x = b
      · rw [hxb, ← htr]
        have hprev : t ⟨r - 1, Nat.lt_succ_of_lt (Nat.sub_lt hr Nat.one_pos)⟩ ≤
            t ⟨r, Nat.lt_succ_self r⟩ := by
          simpa [Fin.castSucc, Fin.succ, Nat.sub_add_cancel hr] using
            ht_mono ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
        exact mem_iUnion.mpr ⟨⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩, hprev, by
          simp [Fin.succ, Nat.sub_add_cancel hr]⟩
      · have hlt : x < b := lt_of_le_of_ne hx.2 hxb
        have hba : 0 < b - a := sub_pos.mpr (hx.1.trans_lt hlt)
        let u : ℝ := (x - a) / (b - a) * (r : ℝ)
        have hu_nonneg : 0 ≤ u := by
          dsimp [u]
          have : 0 ≤ x - a := sub_nonneg.mpr hx.1
          positivity
        have hu_lt : u < r := by
          dsimp [u]
          rw [mul_lt_iff_lt_one_left hr_pos, div_lt_one hba]
          linarith
        let k : ℕ := Nat.floor u
        have hk_lt : k < r := by
          rw [← @Nat.cast_lt ℝ]
          exact (Nat.floor_le hu_nonneg).trans_lt hu_lt
        have hk1 : (k : ℝ) ≤ u := Nat.floor_le hu_nonneg
        have hk2 : u < (k : ℝ) + 1 := Nat.lt_floor_add_one u
        refine mem_iUnion.mpr ⟨⟨k, hk_lt⟩, ?_, ?_⟩
        · dsimp [t, Fin.castSucc]
          calc a + (b - a) * (k : ℝ) / (r : ℝ)
              ≤ a + (b - a) * u / (r : ℝ) := by gcongr
            _ = x := by
              dsimp [u]
              field_simp [hba.ne', hr_pos.ne']
              ring
        · dsimp [t, Fin.succ]
          calc x
              = a + (b - a) * u / (r : ℝ) := by
                dsimp [u]
                field_simp [hba.ne', hr_pos.ne']
                ring
            _ ≤ a + (b - a) * ((k : ℝ) + 1) / (r : ℝ) := by
              gcongr
            _ = a + (b - a) * ↑(k + 1) / (r : ℝ) := by
              push_cast
              rfl
