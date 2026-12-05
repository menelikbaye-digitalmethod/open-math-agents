import OMAStatements.S_mo_292506

-- Problem: An estimate to show that Goss L functions are entire
-- Credit: @indexasuna

open scoped BigOperators

namespace OMA.P_mo_292506

private lemma val_algebraMap_nonneg {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    (v : AddValuation K (WithTop ℤ)) (c : F) : (0 : WithTop ℤ) ≤ v (algebraMap F K c) := by
  by_cases hc : c = 0
  · simp [hc, v.map_zero]
  have hne : algebraMap F K c ≠ 0 := (map_ne_zero (algebraMap F K)).mpr hc
  obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hne)
  have h := congrArg (fun x : F => v (algebraMap F K x))
    (FiniteField.pow_card_sub_one_eq_one c hc)
  rw [map_pow, map_one, v.map_pow, v.map_one, ← hz] at h
  norm_cast at h
  rw [nsmul_eq_mul] at h
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hn : (0 : ℤ) < (Fintype.card F - 1 : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hq
  rw [← hz, (mul_eq_zero.mp h).resolve_left hn.ne']
  exact le_rfl

private lemma val_natCast_nonneg {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    (v : AddValuation K (WithTop ℤ)) (n : ℕ) : (0 : WithTop ℤ) ≤ v (n : K) := by
  simpa using val_algebraMap_nonneg (F := F) v (n : F)

private lemma map_sum_le {α K : Type*} [Field K] (v : AddValuation K (WithTop ℤ))
    (s : Finset α) (g : α → K) (b : WithTop ℤ) (hb : ∀ a ∈ s, b ≤ v (g a)) :
    b ≤ v (∑ a ∈ s, g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [v.map_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact v.map_le_add (hb a (Finset.mem_insert_self a s))
      (ih fun x hx => hb x (Finset.mem_insert_of_mem hx))

private lemma map_prod_eq {α K : Type*} [Field K] (v : AddValuation K (WithTop ℤ))
    (s : Finset α) (g : α → K) :
    v (∏ a ∈ s, g a) = ∑ a ∈ s, v (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [v.map_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, v.map_mul, ih]

private lemma natCast_nsmul (a b : ℕ) :
    a • ((((b : ℕ) : ℤ) : WithTop ℤ)) = ((((a * b : ℕ) : ℤ) : WithTop ℤ)) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [succ_nsmul, ih]
    norm_cast
    ring

private lemma sum_natCast_withTop {α : Type*} (s : Finset α) (g : α → ℕ) :
    ∑ a ∈ s, ((((g a : ℕ) : ℤ) : WithTop ℤ)) = ((((∑ a ∈ s, g a : ℕ) : ℤ) : WithTop ℤ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
    norm_cast

private lemma sum_nonneg_withTop {α : Type*} (s : Finset α) (g : α → WithTop ℤ)
    (hg : ∀ a ∈ s, (0 : WithTop ℤ) ≤ g a) : (0 : WithTop ℤ) ≤ ∑ a ∈ s, g a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_nonneg (hg a (Finset.mem_insert_self a s))
      (ih fun x hx => hg x (Finset.mem_insert_of_mem hx))

private lemma val_sum_prod_nonneg {F E K : Type*} [Field F] [Fintype F]
    [AddCommGroup E] [Module F E] [Fintype E] [Field K] [Algebra F K]
    {t : ℕ} (v : AddValuation K (WithTop ℤ)) (f : Fin t → E →ₗ[F] K)
    (hf : ∀ (w : E) (h : Fin t), (0 : WithTop ℤ) ≤ v (f h w)) (i : Fin t → ℕ) :
    (0 : WithTop ℤ) ≤ v (∑ w : E, ∏ h : Fin t, f h w ^ i h) := by
  refine map_sum_le v Finset.univ _ 0 fun w _ => ?_
  rw [map_prod_eq]
  refine sum_nonneg_withTop Finset.univ _ fun h _ => ?_
  rw [v.map_pow]
  simpa using nsmul_le_nsmul_right (hf w h) (i h)

private lemma sum_algebraMap_pow_eq_zero {F K : Type*} [Field F] [Fintype F]
    [Field K] [Algebra F K] {k : ℕ} (hk : k < Fintype.card F - 1) :
    ∑ c : F, algebraMap F K c ^ k = 0 := by
  have h : ∑ c : F, c ^ k = 0 := FiniteField.sum_pow_lt_card_sub_one F k hk
  simpa [map_sum, map_pow] using congrArg (algebraMap F K) h

private lemma level_sub_finrank {F E K : Type*} [Field F] [Fintype F]
    [AddCommGroup E] [Module F E] [Field K] [Algebra F K]
    {t : ℕ} (v : AddValuation K (WithTop ℤ)) (f : Fin t → E →ₗ[F] K)
    (E₁ : Submodule F E) (k : ℕ) :
    Module.finrank F (OMA.S_mo_292506.level v (fun h => (f h).comp E₁.subtype) k) =
      Module.finrank F ↥(E₁ ⊓ OMA.S_mo_292506.level v f k) := by
  let e : OMA.S_mo_292506.level v (fun h => (f h).comp E₁.subtype) k ≃ₗ[F]
      ↥(E₁ ⊓ OMA.S_mo_292506.level v f k) :=
    { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact e.finrank_eq

private lemma bound_of_finrank.{u} {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    (t : ℕ) (v : AddValuation K (WithTop ℤ)) (N : ℕ) :
    ∀ d : ℕ, ∀ (E : Type u) [AddCommGroup E] [Module F E] [Fintype E],
      Module.finrank F E = d →
      ∀ (f : Fin t → E →ₗ[F] K),
        (∀ (w : E) (h : Fin t), (0 : WithTop ℤ) ≤ v (f h w)) →
        ∀ (i : Fin t → ℕ),
          ((((Fintype.card F - 1) *
            ∑ j ∈ Finset.range N, Module.finrank F (OMA.S_mo_292506.level v f (j + 1)) : ℕ) : ℤ) : WithTop ℤ) ≤
            v (∑ w : E, ∏ h : Fin t, f h w ^ i h) := by
  classical
  intro d
  induction d with
  | zero =>
    intro E _ _ _ hd f hf i
    have hsum0 : ∑ j ∈ Finset.range N, Module.finrank F (OMA.S_mo_292506.level v f (j + 1)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hle := Submodule.finrank_le (OMA.S_mo_292506.level v f (j + 1))
      omega
    rw [hsum0, mul_zero]
    exact val_sum_prod_nonneg v f hf i
  | succ d ih =>
    intro E _ _ _ hd f hf i
    let S : Finset ℕ := (Finset.Icc 1 N).filter (fun k => OMA.S_mo_292506.level v f k ≠ ⊥)
    by_cases hS : S.Nonempty
    · let m : ℕ := S.max' hS
      have hmS : m ∈ S := Finset.max'_mem S hS
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmS).1).1
      have hmN : m ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmS).1).2
      have hmne : OMA.S_mo_292506.level v f m ≠ ⊥ := (Finset.mem_filter.mp hmS).2
      obtain ⟨e, he_mem, he_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hmne
      obtain ⟨E₁, hcompl⟩ := Submodule.exists_isCompl (F ∙ e)
      let : Fintype E₁ := Fintype.ofFinite E₁
      have hfe : Module.finrank F (F ∙ e) = 1 := finrank_span_singleton he_ne
      have hadd0 := Submodule.finrank_sup_add_finrank_inf_eq (F ∙ e) E₁
      rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, hfe, hd] at hadd0
      have hd1 : Module.finrank F E₁ = d := by omega
      let f₁ : Fin t → E₁ →ₗ[F] K := fun h => (f h).comp E₁.subtype
      have hf₁ : ∀ (u : E₁) (h : Fin t), (0 : WithTop ℤ) ≤ v (f₁ h u) := fun u h => hf u.1 h
      have hfin_eq : ∑ j ∈ Finset.range N, Module.finrank F (OMA.S_mo_292506.level v f (j + 1)) =
          m + ∑ j ∈ Finset.range N, Module.finrank F (OMA.S_mo_292506.level v f₁ (j + 1)) := by
        have hpt : ∀ j ∈ Finset.range N,
            Module.finrank F (OMA.S_mo_292506.level v f (j + 1)) =
              Module.finrank F (OMA.S_mo_292506.level v f₁ (j + 1)) + if j < m then 1 else 0 := by
          intro j hj
          have hjN : j + 1 ≤ N := Finset.mem_range.mp hj
          rw [level_sub_finrank v f E₁ (j + 1)]
          by_cases hjm : j < m
          · rw [if_pos hjm]
            have he_k : e ∈ OMA.S_mo_292506.level v f (j + 1) := by
              intro h
              have hle : (((j + 1 : ℕ) : ℤ) : WithTop ℤ) ≤ (((m : ℕ) : ℤ) : WithTop ℤ) := by
                exact_mod_cast Nat.succ_le_of_lt hjm
              exact hle.trans (he_mem h)
            have hspan : F ∙ e ≤ OMA.S_mo_292506.level v f (j + 1) :=
              Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he_k)
            have hsup : E₁ ⊔ OMA.S_mo_292506.level v f (j + 1) = ⊤ := by
              rw [eq_top_iff, ← hcompl.sup_eq_top, sup_comm]
              exact sup_le_sup_left hspan E₁
            have hmod := Submodule.finrank_sup_add_finrank_inf_eq E₁ (OMA.S_mo_292506.level v f (j + 1))
            rw [hsup, finrank_top, hd, hd1] at hmod
            omega
          · rw [if_neg hjm]
            have hbot : OMA.S_mo_292506.level v f (j + 1) = ⊥ := by
              by_contra hne
              have hmemS : j + 1 ∈ S := Finset.mem_filter.mpr
                ⟨Finset.mem_Icc.mpr ⟨Nat.succ_pos j, hjN⟩, hne⟩
              have := Finset.le_max' S (j + 1) hmemS
              omega
            rw [hbot, inf_bot_eq, finrank_bot]
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
        have hcount : ∑ j ∈ Finset.range N, (if j < m then 1 else 0) = m := by
          have hfilt : (Finset.range N).filter (· < m) = Finset.range m := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_range]
            omega
          simp [Finset.sum_boole, hfilt]
        omega
      let eqv : E₁ × F ≃ E := Equiv.ofBijective (fun p => p.1.1 + p.2 • e) ⟨by
        rintro ⟨u₁, c₁⟩ ⟨u₂, c₂⟩ h
        have hdiff : (c₁ - c₂) • e = u₂.1 - u₁.1 := by
          dsimp only at h
          rw [sub_smul]
          have h' : c₁ • e + u₁.1 = c₂ • e + u₂.1 := by rw [add_comm, h, add_comm]
          calc c₁ • e - c₂ • e = (c₁ • e + u₁.1) - c₂ • e - u₁.1 := by abel
            _ = (c₂ • e + u₂.1) - c₂ • e - u₁.1 := by rw [h']
            _ = u₂.1 - u₁.1 := by abel
        have hmem1 : (c₁ - c₂) • e ∈ (F ∙ e) := Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e)
        have hmem2 : (c₁ - c₂) • e ∈ E₁ := by rw [hdiff]; exact E₁.sub_mem u₂.2 u₁.2
        have hzero : (c₁ - c₂) • e = 0 := by
          have : (c₁ - c₂) • e ∈ (F ∙ e) ⊓ E₁ := ⟨hmem1, hmem2⟩
          rwa [hcompl.inf_eq_bot, Submodule.mem_bot] at this
        have hc : c₁ = c₂ := sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right he_ne)
        subst hc
        have hu : u₁.1 = u₂.1 := add_right_cancel h
        exact Prod.ext (Subtype.ext hu) rfl, by
        intro w
        have hw : w ∈ (F ∙ e) ⊔ E₁ := by rw [hcompl.sup_eq_top]; trivial
        obtain ⟨y, hy, u, hu, rfl⟩ := Submodule.mem_sup.mp hw
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
        exact ⟨⟨⟨u, hu⟩, c⟩, add_comm u (c • e)⟩⟩
      let Rset : Finset (Fin t → ℕ) := Fintype.piFinset (fun h => Finset.range (i h + 1))
      have hexpand : ∑ w : E, ∏ h : Fin t, f h w ^ i h =
          ∑ r ∈ Rset,
            (∏ h : Fin t, ((i h).choose (r h) : K)) *
            (∑ c : F, algebraMap F K c ^ (∑ h : Fin t, r h)) *
            (∏ h : Fin t, f h e ^ r h) *
            (∑ u : E₁, ∏ h : Fin t, f₁ h u ^ (i h - r h)) := by
        calc ∑ w : E, ∏ h : Fin t, f h w ^ i h
            = ∑ p : E₁ × F, ∏ h : Fin t, f h (p.1.1 + p.2 • e) ^ i h :=
              (Fintype.sum_equiv eqv _ _ fun _ => rfl).symm
          _ = ∑ u : E₁, ∑ c : F, ∏ h : Fin t, (c • f h e + f h u.1) ^ i h := by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun c _ =>
                Finset.prod_congr rfl fun h _ => ?_
              rw [map_add, map_smul, add_comm]
          _ = ∑ u : E₁, ∑ c : F, ∑ r ∈ Rset,
                ∏ h : Fin t, ((c • f h e) ^ r h * (f h u.1) ^ (i h - r h) * ((i h).choose (r h) : K)) := by
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun c _ => ?_
              have : ∀ h : Fin t, (c • f h e + f h u.1) ^ i h =
                  ∑ k ∈ Finset.range (i h + 1),
                    (c • f h e) ^ k * (f h u.1) ^ (i h - k) * ((i h).choose k : K) :=
                fun h => add_pow (c • f h e) (f h u.1) (i h)
              simp_rw [this]
              exact Finset.prod_univ_sum _ _
          _ = ∑ u : E₁, ∑ r ∈ Rset, ∑ c : F,
                ∏ h : Fin t, ((c • f h e) ^ r h * (f h u.1) ^ (i h - r h) * ((i h).choose (r h) : K)) :=
              Finset.sum_congr rfl fun u _ => Finset.sum_comm
          _ = ∑ r ∈ Rset, ∑ u : E₁, ∑ c : F,
                ∏ h : Fin t, ((c • f h e) ^ r h * (f h u.1) ^ (i h - r h) * ((i h).choose (r h) : K)) :=
              Finset.sum_comm
          _ = ∑ r ∈ Rset, ∑ u : E₁, ∑ c : F,
                ((∏ h : Fin t, ((i h).choose (r h) : K)) *
                  algebraMap F K c ^ (∑ h : Fin t, r h) *
                  (∏ h : Fin t, f h e ^ r h) *
                  (∏ h : Fin t, f₁ h u ^ (i h - r h))) := by
              refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun u _ =>
                Finset.sum_congr rfl fun c _ => ?_
              simp_rw [Algebra.smul_def, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
              change (algebraMap F K c ^ (∑ h, r h) * ∏ h, f h e ^ r h) *
                  (∏ h, f₁ h u ^ (i h - r h)) * (∏ h, ((i h).choose (r h) : K)) = _
              ring
          _ = ∑ r ∈ Rset,
                (∏ h : Fin t, ((i h).choose (r h) : K)) *
                (∑ c : F, algebraMap F K c ^ (∑ h : Fin t, r h)) *
                (∏ h : Fin t, f h e ^ r h) *
                (∑ u : E₁, ∏ h : Fin t, f₁ h u ^ (i h - r h)) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              have hinner : ∀ u : E₁,
                  ∑ c : F, ((∏ h : Fin t, ((i h).choose (r h) : K)) *
                    algebraMap F K c ^ (∑ h : Fin t, r h) *
                    (∏ h : Fin t, f h e ^ r h) *
                    (∏ h : Fin t, f₁ h u ^ (i h - r h))) =
                  ((∏ h : Fin t, ((i h).choose (r h) : K)) *
                    (∑ c : F, algebraMap F K c ^ (∑ h : Fin t, r h)) *
                    (∏ h : Fin t, f h e ^ r h)) *
                    (∏ h : Fin t, f₁ h u ^ (i h - r h)) := by
                intro u
                rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
              simp_rw [hinner, ← Finset.mul_sum]
      rw [hexpand]
      refine map_sum_le v Rset _ _ fun r _ => ?_
      by_cases hr : ∑ h : Fin t, r h < Fintype.card F - 1
      · rw [sum_algebraMap_pow_eq_zero hr, mul_zero, zero_mul, zero_mul, v.map_zero]
        exact le_top
      · have hrge : Fintype.card F - 1 ≤ ∑ h : Fin t, r h := Nat.le_of_not_lt hr
        rw [v.map_mul, v.map_mul, v.map_mul]
        have h1 : (0 : WithTop ℤ) ≤ v (∏ h : Fin t, ((i h).choose (r h) : K)) := by
          rw [map_prod_eq]
          exact sum_nonneg_withTop Finset.univ _ fun h _ => val_natCast_nonneg (F := F) v _
        have h2 : (0 : WithTop ℤ) ≤ v (∑ c : F, algebraMap F K c ^ (∑ h : Fin t, r h)) := by
          have : ∑ c : F, algebraMap F K c ^ (∑ h : Fin t, r h) =
              algebraMap F K (∑ c : F, c ^ (∑ h : Fin t, r h)) := by
            simp [map_sum, map_pow]
          rw [this]
          exact val_algebraMap_nonneg v _
        have h3 : ((((Fintype.card F - 1) * m : ℕ) : ℤ) : WithTop ℤ) ≤
            v (∏ h : Fin t, f h e ^ r h) := by
          rw [map_prod_eq]
          have hstep : ∑ h : Fin t, ((((r h * m : ℕ) : ℤ) : WithTop ℤ)) ≤
              ∑ h : Fin t, v (f h e ^ r h) := by
            refine Finset.sum_le_sum fun h _ => ?_
            rw [v.map_pow, ← natCast_nsmul]
            exact nsmul_le_nsmul_right (he_mem h) (r h)
          rw [sum_natCast_withTop] at hstep
          have hle_nat : (Fintype.card F - 1) * m ≤ ∑ h : Fin t, r h * m := by
            rw [← Finset.sum_mul]
            exact Nat.mul_le_mul_right m hrge
          exact (by exact_mod_cast hle_nat : ((((Fintype.card F - 1) * m : ℕ) : ℤ) : WithTop ℤ) ≤
            ((((∑ h : Fin t, r h * m : ℕ) : ℤ) : WithTop ℤ))).trans hstep
        have h4 := ih E₁ hd1 f₁ hf₁ (fun h => i h - r h)
        have hcomb : ((((Fintype.card F - 1) *
            ∑ j ∈ Finset.range N, Module.finrank F (OMA.S_mo_292506.level v f (j + 1)) : ℕ) : ℤ) : WithTop ℤ) =
            0 + 0 + ((((Fintype.card F - 1) * m : ℕ) : ℤ) : WithTop ℤ) +
            ((((Fintype.card F - 1) *
              ∑ j ∈ Finset.range N, Module.finrank F (OMA.S_mo_292506.level v f₁ (j + 1)) : ℕ) : ℤ) : WithTop ℤ) := by
          rw [hfin_eq, mul_add, zero_add, zero_add]
          norm_cast
        rw [hcomb]
        exact add_le_add (add_le_add (add_le_add h1 h2) h3) h4
    · have hsum0 : ∑ j ∈ Finset.range N, Module.finrank F (OMA.S_mo_292506.level v f (j + 1)) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjN : j + 1 ≤ N := Finset.mem_range.mp hj
        have hbot : OMA.S_mo_292506.level v f (j + 1) = ⊥ := by
          by_contra hne
          exact hS ⟨j + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_pos j, hjN⟩, hne⟩⟩
        rw [hbot, finrank_bot]
      rw [hsum0, mul_zero]
      exact val_sum_prod_nonneg v f hf i

end OMA.P_mo_292506

theorem OMA.solution : type_of% @OMA.S_mo_292506.main := by
  intro F J K _ _ _ _ _ _ W _ t L v _ hpos i inst
  unfold OMA.S_mo_292506.weightedDimension
  refine ciSup_le fun N => ?_
  exact OMA.P_mo_292506.bound_of_finrank t v N (Module.finrank F W) W rfl
    (fun h => (L h).comp W.subtype) (fun w h => (hpos w h).le) i
