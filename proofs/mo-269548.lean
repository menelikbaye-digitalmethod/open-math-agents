import OMAStatements.S_mo_269548

private lemma fisher_inequality (v k lam : ℕ) (hlam : lam < k) (_hk : k ≤ v)
    (B : Finset (Finset (Fin v)))
    (hcard : ∀ A ∈ B, A.card = k)
    (hinter : ∀ A ∈ B, ∀ C ∈ B, A ≠ C → (A ∩ C).card = lam) :
    B.card ≤ v := by
  let indVec : B → (Fin v → ℝ) := fun A x => if x ∈ A.1 then 1 else 0
  have hli : LinearIndependent ℝ indVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h_dot : ∑ x : Fin v, (∑ A : B, c A * indVec A x) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have hx := congr_fun hc x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx
      rw [hx, zero_pow two_ne_zero]
    have h_expand : ∑ x : Fin v, (∑ A : B, c A * indVec A x) ^ 2 =
        ((k : ℝ) - (lam : ℝ)) * (∑ A : B, (c A) ^ 2) + (lam : ℝ) * (∑ A : B, c A) ^ 2 := by
      have h_sq : ∀ x : Fin v, (∑ A : B, c A * indVec A x) ^ 2 =
          ∑ A : B, ∑ C : B, (c A * c C) * (indVec A x * indVec C x) := by
        intro x
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun C _ => ?_
        ring
      simp_rw [h_sq]
      rw [Finset.sum_comm]
      have h_swap : (∑ A : B, ∑ x : Fin v, ∑ C : B, c A * c C * (indVec A x * indVec C x)) =
          ∑ A : B, ∑ C : B, c A * c C * ∑ x : Fin v, indVec A x * indVec C x := by
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun C _ => ?_
        rw [← Finset.mul_sum]
      rw [h_swap]
      have h_inner : ∀ A C : B, (∑ x : Fin v, indVec A x * indVec C x) =
          if A = C then (k : ℝ) else (lam : ℝ) := by
        intro A C
        have h_ite : ∀ x : Fin v, indVec A x * indVec C x =
            if x ∈ A.1 ∩ C.1 then (1 : ℝ) else 0 := by
          intro x
          by_cases hA : x ∈ A.1 <;> by_cases hC : x ∈ C.1 <;>
            simp [indVec, hA, hC, Finset.mem_inter]
        have h_sum_inter : (∑ x : Fin v, if x ∈ A.1 ∩ C.1 then (1 : ℝ) else 0) =
            ((A.1 ∩ C.1).card : ℝ) := by
          rw [Finset.sum_boole]
          congr 2
          ext x
          simp
        simp_rw [h_ite, h_sum_inter]
        by_cases hAC : A = C
        · subst hAC
          simp [hcard A.1 A.2]
        · have hne : A.1 ≠ C.1 := fun h => hAC (Subtype.ext h)
          simp [hAC, hinter A.1 A.2 C.1 C.2 hne]
      simp_rw [h_inner]
      have h_split : (∑ A : B, ∑ C : B, c A * c C * (if A = C then (k : ℝ) else (lam : ℝ))) =
          (∑ A : B, ∑ C : B, if A = C then ((k : ℝ) - (lam : ℝ)) * (c A) ^ 2 else 0) +
            ∑ A : B, ∑ C : B, (lam : ℝ) * (c A * c C) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun C _ => ?_
        by_cases hAC : A = C
        · subst hAC
          simp only [↓reduceIte]
          ring
        · simp only [hAC, ↓reduceIte]
          ring
      rw [h_split]
      have h_diag : (∑ A : B, ∑ C : B, if A = C then ((k : ℝ) - (lam : ℝ)) * (c A) ^ 2 else 0) =
          ((k : ℝ) - (lam : ℝ)) * ∑ A : B, (c A) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun A _ => ?_
        simp
      have h_all : (∑ A : B, ∑ C : B, (lam : ℝ) * (c A * c C)) = (lam : ℝ) * (∑ A : B, c A) ^ 2 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
      rw [h_diag, h_all]
    rw [h_dot] at h_expand
    have hkl : (0 : ℝ) < (k : ℝ) - (lam : ℝ) := by
      have : (lam : ℝ) < (k : ℝ) := by exact_mod_cast hlam
      linarith
    have h_lam_nonneg : 0 ≤ (lam : ℝ) * (∑ A : B, c A) ^ 2 := by positivity
    have h_sq_nonpos : ((k : ℝ) - (lam : ℝ)) * (∑ A : B, (c A) ^ 2) ≤ 0 := by linarith
    have h_sum_nonneg : 0 ≤ ∑ A : B, (c A) ^ 2 := Finset.sum_nonneg fun A _ => sq_nonneg _
    have h_sum_zero : ∑ A : B, (c A) ^ 2 = 0 := by nlinarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun A _ => sq_nonneg (c A))] at h_sum_zero
    intro A
    exact sq_eq_zero_iff.mp (h_sum_zero A (Finset.mem_univ A))
  have h_le := hli.fintype_card_le_finrank
  rw [Module.finrank_fin_fun ℝ, Fintype.card_coe] at h_le
  exact h_le

private lemma deza_theorem (v k : ℕ) (hk2 : 2 ≤ k) (_hkv : k ≤ v)
    (B : Finset (Finset (Fin v)))
    (hcard : ∀ A ∈ B, A.card = k)
    (hinter : ∀ A ∈ B, ∀ C ∈ B, A ≠ C → (A ∩ C).card = 1) :
    ((∃ x : Fin v, ∀ A ∈ B, x ∈ A) ∧ B.card ≤ (v - 1) / (k - 1)) ∨
      B.card ≤ k ^ 2 - k + 1 := by
  by_cases h_sun : ∃ x : Fin v, ∀ A ∈ B, x ∈ A
  · left
    refine ⟨h_sun, ?_⟩
    rcases h_sun with ⟨x, hx⟩
    have h_disj : (B : Set (Finset (Fin v))).PairwiseDisjoint (fun A => A.erase x) := by
      intro A hA C hC hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro y hyA hyC
      have hyx : y ≠ x := (Finset.mem_erase.mp hyA).1
      have h_sub : {x, y} ⊆ A ∩ C := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hx A hA, hx C hC⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hyA).2, (Finset.mem_erase.mp hyC).2⟩
      have h2 : 2 ≤ (A ∩ C).card := by
        have hpair : ({x, y} : Finset (Fin v)).card = 2 := Finset.card_pair hyx.symm
        rw [← hpair]
        exact Finset.card_le_card h_sub
      have h1 : (A ∩ C).card = 1 := hinter A hA C hC hne
      omega
    have h_biUnion_sub : B.biUnion (fun A => A.erase x) ⊆ Finset.univ.erase x := by
      intro y hy
      rw [Finset.mem_biUnion] at hy
      rcases hy with ⟨A, _, hyA⟩
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hyA).1, Finset.mem_univ y⟩
    have h_card_biUnion : (B.biUnion (fun A => A.erase x)).card = B.card * (k - 1) := by
      rw [Finset.card_biUnion h_disj]
      calc ∑ A ∈ B, (A.erase x).card
          = ∑ _A ∈ B, (k - 1) := by
              refine Finset.sum_congr rfl fun A hA => ?_
              rw [Finset.card_erase_of_mem (hx A hA), hcard A hA]
        _ = B.card * (k - 1) := by simp
    have h_mul_le : B.card * (k - 1) ≤ v - 1 := by
      rw [← h_card_biUnion]
      calc (B.biUnion (fun A => A.erase x)).card
          ≤ (Finset.univ.erase x).card := Finset.card_le_card h_biUnion_sub
        _ = v - 1 := by simp [Finset.card_erase_of_mem]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < k - 1)).mpr h_mul_le
  · right
    push Not at h_sun
    rcases B.eq_empty_or_nonempty with rfl | ⟨A₀, hA₀⟩
    · simp
    have h_deg : ∀ x : Fin v, (B.filter (fun A => x ∈ A)).card ≤ k := by
      intro x
      obtain ⟨C, hC, hxC⟩ := h_sun x
      let Sx : Finset (Finset (Fin v)) := B.filter (fun A => x ∈ A)
      have h_ne_C : ∀ A ∈ Sx, A ≠ C := by
        intro A hA hAC
        rw [hAC] at hA
        exact hxC (Finset.mem_filter.mp hA).2
      have h_nonempty : ∀ A ∈ Sx, (A ∩ C).Nonempty := by
        intro A hA
        have h1 : (A ∩ C).card = 1 := hinter A (Finset.mem_filter.mp hA).1 C hC (h_ne_C A hA)
        exact Finset.card_pos.mp (by omega)
      let f : Finset (Fin v) → Fin v := fun A =>
        if h : (A ∩ C).Nonempty then h.choose else x
      have hf_mem : ∀ A ∈ Sx, f A ∈ A ∩ C := by
        intro A hA
        dsimp [f]
        rw [dif_pos (h_nonempty A hA)]
        exact (h_nonempty A hA).choose_spec
      have hf_inj : Set.InjOn f (Sx : Set (Finset (Fin v))) := by
        intro A₁ hA₁ A₂ hA₂ heq
        by_contra hne
        have h1 : f A₁ ∈ A₁ ∩ C := hf_mem A₁ hA₁
        have h2 : f A₂ ∈ A₂ ∩ C := hf_mem A₂ hA₂
        rw [← heq] at h2
        have hyC : f A₁ ∈ C := (Finset.mem_inter.mp h1).2
        have hyx : f A₁ ≠ x := fun h => hxC (h ▸ hyC)
        have hx1 : x ∈ A₁ := (Finset.mem_filter.mp hA₁).2
        have hx2 : x ∈ A₂ := (Finset.mem_filter.mp hA₂).2
        have h_sub : {x, f A₁} ⊆ A₁ ∩ A₂ := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hx1, hx2⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h1).1, (Finset.mem_inter.mp h2).1⟩
        have h2card : 2 ≤ (A₁ ∩ A₂).card := by
          have hpair : ({x, f A₁} : Finset (Fin v)).card = 2 := Finset.card_pair hyx.symm
          rw [← hpair]
          exact Finset.card_le_card h_sub
        have h1card : (A₁ ∩ A₂).card = 1 :=
          hinter A₁ (Finset.mem_filter.mp hA₁).1 A₂ (Finset.mem_filter.mp hA₂).1 hne
        omega
      have himg_sub : Sx.image f ⊆ C := by
        intro y hy
        rw [Finset.mem_image] at hy
        rcases hy with ⟨A, hA, rfl⟩
        exact (Finset.mem_inter.mp (hf_mem A hA)).2
      calc Sx.card = (Sx.image f).card := (Finset.card_image_of_injOn hf_inj).symm
        _ ≤ C.card := Finset.card_le_card himg_sub
        _ = k := hcard C hC
    have hB_cover : B ⊆ insert A₀ (A₀.biUnion fun x => (B.filter (fun A => x ∈ A)).erase A₀) := by
      intro A hA
      by_cases hAA₀ : A = A₀
      · subst hAA₀
        exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem ?_
        have h1 : (A ∩ A₀).card = 1 := hinter A hA A₀ hA₀ hAA₀
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (A ∩ A₀).card)
        rw [Finset.mem_inter] at hx
        rw [Finset.mem_biUnion]
        exact ⟨x, hx.2, Finset.mem_erase.mpr ⟨hAA₀, Finset.mem_filter.mpr ⟨hA, hx.1⟩⟩⟩
    have h_bi_card : (A₀.biUnion fun x => (B.filter (fun A => x ∈ A)).erase A₀).card ≤ k * (k - 1) := by
      calc (A₀.biUnion fun x => (B.filter (fun A => x ∈ A)).erase A₀).card
          ≤ ∑ x ∈ A₀, ((B.filter (fun A => x ∈ A)).erase A₀).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ A₀, (k - 1) := by
            refine Finset.sum_le_sum fun x hxA₀ => ?_
            have hA₀_mem : A₀ ∈ B.filter (fun A => x ∈ A) := Finset.mem_filter.mpr ⟨hA₀, hxA₀⟩
            rw [Finset.card_erase_of_mem hA₀_mem]
            exact Nat.sub_le_sub_right (h_deg x) 1
        _ = A₀.card * (k - 1) := by simp
        _ = k * (k - 1) := by rw [hcard A₀ hA₀]
    have h_total : B.card ≤ 1 + k * (k - 1) := by
      calc B.card
          ≤ (insert A₀ (A₀.biUnion fun x => (B.filter (fun A => x ∈ A)).erase A₀)).card :=
              Finset.card_le_card hB_cover
        _ ≤ (A₀.biUnion fun x => (B.filter (fun A => x ∈ A)).erase A₀).card + 1 :=
              Finset.card_insert_le _ _
        _ ≤ 1 + k * (k - 1) := by omega
    have h_alg : 1 + k * (k - 1) = k ^ 2 - k + 1 := by
      have hk_le_sq : k ≤ k ^ 2 := by nlinarith
      zify [hk_le_sq, (by omega : 1 ≤ k)]
      ring
    omega

theorem OMA.solution : type_of% @OMA.S_mo_269548.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fisher_inequality
  · exact deza_theorem
  · intro v hv
    let B : Finset (Finset (Fin v)) := Finset.univ.image (fun x : Fin v => ({x} : Finset (Fin v)))
    refine ⟨B, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_fin]
    · intro A hA
      rw [Finset.mem_image] at hA
      rcases hA with ⟨x, _, rfl⟩
      exact Finset.card_singleton x
    · intro A hA C hC hne
      rw [Finset.mem_image] at hA hC
      rcases hA with ⟨x, _, rfl⟩
      rcases hC with ⟨y, _, rfl⟩
      have hxy : x ≠ y := fun h => hne (by subst h; rfl)
      rw [Finset.card_eq_zero, Finset.disjoint_iff_inter_eq_empty.mp]
      exact Finset.disjoint_singleton.mpr hxy
  · intro v hv
    let B : Finset (Finset (Fin v)) := Finset.univ.image (fun x : Fin v => Finset.univ.erase x)
    have hinj : Function.Injective (fun x : Fin v => Finset.univ.erase x) := by
      intro x y hxy
      by_contra hne
      have hx : x ∈ Finset.univ.erase y := by simp [hne]
      dsimp only at hxy
      rw [← hxy] at hx
      exact (Finset.mem_erase.mp hx).1 rfl
    refine ⟨B, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    · intro A hA
      rw [Finset.mem_image] at hA
      rcases hA with ⟨x, _, rfl⟩
      simp [Finset.card_erase_of_mem]
    · intro A hA C hC hne
      rw [Finset.mem_image] at hA hC
      rcases hA with ⟨x, _, rfl⟩
      rcases hC with ⟨y, _, rfl⟩
      have hxy : x ≠ y := fun h => hne (by subst h; rfl)
      have h_eq : Finset.univ.erase x ∩ Finset.univ.erase y = (Finset.univ.erase x).erase y := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true]
        tauto
      rw [h_eq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩),
        Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_fin]
      omega
