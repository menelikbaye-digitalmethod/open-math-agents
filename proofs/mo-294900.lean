import OMAStatements.S_mo_294900

namespace OMA.MO294900

open scoped Matrix Kronecker BigOperators

/-! ### Part 1: Basic matrix rank helpers -/

private lemma rank_submatrix_id_right {α β δ : Type*} [Fintype β] [Fintype δ]
    [DecidableEq β] [DecidableEq δ] (M : Matrix α δ ℂ) (g : β → δ) :
    (M.submatrix id g).rank ≤ M.rank := by
  classical
  apply Submodule.finrank_mono
  rintro _ ⟨v, rfl⟩
  refine ⟨fun d => ∑ b ∈ Finset.univ.filter (fun b => g b = d), v b, ?_⟩
  ext i
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
  trans ∑ d : δ, ∑ b : β, if g b = d then M i d * v b else 0
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_filter]
  · rw [Finset.sum_comm]
    simp

private lemma rank_submatrix_le {α β γ δ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (M : Matrix γ δ ℂ) (f : α → γ) (g : β → δ) :
    (M.submatrix f g).rank ≤ M.rank := by
  have h1 : (M.submatrix f g).rank = ((M.submatrix id g).transpose.submatrix id f).rank := by
    rw [← Matrix.rank_transpose]
    rfl
  rw [h1]
  calc ((M.submatrix id g).transpose.submatrix id f).rank
      ≤ (M.submatrix id g).transpose.rank := rank_submatrix_id_right _ f
    _ = (M.submatrix id g).rank := Matrix.rank_transpose _
    _ ≤ M.rank := rank_submatrix_id_right M g

private lemma rank_submatrix_equiv {α β γ δ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (M : Matrix γ δ ℂ) (f : α ≃ γ) (g : β ≃ δ) :
    (M.submatrix f g).rank = M.rank := by
  apply le_antisymm
  · exact rank_submatrix_le M f g
  · have h : M = (M.submatrix f g).submatrix f.symm g.symm := by
      ext i j; simp
    conv_lhs => rw [h]
    exact rank_submatrix_le _ f.symm g.symm

private lemma rank_mul_of_isUnit_det_left {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (P : Matrix α α ℂ) (hP : IsUnit P.det)
    (M : Matrix α β ℂ) : (P * M).rank = M.rank := by
  apply le_antisymm
  · exact Matrix.rank_mul_le_right P M
  · have h := Matrix.rank_mul_le_right P⁻¹ (P * M)
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul P hP, Matrix.one_mul] at h
    exact h

private lemma rank_mul_of_isUnit_det_right {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (M : Matrix α β ℂ) (Q : Matrix β β ℂ)
    (hQ : IsUnit Q.det) : (M * Q).rank = M.rank := by
  apply le_antisymm
  · exact Matrix.rank_mul_le_left M Q
  · have h := Matrix.rank_mul_le_left (M * Q) Q⁻¹
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv Q hQ, Matrix.mul_one] at h
    exact h

private lemma rank_add_le {α β : Type*} [Fintype β] [DecidableEq β]
    (A B : Matrix α β ℂ) : (A + B).rank ≤ A.rank + B.rank := by
  have hle : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    have hadd : (A + B).mulVecLin v = A.mulVecLin v + B.mulVecLin v := by
      ext i; simp [Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib]
    rw [hadd]
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  calc (A + B).rank
      ≤ Module.finrank ℂ ↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) :=
        Submodule.finrank_mono hle
    _ ≤ A.rank + B.rank := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq
          (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
        change _ ≤ Module.finrank ℂ ↥(LinearMap.range A.mulVecLin) +
          Module.finrank ℂ ↥(LinearMap.range B.mulVecLin)
        omega

private lemma rank_sum_le {ι α β : Type*} [Fintype β] [DecidableEq β]
    (s : Finset ι) (f : ι → Matrix α β ℂ) :
    (∑ i ∈ s, f i).rank ≤ ∑ i ∈ s, (f i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (rank_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma rank_fromBlocks_zero_lower {α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (A : Matrix α γ ℂ) (B : Matrix α δ ℂ) (D : Matrix β δ ℂ) :
    A.rank + D.rank ≤ (Matrix.fromBlocks A B 0 D).rank := by
  set M := Matrix.fromBlocks A B 0 D
  set R := LinearMap.range M.mulVecLin
  let proj : (α ⊕ β → ℂ) →ₗ[ℂ] (β → ℂ) :=
    { toFun := fun v b => v (Sum.inr b)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let φ : R →ₗ[ℂ] (β → ℂ) := proj.domRestrict R
  have hdim : Module.finrank ℂ (LinearMap.range φ) + Module.finrank ℂ (LinearMap.ker φ) =
      M.rank := by
    simpa [M, R, Matrix.rank] using LinearMap.finrank_range_add_finrank_ker φ
  have hD : D.rank ≤ Module.finrank ℂ (LinearMap.range φ) := by
    apply Submodule.finrank_mono
    rintro _ ⟨y, rfl⟩
    refine ⟨⟨M.mulVec (Sum.elim 0 y), ⟨Sum.elim 0 y, rfl⟩⟩, ?_⟩
    ext b
    simp [φ, proj, M, Matrix.fromBlocks_mulVec]
  have hA : A.rank ≤ Module.finrank ℂ (LinearMap.ker φ) := by
    let emb : (α → ℂ) →ₗ[ℂ] (α ⊕ β → ℂ) :=
      { toFun := fun u => Sum.elim u 0
        map_add' := fun u v => by ext x; cases x <;> simp
        map_smul' := fun c u => by ext x; cases x <;> simp }
    have hemb_inj : Function.Injective emb := by
      intro u v h
      ext a
      have := congr_fun h (Sum.inl a)
      simpa [emb] using this
    let f : LinearMap.range A.mulVecLin →ₗ[ℂ] LinearMap.ker φ :=
      { toFun := fun u =>
          ⟨⟨emb u.1, by
            rcases u.2 with ⟨x, hx⟩
            refine ⟨Sum.elim x 0, ?_⟩
            ext z
            cases z with
            | inl a => simp [M, Matrix.fromBlocks_mulVec, emb, ← hx]
            | inr b => simp [M, Matrix.fromBlocks_mulVec, emb]⟩, by
            ext b; simp [φ, proj, emb]⟩
        map_add' := fun u v => by ext z; cases z <;> simp [emb]
        map_smul' := fun c u => by ext z; cases z <;> simp [emb] }
    have hf_inj : Function.Injective f := by
      intro u v h
      apply Subtype.ext
      apply hemb_inj
      exact congrArg (fun w => w.1.1) h
    simpa [Matrix.rank] using LinearMap.finrank_le_finrank_of_injective hf_inj
  omega

private lemma rank_fromRows_le {α β γ : Type*} [Fintype γ] [DecidableEq γ]
    (A : Matrix α γ ℂ) (B : Matrix β γ ℂ) :
    (Matrix.fromRows A B).rank ≤ A.rank + B.rank := by
  have h1 : Matrix.fromRows A B = Matrix.fromRows A 0 + Matrix.fromRows 0 B := by
    ext x j; cases x <;> simp
  rw [h1]
  refine (rank_add_le _ _).trans (Nat.add_le_add ?_ ?_)
  · let emb : (α → ℂ) →ₗ[ℂ] (α ⊕ β → ℂ) :=
      { toFun := fun u => Sum.elim u 0
        map_add' := fun u v => by ext x; cases x <;> simp
        map_smul' := fun c u => by ext x; cases x <;> simp }
    have hcomp : (Matrix.fromRows A (0 : Matrix β γ ℂ)).mulVecLin = emb.comp A.mulVecLin := by
      refine LinearMap.ext fun v => funext fun x => ?_
      cases x <;> simp [emb, Matrix.mulVec, dotProduct]
    rw [Matrix.rank, Matrix.rank, hcomp, LinearMap.range_comp]
    exact Submodule.finrank_map_le emb _
  · let emb : (β → ℂ) →ₗ[ℂ] (α ⊕ β → ℂ) :=
      { toFun := fun u => Sum.elim 0 u
        map_add' := fun u v => by ext x; cases x <;> simp
        map_smul' := fun c u => by ext x; cases x <;> simp }
    have hcomp : (Matrix.fromRows (0 : Matrix α γ ℂ) B).mulVecLin = emb.comp B.mulVecLin := by
      refine LinearMap.ext fun v => funext fun x => ?_
      cases x <;> simp [emb, Matrix.mulVec, dotProduct]
    rw [Matrix.rank, Matrix.rank, hcomp, LinearMap.range_comp]
    exact Submodule.finrank_map_le emb _

private lemma isUnit_det_kronecker_one_right {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (P : Matrix α α ℂ) (hP : IsUnit P.det) :
    IsUnit (P ⊗ₖ (1 : Matrix β β ℂ)).det := by
  have hinv : (P ⊗ₖ (1 : Matrix β β ℂ)) * (P⁻¹ ⊗ₖ (1 : Matrix β β ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv P hP, Matrix.mul_one,
      Matrix.one_kronecker_one]
  exact isUnit_iff_exists_inv.mpr ⟨(P⁻¹ ⊗ₖ (1 : Matrix β β ℂ)).det, by
    rw [← Matrix.det_mul, hinv, Matrix.det_one]⟩

/-! ### Part 2: One-column canonical form over a complex vector space -/

private lemma exists_linear_map_of_linearIndependent {E : Type*} [AddCommGroup E] [Module ℂ E]
    {k : ℕ} {u : Fin k → E} (hu : LinearIndependent ℂ u) :
    ∃ π : E →ₗ[ℂ] (Fin k → ℂ), ∀ a : Fin k, π (u a) = Pi.single a 1 := by
  let S := Submodule.span ℂ (Set.range u)
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl S
  let p : E →ₗ[ℂ] S := S.linearProjOfIsCompl T hT
  let φ : S →ₗ[ℂ] (Fin k → ℂ) :=
    (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin k)).toLinearMap.comp hu.repr
  refine ⟨φ.comp p, fun a => ?_⟩
  have hmem : u a ∈ S := Submodule.subset_span ⟨a, rfl⟩
  have hp : p (u a) = ⟨u a, hmem⟩ := Submodule.linearProjOfIsCompl_apply_left hT ⟨u a, hmem⟩
  change φ (p (u a)) = Pi.single a 1
  rw [hp]
  have hr : hu.repr ⟨u a, hmem⟩ = Finsupp.single a 1 :=
    hu.repr_eq_single a ⟨u a, hmem⟩ rfl
  ext c
  simp [φ, hr, Finsupp.single_apply, Pi.single_apply, eq_comm]

private lemma one_column_canonical {E : Type} [AddCommGroup E] [Module ℂ E]
    {m n : ℕ} (A : Fin m → Fin n → E) (hA : ∃ i j, A i j ≠ 0) :
    ∃ (P : Matrix (Fin m) (Fin m) ℂ) (Q : Matrix (Fin n) (Fin n) ℂ) (k : ℕ)
      (hk1 : 1 ≤ k) (hkm : k ≤ m) (hn : 0 < n),
      IsUnit P.det ∧ IsUnit Q.det ∧
      let B : Fin m → Fin n → E := fun i j => ∑ i', ∑ j', P i i' • Q j' j • A i' j'
      LinearIndependent ℂ (fun a : Fin k => B ⟨a.1, by omega⟩ ⟨0, hn⟩) ∧
      (∀ i : Fin m, k ≤ i.1 → B i ⟨0, hn⟩ = 0) ∧
      (∀ i : Fin m, k ≤ i.1 → ∀ j : Fin n,
        B i j ∈ Submodule.span ℂ (Set.range (fun a : Fin k => B ⟨a.1, by omega⟩ ⟨0, hn⟩))) := by
  classical
  rcases hA with ⟨i₀, j₀, hij₀⟩
  have hm_pos : 0 < m := Fin.pos i₀
  have hn_pos : 0 < n := Fin.pos j₀
  let colVec : (Fin n → ℂ) → Fin m → E := fun v i => ∑ j, v j • A i j
  let colSpan : (Fin n → ℂ) → Submodule ℂ E := fun v => Submodule.span ℂ (Set.range (colVec v))
  have hfin_le : ∀ v : Fin n → ℂ, Module.finrank ℂ (colSpan v) ≤ m := by
    intro v
    have hfin := finrank_span_le_card (R := ℂ) (Set.range (colVec v))
    calc Module.finrank ℂ (colSpan v)
        ≤ (Set.range (colVec v)).toFinset.card := hfin
      _ ≤ Finset.univ.card := by
          rw [Set.toFinset_range]
          exact Finset.card_image_le
      _ = m := by simp
  let S_nat : Set ℕ := {d | ∃ v : Fin n → ℂ, v ≠ 0 ∧ Module.finrank ℂ (colSpan v) = d}
  have hS_ne : S_nat.Nonempty := by
    refine ⟨Module.finrank ℂ (colSpan (Pi.single j₀ 1)), Pi.single j₀ 1, ?_, rfl⟩
    intro h
    have := congr_fun h j₀
    simp at this
  have hS_bdd : BddAbove S_nat := ⟨m, fun d ⟨v, _, hv⟩ => hv ▸ hfin_le v⟩
  let k := sSup S_nat
  have hk_mem : ∃ v : Fin n → ℂ, v ≠ 0 ∧ Module.finrank ℂ (colSpan v) = k :=
    Nat.sSup_mem hS_ne hS_bdd
  rcases hk_mem with ⟨v, hv_ne, hvk⟩
  have hkm : k ≤ m := hvk ▸ hfin_le v
  have hk_max : ∀ w : Fin n → ℂ, w ≠ 0 → Module.finrank ℂ (colSpan w) ≤ k := by
    intro w hw
    exact le_csSup hS_bdd ⟨w, hw, rfl⟩
  have hk1 : 1 ≤ k := by
    have h1 : 1 ≤ Module.finrank ℂ (colSpan (Pi.single j₀ 1)) := by
      have hne : colSpan (Pi.single j₀ 1) ≠ ⊥ := by
        intro hbot
        have hmem : colVec (Pi.single j₀ 1) i₀ ∈ colSpan (Pi.single j₀ 1) :=
          Submodule.subset_span ⟨i₀, rfl⟩
        rw [hbot, Submodule.mem_bot] at hmem
        simp [colVec, Pi.single_apply] at hmem
        exact hij₀ hmem
      haveI : Nontrivial (colSpan (Pi.single j₀ 1)) :=
        Submodule.nontrivial_iff_ne_bot.mpr hne
      haveI : FiniteDimensional ℂ (colSpan (Pi.single j₀ 1)) :=
        FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
      exact Module.finrank_pos
    have hv0_ne : (Pi.single j₀ (1 : ℂ) : Fin n → ℂ) ≠ 0 := by
      intro h; have := congr_fun h j₀; simp at this
    exact h1.trans (hk_max _ hv0_ne)
  -- Step 1: Build invertible Q with column 0 equal to v
  have hv_ex : ∃ r₀ : Fin n, v r₀ ≠ 0 := by
    by_contra h
    push_neg at h
    exact hv_ne (funext h)
  rcases hv_ex with ⟨r₀, hr₀⟩
  let sw : Equiv.Perm (Fin n) := Equiv.swap ⟨0, hn_pos⟩ r₀
  let Q : Matrix (Fin n) (Fin n) ℂ := fun r c =>
    if c = ⟨0, hn_pos⟩ then v r else if r = sw c then 1 else 0
  have hQ_unit : IsUnit Q.det := by
    let Q_sw : Matrix (Fin n) (Fin n) ℂ := Q.submatrix sw id
    have htri : Q_sw.transpose.BlockTriangular id := by
      intro c r hcr
      simp only [id_eq] at hcr
      have hc0 : c ≠ ⟨0, hn_pos⟩ := by
        intro hc; rw [hc] at hcr; exact absurd hcr (Nat.not_lt_zero r.1)
      have hne : sw r ≠ sw c := fun h => (ne_of_lt hcr) (sw.injective h)
      change Q (sw r) c = 0
      simp [Q, hc0, hne]
    have hdet_sw : Q_sw.det = v r₀ := by
      rw [← Matrix.det_transpose, Matrix.det_of_upperTriangular htri]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ⟨0, hn_pos⟩)]
      have h0 : Q_sw.transpose ⟨0, hn_pos⟩ ⟨0, hn_pos⟩ = v r₀ := by
        change Q (sw ⟨0, hn_pos⟩) ⟨0, hn_pos⟩ = v r₀
        simp [Q, sw]
      have hrest : ∏ c ∈ Finset.univ.erase ⟨0, hn_pos⟩, Q_sw.transpose c c = 1 := by
        apply Finset.prod_eq_one
        intro c hc
        have hc0 : c ≠ ⟨0, hn_pos⟩ := Finset.ne_of_mem_erase hc
        change Q (sw c) c = 1
        simp [Q, hc0]
      rw [h0, hrest, mul_one]
    have hdet : Q_sw.det = Equiv.Perm.sign sw * Q.det := Matrix.det_permute sw Q
    rw [hdet_sw] at hdet
    have hQdet_ne : Q.det ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hdet
      exact hr₀ hdet
    exact isUnit_iff_ne_zero.mpr hQdet_ne
  have hQ_col0 : ∀ r : Fin n, Q r ⟨0, hn_pos⟩ = v r := by
    intro r; simp [Q]
  -- Step 2: Build invertible P row-reducing colVec v
  haveI : FiniteDimensional ℂ (colSpan v) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  obtain ⟨t_sub, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent ℂ (Set.range (colVec v))
  have ht_fin : t_sub.Finite := (Set.finite_range (colVec v)).subset ht_sub
  letI : Fintype t_sub := ht_fin.fintype
  have hcard_t : Fintype.card t_sub = k := by
    have ht_span' : Submodule.span ℂ (Set.range (Subtype.val : t_sub → E)) = colSpan v := by
      simpa [Subtype.range_coe] using ht_span
    let bS : Module.Basis t_sub ℂ (colSpan v) :=
      (Module.Basis.span ht_li).map (LinearEquiv.ofEq _ _ ht_span')
    rw [← hvk, Module.finrank_eq_card_basis bS]
  let e_t : Fin k ≃ t_sub := (Fintype.equivFinOfCardEq hcard_t).symm
  have hchoose : ∀ a : Fin k, ∃ i : Fin m, colVec v i = (e_t a).1 := by
    intro a; exact ht_sub (e_t a).2
  choose ι hι using hchoose
  have hι_inj : Function.Injective ι := by
    intro a b hab
    apply e_t.injective
    apply Subtype.ext
    rw [← hι a, ← hι b, hab]
  let S_img : Finset (Fin m) := Finset.univ.image ι
  have hcard_img : S_img.card = k := by
    rw [Finset.card_image_of_injective _ hι_inj, Finset.card_fin]
  have hcard_compl : S_imgᶜ.card = m - k := by
    rw [Finset.card_compl, hcard_img, Fintype.card_fin]
  let e_compl : Fin (m - k) ≃ {i : Fin m // i ∈ S_imgᶜ} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hcard_compl)).symm
  let σ_fun : Fin m → Fin m := fun i =>
    if h : i.1 < k then ι ⟨i.1, h⟩ else (e_compl ⟨i.1 - k, by omega⟩).1
  have hσ_inj : Function.Injective σ_fun := by
    intro i j hij
    by_cases hi : i.1 < k <;> by_cases hj : j.1 < k
    · simp only [σ_fun, hi, hj, dite_true] at hij
      have hval : (⟨i.1, hi⟩ : Fin k).1 = (⟨j.1, hj⟩ : Fin k).1 := congrArg Fin.val (hι_inj hij)
      exact Fin.ext hval
    · simp only [σ_fun, hi, hj, dite_true, dite_false] at hij
      have h1 : ι ⟨i.1, hi⟩ ∈ S_img := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have h2 : (e_compl ⟨j.1 - k, by omega⟩).1 ∈ S_imgᶜ := (e_compl _).2
      rw [← hij] at h2
      exact absurd h1 (Finset.mem_compl.mp h2)
    · simp only [σ_fun, hi, hj, dite_true, dite_false] at hij
      have h1 : ι ⟨j.1, hj⟩ ∈ S_img := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have h2 : (e_compl ⟨i.1 - k, by omega⟩).1 ∈ S_imgᶜ := (e_compl _).2
      rw [hij] at h2
      exact absurd h1 (Finset.mem_compl.mp h2)
    · simp only [σ_fun, hi, hj, dite_false] at hij
      have hval : i.1 - k = j.1 - k := congrArg Fin.val (e_compl.injective (Subtype.ext hij))
      exact Fin.ext (by omega)
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective σ_fun (Finite.injective_iff_bijective.mp hσ_inj)
  have hσ_lt : ∀ a : Fin k, σ ⟨a.1, by omega⟩ = ι a := by
    intro a; simp [σ, σ_fun, a.2]
  have hu_basis_span : Submodule.span ℂ (Set.range (fun a : Fin k => colVec v (ι a))) =
      colSpan v := by
    dsimp only [colSpan]
    rw [← ht_span]
    congr 1
    ext x
    constructor
    · rintro ⟨a, rfl⟩; dsimp only; rw [hι a]; exact (e_t a).2
    · intro hx; refine ⟨e_t.symm ⟨x, hx⟩, ?_⟩; dsimp only; rw [hι]; simp
  have hu_li : LinearIndependent ℂ (fun a : Fin k => colVec v (ι a)) := by
    have hfun : (fun a : Fin k => colVec v (ι a)) = (fun x : t_sub => x.1) ∘ e_t := by
      ext a; exact hι a
    rw [hfun]
    exact ht_li.comp e_t e_t.injective
  have hcoeff : ∀ i : Fin m, ∃ c : Fin k → ℂ,
      colVec v (σ i) = ∑ a : Fin k, c a • colVec v (ι a) := by
    intro i
    have hmem : colVec v (σ i) ∈ Submodule.span ℂ (Set.range (fun a : Fin k => colVec v (ι a))) := by
      rw [hu_basis_span]; exact Submodule.subset_span ⟨σ i, rfl⟩
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    rcases hmem with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [← hc, Finsupp.sum_fintype]
    intro a; simp
  choose coeff hcoeff using hcoeff
  let L : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i r =>
    if i = r then 1
    else if h1 : k ≤ i.1 then
      if h2 : r.1 < k then -coeff i ⟨r.1, h2⟩ else 0
    else 0
  have hL_tri : L.transpose.BlockTriangular id := by
    intro r i hri
    simp only [id_eq] at hri
    have hne : i ≠ r := ne_of_lt hri
    by_cases h1 : k ≤ i.1
    · have h2 : ¬ r.1 < k := by omega
      simp [L, Matrix.transpose_apply, hne, h1, h2]
    · simp [L, Matrix.transpose_apply, hne, h1]
  have hL_det : L.det = 1 := by
    rw [← Matrix.det_transpose, Matrix.det_of_upperTriangular hL_tri]
    apply Finset.prod_eq_one
    intro i _
    simp [L, Matrix.transpose_apply]
  let P_perm : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i r => if σ i = r then 1 else 0
  have hP_perm_unit : IsUnit P_perm.det := by
    have h1 : P_perm = (1 : Matrix (Fin m) (Fin m) ℂ).submatrix σ id := by
      ext i r; simp [P_perm, Matrix.one_apply]
    rw [h1, Matrix.det_permute, Matrix.det_one, mul_one]
    exact (Equiv.Perm.sign σ : ℤˣ).isUnit.map (Int.castRingHom ℂ)
  let P : Matrix (Fin m) (Fin m) ℂ := L * P_perm
  have hP_unit : IsUnit P.det := by
    rw [Matrix.det_mul, hL_det, one_mul]
    exact hP_perm_unit
  let B : Fin m → Fin n → E := fun i j => ∑ i', ∑ j', P i i' • Q j' j • A i' j'
  have hB_col0 : ∀ i : Fin m, B i ⟨0, hn_pos⟩ = ∑ r : Fin m, L i r • colVec v (σ r) := by
    intro i
    have h1 : B i ⟨0, hn_pos⟩ = ∑ i', P i i' • colVec v i' := by
      simp only [B, colVec, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
      rw [hQ_col0 j']
    rw [h1]
    have hP_apply : ∀ i', P i i' = L i (σ.symm i') := by
      intro i'
      simp only [P, Matrix.mul_apply, P_perm, Matrix.of_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single (σ.symm i')]
      · simp
      · intro r _ hr
        have : σ r ≠ i' := fun h => hr (by rw [← h]; simp)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hP_apply]
    exact (Fintype.sum_equiv σ (fun r => L i r • colVec v (σ r))
      (fun i' => L i (σ.symm i') • colVec v i') (fun r => by simp)).symm
  have hB_top : ∀ a : Fin k, B ⟨a.1, by omega⟩ ⟨0, hn_pos⟩ = colVec v (ι a) := by
    intro a
    rw [hB_col0]
    rw [Finset.sum_eq_single ⟨a.1, by omega⟩]
    · simp [L, hσ_lt a]
    · intro r _ hr
      have hnot : ¬ k ≤ (⟨a.1, by omega⟩ : Fin m).1 := by simp [a.2]
      simp [L, hr.symm, hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hB_li : LinearIndependent ℂ (fun a : Fin k => B ⟨a.1, by omega⟩ ⟨0, hn_pos⟩) := by
    simp_rw [hB_top]
    exact hu_li
  have hB_zero : ∀ i : Fin m, k ≤ i.1 → B i ⟨0, hn_pos⟩ = 0 := by
    intro i hi
    rw [hB_col0]
    have hsplit : ∑ r : Fin m, L i r • colVec v (σ r) =
        colVec v (σ i) + ∑ a : Fin k, (-coeff i a) • colVec v (ι a) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have h1 : L i i • colVec v (σ i) = colVec v (σ i) := by simp [L]
      rw [h1]
      congr 1
      let imgK : Finset (Fin m) := Finset.univ.image (fun a : Fin k => (⟨a.1, by omega⟩ : Fin m))
      have hsub_img : imgK ⊆ Finset.univ.erase i := by
        intro r hr
        rw [Finset.mem_image] at hr
        rcases hr with ⟨a, _, rfl⟩
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        intro heq
        have : a.1 = i.1 := congrArg Fin.val heq
        omega
      rw [← Finset.sum_subset hsub_img]
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun a _ => ?_
          have hne : i ≠ ⟨a.1, by omega⟩ := by
            intro heq; have := congrArg Fin.val heq; dsimp at this; omega
          simp [L, hne, hi, a.2, hσ_lt a]
        · intro a₁ _ a₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro r hr hnot
        have hne : i ≠ r := (Finset.ne_of_mem_erase hr).symm
        have hrk : ¬ r.1 < k := by
          intro hlt
          apply hnot
          rw [Finset.mem_image]
          exact ⟨⟨r.1, hlt⟩, Finset.mem_univ _, rfl⟩
        simp [L, hne, hi, hrk]
    rw [hsplit, hcoeff i]
    simp [Finset.sum_neg_distrib]
  -- Step 3: Prove every B i j (i ≥ k) is in span {B 0 0, ..., B (k-1) 0}
  have hB_span : ∀ i : Fin m, k ≤ i.1 → ∀ j : Fin n,
      B i j ∈ Submodule.span ℂ (Set.range (fun a : Fin k => B ⟨a.1, by omega⟩ ⟨0, hn_pos⟩)) := by
    intro i₁ hi₁ j
    by_contra hnot
    have hj_ne : j ≠ ⟨0, hn_pos⟩ := by
      intro hj0
      rw [hj0, hB_zero i₁ hi₁] at hnot
      exact hnot (Submodule.zero_mem _)
    let u_ext : Fin (k + 1) → E :=
      Fin.snoc (fun a : Fin k => B ⟨a.1, by omega⟩ ⟨0, hn_pos⟩) (B i₁ j)
    have hu_ext_li : LinearIndependent ℂ u_ext := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_castSucc] at hc
      simp only [u_ext, Fin.snoc_castSucc, Fin.snoc_last] at hc
      have hc_last : c (Fin.last k) = 0 := by
        by_contra hcl
        have hmem : B i₁ j ∈
            Submodule.span ℂ (Set.range (fun a : Fin k => B ⟨a.1, by omega⟩ ⟨0, hn_pos⟩)) := by
          have heq : B i₁ j = ∑ a : Fin k, (-(c (Fin.last k))⁻¹ * c a.castSucc) •
              B ⟨a.1, by omega⟩ ⟨0, hn_pos⟩ := by
            have h1 : c (Fin.last k) • B i₁ j =
                -(∑ a : Fin k, c a.castSucc • B ⟨a.1, by omega⟩ ⟨0, hn_pos⟩) :=
              eq_neg_of_add_eq_zero_right hc
            calc B i₁ j = (c (Fin.last k))⁻¹ • (c (Fin.last k) • B i₁ j) := by
                  rw [inv_smul_smul₀ hcl]
              _ = (c (Fin.last k))⁻¹ • (-(∑ a : Fin k, c a.castSucc • B ⟨a.1, by omega⟩ ⟨0, hn_pos⟩)) := by
                  rw [h1]
              _ = ∑ a : Fin k, (-(c (Fin.last k))⁻¹ * c a.castSucc) • B ⟨a.1, by omega⟩ ⟨0, hn_pos⟩ := by
                  rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [smul_smul, ← neg_smul, neg_mul]
          rw [heq]
          exact Submodule.sum_mem _ fun a _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
        exact hnot hmem
      rw [hc_last, zero_smul, add_zero] at hc
      have hc_init := Fintype.linearIndependent_iff.mp hB_li (fun a => c a.castSucc) hc
      intro a
      cases a using Fin.lastCases with
      | last => exact hc_last
      | cast a' => exact hc_init a'
    obtain ⟨π, hπ⟩ := exists_linear_map_of_linearIndependent hu_ext_li
    let M_poly : Matrix (Fin (k + 1)) (Fin (k + 1)) (Polynomial ℂ) := Matrix.of fun a c =>
      if ha : a.1 < k then
        Polynomial.C (π (B ⟨a.1, by omega⟩ ⟨0, hn_pos⟩) c) +
          Polynomial.X * Polynomial.C (π (B ⟨a.1, by omega⟩ j) c)
      else
        Polynomial.C (π (B i₁ j) c)
    let p : Polynomial ℂ := M_poly.det
    have hp0 : p.eval 0 = 1 := by
      have hmap : p.eval 0 = (M_poly.map (Polynomial.evalRingHom 0)).det := by
        change (Polynomial.evalRingHom (0 : ℂ)) M_poly.det = _
        exact RingHom.map_det (Polynomial.evalRingHom (0 : ℂ)) M_poly
      rw [hmap]
      have heq1 : M_poly.map (Polynomial.evalRingHom 0) = 1 := by
        ext a c
        simp only [Matrix.map_apply, Polynomial.coe_evalRingHom, M_poly, Matrix.of_apply,
          Matrix.one_apply]
        cases a using Fin.lastCases with
        | last =>
          have hnot : ¬ (Fin.last k).1 < k := by simp
          simp only [hnot, dite_false, Polynomial.eval_C]
          have h1 : B i₁ j = u_ext (Fin.last k) := by simp [u_ext]
          rw [h1, hπ (Fin.last k), Pi.single_apply]
          by_cases hac : Fin.last k = c
          · subst hac; simp
          · simp [hac, Ne.symm hac]
        | cast a' =>
          have ha : (a'.castSucc).1 < k := a'.2
          simp only [ha, dite_true, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
            Polynomial.eval_X, zero_mul, add_zero]
          have h1 : B ⟨(a'.castSucc).1, by omega⟩ ⟨0, hn_pos⟩ = u_ext a'.castSucc := by
            simp [u_ext]
          rw [h1, hπ a'.castSucc, Pi.single_apply]
          by_cases hac : a'.castSucc = c
          · subst hac; simp
          · simp [hac, Ne.symm hac]
      rw [heq1, Matrix.det_one]
    have hXp_ne : Polynomial.X * p ≠ 0 := by
      intro h0
      have hp_ne : p ≠ 0 := by
        intro hp0'; rw [hp0', Polynomial.eval_zero] at hp0; exact zero_ne_one hp0
      exact mul_ne_zero Polynomial.X_ne_zero hp_ne h0
    obtain ⟨t, ht⟩ : ∃ t : ℂ, (Polynomial.X * p).eval t ≠ 0 := by
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (Polynomial.X * p).roots.toFinset
      refine ⟨t, fun hev => ht ?_⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hXp_ne, Polynomial.IsRoot.def]
      exact hev
    rw [Polynomial.eval_mul, Polynomial.eval_X] at ht
    have ht_ne : t ≠ 0 := left_ne_zero_of_mul ht
    have hpt_ne : p.eval t ≠ 0 := right_ne_zero_of_mul ht
    -- Evaluate at w_B = e_0 + t • e_j, w = Q *ᵥ w_B
    let w_B : Fin n → ℂ := Pi.single ⟨0, hn_pos⟩ 1 + t • Pi.single j 1
    let w : Fin n → ℂ := Q.mulVec w_B
    have hw_ne : w ≠ 0 := by
      intro hw0
      have hwB0 : w_B = 0 := by
        have h1 : Q⁻¹.mulVec (Q.mulVec w_B) = 0 := by
          change Q⁻¹.mulVec w = 0
          rw [hw0]; simp
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q hQ_unit, Matrix.one_mulVec] at h1
        exact h1
      have h0 := congr_fun hwB0 ⟨0, hn_pos⟩
      simp [w_B, Pi.single_apply, hj_ne.symm] at h0
    let r_idx : Fin (k + 1) → Fin m := Fin.snoc (fun a : Fin k => ⟨a.1, by omega⟩) i₁
    let colVec_B : Fin m → E := fun i => ∑ j', w_B j' • B i j'
    have hcol_B_in : ∀ i : Fin m, colVec_B i ∈ colSpan w := by
      intro i
      have heq : colVec_B i = ∑ i', P i i' • colVec w i' := by
        simp only [colVec_B, B, colVec, w, Matrix.mulVec, dotProduct]
        simp_rw [Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j'' _ => ?_
        rw [Finset.sum_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [smul_smul, smul_smul, smul_smul]
        congr 1; ring
      rw [heq]
      exact Submodule.sum_mem _ fun i' _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i', rfl⟩)
    -- Show the k+1 vectors colVec_B (r_idx a) are linearly independent
    have hli_new : LinearIndependent ℂ (fun a : Fin (k + 1) => colVec_B (r_idx a)) := by
      apply LinearIndependent.of_comp π
      let M_t : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
        Matrix.of fun a c => π (colVec_B (r_idx a)) c
      have hMt_det : M_t.det ≠ 0 := by
        let D_mat : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
          Matrix.diagonal (Fin.snoc (fun _ : Fin k => (1 : ℂ)) t)
        have hMt_eq : M_t = D_mat * M_poly.map (Polynomial.evalRingHom t) := by
          ext a c
          have hcol_eval : ∀ i : Fin m, colVec_B i = B i ⟨0, hn_pos⟩ + t • B i j := by
            intro i
            simp only [colVec_B, w_B, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul,
              Finset.sum_add_distrib]
            congr 1
            · rw [Finset.sum_eq_single ⟨0, hn_pos⟩]
              · simp
              · intro j' _ hj'; simp [Pi.single_eq_of_ne hj']
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [Finset.sum_eq_single j]
              · simp
              · intro j' _ hj'; simp [Pi.single_eq_of_ne hj']
              · intro h; exact absurd (Finset.mem_univ _) h
          simp only [M_t, Matrix.of_apply, D_mat, Matrix.diagonal_mul, Matrix.map_apply,
            Polynomial.coe_evalRingHom, M_poly, hcol_eval]
          cases a using Fin.lastCases with
          | last =>
            have hnot_lt : ¬ (Fin.last k).1 < k := by simp
            simp [r_idx, hnot_lt, hB_zero i₁ hi₁]
          | cast a' =>
            have hlt : (a'.castSucc).1 < k := a'.2
            simp [r_idx, hlt, Fin.val_castSucc]
            ring
        rw [hMt_eq, Matrix.det_mul, Matrix.det_diagonal]
        have hprod : ∏ a : Fin (k + 1), Fin.snoc (fun _ : Fin k => (1 : ℂ)) t a = t := by
          rw [Fin.prod_univ_castSucc]
          simp
        rw [hprod]
        have hdet_eval : (M_poly.map (Polynomial.evalRingHom t)).det = p.eval t := by
          change (M_poly.map (Polynomial.evalRingHom t)).det = (Polynomial.evalRingHom t) M_poly.det
          exact (RingHom.map_det (Polynomial.evalRingHom t) M_poly).symm
        rw [hdet_eval]
        exact mul_ne_zero ht_ne hpt_ne
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hmul : M_t.transpose.mulVec c = 0 := by
        ext j'
        have hj' := congr_fun hc j'
        simpa [M_t, Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply] using hj'
      have hunit : IsUnit M_t.transpose.det := by
        rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hMt_det
      have hc0 : c = 0 := by
        have h1 : M_t.transpose⁻¹.mulVec (M_t.transpose.mulVec c) = 0 := by rw [hmul]; simp
        rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec] at h1
      intro a; exact congr_fun hc0 a
    haveI : FiniteDimensional ℂ (colSpan w) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    have hle_finrank : k + 1 ≤ Module.finrank ℂ (colSpan w) := by
      let u_sub : Fin (k + 1) → colSpan w := fun a => ⟨colVec_B (r_idx a), hcol_B_in (r_idx a)⟩
      have hu_sub_li : LinearIndependent ℂ u_sub :=
        LinearIndependent.of_comp (colSpan w).subtype hli_new
      simpa using hu_sub_li.fintype_card_le_finrank
    have hmax := hk_max w hw_ne
    omega
  exact ⟨P, Q, k, hk1, hkm, hn_pos, hP_unit, hQ_unit, hB_li, hB_zero, hB_span⟩

/-! ### Part 3: Grid canonical form (Theorem 8) by induction on n -/

private lemma grid_canonical (n : ℕ) :
    ∀ {E : Type} [AddCommGroup E] [Module ℂ E] (m : ℕ) (A : Fin m → Fin n → E),
    ∃ (P : Matrix (Fin m) (Fin m) ℂ) (Q : Matrix (Fin n) (Fin n) ℂ)
      (p : ℕ) (hp : p ≤ n) (k : Fin p → ℕ)
      (hk_bounds : ∀ s : Fin p, 1 ≤ k s ∧ k s ≤ m),
      IsUnit P.det ∧ IsUnit Q.det ∧
      (∀ s t : Fin p, s ≤ t → k t ≤ k s) ∧
      let B : Fin m → Fin n → E := fun i j => ∑ i', ∑ j', P i i' • Q j' j • A i' j'
      let V : ℕ → Submodule ℂ E := fun s =>
        Submodule.span ℂ
          {e | ∃ (t : Fin p) (_ : t.1 < s) (i : Fin m) (_ : i.1 < k t), e = B i ⟨t.1, by omega⟩}
      LinearIndependent ℂ (fun x : Σ s : Fin p, Fin (k s) =>
        B ⟨x.2.1, by have := (hk_bounds x.1).2; omega⟩ ⟨x.1.1, by omega⟩) ∧
      (∀ i j, B i j ∈ V p) ∧
      (∀ (s : Fin p) (i : Fin m), k s ≤ i.1 → B i ⟨s.1, by omega⟩ ∈ V s.1) ∧
      (∀ (s : Fin p) (i : Fin m), k s ≤ i.1 → ∀ (j : Fin n), s.1 < j.1 → B i j ∈ V (s.1 + 1)) := by
  induction n with
  | zero =>
    intro E _ _ m A
    refine ⟨1, 1, 0, le_rfl, Fin.elim0, fun s => s.elim0, by simp, by simp, fun s => s.elim0,
      ?_, fun _ j => j.elim0, fun s => s.elim0, fun s => s.elim0⟩
    rw [Fintype.linearIndependent_iff]
    intro _ _ x; exact x.1.elim0
  | succ n ih =>
    intro E _ _ m A
    by_cases hA : ∃ i j, A i j ≠ 0
    · obtain ⟨P₁, Q₁, k₁, hk1, hk1m, hn_pos, hP₁, hQ₁, hB₁_li, hB₁_zero, hB₁_span⟩ :=
        one_column_canonical A hA
      let B₁ : Fin m → Fin (n + 1) → E := fun i j => ∑ i', ∑ j', P₁ i i' • Q₁ j' j • A i' j'
      let V₁ : Submodule ℂ E :=
        Submodule.span ℂ (Set.range (fun a : Fin k₁ => B₁ ⟨a.1, by omega⟩ 0))
      -- Pass to quotient E ⧸ V₁ on top k₁ rows and last n columns
      let A_sub : Fin k₁ → Fin n → (E ⧸ V₁) :=
        fun a j => Submodule.Quotient.mk (B₁ ⟨a.1, by omega⟩ j.succ)
      obtain ⟨P₂, Q₂, p', hp', k', hk'_bounds, hP₂, hQ₂, hk'_anti, hB'_li, hB'_all, hB'_col, hB'_right⟩ :=
        ih k₁ A_sub
      -- Extend P₂ to Fin m and Q₂ to Fin (n + 1)
      let P₂_ext : Matrix (Fin m) (Fin m) ℂ := fun i r =>
        if hi : i.1 < k₁ then
          if hr : r.1 < k₁ then P₂ ⟨i.1, hi⟩ ⟨r.1, hr⟩ else 0
        else
          if i = r then 1 else 0
      let Q₂_ext : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun r c =>
        if hr : r.1 = 0 then
          if c.1 = 0 then 1 else 0
        else
          if hc : c.1 = 0 then 0 else Q₂ ⟨r.1 - 1, by omega⟩ ⟨c.1 - 1, by omega⟩
      have hP₂_ext_unit : IsUnit P₂_ext.det := by
        let e : Fin k₁ ⊕ Fin (m - k₁) ≃ Fin m :=
          { toFun := fun x => match x with
              | Sum.inl a => ⟨a.1, by omega⟩
              | Sum.inr b => ⟨k₁ + b.1, by omega⟩
            invFun := fun i => if h : i.1 < k₁ then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - k₁, by omega⟩
            left_inv := fun x => by cases x with | inl a => simp [a.2] | inr b => simp
            right_inv := fun i => by
              by_cases h : i.1 < k₁
              · simp [h]
              · simp only [h, dite_false]; ext; dsimp; omega }
        have hsub : P₂_ext.submatrix e e = Matrix.fromBlocks P₂ 0 0 1 := by
          ext x y
          change P₂_ext (e x) (e y) = _
          cases x with
          | inl a =>
            cases y with
            | inl b => simp [P₂_ext, e, a.2, b.2]
            | inr b =>
              have hb : ¬ (k₁ + b.1) < k₁ := by omega
              simp [P₂_ext, e, a.2, hb]
          | inr a =>
            cases y with
            | inl b =>
              have ha : ¬ (k₁ + a.1) < k₁ := by omega
              have hne : (⟨k₁ + a.1, by omega⟩ : Fin m) ≠ ⟨b.1, by omega⟩ := by
                intro h; have := congrArg Fin.val h; dsimp at this; omega
              simp [P₂_ext, e, ha, hne]
            | inr b =>
              have ha : ¬ (k₁ + a.1) < k₁ := by omega
              simp only [P₂_ext, e, Equiv.coe_fn_mk,
                ha, dite_false, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Fin.ext_iff]
              simp
        rw [← Matrix.det_reindex_self e.symm P₂_ext]
        have hre : Matrix.reindex e.symm e.symm P₂_ext = P₂_ext.submatrix e e := rfl
        rw [hre, hsub, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
        exact hP₂
      have hQ₂_ext_unit : IsUnit Q₂_ext.det := by
        let e : Fin 1 ⊕ Fin n ≃ Fin (n + 1) :=
          { toFun := fun x => match x with
              | Sum.inl _ => 0
              | Sum.inr b => b.succ
            invFun := fun i => if h : i.1 = 0 then Sum.inl 0 else Sum.inr ⟨i.1 - 1, by omega⟩
            left_inv := fun x => by
              cases x with
              | inl a => simp [Fin.eq_zero a]
              | inr b => simp
            right_inv := fun i => by
              by_cases h : i.1 = 0
              · simp [h, Fin.ext_iff]
              · simp only [h, dite_false]; ext; dsimp; omega }
        have hsub : Q₂_ext.submatrix e e = Matrix.fromBlocks 1 0 0 Q₂ := by
          ext x y
          change Q₂_ext (e x) (e y) = _
          cases x with
          | inl a =>
            cases y with
            | inl b => simp [Q₂_ext, e, Fin.eq_zero a, Fin.eq_zero b]
            | inr b => simp [Q₂_ext, e]
          | inr a =>
            cases y with
            | inl b => simp [Q₂_ext, e]
            | inr b => simp [Q₂_ext, e]
        rw [← Matrix.det_reindex_self e.symm Q₂_ext]
        have hre : Matrix.reindex e.symm e.symm Q₂_ext = Q₂_ext.submatrix e e := rfl
        rw [hre, hsub, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
        exact hQ₂
      let P : Matrix (Fin m) (Fin m) ℂ := P₂_ext * P₁
      let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Q₁ * Q₂_ext
      have hP_unit : IsUnit P.det := by rw [Matrix.det_mul]; exact hP₂_ext_unit.mul hP₁
      have hQ_unit : IsUnit Q.det := by rw [Matrix.det_mul]; exact hQ₁.mul hQ₂_ext_unit
      let p : ℕ := p' + 1
      have hp : p ≤ n + 1 := Nat.succ_le_succ hp'
      let k : Fin p → ℕ := Fin.cons k₁ k'
      have hk_bounds : ∀ s : Fin p, 1 ≤ k s ∧ k s ≤ m := by
        intro s
        cases s using Fin.cases with
        | zero => exact ⟨hk1, hk1m⟩
        | succ s' => exact ⟨(hk'_bounds s').1, (hk'_bounds s').2.trans hk1m⟩
      have hk_anti : ∀ s t : Fin p, s ≤ t → k t ≤ k s := by
        intro s t hst
        cases s using Fin.cases with
        | zero =>
          cases t using Fin.cases with
          | zero => exact le_rfl
          | succ t' => exact (hk'_bounds t').2
        | succ s' =>
          cases t using Fin.cases with
          | zero => exact absurd hst (by simp)
          | succ t' => exact hk'_anti s' t' (Fin.succ_le_succ_iff.mp hst)
      let B : Fin m → Fin (n + 1) → E := fun i j => ∑ i', ∑ j', P i i' • Q j' j • A i' j'
      have hB_eq : ∀ i j, B i j = ∑ i', ∑ j', P₂_ext i i' • Q₂_ext j' j • B₁ i' j' := by
        intro i j
        have hLHS : B i j = ∑ i', ∑ j', ∑ r, ∑ c,
            (P₂_ext i r * P₁ r i' * (Q₁ j' c * Q₂_ext c j)) • A i' j' := by
          simp only [B, P, Q, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_smul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [smul_smul]
        have hRHS : (∑ r, ∑ c, P₂_ext i r • Q₂_ext c j • B₁ r c) =
            ∑ r, ∑ c, ∑ i', ∑ j',
              (P₂_ext i r * P₁ r i' * (Q₁ j' c * Q₂_ext c j)) • A i' j' := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
          simp only [B₁, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
          simp only [smul_smul]; congr 1; ring
        rw [hLHS, hRHS]
        calc (∑ i', ∑ j', ∑ r, ∑ c, (P₂_ext i r * P₁ r i' * (Q₁ j' c * Q₂_ext c j)) • A i' j')
            = ∑ i', ∑ r, ∑ j', ∑ c, (P₂_ext i r * P₁ r i' * (Q₁ j' c * Q₂_ext c j)) • A i' j' := by
              refine Finset.sum_congr rfl fun i' _ => Finset.sum_comm
          _ = ∑ r, ∑ i', ∑ j', ∑ c, (P₂_ext i r * P₁ r i' * (Q₁ j' c * Q₂_ext c j)) • A i' j' :=
              Finset.sum_comm
          _ = ∑ r, ∑ i', ∑ c, ∑ j', (P₂_ext i r * P₁ r i' * (Q₁ j' c * Q₂_ext c j)) • A i' j' := by
              refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i' _ => Finset.sum_comm
          _ = ∑ r, ∑ c, ∑ i', ∑ j', (P₂_ext i r * P₁ r i' * (Q₁ j' c * Q₂_ext c j)) • A i' j' := by
              refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
      -- Compute B on column 0, rows ≥ k₁, and top-right submatrix
      have hB_col0_top : ∀ a : Fin k₁,
          B ⟨a.1, by omega⟩ 0 = ∑ r : Fin k₁, P₂ a r • B₁ ⟨r.1, by omega⟩ 0 := by
        intro a
        rw [hB_eq]
        have hcol : ∀ i', ∑ j', P₂_ext ⟨a.1, by omega⟩ i' • Q₂_ext j' 0 • B₁ i' j' =
            P₂_ext ⟨a.1, by omega⟩ i' • B₁ i' 0 := by
          intro i'
          rw [Finset.sum_eq_single 0]
          · simp [Q₂_ext]
          · intro j' _ hj'
            have hq0 : Q₂_ext j' 0 = 0 := by
              have : j'.1 ≠ 0 := fun h => hj' (Fin.ext h)
              simp [Q₂_ext, hj', this]
            rw [hq0, zero_smul, smul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hcol]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun r : Fin k₁ => (⟨r.1, by omega⟩ : Fin m))))]
        · rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun r _ => ?_
            simp [P₂_ext, a.2, r.2]
          · intro r₁ _ r₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro i' _ hi'
          have hnot : ¬ i'.1 < k₁ := by
            intro hlt
            apply hi'
            rw [Finset.mem_image]
            exact ⟨⟨i'.1, hlt⟩, Finset.mem_univ _, rfl⟩
          simp [P₂_ext, a.2, hnot]
      have hB_bot_col0 : ∀ i : Fin m, k₁ ≤ i.1 → B i 0 = 0 := by
        intro i hi
        rw [hB_eq]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single 0]
          · have hnot : ¬ i.1 < k₁ := by omega
            have hb0 : B₁ i 0 = 0 := hB₁_zero i hi
            simp [P₂_ext, Q₂_ext, hnot, hb0]
          · intro j' _ hj'
            have hq0 : Q₂_ext j' 0 = 0 := by
              have : j'.1 ≠ 0 := fun h => hj' (Fin.ext h)
              simp [Q₂_ext, hj', this]
            rw [hq0, zero_smul, smul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i' _ hi'
          have hnot : ¬ i.1 < k₁ := by omega
          simp [P₂_ext, hnot, hi'.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hB_bot_in_V₁ : ∀ i : Fin m, k₁ ≤ i.1 → ∀ j : Fin (n + 1), B i j ∈ V₁ := by
        intro i hi j
        rw [hB_eq]
        rw [Finset.sum_eq_single i]
        · have hnot : ¬ i.1 < k₁ := by omega
          simp only [P₂_ext, hnot, dite_false, ↓reduceIte, one_smul]
          exact Submodule.sum_mem _ fun j' _ => Submodule.smul_mem _ _ (hB₁_span i hi j')
        · intro i' _ hi'
          have hnot : ¬ i.1 < k₁ := by omega
          simp [P₂_ext, hnot, hi'.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      -- Span of first column of B equals V₁, and first column top k₁ of B is LI
      have hB_col0_li : LinearIndependent ℂ (fun a : Fin k₁ => B ⟨a.1, by omega⟩ 0) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        simp_rw [hB_col0_top, Finset.smul_sum] at hc
        rw [Finset.sum_comm] at hc
        have hc' : ∑ r : Fin k₁, (∑ a : Fin k₁, c a * P₂ a r) • B₁ ⟨r.1, by omega⟩ 0 = 0 := by
          rw [← hc]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun a _ => by rw [smul_smul]
        have hzero := Fintype.linearIndependent_iff.mp hB₁_li _ hc'
        have hmul : P₂.transpose.mulVec c = 0 := by
          ext r
          simpa [Matrix.mulVec, dotProduct, mul_comm] using hzero r
        have hP₂t_unit : IsUnit P₂.transpose.det := by rw [Matrix.det_transpose]; exact hP₂
        have hc0 : c = 0 := by
          have h1 : P₂.transpose⁻¹.mulVec (P₂.transpose.mulVec c) = 0 := by rw [hmul]; simp
          rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hP₂t_unit, Matrix.one_mulVec] at h1
        intro a; exact congr_fun hc0 a
      have hV₁_eq : Submodule.span ℂ (Set.range (fun a : Fin k₁ => B ⟨a.1, by omega⟩ 0)) = V₁ := by
        have hsub : Submodule.span ℂ (Set.range (fun a : Fin k₁ => B ⟨a.1, by omega⟩ 0)) ≤ V₁ := by
          rw [Submodule.span_le]
          rintro _ ⟨a, rfl⟩
          dsimp only
          rw [hB_col0_top]
          exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
        apply le_antisymm hsub
        haveI : FiniteDimensional ℂ V₁ := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
        exact (Submodule.eq_of_le_of_finrank_eq hsub (by
          have hB₁_li' : LinearIndependent ℂ (fun a : Fin k₁ => B₁ ⟨a.1, by omega⟩ 0) := hB₁_li
          dsimp only [V₁]
          rw [finrank_span_eq_card hB_col0_li, finrank_span_eq_card hB₁_li'])).symm.le
      -- Quotient image of B top-right equals B'
      let B' : Fin k₁ → Fin n → (E ⧸ V₁) :=
        fun a j => ∑ a', ∑ j', P₂ a a' • Q₂ j' j • A_sub a' j'
      have hB_quot : ∀ (a : Fin k₁) (j : Fin n),
          Submodule.Quotient.mk (p := V₁) (B ⟨a.1, by omega⟩ j.succ) = B' a j := by
        intro a j
        change V₁.mkQ (B ⟨a.1, by omega⟩ j.succ) = B' a j
        rw [hB_eq]
        simp only [B', A_sub]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun r : Fin k₁ => (⟨r.1, by omega⟩ : Fin m))))]
        · rw [Finset.sum_image (fun r₁ _ r₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))]
          rw [map_sum]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Fin.sum_univ_succ]
          have h0 : P₂_ext ⟨a.1, by omega⟩ ⟨a'.1, by omega⟩ • Q₂_ext 0 j.succ • B₁ ⟨a'.1, by omega⟩ 0 = 0 := by
            simp [Q₂_ext]
          rw [h0, zero_add, map_sum]
          refine Finset.sum_congr rfl fun j' _ => ?_
          simp [P₂_ext, Q₂_ext, a.2, a'.2]
        · intro i' _ hi'
          have hnot : ¬ i'.1 < k₁ := by
            intro hlt; apply hi'; rw [Finset.mem_image]
            exact ⟨⟨i'.1, hlt⟩, Finset.mem_univ _, rfl⟩
          simp [P₂_ext, a.2, hnot]
      -- Connect V s to V₁ and V' (s - 1)
      let V : ℕ → Submodule ℂ E := fun s =>
        Submodule.span ℂ
          {e | ∃ (t : Fin p) (_ : t.1 < s) (i : Fin m) (_ : i.1 < k t), e = B i ⟨t.1, by omega⟩}
      let V' : ℕ → Submodule ℂ (E ⧸ V₁) := fun s =>
        Submodule.span ℂ
          {e | ∃ (t : Fin p') (_ : t.1 < s) (a : Fin k₁) (_ : a.1 < k' t), e = B' a ⟨t.1, by omega⟩}
      have hV_zero : V 0 = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro x hx
        have hempty : {e : E | ∃ (t : Fin p) (_ : t.1 < 0) (i : Fin m) (_ : i.1 < k t),
            e = B i ⟨t.1, by omega⟩} = ∅ := by
          ext e; simp
        rw [show V 0 = Submodule.span ℂ ∅ by exact congrArg (Submodule.span ℂ) hempty,
          Submodule.span_empty] at hx
        exact hx
      have hV1_le : ∀ s, 1 ≤ s → V₁ ≤ V s := by
        intro s hs
        rw [← hV₁_eq, Submodule.span_le]
        rintro _ ⟨a, rfl⟩
        exact Submodule.subset_span ⟨0, by simp; omega, ⟨a.1, by omega⟩, a.2, rfl⟩
      have hmem_V_succ_iff : ∀ (s : ℕ) (x : E),
          Submodule.Quotient.mk (p := V₁) x ∈ V' s → x ∈ V (s + 1) := by
        intro s x hx
        have hmap : V' s ≤ (V (s + 1)).map V₁.mkQ := by
          rw [Submodule.span_le]
          rintro _ ⟨t, ht, a, ha, rfl⟩
          refine ⟨B ⟨a.1, by omega⟩ ⟨t.1 + 1, by omega⟩, ?_, ?_⟩
          · exact Submodule.subset_span ⟨t.succ, by simp; omega, ⟨a.1, by omega⟩, ha, rfl⟩
          · exact hB_quot a ⟨t.1, by omega⟩
        rcases hmap hx with ⟨y, hyV, hyx⟩
        have hdiff : x - y ∈ V₁ := by
          rw [← Submodule.Quotient.mk_eq_zero V₁]
          change V₁.mkQ (x - y) = 0
          rw [map_sub, sub_eq_zero]
          exact hyx.symm
        have : x = (x - y) + y := by abel
        rw [this]
        exact Submodule.add_mem _ (hV1_le (s + 1) (by omega) hdiff) hyV
      refine ⟨P, Q, p, hp, k, hk_bounds, hP_unit, hQ_unit, hk_anti, ?_, ?_, ?_, ?_⟩
      · -- Linear independence of the union
        rw [Fintype.linearIndependent_iff]
        intro c hc
        -- Project to E ⧸ V₁ to kill s = 0 terms
        have hquot_zero : ∑ x' : Σ s' : Fin p', Fin (k' s'),
            c ⟨x'.1.succ, x'.2⟩ • B' ⟨x'.2.1, (hk'_bounds x'.1).2 |> fun h => by omega⟩ ⟨x'.1.1, by omega⟩ = 0 := by
          have hq := congrArg (V₁.mkQ) hc
          rw [map_zero, map_sum, Fintype.sum_sigma, Fin.sum_univ_succ] at hq
          have hq' : (∑ a : Fin k₁, V₁.mkQ (c ⟨0, a⟩ • B ⟨a.1, by omega⟩ 0)) +
              (∑ s' : Fin p', ∑ a : Fin (k' s'),
                V₁.mkQ (c ⟨s'.succ, a⟩ • B ⟨a.1, by have := (hk'_bounds s').2; omega⟩ ⟨s'.1 + 1, by omega⟩)) = 0 := hq
          have h0 : ∑ a : Fin k₁, V₁.mkQ (c ⟨0, a⟩ • B ⟨a.1, by omega⟩ 0) = 0 := by
            apply Finset.sum_eq_zero
            intro a _
            rw [map_smul, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero V₁).mpr, smul_zero]
            rw [← hV₁_eq]
            exact Submodule.subset_span ⟨a, rfl⟩
          rw [h0, zero_add] at hq'
          rw [Fintype.sum_sigma]
          refine (Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun a _ => ?_).trans hq'
          rw [map_smul, Submodule.mkQ_apply]
          congr 1
          exact (hB_quot ⟨a.1, by have := (hk'_bounds s').2; omega⟩ ⟨s'.1, by omega⟩).symm
        have hc_succ := Fintype.linearIndependent_iff.mp hB'_li
          (fun x' => c ⟨x'.1.succ, x'.2⟩) hquot_zero
        rw [Fintype.sum_sigma, Fin.sum_univ_succ] at hc
        have hrest : ∑ s' : Fin p', ∑ a : Fin (k s'.succ),
            c ⟨s'.succ, a⟩ • B ⟨a.1, by have := (hk_bounds s'.succ).2; omega⟩ ⟨s'.succ.1, by omega⟩ = 0 := by
          apply Finset.sum_eq_zero; intro s' _
          apply Finset.sum_eq_zero; intro a _
          rw [hc_succ ⟨s', a⟩, zero_smul]
        rw [hrest, add_zero] at hc
        have hc_zero := Fintype.linearIndependent_iff.mp hB_col0_li (fun a => c ⟨0, a⟩) hc
        intro ⟨s, a⟩
        cases s using Fin.cases with
        | zero => exact hc_zero a
        | succ s' => exact hc_succ ⟨s', a⟩
      · -- Every B i j ∈ V p
        intro i j
        by_cases hi : i.1 < k₁
        · cases j using Fin.cases with
          | zero => exact hV1_le p (by omega) (by rw [← hV₁_eq]; exact Submodule.subset_span ⟨⟨i.1, hi⟩, rfl⟩)
          | succ j' =>
            apply hmem_V_succ_iff p'
            rw [hB_quot ⟨i.1, hi⟩ j']
            exact hB'_all ⟨i.1, hi⟩ j'
        · exact hV1_le p (by omega) (hB_bot_in_V₁ i (by omega) j)
      · -- For s : Fin p and i ≥ k s, B i s ∈ V s
        intro s i hi
        cases s using Fin.cases with
        | zero =>
          change B i 0 ∈ V 0
          rw [hB_bot_col0 i hi]
          exact Submodule.zero_mem _
        | succ s' =>
          by_cases hi1 : i.1 < k₁
          · apply hmem_V_succ_iff s'.1
            have hidx : (⟨s'.succ.1, by omega⟩ : Fin (n + 1)) = (⟨s'.1, by omega⟩ : Fin n).succ := Fin.ext rfl
            change Submodule.Quotient.mk (p := V₁) (B i ⟨s'.succ.1, by omega⟩) ∈ V' s'.1
            rw [hidx, show i = ⟨i.1, by omega⟩ from Fin.ext rfl, hB_quot ⟨i.1, hi1⟩ ⟨s'.1, by omega⟩]
            exact hB'_col s' ⟨i.1, hi1⟩ (by simpa [k] using hi)
          · exact hV1_le (s'.1 + 1) (by omega) (hB_bot_in_V₁ i (by omega) ⟨s'.succ.1, by omega⟩)
      · -- For s : Fin p, i ≥ k s, j > s, B i j ∈ V (s + 1)
        intro s i hi j hj
        cases s using Fin.cases with
        | zero =>
          exact hV1_le 1 le_rfl (hB_bot_in_V₁ i hi j)
        | succ s' =>
          by_cases hi1 : i.1 < k₁
          · have hj_pos : 0 < j.1 := by simp at hj; omega
            let j' : Fin n := ⟨j.1 - 1, by omega⟩
            have hj_eq : j = j'.succ := Fin.ext (by simp [j']; omega)
            rw [hj_eq]
            apply hmem_V_succ_iff (s'.1 + 1)
            change Submodule.Quotient.mk (p := V₁) (B i j'.succ) ∈ V' (s'.1 + 1)
            rw [show i = ⟨i.1, by omega⟩ from Fin.ext rfl, hB_quot ⟨i.1, hi1⟩ j']
            exact hB'_right s' ⟨i.1, hi1⟩ (by simpa [k] using hi) j' (by simp [j'] at hj ⊢; omega)
          · exact hV1_le (s'.1 + 2) (by omega) (hB_bot_in_V₁ i (by omega) j)
    · push_neg at hA
      refine ⟨1, 1, 0, Nat.zero_le _, Fin.elim0, fun s => s.elim0, by simp, by simp,
        fun s => s.elim0, ?_, ?_, fun s => s.elim0, fun s => s.elim0⟩
      · rw [Fintype.linearIndependent_iff]; intro _ _ x; exact x.1.elim0
      · intro i j
        have h0 : (∑ i', ∑ j', (1 : Matrix (Fin m) (Fin m) ℂ) i i' •
            (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) j' j • A i' j') = 0 := by
          simp [hA]
        dsimp only
        rw [h0]; exact Submodule.zero_mem _

/-! ### Part 4: Projection decomposition for a chain of subspaces -/

private lemma chain_projections {V : Type*} [AddCommGroup V] [Module ℂ V]
    (p : ℕ) (W : ℕ → Submodule ℂ V) (hW0 : W 0 = ⊥) (hW_mono : ∀ i j, i ≤ j → W i ≤ W j) :
    ∃ π : Fin p → (V →ₗ[ℂ] V),
      (∀ w ∈ W p, ∑ s : Fin p, π s w = w) ∧
      (∀ s : Fin p, ∀ w ∈ W s.1, π s w = 0) ∧
      (∀ s : Fin p, (W (s.1 + 1)).map (π s) = LinearMap.range (π s)) := by
  induction p with
  | zero =>
    refine ⟨Fin.elim0, ?_, fun s => s.elim0, fun s => s.elim0⟩
    intro w hw
    rw [hW0, Submodule.mem_bot] at hw
    simp [hw]
  | succ p ih =>
    obtain ⟨π', hsum', hker', hmap'⟩ := ih
    obtain ⟨T1, hT1⟩ := Submodule.exists_isCompl (W (p + 1))
    obtain ⟨T0, hT0⟩ := Submodule.exists_isCompl (W p)
    let Q : V →ₗ[ℂ] V := (W (p + 1)).subtype.comp ((W (p + 1)).linearProjOfIsCompl T1 hT1)
    let R : V →ₗ[ℂ] V := (W p).subtype.comp ((W p).linearProjOfIsCompl T0 hT0)
    have hQ_mem : ∀ v, Q v ∈ W (p + 1) := fun v => ((W (p + 1)).linearProjOfIsCompl T1 hT1 v).2
    have hQ_id : ∀ w ∈ W (p + 1), Q w = w := fun w hw =>
      congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left hT1 ⟨w, hw⟩)
    have hR_mem : ∀ v, R v ∈ W p := fun v => ((W p).linearProjOfIsCompl T0 hT0 v).2
    have hR_id : ∀ w ∈ W p, R w = w := fun w hw =>
      congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left hT0 ⟨w, hw⟩)
    let π : Fin (p + 1) → (V →ₗ[ℂ] V) :=
      Fin.snoc (fun s : Fin p => (π' s).comp (R.comp Q)) (Q - R.comp Q)
    refine ⟨π, ?_, ?_, ?_⟩
    · intro w hw
      rw [Fin.sum_univ_castSucc]
      simp only [π, Fin.snoc_castSucc, Fin.snoc_last, LinearMap.comp_apply, LinearMap.sub_apply]
      rw [hQ_id w hw, hsum' (R w) (hR_mem w)]
      abel
    · intro s w hw
      cases s using Fin.lastCases with
      | last =>
        simp only [π, Fin.snoc_last, LinearMap.sub_apply, LinearMap.comp_apply]
        rw [hQ_id w (hW_mono p (p + 1) (Nat.le_succ p) hw), hR_id w hw, sub_self]
      | cast s' =>
        simp only [π, Fin.snoc_castSucc, LinearMap.comp_apply]
        have hwp : w ∈ W p := hW_mono s'.1 p (Nat.le_of_lt s'.2) hw
        rw [hQ_id w (hW_mono p (p + 1) (Nat.le_succ p) hwp), hR_id w hwp]
        exact hker' s' w hw
    · intro s
      cases s using Fin.lastCases with
      | last =>
        apply le_antisymm
        · rintro _ ⟨w, _, rfl⟩; exact ⟨w, rfl⟩
        · rintro _ ⟨v, rfl⟩
          refine ⟨Q v, hQ_mem v, ?_⟩
          simp only [π, Fin.snoc_last, LinearMap.sub_apply, LinearMap.comp_apply]
          rw [hQ_id (Q v) (hQ_mem v)]
      | cast s' =>
        apply le_antisymm
        · rintro _ ⟨w, _, rfl⟩; exact ⟨w, rfl⟩
        · rintro _ ⟨v, rfl⟩
          simp only [π, Fin.snoc_castSucc, LinearMap.comp_apply]
          have hmem : π' s' (R (Q v)) ∈ LinearMap.range (π' s') := ⟨R (Q v), rfl⟩
          rw [← hmap' s'] at hmem
          rcases hmem with ⟨w, hw, hweq⟩
          refine ⟨w, hw, ?_⟩
          have hwp : w ∈ W p := hW_mono (s'.1 + 1) p s'.2 hw
          simp only [π, Fin.snoc_castSucc, LinearMap.comp_apply]
          rw [hQ_id w (hW_mono p (p + 1) (Nat.le_succ p) hwp), hR_id w hwp, hweq]

/-! ### Part 5: Block matrices, partial transpose, and main induction -/

private def flatten {m₁ n₁ m₂ n₂ : ℕ}
    (M : Fin m₁ → Fin n₁ → Matrix (Fin m₂) (Fin n₂) ℂ) :
    Matrix (Fin m₁ × Fin m₂) (Fin n₁ × Fin n₂) ℂ :=
  fun p q => M p.1 q.1 p.2 q.2

private def pt {m₁ n₁ m₂ n₂ : ℕ}
    (M : Fin m₁ → Fin n₁ → Matrix (Fin m₂) (Fin n₂) ℂ) :
    Fin m₁ → Fin n₁ → Matrix (Fin n₂) (Fin m₂) ℂ :=
  fun i j => (M i j).transpose

private def blockSpan {m₁ n₁ m₂ n₂ : ℕ}
    (M : Fin m₁ → Fin n₁ → Matrix (Fin m₂) (Fin n₂) ℂ) :
    Submodule ℂ (Matrix (Fin m₂) (Fin n₂) ℂ) :=
  Submodule.span ℂ (Set.range (Function.uncurry M))

private noncomputable def schmidtRank {m₁ n₁ m₂ n₂ : ℕ}
    (M : Fin m₁ → Fin n₁ → Matrix (Fin m₂) (Fin n₂) ℂ) : ℕ :=
  Module.finrank ℂ (blockSpan M)

private lemma flatten_transform {m₁ n₁ m₂ n₂ : ℕ}
    (P : Matrix (Fin m₁) (Fin m₁) ℂ) (Q : Matrix (Fin n₁) (Fin n₁) ℂ)
    (M : Fin m₁ → Fin n₁ → Matrix (Fin m₂) (Fin n₂) ℂ) :
    flatten (fun i j => ∑ i', ∑ j', P i i' • Q j' j • M i' j') =
    (P ⊗ₖ (1 : Matrix (Fin m₂) (Fin m₂) ℂ)) * flatten M *
      (Q ⊗ₖ (1 : Matrix (Fin n₂) (Fin n₂) ℂ)) := by
  ext ⟨i, p⟩ ⟨j, q⟩
  simp only [flatten, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  symm
  rw [Fintype.sum_prod_type]
  have h1 : ∀ j' : Fin n₁, ∑ q' : Fin n₂,
      (∑ x : Fin m₁ × Fin m₂, (P i x.1 * if p = x.2 then 1 else 0) * M x.1 j' x.2 q') *
        (Q j' j * if q' = q then 1 else 0) =
      (∑ i' : Fin m₁, P i i' * M i' j' p q) * Q j' j := by
    intro j'
    rw [Finset.sum_eq_single q]
    · simp only [↓reduceIte, mul_one]
      congr 1
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [Finset.sum_eq_single p]
      · simp
      · intro p' _ hp'; simp [hp'.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro q' _ hq'; simp [hq']
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h1, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => by ring

private lemma pt_transform {m₁ n₁ m₂ n₂ : ℕ}
    (P : Matrix (Fin m₁) (Fin m₁) ℂ) (Q : Matrix (Fin n₁) (Fin n₁) ℂ)
    (M : Fin m₁ → Fin n₁ → Matrix (Fin m₂) (Fin n₂) ℂ) :
    pt (fun i j => ∑ i', ∑ j', P i i' • Q j' j • M i' j') =
    fun i j => ∑ i', ∑ j', P i i' • Q j' j • pt M i' j' := by
  ext i j q p
  simp [pt, Matrix.sum_apply]

private lemma blockSpan_transform {m₁ n₁ m₂ n₂ : ℕ}
    (P : Matrix (Fin m₁) (Fin m₁) ℂ) (Q : Matrix (Fin n₁) (Fin n₁) ℂ)
    (hP : IsUnit P.det) (hQ : IsUnit Q.det)
    (M : Fin m₁ → Fin n₁ → Matrix (Fin m₂) (Fin n₂) ℂ) :
    blockSpan (fun i j => ∑ i', ∑ j', P i i' • Q j' j • M i' j') = blockSpan M := by
  have hle : ∀ (P' : Matrix (Fin m₁) (Fin m₁) ℂ) (Q' : Matrix (Fin n₁) (Fin n₁) ℂ)
      (M' : Fin m₁ → Fin n₁ → Matrix (Fin m₂) (Fin n₂) ℂ),
      blockSpan (fun i j => ∑ i', ∑ j', P' i i' • Q' j' j • M' i' j') ≤ blockSpan M' := by
    intro P' Q' M'
    rw [blockSpan, Submodule.span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact Submodule.sum_mem _ fun i' _ => Submodule.sum_mem _ fun j' _ =>
      Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨(i', j'), rfl⟩))
  apply le_antisymm (hle P Q M)
  set N := fun i j => ∑ i', ∑ j', P i i' • Q j' j • M i' j'
  have hback : M = fun i j => ∑ i', ∑ j', P⁻¹ i i' • Q⁻¹ j' j • N i' j' := by
    ext i j p q
    have hfl_eq : flatten M = (P⁻¹ ⊗ₖ (1 : Matrix (Fin m₂) (Fin m₂) ℂ)) * flatten N *
        (Q⁻¹ ⊗ₖ (1 : Matrix (Fin n₂) (Fin n₂) ℂ)) := by
      rw [flatten_transform P Q M]
      have hL : (P⁻¹ ⊗ₖ (1 : Matrix (Fin m₂) (Fin m₂) ℂ)) *
          (P ⊗ₖ (1 : Matrix (Fin m₂) (Fin m₂) ℂ)) = 1 := by
        rw [← Matrix.mul_kronecker_mul, Matrix.nonsing_inv_mul P hP, Matrix.mul_one,
          Matrix.one_kronecker_one]
      have hR : (Q ⊗ₖ (1 : Matrix (Fin n₂) (Fin n₂) ℂ)) *
          (Q⁻¹ ⊗ₖ (1 : Matrix (Fin n₂) (Fin n₂) ℂ)) = 1 := by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv Q hQ, Matrix.mul_one,
          Matrix.one_kronecker_one]
      calc flatten M
          = (1 : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℂ) * flatten M *
            (1 : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℂ) := by
            rw [Matrix.one_mul, Matrix.mul_one]
        _ = ((P⁻¹ ⊗ₖ (1 : Matrix (Fin m₂) (Fin m₂) ℂ)) * (P ⊗ₖ (1 : Matrix (Fin m₂) (Fin m₂) ℂ))) *
            flatten M *
            ((Q ⊗ₖ (1 : Matrix (Fin n₂) (Fin n₂) ℂ)) * (Q⁻¹ ⊗ₖ (1 : Matrix (Fin n₂) (Fin n₂) ℂ))) := by
            rw [hL, hR]
        _ = _ := by simp only [Matrix.mul_assoc]
    have hfl := congr_arg (fun X => X (i, p) (j, q)) hfl_eq
    rw [← flatten_transform P⁻¹ Q⁻¹ N] at hfl
    exact hfl
  conv_lhs => rw [hback]
  exact hle P⁻¹ Q⁻¹ N

private lemma rank_pt_le :
    ∀ (m₁ : ℕ) {n₁ m₂ n₂ : ℕ} (M : Fin m₁ → Fin n₁ → Matrix (Fin m₂) (Fin n₂) ℂ),
      (flatten (pt M)).rank ≤ schmidtRank M * (flatten M).rank := by
  intro m₁
  induction m₁ using Nat.strongRecOn with
  | ind m₁ ih =>
    intro n₁ m₂ n₂ M
    obtain ⟨P, Q, p, hp, k, hk_bounds, hP, hQ, hk_anti, hN_li, hN_all, hN_col, hN_right⟩ :=
      grid_canonical n₁ m₁ M
    set N : Fin m₁ → Fin n₁ → Matrix (Fin m₂) (Fin n₂) ℂ :=
      fun i j => ∑ i', ∑ j', P i i' • Q j' j • M i' j'
    have hrank_M : (flatten N).rank = (flatten M).rank := by
      rw [flatten_transform P Q M,
        rank_mul_of_isUnit_det_right _ _ (isUnit_det_kronecker_one_right Q hQ),
        rank_mul_of_isUnit_det_left _ (isUnit_det_kronecker_one_right P hP)]
    have hrank_pt : (flatten (pt N)).rank = (flatten (pt M)).rank := by
      rw [pt_transform P Q M, flatten_transform P Q (pt M),
        rank_mul_of_isUnit_det_right _ _ (isUnit_det_kronecker_one_right Q hQ),
        rank_mul_of_isUnit_det_left _ (isUnit_det_kronecker_one_right P hP)]
    have hsr : schmidtRank N = schmidtRank M := by
      dsimp only [schmidtRank]
      rw [blockSpan_transform P Q hP hQ M]
    rw [← hrank_M, ← hrank_pt, ← hsr]
    -- Bound ∑ k s ≤ schmidtRank N
    have hsum_k_le : ∑ s : Fin p, k s ≤ schmidtRank N := by
      have hcard : Fintype.card (Σ s : Fin p, Fin (k s)) = ∑ s : Fin p, k s := by
        simp [Fintype.card_sigma]
      rw [← hcard, schmidtRank]
      let f : (Σ s : Fin p, Fin (k s)) → blockSpan N := fun x =>
        ⟨N ⟨x.2.1, by have := (hk_bounds x.1).2; omega⟩ ⟨x.1.1, by omega⟩,
          Submodule.subset_span ⟨(⟨x.2.1, by have := (hk_bounds x.1).2; omega⟩,
            ⟨x.1.1, by omega⟩), rfl⟩⟩
      have hf_li : LinearIndependent ℂ f :=
        LinearIndependent.of_comp (blockSpan N).subtype hN_li
      exact hf_li.fintype_card_le_finrank
    -- Define the chain of subspaces V s ≤ M_{m₂ × n₂} and W s ≤ (Fin n₂ → ℂ)
    let V : ℕ → Submodule ℂ (Matrix (Fin m₂) (Fin n₂) ℂ) := fun s =>
      Submodule.span ℂ
        {e | ∃ (t : Fin p) (_ : t.1 < s) (i : Fin m₁) (_ : i.1 < k t), e = N i ⟨t.1, by omega⟩}
    let rowSpace : Matrix (Fin m₂) (Fin n₂) ℂ → Submodule ℂ (Fin n₂ → ℂ) :=
      fun B => LinearMap.range B.transpose.mulVecLin
    let W : ℕ → Submodule ℂ (Fin n₂ → ℂ) := fun s =>
      ⨆ (t : Fin p) (_ : t.1 < s) (i : Fin m₁) (_ : i.1 < k t), rowSpace (N i ⟨t.1, by omega⟩)
    have hW0 : W 0 = ⊥ := by simp [W]
    have hW_mono : ∀ a b, a ≤ b → W a ≤ W b := by
      intro a b hab
      refine iSup_le fun t => iSup_le fun ht => iSup_le fun i => iSup_le fun hi => ?_
      exact le_iSup_of_le t (le_iSup_of_le (lt_of_lt_of_le ht hab)
        (le_iSup_of_le i (le_iSup_of_le hi le_rfl)))
    have hV_rowSpace : ∀ (s : ℕ) (B : Matrix (Fin m₂) (Fin n₂) ℂ),
        B ∈ V s → rowSpace B ≤ W s := by
      intro s B hB
      induction hB using Submodule.span_induction with
      | mem e he =>
        rcases he with ⟨t, ht, i, hi, rfl⟩
        exact le_iSup_of_le t (le_iSup_of_le ht (le_iSup_of_le i (le_iSup_of_le hi le_rfl)))
      | zero => simp [rowSpace]
      | add x y _ _ hx hy =>
        rintro _ ⟨v, rfl⟩
        change (x + y).transpose.mulVec v ∈ W s
        rw [Matrix.transpose_add, Matrix.add_mulVec]
        exact Submodule.add_mem _ (hx ⟨v, rfl⟩) (hy ⟨v, rfl⟩)
      | smul c x _ hx =>
        rintro _ ⟨v, rfl⟩
        change (c • x).transpose.mulVec v ∈ W s
        rw [Matrix.transpose_smul, Matrix.smul_mulVec]
        exact Submodule.smul_mem _ c (hx ⟨v, rfl⟩)
    obtain ⟨π, hπ_sum, hπ_ker, hπ_map⟩ := chain_projections p W hW0 hW_mono
    -- For each s : Fin p, let P_mat s = (toMatrix' (π s)).transpose
    let P_mat : Fin p → Matrix (Fin n₂) (Fin n₂) ℂ :=
      fun s => (LinearMap.toMatrix' (π s)).transpose
    have hP_mat_mul_trans : ∀ (s : Fin p) (B : Matrix (Fin m₂) (Fin n₂) ℂ) (v : Fin m₂ → ℂ),
        (B * P_mat s).transpose.mulVec v = π s (B.transpose.mulVec v) := by
      intro s B v
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec]
      simpa [P_mat] using LinearMap.toMatrix'_mulVec (π s) (B.transpose.mulVec v)
    have hP_mat_kill : ∀ (s : Fin p) (B : Matrix (Fin m₂) (Fin n₂) ℂ),
        B ∈ V s.1 → B * P_mat s = 0 := by
      intro s B hB
      ext p' q
      have h1 := congr_fun (hP_mat_mul_trans s B (Pi.single p' 1)) q
      have h2 : B.transpose.mulVec (Pi.single p' 1) ∈ W s.1 :=
        hV_rowSpace s.1 B hB ⟨Pi.single p' 1, rfl⟩
      rw [hπ_ker s _ h2] at h1
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply] using h1
    -- Define Nq s i j = N i j * P_mat s
    let Nq : Fin p → Fin m₁ → Fin n₁ → Matrix (Fin m₂) (Fin n₂) ℂ :=
      fun s i j => N i j * P_mat s
    have hN_decomp : ∀ i j, N i j = ∑ s : Fin p, Nq s i j := by
      intro i j
      ext p' q
      have hmem : (N i j).transpose.mulVec (Pi.single p' 1) ∈ W p :=
        hV_rowSpace p (N i j) (hN_all i j) ⟨Pi.single p' 1, rfl⟩
      have hsum := congr_fun (hπ_sum _ hmem) q
      simp only [Finset.sum_apply] at hsum
      have hLHS : (N i j).transpose.mulVec (Pi.single p' 1) q = N i j p' q := by
        simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply]
      rw [← hLHS, ← hsum, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      have h1 := congr_fun (hP_mat_mul_trans s (N i j) (Pi.single p' 1)) q
      simpa [Nq, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply] using h1.symm
    have hpt_decomp : flatten (pt N) = ∑ s : Fin p, flatten (pt (Nq s)) := by
      ext ⟨i, q⟩ ⟨j, p'⟩
      simp only [flatten, pt, Matrix.transpose_apply, Matrix.sum_apply]
      rw [hN_decomp i j, Matrix.sum_apply]
    -- Bound rank(flatten (pt N)) ≤ ∑ s, rank(flatten (pt (Nq s)))
    calc (flatten (pt N)).rank
        ≤ ∑ s : Fin p, (flatten (pt (Nq s))).rank := by
          rw [hpt_decomp]; exact rank_sum_le Finset.univ _
      _ ≤ ∑ s : Fin p, k s * (flatten N).rank := by
          refine Finset.sum_le_sum fun s _ => ?_
          -- Step A: rank(flatten (Nq s)) ≤ rank(flatten N)
          have hNq_le_N : (flatten (Nq s)).rank ≤ (flatten N).rank := by
            have hmul : flatten (Nq s) = flatten N * ((1 : Matrix (Fin n₁) (Fin n₁) ℂ) ⊗ₖ P_mat s) := by
              ext ⟨i, p'⟩ ⟨j, q⟩
              simp only [flatten, Nq, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
              rw [Fintype.sum_prod_type]
              rw [Finset.sum_eq_single j]
              · simp
              · intro j' _ hj'; simp [hj']
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hmul]
            exact Matrix.rank_mul_le_left _ _
          -- Step B: Define r_s = finrank (range (π s)) and submatrix ω
          let r_s : ℕ := Module.finrank ℂ (LinearMap.range (π s))
          let k_prev : ℕ := if h : s.1 = 0 then m₁ else k ⟨s.1 - 1, by omega⟩
          have hks_le_prev : k s ≤ k_prev := by
            by_cases h0 : s.1 = 0
            · simp [k_prev, h0, (hk_bounds s).2]
            · simp only [k_prev, h0, dite_false]
              exact hk_anti ⟨s.1 - 1, by omega⟩ s (Fin.mk_le_mk.mpr (by omega))
          have hprev_le_m : k_prev ≤ m₁ := by
            by_cases h0 : s.1 = 0
            · simp [k_prev, h0]
            · simp only [k_prev, h0, dite_false]
              exact (hk_bounds ⟨s.1 - 1, by omega⟩).2
          have hω_lt_m₁ : k_prev - k s < m₁ := by
            have := (hk_bounds s).1
            omega
          let ω : Fin (k_prev - k s) → Fin (n₁ - (s.1 + 1)) → Matrix (Fin m₂) (Fin n₂) ℂ :=
            fun a b => Nq s ⟨k s + a.1, by omega⟩ ⟨s.1 + 1 + b.1, by omega⟩
          -- Check which blocks of Nq s are zero
          have hNq_zero_left : ∀ (i : Fin m₁) (j : Fin n₁), j.1 < s.1 → Nq s i j = 0 := by
            intro i j hj
            apply hP_mat_kill s (N i j)
            let jt : Fin p := ⟨j.1, by omega⟩
            by_cases hi : i.1 < k jt
            · exact Submodule.subset_span ⟨jt, hj, i, hi, rfl⟩
            · have h1 := hN_col jt i (by omega)
              have hle : V jt.1 ≤ V s.1 := by
                apply Submodule.span_mono
                rintro _ ⟨t, ht, i', hi', rfl⟩
                exact ⟨t, lt_trans ht hj, i', hi', rfl⟩
              exact hle h1
          have hNq_zero_col : ∀ (i : Fin m₁), k s ≤ i.1 → Nq s i ⟨s.1, by omega⟩ = 0 := by
            intro i hi
            exact hP_mat_kill s _ (hN_col s i hi)
          have hNq_zero_bot : ∀ (i : Fin m₁) (j : Fin n₁), k_prev ≤ i.1 → Nq s i j = 0 := by
            intro i j hi
            by_cases h0 : s.1 = 0
            · simp only [k_prev, h0, dite_true] at hi
              omega
            · simp only [k_prev, h0, dite_false] at hi
              let s_prev : Fin p := ⟨s.1 - 1, by omega⟩
              by_cases hj : j.1 < s.1
              · exact hNq_zero_left i j hj
              · by_cases hjeq : j.1 = s.1
                · have : j = ⟨s.1, by omega⟩ := Fin.ext hjeq
                  rw [this]
                  exact hNq_zero_col i (by have := hks_le_prev; simp only [k_prev, h0, dite_false] at this; omega)
                · have h1 : N i j ∈ V (s_prev.1 + 1) :=
                    hN_right s_prev i hi j (by simp [s_prev]; omega)
                  have heq : s_prev.1 + 1 = s.1 := by simp [s_prev]; omega
                  rw [heq] at h1
                  exact hP_mat_kill s _ h1
          -- Step C: schmidtRank ω ≤ k s
          have hsr_ω : schmidtRank ω ≤ k s := by
            have hle : blockSpan ω ≤
                Submodule.span ℂ (Set.range (fun a : Fin (k s) =>
                  Nq s ⟨a.1, by have := (hk_bounds s).2; omega⟩ ⟨s.1, by omega⟩)) := by
              rw [blockSpan, Submodule.span_le]
              rintro _ ⟨⟨a, b⟩, rfl⟩
              have hmem : N ⟨k s + a.1, by omega⟩ ⟨s.1 + 1 + b.1, by omega⟩ ∈ V (s.1 + 1) :=
                hN_right s ⟨k s + a.1, by omega⟩ (by dsimp; omega) ⟨s.1 + 1 + b.1, by omega⟩ (by dsimp; omega)
              let mulR : Matrix (Fin m₂) (Fin n₂) ℂ →ₗ[ℂ] Matrix (Fin m₂) (Fin n₂) ℂ :=
                { toFun := fun B => B * P_mat s
                  map_add' := fun x y => Matrix.add_mul x y (P_mat s)
                  map_smul' := fun c x => Matrix.smul_mul c x (P_mat s) }
              have himg : ω a b ∈ (V (s.1 + 1)).map mulR := ⟨_, hmem, rfl⟩
              have hmap_le : (V (s.1 + 1)).map mulR ≤
                  Submodule.span ℂ (Set.range (fun a : Fin (k s) =>
                    Nq s ⟨a.1, by have := (hk_bounds s).2; omega⟩ ⟨s.1, by omega⟩)) := by
                rw [Submodule.map_span_le]
                rintro _ ⟨t, ht, i, hi, rfl⟩
                by_cases ht_lt : t.1 < s.1
                · have h0 : mulR (N i ⟨t.1, by omega⟩) = 0 :=
                    hP_mat_kill s _ (Submodule.subset_span ⟨t, ht_lt, i, hi, rfl⟩)
                  rw [h0]; exact Submodule.zero_mem _
                · have hteq : t = s := Fin.ext (by omega)
                  subst hteq
                  exact Submodule.subset_span ⟨⟨i.1, hi⟩, rfl⟩
              exact hmap_le himg
            calc schmidtRank ω
                ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range (fun a : Fin (k s) =>
                    Nq s ⟨a.1, by have := (hk_bounds s).2; omega⟩ ⟨s.1, by omega⟩))) :=
                  Submodule.finrank_mono hle
              _ ≤ (Set.range (fun a : Fin (k s) =>
                    Nq s ⟨a.1, by have := (hk_bounds s).2; omega⟩ ⟨s.1, by omega⟩)).toFinset.card :=
                  finrank_span_le_card _
              _ ≤ Finset.univ.card := by
                  rw [Set.toFinset_range]; exact Finset.card_image_le
              _ = k s := by simp
          -- Step D: Induction hypothesis on ω
          have hIH_ω : (flatten (pt ω)).rank ≤ k s * (flatten ω).rank := by
            calc (flatten (pt ω)).rank
                ≤ schmidtRank ω * (flatten ω).rank := ih (k_prev - k s) hω_lt_m₁ ω
              _ ≤ k s * (flatten ω).rank := Nat.mul_le_mul_right _ hsr_ω
          -- Step E: Upper bound rank(flatten (pt (Nq s))) ≤ k s * r_s + rank(flatten (pt ω))
          have hupper : (flatten (pt (Nq s))).rank ≤ k s * r_s + (flatten (pt ω)).rank := by
            let e_row : (Fin (k s) × Fin n₂) ⊕ (Fin (m₁ - k s) × Fin n₂) ≃ Fin m₁ × Fin n₂ :=
              { toFun := fun x => match x with
                  | Sum.inl (a, q) => (⟨a.1, by have := (hk_bounds s).2; omega⟩, q)
                  | Sum.inr (b, q) => (⟨k s + b.1, by omega⟩, q)
                invFun := fun (i, q) =>
                  if h : i.1 < k s then Sum.inl (⟨i.1, h⟩, q)
                  else Sum.inr (⟨i.1 - k s, by omega⟩, q)
                left_inv := fun x => by
                  cases x with
                  | inl p => simp [p.1.2]
                  | inr p => simp
                right_inv := fun (i, q) => by
                  by_cases h : i.1 < k s
                  · simp [h]
                  · simp only [h, dite_false]; ext; dsimp; omega; rfl }
            rw [← rank_submatrix_equiv (flatten (pt (Nq s))) e_row (Equiv.refl _)]
            let topM : Matrix (Fin (k s) × Fin n₂) (Fin n₁ × Fin m₂) ℂ :=
              fun (a, q) (j, p') => (Nq s ⟨a.1, by have := (hk_bounds s).2; omega⟩ j) p' q
            let botM : Matrix (Fin (m₁ - k s) × Fin n₂) (Fin n₁ × Fin m₂) ℂ :=
              fun (b, q) (j, p') => (Nq s ⟨k s + b.1, by omega⟩ j) p' q
            have hsub_eq : (flatten (pt (Nq s))).submatrix e_row (Equiv.refl _) =
                Matrix.fromRows topM botM := by
              ext x y
              cases x with
              | inl p => rfl
              | inr p => rfl
            rw [hsub_eq]
            refine (rank_fromRows_le topM botM).trans (Nat.add_le_add ?_ ?_)
            · -- Bound topM.rank ≤ k s * r_s
              let rowA : Fin (k s) → Matrix (Fin n₂) (Fin n₁ × Fin m₂) ℂ :=
                fun a q y => topM (a, q) y
              have htop_le : topM.rank ≤ ∑ a : Fin (k s), (rowA a).rank := by
                have hdecomp : topM = ∑ a : Fin (k s),
                    Matrix.of fun (a', q) y => if a' = a then topM (a, q) y else 0 := by
                  ext ⟨a', q⟩ y
                  simp only [Matrix.sum_apply, Matrix.of_apply]
                  rw [Finset.sum_eq_single a']
                  · simp
                  · intro a _ ha; simp [ha.symm]
                  · intro h; exact absurd (Finset.mem_univ _) h
                rw [hdecomp]
                refine (rank_sum_le Finset.univ _).trans (Finset.sum_le_sum fun a _ => ?_)
                let emb : (Fin n₂ → ℂ) →ₗ[ℂ] (Fin (k s) × Fin n₂ → ℂ) :=
                  { toFun := fun u (a', q) => if a' = a then u q else 0
                    map_add' := fun u v => by ext ⟨a', q⟩; by_cases h : a' = a <;> simp [h]
                    map_smul' := fun c u => by ext ⟨a', q⟩; by_cases h : a' = a <;> simp [h] }
                have hcomp : (Matrix.of fun (a', q) y => if a' = a then topM (a, q) y else 0).mulVecLin =
                    emb.comp (rowA a).mulVecLin := by
                  refine LinearMap.ext fun v => funext fun ⟨a', q⟩ => ?_
                  by_cases h : a' = a
                  · subst h
                    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
                      ↓reduceIte, LinearMap.comp_apply, emb, LinearMap.coe_mk, AddHom.coe_mk]
                    rfl
                  · simp [emb, h, Matrix.mulVec, dotProduct]
                rw [Matrix.rank, Matrix.rank, hcomp, LinearMap.range_comp]
                exact Submodule.finrank_map_le emb _
              calc topM.rank
                  ≤ ∑ a : Fin (k s), (rowA a).rank := htop_le
                _ ≤ ∑ _a : Fin (k s), r_s := by
                    refine Finset.sum_le_sum fun a _ => ?_
                    apply Submodule.finrank_mono
                    rintro _ ⟨v, rfl⟩
                    have heq : (rowA a).mulVec v =
                        ∑ j : Fin n₁, π s ((N ⟨a.1, by have := (hk_bounds s).2; omega⟩ j).transpose.mulVec
                          (fun p' => v (j, p'))) := by
                      ext q
                      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, rowA, topM]
                      rw [Fintype.sum_prod_type]
                      refine Finset.sum_congr rfl fun j _ => ?_
                      have h1 := congr_fun (hP_mat_mul_trans s (N ⟨a.1, by have := (hk_bounds s).2; omega⟩ j)
                        (fun p' => v (j, p'))) q
                      simpa [Nq, Matrix.mulVec, dotProduct] using h1
                    change (rowA a).mulVec v ∈ _
                    rw [heq]
                    exact Submodule.sum_mem _ fun j _ => ⟨_, rfl⟩
                _ = k s * r_s := by simp
            · -- Bound botM.rank ≤ (flatten (pt ω)).rank
              let emb : (Fin (k_prev - k s) × Fin n₂ → ℂ) →ₗ[ℂ] (Fin (m₁ - k s) × Fin n₂ → ℂ) :=
                { toFun := fun u (b, q) => if h : b.1 < k_prev - k s then u (⟨b.1, h⟩, q) else 0
                  map_add' := fun u v => by ext ⟨b, q⟩; by_cases h : b.1 < k_prev - k s <;> simp [h]
                  map_smul' := fun c u => by ext ⟨b, q⟩; by_cases h : b.1 < k_prev - k s <;> simp [h] }
              have hrange : LinearMap.range botM.mulVecLin ≤
                  (LinearMap.range (flatten (pt ω)).mulVecLin).map emb := by
                rintro _ ⟨v, rfl⟩
                refine ⟨(flatten (pt ω)).mulVec (fun (b', p') => v (⟨s.1 + 1 + b'.1, by omega⟩, p')),
                  ⟨_, rfl⟩, ?_⟩
                ext ⟨b, q⟩
                change (if h : b.1 < k_prev - k s then
                  ((flatten (pt ω)).mulVec (fun (b', p') => v (⟨s.1 + 1 + b'.1, by omega⟩, p'))) (⟨b.1, h⟩, q)
                  else 0) = botM.mulVec v (b, q)
                by_cases hb : b.1 < k_prev - k s
                · simp only [hb, dite_true, Matrix.mulVec, dotProduct, botM, flatten, pt, ω,
                    Matrix.transpose_apply]
                  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
                  symm
                  rw [← Finset.sum_subset (Finset.subset_univ
                    (Finset.univ.image (fun j' : Fin (n₁ - (s.1 + 1)) => (⟨s.1 + 1 + j'.1, by omega⟩ : Fin n₁))))]
                  · rw [Finset.sum_image (fun j₁ _ j₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
                  · intro j _ hj
                    have hj_le : j.1 ≤ s.1 := by
                      by_contra hgt
                      apply hj
                      rw [Finset.mem_image]
                      exact ⟨⟨j.1 - (s.1 + 1), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
                    have hzero : Nq s ⟨k s + b.1, by omega⟩ j = 0 := by
                      by_cases hlt : j.1 < s.1
                      · exact hNq_zero_left _ j hlt
                      · have : j = ⟨s.1, by have := s.2; omega⟩ := Fin.ext (by dsimp; omega)
                        rw [this]; exact hNq_zero_col ⟨k s + b.1, by have := b.2; have := (hk_bounds s).2; omega⟩ (by dsimp; omega)
                    simp [hzero]
                · simp only [hb, dite_false, Matrix.mulVec, dotProduct, botM]
                  symm
                  apply Finset.sum_eq_zero
                  rintro ⟨j, p'⟩ _
                  have hzero := hNq_zero_bot ⟨k s + b.1, by omega⟩ j (by dsimp; have := hks_le_prev; omega)
                  simp [hzero]
              calc botM.rank
                  ≤ Module.finrank ℂ ((LinearMap.range (flatten (pt ω)).mulVecLin).map emb) :=
                    Submodule.finrank_mono hrange
                _ ≤ (flatten (pt ω)).rank := Submodule.finrank_map_le emb _
          -- Step F: Lower bound r_s + rank(flatten ω) ≤ rank(flatten (Nq s))
          have hlower : r_s + (flatten ω).rank ≤ (flatten (Nq s)).rank := by
            let f_row : (Fin (k s) × Fin m₂) ⊕ (Fin (k_prev - k s) × Fin m₂) → Fin m₁ × Fin m₂ :=
              fun x => match x with
                | Sum.inl (a, p') => (⟨a.1, by have := (hk_bounds s).2; omega⟩, p')
                | Sum.inr (b, p') => (⟨k s + b.1, by omega⟩, p')
            let g_col : Fin n₂ ⊕ (Fin (n₁ - (s.1 + 1)) × Fin n₂) → Fin n₁ × Fin n₂ :=
              fun y => match y with
                | Sum.inl q => (⟨s.1, by omega⟩, q)
                | Sum.inr (b, q) => (⟨s.1 + 1 + b.1, by omega⟩, q)
            let C_mat : Matrix (Fin (k s) × Fin m₂) (Fin n₂) ℂ :=
              fun (a, p') q => Nq s ⟨a.1, by have := (hk_bounds s).2; omega⟩ ⟨s.1, by omega⟩ p' q
            let B_mat : Matrix (Fin (k s) × Fin m₂) (Fin (n₁ - (s.1 + 1)) × Fin n₂) ℂ :=
              fun (a, p') (b, q) => Nq s ⟨a.1, by have := (hk_bounds s).2; omega⟩ ⟨s.1 + 1 + b.1, by omega⟩ p' q
            have hsub_eq : (flatten (Nq s)).submatrix f_row g_col =
                Matrix.fromBlocks C_mat B_mat 0 (flatten ω) := by
              ext x y
              cases x with
              | inl a =>
                cases y with
                | inl q => rfl
                | inr b => rfl
              | inr a =>
                cases y with
                | inl q =>
                  simp only [Matrix.submatrix_apply, f_row, g_col, flatten, Matrix.fromBlocks_apply₂₁,
                    Matrix.zero_apply]
                  have h0 := hNq_zero_col ⟨k s + a.1.1, by omega⟩ (by dsimp; omega)
                  simp [h0]
                | inr b => rfl
            have hC_rank : C_mat.rank = r_s := by
              have hrange_eq : LinearMap.range C_mat.transpose.mulVecLin = LinearMap.range (π s) := by
                rw [← hπ_map s]
                apply le_antisymm
                · rintro _ ⟨v, rfl⟩
                  have heq : C_mat.transpose.mulVec v =
                      π s (∑ a : Fin (k s),
                        (N ⟨a.1, by have := (hk_bounds s).2; omega⟩ ⟨s.1, by omega⟩).transpose.mulVec
                          (fun p' => v (a, p'))) := by
                    rw [map_sum]
                    ext q
                    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply]
                    rw [Fintype.sum_prod_type]
                    refine Finset.sum_congr rfl fun a _ => ?_
                    have h1 := congr_fun (hP_mat_mul_trans s
                      (N ⟨a.1, by have := (hk_bounds s).2; omega⟩ ⟨s.1, by omega⟩)
                      (fun p' => v (a, p'))) q
                    change ∑ p', (N ⟨a.1, by have := (hk_bounds s).2; omega⟩ ⟨s.1, by omega⟩ * P_mat s) p' q * v (a, p') = _
                    simpa [Matrix.mulVec, dotProduct] using h1
                  change C_mat.transpose.mulVec v ∈ _
                  rw [heq]
                  refine ⟨_, ?_, rfl⟩
                  refine Submodule.sum_mem _ fun a _ => ?_
                  have hle : rowSpace (N ⟨a.1, by have := (hk_bounds s).2; omega⟩ ⟨s.1, by omega⟩) ≤
                      W (s.1 + 1) :=
                    le_iSup_of_le s (le_iSup_of_le (Nat.lt_succ_self s.1)
                      (le_iSup_of_le ⟨a.1, by have := (hk_bounds s).2; omega⟩
                        (le_iSup_of_le a.2 le_rfl)))
                  exact hle ⟨_, rfl⟩
                · rw [Submodule.map_le_iff_le_comap]
                  refine iSup_le fun t => iSup_le fun ht => iSup_le fun i => iSup_le fun hi => ?_
                  by_cases ht_lt : t.1 < s.1
                  · intro w hw
                    rw [Submodule.mem_comap]
                    have hle : rowSpace (N i ⟨t.1, by omega⟩) ≤ W s.1 :=
                      le_iSup_of_le t (le_iSup_of_le ht_lt (le_iSup_of_le i (le_iSup_of_le hi le_rfl)))
                    rw [hπ_ker s w (hle hw)]
                    exact Submodule.zero_mem _
                  · have hteq : t = s := Fin.ext (by omega)
                    rw [hteq]
                    rintro _ ⟨u, rfl⟩
                    rw [Submodule.mem_comap]
                    refine ⟨fun (a, p') => if a.1 = i.1 then u p' else 0, ?_⟩
                    ext q
                    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
                    rw [Fintype.sum_prod_type, Finset.sum_eq_single ⟨i.1, by rw [← hteq]; exact hi⟩]
                    · have h1 := congr_fun (hP_mat_mul_trans s (N i ⟨s.1, by omega⟩) u) q
                      change ∑ p', (N i ⟨s.1, by omega⟩ * P_mat s) p' q * (if i.1 = i.1 then u p' else 0) = _
                      simpa [Matrix.mulVec, dotProduct] using h1
                    · intro a _ ha
                      have hne : a.1 ≠ i.1 := fun h => ha (Fin.ext h)
                      simp [hne]
                    · intro h; exact absurd (Finset.mem_univ _) h
              rw [← Matrix.rank_transpose, Matrix.rank, hrange_eq]
            calc r_s + (flatten ω).rank
                = C_mat.rank + (flatten ω).rank := by rw [hC_rank]
              _ ≤ (Matrix.fromBlocks C_mat B_mat 0 (flatten ω)).rank :=
                  rank_fromBlocks_zero_lower C_mat B_mat (flatten ω)
              _ = ((flatten (Nq s)).submatrix f_row g_col).rank := by rw [hsub_eq]
              _ ≤ (flatten (Nq s)).rank := rank_submatrix_le _ f_row g_col
          -- Combine Steps A, D, E, F
          calc (flatten (pt (Nq s))).rank
              ≤ k s * r_s + (flatten (pt ω)).rank := hupper
            _ ≤ k s * r_s + k s * (flatten ω).rank := Nat.add_le_add_left hIH_ω _
            _ = k s * (r_s + (flatten ω).rank) := (Nat.mul_add _ _ _).symm
            _ ≤ k s * (flatten (Nq s)).rank := Nat.mul_le_mul_left _ hlower
            _ ≤ k s * (flatten N).rank := Nat.mul_le_mul_left _ hNq_le_N
      _ = (∑ s : Fin p, k s) * (flatten N).rank := (Finset.sum_mul _ _ _).symm
      _ ≤ schmidtRank N * (flatten N).rank := Nat.mul_le_mul_right _ hsum_k_le

end OMA.MO294900

open scoped Kronecker in
theorem OMA.solution : type_of% @OMA.S_mo_294900.main := by
  intro d n r _ _ _ A B
  let M : Fin d → Fin d → Matrix (Fin n) (Fin n) ℂ :=
    fun j k => ∑ i : Fin r, A i j k • B i
  have hM : OMA.MO294900.flatten M = ∑ i : Fin r, A i ⊗ₖ B i := by
    ext ⟨j, p⟩ ⟨k, q⟩
    simp [OMA.MO294900.flatten, M, Matrix.sum_apply, Matrix.kroneckerMap_apply]
  have hMpt : OMA.MO294900.flatten (OMA.MO294900.pt M) = ∑ i : Fin r, A i ⊗ₖ (B i).transpose := by
    ext ⟨j, q⟩ ⟨k, p⟩
    simp [OMA.MO294900.flatten, OMA.MO294900.pt, M, Matrix.sum_apply, Matrix.kroneckerMap_apply]
  have hsr : OMA.MO294900.schmidtRank M ≤ r := by
    have hle : OMA.MO294900.blockSpan M ≤ Submodule.span ℂ (Set.range B) := by
      rw [OMA.MO294900.blockSpan, Submodule.span_le]
      rintro _ ⟨⟨j, k⟩, rfl⟩
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    calc OMA.MO294900.schmidtRank M
        ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range B)) := Submodule.finrank_mono hle
      _ ≤ (Set.range B).toFinset.card := finrank_span_le_card _
      _ ≤ Finset.univ.card := by
          rw [Set.toFinset_range]; exact Finset.card_image_le
      _ = r := by simp
  rw [← hM, ← hMpt]
  exact (OMA.MO294900.rank_pt_le d M).trans (Nat.mul_le_mul_right _ hsr)
