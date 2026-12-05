import OMAReductions.R_Erdos101_erdos_101_R5_H2_R2_H1_R2

-- Step Erdos101.erdos_101.R5.H2.R2.H1.R2.H2: hypothesis H2 of reduction Erdos101.erdos_101.R5.H2.R2.H1.R2
-- Credit: @tarnhold

private abbrev MonIdx (d : ℕ) :=
  {e : Fin (d + 1) × Fin (d + 1) // e.1.val + e.2.val ≤ d}

private lemma card_monIdx (d : ℕ) : Fintype.card (MonIdx d) = (d + 2).choose 2 := by
  classical
  induction d with
  | zero =>
    have h1 : Fintype.card (MonIdx 0) = 1 := by
      refine Fintype.card_eq_one_iff.mpr ⟨⟨(0, 0), by simp⟩, ?_⟩
      rintro ⟨⟨a, b⟩, _⟩
      ext <;> simp [Fin.eq_zero]
    rw [h1]
    decide
  | succ d ih =>
    let S : Finset (Fin (d + 2) × Fin (d + 2)) :=
      Finset.univ.filter (fun e => e.1.val + e.2.val ≤ d + 1)
    let S1 : Finset (Fin (d + 2) × Fin (d + 2)) :=
      Finset.univ.filter (fun e => e.1.val + e.2.val ≤ d)
    let S2 : Finset (Fin (d + 2) × Fin (d + 2)) :=
      Finset.univ.filter (fun e => e.1.val + e.2.val = d + 1)
    have hcardS : Fintype.card (MonIdx (d + 1)) = S.card := by
      simpa [MonIdx, S] using Fintype.card_subtype (fun e : Fin (d + 2) × Fin (d + 2) => e.1.val + e.2.val ≤ d + 1)
    have hunion : S = S1 ∪ S2 := by
      ext e
      simp only [S, S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      omega
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      have h1 := (Finset.mem_filter.mp he1).2
      have h2 := (Finset.mem_filter.mp he2).2
      omega
    have hS1 : S1.card = Fintype.card (MonIdx d) := by
      rw [Fintype.card_subtype]
      refine Finset.card_bij (fun e he =>
        (⟨e.1.val, by have := (Finset.mem_filter.mp he).2; omega⟩,
         ⟨e.2.val, by have := (Finset.mem_filter.mp he).2; omega⟩)) ?_ ?_ ?_
      · intro e he
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
      · intro e1 _ e2 _ h12
        have h1 : e1.1.val = e2.1.val := congrArg (fun p : Fin (d + 1) × Fin (d + 1) => p.1.val) h12
        have h2 : e1.2.val = e2.2.val := congrArg (fun p : Fin (d + 1) × Fin (d + 1) => p.2.val) h12
        exact Prod.ext (Fin.ext h1) (Fin.ext h2)
      · intro e he
        have hle := (Finset.mem_filter.mp he).2
        refine ⟨(⟨e.1.val, by omega⟩, ⟨e.2.val, by omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, ?_⟩
        exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)
    have hS2 : S2.card = d + 2 := by
      have hbij : S2.card = (Finset.univ : Finset (Fin (d + 2))).card := by
        refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro e1 he1 e2 he2 h12
          have h1 := (Finset.mem_filter.mp he1).2
          have h2 := (Finset.mem_filter.mp he2).2
          have hv1 : e1.1.val = e2.1.val := congrArg Fin.val h12
          exact Prod.ext h12 (Fin.ext (by omega))
        · intro i _
          refine ⟨(i, ⟨d + 1 - i.val, by omega⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
      simpa using hbij
    rw [hcardS, hunion, Finset.card_union_of_disjoint hdisj, hS1, ih, hS2]
    have hch : (d + 1 + 2).choose 2 = (d + 2).choose 2 + (d + 2).choose 1 := by
      rw [show d + 1 + 2 = (d + 2) + 1 by omega, Nat.choose_succ_succ, add_comm]
    rw [hch, Nat.choose_one_right]

private lemma exists_nonzero_annihilator_r5 {ι : Type} [DecidableEq ι] [Fintype ι]
    (U : Submodule ℝ (ι → ℝ)) (hU : Module.finrank ℝ U < Fintype.card ι) :
    ∃ w : ι → ℝ, w ≠ 0 ∧ ∀ x ∈ U, ∑ j : ι, w j * x j = 0 := by
  have htop : U ≠ ⊤ := by
    intro h
    rw [h, finrank_top, Module.finrank_pi] at hU
    exact lt_irrefl _ hU
  have : Nontrivial ((ι → ℝ) ⧸ U) := Submodule.Quotient.nontrivial_iff.mpr htop
  let b := Module.Basis.ofVectorSpace ℝ ((ι → ℝ) ⧸ U)
  have hne : Nonempty (Module.Basis.ofVectorSpaceIndex ℝ ((ι → ℝ) ⧸ U)) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hsub : Subsingleton ((ι → ℝ) ⧸ U) := b.repr.toEquiv.subsingleton
    exact false_of_nontrivial_of_subsingleton ((ι → ℝ) ⧸ U)
  let i0 := Classical.arbitrary (Module.Basis.ofVectorSpaceIndex ℝ ((ι → ℝ) ⧸ U))
  let φ : (ι → ℝ) →ₗ[ℝ] ℝ := (b.coord i0).comp U.mkQ
  let w : ι → ℝ := fun j => φ (Pi.single j 1)
  have hφ_eq : ∀ x : ι → ℝ, φ x = ∑ j : ι, w j * x j := by
    intro x
    have hx : x = ∑ j : ι, x j • Pi.single j (1 : ℝ) := by
      ext k
      simp [Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hw_ne : w ≠ 0 := by
    intro hw0
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective U (b i0)
    have h1 : φ y = 1 := by
      change b.coord i0 (Submodule.Quotient.mk y) = 1
      rw [hy, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
    have h0 : φ y = 0 := by
      rw [hφ_eq, hw0]
      simp
    linarith
  refine ⟨w, hw_ne, ?_⟩
  intro x hxU
  rw [← hφ_eq]
  change b.coord i0 (U.mkQ x) = 0
  rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hxU, map_zero]

private lemma linearIndependent_of_prefix_not_mem_r5 {ι : Type} {m : ℕ}
    (v : Fin m → (ι → ℝ))
    (hstep : ∀ r : Fin m,
      v r ∉ Submodule.span ℝ (Set.range (fun j : Fin r.val => v ⟨j.val, lt_trans j.isLt r.isLt⟩))) :
    LinearIndependent ℝ v := by
  have haux : ∀ (k : ℕ) (hk : k ≤ m),
      LinearIndependent ℝ (fun j : Fin k => v ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact linearIndependent_empty_type
    | succ k ih =>
      intro hk
      have hk' : k ≤ m := Nat.le_of_succ_le hk
      have hprev := ih hk'
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsum :
          (∑ j : Fin k, g j.castSucc • v ⟨j.val, lt_of_lt_of_le j.isLt hk'⟩) +
            g (Fin.last k) • v ⟨k, hk⟩ = 0 := by
        simpa [Fin.sum_univ_castSucc] using hg
      have hlast0 : g (Fin.last k) = 0 := by
        by_contra hne
        have hmem : v ⟨k, hk⟩ ∈
            Submodule.span ℝ (Set.range (fun j : Fin k => v ⟨j.val, lt_of_lt_of_le j.isLt hk'⟩)) := by
          have h1 : g (Fin.last k) • v ⟨k, hk⟩ =
              -(∑ j : Fin k, g j.castSucc • v ⟨j.val, lt_of_lt_of_le j.isLt hk'⟩) :=
            eq_neg_of_add_eq_zero_right hsum
          have heq : v ⟨k, hk⟩ =
              -(g (Fin.last k))⁻¹ • (∑ j : Fin k, g j.castSucc • v ⟨j.val, lt_of_lt_of_le j.isLt hk'⟩) := by
            calc
              v ⟨k, hk⟩ = (g (Fin.last k))⁻¹ • (g (Fin.last k) • v ⟨k, hk⟩) := by
                rw [inv_smul_smul₀ hne]
              _ = (g (Fin.last k))⁻¹ • (-(∑ j : Fin k, g j.castSucc • v ⟨j.val, lt_of_lt_of_le j.isLt hk'⟩)) := by
                rw [h1]
              _ = -(g (Fin.last k))⁻¹ • (∑ j : Fin k, g j.castSucc • v ⟨j.val, lt_of_lt_of_le j.isLt hk'⟩) := by
                rw [smul_neg, neg_smul]
          rw [heq]
          apply Submodule.smul_mem
          apply Submodule.sum_mem
          intro j _
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        exact hstep ⟨k, hk⟩ hmem
      have hsum0 : ∑ j : Fin k, g j.castSucc • v ⟨j.val, lt_of_lt_of_le j.isLt hk'⟩ = 0 := by
        simpa [hlast0] using hsum
      have hinit0 := Fintype.linearIndependent_iff.mp hprev (fun j => g j.castSucc) hsum0
      intro i
      refine Fin.lastCases hlast0 hinit0 i
  exact haux m le_rfl

private lemma realize_deg_poly {d : ℕ} (w : MonIdx d → ℝ) (hw : w ≠ 0) :
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      ∀ p : EuclideanSpace ℝ (Fin 2),
        MvPolynomial.eval (fun i => p i) F =
          ∑ j : MonIdx d, w j * (p 0 ^ j.val.1.val * p 1 ^ j.val.2.val) := by
  classical
  let e : MonIdx d → (Fin 2 →₀ ℕ) := fun j =>
    Finsupp.equivFunOnFinite.symm ![j.val.1.val, j.val.2.val]
  have he (j : MonIdx d) : e j 0 = j.val.1.val ∧ e j 1 = j.val.2.val := by
    simp [e]
  have hinj : Function.Injective e := by
    intro j l h
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext
    · simp only [← (he j).1, ← (he l).1, h]
    · simp only [← (he j).2, ← (he l).2, h]
  let F : MvPolynomial (Fin 2) ℝ := ∑ j : MonIdx d, MvPolynomial.monomial (e j) (w j)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro hz
    apply hw
    funext j
    have h := congrArg (MvPolynomial.coeff (e j)) hz
    simpa [F, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hinj.eq_iff] using h
  · apply MvPolynomial.totalDegree_finsetSum_le
    intro j _
    apply (MvPolynomial.totalDegree_monomial_le _ _).trans
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Fin.sum_univ_two, id_eq, (he j).1, (he j).2]
    exact j.property
  · intro p
    simp only [F, map_sum, MvPolynomial.eval_monomial]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finsupp.prod_fintype _ _ (by simp)]
    simp only [Fin.prod_univ_two, (he j).1, (he j).2]

private lemma not_linInd_of_vanishing_poly {d m : ℕ} (hm : m = Fintype.card (MonIdx d))
    (x : Fin m → EuclideanSpace ℝ (Fin 2))
    (F : MvPolynomial (Fin 2) ℝ) (hFne : F ≠ 0) (hFdeg : F.totalDegree ≤ d)
    (hFvan : ∀ i : Fin m, MvPolynomial.eval (fun j => (x i) j) F = 0) :
    ¬ LinearIndependent ℝ (fun i : Fin m => fun e : MonIdx d =>
      (x i 0) ^ e.val.1.val * (x i 1) ^ e.val.2.val) := by
  classical
  let eMap : MonIdx d → (Fin 2 →₀ ℕ) := fun j =>
    Finsupp.equivFunOnFinite.symm ![j.val.1.val, j.val.2.val]
  have heMap (j : MonIdx d) : eMap j 0 = j.val.1.val ∧ eMap j 1 = j.val.2.val := by
    simp [eMap]
  have heInj : Function.Injective eMap := by
    intro j l h
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext
    · simp only [← (heMap j).1, ← (heMap l).1, h]
    · simp only [← (heMap j).2, ← (heMap l).2, h]
  let w : MonIdx d → ℝ := fun j => MvPolynomial.coeff (eMap j) F
  let φ : (MonIdx d → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u => ∑ j : MonIdx d, w j * u j
      map_add' := fun u1 u2 => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u => by simp [Finset.mul_sum]; congr; ext j; ring }
  have hφ_ne_top : LinearMap.ker φ ≠ ⊤ := by
    have hsup : F.support.Nonempty := MvPolynomial.support_nonempty.mpr hFne
    obtain ⟨s, hs⟩ := hsup
    have hs_deg : s 0 + s 1 ≤ d := by
      have h1 : s.sum (fun _ k => k) ≤ F.totalDegree := MvPolynomial.le_totalDegree hs
      rw [Finsupp.sum_fintype _ _ (by simp)] at h1
      simp only [Fin.sum_univ_two, id_eq] at h1
      omega
    let j0 : MonIdx d := ⟨(⟨s 0, by omega⟩, ⟨s 1, by omega⟩), hs_deg⟩
    have hj0_eq : eMap j0 = s := by
      ext k
      fin_cases k
      · exact (heMap j0).1
      · exact (heMap j0).2
    have hwj0 : w j0 ≠ 0 := by
      dsimp [w]
      rw [hj0_eq]
      exact MvPolynomial.mem_support_iff.mp hs
    intro htop
    have hmem : Pi.single j0 (1 : ℝ) ∈ LinearMap.ker φ := by rw [htop]; trivial
    have hval : φ (Pi.single j0 (1 : ℝ)) = 0 := hmem
    have hval' : φ (Pi.single j0 (1 : ℝ)) = w j0 := by
      simp [φ, Pi.single_apply]
    exact hwj0 (hval'.symm.trans hval)
  have hker_lt : Module.finrank ℝ (LinearMap.ker φ) < Fintype.card (MonIdx d) := by
    have hlt := Submodule.finrank_lt hφ_ne_top
    simpa [Module.finrank_pi] using hlt
  have hmem_ker : ∀ i : Fin m,
      (fun j : MonIdx d => (x i 0) ^ j.val.1.val * (x i 1) ^ j.val.2.val) ∈ LinearMap.ker φ := by
    intro i
    change ∑ j : MonIdx d, w j * ((x i 0) ^ j.val.1.val * (x i 1) ^ j.val.2.val) = 0
    have heval : MvPolynomial.eval (fun k => (x i) k) F =
        ∑ j : MonIdx d, w j * ((x i 0) ^ j.val.1.val * (x i 1) ^ j.val.2.val) := by
      rw [MvPolynomial.eval_eq']
      have hsub : F.support ⊆ Finset.univ.image eMap := by
        intro s hs
        have hs_deg : s 0 + s 1 ≤ d := by
          have h1 : s.sum (fun _ k => k) ≤ F.totalDegree := MvPolynomial.le_totalDegree hs
          rw [Finsupp.sum_fintype _ _ (by simp)] at h1
          simp only [Fin.sum_univ_two, id_eq] at h1
          omega
        let j0 : MonIdx d := ⟨(⟨s 0, by omega⟩, ⟨s 1, by omega⟩), hs_deg⟩
        refine Finset.mem_image.mpr ⟨j0, Finset.mem_univ _, ?_⟩
        ext k
        fin_cases k
        · exact (heMap j0).1
        · exact (heMap j0).2
      rw [Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun a _ b _ hab => heInj hab)]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [w]
        congr 1
        rw [Fin.prod_univ_two, (heMap j).1, (heMap j).2]
      · intro s _ hsnot
        have hc0 : MvPolynomial.coeff s F = 0 := MvPolynomial.notMem_support_iff.mp hsnot
        simp [hc0]
    rw [← heval]
    exact hFvan i
  intro hind
  let v : Fin m → (MonIdx d → ℝ) := fun i j => (x i 0) ^ j.val.1.val * (x i 1) ^ j.val.2.val
  have hle : Submodule.span ℝ (Set.range v) ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hmem_ker i
  have hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = m := by
    rw [finrank_span_eq_card hind, Fintype.card_fin]
  have hmono := Submodule.finrank_mono hle
  omega

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R2_H1_R2.H2 := by
  classical
  dsimp only [OMA.R_Erdos101_erdos_101_R5_H2_R2_H1_R2.H2]
  intro d β hβ S hSne hbad
  let m : ℕ := (d + 2).choose 2
  have hm_eq : m = Fintype.card (MonIdx d) := (card_monIdx d).symm
  have hm_pos : 0 < m := by
    dsimp [m]
    exact Nat.choose_pos (by omega)
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hSpos : 0 < S.card := Finset.card_pos.mpr hSne
  let v : EuclideanSpace ℝ (Fin 2) → (MonIdx d → ℝ) := fun p e =>
    (p 0) ^ e.val.1.val * (p 1) ^ e.val.2.val
  let BadP : Finset (Fin m → ↥S) :=
    Finset.univ.filter (fun x : Fin m → ↥S =>
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        ∀ i, MvPolynomial.eval (fun j => (x i).val j) F = 0)
  let BadF : Finset (Fin m → ↥S) :=
    Finset.univ.filter (fun x : Fin m → ↥S =>
      ¬ LinearIndependent ℝ (fun i : Fin m => v (x i).val))
  have hBad_sub : BadP ⊆ BadF := by
    intro x hx
    obtain ⟨F, hFne, hFdeg, hFvan⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      not_linInd_of_vanishing_poly hm_eq (fun i => (x i).val) F hFne hFdeg hFvan⟩
  let BadAt : Fin m → Finset (Fin m → ↥S) := fun r =>
    Finset.univ.filter (fun x : Fin m → ↥S =>
      v (x r).val ∈ Submodule.span ℝ (Set.range (fun j : Fin r.val =>
        v (x ⟨j.val, lt_trans j.isLt r.isLt⟩).val)))
  have hcover : BadF ⊆ Finset.univ.biUnion BadAt := by
    intro x hx
    by_contra hnot
    simp only [BadAt, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, not_exists] at hnot
    have hind := linearIndependent_of_prefix_not_mem_r5 (fun i : Fin m => v (x i).val) hnot
    exact (Finset.mem_filter.mp hx).2 hind
  have hsum_r : β * (S.card : ℝ) ^ m ≤ ∑ r : Fin m, ((BadAt r).card : ℝ) := by
    have hleN : BadP.card ≤ ∑ r : Fin m, (BadAt r).card :=
      (Finset.card_le_card (hBad_sub.trans hcover)).trans Finset.card_biUnion_le
    have hleR : (BadP.card : ℝ) ≤ ∑ r : Fin m, ((BadAt r).card : ℝ) := by exact_mod_cast hleN
    exact hbad.trans hleR
  obtain ⟨r, _, hr_bd⟩ : ∃ r ∈ (Finset.univ : Finset (Fin m)),
      (β / (m : ℝ)) * (S.card : ℝ) ^ m ≤ ((BadAt r).card : ℝ) := by
    by_contra hno
    push Not at hno
    have hlt : (∑ r : Fin m, ((BadAt r).card : ℝ)) <
        ∑ _r : Fin m, (β / (m : ℝ)) * (S.card : ℝ) ^ m :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun r hr => hno r hr)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    have hring : (m : ℝ) * ((β / (m : ℝ)) * (S.card : ℝ) ^ m) = β * (S.card : ℝ) ^ m := by
      field_simp
    linarith
  let Other := {k : Fin m // k ≠ r} → ↥S
  let combine : Other × ↥S → (Fin m → ↥S) := fun ⟨o, b⟩ k =>
    if h : k = r then b else o ⟨k, h⟩
  let split : (Fin m → ↥S) → Other × ↥S := fun x =>
    (fun k => x k.val, x r)
  have hcombine_split : ∀ x, combine (split x) = x := by
    intro x
    funext k
    dsimp [combine, split]
    split_ifs with h
    · subst h; rfl
    · rfl
  have hsplit_combine : ∀ y, split (combine y) = y := by
    rintro ⟨o, b⟩
    apply Prod.ext
    · funext k
      dsimp [combine, split]
      rw [dif_neg k.property]
    · dsimp [combine, split]
      rw [dif_pos rfl]
  let subOf : Other → Submodule ℝ (MonIdx d → ℝ) := fun o =>
    Submodule.span ℝ (Set.range (fun j : Fin r.val =>
      v (o ⟨⟨j.val, lt_trans j.isLt r.isLt⟩, fun h =>
        (ne_of_lt j.isLt) (congrArg Fin.val h)⟩).val))
  let goodS : Other → Finset (EuclideanSpace ℝ (Fin 2)) := fun o =>
    S.filter (fun p => v p ∈ subOf o)
  have hBadAt_sum : (BadAt r).card = ∑ o : Other, (goodS o).card := by
    have h1 : (BadAt r).card =
        ((Finset.univ : Finset (Other × ↥S)).filter (fun y =>
          v y.2.val ∈ subOf y.1)).card := by
      refine Finset.card_bij (fun x _ => split x) ?_ ?_ ?_
      · intro x hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact (Finset.mem_filter.mp hx).2
      · intro x1 _ x2 _ h12
        rw [← hcombine_split x1, ← hcombine_split x2, h12]
      · intro y hy
        refine ⟨combine y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hsplit_combine y⟩
        have hy' := (Finset.mem_filter.mp hy).2
        have hpref : (fun j : Fin r.val => v (combine y ⟨j.val, lt_trans j.isLt r.isLt⟩).val) =
            (fun j : Fin r.val => v (y.1 ⟨⟨j.val, lt_trans j.isLt r.isLt⟩, fun h =>
              (ne_of_lt j.isLt) (congrArg Fin.val h)⟩).val) := by
          funext j
          dsimp [combine]
          have hne : (⟨j.val, lt_trans j.isLt r.isLt⟩ : Fin m) ≠ r := fun h =>
            (ne_of_lt j.isLt) (congrArg Fin.val h)
          rw [dif_neg hne]
        have htr : combine y r = y.2 := by simp [combine]
        simpa [subOf, hpref, htr] using hy'
    rw [h1]
    have h2 : ((Finset.univ : Finset (Other × ↥S)).filter (fun y =>
        v y.2.val ∈ subOf y.1)).card =
        ∑ o : Other, ((Finset.univ : Finset ↥S).filter (fun b =>
          v b.val ∈ subOf o)).card := by
      rw [← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [Finset.card_filter]
    rw [h2]
    refine Finset.sum_congr rfl fun o _ => ?_
    refine Finset.card_bij (fun b _ => b.val) ?_ ?_ ?_
    · intro b hb
      exact Finset.mem_filter.mpr ⟨b.property, (Finset.mem_filter.mp hb).2⟩
    · intro b1 _ b2 _ h12
      exact Subtype.ext h12
    · intro p hp
      obtain ⟨hpS, hpv⟩ := Finset.mem_filter.mp hp
      exact ⟨⟨p, hpS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpv⟩, rfl⟩
  have hOther_card : Fintype.card Other = S.card ^ (m - 1) := by
    have hc : Fintype.card {k : Fin m // k ≠ r} = m - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    rw [Fintype.card_fun, hc, Fintype.card_coe]
  have hOther_ne : (Finset.univ : Finset Other).Nonempty := by
    have : Nonempty ↥S := ⟨⟨Classical.choose hSne, Classical.choose_spec hSne⟩⟩
    exact Finset.univ_nonempty
  obtain ⟨o, _, ho_bd⟩ : ∃ o ∈ (Finset.univ : Finset Other),
      (β / (m : ℝ)) * (S.card : ℝ) ≤ ((goodS o).card : ℝ) := by
    by_contra hno
    push Not at hno
    have hlt : (∑ o : Other, ((goodS o).card : ℝ)) <
        ∑ _o : Other, (β / (m : ℝ)) * (S.card : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hOther_ne (fun o ho => hno o ho)
    rw [Finset.sum_const, Finset.card_univ, hOther_card, nsmul_eq_mul] at hlt
    have hpow : ((S.card ^ (m - 1) : ℕ) : ℝ) * ((β / (m : ℝ)) * (S.card : ℝ)) =
        (β / (m : ℝ)) * (S.card : ℝ) ^ m := by
      push_cast
      have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
      calc
        (S.card : ℝ) ^ (m - 1) * ((β / (m : ℝ)) * (S.card : ℝ))
            = (β / (m : ℝ)) * ((S.card : ℝ) ^ (m - 1) * (S.card : ℝ)) := by ring
        _ = (β / (m : ℝ)) * (S.card : ℝ) ^ (m - 1 + 1) := by rw [pow_succ]
        _ = (β / (m : ℝ)) * (S.card : ℝ) ^ m := by rw [hm1]
    have hBadAtR : ((BadAt r).card : ℝ) = ∑ o : Other, ((goodS o).card : ℝ) := by
      exact_mod_cast hBadAt_sum
    linarith
  have hfinrank : Module.finrank ℝ (subOf o) < Fintype.card (MonIdx d) := by
    have hle : Module.finrank ℝ (subOf o) ≤ r.val := by
      calc
        Module.finrank ℝ (subOf o) ≤ (Set.range _).toFinset.card := finrank_span_le_card _
        _ = (Finset.univ.image _).card := by rw [Set.toFinset_range]
        _ ≤ (Finset.univ : Finset (Fin r.val)).card := Finset.card_image_le
        _ = r.val := by simp
    rw [← hm_eq]
    exact lt_of_le_of_lt hle r.isLt
  obtain ⟨w, hw_ne, hw_ann⟩ := exists_nonzero_annihilator_r5 (subOf o) hfinrank
  obtain ⟨F, hF_ne, hF_deg, hF_eval⟩ := realize_deg_poly w hw_ne
  refine ⟨F, hF_ne, hF_deg, ?_⟩
  have hsub : goodS o ⊆ S.filter (fun p => MvPolynomial.eval (fun j => p j) F = 0) := by
    intro p hp
    obtain ⟨hpS, hpv⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hpS, ?_⟩
    rw [hF_eval p]
    exact hw_ann (v p) hpv
  have hcard_le : ((goodS o).card : ℝ) ≤
      ((S.filter (fun p => MvPolynomial.eval (fun j => p j) F = 0)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact ho_bd.trans hcard_le
