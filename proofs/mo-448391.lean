import OMAStatements.S_mo_448391

/-!
# Borel Measurable Selection of Matrix Eigenvalues (MO 448391)

We order `ℂ` lexicographically via `key z := toLex (z.re, z.im)` and let `D ⊆ Fin n → ℂ` be the
cone of nondecreasing `n`-tuples. Writing `D` as a countable union of compact subsets `K R c`,
the Vieta coefficient map `vieta : (Fin n → ℂ) → (Fin n → ℂ)` is continuous and injective on `D`.
Every complex matrix `A` has a sorted eigenvalue tuple `eig A ∈ D` whose monic factor product
equals `A.charpoly`, so for every closed set `U`, `eig ⁻¹' U` is the preimage under the continuous
map `A ↦ (A.charpoly.coeff k)_{k < n}` of `⋃ R c, vieta '' (K R c ∩ U)`, a countable union of
compact (hence closed) subsets of `Fin n → ℂ`.
-/

namespace Mo448391Proof

private def key (z : ℂ) : ℝ ×ₗ ℝ := toLex (z.re, z.im)

private lemma key_inj : Function.Injective key := by
  intro a b h
  have h' : (a.re, a.im) = (b.re, b.im) := by simpa [key] using h
  exact Complex.ext (congrArg Prod.fst h') (congrArg Prod.snd h')

private def D (n : ℕ) : Set (Fin n → ℂ) :=
  {z | Monotone (fun i => key (z i))}

private abbrev Choice (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2} → Option ℕ

private def K (n : ℕ) (R : ℕ) (c : Choice n) : Set (Fin n → ℂ) :=
  {z | (∀ i, ‖z i‖ ≤ (R : ℝ)) ∧ ∀ p : {p : Fin n × Fin n // p.1 < p.2},
    match c p with
    | none => (z p.1.1).re = (z p.1.2).re ∧ (z p.1.1).im ≤ (z p.1.2).im
    | some k => (z p.1.1).re + 1 / ((k : ℝ) + 1) ≤ (z p.1.2).re}

private lemma K_subset_D (n : ℕ) (R : ℕ) (c : Choice n) : K n R c ⊆ D n := by
  intro z hz i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hp := hz.2 ⟨(i, j), hlt⟩
    cases hcp : c ⟨(i, j), hlt⟩ with
    | none =>
      rw [hcp] at hp
      exact Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨hp.1, hp.2⟩)
    | some k =>
      rw [hcp] at hp
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hre : (z i).re < (z j).re := by linarith
      exact Prod.Lex.toLex_le_toLex.mpr (Or.inl hre)

private lemma D_subset_iUnion_K (n : ℕ) : D n ⊆ ⋃ (R : ℕ) (c : Choice n), K n R c := by
  intro z hz
  have hR : ∃ R : ℕ, ∀ i : Fin n, ‖z i‖ ≤ (R : ℝ) := by
    rcases (Finset.univ : Finset (Fin n)).eq_empty_or_nonempty with h0 | hne
    · refine ⟨0, fun i => ?_⟩
      exfalso
      have : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
      rw [h0] at this
      exact Finset.notMem_empty i this
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => ‖z i‖) hne
      obtain ⟨R, hR⟩ := exists_nat_ge ‖z i₀‖
      exact ⟨R, fun i => (hi₀ i (Finset.mem_univ i)).trans hR⟩
  obtain ⟨R, hR⟩ := hR
  have hchoice : ∀ p : {p : Fin n × Fin n // p.1 < p.2},
      ∃ o : Option ℕ, match o with
        | none => (z p.1.1).re = (z p.1.2).re ∧ (z p.1.1).im ≤ (z p.1.2).im
        | some k => (z p.1.1).re + 1 / ((k : ℝ) + 1) ≤ (z p.1.2).re := by
    rintro ⟨⟨i, j⟩, hij⟩
    have hle := Prod.Lex.toLex_le_toLex.mp (hz hij.le)
    rcases hle with hlt | ⟨heq, him⟩
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      refine ⟨some k, ?_⟩
      linarith
    · exact ⟨none, heq, him⟩
  choose c hc using hchoice
  exact Set.mem_iUnion.mpr ⟨R, Set.mem_iUnion.mpr ⟨c, hR, hc⟩⟩

private lemma isCompact_K (n : ℕ) (R : ℕ) (c : Choice n) : IsCompact (K n R c) := by
  have hsub : K n R c ⊆ Set.pi Set.univ (fun _ : Fin n => Metric.closedBall (0 : ℂ) R) := by
    intro z hz i _
    simpa [Metric.mem_closedBall, dist_zero_right] using hz.1 i
  have hcomp : IsCompact (Set.pi Set.univ (fun _ : Fin n => Metric.closedBall (0 : ℂ) R)) :=
    isCompact_univ_pi fun _ => isCompact_closedBall 0 R
  have hclosed : IsClosed (K n R c) := by
    have h1 : IsClosed {z : Fin n → ℂ | ∀ i, ‖z i‖ ≤ (R : ℝ)} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun i =>
        isClosed_le (continuous_norm.comp (continuous_apply i)) continuous_const
    have h2 : IsClosed {z : Fin n → ℂ | ∀ p : {p : Fin n × Fin n // p.1 < p.2},
        match c p with
        | none => (z p.1.1).re = (z p.1.2).re ∧ (z p.1.1).im ≤ (z p.1.2).im
        | some k => (z p.1.1).re + 1 / ((k : ℝ) + 1) ≤ (z p.1.2).re} := by
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun p => ?_
      cases c p with
      | none =>
        refine (isClosed_eq (Complex.continuous_re.comp (continuous_apply p.1.1))
          (Complex.continuous_re.comp (continuous_apply p.1.2))).inter ?_
        exact isClosed_le (Complex.continuous_im.comp (continuous_apply p.1.1))
          (Complex.continuous_im.comp (continuous_apply p.1.2))
      | some k =>
        exact isClosed_le
          ((Complex.continuous_re.comp (continuous_apply p.1.1)).add continuous_const)
          (Complex.continuous_re.comp (continuous_apply p.1.2))
    exact h1.inter h2
  exact hcomp.of_isClosed_subset hclosed hsub

private lemma continuous_finset_prod_coeff {X : Type*} [TopologicalSpace X]
    {ι : Type*} (s : Finset ι) (P : ι → X → Polynomial ℂ)
    (hP : ∀ i ∈ s, ∀ k : ℕ, Continuous (fun x => (P i x).coeff k)) :
    ∀ k : ℕ, Continuous (fun x => (∏ i ∈ s, P i x).coeff k) := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro k
    simp [continuous_const]
  | @insert a s ha ih =>
    intro k
    have hprod : (fun x => (∏ i ∈ insert a s, P i x).coeff k) =
        fun x => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          (P a x).coeff p.1 * (∏ i ∈ s, P i x).coeff p.2 := by
      ext x
      rw [Finset.prod_insert ha, Polynomial.coeff_mul]
    rw [hprod]
    refine continuous_finsetSum _ fun p _ => ?_
    exact (hP a (Finset.mem_insert_self a s) p.1).mul
      (ih (fun i hi m => hP i (Finset.mem_insert_of_mem hi) m) p.2)

private noncomputable def vieta (n : ℕ) (z : Fin n → ℂ) : Fin n → ℂ :=
  fun k => (∏ i : Fin n, (Polynomial.X - Polynomial.C (z i))).coeff k

private lemma continuous_vieta (n : ℕ) : Continuous (vieta n) := by
  refine continuous_pi fun k => ?_
  refine continuous_finset_prod_coeff Finset.univ
    (fun (i : Fin n) (z : Fin n → ℂ) => Polynomial.X - Polynomial.C (z i)) (fun i _ m => ?_) k
  have hcoeff : (fun z : Fin n → ℂ => (Polynomial.X - Polynomial.C (z i)).coeff m) =
      fun z : Fin n → ℂ => (if 1 = m then (1 : ℂ) else 0) - (if m = 0 then z i else 0) := by
    ext z
    rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
  rw [hcoeff]
  refine continuous_const.sub ?_
  split_ifs
  · exact continuous_apply i
  · exact continuous_const

private lemma vieta_injOn (n : ℕ) : Set.InjOn (vieta n) (D n) := by
  intro z₁ hz₁ z₂ hz₂ hEq
  let P : (Fin n → ℂ) → Polynomial ℂ := fun z => ∏ i : Fin n, (Polynomial.X - Polynomial.C (z i))
  have hmonic : ∀ z, (P z).Monic := fun z =>
    Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (z i)
  have hdeg : ∀ z, (P z).natDegree = n := fun z => by
    dsimp [P]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (z i)]
    simp
  have hP : P z₁ = P z₂ := by
    ext k
    rcases lt_trichotomy k n with hlt | hkeq | hgt
    · exact congrFun hEq ⟨k, hlt⟩
    · subst k
      calc
        (P z₁).coeff n = (P z₁).leadingCoeff := by rw [← hdeg z₁]; rfl
        _ = 1 := (hmonic z₁).leadingCoeff
        _ = (P z₂).leadingCoeff := (hmonic z₂).leadingCoeff.symm
        _ = (P z₂).coeff n := by rw [← hdeg z₂]; rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hdeg z₁).symm ▸ hgt),
        Polynomial.coeff_eq_zero_of_natDegree_lt ((hdeg z₂).symm ▸ hgt)]
  have hroots : ∀ z, (P z).roots = Finset.univ.val.map z := fun z => by
    have hprod : (P z).roots = ∑ i : Fin n, (Polynomial.X - Polynomial.C (z i)).roots := by
      apply Polynomial.roots_prod
      exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero (z i)
    rw [hprod]
    simp only [Polynomial.roots_X_sub_C]
    have hsum : (∑ i : Fin n, ({z i} : Multiset ℂ)) =
        ((Finset.univ.val.map z).map (fun x => ({x} : Multiset ℂ))).sum := by
      rw [Multiset.map_map]
      rfl
    rw [hsum, Multiset.sum_map_singleton]
  have hm : (Finset.univ.val.map z₁).map key = (Finset.univ.val.map z₂).map key := by
    rw [← hroots z₁, ← hroots z₂, hP]
  have hm' : (List.ofFn (fun i => key (z₁ i)) : Multiset (ℝ ×ₗ ℝ)) =
      (List.ofFn (fun i => key (z₂ i)) : Multiset (ℝ ×ₗ ℝ)) := by
    simpa [Multiset.map_map, Function.comp_def, Fin.univ_val_map] using hm
  have hperm : List.Perm (List.ofFn (fun i => key (z₁ i))) (List.ofFn (fun i => key (z₂ i))) :=
    Multiset.coe_eq_coe.mp hm'
  have hs1 : (List.ofFn (fun i => key (z₁ i))).Pairwise (· ≤ ·) :=
    List.pairwise_ofFn.mpr fun i j hij => hz₁ hij.le
  have hs2 : (List.ofFn (fun i => key (z₂ i))).Pairwise (· ≤ ·) :=
    List.pairwise_ofFn.mpr fun i j hij => hz₂ hij.le
  have hlist : List.ofFn (fun i => key (z₁ i)) = List.ofFn (fun i => key (z₂ i)) :=
    hperm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) hs1 hs2
  funext i
  apply key_inj
  have hget := congrArg (fun l : List (ℝ ×ₗ ℝ) => l[i]?) hlist
  simpa using hget

private def keyRel (a b : ℂ) : Prop := key a ≤ key b

private noncomputable instance : DecidableRel keyRel :=
  fun a b => inferInstanceAs (Decidable (key a ≤ key b))
private instance : Std.Antisymm keyRel := ⟨fun _ _ h1 h2 => key_inj (le_antisymm h1 h2)⟩
private instance : IsTrans ℂ keyRel := ⟨fun _ _ _ => le_trans⟩
private instance : Std.Total keyRel := ⟨fun a b => le_total (key a) (key b)⟩

private lemma exists_sorted_roots (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ z ∈ D n, A.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (z i)) := by
  have hsp : A.charpoly.Splits := IsAlgClosed.splits _
  have hmon : A.charpoly.Monic := Matrix.charpoly_monic A
  have hdeg : A.charpoly.natDegree = n := by simp [Matrix.charpoly_natDegree_eq_dim]
  have hcard : A.charpoly.roots.card = n :=
    calc A.charpoly.roots.card = A.charpoly.natDegree := Polynomial.splits_iff_card_roots.mp hsp
      _ = n := hdeg
  let L : List ℂ := A.charpoly.roots.sort keyRel
  have hlen : L.length = n := by
    simpa [L, Multiset.length_sort] using hcard
  let z : Fin n → ℂ := fun i => L[i.1]'(by omega)
  refine ⟨z, ?_, ?_⟩
  · intro i j hij
    have hpair : L.Pairwise keyRel := Multiset.pairwise_sort _ _
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hpair i.1 j.1 (by omega) (by omega) hlt
  · have hEq : A.charpoly = (A.charpoly.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod := by
      have h1 := hsp.eq_prod_roots
      rw [hmon.leadingCoeff, map_one, one_mul] at h1
      exact h1
    have hLperm : (L : Multiset ℂ) = A.charpoly.roots := Multiset.sort_eq A.charpoly.roots keyRel
    have hLprod : (L.map (fun a => Polynomial.X - Polynomial.C a)).prod =
        ∏ i : Fin n, (Polynomial.X - Polynomial.C (z i)) := by
      have hLofFn : L = List.ofFn z := by
        apply List.ext_getElem
        · simp [hlen]
        · intro k hk1 hk2
          simp [z]
      rw [hLofFn, List.map_ofFn, List.prod_ofFn]
      rfl
    rw [hEq, ← hLperm, Multiset.map_coe, Multiset.prod_coe, hLprod]

private lemma continuous_charpoly_coeff (n : ℕ) (k : ℕ) :
    Continuous (fun A : Matrix (Fin n) (Fin n) ℂ => A.charpoly.coeff k) := by
  have hchar : (fun A : Matrix (Fin n) (Fin n) ℂ => A.charpoly.coeff k) =
      fun A => ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          (∏ i : Fin n, Matrix.charmatrix A (σ i) i).coeff k := by
    ext A
    rw [Matrix.charpoly, Matrix.det_apply']
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul]
  rw [hchar]
  refine continuous_finsetSum _ fun σ _ => continuous_const.mul ?_
  refine continuous_finset_prod_coeff Finset.univ
    (fun i A => Matrix.charmatrix A (σ i) i) (fun i _ m => ?_) k
  have hentry : (fun A : Matrix (Fin n) (Fin n) ℂ => (Matrix.charmatrix A (σ i) i).coeff m) =
      fun A => if σ i = i
        then (if 1 = m then (1 : ℂ) else 0) - (if m = 0 then A (σ i) i else 0)
        else -(if m = 0 then A (σ i) i else 0) := by
    ext A
    by_cases h : σ i = i
    · simp [h, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    · simp [h, Polynomial.coeff_C]
  rw [hentry]
  split_ifs
  · exact continuous_const.sub (continuous_apply_apply (σ i) i)
  · exact continuous_const.sub continuous_const
  · exact continuous_const.sub (continuous_apply_apply (σ i) i)
  · exact continuous_const.sub continuous_const
  · exact (continuous_apply_apply (σ i) i).neg
  · exact continuous_const.neg

end Mo448391Proof

theorem OMA.solution : type_of% @OMA.S_mo_448391.main := by
  intro n
  let _ : MeasurableSpace (Matrix (Fin n) (Fin n) ℂ) := borel (Matrix (Fin n) (Fin n) ℂ)
  have _ : BorelSpace (Matrix (Fin n) (Fin n) ℂ) := ⟨rfl⟩
  choose eig heigD heigP using Mo448391Proof.exists_sorted_roots n
  refine ⟨eig, ?_, heigP⟩
  let v : Matrix (Fin n) (Fin n) ℂ → Fin n → ℂ := fun A k => A.charpoly.coeff k
  have hv_cont : Continuous v :=
    continuous_pi fun k => Mo448391Proof.continuous_charpoly_coeff n k
  have hv_meas : Measurable v := hv_cont.measurable
  have hv_eq : ∀ A, Mo448391Proof.vieta n (eig A) = v A := by
    intro A
    funext k
    simp [Mo448391Proof.vieta, v, ← heigP A]
  refine measurable_of_isClosed fun U hU => ?_
  have hpre : eig ⁻¹' U =
      v ⁻¹' (⋃ (R : ℕ) (c : Mo448391Proof.Choice n),
        Mo448391Proof.vieta n '' (Mo448391Proof.K n R c ∩ U)) := by
    ext A
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Set.mem_inter_iff]
    constructor
    · intro hAU
      obtain ⟨R, c, hzK⟩ := by
        simpa only [Set.mem_iUnion] using Mo448391Proof.D_subset_iUnion_K n (heigD A)
      exact ⟨R, c, eig A, ⟨hzK, hAU⟩, hv_eq A⟩
    · rintro ⟨R, c, z, ⟨hzK, hzU⟩, hzv⟩
      have hzD : z ∈ Mo448391Proof.D n := Mo448391Proof.K_subset_D n R c hzK
      have heq : z = eig A :=
        Mo448391Proof.vieta_injOn n hzD (heigD A) (hzv.trans (hv_eq A).symm)
      rwa [← heq]
  rw [hpre]
  refine hv_meas (MeasurableSet.iUnion fun R => MeasurableSet.iUnion fun c => ?_)
  exact (((Mo448391Proof.isCompact_K n R c).inter_right hU).image
    (Mo448391Proof.continuous_vieta n)).isClosed.measurableSet
