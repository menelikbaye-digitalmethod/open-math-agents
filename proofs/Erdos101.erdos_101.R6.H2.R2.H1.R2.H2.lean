import OMAReductions.R_Erdos101_erdos_101_R6_H2_R2_H1_R2

namespace OMA.S101detv2

open scoped Classical

/-- A proper subspace of `I → ℝ` lies in a hyperplane through the origin. -/
lemma exists_normal {I : Type} [Fintype I] (P : Submodule ℝ (I → ℝ)) (hP : P < ⊤) :
    ∃ a : I → ℝ, a ≠ 0 ∧ ∀ x ∈ P, ∑ j, a j * x j = 0 := by
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top P hP
  have hrep : ∀ x : I → ℝ, f x = ∑ j, f (fun j' => if j = j' then 1 else 0) * x j := by
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ f x]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_eq_mul, mul_comm]
  refine ⟨fun j => f (fun j' => if j = j' then 1 else 0), ?_, ?_⟩
  · intro h0
    apply hf
    apply LinearMap.ext
    intro x
    rw [hrep x]
    have hz : ∀ j, f (fun j' => if j = j' then (1 : ℝ) else 0) = 0 := fun j => congrFun h0 j
    simp [hz]
  · intro x hx
    have h1 : f x = 0 := LinearMap.mem_ker.1 (hle hx)
    rw [hrep x] at h1
    exact h1

/-- Tuples of points of `W` whose vectors are linearly dependent. -/
noncomputable def depSet {I X : Type} (W : Finset X) (v : X → I → ℝ) (k : ℕ) : Finset (Fin k → W) :=
  Finset.univ.filter fun s : Fin k → W => ¬ LinearIndependent ℝ (fun i => v (s i))

/-- Tuples of points of `W` whose vectors are linearly independent. -/
noncomputable def indSet {I X : Type} (W : Finset X) (v : X → I → ℝ) (k : ℕ) : Finset (Fin k → W) :=
  Finset.univ.filter fun s : Fin k → W => LinearIndependent ℝ (fun i => v (s i))

/-- Points of `W` whose vector lies in the span of the vectors of the tuple `u`. -/
noncomputable def spanPts {I X : Type} (W : Finset X) (v : X → I → ℝ) {k : ℕ} (u : Fin k → W) :
    Finset X :=
  W.filter fun p => v p ∈ Submodule.span ℝ (Set.range fun i => v (u i))

lemma mem_depSet {I X : Type} {W : Finset X} {v : X → I → ℝ} {k : ℕ} {s : Fin k → W} :
    s ∈ depSet W v k ↔ ¬ LinearIndependent ℝ (fun i => v (s i)) := by
  simp [depSet]

lemma mem_indSet {I X : Type} {W : Finset X} {v : X → I → ℝ} {k : ℕ} {s : Fin k → W} :
    s ∈ indSet W v k ↔ LinearIndependent ℝ (fun i => v (s i)) := by
  simp [indSet]

lemma mem_spanPts {I X : Type} {W : Finset X} {v : X → I → ℝ} {k : ℕ} {u : Fin k → W} {p : X} :
    p ∈ spanPts W v u ↔ p ∈ W ∧ v p ∈ Submodule.span ℝ (Set.range fun i => v (u i)) := by
  simp [spanPts]

lemma dep_zero {I X : Type} (W : Finset X) (v : X → I → ℝ) : (depSet W v 0).card = 0 := by
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro s hs
  exact (mem_depSet.1 hs) linearIndependent_empty_type

lemma cons_rep {I X : Type} (W : Finset X) (v : X → I → ℝ) {k : ℕ} (s : Fin (k + 1) → W)
    (u : Fin k → W) (h : Fin.tail s = u) :
    (fun i => v (s i)) = (Fin.cons (v (s 0)) (fun i => v (u i)) : Fin (k + 1) → I → ℝ) := by
  subst h
  funext i
  cases i using Fin.cases <;> simp [Fin.tail]

lemma head_injOn {X : Type} (W : Finset X) (k : ℕ) (u : Fin k → W)
    (F : Finset (Fin (k + 1) → W)) (hF : ∀ s ∈ F, Fin.tail s = u) :
    Set.InjOn (fun s : Fin (k + 1) → W => (s 0 : X)) (F : Set (Fin (k + 1) → W)) := by
  intro s hs s' hs' h
  have h1 : Fin.tail s = u := hF s (Finset.mem_coe.1 hs)
  have h2 : Fin.tail s' = u := hF s' (Finset.mem_coe.1 hs')
  have h0 : s 0 = s' 0 := Subtype.ext h
  calc s = Fin.cons (s 0) (Fin.tail s) := (Fin.cons_self_tail s).symm
    _ = Fin.cons (s' 0) (Fin.tail s') := by rw [h0, h1, h2]
    _ = s' := Fin.cons_self_tail s'

lemma fiber_le_card {X : Type} (W : Finset X) (k : ℕ) (u : Fin k → W)
    (F : Finset (Fin (k + 1) → W)) (hF : ∀ s ∈ F, Fin.tail s = u) :
    F.card ≤ W.card := by
  apply Finset.card_le_card_of_injOn (fun s => (s 0 : X))
  · intro s _
    exact Finset.mem_coe.2 (s 0).2
  · exact head_injOn W k u F hF

lemma fiber_le_span {I X : Type} (W : Finset X) (v : X → I → ℝ) (k : ℕ) (u : Fin k → W)
    (hu : LinearIndependent ℝ (fun i => v (u i)))
    (F : Finset (Fin (k + 1) → W))
    (hF : ∀ s ∈ F, ¬ LinearIndependent ℝ (fun i => v (s i)) ∧ Fin.tail s = u) :
    F.card ≤ (spanPts W v u).card := by
  apply Finset.card_le_card_of_injOn (fun s => (s 0 : X))
  · intro s hs
    obtain ⟨hdep, htail⟩ := hF s (Finset.mem_coe.1 hs)
    show (s 0 : X) ∈ spanPts W v u
    rw [mem_spanPts]
    refine ⟨(s 0).2, ?_⟩
    by_contra hnot
    apply hdep
    rw [cons_rep W v s u htail]
    exact linearIndependent_finCons.2 ⟨hu, hnot⟩
  · exact head_injOn W k u F (fun s hs => (hF s hs).2)

lemma card_dep_succ_le {I X : Type} (W : Finset X) (v : X → I → ℝ) (k : ℕ) :
    (depSet W v (k + 1)).card ≤
      (depSet W v k).card * W.card + ∑ u ∈ indSet W v k, (spanPts W v u).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Fin.tail) (t := Finset.univ)
    (by intro s _; simp)]
  rw [← Finset.sum_filter_not_add_sum_filter Finset.univ
    (fun u : Fin k → W => LinearIndependent ℝ (fun i => v (u i)))]
  apply add_le_add
  · refine (Finset.sum_le_card_nsmul _ _ _ fun u _ =>
      fiber_le_card W k u _ (fun s hs => (Finset.mem_filter.1 hs).2)).trans ?_
    rw [smul_eq_mul]
    exact le_refl _
  · exact Finset.sum_le_sum fun u hu =>
      fiber_le_span W v k u (Finset.mem_filter.1 hu).2 _
        (fun s hs => ⟨mem_depSet.1 (Finset.mem_filter.1 hs).1, (Finset.mem_filter.1 hs).2⟩)

lemma claim {I X : Type} [Fintype I] (W : Finset X) (hW : W.Nonempty) (v : X → I → ℝ) :
    ∀ k : ℕ, k ≤ Fintype.card I → ∀ c : ℝ, 0 < c →
      c * (W.card : ℝ) ^ k ≤ ((depSet W v k).card : ℝ) →
      ∃ a : I → ℝ, a ≠ 0 ∧
        c / (k : ℝ) * W.card ≤ ((W.filter fun p => ∑ j, a j * v p j = 0).card : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro _ c hc h
    exfalso
    rw [dep_zero W v] at h
    norm_num at h
    linarith
  | succ k ih =>
    intro hk c hc h
    have hN : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast hW.card_pos
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hbound : ((depSet W v (k + 1)).card : ℝ) ≤
        ((depSet W v k).card : ℝ) * (W.card : ℝ) +
          ∑ u ∈ indSet W v k, ((spanPts W v u).card : ℝ) := by
      exact_mod_cast card_dep_succ_le W v k
    by_cases hA : 1 ≤ k ∧ c * k / (k + 1) * (W.card : ℝ) ^ k ≤ ((depSet W v k).card : ℝ)
    · obtain ⟨hk0, hA⟩ := hA
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
      have hkne : (k : ℝ) ≠ 0 := hkpos.ne'
      obtain ⟨a, ha, hcount⟩ := ih (by omega) (c * k / (k + 1))
        (div_pos (mul_pos hc hkpos) hk1) hA
      refine ⟨a, ha, ?_⟩
      have heq : c * (k : ℝ) / (k + 1) / k = c / (k + 1) := by
        field_simp
      rw [heq] at hcount
      push_cast
      exact hcount
    · have h1 : ((depSet W v k).card : ℝ) * (W.card : ℝ) ≤
          c * k / (k + 1) * (W.card : ℝ) ^ k * (W.card : ℝ) := by
        rcases Nat.eq_zero_or_pos k with h0 | hpos
        · subst h0
          rw [dep_zero W v]
          simp
        · have hlt : ¬ (c * k / (k + 1) * (W.card : ℝ) ^ k ≤ ((depSet W v k).card : ℝ)) :=
            fun hh => hA ⟨hpos, hh⟩
          exact mul_le_mul_of_nonneg_right (not_le.1 hlt).le hN.le
      have h3 : c * (W.card : ℝ) ^ (k + 1) =
          c / (k + 1) * (W.card : ℝ) ^ k * (W.card : ℝ) +
            c * k / (k + 1) * (W.card : ℝ) ^ k * (W.card : ℝ) := by
        field_simp
        ring
      have h2 : c / (k + 1) * (W.card : ℝ) ^ k * (W.card : ℝ) ≤
          ∑ u ∈ indSet W v k, ((spanPts W v u).card : ℝ) := by
        linarith
      have hpos2 : 0 < c / (k + 1) * (W.card : ℝ) ^ k * (W.card : ℝ) := by positivity
      have hLne : (indSet W v k).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hempty
        rw [hempty, Finset.sum_empty] at h2
        linarith
      have hLcard : ((indSet W v k).card : ℝ) ≤ (W.card : ℝ) ^ k := by
        have hnat : (indSet W v k).card ≤ W.card ^ k := by
          calc (indSet W v k).card ≤ Fintype.card (Fin k → W) := Finset.card_le_univ _
            _ = W.card ^ k := by simp
        exact_mod_cast hnat
      obtain ⟨u, hu, hle⟩ := Finset.exists_le_of_sum_le hLne
        (f := fun _ => c / (k + 1) * (W.card : ℝ))
        (g := fun u => ((spanPts W v u).card : ℝ)) (by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hm : ((indSet W v k).card : ℝ) * (c / (k + 1) * (W.card : ℝ)) ≤
              (W.card : ℝ) ^ k * (c / (k + 1) * (W.card : ℝ)) :=
            mul_le_mul_of_nonneg_right hLcard (by positivity)
          have he : (W.card : ℝ) ^ k * (c / (k + 1) * (W.card : ℝ)) =
              c / (k + 1) * (W.card : ℝ) ^ k * (W.card : ℝ) := by ring
          linarith)
      have hP : Submodule.span ℝ (Set.range fun i => v (u i)) < ⊤ := by
        apply Submodule.lt_top_of_finrank_lt_finrank
        have hr := finrank_range_le_card (R := ℝ) (fun i => v (u i))
        have hr' : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => v (u i))) ≤ k := by
          simpa [Set.finrank] using hr
        rw [Module.finrank_fintype_fun_eq_card]
        omega
      obtain ⟨a, ha, hker⟩ := exists_normal _ hP
      refine ⟨a, ha, ?_⟩
      have hsub : spanPts W v u ⊆ W.filter fun p => ∑ j, a j * v p j = 0 := by
        intro p hp
        rw [mem_spanPts] at hp
        exact Finset.mem_filter.2 ⟨hp.1, hker _ hp.2⟩
      have hcard : ((spanPts W v u).card : ℝ) ≤
          ((W.filter fun p => ∑ j, a j * v p j = 0).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      push_cast
      exact le_trans hle hcard

lemma card_det_le {I X : Type} [Fintype I] [DecidableEq I] (W : Finset X) (v : X → I → ℝ) :
    (Finset.univ.filter fun t : I → W => Matrix.det (fun i j : I => v (t i) j) = 0).card ≤
      (depSet W v (Fintype.card I)).card := by
  apply Finset.card_le_card_of_injOn
    (fun (t : I → W) => fun i : Fin (Fintype.card I) => t ((Fintype.equivFin I).symm i))
  · intro t ht
    have hdet : Matrix.det (fun i j : I => v (t i) j) = 0 :=
      (Finset.mem_filter.1 (Finset.mem_coe.1 ht)).2
    rw [Finset.mem_coe, mem_depSet]
    intro hli
    have hli' : LinearIndependent ℝ (fun i : I => v (t i)) := by
      have hc := hli.comp (Fintype.equivFin I) (Fintype.equivFin I).injective
      simpa [Function.comp_def] using hc
    have hunit : @IsUnit (Matrix I I ℝ) _ (fun i j : I => v (t i) j) :=
      Matrix.linearIndependent_rows_iff_isUnit.1 hli'
    exact ((Matrix.isUnit_iff_isUnit_det _).1 hunit).ne_zero hdet
  · intro t _ t' _ heq
    funext i
    have hi := congrFun heq (Fintype.equivFin I i)
    simpa using hi

lemma base (I X : Type) [Fintype I] [DecidableEq I]
    (W : Finset X) (hW : W.Nonempty) (v : X → I → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (h : δ * (W.card : ℝ) ^ (Fintype.card I) ≤
      ((Finset.univ.filter fun t : I → W =>
        Matrix.det (fun i j : I => v (t i) j) = 0).card : ℝ)) :
    ∃ a : I → ℝ, a ≠ 0 ∧
      δ / (Fintype.card I : ℝ) * W.card ≤
        ((W.filter fun p => ∑ j, a j * v p j = 0).card : ℝ) := by
  apply claim W hW v (Fintype.card I) le_rfl δ hδ
  refine h.trans ?_
  exact_mod_cast card_det_le W v

lemma poly_of_weights (s : ℕ) (a : Fin s × Fin s → ℝ) (ha : a ≠ 0) :
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ 2 * s ∧
      ∀ x : Fin 2 → ℝ, MvPolynomial.eval x F =
        ∑ k, a k * (x 0 ^ k.1.val * x 1 ^ k.2.val) := by
  let expo (k : Fin s × Fin s) : Fin 2 →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm ![k.1.val, k.2.val]
  have hinj : Function.Injective expo := by
    intro k l h
    have he := Finsupp.equivFunOnFinite.symm.injective h
    exact Prod.ext (Fin.ext (congrFun he 0)) (Fin.ext (congrFun he 1))
  let F : MvPolynomial (Fin 2) ℝ := ∑ k, MvPolynomial.monomial (expo k) (a k)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro h
    apply ha
    funext k
    have hc := congrArg (MvPolynomial.coeff (expo k)) h
    simpa [F, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hinj.eq_iff] using hc
  · apply MvPolynomial.totalDegree_finsetSum_le
    intro k _
    apply (MvPolynomial.totalDegree_monomial_le ..).trans
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    change k.1.val + k.2.val ≤ 2 * s
    omega
  · intro p
    dsimp only [F]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two]
    rfl

end OMA.S101detv2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R2.H2 := by
  intro s hs δ hδ Q f I h
  rcases Q.eq_empty_or_nonempty with hQ | hQ
  · subst hQ
    refine ⟨1, one_ne_zero, ?_, ?_⟩
    · simp
    · simp
  · obtain ⟨a, ha, hcount⟩ := OMA.S101detv2.base (Fin s × Fin s) _ Q hQ
      (fun q j => (f q 0) ^ j.1.val * (f q 1) ^ j.2.val) δ hδ (by
        rw [Fintype.card_prod, Fintype.card_fin]
        exact h)
    obtain ⟨F, hF, hd, heval⟩ := OMA.S101detv2.poly_of_weights s a ha
    refine ⟨F, hF, hd, ?_⟩
    rw [Fintype.card_prod, Fintype.card_fin] at hcount
    refine le_trans hcount (Nat.cast_le.mpr (Finset.card_le_card ?_))
    intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨hq.1, (heval _).trans hq.2⟩
