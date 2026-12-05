import OMAStatements.S_mo_313517

/-!
Disproof of MathOverflow #313517: for `n = 2` and `f = ![4, 4, 1]`, the set
`polytopesWithFVector 2 ![4, 4, 1]` is nonempty (e.g. `gamma 1`) but not Zariski
constructible. Pulling back along the affine line `gamma t = ![ ![0,0], ![1,0], ![0,1], ![t,t] ]`
yields `gamma ⁻¹' X = Set.Ioi (1 / 2)`, whereas the preimage of any Zariski constructible set
under a polynomial map `ℝ → ℝ^N` is finite or cofinite.
-/

namespace MO313517

open OMA.S_mo_313517

/-- The 1-parameter family of 4-tuples in `ℝ^2` testing convexity across the diagonal. -/
def gamma (t : ℝ) : Fin 4 → Fin 2 → ℝ :=
  ![ ![0, 0], ![1, 0], ![0, 1], ![t, t] ]

section ZariskiPullback

open Polynomial

private noncomputable def lineVars : Fin 4 × Fin 2 → Polynomial ℝ
  | (1, 0) => 1
  | (2, 1) => 1
  | (3, 0) => X
  | (3, 1) => X
  | _ => 0

private lemma eval_lineVars (t : ℝ) (i : Fin 4 × Fin 2) :
    (lineVars i).eval t = Function.uncurry (gamma t) i := by
  rcases i with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp [lineVars, gamma]

private lemma eval_aeval_lineVars (t : ℝ) (p : MvPolynomial (Fin 4 × Fin 2) ℝ) :
    (MvPolynomial.aeval lineVars p).eval t = MvPolynomial.eval (Function.uncurry (gamma t)) p := by
  have h1 : (evalRingHom t).comp (MvPolynomial.aeval lineVars : MvPolynomial _ ℝ →ₐ[ℝ] ℝ[X]).toRingHom =
      MvPolynomial.eval (Function.uncurry (gamma t)) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; simp [eval_lineVars]
  exact congrArg (fun f => f p) h1

private lemma preimage_zariskiClosed_finite_or_univ {S : Set (Fin 4 → Fin 2 → ℝ)}
    (hS : IsZariskiClosed S) :
    (gamma ⁻¹' S).Finite ∨ gamma ⁻¹' S = Set.univ := by
  rcases hS with ⟨P, rfl⟩
  have hpre : gamma ⁻¹' {x | ∀ p ∈ P, MvPolynomial.eval (Function.uncurry x) p = 0} =
      {t | ∀ p ∈ P, (MvPolynomial.aeval lineVars p).eval t = 0} := by
    ext t
    simp [eval_aeval_lineVars]
  rw [hpre]
  by_cases h0 : ∀ p ∈ P, MvPolynomial.aeval lineVars p = 0
  · right
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro p hp
    simp [h0 p hp]
  · left
    push Not at h0
    rcases h0 with ⟨p, hp, hne⟩
    have hsub : {t | ∀ q ∈ P, (MvPolynomial.aeval lineVars q).eval t = 0} ⊆
        {t | (MvPolynomial.aeval lineVars p).eval t = 0} :=
      fun _ ht => ht p hp
    refine Set.Finite.subset ?_ hsub
    have hroots : {t | (MvPolynomial.aeval lineVars p).eval t = 0} =
        ((MvPolynomial.aeval lineVars p).roots.toFinset : Set ℝ) := by
      ext t
      simp [Polynomial.mem_roots hne]
    rw [hroots]
    exact Finset.finite_toSet _

private lemma finite_or_cofinite_inter {A B : Set ℝ}
    (hA : A.Finite ∨ Aᶜ.Finite) (hB : B.Finite ∨ Bᶜ.Finite) :
    (A ∩ B).Finite ∨ (A ∩ B)ᶜ.Finite := by
  rcases hA with hA | hAc
  · exact Or.inl (hA.subset Set.inter_subset_left)
  · rcases hB with hB | hBc
    · exact Or.inl (hB.subset Set.inter_subset_right)
    · right
      rw [Set.compl_inter]
      exact hAc.union hBc

private lemma finite_or_cofinite_iUnion {k : ℕ} {F : Fin k → Set ℝ}
    (hF : ∀ i, (F i).Finite ∨ (F i)ᶜ.Finite) :
    (⋃ i, F i).Finite ∨ (⋃ i, F i)ᶜ.Finite := by
  by_cases h : ∃ i, (F i)ᶜ.Finite
  · rcases h with ⟨i, hi⟩
    right
    rw [Set.compl_iUnion]
    exact hi.subset (Set.iInter_subset (fun j => (F j)ᶜ) i)
  · push Not at h
    left
    refine Set.finite_iUnion fun i => ?_
    rcases hF i with hfin | hc
    · exact hfin
    · exact absurd hc (h i)

private lemma preimage_constructible_finite_or_cofinite {S : Set (Fin 4 → Fin 2 → ℝ)}
    (hS : IsZariskiConstructible S) :
    (gamma ⁻¹' S).Finite ∨ (gamma ⁻¹' S)ᶜ.Finite := by
  rcases hS with ⟨k, U, C, hU, hC, rfl⟩
  rw [Set.preimage_iUnion]
  apply finite_or_cofinite_iUnion
  intro i
  rw [Set.preimage_inter]
  apply finite_or_cofinite_inter
  · rcases preimage_zariskiClosed_finite_or_univ (hU i) with hfin | huniv
    · right
      rwa [Set.preimage_compl] at hfin
    · left
      have : gamma ⁻¹' U i = ∅ := by
        rw [← compl_compl (gamma ⁻¹' U i), ← Set.preimage_compl, huniv, Set.compl_univ]
      rw [this]
      exact Set.finite_empty
  · rcases preimage_zariskiClosed_finite_or_univ (hC i) with hfin | huniv
    · exact Or.inl hfin
    · right
      rw [huniv, Set.compl_univ]
      exact Set.finite_empty

private lemma ioi_not_finite_or_cofinite :
    ¬ ((Set.Ioi (1 / 2 : ℝ)).Finite ∨ (Set.Ioi (1 / 2 : ℝ))ᶜ.Finite) := by
  rintro (hfin | hco)
  · have hinj : Function.Injective (fun n : ℕ => (1 : ℝ) + n) := fun a b h =>
      Nat.cast_injective (add_left_cancel h)
    have hsub : Set.range (fun n : ℕ => (1 : ℝ) + n) ⊆ Set.Ioi (1 / 2 : ℝ) := by
      rintro _ ⟨n, rfl⟩
      simp only [Set.mem_Ioi]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    exact (Set.infinite_range_of_injective hinj) (hfin.subset hsub)
  · have hinj : Function.Injective (fun n : ℕ => -(n : ℝ)) := fun a b h =>
      Nat.cast_injective (neg_inj.mp h)
    have hsub : Set.range (fun n : ℕ => -(n : ℝ)) ⊆ (Set.Ioi (1 / 2 : ℝ))ᶜ := by
      rintro _ ⟨n, rfl⟩
      simp only [Set.mem_compl_iff, Set.mem_Ioi, not_lt]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    exact (Set.infinite_range_of_injective hinj) (hco.subset hsub)

end ZariskiPullback

section ConvexGeometry

private lemma mem_convexHull_range_iff_finset {n m : ℕ} (p : Fin m → Fin n → ℝ)
    {x : Fin n → ℝ} :
    x ∈ convexHull ℝ (Set.range p) ↔
      ∃ w : Fin m → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • p i = x := by
  constructor
  · intro hx
    let K : Set (Fin n → ℝ) :=
      {y | ∃ w : Fin m → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • p i = y}
    have hrange : Set.range p ⊆ K := by
      rintro _ ⟨i, rfl⟩
      refine ⟨fun j => if j = i then 1 else 0, fun j => by dsimp; split_ifs <;> norm_num, ?_, ?_⟩
      · simp
      · simp
    have hconv : Convex ℝ K := by
      rintro y ⟨wy, hwy0, hwy1, rfl⟩ z ⟨wz, hwz0, hwz1, rfl⟩ a b ha hb hab
      refine ⟨fun i => a * wy i + b * wz i, fun i => by nlinarith [hwy0 i, hwz0 i], ?_, ?_⟩
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hwy1, hwz1, mul_one, hab]
      · simp only [add_smul, Finset.sum_add_distrib]
        simp_rw [← smul_smul, ← Finset.smul_sum]
    exact convexHull_min hrange hconv hx
  · rintro ⟨w, hw0, hw1, rfl⟩
    exact (convex_convexHull ℝ (Set.range p)).sum_mem (fun i _ => hw0 i) hw1
      (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)

private lemma face_eq_convexHull_inter {n m : ℕ} (p : Fin m → Fin n → ℝ)
    {F : Set (Fin n → ℝ)} (hF : IsFace F (convexHull ℝ (Set.range p))) :
    F = convexHull ℝ (F ∩ Set.range p) := by
  apply Set.Subset.antisymm
  · intro x hx
    have hxP : x ∈ convexHull ℝ (Set.range p) := hF.2.2.1 hx
    rw [mem_convexHull_range_iff_finset] at hxP
    rcases hxP with ⟨w, hw0, hw1, rfl⟩
    have hsupp : ∀ s : Finset (Fin m), ∀ w : Fin m → ℝ,
        (∀ i ∈ s, 0 ≤ w i) → (∑ i ∈ s, w i = 1) →
        (∑ i ∈ s, w i • p i) ∈ F →
        ∀ i ∈ s, 0 < w i → p i ∈ F := by
      intro s
      induction s using Finset.strongInduction with
      | H s ih =>
        intro w hw0 hw1 hxF i his hwi
        by_cases h1 : w i = 1
        · have hzero : ∀ j ∈ s, j ≠ i → w j = 0 := by
            intro j hjs hji
            have hsum_le : w i + w j ≤ ∑ k ∈ s, w k := by
              have h2 : ∑ k ∈ ({i, j} : Finset (Fin m)), w k ≤ ∑ k ∈ s, w k :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.insert_subset_iff.mpr ⟨his, Finset.singleton_subset_iff.mpr hjs⟩)
                  (fun k hks _ => hw0 k hks)
              rwa [Finset.sum_pair hji.symm] at h2
            linarith [hw0 j hjs]
          have heq : ∑ j ∈ s, w j • p j = p i := by
            rw [Finset.sum_eq_single i]
            · simp [h1]
            · intro j hjs hji; simp [hzero j hjs hji]
            · intro hi; exact absurd his hi
          rwa [heq] at hxF
        · have hlt : w i < 1 := lt_of_le_of_ne (by
            calc w i ≤ ∑ k ∈ s, w k := Finset.single_le_sum (fun k hk => hw0 k hk) his
              _ = 1 := hw1) h1
          let s' := s.erase i
          have hrem : ∑ j ∈ s', w j = 1 - w i := by
            have := Finset.add_sum_erase s w his
            linarith
          have hrem_pos : 0 < 1 - w i := by linarith
          let u := ∑ j ∈ s', (w j / (1 - w i)) • p j
          have huP : u ∈ convexHull ℝ (Set.range p) := by
            refine (convex_convexHull ℝ (Set.range p)).sum_mem ?_ ?_ ?_
            · intro j hj
              exact div_nonneg (hw0 j (Finset.erase_subset i s hj)) hrem_pos.le
            · rw [← Finset.sum_div, hrem, div_self hrem_pos.ne']
            · intro j _; exact subset_convexHull ℝ _ ⟨j, rfl⟩
          have hpP : p i ∈ convexHull ℝ (Set.range p) := subset_convexHull ℝ _ ⟨i, rfl⟩
          have hdecomp : (1 - w i) • u + w i • p i = ∑ j ∈ s, w j • p j := by
            dsimp [u]
            rw [Finset.smul_sum]
            have hsimp : ∀ j ∈ s', (1 - w i) • ((w j / (1 - w i)) • p j) = w j • p j := by
              intro j _
              rw [smul_smul, mul_div_cancel₀ _ hrem_pos.ne']
            rw [Finset.sum_congr rfl hsimp, add_comm, ← Finset.add_sum_erase s (fun j => w j • p j) his]
          rw [← hdecomp] at hxF
          exact (hF.2.2.2 u huP (p i) hpP (w i) hwi hlt hxF).2
    let s := Finset.univ.filter (fun i => 0 < w i)
    have hsw : ∑ i ∈ s, w i = 1 := by
      rw [← hw1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hwi
      · rfl
      · exact (le_antisymm (not_lt.mp hwi) (hw0 i)).symm
    have hsx : ∑ i ∈ s, w i • p i = ∑ i, w i • p i := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hwi
      · rfl
      · have hwi0 : w i = 0 := le_antisymm (not_lt.mp hwi) (hw0 i)
        simp [hwi0]
    rw [← hsx]
    refine (convex_convexHull ℝ (F ∩ Set.range p)).sum_mem
      (fun i hi => hw0 i) hsw fun i hi => ?_
    have hwi : 0 < w i := (Finset.mem_filter.mp hi).2
    exact subset_convexHull ℝ _ ⟨hsupp Finset.univ w (fun j _ => hw0 j) hw1 hx i (Finset.mem_univ i) hwi, ⟨i, rfl⟩⟩
  · exact convexHull_min Set.inter_subset_left hF.2.1

private lemma fVector_zero_le_three {n : ℕ} (q : Fin 3 → Fin n → ℝ) :
    fVector (convexHull ℝ (Set.range q)) 0 ≤ 3 := by
  let P := convexHull ℝ (Set.range q)
  have hsub : {F : Set (Fin n → ℝ) | IsFace F P ∧ Module.finrank ℝ (vectorSpan ℝ F) = 0} ⊆
      Set.range (fun i : Fin 3 => ({q i} : Set (Fin n → ℝ))) := by
    rintro F ⟨hF, hdim⟩
    rcases hF.1 with ⟨x, hx⟩
    have hvs : vectorSpan ℝ F = ⊥ := Submodule.finrank_eq_zero.mp hdim
    have hF_eq : F = {x} := by
      apply Set.Subset.antisymm
      · intro y hy
        have hmem : y -ᵥ x ∈ vectorSpan ℝ F := vsub_mem_vectorSpan ℝ hy hx
        rw [hvs, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hmem
        exact hmem
      · exact Set.singleton_subset_iff.mpr hx
    have hinter := face_eq_convexHull_inter q hF
    rw [hF_eq] at hinter
    have hne : ({x} ∩ Set.range q).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, convexHull_empty] at hinter
      have : x ∈ (∅ : Set (Fin n → ℝ)) := by rw [← hinter]; exact Set.mem_singleton x
      exact this
    rcases hne with ⟨y, hy1, i, rfl⟩
    rw [Set.mem_singleton_iff] at hy1
    refine ⟨i, ?_⟩
    dsimp only
    rw [hF_eq, hy1]
  calc
    fVector P 0 = Set.ncard {F : Set (Fin n → ℝ) | IsFace F P ∧ Module.finrank ℝ (vectorSpan ℝ F) = 0} := rfl
    _ ≤ Set.ncard (Set.range (fun i : Fin 3 => ({q i} : Set (Fin n → ℝ)))) :=
      Set.ncard_le_ncard hsub (Set.finite_range _)
    _ = Set.ncard ((fun i : Fin 3 => ({q i} : Set (Fin n → ℝ))) '' Set.univ) := by rw [Set.image_univ]
    _ ≤ Set.ncard (Set.univ : Set (Fin 3)) := Set.ncard_image_le
    _ = 3 := by simp

private lemma gamma_not_mem_of_nonneg_le_half {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    gamma t ∉ polytopesWithFVector 2 ![4, 4, 1] := by
  intro hmem
  let q : Fin 3 → Fin 2 → ℝ := ![gamma t 0, gamma t 1, gamma t 2]
  have h3_mem : gamma t 3 ∈ convexHull ℝ (Set.range q) := by
    rw [mem_convexHull_range_iff_finset]
    refine ⟨![1 - 2 * t, t, t], fun i => ?_, ?_, ?_⟩
    · fin_cases i <;> dsimp <;> linarith
    · simp [Fin.sum_univ_three]; ring
    · ext j; fin_cases j <;> simp [Fin.sum_univ_three, q, gamma]
  have hrange : Set.range (gamma t) ⊆ convexHull ℝ (Set.range q) := by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact subset_convexHull ℝ _ ⟨0, rfl⟩
    · exact subset_convexHull ℝ _ ⟨1, rfl⟩
    · exact subset_convexHull ℝ _ ⟨2, rfl⟩
    · exact h3_mem
  have hsub : Set.range q ⊆ Set.range (gamma t) := by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  have heq : convexHull ℝ (Set.range (gamma t)) = convexHull ℝ (Set.range q) :=
    Set.Subset.antisymm (convexHull_min hrange (convex_convexHull ℝ _)) (convexHull_mono hsub)
  have h0 : fVector (convexHull ℝ (Set.range (gamma t))) 0 = 4 := by
    have := congrFun hmem 0
    simpa using this
  rw [heq] at h0
  linarith [fVector_zero_le_three q]

private lemma gamma_not_mem_of_neg {t : ℝ} (ht : t < 0) :
    gamma t ∉ polytopesWithFVector 2 ![4, 4, 1] := by
  intro hmem
  let q : Fin 3 → Fin 2 → ℝ := ![gamma t 1, gamma t 2, gamma t 3]
  have hden : 0 < 1 - 2 * t := by linarith
  have h0_mem : gamma t 0 ∈ convexHull ℝ (Set.range q) := by
    rw [mem_convexHull_range_iff_finset]
    refine ⟨![(-t) / (1 - 2 * t), (-t) / (1 - 2 * t), 1 / (1 - 2 * t)], fun i => ?_, ?_, ?_⟩
    · fin_cases i <;> dsimp
      · exact div_nonneg (by linarith) hden.le
      · exact div_nonneg (by linarith) hden.le
      · exact div_nonneg zero_le_one hden.le
    · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hne : 1 - t * 2 ≠ 0 := by linarith
      field_simp [hden.ne', hne]
      ring
    · ext j; fin_cases j <;> simp [Fin.sum_univ_three, q, gamma] <;>
        · have hne : 1 - t * 2 ≠ 0 := by linarith
          field_simp [hden.ne', hne]
          ring
  have hrange : Set.range (gamma t) ⊆ convexHull ℝ (Set.range q) := by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact h0_mem
    · exact subset_convexHull ℝ _ ⟨0, rfl⟩
    · exact subset_convexHull ℝ _ ⟨1, rfl⟩
    · exact subset_convexHull ℝ _ ⟨2, rfl⟩
  have hsub : Set.range q ⊆ Set.range (gamma t) := by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  have heq : convexHull ℝ (Set.range (gamma t)) = convexHull ℝ (Set.range q) :=
    Set.Subset.antisymm (convexHull_min hrange (convex_convexHull ℝ _)) (convexHull_mono hsub)
  have h0 : fVector (convexHull ℝ (Set.range (gamma t))) 0 = 4 := by
    have := congrFun hmem 0
    simpa using this
  rw [heq] at h0
  linarith [fVector_zero_le_three q]

private lemma isFace_exposed (t : ℝ) (ℓ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) (M : ℝ)
    (hle : ∀ i : Fin 4, ℓ (gamma t i) ≤ M) (hne : ∃ i : Fin 4, ℓ (gamma t i) = M) :
    IsFace (convexHull ℝ (gamma t '' {i : Fin 4 | ℓ (gamma t i) = M}))
      (convexHull ℝ (Set.range (gamma t))) := by
  let P := convexHull ℝ (Set.range (gamma t))
  let E := {x ∈ P | ℓ x = M}
  have hP_le : ∀ x ∈ P, ℓ x ≤ M := by
    intro x hx
    rw [mem_convexHull_range_iff_finset] at hx
    rcases hx with ⟨w, hw0, hw1, rfl⟩
    rw [map_sum]
    calc
      ∑ i, ℓ (w i • gamma t i) = ∑ i, w i * ℓ (gamma t i) := by
        refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
      _ ≤ ∑ i, w i * M := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hle i) (hw0 i)
      _ = M := by rw [← Finset.sum_mul, hw1, one_mul]
  have hE_face : IsFace E P := by
    refine ⟨?_, ?_, fun _ hx => hx.1, ?_⟩
    · rcases hne with ⟨i, hi⟩
      exact ⟨gamma t i, subset_convexHull ℝ _ ⟨i, rfl⟩, hi⟩
    · refine (convex_convexHull ℝ _).inter ?_
      intro x hx y hy a b ha hb hab
      change ℓ (a • x + b • y) = M
      change ℓ x = M at hx
      change ℓ y = M at hy
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hx, hy, ← add_mul, hab, one_mul]
    · intro x hx y hy s hs0 hs1 hxy
      have hxy' : ℓ ((1 - s) • x + s • y) = M := hxy.2
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hxy'
      have hxm := hP_le x hx
      have hym := hP_le y hy
      refine ⟨⟨hx, ?_⟩, ⟨hy, ?_⟩⟩ <;> nlinarith
  have hinter : E ∩ Set.range (gamma t) = gamma t '' {i : Fin 4 | ℓ (gamma t i) = M} := by
    ext x
    constructor
    · rintro ⟨⟨_, hxM⟩, i, rfl⟩
      exact ⟨i, hxM, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨subset_convexHull ℝ _ ⟨i, rfl⟩, hi⟩, i, rfl⟩
  rw [← hinter, ← face_eq_convexHull_inter (gamma t) hE_face]
  exact hE_face

private def lin2 (a b : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ where
  toFun x := a * x 0 + b * x 1
  map_add' x y := by simp; ring
  map_smul' c x := by simp; ring

private lemma lin2_apply (a b : ℝ) (x : Fin 2 → ℝ) : lin2 a b x = a * x 0 + b * x 1 := rfl

private lemma gamma_inj {t : ℝ} (ht : 1 / 2 < t) : Function.Injective (gamma t) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [gamma] at hij ⊢
  all_goals first | rfl | linarith

private lemma gamma_mem_of_gt_half {t : ℝ} (ht : 1 / 2 < t) :
    gamma t ∈ polytopesWithFVector 2 ![4, 4, 1] := by
  let P := convexHull ℝ (Set.range (gamma t))
  let Fset (A : Set (Fin 4)) : Set (Fin 2 → ℝ) := convexHull ℝ (gamma t '' A)
  have hF0 : IsFace (Fset {0}) P := by
    have he := isFace_exposed t (lin2 (-1) (-1)) 0
      (fun i => by fin_cases i <;> (simp [lin2_apply, gamma]; try linarith))
      ⟨0, by simp [lin2_apply, gamma]⟩
    convert he using 3; ext i; fin_cases i <;> (simp [lin2_apply, gamma]; try linarith)
  have hF1 : IsFace (Fset {1}) P := by
    have he := isFace_exposed t (lin2 1 (-1)) 1
      (fun i => by fin_cases i <;> (simp [lin2_apply, gamma]; try linarith))
      ⟨1, by simp [lin2_apply, gamma]⟩
    convert he using 3; ext i; fin_cases i <;> (simp [lin2_apply, gamma]; try linarith)
  have hF2 : IsFace (Fset {2}) P := by
    have he := isFace_exposed t (lin2 (-1) 1) 1
      (fun i => by fin_cases i <;> (simp [lin2_apply, gamma]; try linarith))
      ⟨2, by simp [lin2_apply, gamma]⟩
    convert he using 3; ext i; fin_cases i <;> (simp [lin2_apply, gamma]; try linarith)
  have hF3 : IsFace (Fset {3}) P := by
    have he := isFace_exposed t (lin2 1 1) (2 * t)
      (fun i => by fin_cases i <;> (simp [lin2_apply, gamma]; try linarith))
      ⟨3, by simp [lin2_apply, gamma]; ring⟩
    convert he using 3; ext i; fin_cases i <;> (simp [lin2_apply, gamma]; try linarith)
  have hF01 : IsFace (Fset {0, 1}) P := by
    have he := isFace_exposed t (lin2 0 (-1)) 0
      (fun i => by fin_cases i <;> (simp [lin2_apply, gamma]; try linarith))
      ⟨0, by simp [lin2_apply, gamma]⟩
    convert he using 3; ext i; fin_cases i <;> (simp [lin2_apply, gamma]; try linarith)
  have hF02 : IsFace (Fset {0, 2}) P := by
    have he := isFace_exposed t (lin2 (-1) 0) 0
      (fun i => by fin_cases i <;> (simp [lin2_apply, gamma]; try linarith))
      ⟨0, by simp [lin2_apply, gamma]⟩
    convert he using 3; ext i; fin_cases i <;> (simp [lin2_apply, gamma]; try linarith)
  have hF13 : IsFace (Fset {1, 3}) P := by
    have he := isFace_exposed t (lin2 t (1 - t)) t
      (fun i => by fin_cases i <;> (simp [lin2_apply, gamma]; try nlinarith))
      ⟨1, by simp [lin2_apply, gamma]⟩
    convert he using 3; ext i; fin_cases i <;> (simp [lin2_apply, gamma]; all_goals (try linarith); try ring)
  have hF23 : IsFace (Fset {2, 3}) P := by
    have he := isFace_exposed t (lin2 (1 - t) t) t
      (fun i => by fin_cases i <;> (simp [lin2_apply, gamma]; try nlinarith))
      ⟨2, by simp [lin2_apply, gamma]⟩
    convert he using 3; ext i; fin_cases i <;> (simp [lin2_apply, gamma]; all_goals (try linarith); try ring)
  have hFP : IsFace P P := by
    refine ⟨⟨gamma t 0, subset_convexHull ℝ _ ⟨0, rfl⟩⟩, convex_convexHull ℝ _, Set.Subset.rfl, ?_⟩
    intro x hx y hy _ _ _ _; exact ⟨hx, hy⟩
  have hdiag03 : ∀ {F}, IsFace F P → gamma t 0 ∈ F → gamma t 3 ∈ F →
      gamma t 1 ∈ F ∧ gamma t 2 ∈ F := by
    intro F hF h0 h3
    have ht0 : 0 < t := by linarith
    have hs0 : 0 < 1 / (2 * t) := div_pos zero_lt_one (by linarith)
    have hs1 : 1 / (2 * t) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hmid : (1 - 1 / (2 * t)) • gamma t 0 + (1 / (2 * t)) • gamma t 3 =
        (1 - (1 / 2 : ℝ)) • gamma t 1 + (1 / 2 : ℝ) • gamma t 2 := by
      ext j; fin_cases j <;> (simp [gamma]; field_simp [ht0.ne']; try ring)
    have hmidF : (1 - (1 / 2 : ℝ)) • gamma t 1 + (1 / 2 : ℝ) • gamma t 2 ∈ F := by
      rw [← hmid]
      exact hF.2.1 h0 h3 (by linarith) hs0.le (by ring)
    exact hF.2.2.2 _ (subset_convexHull ℝ _ ⟨1, rfl⟩) _ (subset_convexHull ℝ _ ⟨2, rfl⟩)
      (1 / 2) (by norm_num) (by norm_num) hmidF
  have hdiag12 : ∀ {F}, IsFace F P → gamma t 1 ∈ F → gamma t 2 ∈ F →
      gamma t 0 ∈ F ∧ gamma t 3 ∈ F := by
    intro F hF h1 h2
    have ht0 : 0 < t := by linarith
    have hs0 : 0 < 1 / (2 * t) := div_pos zero_lt_one (by linarith)
    have hs1 : 1 / (2 * t) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hmid : (1 - (1 / 2 : ℝ)) • gamma t 1 + (1 / 2 : ℝ) • gamma t 2 =
        (1 - 1 / (2 * t)) • gamma t 0 + (1 / (2 * t)) • gamma t 3 := by
      ext j; fin_cases j <;> (simp [gamma]; field_simp [ht0.ne']; try ring)
    have hmidF : (1 - 1 / (2 * t)) • gamma t 0 + (1 / (2 * t)) • gamma t 3 ∈ F := by
      rw [← hmid]
      exact hF.2.1 h1 h2 (by norm_num) (by norm_num) (by norm_num)
    exact hF.2.2.2 _ (subset_convexHull ℝ _ ⟨0, rfl⟩) _ (subset_convexHull ℝ _ ⟨3, rfl⟩)
      (1 / (2 * t)) hs0 hs1 hmidF
  have hclassify : ∀ {F}, IsFace F P →
      F = Fset {0} ∨ F = Fset {1} ∨ F = Fset {2} ∨ F = Fset {3} ∨
      F = Fset {0, 1} ∨ F = Fset {0, 2} ∨ F = Fset {1, 3} ∨ F = Fset {2, 3} ∨ F = P := by
    intro F hF
    have hinter := face_eq_convexHull_inter (gamma t) hF
    let A : Set (Fin 4) := {i | gamma t i ∈ F}
    have hFA : F = Fset A := by
      rw [hinter]; congr 1; ext x
      simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, A]
      exact ⟨fun ⟨hx, i, hi⟩ => ⟨i, hi ▸ hx, hi⟩, fun ⟨i, hi, hx⟩ => ⟨hx ▸ hi, i, hx⟩⟩
    have hAne : A.Nonempty := by
      rcases hF.1 with ⟨x, hx⟩
      by_contra hempty
      have hA0 : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hempty
      simp only [hA0, Fset, Set.image_empty, convexHull_empty] at hFA
      rw [hFA] at hx; exact hx
    have hP_eq : Fset Set.univ = P := by simp [Fset, P]
    by_cases h0 : (0 : Fin 4) ∈ A <;> by_cases h1 : (1 : Fin 4) ∈ A <;>
      by_cases h2 : (2 : Fin 4) ∈ A <;> by_cases h3 : (3 : Fin 4) ∈ A
    · simp [hFA, hP_eq, show A = Set.univ from by ext i; fin_cases i <;> simp [h0, h1, h2, h3]]
    · exfalso; have := (hdiag12 hF h1 h2).2; exact h3 this
    · exfalso; have := (hdiag03 hF h0 h3).2; exact h2 this
    · simp [hFA, show A = {0, 1} from by ext i; fin_cases i <;> simp [h0, h1, h2, h3]]
    · exfalso; have := (hdiag03 hF h0 h3).1; exact h1 this
    · simp [hFA, show A = {0, 2} from by ext i; fin_cases i <;> simp [h0, h1, h2, h3]]
    · exfalso; have := (hdiag03 hF h0 h3).1; exact h1 this
    · simp [hFA, show A = {0} from by ext i; fin_cases i <;> simp [h0, h1, h2, h3]]
    · exfalso; have := (hdiag12 hF h1 h2).1; exact h0 this
    · exfalso; have := (hdiag12 hF h1 h2).1; exact h0 this
    · simp [hFA, show A = {1, 3} from by ext i; fin_cases i <;> simp [h0, h1, h2, h3]]
    · simp [hFA, show A = {1} from by ext i; fin_cases i <;> simp [h0, h1, h2, h3]]
    · simp [hFA, show A = {2, 3} from by ext i; fin_cases i <;> simp [h0, h1, h2, h3]]
    · simp [hFA, show A = {2} from by ext i; fin_cases i <;> simp [h0, h1, h2, h3]]
    · simp [hFA, show A = {3} from by ext i; fin_cases i <;> simp [h0, h1, h2, h3]]
    · exfalso; rcases hAne with ⟨i, hi⟩
      fin_cases i <;> exact absurd hi (by simp [h0, h1, h2, h3])
  have hdim_sing : ∀ i : Fin 4, Module.finrank ℝ (vectorSpan ℝ (Fset {i})) = 0 := by
    intro i
    simp [Fset, Set.image_singleton, convexHull_singleton, vectorSpan_singleton]
  have hdim_pair : ∀ (i j : Fin 4), i ≠ j →
      Module.finrank ℝ (vectorSpan ℝ (Fset {i, j})) = 1 := by
    intro i j hij
    have him : gamma t '' {i, j} = {gamma t i, gamma t j} := Set.image_pair (gamma t) i j
    have hvs : vectorSpan ℝ (Fset {i, j}) = ℝ ∙ (gamma t i - gamma t j) := by
      dsimp [Fset]
      rw [him, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan, vectorSpan_pair]
      rfl
    rw [hvs, finrank_span_singleton]
    exact sub_ne_zero.mpr (fun h => hij ((gamma_inj ht) h))
  have hdim_P : Module.finrank ℝ (vectorSpan ℝ P) = 2 := by
    have hvs : vectorSpan ℝ P = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have hv0 : gamma t 1 - gamma t 0 ∈ vectorSpan ℝ P :=
        vsub_mem_vectorSpan ℝ (subset_convexHull ℝ _ ⟨1, rfl⟩) (subset_convexHull ℝ _ ⟨0, rfl⟩)
      have hv1 : gamma t 2 - gamma t 0 ∈ vectorSpan ℝ P :=
        vsub_mem_vectorSpan ℝ (subset_convexHull ℝ _ ⟨2, rfl⟩) (subset_convexHull ℝ _ ⟨0, rfl⟩)
      have hsm : v 0 • (gamma t 1 - gamma t 0) + v 1 • (gamma t 2 - gamma t 0) ∈ vectorSpan ℝ P :=
        Submodule.add_mem _ (Submodule.smul_mem _ _ hv0) (Submodule.smul_mem _ _ hv1)
      convert hsm using 1
      ext k; fin_cases k <;> simp [gamma]
    rw [hvs, finrank_top, Module.finrank_fin_fun]
  have hmem_Fset : ∀ (A : Set (Fin 4)) (i : Fin 4), i ∈ A → gamma t i ∈ Fset A :=
    fun A i hi => subset_convexHull ℝ _ ⟨i, hi, rfl⟩
  have hnot_mem : ∀ (A : Set (Fin 4)) (j : Fin 4),
      (∃ ℓ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ, ∃ M : ℝ, (∀ i ∈ A, ℓ (gamma t i) = M) ∧ ℓ (gamma t j) < M) →
      gamma t j ∉ Fset A := by
    rintro A j ⟨ℓ, M, hA, hj⟩ hmem
    have hgeM : ∀ x ∈ Fset A, M ≤ ℓ x := by
      apply convexHull_min
      · rintro _ ⟨i, hi, rfl⟩; exact (hA i hi).ge
      · intro x hx y hy a b ha hb hab
        change M ≤ ℓ x at hx
        change M ≤ ℓ y at hy
        change M ≤ ℓ (a • x + b • y)
        calc
          M = a * M + b * M := by rw [← add_mul, hab, one_mul]
          _ ≤ a * ℓ x + b * ℓ y :=
            add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
          _ = ℓ (a • x + b • y) := by
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact not_le.mpr hj (hgeM (gamma t j) hmem)
  have hneq_01_02 : Fset {0, 1} ≠ Fset {0, 2} := by
    intro h
    have h1 : gamma t 1 ∈ Fset {0, 2} := h ▸ hmem_Fset _ 1 (by simp)
    exact hnot_mem {0, 2} 1 ⟨lin2 (-1) 0, 0, fun i hi => by
      rcases hi with rfl | rfl <;> simp [lin2_apply, gamma], by simp [lin2_apply, gamma]⟩ h1
  have hneq_01_13 : Fset {0, 1} ≠ Fset {1, 3} := by
    intro h
    have h0 : gamma t 0 ∈ Fset {1, 3} := h ▸ hmem_Fset _ 0 (by simp)
    exact hnot_mem {1, 3} 0 ⟨lin2 t (1 - t), t, fun i hi => by
      rcases hi with rfl | rfl <;> (simp [lin2_apply, gamma]; try ring),
      by simp [lin2_apply, gamma]; linarith⟩ h0
  have hneq_01_23 : Fset {0, 1} ≠ Fset {2, 3} := by
    intro h
    have h0 : gamma t 0 ∈ Fset {2, 3} := h ▸ hmem_Fset _ 0 (by simp)
    exact hnot_mem {2, 3} 0 ⟨lin2 (1 - t) t, t, fun i hi => by
      rcases hi with rfl | rfl <;> (simp [lin2_apply, gamma]; try ring),
      by simp [lin2_apply, gamma]; linarith⟩ h0
  have hneq_02_13 : Fset {0, 2} ≠ Fset {1, 3} := by
    intro h
    have h0 : gamma t 0 ∈ Fset {1, 3} := h ▸ hmem_Fset _ 0 (by simp)
    exact hnot_mem {1, 3} 0 ⟨lin2 t (1 - t), t, fun i hi => by
      rcases hi with rfl | rfl <;> (simp [lin2_apply, gamma]; try ring),
      by simp [lin2_apply, gamma]; linarith⟩ h0
  have hneq_02_23 : Fset {0, 2} ≠ Fset {2, 3} := by
    intro h
    have h0 : gamma t 0 ∈ Fset {2, 3} := h ▸ hmem_Fset _ 0 (by simp)
    exact hnot_mem {2, 3} 0 ⟨lin2 (1 - t) t, t, fun i hi => by
      rcases hi with rfl | rfl <;> (simp [lin2_apply, gamma]; try ring),
      by simp [lin2_apply, gamma]; linarith⟩ h0
  have hneq_13_23 : Fset {1, 3} ≠ Fset {2, 3} := by
    intro h
    have h1 : gamma t 1 ∈ Fset {2, 3} := h ▸ hmem_Fset _ 1 (by simp)
    exact hnot_mem {2, 3} 1 ⟨lin2 (1 - t) t, t, fun i hi => by
      rcases hi with rfl | rfl <;> (simp [lin2_apply, gamma]; try ring),
      by simp [lin2_apply, gamma]; linarith⟩ h1
  have hsing_inj : ∀ i j : Fin 4, Fset {i} = Fset {j} → i = j := by
    intro i j hij
    have hi : gamma t i ∈ Fset {j} := hij ▸ hmem_Fset _ i rfl
    simp [Fset, Set.image_singleton, convexHull_singleton] at hi
    exact gamma_inj ht hi
  ext k
  fin_cases k
  · have hset : {F : Set (Fin 2 → ℝ) | IsFace F P ∧ Module.finrank ℝ (vectorSpan ℝ F) = 0} =
        ({Fset {0}, Fset {1}, Fset {2}, Fset {3}} : Finset (Set (Fin 2 → ℝ))) := by
      ext F
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_ofPred_eq,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hF, hd⟩
        rcases hclassify hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exfalso; have := hdim_pair 0 1 (by decide); omega
        · exfalso; have := hdim_pair 0 2 (by decide); omega
        · exfalso; have := hdim_pair 1 3 (by decide); omega
        · exfalso; have := hdim_pair 2 3 (by decide); omega
        · exfalso; omega
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨hF0, hdim_sing 0⟩
        · exact ⟨hF1, hdim_sing 1⟩
        · exact ⟨hF2, hdim_sing 2⟩
        · exact ⟨hF3, hdim_sing 3⟩
    change Set.ncard {F : Set (Fin 2 → ℝ) | IsFace F P ∧ Module.finrank ℝ (vectorSpan ℝ F) = 0} = 4
    rw [hset, Set.ncard_coe_finset]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; exact fun h => by have := hsing_inj 2 3 h; cases this
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h) <;> [exact absurd (hsing_inj 1 2 h) (by decide); exact absurd (hsing_inj 1 3 h) (by decide)]
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h) <;>
        [exact absurd (hsing_inj 0 1 h) (by decide);
         exact absurd (hsing_inj 0 2 h) (by decide);
         exact absurd (hsing_inj 0 3 h) (by decide)]
  · have hset : {F : Set (Fin 2 → ℝ) | IsFace F P ∧ Module.finrank ℝ (vectorSpan ℝ F) = 1} =
        ({Fset {0, 1}, Fset {0, 2}, Fset {1, 3}, Fset {2, 3}} : Finset (Set (Fin 2 → ℝ))) := by
      ext F
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_ofPred_eq,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hF, hd⟩
        rcases hclassify hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exfalso; have := hdim_sing 0; omega
        · exfalso; have := hdim_sing 1; omega
        · exfalso; have := hdim_sing 2; omega
        · exfalso; have := hdim_sing 3; omega
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exfalso; omega
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨hF01, hdim_pair 0 1 (by decide)⟩
        · exact ⟨hF02, hdim_pair 0 2 (by decide)⟩
        · exact ⟨hF13, hdim_pair 1 3 (by decide)⟩
        · exact ⟨hF23, hdim_pair 2 3 (by decide)⟩
    change Set.ncard {F : Set (Fin 2 → ℝ) | IsFace F P ∧ Module.finrank ℝ (vectorSpan ℝ F) = 1} = 4
    rw [hset, Set.ncard_coe_finset]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; exact hneq_13_23
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h) <;> [exact hneq_02_13 h; exact hneq_02_23 h]
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h) <;> [exact hneq_01_02 h; exact hneq_01_13 h; exact hneq_01_23 h]
  · have hset : {F : Set (Fin 2 → ℝ) | IsFace F P ∧ Module.finrank ℝ (vectorSpan ℝ F) = 2} = {P} := by
      ext F
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hF, hd⟩
        rcases hclassify hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exfalso; have := hdim_sing 0; omega
        · exfalso; have := hdim_sing 1; omega
        · exfalso; have := hdim_sing 2; omega
        · exfalso; have := hdim_sing 3; omega
        · exfalso; have := hdim_pair 0 1 (by decide); omega
        · exfalso; have := hdim_pair 0 2 (by decide); omega
        · exfalso; have := hdim_pair 1 3 (by decide); omega
        · exfalso; have := hdim_pair 2 3 (by decide); omega
        · rfl
      · rintro rfl; exact ⟨hFP, hdim_P⟩
    change Set.ncard {F : Set (Fin 2 → ℝ) | IsFace F P ∧ Module.finrank ℝ (vectorSpan ℝ F) = 2} = 1
    rw [hset, Set.ncard_singleton]

private lemma preimage_gamma_eq_ioi :
    gamma ⁻¹' polytopesWithFVector 2 ![4, 4, 1] = Set.Ioi (1 / 2 : ℝ) := by
  ext t
  simp only [Set.mem_Ioi]
  constructor
  · intro ht
    by_contra hle
    rw [not_lt] at hle
    by_cases ht0 : 0 ≤ t
    · exact gamma_not_mem_of_nonneg_le_half ht0 hle ht
    · exact gamma_not_mem_of_neg (not_le.mp ht0) ht
  · exact gamma_mem_of_gt_half

end ConvexGeometry

end MO313517

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_313517.main) := by
  intro hmain
  have hne : (OMA.S_mo_313517.polytopesWithFVector 2 ![4, 4, 1]).Nonempty :=
    ⟨MO313517.gamma 1, MO313517.gamma_mem_of_gt_half (by norm_num)⟩
  have hcons := hmain 2 ![4, 4, 1] hne
  have hfc := MO313517.preimage_constructible_finite_or_cofinite hcons
  rw [MO313517.preimage_gamma_eq_ioi] at hfc
  exact MO313517.ioi_not_finite_or_cofinite hfc
