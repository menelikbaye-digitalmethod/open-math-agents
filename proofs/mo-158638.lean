import OMAStatements.S_mo_158638
import Mathlib.Probability.StrongLaw

open OMA.S_mo_158638
open MeasureTheory ProbabilityTheory Filter
open scoped Real Topology

private lemma norm_cexp_ofReal_mul_I_sub_le (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)‖ ≤ |x - y| := by
  have hderiv : ∀ s : ℝ,
      HasDerivAt (fun r : ℝ => Complex.exp ((r : ℂ) * Complex.I))
        (Complex.I * Complex.exp ((s : ℂ) * Complex.I)) s := by
    intro s
    have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) * Complex.I) (1 * Complex.I) s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I
    simpa [mul_comm] using h1.cexp
  have hbound : ∀ s ∈ (Set.univ : Set ℝ),
      ‖deriv (fun r : ℝ => Complex.exp ((r : ℂ) * Complex.I)) s‖ ≤ 1 := by
    intro s _
    rw [(hderiv s).deriv, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I]
  simpa [Real.norm_eq_abs] using
    (convex_univ.norm_image_sub_le_of_norm_deriv_le (fun s _ => (hderiv s).differentiableAt)
      hbound (Set.mem_univ y) (Set.mem_univ x))

private lemma charFun_sub_le_sqrt_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Ω → ℝ} (hA : AEMeasurable A P) (hB : AEMeasurable B P)
    (hB2 : MemLp B 2 P) (t : ℝ) :
    ‖charFun (P.map (fun ω => A ω + B ω)) t - charFun (P.map A) t‖ ≤
      |t| * √(P[fun ω => B ω ^ 2]) := by
  have hAB : AEMeasurable (fun ω => A ω + B ω) P := hA.add hB
  rw [charFun_apply_real, charFun_apply_real]
  have h_eq1 : ∫ x, Complex.exp (↑t * ↑x * Complex.I) ∂P.map (fun ω => A ω + B ω) =
      ∫ ω, Complex.exp (↑(t * (A ω + B ω)) * Complex.I) ∂P := by
    rw [integral_map hAB (by fun_prop)]
    congr 1; ext ω; push_cast; ring_nf
  have h_eq2 : ∫ x, Complex.exp (↑t * ↑x * Complex.I) ∂P.map A =
      ∫ ω, Complex.exp (↑(t * A ω) * Complex.I) ∂P := by
    rw [integral_map hA (by fun_prop)]
    congr 1; ext ω; push_cast; ring_nf
  rw [h_eq1, h_eq2]
  have hint1 : Integrable (fun ω => Complex.exp (↑(t * (A ω + B ω)) * Complex.I)) P := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun ω => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  have hint2 : Integrable (fun ω => Complex.exp (↑(t * A ω) * Complex.I)) P := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun ω => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  rw [← integral_sub hint1 hint2]
  have hB1 : Integrable B P := memLp_one_iff_integrable.mp (hB2.mono_exponent (by simp))
  calc ‖∫ ω, Complex.exp (↑(t * (A ω + B ω)) * Complex.I) -
        Complex.exp (↑(t * A ω) * Complex.I) ∂P‖
      ≤ ∫ ω, ‖Complex.exp (↑(t * (A ω + B ω)) * Complex.I) -
          Complex.exp (↑(t * A ω) * Complex.I)‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, |t| * |B ω| ∂P := by
        refine integral_mono (hint1.sub hint2).norm (hB1.abs.const_mul |t|) fun ω => ?_
        calc ‖Complex.exp (↑(t * (A ω + B ω)) * Complex.I) -
              Complex.exp (↑(t * A ω) * Complex.I)‖
            ≤ |t * (A ω + B ω) - t * A ω| := norm_cexp_ofReal_mul_I_sub_le _ _
          _ = |t| * |B ω| := by rw [mul_add, add_sub_cancel_left, abs_mul]
    _ = |t| * ∫ ω, |B ω| ∂P := integral_const_mul _ _
    _ ≤ |t| * √(∫ ω, B ω ^ 2 ∂P) := by
        gcongr
        refine Real.le_sqrt_of_sq_le ?_
        let m : ℝ := ∫ ω, |B ω| ∂P
        have hB_sq : Integrable (fun ω => B ω ^ 2) P :=
          (memLp_two_iff_integrable_sq hB2.aestronglyMeasurable).mp hB2
        have hnonneg : 0 ≤ ∫ ω, (|B ω| - m) ^ 2 ∂P :=
          integral_nonneg fun ω => sq_nonneg _
        have hexp : (fun ω => (|B ω| - m) ^ 2) =
            fun ω => B ω ^ 2 - 2 * m * |B ω| + m ^ 2 := by
          ext ω; rw [sub_sq, sq_abs]; ring
        have hint_2m : Integrable (fun ω => 2 * m * |B ω|) P := hB1.abs.const_mul _
        have h1 : Integrable (fun ω => B ω ^ 2 - 2 * m * |B ω|) P := hB_sq.sub hint_2m
        rw [hexp, integral_add h1 (integrable_const _),
          integral_sub hB_sq hint_2m, integral_const_mul, integral_const] at hnonneg
        simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at hnonneg
        change 0 ≤ (∫ ω, B ω ^ 2 ∂P) - 2 * m * m + m ^ 2 at hnonneg
        linarith

private lemma block_iIndepFun_and_ident {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZ_ind : iIndepFun Z P)
    (hZ_id : ∀ i, IdentDistrib (Z i) (Z 0) P P) (B : ℕ) (hB : 0 < B) :
    iIndepFun (fun (j : ℕ) (ω : Ω) (r : Fin B) => Z (j * B + r.1) ω) P ∧
    ∀ j, IdentDistrib (fun ω (r : Fin B) => Z (j * B + r.1) ω)
      (fun ω (r : Fin B) => Z r.1 ω) P P := by
  let W : ℕ → Ω → (Fin B → ℝ) := fun j ω r => Z (j * B + r.1) ω
  have mZ : ∀ i, AEMeasurable (Z i) P := fun i => (hZ_id i).aemeasurable_fst
  have mW : ∀ j, AEMeasurable (W j) P := fun j => aemeasurable_pi_lambda _ fun r => mZ _
  have hdisj : ∀ j : ℕ, ∀ s : Finset ℕ, j ∉ s →
      Disjoint (Finset.image (fun r : Fin B => j * B + r.1) Finset.univ)
        (s.biUnion fun k => Finset.image (fun r : Fin B => k * B + r.1) Finset.univ) := by
    intro j s hjs
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx1
    obtain ⟨r1, _, rfl⟩ := hx1
    rw [Finset.mem_biUnion] at hx2
    obtain ⟨k, hks, hk⟩ := hx2
    rw [Finset.mem_image] at hk
    obtain ⟨r2, _, hkeq⟩ := hk
    have hjk : j = k := by
      have h1 : (j * B + r1.1) / B = j := by
        rw [mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt r1.2, add_zero]
      have h2 : (k * B + r2.1) / B = k := by
        rw [mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt r2.2, add_zero]
      rw [← hkeq] at h1
      exact h1.symm.trans h2
    exact hjs (hjk ▸ hks)
  have hind_set : ∀ s : Finset ℕ, iIndepFun (s.restrict W) P := by
    intro s
    change iIndepFun (fun k : s => W k.1) P
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun k : s => mW k.1)]
    apply (Measure.pi_eq fun t ht => ?_).symm
    have hmap : P.map (fun ω (k : s) => W k.1 ω) (Set.univ.pi t) =
        P (⋂ k : s, (W k.1) ⁻¹' t k) := by
      rw [Measure.map_apply_of_aemeasurable (aemeasurable_pi_lambda _ fun k => mW k.1)
        (.univ_pi ht)]
      congr 1; ext ω; simp [W]
    have hprod : (∏ k : s, P.map (W k.1) (t k)) = ∏ k : s, P ((W k.1) ⁻¹' t k) := by
      congr 1; ext k
      rw [Measure.map_apply_of_aemeasurable (mW k.1) (ht k)]
    rw [hmap, hprod]
    clear hmap hprod
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s' hjs' ih =>
      let S_j := Finset.image (fun r : Fin B => j * B + r.1) Finset.univ
      let T := s'.biUnion fun k => Finset.image (fun r : Fin B => k * B + r.1) Finset.univ
      have hind_fin : IndepFun (fun ω (i : S_j) => Z i.1 ω) (fun ω (i : T) => Z i.1 ω) P :=
        hZ_ind.indepFun_finset₀ S_j T (hdisj j s' hjs') mZ
      let g1 : (S_j → ℝ) → (Fin B → ℝ) := fun v r =>
        v ⟨j * B + r.1, Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩⟩
      let g2 : (T → ℝ) → (s' → Fin B → ℝ) := fun v k r =>
        v ⟨k.1 * B + r.1, Finset.mem_biUnion.mpr
          ⟨k.1, k.2, Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩⟩⟩
      have hg1 : Measurable g1 := measurable_pi_lambda _ fun _ => measurable_pi_apply _
      have hg2 : Measurable g2 := measurable_pi_lambda _ fun _ => measurable_pi_lambda _ fun _ =>
        measurable_pi_apply _
      have hind_pair : IndepFun (W j) (fun ω (k : s') => W k.1 ω) P := by
        convert hind_fin.comp hg1 hg2 using 1 <;> rfl
      let tj := t ⟨j, Finset.mem_insert_self j s'⟩
      let ts' : s' → Set (Fin B → ℝ) := fun k => t ⟨k.1, Finset.mem_insert_of_mem k.2⟩
      have htj : MeasurableSet tj := ht _
      have hts' : ∀ k : s', MeasurableSet (ts' k) := fun k => ht _
      have hinter : (⋂ k : ↑(insert j s'), (W k.1) ⁻¹' t k) =
          (W j) ⁻¹' tj ∩ (fun ω (k : s') => W k.1 ω) ⁻¹' (Set.univ.pi ts') := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
          forall_true_left, Subtype.forall, Finset.mem_insert]
        constructor
        · intro h
          exact ⟨h j (Or.inl rfl), fun k hk => h k (Or.inr hk)⟩
        · rintro ⟨h1, h2⟩ k (rfl | hk)
          · exact h1
          · exact h2 k hk
      rw [hinter, hind_pair.measure_inter_preimage_eq_mul _ _ htj (.univ_pi hts')]
      have hpi_eq : P ((fun ω (k : s') => W k.1 ω) ⁻¹' Set.univ.pi ts') =
          P (⋂ k : s', (W k.1) ⁻¹' ts' k) := by
        congr 1; ext ω; simp
      rw [hpi_eq, ih ts' hts']
      symm
      rw [← Finset.mul_prod_erase (Finset.univ : Finset ↑(insert j s'))
        (fun k : ↑(insert j s') => P (W k.1 ⁻¹' t k))
        (Finset.mem_univ ⟨j, Finset.mem_insert_self j s'⟩)]
      congr 1
      symm
      refine Finset.prod_bij (fun (k : s') _ => ⟨k.1, Finset.mem_insert_of_mem k.2⟩)
        (fun k _ => Finset.mem_erase.mpr ⟨by
          simp only [ne_eq, Subtype.ext_iff]
          rintro rfl
          exact hjs' k.2, Finset.mem_univ _⟩)
        (fun a _ b _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
        (fun b hb => by
          rcases Finset.mem_insert.mp b.2 with hb_eq | hb_mem
          · exfalso
            have hne := (Finset.mem_erase.mp hb).1
            exact hne (Subtype.ext hb_eq)
          · exact ⟨⟨b.1, hb_mem⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
        (fun _ _ => rfl)
  have hW0 : W 0 = fun ω (r : Fin B) => Z r.1 ω := by ext ω r; simp [W]
  refine ⟨iIndepFun_iff_finset.mpr hind_set, fun j => ?_⟩
  rw [← hW0]
  refine ⟨mW j, mW 0, ?_⟩
  have hinj : ∀ k : ℕ, Function.Injective (fun r : Fin B => k * B + r.1) := by
    intro k r1 r2 h
    ext
    dsimp only at h
    omega
  have hj := (hZ_ind.precomp (hinj j)).map_fun_eq_pi_map (fun r => mZ _)
  have h0 := (hZ_ind.precomp (hinj 0)).map_fun_eq_pi_map (fun r => mZ _)
  change P.map (fun ω (r : Fin B) => Z (j * B + r.1) ω) =
      P.map (fun ω (r : Fin B) => Z (0 * B + r.1) ω)
  rw [hj, h0]
  congr 1; ext r : 1
  rw [(hZ_id (j * B + r.1)).map_eq, (hZ_id (0 * B + r.1)).map_eq]

private lemma memLp_two_mul_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Ω → ℝ} (hAB : A ⟂ᵢ[P] B)
    (hA : MemLp A 2 P) (hB : MemLp B 2 P) : MemLp (fun ω => A ω * B ω) 2 P := by
  have hAsq : Integrable (fun ω => A ω ^ 2) P :=
    (memLp_two_iff_integrable_sq hA.aestronglyMeasurable).mp hA
  have hBsq : Integrable (fun ω => B ω ^ 2) P :=
    (memLp_two_iff_integrable_sq hB.aestronglyMeasurable).mp hB
  have hind_sq : (fun ω => A ω ^ 2) ⟂ᵢ[P] (fun ω => B ω ^ 2) :=
    hAB.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hint_sq : Integrable (fun ω => (A ω * B ω) ^ 2) P := by
    have heq : (fun ω => (A ω * B ω) ^ 2) = fun ω => A ω ^ 2 * B ω ^ 2 := by ext ω; ring
    rw [heq]
    exact hind_sq.integrable_mul hAsq hBsq
  exact (memLp_two_iff_integrable_sq (hA.aestronglyMeasurable.mul hB.aestronglyMeasurable)).mpr hint_sq

private lemma integral_mul_adj_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZ_ind : iIndepFun Z P)
    (hZ_mem : ∀ i, MemLp (Z i) 2 P) (hZ_mean : ∀ i, P[Z i] = 0)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b) :
    P[fun ω => (Z a ω * Z (a - 1) ω) * (Z b ω * Z (b - 1) ω)] = 0 := by
  wlog hlt : a < b generalizing a b
  · have hba : b < a := lt_of_le_of_ne (not_lt.mp hlt) hab.symm
    have h := this hb ha hab.symm hba
    simpa [mul_comm] using h
  have hnot : b ∉ ({a, a - 1, b - 1} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hind : IndepFun (fun ω => (Z a ω * Z (a - 1) ω * Z (b - 1) ω)) (Z b) P := by
    have h_fin := hZ_ind.indepFun_finset₀ ({a, a - 1, b - 1} : Finset ℕ) {b}
      (Finset.disjoint_singleton_right.mpr hnot) (fun i => (hZ_mem i).aemeasurable)
    let g1 : (({a, a - 1, b - 1} : Finset ℕ) → ℝ) → ℝ := fun v =>
      v ⟨a, by simp⟩ * v ⟨a - 1, by simp⟩ * v ⟨b - 1, by simp⟩
    let g2 : (({b} : Finset ℕ) → ℝ) → ℝ := fun v => v ⟨b, by simp⟩
    have hg1 : Measurable g1 := by fun_prop
    have hg2 : Measurable g2 := by fun_prop
    convert h_fin.comp hg1 hg2 using 1
    · rfl
    · rfl
  have ha1 : MemLp (Z (a - 1)) 2 P := hZ_mem _
  have hb1 : MemLp (Z (b - 1)) 2 P := hZ_mem _
  have hint_prod : Integrable (fun ω => Z a ω * Z (a - 1) ω * Z (b - 1) ω) P := by
    have h12 : MemLp (fun ω => Z a ω * Z (a - 1) ω) 2 P :=
      memLp_two_mul_of_indep (hZ_ind.indepFun (by omega)) (hZ_mem a) ha1
    exact h12.integrable_mul hb1
  have hint_b : Integrable (Z b) P := memLp_one_iff_integrable.mp ((hZ_mem b).mono_exponent (by simp))
  have heq : (fun ω => (Z a ω * Z (a - 1) ω) * (Z b ω * Z (b - 1) ω)) =
      fun ω => (Z a ω * Z (a - 1) ω * Z (b - 1) ω) * Z b ω := by
    ext ω; ring
  rw [heq]
  change P[(fun ω => Z a ω * Z (a - 1) ω * Z (b - 1) ω) * Z b] = 0
  rw [hind.integral_mul_eq_mul_integral hint_prod.aestronglyMeasurable hint_b.aestronglyMeasurable,
    hZ_mean b, mul_zero]

private lemma variance_adj_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZ_ind : iIndepFun Z P)
    (hZ_mem : ∀ i, MemLp (Z i) 2 P) (hZ_mean : ∀ i, P[Z i] = 0)
    (hZ_var : ∀ i, P[fun ω => Z i ω ^ 2] = P[fun ω => Z 0 ω ^ 2])
    (S : Finset ℕ) (hS : ∀ t ∈ S, 1 ≤ t) :
    P[fun ω => (∑ t ∈ S, Z t ω * Z (t - 1) ω) ^ 2] =
      (S.card : ℝ) * (P[fun ω => Z 0 ω ^ 2]) ^ 2 := by
  have hsq : (fun ω => (∑ t ∈ S, Z t ω * Z (t - 1) ω) ^ 2) =
      fun ω => ∑ t₁ ∈ S, ∑ t₂ ∈ S, (Z t₁ ω * Z (t₁ - 1) ω) * (Z t₂ ω * Z (t₂ - 1) ω) := by
    ext ω; rw [sq, Finset.sum_mul_sum]
  rw [hsq]
  have hint_pair : ∀ t₁ ∈ S, ∀ t₂ ∈ S,
      Integrable (fun ω => (Z t₁ ω * Z (t₁ - 1) ω) * (Z t₂ ω * Z (t₂ - 1) ω)) P := by
    intro t₁ ht₁ t₂ ht₂
    have hm1 : MemLp (fun ω => Z t₁ ω * Z (t₁ - 1) ω) 2 P :=
      memLp_two_mul_of_indep (hZ_ind.indepFun (by have := hS t₁ ht₁; omega)) (hZ_mem _) (hZ_mem _)
    have hm2 : MemLp (fun ω => Z t₂ ω * Z (t₂ - 1) ω) 2 P :=
      memLp_two_mul_of_indep (hZ_ind.indepFun (by have := hS t₂ ht₂; omega)) (hZ_mem _) (hZ_mem _)
    exact hm1.integrable_mul hm2
  rw [integral_finsetSum _ fun t₁ ht₁ =>
    integrable_finsetSum _ fun t₂ ht₂ => hint_pair t₁ ht₁ t₂ ht₂]
  have h_each : ∀ t₁ ∈ S, (∑ t₂ ∈ S, P[fun ω => (Z t₁ ω * Z (t₁ - 1) ω) * (Z t₂ ω * Z (t₂ - 1) ω)]) =
      (P[fun ω => Z 0 ω ^ 2]) ^ 2 := by
    intro t₁ ht₁
    have hsplit : (∑ t₂ ∈ S, P[fun ω => (Z t₁ ω * Z (t₁ - 1) ω) * (Z t₂ ω * Z (t₂ - 1) ω)]) =
        ∑ t₂ ∈ S, if t₂ = t₁ then (P[fun ω => Z 0 ω ^ 2]) ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun t₂ ht₂ => ?_
      split_ifs with heqt
      · rw [heqt]
        have hind1 : (fun ω => Z t₁ ω ^ 2) ⟂ᵢ[P] (fun ω => Z (t₁ - 1) ω ^ 2) :=
          (hZ_ind.indepFun (by have := hS t₁ ht₁; omega)).comp
            (measurable_id.pow_const 2) (measurable_id.pow_const 2)
        have hsq1 : Integrable (fun ω => Z t₁ ω ^ 2) P :=
          (memLp_two_iff_integrable_sq (hZ_mem t₁).aestronglyMeasurable).mp (hZ_mem t₁)
        have hsq2 : Integrable (fun ω => Z (t₁ - 1) ω ^ 2) P :=
          (memLp_two_iff_integrable_sq (hZ_mem _).aestronglyMeasurable).mp (hZ_mem _)
        have heq : (fun ω => (Z t₁ ω * Z (t₁ - 1) ω) * (Z t₁ ω * Z (t₁ - 1) ω)) =
            fun ω => Z t₁ ω ^ 2 * Z (t₁ - 1) ω ^ 2 := by ext ω; ring
        rw [heq]
        change P[(fun ω => Z t₁ ω ^ 2) * (fun ω => Z (t₁ - 1) ω ^ 2)] = _
        rw [hind1.integral_mul_eq_mul_integral hsq1.aestronglyMeasurable hsq2.aestronglyMeasurable,
          hZ_var t₁, hZ_var (t₁ - 1), sq]
      · exact integral_mul_adj_eq_zero hZ_ind hZ_mem hZ_mean (hS t₁ ht₁) (hS t₂ ht₂) (Ne.symm heqt)
    rw [hsplit, Finset.sum_ite_eq', if_pos ht₁]
  have h_outer : (∑ t₁ ∈ S, P[fun ω => ∑ t₂ ∈ S, (Z t₁ ω * Z (t₁ - 1) ω) * (Z t₂ ω * Z (t₂ - 1) ω)]) =
      ∑ _t₁ ∈ S, (P[fun ω => Z 0 ω ^ 2]) ^ 2 :=
    Finset.sum_congr rfl fun t₁ ht₁ => by
      rw [integral_finsetSum _ fun t₂ ht₂ => hint_pair t₁ ht₁ t₂ ht₂]
      exact h_each t₁ ht₁
  rw [h_outer, Finset.sum_const, nsmul_eq_mul]

private lemma variance_indep_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZ_ind : iIndepFun Z P)
    (hZ_mem : ∀ i, MemLp (Z i) 2 P) (hZ_mean : ∀ i, P[Z i] = 0)
    (hZ_var : ∀ i, P[fun ω => Z i ω ^ 2] = P[fun ω => Z 0 ω ^ 2])
    (S : Finset ℕ) :
    P[fun ω => (∑ t ∈ S, Z t ω) ^ 2] = (S.card : ℝ) * P[fun ω => Z 0 ω ^ 2] := by
  have hsq : (fun ω => (∑ t ∈ S, Z t ω) ^ 2) =
      fun ω => ∑ t₁ ∈ S, ∑ t₂ ∈ S, Z t₁ ω * Z t₂ ω := by
    ext ω; rw [sq, Finset.sum_mul_sum]
  rw [hsq]
  have hint_pair : ∀ t₁ ∈ S, ∀ t₂ ∈ S, Integrable (fun ω => Z t₁ ω * Z t₂ ω) P :=
    fun t₁ _ t₂ _ => (hZ_mem t₁).integrable_mul (hZ_mem t₂)
  rw [integral_finsetSum _ fun t₁ ht₁ =>
    integrable_finsetSum _ fun t₂ ht₂ => hint_pair t₁ ht₁ t₂ ht₂]
  have h_each : ∀ t₁ ∈ S, (∑ t₂ ∈ S, P[fun ω => Z t₁ ω * Z t₂ ω]) = P[fun ω => Z 0 ω ^ 2] := by
    intro t₁ ht₁
    have hsplit : (∑ t₂ ∈ S, P[fun ω => Z t₁ ω * Z t₂ ω]) =
        ∑ t₂ ∈ S, if t₂ = t₁ then P[fun ω => Z 0 ω ^ 2] else 0 := by
      refine Finset.sum_congr rfl fun t₂ ht₂ => ?_
      split_ifs with heqt
      · rw [heqt]
        simpa [sq] using hZ_var t₁
      · change P[Z t₁ * Z t₂] = 0
        rw [(hZ_ind.indepFun (Ne.symm heqt)).integral_mul_eq_mul_integral
          (hZ_mem t₁).aestronglyMeasurable (hZ_mem t₂).aestronglyMeasurable, hZ_mean t₁, zero_mul]
    rw [hsplit, Finset.sum_ite_eq', if_pos ht₁]
  have h_outer : (∑ t₁ ∈ S, P[fun ω => ∑ t₂ ∈ S, Z t₁ ω * Z t₂ ω]) =
      ∑ _t₁ ∈ S, P[fun ω => Z 0 ω ^ 2] :=
    Finset.sum_congr rfl fun t₁ ht₁ => by
      rw [integral_finsetSum _ fun t₂ ht₂ => hint_pair t₁ ht₁ t₂ ht₂]
      exact h_each t₁ ht₁
  rw [h_outer, Finset.sum_const, nsmul_eq_mul]

private lemma tendstoInMeasure_mul_of_memLp_two_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : ℕ → Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hA_int : ∀ n, Integrable (fun ω => A n ω ^ 2) P)
    (hA_sq : ∀ n, P[fun ω => A n ω ^ 2] ≤ C) (hB_tend : TendstoInMeasure P B atTop 0) :
    TendstoInMeasure P (fun n ω => A n ω * B n ω) atTop 0 := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hB_tend ⊢
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro η hη
  let M : ℝ := √((2 * C + 2) / η)
  have hM : 0 < M := Real.sqrt_pos.mpr (by positivity)
  have hMsq : M ^ 2 = (2 * C + 2) / η := Real.sq_sqrt (by positivity)
  have hB_ev := (Metric.tendsto_nhds.mp (hB_tend (ε / M) (div_pos hε hM))) (η / 2) (half_pos hη)
  filter_upwards [hB_ev] with n hn
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg, Pi.zero_apply,
    Real.norm_eq_abs] at hn ⊢
  have hsub : {ω | ε ≤ |A n ω * B n ω|} ⊆ {ω | M ≤ |A n ω|} ∪ {ω | ε / M ≤ |B n ω|} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have hmul : |A n ω * B n ω| < M * (ε / M) := by
      rw [abs_mul]
      exact mul_lt_mul'' hnot.1 hnot.2 (abs_nonneg _) (abs_nonneg _)
    rw [mul_div_cancel₀ _ (ne_of_gt hM)] at hmul
    exact (not_le_of_gt hmul) hω
  have hm_union : P.real {ω | ε ≤ |A n ω * B n ω|} ≤
      P.real {ω | M ≤ |A n ω|} + P.real {ω | ε / M ≤ |B n ω|} :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hA_markov : P.real {ω | M ≤ |A n ω|} ≤ C / M ^ 2 := by
    have hsubA : {ω | M ≤ |A n ω|} ⊆ {ω | M ^ 2 ≤ A n ω ^ 2} := by
      intro ω hω
      rw [Set.mem_ofPred_eq, ← sq_abs (A n ω)]
      exact sq_le_sq.mpr (by simpa [abs_of_pos hM] using hω)
    have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω => sq_nonneg (A n ω))
      (hA_int n) (M ^ 2)
    have hmk' : M ^ 2 * P.real {ω | M ^ 2 ≤ A n ω ^ 2} ≤ P[fun ω => A n ω ^ 2] := hmk
    have hm1 : P.real {ω | M ≤ |A n ω|} ≤ P.real {ω | M ^ 2 ≤ A n ω ^ 2} := measureReal_mono hsubA
    have hM2pos : 0 < M ^ 2 := pow_pos hM 2
    rw [le_div_iff₀' hM2pos]
    exact (mul_le_mul_of_nonneg_left hm1 (le_of_lt hM2pos)).trans (hmk'.trans (hA_sq n))
  have hCM : C / M ^ 2 < η / 2 := by
    rw [hMsq, div_div_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  have hfin : P.real {ω | ε ≤ |A n ω * B n ω|} < η := by linarith
  simpa using hfin

private lemma tendstoInMeasure_of_integral_abs_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : ℕ → Ω → ℝ}
    (hA_int : ∀ n, Integrable (fun ω => |A n ω|) P)
    (hA_tend : Tendsto (fun n => P[fun ω => |A n ω|]) atTop (𝓝 0)) :
    TendstoInMeasure P A atTop 0 := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro η hη
  have h_ev := (Metric.tendsto_nhds.mp hA_tend) (ε * η) (mul_pos hε hη)
  filter_upwards [h_ev] with n hn
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _),
    abs_of_nonneg measureReal_nonneg, Pi.zero_apply, Real.norm_eq_abs] at hn ⊢
  have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω => abs_nonneg (A n ω))
    (hA_int n) ε
  have hmk' : ε * P.real {ω | ε ≤ |A n ω|} ≤ P[fun ω => |A n ω|] := hmk
  nlinarith

private lemma lag1_sum_tendstoInDistribution {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {Z : ℕ → Ω → ℝ} {Y : Ω' → ℝ} {v : ℝ} (_hv_nonneg : 0 ≤ v)
    (hY : HasLaw Y (gaussianReal 0 1) P')
    (hZ_ind : iIndepFun Z P) (hZ_id : ∀ t, IdentDistrib (Z t) (Z 0) P P)
    (hZ_mem : ∀ t, MemLp (Z t) 2 P) (hZ_mean : ∀ t, P[Z t] = 0)
    (hZ_var : ∀ t, P[fun ω => Z t ω ^ 2] = v) :
    TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * ∑ t ∈ Finset.Icc 1 n, Z t ω * Z (t - 1) ω)
      atTop (fun ω' => v * Y ω') (fun _ => P) P' := by
  let S_n : ℕ → Ω → ℝ := fun n ω => (√(n : ℝ))⁻¹ * ∑ t ∈ Finset.Icc 1 n, Z t ω * Z (t - 1) ω
  have hS_aem : ∀ n, AEMeasurable (S_n n) P := fun n =>
    .const_mul (Finset.aemeasurable_fun_sum _ fun t _ =>
      (hZ_mem t).aemeasurable.mul (hZ_mem (t - 1)).aemeasurable) _
  let v_sq : NNReal := ⟨v ^ 2, sq_nonneg v⟩
  have hY_sq : HasLaw (fun ω' => v * Y ω') (gaussianReal 0 v_sq) P' := by
    convert gaussianReal_mul_const hY v using 1
    · ext ω'; ring
    · simp only [mul_zero, mul_one]; rfl
  refine ⟨hS_aem, hY_sq.aemeasurable, ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun t => ?_⟩
  simp only [ProbabilityMeasure.coe_mk]
  have hv_exp : Complex.exp ((t : ℂ) * (0 : ℝ) * Complex.I - (v_sq : ℂ) * (t : ℂ) ^ 2 / 2) =
      Complex.exp (-((v : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2)) := by
    have h1 : (v_sq : ℝ) = v ^ 2 := rfl
    simp [h1]
  rw [hY_sq.map_eq, charFun_gaussianReal, hv_exp]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hexp_tend : Tendsto (fun B : ℕ =>
      Complex.exp (-(((B : ℝ) - 1) / B * v ^ 2 : ℝ) * (t : ℂ) ^ 2 / 2))
      atTop (𝓝 (Complex.exp (-((v : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2)))) := by
    have hcoef : Tendsto (fun B : ℕ => ((B : ℝ) - 1) / (B : ℝ)) atTop (𝓝 1) := by
      have h1 : (fun B : ℕ => ((B : ℝ) - 1) / (B : ℝ)) =ᶠ[atTop]
          (fun B : ℕ => 1 - (B : ℝ)⁻¹) := by
        filter_upwards [eventually_ge_atTop 1] with B hB
        have hB0 : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp
      rw [tendsto_congr' h1]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have hc : Continuous (fun r : ℝ =>
        Complex.exp (-((r * v ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)) := by fun_prop
    simpa [Function.comp_def, neg_mul, neg_div] using (hc.tendsto 1).comp hcoef
  have hB_small : Tendsto (fun B : ℕ => |t| * √(2 * v ^ 2 / B)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun B : ℕ => 2 * v ^ 2 / (B : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun B : ℕ => |t| * √(2 * v ^ 2 / (B : ℝ))) atTop (𝓝 (|t| * √0)) :=
      (continuous_const.mul Real.continuous_sqrt).continuousAt.tendsto.comp h1
    simpa using h2
  have hB_ev1 := (Metric.tendsto_nhds.mp hexp_tend) (ε / 3) (by positivity)
  have hB_ev2 := (Metric.tendsto_nhds.mp hB_small) (ε / 3) (by positivity)
  obtain ⟨B, hB2, hB_exp, hB_err⟩ :=
    ((eventually_ge_atTop 2).and (hB_ev1.and hB_ev2)).exists
  simp only [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (abs_nonneg t) (Real.sqrt_nonneg _))] at hB_err
  have hB_pos : 0 < B := by omega
  let U : ℕ → Ω → ℝ := fun j ω =>
    ∑ r : Fin (B - 1), Z (j * B + r.1 + 1) ω * Z (j * B + r.1) ω
  obtain ⟨hW_ind, hW_id⟩ := block_iIndepFun_and_ident hZ_ind hZ_id B hB_pos
  let F_U : (Fin B → ℝ) → ℝ := fun vec =>
    ∑ r : Fin (B - 1), vec ⟨r.1 + 1, by omega⟩ * vec ⟨r.1, by omega⟩
  have hF_U : Measurable F_U := by fun_prop
  have hU_ind : iIndepFun U P := hW_ind.comp (fun _ => F_U) (fun _ => hF_U)
  have hU_id : ∀ j, IdentDistrib (U j) (U 0) P P := fun j => by
    convert (hW_id j).comp hF_U using 1 <;> ext ω <;>
      simp only [Function.comp_apply, U, F_U, add_assoc, Nat.zero_mul, Nat.zero_add]
  have hU_mem0 : MemLp (U 0) 2 P := by
    refine memLp_finsetSum Finset.univ fun r _ => ?_
    exact memLp_two_mul_of_indep (hZ_ind.indepFun (by omega)) (hZ_mem _) (hZ_mem _)
  have hU_mean0 : P[U 0] = 0 := by
    have hint_r : ∀ r : Fin (B - 1),
        Integrable (fun ω => Z (0 * B + r.1 + 1) ω * Z (0 * B + r.1) ω) P := fun r =>
      memLp_one_iff_integrable.mp
        ((memLp_two_mul_of_indep (hZ_ind.indepFun (by omega)) (hZ_mem _) (hZ_mem _)).mono_exponent
          (by simp))
    change P[fun ω => ∑ r : Fin (B - 1), Z (0 * B + r.1 + 1) ω * Z (0 * B + r.1) ω] = 0
    rw [integral_finsetSum _ fun r _ => hint_r r]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hind_r := hZ_ind.indepFun (i := 0 * B + r.1 + 1) (j := 0 * B + r.1) (by omega)
    change P[Z (0 * B + r.1 + 1) * Z (0 * B + r.1)] = 0
    rw [hind_r.integral_mul_eq_mul_integral (hZ_mem _).aestronglyMeasurable
      (hZ_mem _).aestronglyMeasurable, hZ_mean _, zero_mul]
  have hU_var0 : Var[U 0; P] = ((B : ℝ) - 1) * v ^ 2 := by
    rw [variance_eq_integral (hU_id 0).aemeasurable_fst, hU_mean0]
    simp only [sub_zero]
    let S_U := (Finset.range (B - 1)).image (fun r => r + 1)
    have hU_eq : (fun ω => U 0 ω ^ 2) =
        fun ω => (∑ x ∈ S_U, Z x ω * Z (x - 1) ω) ^ 2 := by
      ext ω; congr 1
      dsimp only [U, S_U]
      rw [Finset.sum_image (by intro x _ y _ h; dsimp only at h; omega), ← Fin.sum_univ_eq_sum_range]
      congr 1; ext r; simp
    rw [hU_eq, variance_adj_sum hZ_ind hZ_mem hZ_mean (fun i => (hZ_var i).trans (hZ_var 0).symm) S_U
      (fun x hx => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx; omega)]
    have hcard : S_U.card = B - 1 := by
      rw [Finset.card_image_of_injective _ (fun x y h => by omega), Finset.card_range]
    rw [hcard, hZ_var 0, Nat.cast_sub (by omega), Nat.cast_one]
  let vB : ℝ := ((B : ℝ) - 1) / B * v ^ 2
  have hvB_nonneg : 0 ≤ vB := by
    have : (1 : ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
    positivity
  let A_m : ℕ → Ω → ℝ := fun m ω => (√((m : ℝ) * B))⁻¹ * ∑ j ∈ Finset.range m, U j ω
  have hA_aem : ∀ m, AEMeasurable (A_m m) P := fun m =>
    .const_mul (Finset.aemeasurable_fun_sum _ fun j _ => (hU_id j).aemeasurable_fst) _
  have hA_dist : TendstoInDistribution A_m atTop (fun ω' => √vB * Y ω') (fun _ => P) P' := by
    have hU_clt := tendstoInDistribution_inv_sqrt_mul_sum_sub
      (Y := fun ω' => √Var[U 0; P] * Y ω')
      (by
        convert gaussianReal_mul_const hY √Var[U 0; P] using 1
        · ext ω'; ring
        · congr 1
          · simp
          · ext; simp [Real.sq_sqrt (variance_nonneg _ _), variance_nonneg])
      hU_mem0 hU_ind hU_id
    have hscaled := hU_clt.continuous_comp (g := fun x => (√(B : ℝ))⁻¹ * x) (by fun_prop)
    refine hscaled.congr (fun m => ae_of_all P fun ω => ?_) (ae_of_all P' fun ω' => ?_)
    · simp only [Function.comp_def, hU_mean0, mul_zero, sub_zero, A_m]
      rw [← mul_assoc, ← mul_inv, mul_comm (√(B : ℝ)) (√(m : ℝ)),
        ← Real.sqrt_mul (Nat.cast_nonneg _)]
    · simp only [Function.comp_def, hU_var0, vB]
      rw [← mul_assoc, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
      congr 2; field_simp
  have hA_char : Tendsto (fun m => charFun (P.map (A_m m)) t) atTop
      (𝓝 (Complex.exp (-((vB : ℂ) * (t : ℂ) ^ 2 / 2)))) := by
    have ht := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hA_dist.tendsto) t
    simp only [ProbabilityMeasure.coe_mk] at ht
    have hY_vB : HasLaw (fun ω' => √vB * Y ω') (gaussianReal 0 vB.toNNReal) P' := by
      convert gaussianReal_mul_const hY √vB using 1
      · ext ω'; ring
      · congr 1
        · simp
        · ext; simp [Real.sq_sqrt hvB_nonneg, hvB_nonneg]
    rw [hY_vB.map_eq, charFun_gaussianReal] at ht
    simpa [Real.coe_toNNReal _ hvB_nonneg, neg_div] using ht
  have hm_tend : Tendsto (fun n : ℕ => n / B) atTop atTop :=
    tendsto_atTop_atTop.mpr fun k => ⟨k * B, fun n hn => (Nat.le_div_iff_mul_le hB_pos).mpr hn⟩
  have hAn_char : Tendsto (fun n => charFun (P.map (A_m (n / B))) t) atTop
      (𝓝 (Complex.exp (-((vB : ℂ) * (t : ℂ) ^ 2 / 2)))) := hA_char.comp hm_tend
  have hAn_ev := (Metric.tendsto_nhds.mp hAn_char) (ε / 3) (by positivity)
  have hdiff_bound : ∀ n : ℕ, 1 ≤ n →
      P[fun ω => (S_n n ω - A_m (n / B) ω) ^ 2] ≤
        2 * (1 - √(((n / B : ℕ) * B : ℝ) / n)) ^ 2 * v ^ 2 +
          2 * ((B : ℝ) / n + 1 / B) * v ^ 2 := by
    intro n hn
    let m := n / B
    let Good : Finset ℕ := (Finset.range m).biUnion fun j =>
      (Finset.range (B - 1)).image (fun r => j * B + r + 1)
    have hGood_sub : Good ⊆ Finset.Icc 1 n := by
      intro x hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨j, hj, hr⟩ := hx
      rw [Finset.mem_image] at hr
      obtain ⟨r, hr', rfl⟩ := hr
      rw [Finset.mem_Icc]
      rw [Finset.mem_range] at hj hr'
      have hmle : m * B ≤ n := Nat.div_mul_le_self n B
      have hj1 : (j + 1) * B ≤ m * B := Nat.mul_le_mul_right B hj
      have hjb : j * B + B = (j + 1) * B := by ring
      omega
    have hGood_disj : ∀ j₁ ∈ Finset.range m, ∀ j₂ ∈ Finset.range m, j₁ ≠ j₂ →
        Disjoint ((Finset.range (B - 1)).image (fun r => j₁ * B + r + 1))
          ((Finset.range (B - 1)).image (fun r => j₂ * B + r + 1)) := by
      intro j₁ _ j₂ _ hne
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_image] at hx1 hx2
      obtain ⟨r₁, hr₁, rfl⟩ := hx1
      obtain ⟨r₂, hr₂, heq⟩ := hx2
      rw [Finset.mem_range] at hr₁ hr₂
      have h1 : (j₁ * B + r₁ + 1) / B = j₁ := by
        have : r₁ + 1 < B := by omega
        rw [add_assoc, mul_comm, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt this, add_zero]
      have h2 : (j₂ * B + r₂ + 1) / B = j₂ := by
        have : r₂ + 1 < B := by omega
        rw [add_assoc, mul_comm, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt this, add_zero]
      rw [← heq] at h1
      exact hne (h1.symm.trans h2)
    have hGood_sum : ∀ ω, ∑ x ∈ Good, Z x ω * Z (x - 1) ω = ∑ j ∈ Finset.range m, U j ω := by
      intro ω
      dsimp only [Good]
      rw [Finset.sum_biUnion hGood_disj]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_image (fun r₁ _ r₂ _ h => by omega), ← Fin.sum_univ_eq_sum_range]
      rfl
    have hGood_card : Good.card = m * (B - 1) := by
      dsimp only [Good]
      rw [Finset.card_biUnion hGood_disj]
      have h_each : ∀ j ∈ Finset.range m,
          ((Finset.range (B - 1)).image (fun r => j * B + r + 1)).card = B - 1 := fun j _ => by
        rw [Finset.card_image_of_injective _ (fun r₁ r₂ h => by omega), Finset.card_range]
      rw [Finset.sum_congr rfl h_each, Finset.sum_const, Finset.card_range, smul_eq_mul]
    let Bad : Finset ℕ := Finset.Icc 1 n \ Good
    have hBad_card : (Bad.card : ℝ) ≤ B + (n : ℝ) / B := by
      have hcard : Bad.card = n - m * (B - 1) := by
        rw [Finset.card_sdiff_of_subset hGood_sub, Nat.card_Icc, hGood_card]
        omega
      have hm1 : m * B ≤ n := Nat.div_mul_le_self n B
      have hm2 : n < m * B + B := by
        have := Nat.lt_div_mul_add hB_pos (a := n)
        omega
      have hm_real : (m : ℝ) ≤ (n : ℝ) / B := (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hm1)
      have hn_real : (n : ℝ) ≤ (m : ℝ) * B + B := by exact_mod_cast hm2.le
      have hsub_real : (Bad.card : ℝ) = (n : ℝ) - m * (B - 1) := by
        rw [hcard, Nat.cast_sub (by rw [← hGood_card]; exact (Finset.card_le_card hGood_sub).trans (by simp))]
        rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
      linarith
    let c_n : ℝ := (√(n : ℝ))⁻¹ * √((m : ℝ) * B) - 1
    have hsplit_eq : ∀ ω, S_n n ω - A_m m ω =
        c_n * A_m m ω + (√(n : ℝ))⁻¹ * ∑ x ∈ Bad, Z x ω * Z (x - 1) ω := by
      intro ω
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hS_split : ∑ x ∈ Finset.Icc 1 n, Z x ω * Z (x - 1) ω =
          ∑ j ∈ Finset.range m, U j ω + ∑ x ∈ Bad, Z x ω * Z (x - 1) ω := by
        rw [← hGood_sum ω, ← Finset.sum_sdiff hGood_sub, add_comm]
      simp only [S_n, A_m, hS_split, mul_add, c_n]
      by_cases hm0 : m = 0
      · simp [hm0]
      · have hmB_pos : (0 : ℝ) < (m : ℝ) * B := by positivity
        have hsqB : √((m : ℝ) * B) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hmB_pos)
        field_simp [hsqB]
        ring
    have hsq_le : ∀ ω, (S_n n ω - A_m m ω) ^ 2 ≤
        2 * (c_n * A_m m ω) ^ 2 +
          2 * ((√(n : ℝ))⁻¹ * ∑ x ∈ Bad, Z x ω * Z (x - 1) ω) ^ 2 := by
      intro ω
      rw [hsplit_eq ω]
      nlinarith [sq_nonneg (c_n * A_m m ω - (√(n : ℝ))⁻¹ * ∑ x ∈ Bad, Z x ω * Z (x - 1) ω)]
    have hA_sum : MemLp (fun ω => ∑ j ∈ Finset.range m, U j ω) 2 P :=
      memLp_finsetSum (Finset.range m) fun j _ => (hU_id j).memLp_iff.mpr hU_mem0
    have hA_mem : MemLp (A_m m) 2 P := by
      simpa [A_m] using hA_sum.const_mul (√((m : ℝ) * B))⁻¹
    have hA_sq_int : Integrable (fun ω => (c_n * A_m m ω) ^ 2) P :=
      (memLp_two_iff_integrable_sq (hA_mem.const_mul c_n).aestronglyMeasurable).mp
        (hA_mem.const_mul c_n)
    have hBad_sum : MemLp (fun ω => ∑ x ∈ Bad, Z x ω * Z (x - 1) ω) 2 P := by
      refine memLp_finsetSum Bad fun x hx => ?_
      have hx1 : 1 ≤ x := (Finset.mem_Icc.mp (Finset.sdiff_subset hx)).1
      exact memLp_two_mul_of_indep (hZ_ind.indepFun (by omega)) (hZ_mem x) (hZ_mem (x - 1))
    have hBad_mem : MemLp (fun ω => (√(n : ℝ))⁻¹ * ∑ x ∈ Bad, Z x ω * Z (x - 1) ω) 2 P :=
      hBad_sum.const_mul _
    have hBad_sq_int : Integrable (fun ω => ((√(n : ℝ))⁻¹ * ∑ x ∈ Bad, Z x ω * Z (x - 1) ω) ^ 2) P :=
      (memLp_two_iff_integrable_sq hBad_mem.aestronglyMeasurable).mp hBad_mem
    have hdiff_int : Integrable (fun ω => (S_n n ω - A_m m ω) ^ 2) P := by
      have hS_sum : MemLp (fun ω => ∑ x ∈ Finset.Icc 1 n, Z x ω * Z (x - 1) ω) 2 P := by
        refine memLp_finsetSum (Finset.Icc 1 n) fun x hx => ?_
        have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
        exact memLp_two_mul_of_indep (hZ_ind.indepFun (by omega)) (hZ_mem x) (hZ_mem (x - 1))
      have hS_mem : MemLp (S_n n) 2 P := by
        simpa [S_n] using hS_sum.const_mul (√(n : ℝ))⁻¹
      exact (memLp_two_iff_integrable_sq (hS_mem.sub hA_mem).aestronglyMeasurable).mp
        (hS_mem.sub hA_mem)
    have hmono : P[fun ω => (S_n n ω - A_m m ω) ^ 2] ≤
        2 * P[fun ω => (c_n * A_m m ω) ^ 2] +
          2 * P[fun ω => ((√(n : ℝ))⁻¹ * ∑ x ∈ Bad, Z x ω * Z (x - 1) ω) ^ 2] := by
      have h1 := integral_mono hdiff_int ((hA_sq_int.const_mul 2).add (hBad_sq_int.const_mul 2)) hsq_le
      have h2 : P[fun ω => 2 * (c_n * A_m m ω) ^ 2 +
            2 * ((√(n : ℝ))⁻¹ * ∑ x ∈ Bad, Z x ω * Z (x - 1) ω) ^ 2] =
          2 * P[fun ω => (c_n * A_m m ω) ^ 2] +
            2 * P[fun ω => ((√(n : ℝ))⁻¹ * ∑ x ∈ Bad, Z x ω * Z (x - 1) ω) ^ 2] := by
        rw [integral_add (hA_sq_int.const_mul 2) (hBad_sq_int.const_mul 2),
          integral_const_mul, integral_const_mul]
      exact h1.trans_eq h2
    have hA_var_le : P[fun ω => A_m m ω ^ 2] ≤ v ^ 2 := by
      by_cases hm0 : m = 0
      · simp [A_m, hm0]; positivity
      · have hmB_pos : (0 : ℝ) < (m : ℝ) * B := by positivity
        have heqA : (fun ω => A_m m ω ^ 2) =
            fun ω => ((m : ℝ) * B)⁻¹ * (∑ j ∈ Finset.range m, U j ω) ^ 2 := by
          ext ω; simp [A_m, mul_pow]
        rw [heqA, integral_const_mul]
        have hsum_sq : P[fun ω => (∑ j ∈ Finset.range m, U j ω) ^ 2] =
            (m : ℝ) * (((B : ℝ) - 1) * v ^ 2) := by
          have h_eq := variance_indep_sum hU_ind (fun j => (hU_id j).memLp_iff.mpr hU_mem0)
            (fun j => (hU_id j).integral_eq.trans hU_mean0)
            (fun j => ((hU_id j).comp
              (measurable_id.pow_const 2 : Measurable (fun x : ℝ => x ^ 2))).integral_eq)
            (Finset.range m)
          have hU0_sq : P[fun ω => U 0 ω ^ 2] = ((B : ℝ) - 1) * v ^ 2 := by
            rw [← hU_var0, variance_eq_integral (hU_id 0).aemeasurable_fst, hU_mean0]
            simp
          simpa [hU0_sq] using h_eq
        rw [hsum_sq]
        have hB1 : (B : ℝ) - 1 ≤ B := by linarith
        calc ((m : ℝ) * B)⁻¹ * ((m : ℝ) * (((B : ℝ) - 1) * v ^ 2))
            = ((B : ℝ) - 1) / B * v ^ 2 := by
              have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
              field_simp
          _ ≤ 1 * v ^ 2 := by
              gcongr
              exact (div_le_one (by positivity)).mpr hB1
          _ = v ^ 2 := one_mul _
    have hBad_var_le : P[fun ω => ((√(n : ℝ))⁻¹ * ∑ x ∈ Bad, Z x ω * Z (x - 1) ω) ^ 2] ≤
        ((B : ℝ) / n + 1 / B) * v ^ 2 := by
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have heqB : (fun ω => ((√(n : ℝ))⁻¹ * ∑ x ∈ Bad, Z x ω * Z (x - 1) ω) ^ 2) =
          fun ω => (n : ℝ)⁻¹ * (∑ x ∈ Bad, Z x ω * Z (x - 1) ω) ^ 2 := by
        ext ω; simp [mul_pow, Real.sq_sqrt hn_pos.le]
      rw [heqB, integral_const_mul,
        variance_adj_sum hZ_ind hZ_mem hZ_mean (fun i => (hZ_var i).trans (hZ_var 0).symm) Bad
          (fun x hx => (Finset.mem_Icc.mp (Finset.sdiff_subset hx)).1),
        hZ_var 0]
      calc (n : ℝ)⁻¹ * ((Bad.card : ℝ) * v ^ 2)
          = (Bad.card : ℝ) / n * v ^ 2 := by ring
        _ ≤ ((B : ℝ) + (n : ℝ) / B) / n * v ^ 2 := by gcongr
        _ = ((B : ℝ) / n + 1 / B) * v ^ 2 := by
            have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
            field_simp
    have hc_eq : c_n ^ 2 = (1 - √(((m : ℝ) * B) / n)) ^ 2 := by
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      dsimp only [c_n]
      rw [Real.sqrt_div (by positivity), div_eq_inv_mul, mul_comm (√(n : ℝ))⁻¹]
      ring
    have hcA : P[fun ω => (c_n * A_m m ω) ^ 2] ≤
        (1 - √(((m : ℝ) * B) / n)) ^ 2 * v ^ 2 := by
      have heqc : (fun ω => (c_n * A_m m ω) ^ 2) = fun ω => c_n ^ 2 * A_m m ω ^ 2 := by
        ext ω; ring
      rw [heqc, integral_const_mul, hc_eq]
      exact mul_le_mul_of_nonneg_left hA_var_le (sq_nonneg _)
    change P[fun ω => (S_n n ω - A_m m ω) ^ 2] ≤ _
    linarith
  have hlim_zero : Tendsto (fun n : ℕ =>
      2 * (1 - √(((n / B : ℕ) * B : ℝ) / n)) ^ 2 * v ^ 2 + 2 * ((B : ℝ) / n) * v ^ 2)
      atTop (𝓝 0) := by
    have hdiv_tend : Tendsto (fun n : ℕ => ((n / B : ℕ) * B : ℝ) / n) atTop (𝓝 1) := by
      have h1 : ∀ n : ℕ, 1 ≤ n → 1 - (B : ℝ) / n ≤ ((n / B : ℕ) * B : ℝ) / n ∧
          ((n / B : ℕ) * B : ℝ) / n ≤ 1 := by
        intro n hn
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
        have hm1 : (n / B : ℕ) * B ≤ n := Nat.div_mul_le_self n B
        have hm2 : n < (n / B : ℕ) * B + B := Nat.lt_div_mul_add hB_pos
        have hm1r : ((n / B : ℕ) * B : ℝ) ≤ n := by exact_mod_cast hm1
        have hm2r : (n : ℝ) ≤ ((n / B : ℕ) * B : ℝ) + B := by exact_mod_cast hm2.le
        constructor
        · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn_pos]
          linarith
        · exact (div_le_one hn_pos).mpr hm1r
      have hlow : Tendsto (fun n : ℕ => 1 - (B : ℝ) / n) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (B : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
        (eventually_ge_atTop 1 |>.mono fun n hn => (h1 n hn).1)
        (eventually_ge_atTop 1 |>.mono fun n hn => (h1 n hn).2)
    have hsqrt_tend : Tendsto (fun n : ℕ =>
        2 * (1 - √(((n / B : ℕ) * B : ℝ) / n)) ^ 2 * v ^ 2 + 2 * ((B : ℝ) / n) * v ^ 2)
        atTop (𝓝 (2 * (1 - √1) ^ 2 * v ^ 2 + 2 * 0 * v ^ 2)) := by
      refine Tendsto.add ?_ ?_
      · have hc : Continuous (fun r : ℝ => 2 * (1 - √r) ^ 2 * v ^ 2) := by fun_prop
        exact (hc.tendsto 1).comp hdiv_tend
      · have hc2 : Continuous (fun r : ℝ => 2 * r * v ^ 2) := by fun_prop
        exact (hc2.tendsto 0).comp
          ((tendsto_const_nhds (x := (B : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    simpa using hsqrt_tend
  have hdiff_ev : ∀ᶠ n in atTop,
      |t| * √(P[fun ω => (S_n n ω - A_m (n / B) ω) ^ 2]) < ε / 3 := by
    have hlim_t : Tendsto (fun n : ℕ =>
        |t| * √(2 * (1 - √(((n / B : ℕ) * B : ℝ) / n)) ^ 2 * v ^ 2 +
          2 * ((B : ℝ) / n) * v ^ 2 + 2 * v ^ 2 / B))
        atTop (𝓝 (|t| * √(2 * v ^ 2 / B))) := by
      have hc : Continuous (fun r : ℝ => |t| * √(r + 2 * v ^ 2 / B)) := by fun_prop
      simpa [Function.comp_def] using (hc.tendsto 0).comp hlim_zero
    have h_lt := hlim_t.eventually_lt_const hB_err
    filter_upwards [eventually_ge_atTop 1, h_lt] with n hn hlt
    have hle_b := hdiff_bound n hn
    have hle_eq : 2 * (1 - √(((n / B : ℕ) * B : ℝ) / n)) ^ 2 * v ^ 2 +
          2 * ((B : ℝ) / n + 1 / B) * v ^ 2 =
        2 * (1 - √(((n / B : ℕ) * B : ℝ) / n)) ^ 2 * v ^ 2 +
          2 * ((B : ℝ) / n) * v ^ 2 + 2 * v ^ 2 / B := by ring
    rw [hle_eq] at hle_b
    have hmono : |t| * √(P[fun ω => (S_n n ω - A_m (n / B) ω) ^ 2]) ≤
        |t| * √(2 * (1 - √(((n / B : ℕ) * B : ℝ) / n)) ^ 2 * v ^ 2 +
          2 * ((B : ℝ) / n) * v ^ 2 + 2 * v ^ 2 / B) := by
      gcongr
    exact hmono.trans_lt hlt
  filter_upwards [hAn_ev, hdiff_ev, eventually_ge_atTop 1] with n hnA hndiff hn1
  have hS_sum : MemLp (fun ω => ∑ x ∈ Finset.Icc 1 n, Z x ω * Z (x - 1) ω) 2 P := by
    refine memLp_finsetSum (Finset.Icc 1 n) fun x hx => ?_
    have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
    exact memLp_two_mul_of_indep (hZ_ind.indepFun (by omega)) (hZ_mem x) (hZ_mem (x - 1))
  have hS_mem : MemLp (S_n n) 2 P := by
    simpa [S_n] using hS_sum.const_mul (√(n : ℝ))⁻¹
  have hAm_sum : MemLp (fun ω => ∑ j ∈ Finset.range (n / B), U j ω) 2 P :=
    memLp_finsetSum (Finset.range (n / B)) fun j _ => (hU_id j).memLp_iff.mpr hU_mem0
  have hAm_mem : MemLp (A_m (n / B)) 2 P := by
    simpa [A_m] using hAm_sum.const_mul (√(((n / B : ℕ) : ℝ) * B))⁻¹
  have hcf := charFun_sub_le_sqrt_sq (hA_aem (n / B)) ((hS_aem n).sub (hA_aem (n / B)))
    (hS_mem.sub hAm_mem) t
  have hadd : (fun ω => A_m (n / B) ω + (S_n n - A_m (n / B)) ω) = S_n n := by
    ext ω; simp
  rw [hadd] at hcf
  change dist (charFun (P.map (S_n n)) t) (Complex.exp (-((v : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))) < ε
  rw [dist_eq_norm]
  have hndiff' : |t| * √(P[fun ω => (S_n n - A_m (n / B)) ω ^ 2]) < ε / 3 := hndiff
  have h1 := hcf.trans_lt hndiff'
  have h2 : ‖charFun (P.map (A_m (n / B))) t -
      Complex.exp (-((vB : ℂ) * (t : ℂ) ^ 2 / 2))‖ < ε / 3 := by
    simpa [dist_eq_norm] using hnA
  have h3 : ‖Complex.exp (-((vB : ℂ) * (t : ℂ) ^ 2 / 2)) -
      Complex.exp (-((v : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))‖ < ε / 3 := by
    simpa [dist_eq_norm, vB, neg_mul, neg_div] using hB_exp
  calc ‖charFun (P.map (S_n n)) t - Complex.exp (-((v : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))‖
      ≤ ‖charFun (P.map (S_n n)) t - charFun (P.map (A_m (n / B))) t‖ +
        ‖charFun (P.map (A_m (n / B))) t - Complex.exp (-((vB : ℂ) * (t : ℂ) ^ 2 / 2))‖ +
        ‖Complex.exp (-((vB : ℂ) * (t : ℂ) ^ 2 / 2)) -
          Complex.exp (-((v : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))‖ := by
        linarith [norm_sub_le_norm_sub_add_norm_sub (charFun (P.map (S_n n)) t)
          (charFun (P.map (A_m (n / B))) t)
          (Complex.exp (-((v : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))),
          norm_sub_le_norm_sub_add_norm_sub (charFun (P.map (A_m (n / B))) t)
          (Complex.exp (-((vB : ℂ) * (t : ℂ) ^ 2 / 2)))
          (Complex.exp (-((v : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2)))]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

private lemma tendstoInMeasure_add_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f g : ℕ → Ω → ℝ}
    (hf : TendstoInMeasure P f atTop 0) (hg : TendstoInMeasure P g atTop 0) :
    TendstoInMeasure P (fun n ω => f n ω + g n ω) atTop 0 := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hf hg ⊢
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro η hη
  have hf_ev := (Metric.tendsto_nhds.mp (hf (ε / 2) (half_pos hε))) (η / 2) (half_pos hη)
  have hg_ev := (Metric.tendsto_nhds.mp (hg (ε / 2) (half_pos hε))) (η / 2) (half_pos hη)
  filter_upwards [hf_ev, hg_ev] with n hfn hgn
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg, Pi.zero_apply,
    Real.norm_eq_abs] at hfn hgn ⊢
  have hsub : {ω | ε ≤ |f n ω + g n ω|} ⊆ {ω | ε / 2 ≤ |f n ω|} ∪ {ω | ε / 2 ≤ |g n ω|} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    rw [Set.mem_ofPred_eq] at hω
    have hle : |f n ω + g n ω| ≤ |f n ω| + |g n ω| := abs_add_le _ _
    linarith
  have hm := (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
  linarith

private lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ∑ t ∈ Finset.Icc 1 n, f t = ∑ t ∈ Finset.range n, f (t + 1) :=
  Finset.sum_bij (fun t _ => t - 1)
    (fun t ht => Finset.mem_range.mpr (by simp only [Finset.mem_Icc] at ht; omega))
    (fun t₁ ht₁ t₂ ht₂ h => by simp only [Finset.mem_Icc] at ht₁ ht₂; omega)
    (fun b hb => ⟨b + 1, Finset.mem_Icc.mpr (by simp only [Finset.mem_range] at hb; omega),
      Nat.add_sub_cancel b 1⟩)
    (fun t ht => by
      simp only [Finset.mem_Icc] at ht
      rw [Nat.sub_add_cancel ht.1])

private lemma sum_Icc_one_sub_eq_sum_range {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ∑ t ∈ Finset.Icc 1 n, f (t - 1) = ∑ t ∈ Finset.range n, f t := by
  simpa using sum_Icc_one_eq_sum_range n (fun t => f (t - 1))

private lemma numScaled_tendstoInDistribution {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {Z : ℕ → Ω → ℝ} {Y : Ω' → ℝ} {v : ℝ} (hv_nonneg : 0 ≤ v)
    (hY : HasLaw Y (gaussianReal 0 1) P')
    (hZ_ind : iIndepFun Z P) (hZ_id : ∀ t, IdentDistrib (Z t) (Z 0) P P)
    (hZ_mem : ∀ t, MemLp (Z t) 2 P) (hZ_mean : ∀ t, P[Z t] = 0)
    (hZ_var : ∀ t, P[fun ω => Z t ω ^ 2] = v) :
    TendstoInDistribution
      (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * ∑ t ∈ Finset.Icc 1 n,
        (Z t ω - ((n : ℝ) + 1)⁻¹ * ∑ s ∈ Finset.range (n + 1), Z s ω) *
        (Z (t - 1) ω - ((n : ℝ) + 1)⁻¹ * ∑ s ∈ Finset.range (n + 1), Z s ω))
      atTop (fun ω' => v * Y ω') (fun _ => P) P' := by
  have hS_dist := lag1_sum_tendstoInDistribution hv_nonneg hY hZ_ind hZ_id hZ_mem hZ_mean hZ_var
  have hZ_int : ∀ t, Integrable (Z t) P := fun t =>
    memLp_one_iff_integrable.mp ((hZ_mem t).mono_exponent (by simp))
  let avgZ : ℕ → Ω → ℝ := fun n ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, Z t ω
  let avgZ_shift : ℕ → Ω → ℝ := fun n ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, Z (t + 1) ω
  have havgZ_ae : ∀ᵐ ω ∂P, Tendsto (fun n => avgZ n ω) atTop (𝓝 0) := by
    have h := strong_law_ae Z (hZ_int 0) (fun i j hij => hZ_ind.indepFun hij) hZ_id
    simpa [avgZ, hZ_mean 0, smul_eq_mul] using h
  have havgZ_shift_ae : ∀ᵐ ω ∂P, Tendsto (fun n => avgZ_shift n ω) atTop (𝓝 0) := by
    have hZ1_ind : Pairwise fun i j => Z (i + 1) ⟂ᵢ[P] Z (j + 1) :=
      fun i j hij => hZ_ind.indepFun (by omega)
    have hZ1_id : ∀ i, IdentDistrib (Z (i + 1)) (Z (0 + 1)) P P :=
      fun i => (hZ_id (i + 1)).trans (hZ_id 1).symm
    have h := strong_law_ae (fun t => Z (t + 1)) (hZ_int 1) hZ1_ind hZ1_id
    simpa [avgZ_shift, hZ_mean 1, smul_eq_mul] using h
  have havgZ_prob : TendstoInMeasure P avgZ atTop 0 :=
    tendstoInMeasure_of_tendsto_ae (fun n =>
      ((Finset.aemeasurable_fun_sum _ fun t _ => (hZ_mem t).aemeasurable).const_mul _).aestronglyMeasurable)
      havgZ_ae
  have havgZ_shift_prob : TendstoInMeasure P avgZ_shift atTop 0 :=
    tendstoInMeasure_of_tendsto_ae (fun n =>
      ((Finset.aemeasurable_fun_sum _ fun t _ => (hZ_mem (t + 1)).aemeasurable).const_mul _).aestronglyMeasurable)
      havgZ_shift_ae
  let δ : ℕ → Ω → ℝ := fun n ω => avgZ (n + 1) ω
  let S_n : ℕ → Ω → ℝ := fun n ω => (√(n : ℝ))⁻¹ * ∑ t ∈ Finset.Icc 1 n, Z t ω * Z (t - 1) ω
  let numScaled : ℕ → Ω → ℝ := fun n ω =>
    (√(n : ℝ))⁻¹ * ∑ t ∈ Finset.Icc 1 n, (Z t ω - δ n ω) * (Z (t - 1) ω - δ n ω)
  have hnum_eq : ∀ n : ℕ, 1 ≤ n → ∀ ω, numScaled n ω - S_n n ω =
      -(√(n : ℝ) * δ n ω) * (avgZ_shift n ω + avgZ n ω) + √(n : ℝ) * δ n ω ^ 2 := by
    intro n hn ω
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hIcc : ∑ t ∈ Finset.Icc 1 n, (Z t ω - δ n ω) * (Z (t - 1) ω - δ n ω) =
        ∑ t ∈ Finset.Icc 1 n, Z t ω * Z (t - 1) ω -
          δ n ω * (∑ t ∈ Finset.Icc 1 n, Z t ω + ∑ t ∈ Finset.Icc 1 n, Z (t - 1) ω) +
          (n : ℝ) * δ n ω ^ 2 := by
      have h1 : ∀ t, (Z t ω - δ n ω) * (Z (t - 1) ω - δ n ω) =
          Z t ω * Z (t - 1) ω - δ n ω * (Z t ω + Z (t - 1) ω) + δ n ω ^ 2 := fun t => by ring
      simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hshift : ∑ t ∈ Finset.Icc 1 n, Z t ω = ∑ t ∈ Finset.range n, Z (t + 1) ω :=
      sum_Icc_one_eq_sum_range n (fun t => Z t ω)
    have hlag : ∑ t ∈ Finset.Icc 1 n, Z (t - 1) ω = ∑ t ∈ Finset.range n, Z t ω :=
      sum_Icc_one_sub_eq_sum_range n (fun t => Z t ω)
    simp only [numScaled, S_n, hIcc, hshift, hlag, avgZ_shift, avgZ]
    have hsqn : √(n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_pos)
    field_simp [hsqn]
    rw [Real.sq_sqrt hn_pos.le]
    ring
  have hδ_mem : ∀ n : ℕ, MemLp (δ n) 2 P := fun n => by
    have hsum : MemLp (fun ω => ∑ t ∈ Finset.range (n + 1), Z t ω) 2 P :=
      memLp_finsetSum (Finset.range (n + 1)) fun t _ => hZ_mem t
    simpa [δ, avgZ] using hsum.const_mul ((n + 1 : ℕ) : ℝ)⁻¹
  have hδ_sq : ∀ n : ℕ, Integrable (fun ω => (√(n : ℝ) * δ n ω) ^ 2) P ∧
      P[fun ω => (√(n : ℝ) * δ n ω) ^ 2] ≤ v := by
    intro n
    have hmem : MemLp (fun ω => √(n : ℝ) * δ n ω) 2 P := (hδ_mem n).const_mul √(n : ℝ)
    refine ⟨(memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem, ?_⟩
    have heq : (fun ω => (√(n : ℝ) * δ n ω) ^ 2) =
        fun ω => (n : ℝ) * ((n : ℝ) + 1)⁻¹ ^ 2 * (∑ t ∈ Finset.range (n + 1), Z t ω) ^ 2 := by
      ext ω
      simp only [δ, avgZ, Nat.cast_add, Nat.cast_one]
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
    rw [heq, integral_const_mul,
      variance_indep_sum hZ_ind hZ_mem hZ_mean (fun i => (hZ_var i).trans (hZ_var 0).symm)
        (Finset.range (n + 1)),
      Finset.card_range, hZ_var 0]
    have h_le : (n : ℝ) * ((n : ℝ) + 1)⁻¹ ^ 2 * ((n + 1 : ℕ) : ℝ) ≤ 1 := by
      have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [Nat.cast_add, Nat.cast_one]
      calc (n : ℝ) * ((n : ℝ) + 1)⁻¹ ^ 2 * ((n : ℝ) + 1)
          = (n : ℝ) / ((n : ℝ) + 1) := by field_simp
        _ ≤ 1 := (div_le_one hp).mpr (by linarith)
    nlinarith
  have hterm1_prob : TendstoInMeasure P
      (fun (n : ℕ) ω => -(√(n : ℝ) * δ n ω) * (avgZ_shift n ω + avgZ n ω)) atTop 0 := by
    refine tendstoInMeasure_mul_of_memLp_two_bound hv_nonneg
      (fun n => by
        have h := (hδ_sq n).1
        simpa [neg_sq] using h)
      (fun n => by
        have h := (hδ_sq n).2
        simpa [neg_sq] using h)
      (tendstoInMeasure_add_zero havgZ_shift_prob havgZ_prob)
  have hterm2_prob : TendstoInMeasure P (fun (n : ℕ) ω => √(n : ℝ) * δ n ω ^ 2) atTop 0 := by
    refine tendstoInMeasure_of_integral_abs_tendsto_zero ?_ ?_
    · intro n
      have heq : (fun ω => |√(n : ℝ) * δ n ω ^ 2|) = fun ω => √(n : ℝ) * δ n ω ^ 2 := by
        ext ω; exact abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
      rw [heq]
      exact ((memLp_two_iff_integrable_sq (hδ_mem n).aestronglyMeasurable).mp (hδ_mem n)).const_mul _
    · have hle : ∀ n : ℕ, P[fun ω => |√(n : ℝ) * δ n ω ^ 2|] ≤ (√(n : ℝ) * ((n : ℝ) + 1)⁻¹) * v := by
        intro n
        have heq : (fun ω => |√(n : ℝ) * δ n ω ^ 2|) = fun ω => √(n : ℝ) * δ n ω ^ 2 := by
          ext ω; exact abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
        rw [heq, integral_const_mul]
        have heq2 : (fun ω => δ n ω ^ 2) =
            fun ω => ((n : ℝ) + 1)⁻¹ ^ 2 * (∑ t ∈ Finset.range (n + 1), Z t ω) ^ 2 := by
          ext ω; simp [δ, avgZ, mul_pow]
        rw [heq2, integral_const_mul,
          variance_indep_sum hZ_ind hZ_mem hZ_mean (fun i => (hZ_var i).trans (hZ_var 0).symm)
            (Finset.range (n + 1)),
          Finset.card_range, hZ_var 0, Nat.cast_add, Nat.cast_one]
        have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have h_eq : √(n : ℝ) * (((n : ℝ) + 1)⁻¹ ^ 2 * (((n : ℝ) + 1) * v)) =
            (√(n : ℝ) * ((n : ℝ) + 1)⁻¹) * v := by field_simp
        rw [h_eq]
      have htend : Tendsto (fun n : ℕ => (√(n : ℝ) * ((n : ℝ) + 1)⁻¹) * v) atTop (𝓝 0) := by
        have h1 : (fun n : ℕ => √(n : ℝ) * ((n : ℝ) + 1)⁻¹) =ᶠ[atTop]
            fun n : ℕ => (√(n : ℝ))⁻¹ * ((n : ℝ) / ((n : ℝ) + 1)) := by
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
          field_simp [ne_of_gt (Real.sqrt_pos.mpr hn_pos)]
          rw [Real.sq_sqrt hn_pos.le]
        have h2 : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹ * ((n : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 (0 * 1)) := by
          refine Tendsto.mul (tendsto_inv_atTop_zero.comp
            (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)) ?_
          have h3 : (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) =ᶠ[atTop]
              fun n : ℕ => (1 + (n : ℝ)⁻¹)⁻¹ := by
            filter_upwards [eventually_ge_atTop 1] with n hn
            have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp
          rw [tendsto_congr' h3]
          simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.comp
            tendsto_natCast_atTop_atTop)).inv₀ (by norm_num))
        have h4 : Tendsto (fun n : ℕ => √(n : ℝ) * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
          simpa using (tendsto_congr' h1).mpr h2
        simpa using h4.mul_const v
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
        (fun n => integral_nonneg fun _ => abs_nonneg _) hle
  have hnum_sub_prob : TendstoInMeasure P (numScaled - S_n) atTop 0 := by
    have heq : ∀ᶠ (n : ℕ) in atTop, ∀ ω, (numScaled - S_n) n ω =
        -(√(n : ℝ) * δ n ω) * (avgZ_shift n ω + avgZ n ω) + √(n : ℝ) * δ n ω ^ 2 :=
      eventually_ge_atTop 1 |>.mono fun n hn ω => hnum_eq n hn ω
    exact TendstoInMeasure.congr'
      (heq.mono fun n hn => ae_of_all P fun ω => (hn ω).symm) EventuallyEq.rfl
      (tendstoInMeasure_add_zero hterm1_prob hterm2_prob)
  have hnum_aem : ∀ n, AEMeasurable (numScaled n) P := fun n =>
    .const_mul (Finset.aemeasurable_fun_sum _ fun t _ =>
      ((hZ_mem t).aemeasurable.sub (.const_mul (Finset.aemeasurable_fun_sum _ fun s _ =>
        (hZ_mem s).aemeasurable) _)).mul
      ((hZ_mem (t - 1)).aemeasurable.sub (.const_mul (Finset.aemeasurable_fun_sum _ fun s _ =>
        (hZ_mem s).aemeasurable) _))) _
  simpa [numScaled, δ, avgZ] using
    tendstoInDistribution_of_tendstoInMeasure_sub numScaled (fun ω' => v * Y ω') hS_dist
      hnum_sub_prob hnum_aem

theorem OMA.solution : type_of% @OMA.S_mo_158638.main := by
  intro Ω Ω' _ _ P P' _ _ X Y hY hX hvar hindep hident
  let μ : ℝ := P[X 0]
  let v : ℝ := Var[X 0; P]
  have hv_nonneg : 0 ≤ v := variance_nonneg (X 0) P
  have hv_pos : 0 < v := lt_of_le_of_ne hv_nonneg hvar.symm
  let Z : ℕ → Ω → ℝ := fun t ω => X t ω - μ
  have mX : ∀ t, AEMeasurable (X t) P := fun t => (hident t).aemeasurable_fst
  have intX0 : Integrable (X 0) P := memLp_one_iff_integrable.mp (hX.mono_exponent (by simp))
  have hZ_ind : iIndepFun Z P := hindep.comp (fun _ x => x - μ) (by fun_prop)
  have hZ_id : ∀ t, IdentDistrib (Z t) (Z 0) P P :=
    fun t => (hident t).comp (measurable_id.sub_const μ : Measurable (fun x : ℝ => x - μ))
  have hZ_mem0 : MemLp (Z 0) 2 P := hX.sub (memLp_const μ)
  have hZ_mem : ∀ t, MemLp (Z t) 2 P := fun t => (hZ_id t).memLp_iff.mpr hZ_mem0
  have hZ_mean0 : P[Z 0] = 0 := by
    change P[fun ω => X 0 ω - μ] = 0
    rw [integral_sub intX0 (integrable_const μ)]
    simp [μ]
  have hZ_mean : ∀ t, P[Z t] = 0 := fun t => (hZ_id t).integral_eq.trans hZ_mean0
  have hZ_var0 : P[fun ω => Z 0 ω ^ 2] = v := by
    change P[fun ω => (X 0 ω - P[X 0]) ^ 2] = Var[X 0; P]
    rw [← variance_eq_integral (mX 0)]
  have hZ_var : ∀ t, P[fun ω => Z t ω ^ 2] = v := fun t => by
    have hid_sq : IdentDistrib (fun ω => Z t ω ^ 2) (fun ω => Z 0 ω ^ 2) P P :=
      (hZ_id t).comp (measurable_id.pow_const 2 : Measurable (fun x : ℝ => x ^ 2))
    exact hid_sq.integral_eq.trans hZ_var0
  have hZ_int : ∀ t, Integrable (Z t) P := fun t =>
    memLp_one_iff_integrable.mp ((hZ_mem t).mono_exponent (by simp))
  have hZ_sq_int : ∀ t, Integrable (fun ω => Z t ω ^ 2) P := fun t =>
    (memLp_two_iff_integrable_sq (hZ_mem t).aestronglyMeasurable).mp (hZ_mem t)
  have hnum_dist := numScaled_tendstoInDistribution hv_nonneg hY hZ_ind hZ_id hZ_mem hZ_mean hZ_var
  let avgZ : ℕ → Ω → ℝ := fun n ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, Z t ω
  let avgZ_sq : ℕ → Ω → ℝ := fun n ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, Z t ω ^ 2
  let δ : ℕ → Ω → ℝ := fun n ω => ((n : ℝ) + 1)⁻¹ * ∑ s ∈ Finset.range (n + 1), Z s ω
  have hδ_eq : ∀ n ω, δ n ω = avgZ (n + 1) ω := fun n ω => by
    simp [δ, avgZ, Nat.cast_add, Nat.cast_one]
  let numScaled : ℕ → Ω → ℝ := fun n ω =>
    (√(n : ℝ))⁻¹ * ∑ t ∈ Finset.Icc 1 n, (Z t ω - δ n ω) * (Z (t - 1) ω - δ n ω)
  let denScaled : ℕ → Ω → ℝ := fun n ω =>
    (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, (Z (t - 1) ω - δ n ω) ^ 2
  have havgZ_ae : ∀ᵐ ω ∂P, Tendsto (fun n => avgZ n ω) atTop (𝓝 0) := by
    have h := strong_law_ae Z (hZ_int 0) (fun i j hij => hZ_ind.indepFun hij) hZ_id
    simpa [avgZ, hZ_mean0, smul_eq_mul] using h
  have havgZ_sq_ae : ∀ᵐ ω ∂P, Tendsto (fun n => avgZ_sq n ω) atTop (𝓝 v) := by
    have hZsq_ind : Pairwise fun i j => (fun ω => Z i ω ^ 2) ⟂ᵢ[P] (fun ω => Z j ω ^ 2) :=
      fun i j hij => (hZ_ind.indepFun hij).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    have hZsq_id : ∀ i, IdentDistrib (fun ω => Z i ω ^ 2) (fun ω => Z 0 ω ^ 2) P P :=
      fun i => (hZ_id i).comp (measurable_id.pow_const 2 : Measurable (fun x : ℝ => x ^ 2))
    have h := strong_law_ae (fun t ω => Z t ω ^ 2) (hZ_sq_int 0) hZsq_ind hZsq_id
    simpa [avgZ_sq, hZ_var0, smul_eq_mul] using h
  have hden_aem : ∀ n, AEMeasurable (denScaled n) P := fun n =>
    .const_mul (Finset.aemeasurable_fun_sum _ fun t _ =>
      ((hZ_mem (t - 1)).aemeasurable.sub (.const_mul (Finset.aemeasurable_fun_sum _ fun s _ =>
        (hZ_mem s).aemeasurable) _)).pow_const 2) _
  have hden_ae : ∀ᵐ ω ∂P, Tendsto (fun n => denScaled n ω) atTop (𝓝 v) := by
    filter_upwards [havgZ_ae, havgZ_sq_ae] with ω hω1 hω2
    have hδ_tend : Tendsto (fun n => δ n ω) atTop (𝓝 0) :=
      (hω1.comp (tendsto_add_atTop_nat 1)).congr fun n => (hδ_eq n ω).symm
    have heq : ∀ᶠ n in atTop, denScaled n ω =
        avgZ_sq n ω - 2 * δ n ω * avgZ n ω + δ n ω ^ 2 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hlag1 : ∑ t ∈ Finset.Icc 1 n, Z (t - 1) ω ^ 2 = ∑ t ∈ Finset.range n, Z t ω ^ 2 :=
        sum_Icc_one_sub_eq_sum_range n (fun t => Z t ω ^ 2)
      have hlag2 : ∑ t ∈ Finset.Icc 1 n, Z (t - 1) ω = ∑ t ∈ Finset.range n, Z t ω :=
        sum_Icc_one_sub_eq_sum_range n (fun t => Z t ω)
      have h1 : ∀ t, (Z (t - 1) ω - δ n ω) ^ 2 = Z (t - 1) ω ^ 2 - 2 * δ n ω * Z (t - 1) ω + δ n ω ^ 2 :=
        fun t => by ring
      simp only [denScaled, h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, hlag1, hlag2, avgZ_sq, avgZ]
      field_simp [ne_of_gt hn_pos]
    rw [tendsto_congr' heq]
    have hlim : Tendsto (fun n => avgZ_sq n ω - 2 * δ n ω * avgZ n ω + δ n ω ^ 2)
        atTop (𝓝 (v - 2 * 0 * 0 + 0 ^ 2)) :=
      (hω2.sub ((tendsto_const_nhds.mul hδ_tend).mul hω1)).add (hδ_tend.pow 2)
    simpa using hlim
  have hden_prob : TendstoInMeasure P denScaled atTop (fun _ => v) :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hden_aem n).aestronglyMeasurable) hden_ae
  let g : ℝ × ℝ → ℝ := fun p => p.1 / max p.2 (v / 2)
  have hg_cont : Continuous g := by
    refine continuous_fst.div (continuous_snd.max continuous_const) fun p => ?_
    exact ne_of_gt (lt_of_lt_of_le (half_pos hv_pos) (le_max_right _ _))
  have hslutsky : TendstoInDistribution (fun n ω => g (numScaled n ω, denScaled n ω))
      atTop (fun ω' => g (v * Y ω', v)) (fun _ => P) P' :=
    hnum_dist.continuous_comp_prodMk_of_tendstoInMeasure_const hg_cont hden_prob hden_aem
  have hlim_eq : (fun ω' => g (v * Y ω', v)) = Y := by
    ext ω'
    simp only [g, max_eq_left (by linarith : v / 2 ≤ v)]
    field_simp [ne_of_gt hv_pos]
  rw [hlim_eq] at hslutsky
  let target : ℕ → Ω → ℝ := fun n ω => √(n : ℝ) * lag1Autocorr X n ω
  have htarget_aem : ∀ n, AEMeasurable (target n) P := fun n => by
    refine .const_mul (AEMeasurable.div ?_ ?_) _
    · exact Finset.aemeasurable_fun_sum _ fun t _ =>
        ((mX t).sub (.const_mul (Finset.aemeasurable_fun_sum _ fun s _ => mX s) _)).mul
        ((mX (t - 1)).sub (.const_mul (Finset.aemeasurable_fun_sum _ fun s _ => mX s) _))
    · exact Finset.aemeasurable_fun_sum _ fun t _ =>
        ((mX (t - 1)).sub (.const_mul (Finset.aemeasurable_fun_sum _ fun s _ => mX s) _)).pow_const 2
  have hdiff_prob : TendstoInMeasure P
      (target - fun n ω => g (numScaled n ω, denScaled n ω)) atTop 0 := by
    rw [tendstoInMeasure_iff_measureReal_norm]
    intro ε hε
    rw [Metric.tendsto_nhds]
    intro η hη
    rw [tendstoInMeasure_iff_measureReal_norm] at hden_prob
    have hden_ev := (Metric.tendsto_nhds.mp (hden_prob (v / 2) (half_pos hv_pos))) η hη
    filter_upwards [eventually_ge_atTop 1, hden_ev] with n hn hdn
    simp only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg, Pi.zero_apply,
      Real.norm_eq_abs] at hdn ⊢
    have hsub : {ω | ε ≤ |(target - fun n ω => g (numScaled n ω, denScaled n ω)) n ω|} ⊆
        {ω | v / 2 ≤ |denScaled n ω - v|} := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_ofPred_eq, not_le] at hnot
      have hden_ge : v / 2 ≤ denScaled n ω := by linarith [(abs_lt.mp hnot).1]
      have hmax : max (denScaled n ω) (v / 2) = denScaled n ω := max_eq_left hden_ge
      have h_eq : target n ω = g (numScaled n ω, denScaled n ω) := by
        have hsub_eq : ∀ t, X t ω - ((n : ℝ) + 1)⁻¹ * ∑ s ∈ Finset.range (n + 1), X s ω =
            Z t ω - δ n ω := fun t => by
          simp only [δ, Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
          have hp : ((n : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hp]
          push_cast
          ring
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
        simp only [target, lag1Autocorr, g, hmax, numScaled, denScaled, hsub_eq]
        field_simp [ne_of_gt hn_pos]
        rw [Real.sq_sqrt hn_pos.le]
        ring
      simp only [Set.mem_ofPred_eq, Pi.sub_apply, h_eq, sub_self, abs_zero] at hω
      linarith
    exact (measureReal_mono hsub (measure_ne_top P _)).trans_lt hdn
  exact tendstoInDistribution_of_tendstoInMeasure_sub target Y hslutsky hdiff_prob htarget_aem
