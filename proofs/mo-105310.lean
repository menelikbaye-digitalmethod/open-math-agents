import OMAStatements.S_mo_105310

open Polynomial IntermediateField
open scoped LaurentSeries NNReal RatFunc WithZero

namespace OMA.P_mo_105310

lemma isModuleTopology_of_normedAlgebra
    (F L : Type*) [NontriviallyNormedField F] [CompleteSpace F]
    [NormedField L] [NormedAlgebra F L] [FiniteDimensional F L] :
    (inferInstance : TopologicalSpace L) = moduleTopology F L := by
  have : IsModuleTopology F L := isModuleTopologyOfFiniteDimensional
  exact eq_moduleTopology F L

lemma exists_krasner_primitive_integral
    (F L E₀ : Type*) [NontriviallyNormedField F] [CompleteSpace F] [IsUltrametricDist F]
    [Field L] [Algebra F L] [FiniteDimensional F L] [Algebra.IsSeparable F L]
    [Field E₀] [Algebra E₀ F] [Algebra E₀ L] [IsScalarTower E₀ F L]
    (hd : DenseRange (algebraMap E₀ F)) :
    ∃ β : L, IsIntegral E₀ β ∧ F⟮β⟯ = ⊤ := by
  let : NormedField L := spectralNorm.normedField F L
  let : NormedAlgebra F L := spectralNorm.normedAlgebra F L
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F L
  have hα_int : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  have hα_sep : IsSeparable F α := Algebra.IsSeparable.isSeparable F α
  set f := minpoly F α
  have hf_mon : f.Monic := minpoly.monic hα_int
  have hfnat0 : f.natDegree ≠ 0 := (minpoly.natDegree_pos hα_int).ne'
  let M := AlgebraicClosure L
  let : Algebra.IsAlgebraic F M := Algebra.IsAlgebraic.trans F L M
  let : NontriviallyNormedField M := spectralNorm.nontriviallyNormedField F M
  let : NormedAlgebra F M := spectralNorm.normedAlgebra F M
  let : NormedAlgebra L M := spectralNorm.normedAlgebra' F L M
  let : IsKrasner F M := inferInstance
  let a : M := algebraMap L M α
  have ha_int : IsIntegral F a := hα_int.map (IsScalarTower.toAlgHom F L M)
  have hfa : minpoly F a = f := minpoly.algebraMap_eq (algebraMap L M).injective α
  have ha_sep : IsSeparable F a := by
    rw [IsSeparable, hfa]
    exact hα_sep
  have hf_sp : (f.map (algebraMap F M)).Splits := IsAlgClosed.splits _
  have fa0 : f.aeval a = 0 := by
    rw [← hfa]
    exact minpoly.aeval F a
  classical
  let S : Finset M := {x ∈ (f.rootSet M).toFinset | x ≠ a}
  let δ : ℝ := if hS : S.Nonempty then Finset.min' (S.image fun x => ‖a - x‖)
      (Finset.image_nonempty.mpr hS) else 1
  have norm_sub_le : ∀ a' : M, IsConjRoot F a a' → a ≠ a' → δ ≤ ‖a - a'‖ := by
    intro a' conj ne
    by_cases hS : S.Nonempty <;> simp only [hS, ↓reduceDIte, δ]
    · apply Finset.min'_le (S.image fun x => ‖a - x‖) (‖a - a'‖)
      apply Finset.mem_image_of_mem
      simp only [Finset.mem_filter, Set.mem_toFinset, S]
      rw [← hfa, ← isConjRoot_iff_mem_minpoly_rootSet ha_int]
      exact ⟨conj, ne.symm⟩
    · simp only [ne_eq, Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff,
        Set.mem_toFinset, not_not, S] at hS
      rw [isConjRoot_iff_mem_minpoly_rootSet ha_int, hfa] at conj
      exact (ne (hS conj).symm).elim
  have δpos : 0 < δ := by
    by_cases hS : S.Nonempty <;> simp only [hS, ↓reduceDIte, δ]
    · simp only [Finset.lt_min'_iff, Finset.mem_image, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      rintro a' ha'
      simp only [Finset.mem_filter, Set.mem_toFinset, S] at ha'
      rw [norm_pos_iff, sub_ne_zero]
      exact ha'.2.symm
    · exact zero_lt_one
  have hε : 0 < (δ / max ‖a‖ 1) ^ f.natDegree / (f.natDegree + 1) := by positivity
  obtain ⟨g, gmon, gdeg, gcoeff⟩ :=
    exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt hd hf_mon hε
  let gF := g.map (algebraMap E₀ F)
  have hgF_mon : gF.Monic := gmon.map _
  have hgF_deg : gF.natDegree = f.natDegree := by
    rw [gdeg, Polynomial.natDegree_map]
  have hgF_sp : (gF.map (algebraMap F M)).Splits := IsAlgClosed.splits _
  obtain ⟨b, hb, hab⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt
    hε fa0 hf_mon hgF_mon hgF_deg gcoeff hgF_sp
  have hab_lt : ‖a - b‖ < δ := by
    rw [← Real.rpow_natCast, ← mul_comm_div, div_self, one_mul,
        ← Real.rpow_mul (div_pos δpos (by positivity)).le, mul_inv_cancel₀] at hab
    · simpa [mul_assoc, div_mul_cancel₀ _ (by positivity : (max ‖a‖ 1) > 0).ne'] using hab
    · simp [hfnat0]
    · positivity
  have hb_root : gF.aeval b = 0 := by
    simp only [Polynomial.mem_aroots] at hb
    simpa [Polynomial.aeval_def] using hb.2
  have hb_intF : IsIntegral F b := ⟨gF, hgF_mon, hb_root⟩
  have ha_mem : a ∈ F⟮b⟯ := by
    apply IsKrasner.krasner (K := F) (L := M)
    · exact ha_sep
    · rw [hfa]; exact hf_sp
    · exact hb_intF
    · intro a' h1 h2
      exact lt_of_lt_of_le hab_lt (norm_sub_le a' h1 h2)
  have hle : F⟮a⟯ ≤ F⟮b⟯ := IntermediateField.adjoin_simple_le_iff.mpr ha_mem
  have : FiniteDimensional F F⟮b⟯ := IntermediateField.adjoin.finiteDimensional hb_intF
  have hfin_eq : F⟮a⟯ = F⟮b⟯ := by
    apply IntermediateField.eq_of_le_of_finrank_le hle
    rw [IntermediateField.adjoin.finrank ha_int, IntermediateField.adjoin.finrank hb_intF, hfa]
    calc (minpoly F b).natDegree
        ≤ gF.natDegree := Polynomial.natDegree_le_of_dvd (minpoly.dvd F b hb_root) hgF_mon.ne_zero
      _ = f.natDegree := hgF_deg
  have hb_mem : b ∈ F⟮a⟯ := hfin_eq ▸ IntermediateField.mem_adjoin_simple_self F b
  let ι : L →ₐ[F] M := IsScalarTower.toAlgHom F L M
  have himg : F⟮a⟯ = (⊤ : IntermediateField F L).map ι := by
    rw [← hα, IntermediateField.adjoin_map]
    simp [a, ι]
  rw [himg, IntermediateField.mem_map] at hb_mem
  obtain ⟨β, -, hβ_eq⟩ := hb_mem
  refine ⟨β, ?_, ?_⟩
  · refine ⟨g, gmon, ?_⟩
    apply (algebraMap L M).injective
    rw [map_zero, Polynomial.hom_eval₂]
    have hcomp : (algebraMap L M).comp (algebraMap E₀ L) = (algebraMap F M).comp (algebraMap E₀ F) := by
      ext e
      simp [← IsScalarTower.algebraMap_apply]
    rw [hcomp, ← Polynomial.eval₂_map]
    change (g.map (algebraMap E₀ F)).aeval (ι β) = 0
    rw [hβ_eq]
    exact hb_root
  · rw [eq_top_iff, ← hα, IntermediateField.adjoin_simple_le_iff]
    have ha_in : ι α ∈ (F⟮β⟯).map ι := by
      rw [IntermediateField.adjoin_map, Set.image_singleton, hβ_eq]
      exact ha_mem
    rw [IntermediateField.mem_map] at ha_in
    obtain ⟨α', hα'_mem, hα'_eq⟩ := ha_in
    rwa [← (algebraMap L M).injective hα'_eq]

lemma dense_adjoin_of_denseRange
    (F L E₀ : Type*) [NontriviallyNormedField F] [CompleteSpace F] [IsUltrametricDist F]
    [Field L] [Algebra F L] [FiniteDimensional F L]
    [Field E₀] [Algebra E₀ F] [Algebra E₀ L] [IsScalarTower E₀ F L]
    (hd : DenseRange (algebraMap E₀ F))
    {β : L} (hβ_int : IsIntegral E₀ β) (hβ_top : F⟮β⟯ = ⊤) :
    ∃ K : IntermediateField E₀ L, FiniteDimensional E₀ K ∧
      @Dense L (moduleTopology F L) (K : Set L) := by
  let : NormedField L := spectralNorm.normedField F L
  let : NormedAlgebra F L := spectralNorm.normedAlgebra F L
  let K : IntermediateField E₀ L := E₀⟮β⟯
  refine ⟨K, IntermediateField.adjoin.finiteDimensional hβ_int, ?_⟩
  rw [← isModuleTopology_of_normedAlgebra F L]
  rw [dense_iff_closure_eq]
  ext x
  simp only [Set.mem_univ, iff_true]
  let C : Subring L := K.toSubring.topologicalClosure
  change x ∈ C
  have hβ_mem : β ∈ C := Subring.le_topologicalClosure _ (IntermediateField.mem_adjoin_simple_self E₀ β)
  have hF_mem : ∀ c : F, algebraMap F L c ∈ C := by
    intro c
    have hc : c ∈ closure (Set.range (algebraMap E₀ F)) := hd c
    have hcont : Continuous (algebraMap F L) :=
      (continuous_id.smul continuous_const : Continuous fun r : F => r • (1 : L)).congr
        fun r => (Algebra.algebraMap_eq_smul_one r).symm
    have himg : algebraMap F L c ∈ closure (algebraMap F L '' Set.range (algebraMap E₀ F)) :=
      image_closure_subset_closure_image hcont (Set.mem_image_of_mem _ hc)
    refine closure_mono ?_ himg
    rintro _ ⟨_, ⟨e, rfl⟩, rfl⟩
    rw [← IsScalarTower.algebraMap_apply E₀ F L]
    exact K.algebraMap_mem e
  have hx_mem : x ∈ (F⟮β⟯.toSubalgebra : Set L) := by simp [hβ_top]
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic β)] at hx_mem
  induction hx_mem using Algebra.adjoin_induction with
  | mem y hy =>
    rcases Set.mem_singleton_iff.mp hy with rfl
    exact hβ_mem
  | algebraMap r => exact hF_mem r
  | add x y _ _ hx hy => exact C.add_mem hx hy
  | mul x y _ _ hx hy => exact C.mul_mem hx hy

lemma laurentSeries_rankOne_nonempty (k : Type*) [Field k] :
    Nonempty (Valuation.RankOne (Valued.v : Valuation k⸨X⸩ ℤᵐ⁰)) := by
  let f : ℤᵐ⁰ →*₀ NNReal :=
    { toFun := fun x => match x with
        | 0 => 0
        | (u : Multiplicative ℤ) => (2 : NNReal) ^ Multiplicative.toAdd u
      map_zero' := rfl
      map_one' := by
        change (2 : NNReal) ^ Multiplicative.toAdd (1 : Multiplicative ℤ) = 1
        simp
      map_mul' := fun a b => by
        cases a with
        | zero => simp
        | coe a =>
          cases b with
          | zero => simp
          | coe b =>
            change (2 : NNReal) ^ Multiplicative.toAdd (a * b) =
              (2 : NNReal) ^ Multiplicative.toAdd a * (2 : NNReal) ^ Multiplicative.toAdd b
            rw [toAdd_mul]
            exact zpow_add₀ (by norm_num : (2 : NNReal) ≠ 0) _ _ }
  have hf_mono : StrictMono f := by
    intro a b hab
    cases a with
    | zero =>
      cases b with
      | zero => exact (lt_irrefl _ hab).elim
      | coe b =>
        change 0 < (2 : NNReal) ^ Multiplicative.toAdd b
        exact zpow_pos (by norm_num) _
    | coe a =>
      cases b with
      | zero => exact (WithZero.not_lt_zero _ hab).elim
      | coe b =>
        change (2 : NNReal) ^ Multiplicative.toAdd a < (2 : NNReal) ^ Multiplicative.toAdd b
        rw [WithZero.coe_lt_coe] at hab
        exact zpow_right_strictMono₀ (by norm_num : (1 : NNReal) < 2) hab
  refine ⟨{
    hom' := f.comp MonoidWithZeroHom.ValueGroup₀.embedding
    strictMono' := hf_mono.comp MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
    exists_val_nontrivial := by
      refine ⟨HahnSeries.single 1 1, ?_, ?_⟩
      · rw [LaurentSeries.valuation_single_zpow]
        simp
      · rw [LaurentSeries.valuation_single_zpow]
        intro h
        have h1 : (WithZero.exp (-1 : ℤ) : ℤᵐ⁰) < 1 := by
          rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
          norm_num
        exact h1.ne h
  }⟩

lemma laurentSeries_charP (k : Type*) [Field k] (p : ℕ) [CharP k p] :
    CharP k⸨X⸩ p :=
  charP_of_injective_ringHom HahnSeries.C_injective p

lemma laurentSeries_coeff_pow_prime (k : Type*) [Field k] (p : ℕ) [hp : Fact p.Prime]
    [CharP k p] (h : k⸨X⸩) (m : ℤ) :
    (h ^ p).coeff m = if (p : ℤ) ∣ m then (h.coeff (m / p)) ^ p else 0 := by
  have : CharP k⸨X⸩ p := laurentSeries_charP k p
  let M : ℤ := max 1 (m + 1)
  have hmM : m < M := lt_of_lt_of_le (lt_add_one m) (le_max_right _ _)
  let B : ℤ := h.order
  let s : Finset ℤ := Finset.Ico B M
  let P : k⸨X⸩ := ∑ n ∈ s, HahnSeries.single n (h.coeff n)
  let Q : k⸨X⸩ := h - P
  have hP_coeff : ∀ n : ℤ, P.coeff n = if n ∈ s then h.coeff n else 0 := by
    intro n
    simp only [P, HahnSeries.coeff_sum, HahnSeries.coeff_single]
    simp_rw [eq_comm (a := n)]
    rw [Finset.sum_ite_eq']
  have hQ_coeff : ∀ n : ℤ, n < M → Q.coeff n = 0 := by
    intro n hn
    rw [HahnSeries.coeff_sub, hP_coeff, sub_eq_zero]
    by_cases hBn : B ≤ n
    · simp [s, hBn, hn]
    · rw [HahnSeries.coeff_eq_zero_of_lt_order (not_le.mp hBn), if_neg]
      simp [s, hBn]
  have hvQ : Valued.v Q ≤ WithZero.exp (-M) :=
    (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero k).mpr hQ_coeff
  have hvQp : Valued.v (Q ^ p) ≤ WithZero.exp (-((p : ℤ) * M)) := by
    rw [map_pow]
    calc (Valued.v Q) ^ p
        ≤ (WithZero.exp (-M)) ^ p := pow_le_pow_left' hvQ p
      _ = WithZero.exp (-((p : ℤ) * M)) := by
          rw [← WithZero.exp_nsmul, smul_neg, nsmul_eq_mul]
  have hm_lt_pM : m < (p : ℤ) * M := by
    have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast hp.out.one_lt.le
    calc m < M := hmM
      _ = 1 * M := (one_mul M).symm
      _ ≤ (p : ℤ) * M := mul_le_mul_of_nonneg_right hp1 (by omega)
  have hQm : (Q ^ p).coeff m = 0 :=
    LaurentSeries.coeff_zero_of_lt_valuation k hvQp hm_lt_pM
  have hp_eq : h ^ p = P ^ p + Q ^ p := by
    have hPQ : h = P + Q := by simp [Q]
    rw [hPQ, add_pow_char]
  rw [hp_eq, HahnSeries.coeff_add, hQm, add_zero]
  have hPp : P ^ p = ∑ n ∈ s, HahnSeries.single ((p : ℤ) * n) ((h.coeff n) ^ p) := by
    simp only [P, sum_pow_char]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [HahnSeries.single_pow, nsmul_eq_mul]
  rw [hPp, HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_single]
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
    have hp0 : (p : ℤ) ≠ 0 := hp_pos.ne'
    have hq_div : (p : ℤ) * q / (p : ℤ) = q := Int.mul_ediv_cancel_left q hp0
    rw [hq_div]
    have hq_lt_M : q < M := by nlinarith
    trans (∑ x ∈ s, if x = q then (h.coeff x) ^ p else 0)
    · refine Finset.sum_congr rfl fun x _ => ?_
      simp [hp.out.ne_zero, eq_comm]
    rw [Finset.sum_ite_eq']
    split_ifs with hqs
    · rfl
    · have hqB : q < B := by
        by_contra hle
        exact hqs (Finset.mem_Ico.mpr ⟨not_lt.mp hle, hq_lt_M⟩)
      rw [HahnSeries.coeff_eq_zero_of_lt_order hqB, zero_pow hp.out.ne_zero]
  · refine Finset.sum_eq_zero fun n _ => ?_
    rw [if_neg]
    intro heq
    exact hdvd ⟨n, heq⟩

lemma laurentSeries_eq_sum_single_mul_pow_prime
    (k : Type*) [Field k] [IsAlgClosed k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    (f : k⸨X⸩) :
    ∃ g : Fin p → k⸨X⸩,
      f = ∑ r : Fin p, HahnSeries.single (r : ℤ) 1 * (g r) ^ p := by
  classical
  have hroot : ∀ a : k, ∃ c : k, c ^ p = a := fun a => by
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root (X ^ p - C a) (by
      rw [Polynomial.degree_X_pow_sub_C hp.out.pos]
      exact_mod_cast hp.out.pos.ne')
    refine ⟨c, ?_⟩
    simpa [sub_eq_zero] using hc
  choose rt hrt using hroot
  have hrt_zero : rt 0 = 0 := by
    by_contra h0
    exact (pow_ne_zero p h0) (hrt 0)
  let B : ℤ := f.order
  let g : Fin p → k⸨X⸩ := fun r =>
    HahnSeries.mk (fun n : ℤ => rt (f.coeff ((p : ℤ) * n + (r : ℤ)))) <| by
      refine Set.IsWF.isPWO (BddBelow.wellFoundedOn_lt ?_)
      refine ⟨min 0 (B - p), fun n hn => ?_⟩
      simp only [Function.mem_support, ne_eq] at hn
      have hfn : f.coeff ((p : ℤ) * n + (r : ℤ)) ≠ 0 := by
        intro hz
        apply hn
        rw [hz, hrt_zero]
      have hBn : B ≤ (p : ℤ) * n + (r : ℤ) :=
        HahnSeries.order_le_of_coeff_ne_zero hfn
      have hrp : (r : ℤ) < p := by exact_mod_cast r.isLt
      have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast hp.out.one_lt.le
      nlinarith [min_le_left 0 (B - p), min_le_right 0 (B - p)]
  refine ⟨g, ?_⟩
  ext m
  rw [HahnSeries.coeff_sum]
  have h_term : ∀ r : Fin p,
      (HahnSeries.single (r : ℤ) 1 * (g r) ^ p).coeff m =
        if m % (p : ℤ) = (r : ℤ) then f.coeff m else 0 := by
    intro r
    rw [HahnSeries.coeff_single_mul, one_mul, laurentSeries_coeff_pow_prime k p]
    by_cases hmod : m % (p : ℤ) = (r : ℤ)
    · have hdvd : (p : ℤ) ∣ m - (r : ℤ) := by
        have := Int.mul_ediv_add_emod m (p : ℤ)
        rw [hmod] at this
        exact ⟨m / (p : ℤ), by linarith⟩
      rw [if_pos hdvd, if_pos hmod, hrt, Int.mul_ediv_cancel' hdvd, sub_add_cancel]
    · have hndvd : ¬ (p : ℤ) ∣ m - (r : ℤ) := by
        rintro ⟨q, hq⟩
        apply hmod
        have hrp : (0 : ℤ) ≤ (r : ℤ) ∧ (r : ℤ) < p := ⟨by omega, by exact_mod_cast r.isLt⟩
        have hm_eq : m = (p : ℤ) * q + (r : ℤ) := by linarith
        rw [hm_eq, Int.mul_add_emod_self_left, Int.emod_eq_of_lt hrp.1 hrp.2]
      rw [if_neg hndvd, if_neg hmod]
  simp_rw [h_term]
  have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  have hmod_lt : 0 ≤ m % (p : ℤ) ∧ m % (p : ℤ) < p :=
    ⟨Int.emod_nonneg m hp_pos.ne', Int.emod_lt_of_pos m hp_pos⟩
  let r₀ : Fin p := ⟨(m % (p : ℤ)).toNat, by omega⟩
  have hr₀ : (r₀ : ℤ) = m % (p : ℤ) := by
    simp [r₀, Int.toNat_of_nonneg hmod_lt.1]
  rw [Finset.sum_eq_single r₀]
  · simp [hr₀]
  · intro r _ hne
    rw [if_neg]
    intro heq
    apply hne
    ext
    have : (r : ℤ) = (r₀ : ℤ) := heq.symm.trans hr₀.symm
    omega
  · intro hmem
    exact (hmem (Finset.mem_univ r₀)).elim

noncomputable def frobSub (A : Type*) [Field A] (p : ℕ) [hp : Fact p.Prime] [CharP A p] :
    Subfield A where
  carrier := {x : A | ∃ y : A, y ^ p = x}
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, mul_pow a b p⟩
  one_mem' := ⟨1, one_pow p⟩
  add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, add_pow_char a b p⟩
  zero_mem' := ⟨0, zero_pow hp.out.ne_zero⟩
  neg_mem' := by
    rintro _ ⟨a, rfl⟩
    refine ⟨-a, ?_⟩
    rcases hp.out.eq_two_or_odd with rfl | hodd
    · rw [neg_sq, CharTwo.neg_eq]
    · exact (Nat.odd_iff.mpr hodd).neg_pow a
  inv_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨a⁻¹, inv_pow a p⟩

lemma mem_frobSub_iff {A : Type*} [Field A] (p : ℕ) [Fact p.Prime] [CharP A p] (x : A) :
    x ∈ frobSub A p ↔ ∃ y : A, y ^ p = x := Iff.rfl

private lemma frob_inj_of_charP {A : Type*} [Field A] (p : ℕ) [hp : Fact p.Prime] [CharP A p]
    {a b : A} (hab : a ^ p = b ^ p) : a = b := by
  have : (a - b) ^ p = 0 := by rw [sub_pow_char, hab, sub_self]
  by_contra hne
  exact pow_ne_zero p (sub_ne_zero.mpr hne) this

lemma finrank_frobSub_laurentSeries
    (k : Type*) [Field k] [IsAlgClosed k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    [CharP k⸨X⸩ p] :
    Module.finrank (frobSub k⸨X⸩ p) k⸨X⸩ = p := by
  let t : k⸨X⸩ := HahnSeries.single 1 1
  let v : Fin p → k⸨X⸩ := fun i => t ^ (i : ℕ)
  have hli : LinearIndependent (frobSub k⸨X⸩ p) v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i₀
    by_contra hi₀
    have hci₀ : (c i₀ : k⸨X⸩) ≠ 0 := by
      intro hz
      exact hi₀ (Subtype.ext hz)
    obtain ⟨y, hy⟩ := (mem_frobSub_iff p (c i₀ : k⸨X⸩)).mp (c i₀).2
    have hy0 : y ≠ 0 := by
      intro hz
      apply hci₀
      rw [← hy, hz, zero_pow hp.out.ne_zero]
    have hex : ∃ m : ℤ, y.coeff m ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hy0
      ext m
      exact hall m
    obtain ⟨m, hm⟩ := hex
    have hsum_coeff : (∑ i : Fin p, (c i : k⸨X⸩) * v i).coeff ((p : ℤ) * m + (i₀ : ℤ)) = 0 := by
      have : (∑ i : Fin p, c i • v i) = 0 := hc
      change (∑ i : Fin p, (c i : k⸨X⸩) * v i) = 0 at this
      rw [this, HahnSeries.coeff_zero]
    rw [HahnSeries.coeff_sum] at hsum_coeff
    have hterm : ∀ i : Fin p,
        ((c i : k⸨X⸩) * v i).coeff ((p : ℤ) * m + (i₀ : ℤ)) =
          if i = i₀ then (y.coeff m) ^ p else 0 := by
      intro i
      have hvi : v i = HahnSeries.single (i : ℤ) (1 : k) := by
        simp only [v, t, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]
      rw [hvi, HahnSeries.coeff_mul_single, mul_one]
      obtain ⟨yi, hyi⟩ := (mem_frobSub_iff p (c i : k⸨X⸩)).mp (c i).2
      rw [← hyi, laurentSeries_coeff_pow_prime k p]
      by_cases heq : i = i₀
      · subst heq
        have hdvd' : (p : ℤ) ∣ (p : ℤ) * m + (i : ℤ) - (i : ℤ) := by simp
        rw [if_pos hdvd', if_pos rfl]
        have hdiv : ((p : ℤ) * m + (i : ℤ) - (i : ℤ)) / (p : ℤ) = m := by
          have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
          simp [Int.mul_ediv_cancel_left m hp0]
        rw [hdiv]
        have hy_eq : yi = y := frob_inj_of_charP p (hyi.trans hy.symm)
        rw [hy_eq]
      · have hndvd : ¬ (p : ℤ) ∣ (p : ℤ) * m + (i₀ : ℤ) - (i : ℤ) := by
          rintro ⟨q, hq⟩
          have : (p : ℤ) ∣ (i₀ : ℤ) - (i : ℤ) := ⟨q - m, by linarith⟩
          have hi_lt : (0 : ℤ) ≤ i ∧ (i : ℤ) < p := ⟨by omega, by exact_mod_cast i.isLt⟩
          have hi₀_lt : (0 : ℤ) ≤ i₀ ∧ (i₀ : ℤ) < p := ⟨by omega, by exact_mod_cast i₀.isLt⟩
          obtain ⟨q', hq'⟩ := this
          have hq0 : q' = 0 := by nlinarith
          have hsub0 : (i₀ : ℤ) - (i : ℤ) = 0 := by
            rw [hq', hq0, mul_zero]
          apply heq
          ext
          omega
        rw [if_neg hndvd, if_neg heq]
    simp_rw [hterm] at hsum_coeff
    rw [Finset.sum_ite_eq' Finset.univ i₀, if_pos (Finset.mem_univ i₀)] at hsum_coeff
    exact pow_ne_zero p hm hsum_coeff
  have hsp : ⊤ ≤ Submodule.span (frobSub k⸨X⸩ p) (Set.range v) := by
    intro f _
    obtain ⟨g, hg⟩ := laurentSeries_eq_sum_single_mul_pow_prime k p f
    rw [hg]
    refine Submodule.sum_mem _ fun r _ => ?_
    have hr_mem : (g r) ^ p ∈ frobSub k⸨X⸩ p := (mem_frobSub_iff p _).mpr ⟨g r, rfl⟩
    let c : frobSub k⸨X⸩ p := ⟨(g r) ^ p, hr_mem⟩
    have hvr : v r = HahnSeries.single (r : ℤ) 1 := by
      simp [v, t, HahnSeries.single_pow]
    have hprod : HahnSeries.single (r : ℤ) 1 * (g r) ^ p = c • v r := by
      change HahnSeries.single (r : ℤ) 1 * (g r) ^ p = (c : k⸨X⸩) * v r
      rw [hvr, mul_comm]
    rw [hprod]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨r, rfl⟩)
  let b : Module.Basis (Fin p) (frobSub k⸨X⸩ p) k⸨X⸩ := Module.Basis.mk hli hsp
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

lemma finrank_frobSub_of_finiteDimensional
    (k : Type*) [Field k] [IsAlgClosed k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    (K : Type*) [Field K] [Algebra k⸨X⸩ K] [FiniteDimensional k⸨X⸩ K] [CharP K p] :
    Module.finrank (frobSub K p) K = p := by
  have : CharP k⸨X⸩ p := laurentSeries_charP k p
  let E := k⸨X⸩
  let Ep := frobSub E p
  let Kp := frobSub K p
  let fp : Ep →+* Kp :=
    { toFun := fun x => ⟨algebraMap E K x.1, by
        obtain ⟨y, hy⟩ := (mem_frobSub_iff p x.1).mp x.2
        exact (mem_frobSub_iff p _).mpr ⟨algebraMap E K y, by rw [← map_pow, hy]⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ _ _) }
  let : Algebra Ep Kp := fp.toAlgebra
  have : IsScalarTower Ep Kp K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let b := Module.Basis.ofVectorSpace E K
  let eE : E ≃+* Ep :=
    { toFun := fun x => ⟨x ^ p, (mem_frobSub_iff p _).mpr ⟨x, rfl⟩⟩
      invFun := fun x => Classical.choose ((mem_frobSub_iff p x.1).mp x.2)
      left_inv := fun x =>
        frob_inj_of_charP p (Classical.choose_spec ((mem_frobSub_iff p (x ^ p)).mp ⟨x, rfl⟩))
      right_inv := fun x => Subtype.ext (Classical.choose_spec ((mem_frobSub_iff p x.1).mp x.2))
      map_mul' := fun x y => Subtype.ext (mul_pow x y p)
      map_add' := fun x y => Subtype.ext (add_pow_char x y p) }
  let eK : K ≃+* Kp :=
    { toFun := fun x => ⟨x ^ p, (mem_frobSub_iff p _).mpr ⟨x, rfl⟩⟩
      invFun := fun x => Classical.choose ((mem_frobSub_iff p x.1).mp x.2)
      left_inv := fun x =>
        frob_inj_of_charP p (Classical.choose_spec ((mem_frobSub_iff p (x ^ p)).mp ⟨x, rfl⟩))
      right_inv := fun x => Subtype.ext (Classical.choose_spec ((mem_frobSub_iff p x.1).mp x.2))
      map_mul' := fun x y => Subtype.ext (mul_pow x y p)
      map_add' := fun x y => Subtype.ext (add_pow_char x y p) }
  have he_compat : ∀ (c : E) (x : K), eK (c • x) = eE c • eK x := by
    intro c x
    apply Subtype.ext
    change (c • x) ^ p = algebraMap E K (c ^ p) * x ^ p
    rw [Algebra.smul_def, mul_pow, map_pow]
  let v : Module.Basis.ofVectorSpaceIndex E K → Kp := fun i => eK (b i)
  have hli : LinearIndependent Ep v := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    have hc' : ∑ j ∈ s, eE.symm (c j) • b j = 0 := by
      apply eK.injective
      rw [map_zero, map_sum]
      convert hc using 2 with j _
      rw [he_compat, eE.apply_symm_apply]
    have h0 := (linearIndependent_iff'.mp b.linearIndependent) s (fun j => eE.symm (c j)) hc' i hi
    simpa using congrArg eE h0
  have hsp : ⊤ ≤ Submodule.span (Ep) (Set.range v) := by
    intro x _
    obtain ⟨y, rfl⟩ : ∃ y : K, eK y = x := ⟨eK.symm x, eK.apply_symm_apply x⟩
    suffices eK y ∈ Submodule.span Ep (Set.range v) from this
    have hy : y ∈ Submodule.span E (Set.range b) := by
      rw [b.span_eq]
      trivial
    clear * - hy he_compat b v Ep E K eE eK
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => simp
    | add a b _ _ ha hb =>
      rw [map_add]
      exact Submodule.add_mem _ ha hb
    | smul c a _ ha =>
      rw [he_compat]
      exact Submodule.smul_mem _ (eE c) ha
  let bK : Module.Basis (Module.Basis.ofVectorSpaceIndex E K) Ep Kp := Module.Basis.mk hli hsp
  have hfin_Kp : Module.finrank Ep Kp = Module.finrank E K := by
    rw [Module.finrank_eq_card_basis bK, Module.finrank_eq_card_basis b]
  have h_mul1 := Module.finrank_mul_finrank Ep E K
  have h_mul2 := Module.finrank_mul_finrank Ep Kp K
  have h_eq : Module.finrank Ep E * Module.finrank E K =
      Module.finrank Ep Kp * Module.finrank Kp K := h_mul1.trans h_mul2.symm
  rw [finrank_frobSub_laurentSeries k p, hfin_Kp, mul_comm p] at h_eq
  exact (Nat.mul_left_cancel Module.finrank_pos h_eq).symm

lemma finrank_adjoin_pth_root
    (K L : Type*) [Field K] [Field L] [Algebra K L] (p : ℕ) [hp : Fact p.Prime] [CharP L p]
    {y : L} (hy_not : y ∉ (algebraMap K L).range) (hy_pow : y ^ p ∈ (algebraMap K L).range) :
    Module.finrank K K⟮y⟯ = p := by
  have : CharP K p := (algebraMap K L).charP (algebraMap K L).injective p
  obtain ⟨a, ha⟩ := hy_pow
  let f : K[X] := X ^ p - C a
  have hf_mon : f.Monic := Polynomial.monic_X_pow_sub_C a hp.out.ne_zero
  have hf_root : f.aeval y = 0 := by
    simp [f, ha]
  have hy_int : IsIntegral K y := ⟨f, hf_mon, hf_root⟩
  rw [IntermediateField.adjoin.finrank hy_int]
  set m := minpoly K y
  have hm_mon : m.Monic := minpoly.monic hy_int
  have hm_dvd : m ∣ f := minpoly.dvd K y hf_root
  have hf_map : f.map (algebraMap K L) = (X - C y) ^ p := by
    simp only [f, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, ha]
    rw [Polynomial.C_pow, sub_pow_char]
  have hm_sp : (m.map (algebraMap K L)).Splits := by
    refine Polynomial.Splits.of_dvd ?_ (Polynomial.map_ne_zero hf_mon.ne_zero)
      (Polynomial.map_dvd (algebraMap K L) hm_dvd)
    rw [hf_map]
    exact Polynomial.Splits.pow (Polynomial.Splits.X_sub_C y) p
  have hm_roots : ∀ r ∈ (m.map (algebraMap K L)).roots, r = y := by
    intro r hr
    have hdvd_roots : (m.map (algebraMap K L)).roots ≤ (f.map (algebraMap K L)).roots :=
      Polynomial.roots.le_of_dvd (Polynomial.map_ne_zero hf_mon.ne_zero)
        (Polynomial.map_dvd _ hm_dvd)
    have hr' := Multiset.mem_of_le hdvd_roots hr
    rw [hf_map, Polynomial.roots_pow, Multiset.mem_nsmul] at hr'
    simpa [Polynomial.roots_X_sub_C] using hr'.2
  set d := m.natDegree
  have hd_pos : 0 < d := minpoly.natDegree_pos hy_int
  have hd_gt_one : 1 < d := by
    by_contra hle
    have hd1 : d = 1 := by omega
    obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one K y
      (by rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hy_int)]; exact_mod_cast hd1)
    exact hy_not ⟨c, hc⟩
  have hd_le : d ≤ p := by
    calc d ≤ f.natDegree := Polynomial.natDegree_le_of_dvd hm_dvd hf_mon.ne_zero
      _ = p := Polynomial.natDegree_X_pow_sub_C
  by_contra hne
  have hd_lt : d < p := lt_of_le_of_ne hd_le hne
  have hm_eq : m.map (algebraMap K L) = (X - C y) ^ d := by
    have hcard : (m.map (algebraMap K L)).roots.card = d := by
      rw [← hm_sp.natDegree_eq_card_roots, Polynomial.natDegree_map]
    have hrep : (m.map (algebraMap K L)).roots = Multiset.replicate d y := by
      rw [Multiset.eq_replicate]
      exact ⟨hcard, hm_roots⟩
    have hprod := hm_sp.eq_prod_roots_of_monic (hm_mon.map (algebraMap K L))
    rw [hrep, Multiset.map_replicate, Multiset.prod_replicate] at hprod
    exact hprod
  have hnext : (m.map (algebraMap K L)).nextCoeff = -((d : L) * y) := by
    rw [hm_eq, (Polynomial.monic_X_sub_C y).nextCoeff_pow d,
      Polynomial.nextCoeff_X_sub_C, nsmul_eq_mul]
    ring
  have hnext_lhs : (m.map (algebraMap K L)).nextCoeff = algebraMap K L m.nextCoeff := by
    rw [Polynomial.nextCoeff_of_natDegree_pos (by rw [Polynomial.natDegree_map]; exact hd_pos),
      Polynomial.nextCoeff_of_natDegree_pos hd_pos, Polynomial.natDegree_map, Polynomial.coeff_map]
  have hd0 : (d : K) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff K p]
    exact Nat.not_dvd_of_pos_of_lt hd_pos hd_lt
  apply hy_not
  refine ⟨-(m.nextCoeff / (d : K)), ?_⟩
  rw [map_neg, map_div₀, map_natCast, ← hnext_lhs, hnext]
  have hd0L : (d : L) ≠ 0 := by simpa only [← map_natCast (algebraMap K L)] using
    (map_ne_zero (algebraMap K L)).mpr hd0
  field_simp

private lemma frobSub_eq_of_finrank_eq
    (k : Type*) [Field k] [IsAlgClosed k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    (K' : Type*) [Field K'] [Algebra k⸨X⸩ K'] [FiniteDimensional k⸨X⸩ K'] [CharP K' p]
    (Kf : Subfield K') (h_frob_le_Kf : frobSub K' p ≤ Kf) (hfin_K_K' : Module.finrank Kf K' = p) :
    frobSub K' p = Kf := by
  have hfin_K'_frob : Module.finrank (frobSub K' p) K' = p :=
    finrank_frobSub_of_finiteDimensional k p K'
  let : Algebra (frobSub K' p) Kf := (Subfield.inclusion h_frob_le_Kf).toAlgebra
  have : IsScalarTower (frobSub K' p) Kf K' :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_mul := Module.finrank_mul_finrank (frobSub K' p) Kf K'
  rw [hfin_K'_frob, hfin_K_K'] at h_mul
  have hfin_frob_Kf : Module.finrank (frobSub K' p) Kf = 1 :=
    Nat.eq_of_mul_eq_mul_right hp.out.pos (h_mul.trans (one_mul p).symm)
  apply le_antisymm h_frob_le_Kf
  intro z hz
  obtain ⟨v, -, hv⟩ := finrank_eq_one_iff'.mp hfin_frob_Kf
  obtain ⟨c, hc⟩ := hv 1
  have hc0 : c ≠ 0 := by
    intro hz0
    rw [hz0, zero_smul] at hc
    exact one_ne_zero hc.symm
  obtain ⟨d, hd⟩ := hv ⟨z, hz⟩
  have hzv : (⟨z, hz⟩ : Kf) = (d * c⁻¹) • (1 : Kf) := by
    rw [← hc, smul_smul, mul_assoc, inv_mul_cancel₀ hc0, mul_one, ← hd]
  change (⟨z, hz⟩ : Kf) = algebraMap (frobSub K' p) Kf (d * c⁻¹) * 1 at hzv
  rw [mul_one] at hzv
  have hzv' : z = ((d * c⁻¹ : frobSub K' p) : K') := congrArg Subtype.val hzv
  exact hzv'.symm ▸ (d * c⁻¹).2

lemma purely_inseparable_tower_aux
    (k : Type*) [Field k] [IsAlgClosed k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    (L : Type*) [Field L] [Algebra k⸨X⸩ L] [FiniteDimensional k⸨X⸩ L]
    (n : ℕ) :
    haveI : CharP k⸨X⸩ p := laurentSeries_charP k p
    ∀ (K : IntermediateField k⸨X⸩ L) (e : ℕ) (u : L) (hu_mem : u ∈ K),
      Module.finrank K L ≤ n →
      IsPurelyInseparable K L →
      u ^ (p ^ e) = algebraMap k⸨X⸩ L (HahnSeries.single 1 1) →
      K = separableClosure k⸨X⸩ L ⊔ k⸨X⸩⟮u⟯ →
      (∀ z : K,
        haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k⸨X⸩ K).injective p
        z ∈ Subfield.closure ((frobSub K p : Set K) ∪ {(⟨u, hu_mem⟩ : K)})) →
      ∃ (e' : ℕ) (u' : L), u' ^ (p ^ e') = algebraMap k⸨X⸩ L (HahnSeries.single 1 1) ∧
        Algebra.IsSeparable k⸨X⸩⟮u'⟯ L := by
  have : CharP k⸨X⸩ p := laurentSeries_charP k p
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k⸨X⸩ L).injective p
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro K e u hu_mem hn hpi hu_pow hK_eq hK_gen
    by_cases htop : K = ⊤
    · refine ⟨e, u, hu_pow, ?_⟩
      rw [← separableClosure.eq_top_iff]
      have hsc_le : (separableClosure k⸨X⸩ L) ≤ (separableClosure k⸨X⸩⟮u⟯ L).restrictScalars k⸨X⸩ := by
        intro s hs
        exact mem_separableClosure_iff.mpr
          ((mem_separableClosure_iff.mp hs).tower_top k⸨X⸩⟮u⟯)
      have hu_le : k⸨X⸩⟮u⟯ ≤ (separableClosure k⸨X⸩⟮u⟯ L).restrictScalars k⸨X⸩ := by
        rw [IntermediateField.adjoin_simple_le_iff]
        exact IntermediateField.algebraMap_mem (separableClosure k⸨X⸩⟮u⟯ L)
          (IntermediateField.AdjoinSimple.gen k⸨X⸩ u)
      have htop' : ((separableClosure k⸨X⸩⟮u⟯ L).restrictScalars k⸨X⸩) = ⊤ := by
        rw [eq_top_iff, ← htop, hK_eq]
        exact sup_le hsc_le hu_le
      rw [eq_top_iff]
      intro x _
      have hx : x ∈ ((separableClosure k⸨X⸩⟮u⟯ L).restrictScalars k⸨X⸩) := by
        rw [htop']; trivial
      exact hx
    · have hex : ∃ x : L, x ∉ K := by
        by_contra hall
        push Not at hall
        apply htop
        rw [eq_top_iff]
        intro x _
        exact hall x
      obtain ⟨x, hx⟩ := hex
      have hpow : ∃ m : ℕ, x ^ (p ^ m) ∈ K :=
        (isPurelyInseparable_iff_pow_mem K p).mp hpi x |>.imp fun m hm => by
          obtain ⟨c, hc⟩ := hm
          rw [← hc]
          exact c.2
      classical
      let m := Nat.find hpow
      have hm_mem : x ^ (p ^ m) ∈ K := Nat.find_spec hpow
      have hm_pos : 0 < m := by
        by_contra hm0
        have hm_eq0 : m = 0 := by omega
        rw [hm_eq0, pow_zero, pow_one] at hm_mem
        exact hx hm_mem
      let y : L := x ^ (p ^ (m - 1))
      have hy_not : y ∉ K := by
        have hlt : m - 1 < m := Nat.sub_lt hm_pos zero_lt_one
        exact Nat.find_min hpow hlt
      have hy_pow : y ^ p ∈ K := by
        dsimp [y]
        rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hm_pos]
        exact hm_mem
      have hy_not_range : y ∉ (algebraMap K L).range := by
        rintro ⟨c, hc⟩
        apply hy_not
        rw [← hc]
        exact c.2
      have hy_pow_range : y ^ p ∈ (algebraMap K L).range := ⟨⟨y ^ p, hy_pow⟩, rfl⟩
      have hfin_KKy : Module.finrank K K⟮y⟯ = p :=
        finrank_adjoin_pth_root K L p hy_not_range hy_pow_range
      let K' : IntermediateField k⸨X⸩ L := (K⟮y⟯).restrictScalars k⸨X⸩
      have : CharP K p := charP_of_injective_algebraMap (algebraMap k⸨X⸩ K).injective p
      have : CharP K' p := charP_of_injective_algebraMap (algebraMap k⸨X⸩ K').injective p
      have : FiniteDimensional k⸨X⸩ K := FiniteDimensional.left k⸨X⸩ K L
      have : FiniteDimensional k⸨X⸩ K' := FiniteDimensional.left k⸨X⸩ K' L
      have hfin_p := finrank_frobSub_of_finiteDimensional k p K
      have h_frob_le_K : ∀ z : K', (z : L) ^ p ∈ K := by
        intro z
        have hz : (z : L) ∈ (K⟮y⟯ : Set L) := z.2
        have hz_int : IsIntegral K (y : L) := by
          refine ⟨X ^ p - C ⟨y ^ p, hy_pow⟩, Polynomial.monic_X_pow_sub_C _ hp.out.ne_zero, ?_⟩
          simp
        change (z : L) ∈ (K⟮y⟯.toSubalgebra : Set L) at hz
        rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hz_int.isAlgebraic] at hz
        suffices h : ∀ w ∈ Algebra.adjoin K ({y} : Set L), w ^ p ∈ K from h z.1 hz
        intro w hw
        induction hw using Algebra.adjoin_induction with
        | mem u₀ hu₀ =>
          rcases Set.mem_singleton_iff.mp hu₀ with rfl
          exact hy_pow
        | algebraMap r => exact (r ^ p).2
        | add a b _ _ ha hb =>
          rw [add_pow_char]
          exact K.add_mem ha hb
        | mul a b _ _ ha hb =>
          rw [mul_pow]
          exact K.mul_mem ha hb
      have hK_le_K' : K ≤ K' := fun w hw =>
        IntermediateField.algebraMap_mem K⟮y⟯ ⟨w, hw⟩
      let Kf : Subfield K' := (K.toSubfield).comap K'.subtype
      have h_frob_le_Kf : frobSub K' p ≤ Kf := by
        rintro z ⟨w, hw⟩
        change (z : L) ∈ K
        have : (w : L) ^ p = (z : L) := congrArg (fun t : K' => (t : L)) hw
        rw [← this]
        exact h_frob_le_K w
      have hfin_K_K' : Module.finrank Kf K' = p := by
        let e1 : K ≃+* Kf :=
          { toFun := fun w => ⟨⟨w.1, hK_le_K' w.2⟩, w.2⟩
            invFun := fun w => ⟨w.1.1, w.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_mul' := fun _ _ => rfl
            map_add' := fun _ _ => rfl }
        let bK := Module.Basis.ofVectorSpace K K⟮y⟯
        let eK' : K⟮y⟯ ≃+ K' :=
          { toFun := fun w => ⟨w.1, w.2⟩
            invFun := fun w => ⟨w.1, w.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl }
        have hli' : LinearIndependent Kf (fun i => eK' (bK i)) := by
          rw [linearIndependent_iff']
          intro s c hc i hi
          have hc' : ∑ j ∈ s, e1.symm (c j) • bK j = 0 := by
            apply Subtype.ext
            have h1 := congrArg (fun t : K' => (t : L)) hc
            rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero] at h1 ⊢
            convert h1 using 1
            refine Finset.sum_congr rfl fun j _ => rfl
          have h0 := (linearIndependent_iff'.mp bK.linearIndependent) s
            (fun j => e1.symm (c j)) hc' i hi
          exact e1.symm.injective (by simpa using h0)
        have hsp' : ⊤ ≤ Submodule.span Kf (Set.range fun i => eK' (bK i)) := by
          intro z _
          have hz_span : ∀ w ∈ Submodule.span K (Set.range bK),
              eK' w ∈ Submodule.span Kf (Set.range fun i => eK' (bK i)) := by
            intro w hw
            induction hw using Submodule.span_induction with
            | mem t ht =>
              obtain ⟨i, rfl⟩ := ht
              exact Submodule.subset_span ⟨i, rfl⟩
            | zero => exact Submodule.zero_mem _
            | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
            | smul c a _ ha => exact Submodule.smul_mem _ (e1 c) ha
          exact hz_span ⟨z.1, z.2⟩ (by rw [bK.span_eq]; trivial)
        let b' : Module.Basis (Module.Basis.ofVectorSpaceIndex K K⟮y⟯) Kf K' :=
          Module.Basis.mk hli' hsp'
        rw [Module.finrank_eq_card_basis b', ← Module.finrank_eq_card_basis bK, hfin_KKy]
      have hfrob_eq_Kf : frobSub K' p = Kf :=
        frobSub_eq_of_finrank_eq k p K' Kf h_frob_le_Kf hfin_K_K'
      have hu_frob' : (⟨u, hK_le_K' hu_mem⟩ : K') ∈ frobSub K' p := by
        rw [hfrob_eq_Kf]
        exact hu_mem
      have hu_ex : ∃ u'_sub : K', u'_sub ^ p = ⟨u, hK_le_K' hu_mem⟩ := hu_frob'
      let u'_sub : K' := Classical.choose hu_ex
      let u' : L := u'_sub.1
      have hu'_pow_p : u' ^ p = u :=
        congrArg (fun t : K' => (t : L)) (Classical.choose_spec hu_ex)
      have hu'_not_K : u' ∉ K := by
        intro hu'K
        have hu_frobK : (⟨u, hu_mem⟩ : K) ∈ frobSub K p := by
          rw [mem_frobSub_iff p]
          exact ⟨⟨u', hu'K⟩, Subtype.ext hu'_pow_p⟩
        have h_all_frob : ∀ z : K, z ∈ frobSub K p := by
          intro z
          have hsub_le : Subfield.closure ((frobSub K p : Set K) ∪ {(⟨u, hu_mem⟩ : K)}) ≤
              frobSub K p := by
            rw [Subfield.closure_le]
            rintro w (hw | hw)
            · exact hw
            · rcases Set.mem_singleton_iff.mp hw with rfl
              exact hu_frobK
          exact hsub_le (hK_gen z)
        have : FiniteDimensional (frobSub K p) K :=
          Module.finite_of_finrank_pos (by rw [hfin_p]; exact hp.out.pos)
        let bF := Module.Basis.ofVectorSpace (frobSub K p) K
        have hcard : 1 < Fintype.card (Module.Basis.ofVectorSpaceIndex (frobSub K p) K) := by
          rw [← Module.finrank_eq_card_basis bF, hfin_p]
          exact hp.out.one_lt
        obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp hcard
        have hlin : (⟨bF j, h_all_frob (bF j)⟩ : frobSub K p) • bF i +
            (⟨-(bF i), (frobSub K p).neg_mem (h_all_frob (bF i))⟩ : frobSub K p) • bF j = 0 := by
          change bF j * bF i + (-(bF i)) * bF j = 0
          ring
        have hzero : (⟨bF j, h_all_frob (bF j)⟩ : frobSub K p) = 0 := by
          have h := (linearIndependent_iff'.mp bF.linearIndependent) {i, j}
            (fun r => if r = i then ⟨bF j, h_all_frob (bF j)⟩
              else ⟨-(bF i), (frobSub K p).neg_mem (h_all_frob (bF i))⟩)
            (by rw [Finset.sum_pair hij]; simp [hij.symm, hlin]) i (Finset.mem_insert_self i {j})
          simpa using h
        exact bF.ne_zero j (congrArg Subtype.val hzero)
      have hu'_not_range : u' ∉ (algebraMap K L).range := by
        rintro ⟨c, hc⟩
        apply hu'_not_K
        rw [← hc]
        exact c.2
      have hu'_mem_Ky : u' ∈ K⟮y⟯ := u'_sub.2
      have hKu'_le : (K⟮u'⟯ : IntermediateField K L) ≤ K⟮y⟯ :=
        IntermediateField.adjoin_simple_le_iff.mpr hu'_mem_Ky
      have hu'_pow_range : u' ^ p ∈ (algebraMap K L).range := ⟨⟨u, hu_mem⟩, hu'_pow_p.symm⟩
      have hfin_KKu' : Module.finrank K K⟮u'⟯ = p :=
        finrank_adjoin_pth_root K L p hu'_not_range hu'_pow_range
      have hKu'_eq_Ky : (K⟮u'⟯ : IntermediateField K L) = K⟮y⟯ := by
        apply IntermediateField.eq_of_le_of_finrank_le hKu'_le
        rw [hfin_KKu', hfin_KKy]
      have hK'_eq_sup : K' = K ⊔ k⸨X⸩⟮u'⟯ := by
        dsimp [K']
        rw [← hKu'_eq_Ky, IntermediateField.restrictScalars_adjoin_eq_sup]
      have hu_le_u' : k⸨X⸩⟮u⟯ ≤ k⸨X⸩⟮u'⟯ := by
        rw [IntermediateField.adjoin_simple_le_iff, ← hu'_pow_p]
        exact pow_mem (IntermediateField.mem_adjoin_simple_self _ u') p
      have hK'_eq_full : K' = separableClosure k⸨X⸩ L ⊔ k⸨X⸩⟮u'⟯ := by
        rw [hK'_eq_sup, hK_eq, sup_assoc, sup_eq_right.mpr hu_le_u']
      have hu'_mem_K' : u' ∈ K' := u'_sub.2
      have hK'_gen : ∀ z : K',
          haveI : CharP K' p := charP_of_injective_algebraMap (algebraMap k⸨X⸩ K').injective p
          z ∈ Subfield.closure ((frobSub K' p : Set K') ∪ {(⟨u', hu'_mem_K'⟩ : K')}) := by
        intro z
        have hz_Ky : (z : L) ∈ (K⟮u'⟯ : Set L) := hKu'_eq_Ky ▸ z.2
        have hu'_int : IsIntegral K u' := by
          refine ⟨X ^ p - C ⟨u, hu_mem⟩, Polynomial.monic_X_pow_sub_C _ hp.out.ne_zero, ?_⟩
          simp [hu'_pow_p]
        change (z : L) ∈ (K⟮u'⟯.toSubalgebra : Set L) at hz_Ky
        rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hu'_int.isAlgebraic] at hz_Ky
        let S' : Subfield K' := Subfield.closure ((frobSub K' p : Set K') ∪ {(⟨u', hu'_mem_K'⟩ : K')})
        suffices hw₀ : ∀ w ∈ Algebra.adjoin K ({u'} : Set L), ∀ (hw : w ∈ K'), (⟨w, hw⟩ : K') ∈ S' from
          hw₀ z.1 hz_Ky z.2
        intro w hw_adj
        induction hw_adj using Algebra.adjoin_induction with
        | mem w₀ hw₀ =>
          intro _
          rcases Set.mem_singleton_iff.mp hw₀ with rfl
          exact Subfield.subset_closure (Or.inr rfl)
        | algebraMap r =>
          intro _
          have hr_Kf : (⟨r.1, hK_le_K' r.2⟩ : K') ∈ Kf := r.2
          rw [← hfrob_eq_Kf] at hr_Kf
          exact Subfield.subset_closure (Or.inl hr_Kf)
        | add a b ha_mem hb_mem ha hb =>
          intro _
          have hsub : Algebra.adjoin K ({u'} : Set L) ≤ K⟮u'⟯.toSubalgebra :=
            Algebra.adjoin_le (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self K u'))
          exact S'.add_mem (ha (hKu'_le (hsub ha_mem))) (hb (hKu'_le (hsub hb_mem)))
        | mul a b ha_mem hb_mem ha hb =>
          intro _
          have hsub : Algebra.adjoin K ({u'} : Set L) ≤ K⟮u'⟯.toSubalgebra :=
            Algebra.adjoin_le (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self K u'))
          exact S'.mul_mem (ha (hKu'_le (hsub ha_mem))) (hb (hKu'_le (hsub hb_mem)))
      have hpi' : IsPurelyInseparable K' L := by
        rw [isPurelyInseparable_iff_pow_mem _ p]
        intro w
        obtain ⟨m', hm'⟩ := (isPurelyInseparable_iff_pow_mem K p).mp hpi w
        refine ⟨m', ⟨(hm'.choose : L), hK_le_K' hm'.choose.2⟩, ?_⟩
        exact hm'.choose_spec
      have hfin_lt : Module.finrank K' L < Module.finrank K L := by
        have h_mul' := Module.finrank_mul_finrank K K⟮y⟯ L
        have hfin_KyL : Module.finrank K' L = Module.finrank K⟮y⟯ L := by
          let bKy := Module.Basis.ofVectorSpace K⟮y⟯ L
          let e' : K⟮y⟯ ≃+* K' :=
            { toFun := fun w => ⟨w.1, w.2⟩
              invFun := fun w => ⟨w.1, w.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_mul' := fun _ _ => rfl
              map_add' := fun _ _ => rfl }
          have hli'' : LinearIndependent K' bKy := by
            rw [linearIndependent_iff']
            intro s c hc i hi
            have hc' : ∑ j ∈ s, e'.symm (c j) • bKy j = 0 := hc
            have h0 := (linearIndependent_iff'.mp bKy.linearIndependent) s
              (fun j => e'.symm (c j)) hc' i hi
            exact e'.symm.injective (by simpa using h0)
          have hsp'' : ⊤ ≤ Submodule.span K' (Set.range bKy) := by
            intro w _
            have hw : w ∈ Submodule.span K⟮y⟯ (Set.range bKy) := by
              rw [bKy.span_eq]; trivial
            clear * - hw e'
            induction hw using Submodule.span_induction with
            | mem z hz => exact Submodule.subset_span hz
            | zero => simp
            | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
            | smul c a _ ha => exact Submodule.smul_mem _ (e' c) ha
          let b'' : Module.Basis (Module.Basis.ofVectorSpaceIndex K⟮y⟯ L) K' L :=
            Module.Basis.mk hli'' hsp''
          rw [Module.finrank_eq_card_basis b'', Module.finrank_eq_card_basis bKy]
        rw [hfin_KyL, hfin_KKy] at *
        have hpos : 0 < Module.finrank K⟮y⟯ L := Module.finrank_pos
        nlinarith [hp.out.one_lt]
      have hu'_pow_e : u' ^ (p ^ (e + 1)) = algebraMap k⸨X⸩ L (HahnSeries.single 1 1) := by
        rw [pow_succ', pow_mul, hu'_pow_p, hu_pow]
      exact ih (Module.finrank K' L) (lt_of_lt_of_le hfin_lt hn) K' (e + 1) u' hu'_mem_K'
        le_rfl hpi' hu'_pow_e hK'_eq_full hK'_gen

lemma purely_inseparable_tower_of_k_laurentSeries
    (k : Type*) [Field k] [IsAlgClosed k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    (L : Type*) [Field L] [Algebra k⸨X⸩ L] [FiniteDimensional k⸨X⸩ L] :
    ∃ (e : ℕ) (u : L), u ^ (p ^ e) = algebraMap k⸨X⸩ L (HahnSeries.single 1 1) ∧
      Algebra.IsSeparable k⸨X⸩⟮u⟯ L := by
  have : CharP k⸨X⸩ p := laurentSeries_charP k p
  let t : k⸨X⸩ := HahnSeries.single 1 1
  let K0 : IntermediateField k⸨X⸩ L := separableClosure k⸨X⸩ L
  let u0 : L := algebraMap k⸨X⸩ L t
  have hu0_mem : u0 ∈ K0 := K0.algebraMap_mem t
  have hu0_pow : u0 ^ (p ^ 0) = algebraMap k⸨X⸩ L t := by simp [u0]
  have hK0_eq : K0 = separableClosure k⸨X⸩ L ⊔ k⸨X⸩⟮u0⟯ := by
    have hbot : k⸨X⸩⟮u0⟯ = ⊥ :=
      IntermediateField.adjoin_simple_eq_bot_iff.mpr ⟨t, rfl⟩
    rw [hbot, sup_bot_eq]
  have hK0_gen : ∀ z : K0,
      haveI : CharP K0 p := charP_of_injective_algebraMap (algebraMap k⸨X⸩ K0).injective p
      z ∈ Subfield.closure ((frobSub K0 p : Set K0) ∪ {(⟨u0, hu0_mem⟩ : K0)}) := by
    have : CharP K0 p := charP_of_injective_algebraMap (algebraMap k⸨X⸩ K0).injective p
    let S0 : Subfield K0 := Subfield.closure ((frobSub K0 p : Set K0) ∪ {(⟨u0, hu0_mem⟩ : K0)})
    have hE_le : ∀ x : k⸨X⸩, algebraMap k⸨X⸩ K0 x ∈ S0 := by
      intro x
      obtain ⟨g, hg⟩ := laurentSeries_eq_sum_single_mul_pow_prime k p x
      rw [hg, map_sum]
      refine S0.sum_mem fun r _ => ?_
      have hr_pow : HahnSeries.single (r : ℤ) (1 : k) = t ^ (r : ℕ) := by
        simp [t, HahnSeries.single_pow]
      rw [map_mul, hr_pow, map_pow, map_pow]
      refine S0.mul_mem (S0.pow_mem (Subfield.subset_closure (Or.inr rfl)) _) ?_
      refine Subfield.subset_closure (Or.inl ?_)
      change (algebraMap k⸨X⸩ K0 (g r)) ^ p ∈ frobSub K0 p
      rw [mem_frobSub_iff p]
      exact ⟨algebraMap k⸨X⸩ K0 (g r), rfl⟩
    let M0 : IntermediateField k⸨X⸩ K0 :=
      { __ := S0
        algebraMap_mem' := hE_le }
    have : Algebra.IsSeparable k⸨X⸩ K0 := separableClosure.isSeparable k⸨X⸩ L
    have : Algebra.IsSeparable M0 K0 :=
      ⟨fun z => (Algebra.IsSeparable.isSeparable k⸨X⸩ z).tower_top M0⟩
    have : IsPurelyInseparable M0 K0 := by
      rw [isPurelyInseparable_iff_pow_mem _ p]
      intro z
      refine ⟨1, ⟨z ^ p, Subfield.subset_closure (Or.inl ((mem_frobSub_iff p _).mpr ⟨z, rfl⟩))⟩, ?_⟩
      simp
    intro z
    obtain ⟨w, hw⟩ := IsPurelyInseparable.surjective_algebraMap_of_isSeparable M0 K0 z
    rw [← hw]
    exact w.2
  exact purely_inseparable_tower_aux k p L (Module.finrank K0 L) K0 0 u0 hu0_mem le_rfl
    (separableClosure.isPurelyInseparable k⸨X⸩ L) hu0_pow hK0_eq hK0_gen

private lemma moduleTopology_eq_of_tower
    (E F L : Type) [NontriviallyNormedField E] [CompleteSpace E]
    [NontriviallyNormedField F] [CompleteSpace F] [IsUltrametricDist F] [NormedAlgebra E F]
    [Field L] [Algebra E L] [Algebra F L] [IsScalarTower E F L]
    [FiniteDimensional E L] [FiniteDimensional F L] :
    moduleTopology F L = moduleTopology E L := by
  let : NormedField L := spectralNorm.normedField F L
  let : NormedAlgebra F L := spectralNorm.normedAlgebra F L
  have h1 : (inferInstance : TopologicalSpace L) = moduleTopology F L :=
    isModuleTopology_of_normedAlgebra F L
  have hcont_smul : ContinuousSMul E L := by
    refine ⟨?_⟩
    have hcontEF : Continuous (algebraMap E F) :=
      (continuous_id.smul continuous_const : Continuous fun r : E => r • (1 : F)).congr
        fun r => (Algebra.algebraMap_eq_smul_one r).symm
    have h_eq : (fun p : E × L => p.1 • p.2) = fun p : E × L => (algebraMap E F p.1) • p.2 := by
      ext ⟨c, z⟩
      exact (IsScalarTower.algebraMap_smul F c z).symm
    rw [h_eq]
    exact (hcontEF.comp continuous_fst).smul continuous_snd
  have h2 : (inferInstance : TopologicalSpace L) = moduleTopology E L := by
    have : IsModuleTopology E L := isModuleTopologyOfFiniteDimensional
    exact eq_moduleTopology E L
  exact h1.symm.trans h2

end OMA.P_mo_105310

open OMA.P_mo_105310 in
theorem OMA.solution : type_of% @OMA.S_mo_105310.main := by
  refine ⟨?_, ?_⟩
  · intro p _ L _ _ _
    let : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
    have : IsScalarTower ℚ ℚ_[p] L := IsScalarTower.of_algebraMap_eq fun q => by simp
    obtain ⟨β, hβ_int, hβ_top⟩ :=
      exists_krasner_primitive_integral ℚ_[p] L ℚ (Padic.denseRange_ratCast p)
    exact dense_adjoin_of_denseRange ℚ_[p] L ℚ (Padic.denseRange_ratCast p) hβ_int hβ_top
  · intro p hp L _ _ _
    let k := AlgebraicClosure (ZMod p)
    let E := k⸨X⸩
    let : Algebra (RatFunc k) L := Algebra.compHom L (algebraMap (RatFunc k) E)
    have : IsScalarTower (RatFunc k) E L := IsScalarTower.of_algebraMap_eq fun _ => rfl
    obtain ⟨e, u, hu_pow, hsep⟩ := purely_inseparable_tower_of_k_laurentSeries k p L
    have hu_intE : IsIntegral E u := by
      refine ⟨X ^ (p ^ e) - C (HahnSeries.single 1 1),
        Polynomial.monic_X_pow_sub_C _ (pow_ne_zero e hp.out.ne_zero), ?_⟩
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      rw [hu_pow, sub_self]
    let F := E⟮u⟯
    have : FiniteDimensional E F := IntermediateField.adjoin.finiteDimensional hu_intE
    have hu_intE₀ : IsIntegral (RatFunc k) u := by
      refine ⟨X ^ (p ^ e) - C RatFunc.X,
        Polynomial.monic_X_pow_sub_C _ (pow_ne_zero e hp.out.ne_zero), ?_⟩
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      rw [IsScalarTower.algebraMap_apply (RatFunc k) E L]
      change u ^ (p ^ e) - algebraMap E L (RatFunc.X : RatFunc k) = 0
      rw [RatFunc.coe_X, ← hu_pow, sub_self]
    let E₀ : IntermediateField (RatFunc k) L := (RatFunc k)⟮u⟯
    have : FiniteDimensional (RatFunc k) E₀ :=
      IntermediateField.adjoin.finiteDimensional hu_intE₀
    have hE₀_le : E₀ ≤ F.restrictScalars (RatFunc k) := by
      rw [IntermediateField.adjoin_simple_le_iff]
      exact IntermediateField.mem_adjoin_simple_self E u
    obtain ⟨hrank⟩ := laurentSeries_rankOne_nonempty k
    let : Valuation.RankOne (Valued.v : Valuation E ℤᵐ⁰) := hrank
    let : NontriviallyNormedField E := Valued.toNontriviallyNormedField E ℤᵐ⁰
    have : IsUltrametricDist E := Valued.instIsUltrametricDist E ℤᵐ⁰
    have : Algebra.IsSeparable F L := hsep
    let : NontriviallyNormedField F := spectralNorm.nontriviallyNormedField E F
    let : NormedAlgebra E F := spectralNorm.normedAlgebra E F
    have : IsUltrametricDist F := IsUltrametricDist.of_normedAlgebra E
    have : CompleteSpace F := spectralNorm.completeSpace E F
    have : FiniteDimensional F L := FiniteDimensional.right E F L
    let : Algebra E₀ F := (IntermediateField.inclusion hE₀_le).toAlgebra
    have : IsScalarTower E₀ F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hd : DenseRange (algebraMap E₀ F) := by
      rw [DenseRange, dense_iff_closure_eq]
      ext x
      simp only [Set.mem_univ, iff_true]
      let C : Subring F := (algebraMap E₀ F).fieldRange.toSubring.topologicalClosure
      change x ∈ C
      have hu_F : (⟨u, IntermediateField.mem_adjoin_simple_self E u⟩ : F) ∈ C := by
        apply Subring.le_topologicalClosure
        refine ⟨⟨u, IntermediateField.mem_adjoin_simple_self (RatFunc k) u⟩, rfl⟩
      have hE_F : ∀ c : E, algebraMap E F c ∈ C := by
        intro c
        have hc : c ∈ closure (Set.range (algebraMap (RatFunc k) E)) :=
          LaurentSeries.coe_range_dense c
        have hcont : Continuous (algebraMap E F) :=
          (continuous_id.smul continuous_const : Continuous fun r : E => r • (1 : F)).congr
            fun r => (Algebra.algebraMap_eq_smul_one r).symm
        have himg : algebraMap E F c ∈ closure (algebraMap E F '' Set.range (algebraMap (RatFunc k) E)) :=
          image_closure_subset_closure_image hcont (Set.mem_image_of_mem _ hc)
        refine closure_mono ?_ himg
        rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
        refine ⟨algebraMap (RatFunc k) E₀ r, ?_⟩
        apply Subtype.ext
        change algebraMap (RatFunc k) L r = algebraMap E L (algebraMap (RatFunc k) E r)
        exact IsScalarTower.algebraMap_apply (RatFunc k) E L r
      have hx_mem : (x : L) ∈ (E⟮u⟯.toSubalgebra : Set L) := x.2
      rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hu_intE.isAlgebraic] at hx_mem
      suffices h : ∀ w ∈ Algebra.adjoin E ({u} : Set L), ∀ (hw : w ∈ F), (⟨w, hw⟩ : F) ∈ C from
        h x.1 hx_mem x.2
      intro w hw_adj
      induction hw_adj using Algebra.adjoin_induction with
      | mem w₀ hw₀ =>
        intro _
        rcases Set.mem_singleton_iff.mp hw₀ with rfl
        exact hu_F
      | algebraMap r =>
        intro _
        exact hE_F r
      | add a b ha_mem hb_mem ha hb =>
        intro _
        have hsub : Algebra.adjoin E ({u} : Set L) ≤ E⟮u⟯.toSubalgebra :=
          Algebra.adjoin_le (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self E u))
        exact C.add_mem (ha (hsub ha_mem)) (hb (hsub hb_mem))
      | mul a b ha_mem hb_mem ha hb =>
        intro _
        have hsub : Algebra.adjoin E ({u} : Set L) ≤ E⟮u⟯.toSubalgebra :=
          Algebra.adjoin_le (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self E u))
        exact C.mul_mem (ha (hsub ha_mem)) (hb (hsub hb_mem))
    obtain ⟨β, hβ_int, hβ_top⟩ := exists_krasner_primitive_integral F L E₀ hd
    obtain ⟨K', hK'_fin, hK'_dense⟩ := dense_adjoin_of_denseRange F L E₀ hd hβ_int hβ_top
    let K : IntermediateField (RatFunc k) L := K'.restrictScalars (RatFunc k)
    refine ⟨K, FiniteDimensional.trans (RatFunc k) E₀ K', ?_⟩
    have htop_eq : moduleTopology F L = moduleTopology E L :=
      moduleTopology_eq_of_tower E F L
    change @Dense L (moduleTopology E L) (K : Set L)
    rw [← htop_eq]
    exact hK'_dense
