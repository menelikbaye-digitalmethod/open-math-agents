import OMAStatements.S_wp_margulis

/-!
Reduction of Margulis's measure classification conjecture (Einsiedler-Katok-Lindenstrauss
Conjecture 1.1) for the full positive diagonal Cartan action on SL(k, R) / SL(k, Z) (3 <= k)
into the rank-2 case k = 3 and the higher-rank case 4 <= k.

Unconditional results established before splitting:
1. Closedness of Z inside R and closedness of the arithmetic lattice SL(k, Z) inside SL(k, R),
   making LatticeSpace k = SL(k, R) / SL(k, Z) a T1 space in which every singleton is Borel
   measurable.
2. Construction of the hyperbolic Cartan element a_0 = diag(2, 1 / 2, 1, ..., 1) in SL(k, R)
   for every k >= 3, with a_0 ^ n and a_0^{-1} ^ n positive diagonal for all n, and proof via
   conjugation invariance of matrix trace that g^{-1} * a_0 ^ n * g never lies in SL(k, Z) for
   n >= 1 because Tr(a_0 ^ n) = 2 ^ n + (1 / 2) ^ n + (k - 2) lies strictly between consecutive
   integers.
3. Injectivity of every forward orbit n |-> (a_0 ^ n) • x_0 on LatticeSpace k, hence
   non-atomicity (mu {x_0} = 0) and countable nullness (S.Countable -> mu S = 0) for every
   Cartan-invariant Borel probability measure mu on LatticeSpace k.
-/

open MeasureTheory OMA.S_wp_margulis
open scoped ENNReal

namespace OMA.R_wp_margulis_R1

private lemma isClosed_range_intCast : IsClosed (Set.range (Int.cast : ℤ → ℝ)) := by
  have hcompl : (Set.range (Int.cast : ℤ → ℝ))ᶜ = ⋃ m : ℤ, Set.Ioo (m : ℝ) ((m : ℝ) + 1) := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_range, Set.mem_iUnion, Set.mem_Ioo]
    constructor
    · intro hx
      refine ⟨⌊x⌋, ?_, Int.lt_floor_add_one x⟩
      rcases lt_or_eq_of_le (Int.floor_le x) with hlt | heq
      · exact hlt
      · exact False.elim (hx ⟨⌊x⌋, heq⟩)
    · rintro ⟨m, hm1, hm2⟩ ⟨n, rfl⟩
      have h1 : m < n := Int.cast_lt.mp hm1
      have h2 : n < m + 1 := by
        have hm2' : (n : ℝ) < ((m + 1 : ℤ) : ℝ) := by push_cast; exact hm2
        exact Int.cast_lt.mp hm2'
      omega
  rw [← isOpen_compl_iff, hcompl]
  exact isOpen_iUnion fun _ => isOpen_Ioo

private lemma mem_integerSubgroup_iff {k : ℕ} (g : SL k) :
    g ∈ integerSubgroup k ↔ ∀ i j : Fin k, g.1 i j ∈ Set.range (Int.cast : ℤ → ℝ) := by
  constructor
  · rintro ⟨M, rfl⟩ i j
    exact ⟨M.1 i j, rfl⟩
  · intro h
    let A : Matrix (Fin k) (Fin k) ℤ := fun i j => (h i j).choose
    have hA : (Int.castRingHom ℝ).mapMatrix A = g.1 :=
      Matrix.ext fun i j => (h i j).choose_spec
    have hdetR : ((A.det : ℤ) : ℝ) = 1 := by
      have hmap : ((Int.castRingHom ℝ).mapMatrix A).det = (A.det : ℝ) := by
        simpa using (RingHom.map_det (Int.castRingHom ℝ) A).symm
      rw [← hmap, hA, g.2]
    have hdet : A.det = 1 := by exact_mod_cast hdetR
    exact ⟨⟨A, hdet⟩, Subtype.ext hA⟩

private lemma isClosed_integerSubgroup (k : ℕ) :
    IsClosed (integerSubgroup k : Set (SL k)) := by
  have heq : (integerSubgroup k : Set (SL k)) =
      ⋂ i : Fin k, ⋂ j : Fin k, (fun g : SL k => g.1 i j) ⁻¹' Set.range (Int.cast : ℤ → ℝ) := by
    ext g
    simp only [SetLike.mem_coe, mem_integerSubgroup_iff, Set.mem_iInter, Set.mem_preimage]
  rw [heq]
  refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
  exact isClosed_range_intCast.preimage (by fun_prop)

private lemma borel_measurableSet_singleton (k : ℕ) (x : LatticeSpace k) :
    @MeasurableSet (LatticeSpace k) (borel (LatticeSpace k)) {x} := by
  have ht1 : T1Space (LatticeSpace k) :=
    QuotientGroup.t1Space_iff.mpr (isClosed_integerSubgroup k)
  have hcl : IsClosed ({x} : Set (LatticeSpace k)) := @isClosed_singleton _ _ ht1 x
  rw [borel_eq_generateFrom_isClosed]
  exact MeasurableSpace.measurableSet_generateFrom hcl

private lemma isPositiveDiagonal_pow {k : ℕ} {a : SL k}
    (ha : IsPositiveDiagonal a) : ∀ n : ℕ, IsPositiveDiagonal (a ^ n)
  | 0 => by
      refine ⟨fun i j hij => ?_, fun i => ?_⟩
      · simp [Matrix.one_apply_ne hij]
      · simp
  | n + 1 => by
      have ih := isPositiveDiagonal_pow ha n
      rw [pow_succ]
      refine ⟨fun i j hij => ?_, fun i => ?_⟩
      · change (∑ m : Fin k, (a ^ n).1 i m * a.1 m j) = 0
        refine Finset.sum_eq_zero fun m _ => ?_
        by_cases him : i = m
        · subst him
          rw [ha.1 i j hij, mul_zero]
        · rw [ih.1 i m him, zero_mul]
      · change 0 < ∑ m : Fin k, (a ^ n).1 i m * a.1 m i
        rw [Finset.sum_eq_single i]
        · exact mul_pos (ih.2 i) (ha.2 i)
        · intro m _ hmi
          rw [ih.1 i m hmi.symm, zero_mul]
        · intro hi
          exact absurd (Finset.mem_univ i) hi

private lemma diagonal_pow_val {k : ℕ} (d : Fin k → ℝ) (a : SL k)
    (ha : a.1 = Matrix.diagonal d) :
    ∀ n : ℕ, (a ^ n).1 = Matrix.diagonal (fun i => d i ^ n)
  | 0 => by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
  | n + 1 => by
      rw [pow_succ]
      change (a ^ n).1 * a.1 = Matrix.diagonal (fun i => d i ^ (n + 1))
      rw [diagonal_pow_val d a ha n, ha, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [pow_succ]
      · simp [Matrix.diagonal_apply_ne _ hij]

private lemma half_pow_lt_one : ∀ n : ℕ, 1 ≤ n → (1 / 2 : ℝ) ^ n < 1
  | 0, hn => absurd hn (by omega)
  | 1, _ => by norm_num
  | n + 2, _ => by
      have ih := half_pow_lt_one (n + 1) (by omega)
      have hpos : 0 < (1 / 2 : ℝ) ^ (n + 1) := by positivity
      calc (1 / 2 : ℝ) ^ (n + 2)
          = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by ring
        _ < (1 / 2 : ℝ) * 1 := by nlinarith
        _ < 1 := by norm_num

private lemma exists_hyperbolic_cartan_orbit {k : ℕ} (hk : 3 ≤ k) :
    ∃ a₀ : SL k, IsPositiveDiagonal a₀ ∧ IsPositiveDiagonal a₀⁻¹ ∧
      ∀ x₀ : LatticeSpace k, Function.Injective (fun n : ℕ => (a₀ ^ n) • x₀) := by
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by
    intro h
    exact Nat.zero_ne_one (congr_arg Fin.val h)
  let d : Fin k → ℝ := fun i => if i.val = 0 then 2 else if i.val = 1 then 1 / 2 else 1
  let d_inv : Fin k → ℝ := fun i => if i.val = 0 then 1 / 2 else if i.val = 1 then 2 else 1
  let R_set : Finset (Fin k) := (Finset.univ.erase i₀).erase i₁
  have hi₁_mem : i₁ ∈ Finset.univ.erase i₀ :=
    Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i₁⟩
  have hd_rest : ∀ i ∈ R_set, d i = 1 := by
    intro i hi
    have hi1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
    have hi0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hv0 : i.val ≠ 0 := fun hv => hi0 (Fin.ext hv)
    have hv1 : i.val ≠ 1 := fun hv => hi1 (Fin.ext hv)
    simp [d, hv0, hv1]
  have hd_inv_rest : ∀ i ∈ R_set, d_inv i = 1 := by
    intro i hi
    have hi1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
    have hi0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hv0 : i.val ≠ 0 := fun hv => hi0 (Fin.ext hv)
    have hv1 : i.val ≠ 1 := fun hv => hi1 (Fin.ext hv)
    simp [d_inv, hv0, hv1]
  have hdet_d : (Matrix.diagonal d).det = 1 := by
    rw [Matrix.det_diagonal, ← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase (Finset.univ.erase i₀) d hi₁_mem,
      Finset.prod_eq_one hd_rest]
    simp [d, i₀, i₁]
  have hdet_d_inv : (Matrix.diagonal d_inv).det = 1 := by
    rw [Matrix.det_diagonal, ← Finset.mul_prod_erase Finset.univ d_inv (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase (Finset.univ.erase i₀) d_inv hi₁_mem,
      Finset.prod_eq_one hd_inv_rest]
    simp [d_inv, i₀, i₁]
  let a₀ : SL k := ⟨Matrix.diagonal d, hdet_d⟩
  let a₀_inv : SL k := ⟨Matrix.diagonal d_inv, hdet_d_inv⟩
  have hmul_id : a₀ * a₀_inv = 1 := by
    apply Subtype.ext
    change Matrix.diagonal d * Matrix.diagonal d_inv = 1
    rw [Matrix.diagonal_mul_diagonal]
    have hprod1 : (fun i => d i * d_inv i) = fun _ => (1 : ℝ) := by
      ext i
      by_cases h0 : i.val = 0
      · simp [d, d_inv, h0]
      · by_cases h1 : i.val = 1
        · simp [d, d_inv, h1]
        · simp [d, d_inv, h0, h1]
    rw [hprod1, Matrix.diagonal_one]
  have ha₀_inv_eq : a₀⁻¹ = a₀_inv := inv_eq_of_mul_eq_one_right hmul_id
  have ha₀_pos : IsPositiveDiagonal a₀ := by
    refine ⟨fun i j hij => Matrix.diagonal_apply_ne _ hij, fun i => ?_⟩
    change 0 < Matrix.diagonal d i i
    rw [Matrix.diagonal_apply_eq]
    by_cases h0 : i.val = 0
    · simp [d, h0]
    · by_cases h1 : i.val = 1
      · simp [d, h1]
      · simp [d, h0, h1]
  have ha₀_inv_pos : IsPositiveDiagonal a₀⁻¹ := by
    rw [ha₀_inv_eq]
    refine ⟨fun i j hij => Matrix.diagonal_apply_ne _ hij, fun i => ?_⟩
    change 0 < Matrix.diagonal d_inv i i
    rw [Matrix.diagonal_apply_eq]
    by_cases h0 : i.val = 0
    · simp [d_inv, h0]
    · by_cases h1 : i.val = 1
      · simp [d_inv, h1]
      · simp [d_inv, h0, h1]
  have hno_int_conj : ∀ (n : ℕ), 1 ≤ n → ∀ g : SL k, g⁻¹ * (a₀ ^ n) * g ∉ integerSubgroup k := by
    intro n hn g hmem
    rcases hmem with ⟨M, hM⟩
    have htr_int : Matrix.trace (g⁻¹ * (a₀ ^ n) * g).1 = ((∑ i : Fin k, M.1 i i : ℤ) : ℝ) := by
      rw [← hM]
      simp [Matrix.trace, Matrix.diag]
    have htr_conj : Matrix.trace (g⁻¹ * (a₀ ^ n) * g).1 = Matrix.trace (a₀ ^ n).1 := by
      change Matrix.trace (g⁻¹.1 * (a₀ ^ n).1 * g.1) = Matrix.trace (a₀ ^ n).1
      rw [Matrix.trace_mul_cycle]
      have hgg : g.1 * g⁻¹.1 = 1 := by
        exact congr_arg Subtype.val (mul_inv_cancel g)
      rw [hgg, one_mul]
    have hcard_R : R_set.card = k - 2 := by
      dsimp [R_set]
      rw [Finset.card_erase_of_mem hi₁_mem, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_fin]
      omega
    have htr_val : Matrix.trace (a₀ ^ n).1 =
        (2 : ℝ) ^ n + (1 / 2 : ℝ) ^ n + ((k - 2 : ℕ) : ℝ) := by
      rw [diagonal_pow_val d a₀ rfl n]
      simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_apply_eq]
      rw [← Finset.add_sum_erase Finset.univ (fun i => d i ^ n) (Finset.mem_univ i₀),
        ← Finset.add_sum_erase (Finset.univ.erase i₀) (fun i => d i ^ n) hi₁_mem]
      have hsum_rest : (∑ i ∈ R_set, d i ^ n) = ((k - 2 : ℕ) : ℝ) := by
        have h1 : ∀ i ∈ R_set, d i ^ n = (1 : ℝ) := by
          intro i hi
          rw [hd_rest i hi, one_pow]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_R]
      rw [hsum_rest]
      simp only [d, i₀, i₁, ↓reduceIte, (by decide : ¬ (1 : ℕ) = 0)]
      ring
    let m_low : ℤ := (2 : ℤ) ^ n + ((k - 2 : ℕ) : ℤ)
    let m_tr : ℤ := ∑ i : Fin k, M.1 i i
    have heq_tr : (m_tr : ℝ) = (2 : ℝ) ^ n + (1 / 2 : ℝ) ^ n + ((k - 2 : ℕ) : ℝ) := by
      dsimp [m_tr]
      rw [← htr_int, htr_conj, htr_val]
    have hhalf_pos : 0 < (1 / 2 : ℝ) ^ n := by positivity
    have hhalf_lt : (1 / 2 : ℝ) ^ n < 1 := half_pow_lt_one n hn
    have hlow_lt : (m_low : ℝ) < (m_tr : ℝ) := by
      dsimp [m_low]
      push_cast
      linarith
    have hhigh_lt : (m_tr : ℝ) < ((m_low + 1 : ℤ) : ℝ) := by
      dsimp [m_low]
      push_cast
      linarith
    have h1 : m_low < m_tr := Int.cast_lt.mp hlow_lt
    have h2 : m_tr < m_low + 1 := Int.cast_lt.mp hhigh_lt
    omega
  refine ⟨a₀, ha₀_pos, ha₀_inv_pos, fun x₀ => ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x₀
  have hstep : ∀ {n₁ n₂ : ℕ}, n₁ < n₂ →
      (a₀ ^ n₁) • (QuotientGroup.mk g : LatticeSpace k) ≠
        (a₀ ^ n₂) • (QuotientGroup.mk g : LatticeSpace k) := by
    intro n₁ n₂ hlt heq
    have hmk : (QuotientGroup.mk (a₀ ^ n₁ * g) : LatticeSpace k) =
        QuotientGroup.mk (a₀ ^ n₂ * g) := heq
    have hmem := QuotientGroup.eq.mp hmk
    have hpow_split : a₀ ^ n₂ = a₀ ^ n₁ * a₀ ^ (n₂ - n₁) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
    have hconj : (a₀ ^ n₁ * g)⁻¹ * (a₀ ^ n₂ * g) = g⁻¹ * (a₀ ^ (n₂ - n₁)) * g := by
      rw [hpow_split]
      group
    rw [hconj] at hmem
    exact hno_int_conj (n₂ - n₁) (by omega) g hmem
  intro n₁ n₂ heq
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · exact False.elim (hstep hlt heq)
  · rfl
  · exact False.elim (hstep hgt heq.symm)

private lemma measure_singleton_eq_zero {k : ℕ} (hk : 3 ≤ k)
    (μ : @Measure (LatticeSpace k) (borel (LatticeSpace k)))
    (hprob : @IsProbabilityMeasure (LatticeSpace k) (borel (LatticeSpace k)) μ)
    (hinv : ∀ a : SL k, IsPositiveDiagonal a → LeftInvariant μ a)
    (x₀ : LatticeSpace k) :
    μ {x₀} = 0 := by
  obtain ⟨a₀, _, ha₀_inv_pos, hinj⟩ := exists_hyperbolic_cartan_orbit hk
  let y : ℕ → LatticeSpace k := fun n => (a₀ ^ n) • x₀
  have hy_meas : ∀ n : ℕ, μ {y n} = μ {x₀} := by
    intro n
    have hleft : LeftInvariant μ (a₀⁻¹ ^ n) := hinv (a₀⁻¹ ^ n) (isPositiveDiagonal_pow ha₀_inv_pos n)
    have hmap := congr_arg (fun ν : @Measure (LatticeSpace k) (borel (LatticeSpace k)) => ν {x₀}) hleft
    rw [Measure.map_apply (continuous_const_smul (a₀⁻¹ ^ n)).borel_measurable
      (borel_measurableSet_singleton k x₀)] at hmap
    have hpre : (fun z : LatticeSpace k => (a₀⁻¹ ^ n) • z) ⁻¹' {x₀} = {y n} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, y, inv_pow, inv_smul_eq_iff]
    rwa [hpre] at hmap
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℕ => ({y n} : Set (LatticeSpace k))) := by
    intro m n hmn
    exact Set.disjoint_singleton.mpr fun heq => hmn (hinj x₀ heq)
  have hmeas_set : ∀ n : ℕ,
      @MeasurableSet (LatticeSpace k) (borel (LatticeSpace k)) {y n} :=
    fun n => borel_measurableSet_singleton k (y n)
  have htsum_le : (∑' _ : ℕ, μ {x₀}) ≤ 1 := by
    calc (∑' _ : ℕ, μ {x₀})
        = ∑' n : ℕ, μ {y n} := tsum_congr fun n => (hy_meas n).symm
      _ = μ (⋃ n : ℕ, {y n}) := (measure_iUnion (μ := μ) hdisj hmeas_set).symm
      _ ≤ μ Set.univ := measure_mono (μ := μ) (Set.subset_univ _)
      _ = 1 := @measure_univ _ (borel (LatticeSpace k)) μ hprob
  by_contra hne
  have hle_one : μ {x₀} ≤ 1 := le_trans (ENNReal.le_tsum 0) htsum_le
  have hne_top : μ {x₀} ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hle_one ENNReal.one_lt_top)
  let r : ℝ := (μ {x₀}).toReal
  have hr_pos : 0 < r := ENNReal.toReal_pos hne hne_top
  let N : ℕ := ⌊1 / r⌋₊ + 2
  have hN_sum : (N : ℝ≥0∞) * μ {x₀} ≤ 1 := by
    have hsum : ∑ _ ∈ Finset.range N, μ {x₀} ≤ ∑' _ : ℕ, μ {x₀} :=
      ENNReal.sum_le_tsum (Finset.range N)
    simpa using le_trans hsum htsum_le
  have hN_real : (N : ℝ) * r ≤ 1 := by
    have htr := ENNReal.toReal_mono ENNReal.one_ne_top hN_sum
    simpa [r, ENNReal.toReal_mul] using htr
  have hgt : 1 < (N : ℝ) * r := by
    have hfloor : 1 / r < (N : ℝ) := by
      dsimp [N]
      push_cast
      linarith [Nat.lt_floor_add_one (1 / r)]
    exact (div_lt_iff₀ hr_pos).mp hfloor
  linarith

private lemma measure_countable_eq_zero {k : ℕ} (hk : 3 ≤ k)
    (μ : @Measure (LatticeSpace k) (borel (LatticeSpace k)))
    (hprob : @IsProbabilityMeasure (LatticeSpace k) (borel (LatticeSpace k)) μ)
    (hinv : ∀ a : SL k, IsPositiveDiagonal a → LeftInvariant μ a)
    {S : Set (LatticeSpace k)} (hS : S.Countable) :
    μ S = 0 := by
  by_cases hne : S.Nonempty
  · obtain ⟨f, rfl⟩ := hS.exists_eq_range hne
    have hunion : Set.range f = ⋃ n : ℕ, {f n} := by
      ext x
      simp [eq_comm]
    rw [hunion]
    have hle : μ (⋃ n : ℕ, {f n}) ≤ ∑' n : ℕ, μ {f n} :=
      measure_iUnion_le (μ := μ) (fun n => {f n})
    have hzero : (∑' n : ℕ, μ {f n}) = 0 := by
      simp [measure_singleton_eq_zero hk μ hprob hinv]
    exact nonpos_iff_eq_zero.mp (hzero ▸ hle)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact measure_empty (μ := μ)

def H1 : Prop :=
  ∀ μ : @Measure (LatticeSpace 3) (borel (LatticeSpace 3)),
    @IsProbabilityMeasure (LatticeSpace 3) (borel (LatticeSpace 3)) μ →
    (∀ a : SL 3, IsPositiveDiagonal a → LeftInvariant μ a) →
    CartanErgodic μ →
    (∀ S : Set (LatticeSpace 3), S.Countable → μ S = 0) →
    IsHomogeneous μ

def H2 : Prop :=
  ∀ (k : ℕ), 4 ≤ k →
    ∀ μ : @Measure (LatticeSpace k) (borel (LatticeSpace k)),
      @IsProbabilityMeasure (LatticeSpace k) (borel (LatticeSpace k)) μ →
      (∀ a : SL k, IsPositiveDiagonal a → LeftInvariant μ a) →
      CartanErgodic μ →
      (∀ S : Set (LatticeSpace k), S.Countable → μ S = 0) →
      IsHomogeneous μ

theorem main : H1 → H2 → type_of% @OMA.S_wp_margulis.main := by
  intro h1 h2 k hk μ hprob hinv herg
  have hcnt : ∀ S : Set (LatticeSpace k), S.Countable → μ S = 0 :=
    fun _ hS => measure_countable_eq_zero hk μ hprob hinv hS
  by_cases hk3 : k = 3
  · subst hk3
    exact h1 μ hprob hinv herg hcnt
  · have hk4 : 4 ≤ k := by omega
    exact h2 k hk4 μ hprob hinv herg hcnt

end OMA.R_wp_margulis_R1
