import OMAStatements.S_mo_71471

open MeasureTheory Finset OMA.S_mo_71471

private lemma moment_swap (b a : ℝ) (j : ℕ) : moment b a j = -moment a b j := by
  simp only [moment]
  ring

private lemma integral_Ioc_pow {b a : ℝ} (h : b ≤ a) (j : ℕ) :
    ∫ t : ℝ, t ^ j ∂volume.restrict (Set.Ioc b a) = moment b a j := by
  rw [← intervalIntegral.integral_of_le h, integral_pow, moment]

private lemma integrable_Ioc_pow (b a : ℝ) (j : ℕ) :
    Integrable (fun t : ℝ => t ^ j) (volume.restrict (Set.Ioc b a)) :=
  (continuous_pow j).integrableOn_Ioc

private lemma boxIntegrand_eq (n k m : ℕ) (x : Fin n → ℝ) :
    (∑ i : Fin n, x i ^ 2) ^ k * (∑ i : Fin n, x i) ^ m =
      ∑ p ∈ piAntidiag (univ : Finset (Fin n)) k,
        ∑ q ∈ piAntidiag (univ : Finset (Fin n)) m,
          (Nat.multinomial univ p : ℝ) * (Nat.multinomial univ q : ℝ) *
            ∏ i : Fin n, x i ^ (2 * p i + q i) := by
  rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_mul, ← pow_add]

private lemma boxIntegrable (b a : ℝ) (n k m : ℕ) :
    Integrable (fun x : Fin n → ℝ => (∑ i, x i ^ 2) ^ k * (∑ i, x i) ^ m)
      (Measure.pi fun _ : Fin n => volume.restrict (Set.Ioc b a)) := by
  simp_rw [boxIntegrand_eq]
  refine integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => ?_
  exact (Integrable.fintype_prod fun i => integrable_Ioc_pow b a (2 * p i + q i)).const_mul _

private lemma boxMoment_eq_multinomial {b a : ℝ} (h : b ≤ a) (n k m : ℕ) :
    boxMoment b a n k m =
      ∑ p ∈ piAntidiag (univ : Finset (Fin n)) k,
        ∑ q ∈ piAntidiag (univ : Finset (Fin n)) m,
          (Nat.multinomial univ p : ℝ) * (Nat.multinomial univ q : ℝ) *
            ∏ i, moment b a (2 * p i + q i) := by
  unfold boxMoment
  simp_rw [boxIntegrand_eq]
  rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
    (Integrable.fintype_prod fun i => integrable_Ioc_pow b a (2 * p i + q i)).const_mul _]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ fun q _ =>
    (Integrable.fintype_prod fun i => integrable_Ioc_pow b a (2 * p i + q i)).const_mul _]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_const_mul,
    MeasureTheory.integral_fintype_prod_eq_prod (f := fun i t => t ^ (2 * p i + q i))]
  simp_rw [integral_Ioc_pow h]

private lemma boxMoment_eq_boxTable {b a : ℝ} (h : b ≤ a) (n k m : ℕ) :
    boxMoment b a n k m = boxTable b a n k m := by
  induction n generalizing k m with
  | zero =>
    unfold boxMoment boxTable
    have huniv : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi fun _ => Set.univ := by simp
    have hμ : (Measure.pi (fun _ : Fin 0 => volume.restrict (Set.Ioc b a))).real Set.univ = 1 := by
      rw [Measure.real, huniv, Measure.pi_pi]
      simp
    simp only [Finset.univ_eq_empty, Finset.sum_empty, integral_const, smul_eq_mul, hμ, one_mul,
      zero_pow_eq]
    split_ifs <;> simp_all
  | succ n ih =>
    let μ : Measure ℝ := volume.restrict (Set.Ioc b a)
    have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0
    have hcomp :
        boxMoment b a (n + 1) k m =
          ∫ z : ℝ × (Fin n → ℝ),
            (z.1 ^ 2 + ∑ i : Fin n, z.2 i ^ 2) ^ k * (z.1 + ∑ i : Fin n, z.2 i) ^ m
              ∂(μ.prod (Measure.pi fun _ : Fin n => μ)) := by
      unfold boxMoment
      rw [← he.symm.integral_comp']
      congr 1
      ext z
      simp [Fin.sum_univ_succ]
    rw [hcomp]
    have hexpand : ∀ z : ℝ × (Fin n → ℝ),
        (z.1 ^ 2 + ∑ i : Fin n, z.2 i ^ 2) ^ k * (z.1 + ∑ i : Fin n, z.2 i) ^ m =
          ∑ p ∈ range (k + 1), ∑ q ∈ range (m + 1),
            ((k.choose p : ℝ) * (m.choose q : ℝ)) *
              (z.1 ^ (2 * p + q) *
                ((∑ i : Fin n, z.2 i ^ 2) ^ (k - p) * (∑ i : Fin n, z.2 i) ^ (m - q))) := by
      intro z
      rw [add_pow, add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← pow_mul, pow_add]
      ring
    simp_rw [hexpand]
    have hint : ∀ p q,
        Integrable
          (fun z : ℝ × (Fin n → ℝ) =>
            ((k.choose p : ℝ) * (m.choose q : ℝ)) *
              (z.1 ^ (2 * p + q) *
                ((∑ i : Fin n, z.2 i ^ 2) ^ (k - p) * (∑ i : Fin n, z.2 i) ^ (m - q))))
          (μ.prod (Measure.pi fun _ : Fin n => μ)) := fun p q =>
      ((integrable_Ioc_pow b a (2 * p + q)).mul_prod
        (boxIntegrable b a n (k - p) (m - q))).const_mul _
    rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hint p q]
    simp only [boxTable]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_finsetSum _ fun q _ => hint p q]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [integral_const_mul,
      MeasureTheory.integral_prod_mul (f := fun t : ℝ => t ^ (2 * p + q))
        (g := fun y : Fin n → ℝ => (∑ i, y i ^ 2) ^ (k - p) * (∑ i, y i) ^ (m - q)),
      integral_Ioc_pow h, ← boxMoment, ih]
    ring

private lemma boxTable_swap (b a : ℝ) (n k m : ℕ) :
    boxTable b a n k m = (-1 : ℝ) ^ n * boxTable a b n k m := by
  induction n generalizing k m with
  | zero => simp [boxTable]
  | succ n ih =>
    simp only [boxTable, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [moment_swap b a, ih]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_71471.main := by
  intro b a n k m
  unfold orientedBoxMoment
  split_ifs with h
  · exact ⟨boxMoment_eq_boxTable h n k m, boxMoment_eq_multinomial h n k m⟩
  · have hle : a ≤ b := le_of_not_ge h
    constructor
    · rw [boxMoment_eq_boxTable hle, boxTable_swap b a]
    · rw [boxMoment_eq_multinomial hle]
      simp_rw [moment_swap b a, Finset.prod_neg, Finset.card_univ, Fintype.card_fin,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
