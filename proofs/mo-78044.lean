import OMAStatements.S_mo_78044

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace OMA.S_mo_78044.Proof

/-! ### Section 0: Basic Properties of `walkPos`, `walkMax`, `walkDiam`, and `pairToE2` -/

lemma walkPos_zero {E : Type*} [AddCommMonoid E] {N : ℕ} (d : Fin N → E) :
    walkPos d 0 = 0 := by
  unfold walkPos
  have : Finset.univ.filter (fun i : Fin N => i.val < (0 : Fin (N + 1)).val) = ∅ := by
    ext i; simp
  rw [this, Finset.sum_empty]

lemma walkPos_last {E : Type*} [AddCommMonoid E] {N : ℕ} (d : Fin N → E) :
    walkPos d (Fin.last N) = ∑ i : Fin N, d i := by
  unfold walkPos
  have : Finset.univ.filter (fun i : Fin N => i.val < (Fin.last N).val) = Finset.univ := by
    ext i; simp
  rw [this]

lemma walkPos_succ {E : Type*} [AddCommMonoid E] {N : ℕ} (d : Fin N → E) (k : Fin N) :
    walkPos d k.succ = walkPos d k.castSucc + d k := by
  unfold walkPos
  have hsub : Finset.univ.filter (fun i : Fin N => i.val < k.succ.val) =
      insert k (Finset.univ.filter (fun i : Fin N => i.val < k.castSucc.val)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_succ,
      Fin.val_castSucc, Nat.lt_succ_iff]
    constructor
    · intro h
      rcases lt_or_eq_of_le h with hlt | heq
      · exact Or.inr hlt
      · exact Or.inl (Fin.ext heq)
    · rintro (rfl | hlt)
      · exact le_rfl
      · exact le_of_lt hlt
  have hnot : k ∉ Finset.univ.filter (fun i : Fin N => i.val < k.castSucc.val) := by
    simp
  rw [hsub, Finset.sum_insert hnot, add_comm]

lemma walkPos_le_sum_norm {E : Type*} [SeminormedAddCommGroup E] {N : ℕ}
    (d : Fin N → E) (k : Fin (N + 1)) :
    ‖walkPos d k‖ ≤ ∑ i : Fin N, ‖d i‖ := by
  unfold walkPos
  calc ‖∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < k.val), d i‖
      ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < k.val), ‖d i‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin N, ‖d i‖ :=
        Finset.sum_le_univ_sum_of_nonneg (fun i => norm_nonneg (d i))

lemma walkMax_nonneg {E : Type*} [SeminormedAddCommGroup E] {N : ℕ} (x : Fin (N + 1) → E) :
    0 ≤ walkMax x := by
  unfold walkMax
  exact le_trans (norm_nonneg (x 0))
    (Finset.le_sup' (f := fun k : Fin (N + 1) => ‖x k‖) (Finset.mem_univ 0))

lemma norm_le_walkMax {E : Type*} [SeminormedAddCommGroup E] {N : ℕ}
    (x : Fin (N + 1) → E) (k : Fin (N + 1)) :
    ‖x k‖ ≤ walkMax x :=
  Finset.le_sup' (f := fun k : Fin (N + 1) => ‖x k‖) (Finset.mem_univ k)

lemma walkMax_le_iff {E : Type*} [SeminormedAddCommGroup E] {N : ℕ}
    (x : Fin (N + 1) → E) (c : ℝ) :
    walkMax x ≤ c ↔ ∀ k : Fin (N + 1), ‖x k‖ ≤ c := by
  unfold walkMax
  simp [Finset.sup'_le_iff]

lemma stepMax_nonneg {E : Type*} [SeminormedAddCommGroup E] {N : ℕ} (d : Fin N → E) :
    0 ≤ stepMax d :=
  walkMax_nonneg (walkPos d)

lemma walkDiam_nonneg {E : Type*} [SeminormedAddCommGroup E] {N : ℕ} (x : Fin (N + 1) → E) :
    0 ≤ walkDiam x := by
  unfold walkDiam
  exact le_trans (norm_nonneg (x 0 - x 0))
    (Finset.le_sup' (f := fun p : Fin (N + 1) × Fin (N + 1) => ‖x p.1 - x p.2‖)
      (Finset.mem_univ (0, 0)))

lemma norm_sub_le_walkDiam {E : Type*} [SeminormedAddCommGroup E] {N : ℕ}
    (x : Fin (N + 1) → E) (j k : Fin (N + 1)) :
    ‖x j - x k‖ ≤ walkDiam x :=
  Finset.le_sup' (f := fun p : Fin (N + 1) × Fin (N + 1) => ‖x p.1 - x p.2‖)
    (Finset.mem_univ (j, k))

lemma walkDiam_le_iff {E : Type*} [SeminormedAddCommGroup E] {N : ℕ}
    (x : Fin (N + 1) → E) (c : ℝ) :
    walkDiam x ≤ c ↔ ∀ j k : Fin (N + 1), ‖x j - x k‖ ≤ c := by
  unfold walkDiam
  simp [Finset.sup'_le_iff]

lemma stepDiam_nonneg {E : Type*} [SeminormedAddCommGroup E] {N : ℕ} (d : Fin N → E) :
    0 ≤ stepDiam d :=
  walkDiam_nonneg (walkPos d)

lemma continuous_walkPos {E : Type*} [SeminormedAddCommGroup E] {N : ℕ} (k : Fin (N + 1)) :
    Continuous (fun d : Fin N → E => walkPos d k) := by
  unfold walkPos
  exact continuous_finsetSum _ (fun i _ => continuous_apply i)

lemma continuous_finset_sup' {α β : Type*} [TopologicalSpace α] [LinearOrder β]
    [TopologicalSpace β] [OrderTopology β] {s : Finset ι} (hs : s.Nonempty)
    (f : ι → α → β) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => s.sup' hs (fun i => f i a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hse : s.Nonempty
    · have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a s)
      have h2 : Continuous (fun x => s.sup' hse (fun i => f i x)) :=
        ih hse (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      convert h1.max h2 using 1
      ext x
      exact Finset.sup'_insert hse (fun i => f i x)
    · rw [Finset.not_nonempty_iff_eq_empty] at hse
      subst hse
      simpa using hf a (Finset.mem_singleton_self a)

lemma continuous_stepMax {E : Type*} [SeminormedAddCommGroup E] {N : ℕ} :
    Continuous (fun d : Fin N → E => stepMax d) := by
  unfold stepMax walkMax
  exact continuous_finset_sup' Finset.univ_nonempty _
    (fun k _ => (continuous_walkPos k).norm)

lemma continuous_stepDiam {E : Type*} [SeminormedAddCommGroup E] {N : ℕ} :
    Continuous (fun d : Fin N → E => stepDiam d) := by
  unfold stepDiam walkDiam
  exact continuous_finset_sup' Finset.univ_nonempty _
    (fun p _ => ((continuous_walkPos p.1).sub (continuous_walkPos p.2)).norm)

lemma pairToE2_apply_zero (p : ℝ × ℝ) : pairToE2 p 0 = p.1 := rfl
lemma pairToE2_apply_one (p : ℝ × ℝ) : pairToE2 p 1 = p.2 := rfl

lemma pairToE2_norm_sq (p : ℝ × ℝ) : ‖pairToE2 p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, pairToE2_apply_zero, pairToE2_apply_one]

lemma pairToE2_norm (p : ℝ × ℝ) : ‖pairToE2 p‖ = Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (pairToE2 p)), pairToE2_norm_sq]

lemma pairToE2_neg (p : ℝ × ℝ) : pairToE2 (-p) = -pairToE2 p := by
  ext i
  fin_cases i <;> simp [pairToE2]

lemma pairToE2_add (p q : ℝ × ℝ) : pairToE2 (p + q) = pairToE2 p + pairToE2 q := by
  ext i
  fin_cases i <;> simp [pairToE2]

lemma pairToE2_zero : pairToE2 (0, 0) = 0 := by
  ext i
  fin_cases i <;> simp [pairToE2]

lemma continuous_pairToE2 : Continuous pairToE2 := by
  have hcomp : pairToE2 = (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘
      (fun p : ℝ × ℝ => ![p.1, p.2]) := rfl
  rw [hcomp]
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    (continuous_pi fun i => by fin_cases i <;> [exact continuous_fst; exact continuous_snd])

lemma measurable_pairToE2 : Measurable pairToE2 :=
  continuous_pairToE2.measurable

/-! ### Section 1: Part 1 — Deterministic Equivalence and Sharpness -/

lemma part1_equiv (E : Type) [SeminormedAddCommGroup E] (N : ℕ) (x : Fin (N + 1) → E)
    (hx0 : x 0 = 0) :
    walkMax x ≤ walkDiam x ∧ walkDiam x ≤ 2 * walkMax x := by
  constructor
  · rw [walkMax_le_iff]
    intro k
    have h := norm_sub_le_walkDiam x k 0
    simpa [hx0] using h
  · rw [walkDiam_le_iff]
    intro j k
    calc ‖x j - x k‖ ≤ ‖x j‖ + ‖x k‖ := norm_sub_le (x j) (x k)
      _ ≤ walkMax x + walkMax x := add_le_add (norm_le_walkMax x j) (norm_le_walkMax x k)
      _ = 2 * walkMax x := by ring

lemma part1_sharp_lower (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (N : ℕ) (hN : 1 ≤ N) :
    ∃ x : Fin (N + 1) → E, x 0 = 0 ∧ walkMax x = 1 ∧ walkDiam x = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  set u : E := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  let x : Fin (N + 1) → E := fun k => if k = 0 then 0 else u
  have hx0 : x 0 = 0 := by simp [x]
  have hmax : walkMax x = 1 := by
    apply le_antisymm
    · rw [walkMax_le_iff]
      intro k
      by_cases hk : k = 0 <;> simp [x, hk, hu]
    · have h1 := norm_le_walkMax x ⟨1, by omega⟩
      have hne : (⟨1, by omega⟩ : Fin (N + 1)) ≠ 0 := by
        intro h; exact absurd (congrArg Fin.val h) (by simp)
      simpa [x, hne, hu] using h1
  have hdiam : walkDiam x = 1 := by
    apply le_antisymm
    · rw [walkDiam_le_iff]
      intro j k
      by_cases hj : j = 0 <;> by_cases hk : k = 0 <;> simp [x, hj, hk, hu]
    · linarith [(part1_equiv E N x hx0).1]
  exact ⟨x, hx0, hmax, hdiam⟩

lemma part1_sharp_upper (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (N : ℕ) (hN : 2 ≤ N) :
    ∃ x : Fin (N + 1) → E, x 0 = 0 ∧ walkMax x = 1 ∧ walkDiam x = 2 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  set u : E := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  let x : Fin (N + 1) → E := fun k => if k.val = 0 then 0 else if k.val = 1 then u else -u
  have hx0 : x 0 = 0 := by simp [x]
  have hmax : walkMax x = 1 := by
    apply le_antisymm
    · rw [walkMax_le_iff]
      intro k
      by_cases h0 : k.val = 0
      · dsimp only [x]; rw [if_pos h0, norm_zero]; norm_num
      · by_cases h1 : k.val = 1
        · dsimp only [x]; rw [if_neg h0, if_pos h1, hu]
        · dsimp only [x]; rw [if_neg h0, if_neg h1, norm_neg, hu]
    · have h1 := norm_le_walkMax x ⟨1, by omega⟩
      simpa [x, hu] using h1
  have hdiam : walkDiam x = 2 := by
    apply le_antisymm
    · linarith [(part1_equiv E N x hx0).2]
    · have h12 := norm_sub_le_walkDiam x ⟨1, by omega⟩ ⟨2, by omega⟩
      have hsub : x ⟨1, by omega⟩ - x ⟨2, by omega⟩ = (2 : ℝ) • u := by
        simp only [x]
        norm_num
        rw [two_smul]
      rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hu, mul_one] at h12
      exact h12
  exact ⟨x, hx0, hmax, hdiam⟩

/-! ### Section 2: Part 2 — Lévy Maximal Inequality and Doob's `L²` Maximal Inequality -/

section LevyAndDoob

variable {d N : ℕ}

private def firstHit (t : ℝ) (m : Fin N) : Set (Fin N → EuclideanSpace ℝ (Fin d)) :=
  {ω | t ≤ ‖walkPos ω m.succ‖ ∧ ∀ j : Fin N, j < m → ‖walkPos ω j.succ‖ < t}

private lemma measurableSet_firstHit (t : ℝ) (m : Fin N) :
    MeasurableSet (firstHit (d := d) t m) := by
  unfold firstHit
  have h1 : MeasurableSet {ω : Fin N → EuclideanSpace ℝ (Fin d) | t ≤ ‖walkPos ω m.succ‖} :=
    measurableSet_le measurable_const (continuous_walkPos m.succ).norm.measurable
  have h2 : MeasurableSet
      {ω : Fin N → EuclideanSpace ℝ (Fin d) | ∀ j : Fin N, j < m → ‖walkPos ω j.succ‖ < t} := by
    have : {ω : Fin N → EuclideanSpace ℝ (Fin d) | ∀ j : Fin N, j < m → ‖walkPos ω j.succ‖ < t} =
        ⋂ j : Fin N, ⋂ (_ : j < m), {ω | ‖walkPos ω j.succ‖ < t} := by
      ext ω; simp
    rw [this]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt (continuous_walkPos j.succ).norm.measurable measurable_const
  exact h1.inter h2

private lemma pairwise_disjoint_firstHit (t : ℝ) :
    Pairwise (fun m₁ m₂ : Fin N => Disjoint (firstHit (d := d) t m₁) (firstHit (d := d) t m₂)) := by
  intro m₁ m₂ hne
  rw [Set.disjoint_left]
  intro ω h1 h2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_lt_of_ge h1.1 (h2.2 m₁ hlt)
  · exact not_lt_of_ge h2.1 (h1.2 m₂ hgt)

private lemma iUnion_firstHit_eq {t : ℝ} (ht : 0 < t) :
    (⋃ m : Fin N, firstHit (d := d) t m) = {ω | t ≤ stepMax ω} := by
  ext ω
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨m, hm⟩
    exact le_trans hm.1 (norm_le_walkMax (walkPos ω) m.succ)
  · intro hmax
    have hex : ∃ k : Fin (N + 1), t ≤ ‖walkPos ω k‖ := by
      by_contra hall
      push Not at hall
      have hle : stepMax ω < t := by
        unfold stepMax walkMax
        exact (Finset.sup'_lt_iff Finset.univ_nonempty).mpr (fun k _ => hall k)
      exact not_lt_of_ge hmax hle
    obtain ⟨k, hk⟩ := hex
    have hk0 : k ≠ 0 := by
      intro h0
      subst h0
      rw [walkPos_zero, norm_zero] at hk
      linarith
    obtain ⟨m₀, rfl⟩ := Fin.exists_succ_eq.mpr hk0
    set S : Finset (Fin N) := Finset.univ.filter (fun m : Fin N => t ≤ ‖walkPos ω m.succ‖)
    have hSne : S.Nonempty := ⟨m₀, by simp [S, hk]⟩
    refine ⟨S.min' hSne, ?_, ?_⟩
    · exact (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
    · intro j hj
      by_contra hge
      push Not at hge
      have hjS : j ∈ S := by simp [S, hge]
      exact not_le_of_gt hj (Finset.min'_le S j hjS)

private def reflectAfter (m : Fin N) (ω : Fin N → EuclideanSpace ℝ (Fin d)) :
    Fin N → EuclideanSpace ℝ (Fin d) :=
  fun i => if i ≤ m then ω i else -ω i

private lemma walkPos_reflectAfter_of_le (m j : Fin N) (hj : j ≤ m)
    (ω : Fin N → EuclideanSpace ℝ (Fin d)) :
    walkPos (reflectAfter m ω) j.succ = walkPos ω j.succ := by
  unfold walkPos reflectAfter
  refine Finset.sum_congr rfl fun i hi => ?_
  have him : i ≤ m := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Nat.lt_succ_iff] at hi
    exact le_trans (Fin.le_def.mpr hi) hj
  simp [him]

private lemma walkPos_add_reflectAfter (m : Fin N) (ω : Fin N → EuclideanSpace ℝ (Fin d)) :
    walkPos ω (Fin.last N) + walkPos (reflectAfter m ω) (Fin.last N) =
      (2 : ℝ) • walkPos ω m.succ := by
  rw [walkPos_last, walkPos_last, ← Finset.sum_add_distrib]
  unfold walkPos reflectAfter
  rw [Finset.smul_sum]
  have hsplit :
      ∑ i : Fin N, (ω i + if i ≤ m then ω i else -ω i) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin N => i ≤ m), (2 : ℝ) • ω i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N => i ≤ m)]
    have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin N => i ≤ m),
        (ω i + if i ≤ m then ω i else -ω i) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin N => i ≤ m), (2 : ℝ) • ω i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have him : i ≤ m := (Finset.mem_filter.mp hi).2
      simp [him, two_smul]
    have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬ i ≤ m),
        (ω i + if i ≤ m then ω i else -ω i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have him : ¬ i ≤ m := (Finset.mem_filter.mp hi).2
      simp [him]
    rw [h1, h2, add_zero]
  rw [hsplit]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.val_succ, Nat.lt_succ_iff]

private lemma measurePreserving_reflectAfter
    (μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))) [∀ i, IsProbabilityMeasure (μ i)]
    (hsym : ∀ i, (μ i).map (fun x => -x) = μ i) (m : Fin N) :
    MeasurePreserving (reflectAfter m) (Measure.pi μ) (Measure.pi μ) := by
  let f : ∀ i : Fin N, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun i => if i ≤ m then id else fun x => -x
  have hmeas : ∀ i, Measurable (f i) := fun i => by
    dsimp [f]; split_ifs
    · exact measurable_id
    · exact measurable_neg
  have hmap : Measure.map (reflectAfter m) (Measure.pi μ) = Measure.pi μ := by
    have hEq : reflectAfter m = fun ω i => f i (ω i) := by
      ext ω i; simp [reflectAfter, f]; split_ifs <;> rfl
    rw [hEq, Measure.pi_map_pi (fun i => (hmeas i).aemeasurable)]
    congr 1
    ext i : 1
    dsimp [f]
    split_ifs
    · exact Measure.map_id
    · exact hsym i
  refine ⟨?_, hmap⟩
  rw [measurable_pi_iff]
  intro i
  have hEq : (fun ω : Fin N → EuclideanSpace ℝ (Fin d) => reflectAfter m ω i) =
      fun ω => f i (ω i) := by
    funext ω; simp [reflectAfter, f]; split_ifs <;> rfl
  rw [hEq]
  exact (hmeas i).comp (measurable_pi_apply i)

lemma levy_maximal (d N : ℕ) (μ : Fin N → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsProbabilityMeasure (μ i)]
    (hsym : ∀ i, (μ i).map (fun x => -x) = μ i) (t : ℝ) (ht : 0 ≤ t) :
    (Measure.pi μ).real {ω | t ≤ stepMax ω} ≤
      2 * (Measure.pi μ).real {ω | t ≤ ‖walkPos ω (Fin.last N)‖} ∧
    (Measure.pi μ).real {ω | 2 * t ≤ stepDiam ω} ≤
      2 * (Measure.pi μ).real {ω | t ≤ ‖walkPos ω (Fin.last N)‖} := by
  set P := Measure.pi μ
  have hmax_bound : P.real {ω | t ≤ stepMax ω} ≤
      2 * P.real {ω | t ≤ ‖walkPos ω (Fin.last N)‖} := by
    rcases eq_or_lt_of_le ht with rfl | htpos
    · have h1 : {ω : Fin N → EuclideanSpace ℝ (Fin d) | 0 ≤ stepMax ω} = Set.univ := by
        ext ω; simp [stepMax_nonneg]
      have h2 : {ω : Fin N → EuclideanSpace ℝ (Fin d) | 0 ≤ ‖walkPos ω (Fin.last N)‖} = Set.univ := by
        ext ω; simp
      rw [h1, h2, probReal_univ]
      norm_num
    · set B : Set (Fin N → EuclideanSpace ℝ (Fin d)) := {ω | t ≤ ‖walkPos ω (Fin.last N)‖}
      have hBmeas : MeasurableSet B :=
        measurableSet_le measurable_const (continuous_walkPos (Fin.last N)).norm.measurable
      have hstep : ∀ m : Fin N, P (firstHit t m) ≤ 2 * P (firstHit t m ∩ B) := by
        intro m
        have hpre : reflectAfter (d := d) m ⁻¹' firstHit (d := d) t m = firstHit (d := d) t m := by
          ext ω
          simp only [Set.mem_preimage, firstHit, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨h1, h2⟩
            rw [walkPos_reflectAfter_of_le m m le_rfl] at h1
            refine ⟨h1, fun j hj => ?_⟩
            have := h2 j hj
            rwa [walkPos_reflectAfter_of_le m j (le_of_lt hj)] at this
          · rintro ⟨h1, h2⟩
            rw [walkPos_reflectAfter_of_le m m le_rfl]
            refine ⟨h1, fun j hj => ?_⟩
            rw [walkPos_reflectAfter_of_le m j (le_of_lt hj)]
            exact h2 j hj
        have hsub : firstHit t m ⊆ (firstHit t m ∩ B) ∪ (reflectAfter m ⁻¹' (firstHit t m ∩ B)) := by
          intro ω hω
          have htri : 2 * t ≤ ‖walkPos ω (Fin.last N)‖ + ‖walkPos (reflectAfter m ω) (Fin.last N)‖ := by
            calc 2 * t ≤ 2 * ‖walkPos ω m.succ‖ := by linarith [hω.1]
              _ = ‖(2 : ℝ) • walkPos ω m.succ‖ := by
                  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
              _ = ‖walkPos ω (Fin.last N) + walkPos (reflectAfter m ω) (Fin.last N)‖ := by
                  rw [walkPos_add_reflectAfter]
              _ ≤ ‖walkPos ω (Fin.last N)‖ + ‖walkPos (reflectAfter m ω) (Fin.last N)‖ :=
                  norm_add_le _ _
          by_cases hωB : ω ∈ B
          · exact Or.inl ⟨hω, hωB⟩
          · refine Or.inr ⟨?_, ?_⟩
            · rw [← Set.mem_preimage, hpre]; exact hω
            · change t ≤ ‖walkPos (reflectAfter m ω) (Fin.last N)‖
              have : ‖walkPos ω (Fin.last N)‖ < t := not_le.mp hωB
              linarith
        have hmp := measurePreserving_reflectAfter μ hsym m
        calc P (firstHit t m)
            ≤ P ((firstHit t m ∩ B) ∪ (reflectAfter m ⁻¹' (firstHit t m ∩ B))) :=
              measure_mono hsub
          _ ≤ P (firstHit t m ∩ B) + P (reflectAfter m ⁻¹' (firstHit t m ∩ B)) :=
              measure_union_le _ _
          _ = P (firstHit t m ∩ B) + P (firstHit t m ∩ B) := by
              rw [hmp.measure_preimage ((measurableSet_firstHit t m).inter hBmeas).nullMeasurableSet]
          _ = 2 * P (firstHit t m ∩ B) := by rw [two_mul]
      have henn : P {ω | t ≤ stepMax ω} ≤ 2 * P B := by
        rw [← iUnion_firstHit_eq htpos,
          measure_iUnion (pairwise_disjoint_firstHit t) (measurableSet_firstHit t)]
        calc ∑' m : Fin N, P (firstHit t m)
            ≤ ∑' m : Fin N, (2 * P (firstHit t m ∩ B)) := ENNReal.tsum_le_tsum hstep
          _ = 2 * ∑' m : Fin N, P (firstHit t m ∩ B) := ENNReal.tsum_mul_left
          _ = 2 * P (⋃ m : Fin N, (firstHit t m ∩ B)) := by
              congr 1
              rw [measure_iUnion]
              · intro i j hij
                exact ((pairwise_disjoint_firstHit t) hij).mono inter_subset_left inter_subset_left
              · intro m; exact (measurableSet_firstHit t m).inter hBmeas
          _ ≤ 2 * P B := by
              gcongr
              exact iUnion_subset (fun _ => inter_subset_right)
      have hfin : 2 * P B ≠ ⊤ :=
        ENNReal.mul_ne_top (by simp) (measure_ne_top P B)
      have hreal := ENNReal.toReal_mono hfin henn
      rw [ENNReal.toReal_mul] at hreal
      simpa [Measure.real] using hreal
  refine ⟨hmax_bound, ?_⟩
  have hsub : {ω : Fin N → EuclideanSpace ℝ (Fin d) | 2 * t ≤ stepDiam ω} ⊆
      {ω | t ≤ stepMax ω} := by
    intro ω hω
    have h2 := (part1_equiv (EuclideanSpace ℝ (Fin d)) N (walkPos ω) (walkPos_zero ω)).2
    change 2 * t ≤ walkDiam (walkPos ω) at hω
    change t ≤ walkMax (walkPos ω)
    linarith
  exact le_trans (measureReal_mono hsub) hmax_bound

lemma integrable_id_of_integrable_norm_sq {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {ν : Measure E} [IsProbabilityMeasure ν]
    (hL2 : Integrable (fun x : E => ‖x‖ ^ 2) ν) :
    Integrable (fun x : E => x) ν := by
  refine ((integrable_const (1 : ℝ)).add hL2).mono' measurable_id.aestronglyMeasurable ?_
  filter_upwards with x
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖x‖ - 1)]

lemma l2_walkPos_identity (d N : ℕ) (μ : Fin N → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsProbabilityMeasure (μ i)]
    (hL2 : ∀ i, Integrable (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ 2) (μ i))
    (hmean : ∀ i, ∫ x, x ∂(μ i) = 0) :
    ∫ ω, ‖walkPos ω (Fin.last N)‖ ^ 2 ∂(Measure.pi μ) =
      ∑ i : Fin N, ∫ x, ‖x‖ ^ 2 ∂(μ i) := by
  set P := Measure.pi μ
  have hL1 : ∀ i, Integrable (fun x : EuclideanSpace ℝ (Fin d) => x) (μ i) :=
    fun i => integrable_id_of_integrable_norm_sq (hL2 i)
  have hmp : ∀ i : Fin N, MeasurePreserving (fun ω : Fin N → EuclideanSpace ℝ (Fin d) => ω i) P (μ i) :=
    fun i => measurePreserving_eval μ i
  have hcoord_int : ∀ (i : Fin N) (c : Fin d),
      Integrable (fun ω : Fin N → EuclideanSpace ℝ (Fin d) => (ω i) c) P := by
    intro i c
    have hcomp : Integrable (fun x : EuclideanSpace ℝ (Fin d) => x c) (μ i) := by
      simpa using (EuclideanSpace.proj (𝕜 := ℝ) c).integrable_comp (hL1 i)
    exact (hmp i).integrable_comp_of_integrable hcomp
  have hcoord_mean : ∀ (i : Fin N) (c : Fin d),
      ∫ ω, (ω i) c ∂P = 0 := by
    intro i c
    have hmap : ∫ ω, (ω i) c ∂P = ∫ x, x c ∂(μ i) := by
      have hm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) => x c)
          (P.map (fun ω : Fin N → EuclideanSpace ℝ (Fin d) => ω i)) :=
        (EuclideanSpace.proj (𝕜 := ℝ) c).continuous.measurable.aestronglyMeasurable
      rw [← (hmp i).map_eq, integral_map (measurable_pi_apply i).aemeasurable hm]
    rw [hmap]
    have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) c).integral_comp_comm (hL1 i)
    change ∫ x, EuclideanSpace.proj (𝕜 := ℝ) c x ∂(μ i) = 0
    rw [hcomp, hmean i, map_zero]
  have hinner_int : ∀ i j : Fin N,
      Integrable (fun ω : Fin N → EuclideanSpace ℝ (Fin d) => @inner ℝ _ _ (ω i) (ω j)) P := by
    intro i j
    have hi2 : Integrable (fun ω : Fin N → EuclideanSpace ℝ (Fin d) => ‖ω i‖ ^ 2) P :=
      (hmp i).integrable_comp_of_integrable (hL2 i)
    have hj2 : Integrable (fun ω : Fin N → EuclideanSpace ℝ (Fin d) => ‖ω j‖ ^ 2) P :=
      (hmp j).integrable_comp_of_integrable (hL2 j)
    refine (hi2.add hj2).mono'
      (((continuous_apply i).inner (continuous_apply j)).measurable.aestronglyMeasurable) ?_
    filter_upwards with ω
    simp only [Pi.add_apply]
    have habs : |@inner ℝ _ _ (ω i) (ω j)| ≤ ‖ω i‖ * ‖ω j‖ := abs_real_inner_le_norm (ω i) (ω j)
    rw [Real.norm_eq_abs]
    nlinarith [sq_nonneg (‖ω i‖ - ‖ω j‖)]
  have hcross : ∀ i j : Fin N, i ≠ j →
      ∫ ω, @inner ℝ _ _ (ω i) (ω j) ∂P = 0 := by
    intro i j hij
    have hinner_eq : (fun ω : Fin N → EuclideanSpace ℝ (Fin d) => @inner ℝ _ _ (ω i) (ω j)) =
        fun ω => ∑ c : Fin d, (ω j) c * (ω i) c := by
      ext ω
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rw [hinner_eq, integral_finsetSum]
    · refine Finset.sum_eq_zero fun c _ => ?_
      have hind_full : iIndepFun (fun k (ω : Fin N → EuclideanSpace ℝ (Fin d)) => ω k) P :=
        iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
      have hind_ij : IndepFun (fun ω => ω j) (fun ω => ω i) P := hind_full.indepFun hij.symm
      have hind_c : IndepFun (fun ω => (ω j) c) (fun ω => (ω i) c) P :=
        hind_ij.comp (EuclideanSpace.proj (𝕜 := ℝ) c).continuous.measurable
          (EuclideanSpace.proj (𝕜 := ℝ) c).continuous.measurable
      rw [hind_c.integral_fun_mul_eq_mul_integral
        (hcoord_int j c).aestronglyMeasurable (hcoord_int i c).aestronglyMeasurable,
        hcoord_mean j c, zero_mul]
    · intro c _
      have hi2 : Integrable (fun ω : Fin N → EuclideanSpace ℝ (Fin d) => ‖ω i‖ ^ 2) P :=
        (hmp i).integrable_comp_of_integrable (hL2 i)
      have hj2 : Integrable (fun ω : Fin N → EuclideanSpace ℝ (Fin d) => ‖ω j‖ ^ 2) P :=
        (hmp j).integrable_comp_of_integrable (hL2 j)
      refine (hj2.add hi2).mono'
        ((((EuclideanSpace.proj (𝕜 := ℝ) c).continuous.comp (continuous_apply j)).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) c).continuous.comp (continuous_apply i))).measurable.aestronglyMeasurable) ?_
      filter_upwards with ω
      simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]
      have h1 : |(ω j) c| ≤ ‖ω j‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (ω j) c
      have h2 : |(ω i) c| ≤ ‖ω i‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (ω i) c
      nlinarith [sq_nonneg (‖ω j‖ - ‖ω i‖), abs_nonneg ((ω j) c), abs_nonneg ((ω i) c)]
  have hexpand : ∀ ω : Fin N → EuclideanSpace ℝ (Fin d),
      ‖walkPos ω (Fin.last N)‖ ^ 2 = ∑ i : Fin N, ∑ j : Fin N, @inner ℝ _ _ (ω i) (ω j) := by
    intro ω
    rw [walkPos_last, ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => inner_sum _ _ _
  simp_rw [hexpand]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hinner_int i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hinner_int i j),
    Finset.sum_eq_single i (fun j _ hji => hcross i j hji.symm) (by simp)]
  simp_rw [real_inner_self_eq_norm_sq]
  rw [← (hmp i).map_eq, integral_map (measurable_pi_apply i).aemeasurable
    (continuous_norm.measurable.pow_const 2).aestronglyMeasurable]

private lemma integrable_stepMax_sq (d N : ℕ) (μ : Fin N → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsProbabilityMeasure (μ i)]
    (hL2 : ∀ i, Integrable (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ 2) (μ i)) :
    Integrable (fun ω => (stepMax ω) ^ 2) (Measure.pi μ) := by
  set P := Measure.pi μ
  have hsum_int : Integrable (fun ω : Fin N → EuclideanSpace ℝ (Fin d) =>
      (N : ℝ) * ∑ i : Fin N, ‖ω i‖ ^ 2) P := by
    refine Integrable.const_mul ?_ (N : ℝ)
    exact integrable_finsetSum _ fun i _ =>
      (measurePreserving_eval μ i).integrable_comp_of_integrable (hL2 i)
  refine hsum_int.mono' (continuous_stepMax.pow 2).measurable.aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hle : stepMax ω ≤ ∑ i : Fin N, ‖ω i‖ := by
    unfold stepMax
    rw [walkMax_le_iff]
    exact fun k => walkPos_le_sum_norm ω k
  calc (stepMax ω) ^ 2 ≤ (∑ i : Fin N, ‖ω i‖) ^ 2 :=
        pow_le_pow_left₀ (stepMax_nonneg ω) hle 2
    _ ≤ (Finset.univ (α := Fin N)).card * ∑ i : Fin N, ‖ω i‖ ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ = (N : ℝ) * ∑ i : Fin N, ‖ω i‖ ^ 2 := by simp

private lemma integrable_stepDiam_sq (d N : ℕ) (μ : Fin N → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsProbabilityMeasure (μ i)]
    (hL2 : ∀ i, Integrable (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ 2) (μ i)) :
    Integrable (fun ω => (stepDiam ω) ^ 2) (Measure.pi μ) := by
  refine ((integrable_stepMax_sq d N μ hL2).const_mul 4).mono'
    (continuous_stepDiam.pow 2).measurable.aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h2 := (part1_equiv (EuclideanSpace ℝ (Fin d)) N (walkPos ω) (walkPos_zero ω)).2
  have hsq : (stepDiam ω) ^ 2 ≤ (2 * stepMax ω) ^ 2 :=
    pow_le_pow_left₀ (stepDiam_nonneg ω) h2 2
  linarith

private lemma integrable_walkPos_last_norm (d N : ℕ)
    (μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))) [∀ i, IsProbabilityMeasure (μ i)]
    (hL2 : ∀ i, Integrable (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ 2) (μ i)) :
    Integrable (fun ω => ‖walkPos ω (Fin.last N)‖) (Measure.pi μ) := by
  refine ((integrable_const (1 : ℝ)).add (integrable_stepMax_sq d N μ hL2)).mono'
    (continuous_walkPos (Fin.last N)).norm.measurable.aestronglyMeasurable ?_
  filter_upwards with ω
  simp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have hle : ‖walkPos ω (Fin.last N)‖ ≤ stepMax ω := norm_le_walkMax (walkPos ω) (Fin.last N)
  nlinarith [sq_nonneg (stepMax ω - 1), norm_nonneg (walkPos ω (Fin.last N))]

private lemma doob_weak_l1 (d N : ℕ) (μ : Fin N → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsProbabilityMeasure (μ i)]
    (hL2 : ∀ i, Integrable (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ 2) (μ i))
    (hmean : ∀ i, ∫ x, x ∂(μ i) = 0) {t : ℝ} (ht : 0 < t) :
    t * (Measure.pi μ).real {ω | t ≤ stepMax ω} ≤
      ∫ ω in {ω | t ≤ stepMax ω}, ‖walkPos ω (Fin.last N)‖ ∂(Measure.pi μ) := by
  set P := Measure.pi μ
  have hL1 : ∀ i, Integrable (fun x : EuclideanSpace ℝ (Fin d) => x) (μ i) :=
    fun i => integrable_id_of_integrable_norm_sq (hL2 i)
  have hXN_int : Integrable (fun ω => ‖walkPos ω (Fin.last N)‖) P :=
    integrable_walkPos_last_norm d N μ hL2
  -- Prove the inequality on each first-hitting atom A m
  have hstep : ∀ m : Fin N,
      t * P.real (firstHit t m) ≤ ∫ ω in firstHit t m, ‖walkPos ω (Fin.last N)‖ ∂P := by
    intro m
    let p : Fin N → Prop := fun i => i ≤ m
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => EuclideanSpace ℝ (Fin d)) p
    set P₁ := Measure.pi (fun i : {i : Fin N // p i} => μ i)
    set P₂ := Measure.pi (fun i : {i : Fin N // ¬ p i} => μ i)
    have hmp : MeasurePreserving e P (P₁.prod P₂) :=
      measurePreserving_piEquivPiSubtypeProd μ p
    -- Define prefix walk sum and prefix hitting event
    let walkPref : ({i : Fin N // p i} → EuclideanSpace ℝ (Fin d)) → Fin (N + 1) →
        EuclideanSpace ℝ (Fin d) :=
      fun ω₁ k => ∑ i ∈ Finset.univ.filter (fun i : {i : Fin N // p i} => i.val.val < k.val), ω₁ i
    let A₁ : Set ({i : Fin N // p i} → EuclideanSpace ℝ (Fin d)) :=
      {ω₁ | t ≤ ‖walkPref ω₁ m.succ‖ ∧ ∀ j : Fin N, j < m → ‖walkPref ω₁ j.succ‖ < t}
    have hpref_eq : ∀ (ω : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin N), j ≤ m →
        walkPos ω j.succ = walkPref (e ω).1 j.succ := by
      intro ω j hj
      unfold walkPos walkPref
      symm
      refine Finset.sum_nbij (fun i : {i : Fin N // p i} => i.val) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi
      · intro a _ b _ h; exact Subtype.ext h
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ,
          Nat.lt_succ_iff] at hi
        have hip : p i := le_trans (Fin.le_def.mpr hi) hj
        refine ⟨⟨i, hip⟩, ?_, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ,
          Nat.lt_succ_iff]
        exact hi
      · intro i _; rfl
    have hsplit_last : ∀ ω : Fin N → EuclideanSpace ℝ (Fin d),
        walkPos ω (Fin.last N) =
          walkPref (e ω).1 m.succ + ∑ i : {i : Fin N // ¬ p i}, (e ω).2 i := by
      intro ω
      rw [walkPos_last, ← Finset.sum_filter_add_sum_filter_not Finset.univ p]
      congr 1
      · have h := hpref_eq ω m le_rfl
        rw [← h]
        unfold walkPos
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, p, Fin.le_def, Fin.val_succ,
          Nat.lt_succ_iff]
      · symm
        refine Finset.sum_nbij (fun i : {i : Fin N // ¬ p i} => i.val) ?_ ?_ ?_ ?_
        · intro i _; simp [i.2]
        · intro a _ b _ h; exact Subtype.ext h
        · intro i hi
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
        · intro i _; rfl
    have hA_pre : firstHit t m = e ⁻¹' (A₁ ×ˢ Set.univ) := by
      ext ω
      simp only [firstHit, A₁, Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩
        rw [hpref_eq ω m le_rfl] at h1
        refine ⟨h1, fun j hj => ?_⟩
        rw [← hpref_eq ω j (le_of_lt hj)]
        exact h2 j hj
      · rintro ⟨h1, h2⟩
        rw [hpref_eq ω m le_rfl]
        refine ⟨h1, fun j hj => ?_⟩
        rw [hpref_eq ω j (le_of_lt hj)]
        exact h2 j hj
    have hA₁_meas : MeasurableSet A₁ := by
      have hpref_cont : ∀ k : Fin (N + 1), Continuous (fun ω₁ => walkPref ω₁ k) := fun k =>
        continuous_finsetSum _ (fun i _ => continuous_apply i)
      have h1 : MeasurableSet {ω₁ | t ≤ ‖walkPref ω₁ m.succ‖} :=
        measurableSet_le measurable_const (hpref_cont m.succ).norm.measurable
      have h2 : MeasurableSet {ω₁ | ∀ j : Fin N, j < m → ‖walkPref ω₁ j.succ‖ < t} := by
        have : {ω₁ | ∀ j : Fin N, j < m → ‖walkPref ω₁ j.succ‖ < t} =
            ⋂ j : Fin N, ⋂ (_ : j < m), {ω₁ | ‖walkPref ω₁ j.succ‖ < t} := by ext ω₁; simp
        rw [this]
        exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
          measurableSet_lt (hpref_cont j.succ).norm.measurable measurable_const
      exact h1.inter h2
    -- Pointwise Jensen on suffix
    have hZ_i : ∀ i : {i : Fin N // ¬ p i},
        Integrable (fun ω₂ : {i : Fin N // ¬ p i} → EuclideanSpace ℝ (Fin d) => ω₂ i) P₂ :=
      fun i =>
        (measurePreserving_eval (fun i : {i : Fin N // ¬ p i} => μ i) i).integrable_comp_of_integrable
          (hL1 i.val)
    have hZ_int : Integrable (fun ω₂ : {i : Fin N // ¬ p i} → EuclideanSpace ℝ (Fin d) =>
        ∑ i : {i : Fin N // ¬ p i}, ω₂ i) P₂ :=
      integrable_finsetSum _ fun i _ => hZ_i i
    have hZ_mean : ∫ ω₂, (∑ i : {i : Fin N // ¬ p i}, ω₂ i) ∂P₂ = 0 := by
      rw [integral_finsetSum Finset.univ fun i _ => hZ_i i]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hmpi := measurePreserving_eval (fun i : {i : Fin N // ¬ p i} => μ i) i
      have hmap : ∫ x, x ∂(P₂.map (Function.eval i)) = ∫ ω₂, ω₂ i ∂P₂ :=
        integral_map (measurable_pi_apply i).aemeasurable
          (measurable_id.aestronglyMeasurable : AEStronglyMeasurable (fun x => x) _)
      rw [hmpi.map_eq] at hmap
      rw [← hmap]
      exact hmean i.val
    have hjensen : ∀ ω₁, ‖walkPref ω₁ m.succ‖ ≤
        ∫ ω₂, ‖walkPref ω₁ m.succ + ∑ i : {i : Fin N // ¬ p i}, ω₂ i‖ ∂P₂ := by
      intro ω₁
      have hmean_shift : ∫ ω₂, (walkPref ω₁ m.succ + ∑ i : {i : Fin N // ¬ p i}, ω₂ i) ∂P₂ =
          walkPref ω₁ m.succ := by
        rw [integral_add (integrable_const _) hZ_int, integral_const, probReal_univ, one_smul,
          hZ_mean, add_zero]
      calc ‖walkPref ω₁ m.succ‖
          = ‖∫ ω₂, (walkPref ω₁ m.succ + ∑ i : {i : Fin N // ¬ p i}, ω₂ i) ∂P₂‖ := by
              rw [hmean_shift]
        _ ≤ ∫ ω₂, ‖walkPref ω₁ m.succ + ∑ i : {i : Fin N // ¬ p i}, ω₂ i‖ ∂P₂ :=
              norm_integral_le_integral_norm _
    -- Transfer integral via e and apply Fubini
    let F : ({i : Fin N // p i} → EuclideanSpace ℝ (Fin d)) ×
        ({i : Fin N // ¬ p i} → EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun q => (A₁ ×ˢ Set.univ).indicator
        (fun q : ({i : Fin N // p i} → EuclideanSpace ℝ (Fin d)) ×
            ({i : Fin N // ¬ p i} → EuclideanSpace ℝ (Fin d)) =>
          ‖walkPref q.1 m.succ + ∑ i : {i : Fin N // ¬ p i}, q.2 i‖) q
    have hF_eq : ∀ ω, (firstHit t m).indicator (fun ω => ‖walkPos ω (Fin.last N)‖) ω = F (e ω) := by
      intro ω
      rw [hA_pre]
      by_cases hω : e ω ∈ A₁ ×ˢ Set.univ
      · simp [F, hω, hsplit_last ω]
      · simp [F, hω]
    have hF_int : Integrable F (P₁.prod P₂) := by
      have h1 : Integrable (fun ω => F (e ω)) P := by
        simp_rw [← hF_eq]
        exact hXN_int.indicator (measurableSet_firstHit t m)
      exact (hmp.integrable_comp_emb e.measurableEmbedding).mp h1
    have hRHS : ∫ ω in firstHit t m, ‖walkPos ω (Fin.last N)‖ ∂P =
        ∫ ω₁ in A₁, (∫ ω₂, ‖walkPref ω₁ m.succ + ∑ i : {i : Fin N // ¬ p i}, ω₂ i‖ ∂P₂) ∂P₁ := by
      rw [← integral_indicator (measurableSet_firstHit t m)]
      simp_rw [hF_eq]
      rw [hmp.integral_comp' (g := F), integral_prod F hF_int, ← integral_indicator hA₁_meas]
      refine integral_congr_ae (Eventually.of_forall fun ω₁ => ?_)
      by_cases h1 : ω₁ ∈ A₁
      · simp [F, h1]
      · simp [F, h1]
    have hLHS : P.real (firstHit t m) = P₁.real A₁ := by
      rw [hA_pre, measureReal_def, hmp.measure_preimage (hA₁_meas.prod MeasurableSet.univ).nullMeasurableSet,
        Measure.prod_prod, measure_univ, mul_one, measureReal_def]
    rw [hLHS, hRHS]
    have hRHS_int : IntegrableOn
        (fun ω₁ => ∫ ω₂, ‖walkPref ω₁ m.succ + ∑ i : {i : Fin N // ¬ p i}, ω₂ i‖ ∂P₂) A₁ P₁ := by
      have h := hF_int.integral_prod_left
      refine h.integrableOn.congr_fun (fun ω₁ h1 => ?_) hA₁_meas
      simp [F, h1]
    calc t * P₁.real A₁
        = ∫ _ in A₁, t ∂P₁ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω₁ in A₁, (∫ ω₂, ‖walkPref ω₁ m.succ + ∑ i : {i : Fin N // ¬ p i}, ω₂ i‖ ∂P₂) ∂P₁ := by
          refine setIntegral_mono_on (integrableOn_const (by simp)) hRHS_int hA₁_meas ?_
          intro ω₁ hω₁
          exact le_trans hω₁.1 (hjensen ω₁)
  -- Sum over all m : Fin N
  rw [← iUnion_firstHit_eq ht]
  have hmeas_sum : P.real (⋃ m : Fin N, firstHit t m) = ∑ m : Fin N, P.real (firstHit t m) := by
    rw [measureReal_def, measure_iUnion (pairwise_disjoint_firstHit t) (measurableSet_firstHit t),
      tsum_fintype, ENNReal.toReal_sum (fun m _ => measure_ne_top P _)]
    rfl
  have hint_sum : ∫ ω in ⋃ m : Fin N, firstHit t m, ‖walkPos ω (Fin.last N)‖ ∂P =
      ∑ m : Fin N, ∫ ω in firstHit t m, ‖walkPos ω (Fin.last N)‖ ∂P := by
    have hbi : (⋃ m : Fin N, firstHit (d := d) t m) =
        ⋃ m ∈ (Finset.univ : Finset (Fin N)), firstHit (d := d) t m := by
      simp
    rw [hbi, integral_biUnion_finset Finset.univ (fun m _ => measurableSet_firstHit t m)
      (fun i _ j _ hij => pairwise_disjoint_firstHit t hij)
      (fun m _ => hXN_int.integrableOn)]
  rw [hmeas_sum, Finset.mul_sum, hint_sum]
  exact Finset.sum_le_sum fun m _ => hstep m

lemma doob_l2_maximal (d N : ℕ) (μ : Fin N → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsProbabilityMeasure (μ i)]
    (hL2 : ∀ i, Integrable (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ 2) (μ i))
    (hmean : ∀ i, ∫ x, x ∂(μ i) = 0) :
    (∫ ω, ‖walkPos ω (Fin.last N)‖ ^ 2 ∂(Measure.pi μ) ≤
      ∫ ω, (stepMax ω) ^ 2 ∂(Measure.pi μ) ∧
     ∫ ω, (stepMax ω) ^ 2 ∂(Measure.pi μ) ≤
      4 * ∫ ω, ‖walkPos ω (Fin.last N)‖ ^ 2 ∂(Measure.pi μ)) ∧
    (∫ ω, ‖walkPos ω (Fin.last N)‖ ^ 2 ∂(Measure.pi μ) ≤
      ∫ ω, (stepDiam ω) ^ 2 ∂(Measure.pi μ) ∧
     ∫ ω, (stepDiam ω) ^ 2 ∂(Measure.pi μ) ≤
      16 * ∫ ω, ‖walkPos ω (Fin.last N)‖ ^ 2 ∂(Measure.pi μ)) := by
  set P := Measure.pi μ
  have hM2_int : Integrable (fun ω => (stepMax ω) ^ 2) P := integrable_stepMax_sq d N μ hL2
  have hD2_int : Integrable (fun ω => (stepDiam ω) ^ 2) P := integrable_stepDiam_sq d N μ hL2
  have hXN2_int : Integrable (fun ω => ‖walkPos ω (Fin.last N)‖ ^ 2) P := by
    refine hM2_int.mono' ((continuous_walkPos (Fin.last N)).norm.pow 2).measurable.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_walkMax (walkPos ω) (Fin.last N)) 2
  have hprod_int : Integrable (fun ω => ‖walkPos ω (Fin.last N)‖ * stepMax ω) P := by
    refine hM2_int.mono'
      (((continuous_walkPos (Fin.last N)).norm.mul continuous_stepMax).measurable.aestronglyMeasurable) ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (stepMax_nonneg ω))]
    have hle : ‖walkPos ω (Fin.last N)‖ ≤ stepMax ω := norm_le_walkMax (walkPos ω) (Fin.last N)
    nlinarith [stepMax_nonneg ω, norm_nonneg (walkPos ω (Fin.last N))]
  -- Step 1: Layercake + Doob weak L¹ + Tonelli gives E[M²] ≤ 2 E[‖X_N‖ M]
  have hlayer : ∫⁻ ω, ENNReal.ofReal ((stepMax ω) ^ 2) ∂P =
      ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t ≤ stepMax ω} * ENNReal.ofReal (2 * t) := by
    have h := lintegral_comp_eq_lintegral_meas_le_mul P
      (f := stepMax) (g := fun t : ℝ => 2 * t)
      (Eventually.of_forall stepMax_nonneg)
      continuous_stepMax.measurable.aemeasurable
      (fun t _ => (continuous_const.mul continuous_id).intervalIntegrable 0 t)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; linarith [ht.out])
    rw [← h]
    congr 1; ext ω; congr 1
    have hftc : ∫ t in (0 : ℝ)..stepMax ω, (2 * t) = (stepMax ω) ^ 2 := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (stepMax ω), HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
        intro t _
        simpa using hasDerivAt_pow 2 t
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.mul continuous_id).intervalIntegrable _ _)]
      ring
    exact hftc.symm
  have htonelli : ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t ≤ stepMax ω} * ENNReal.ofReal (2 * t) ≤
      2 * ∫⁻ ω, ENNReal.ofReal (‖walkPos ω (Fin.last N)‖ * stepMax ω) ∂P := by
    have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
        P {ω | t ≤ stepMax ω} * ENNReal.ofReal (2 * t) ≤
          2 * ∫⁻ ω, Set.indicator {ω | t ≤ stepMax ω}
            (fun ω => ENNReal.ofReal ‖walkPos ω (Fin.last N)‖) ω ∂P := by
      intro t ht
      have hweak := doob_weak_l1 d N μ hL2 hmean ht
      have hmeas_t : MeasurableSet {ω : Fin N → EuclideanSpace ℝ (Fin d) | t ≤ stepMax ω} :=
        measurableSet_le measurable_const continuous_stepMax.measurable
      have hlhs : P {ω | t ≤ stepMax ω} * ENNReal.ofReal (2 * t) =
          2 * ENNReal.ofReal (t * P.real {ω | t ≤ stepMax ω}) := by
        rw [ENNReal.ofReal_mul (le_of_lt ht), measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top P _)]
        have h2 : ENNReal.ofReal (2 * t) = 2 * ENNReal.ofReal t := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
        rw [h2]; ring
      rw [hlhs]
      gcongr
      calc ENNReal.ofReal (t * P.real {ω | t ≤ stepMax ω})
          ≤ ENNReal.ofReal (∫ ω in {ω | t ≤ stepMax ω}, ‖walkPos ω (Fin.last N)‖ ∂P) :=
            ENNReal.ofReal_le_ofReal hweak
        _ = ∫⁻ ω in {ω | t ≤ stepMax ω}, ENNReal.ofReal ‖walkPos ω (Fin.last N)‖ ∂P := by
            rw [ofReal_integral_eq_lintegral_ofReal
              (integrable_walkPos_last_norm d N μ hL2).integrableOn
              (Eventually.of_forall fun ω => norm_nonneg _)]
        _ = ∫⁻ ω, Set.indicator {ω | t ≤ stepMax ω}
              (fun ω => ENNReal.ofReal ‖walkPos ω (Fin.last N)‖) ω ∂P := by
            rw [lintegral_indicator hmeas_t]
    calc ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t ≤ stepMax ω} * ENNReal.ofReal (2 * t)
        ≤ ∫⁻ t in Set.Ioi (0 : ℝ), 2 * ∫⁻ ω, Set.indicator {ω | t ≤ stepMax ω}
            (fun ω => ENNReal.ofReal ‖walkPos ω (Fin.last N)‖) ω ∂P :=
          setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall hpt)
      _ = 2 * ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ ω, Set.indicator {ω | t ≤ stepMax ω}
            (fun ω => ENNReal.ofReal ‖walkPos ω (Fin.last N)‖) ω ∂P :=
          lintegral_const_mul' 2 _ (by simp)
      _ = 2 * ∫⁻ ω, (∫⁻ t in Set.Ioi (0 : ℝ), Set.indicator {ω | t ≤ stepMax ω}
            (fun ω => ENNReal.ofReal ‖walkPos ω (Fin.last N)‖) ω) ∂P := by
          congr 1
          refine lintegral_lintegral_swap ?_
          have hset : MeasurableSet {p : ℝ × (Fin N → EuclideanSpace ℝ (Fin d)) |
              p.1 ≤ stepMax p.2} :=
            measurableSet_le measurable_fst (continuous_stepMax.measurable.comp measurable_snd)
          have hfn : (fun p : ℝ × (Fin N → EuclideanSpace ℝ (Fin d)) =>
              Set.indicator {ω | p.1 ≤ stepMax ω}
                (fun ω => ENNReal.ofReal ‖walkPos ω (Fin.last N)‖) p.2) =
              Set.indicator {p : ℝ × (Fin N → EuclideanSpace ℝ (Fin d)) | p.1 ≤ stepMax p.2}
                (fun p => ENNReal.ofReal ‖walkPos p.2 (Fin.last N)‖) := by
            ext ⟨t, ω⟩
            by_cases h : t ≤ stepMax ω <;> simp [h]
          rw [show (Function.uncurry fun t ω =>
              Set.indicator {ω | t ≤ stepMax ω}
                (fun ω => ENNReal.ofReal ‖walkPos ω (Fin.last N)‖) ω) =
              Set.indicator {p : ℝ × (Fin N → EuclideanSpace ℝ (Fin d)) | p.1 ≤ stepMax p.2}
                (fun p => ENNReal.ofReal ‖walkPos p.2 (Fin.last N)‖) from hfn]
          exact (((continuous_walkPos (Fin.last N)).norm.measurable.comp measurable_snd).ennreal_ofReal.indicator
            hset).aemeasurable
      _ = 2 * ∫⁻ ω, ENNReal.ofReal (‖walkPos ω (Fin.last N)‖ * stepMax ω) ∂P := by
          congr 1
          refine lintegral_congr fun ω => ?_
          have hind : ∀ t : ℝ,
              Set.indicator {ω' | t ≤ stepMax ω'}
                (fun ω' => ENNReal.ofReal ‖walkPos ω' (Fin.last N)‖) ω =
              Set.indicator (Set.Iic (stepMax ω))
                (fun _ => ENNReal.ofReal ‖walkPos ω (Fin.last N)‖) t := by
            intro t; by_cases h : t ≤ stepMax ω <;> simp [h]
          simp_rw [hind, lintegral_indicator measurableSet_Iic, setLIntegral_const,
            Measure.restrict_apply measurableSet_Iic, Set.Iic_inter_Ioi, Real.volume_Ioc,
            sub_zero, ENNReal.ofReal_mul (norm_nonneg _)]
  have hdoob_step : ∫ ω, (stepMax ω) ^ 2 ∂P ≤ 2 * ∫ ω, ‖walkPos ω (Fin.last N)‖ * stepMax ω ∂P := by
    have h1 := hlayer.le.trans htonelli
    rw [← ofReal_integral_eq_lintegral_ofReal hM2_int (Eventually.of_forall fun ω => sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hprod_int
        (Eventually.of_forall fun ω => mul_nonneg (norm_nonneg _) (stepMax_nonneg ω))] at h1
    have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal (∫ ω, ‖walkPos ω (Fin.last N)‖ * stepMax ω ∂P) =
        ENNReal.ofReal (2 * ∫ ω, ‖walkPos ω (Fin.last N)‖ * stepMax ω ∂P) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    rw [h2] at h1
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (by norm_num) (integral_nonneg fun ω => mul_nonneg (norm_nonneg _) (stepMax_nonneg ω)))).mp h1
  have hAMGM : 2 * ∫ ω, ‖walkPos ω (Fin.last N)‖ * stepMax ω ∂P ≤
      (1 / 2) * ∫ ω, (stepMax ω) ^ 2 ∂P + 2 * ∫ ω, ‖walkPos ω (Fin.last N)‖ ^ 2 ∂P := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hM2_int.const_mul _) (hXN2_int.const_mul _)]
    refine integral_mono (hprod_int.const_mul _) ((hM2_int.const_mul _).add (hXN2_int.const_mul _)) ?_
    intro ω
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (stepMax ω - 2 * ‖walkPos ω (Fin.last N)‖)]
  have hM_upper : ∫ ω, (stepMax ω) ^ 2 ∂P ≤ 4 * ∫ ω, ‖walkPos ω (Fin.last N)‖ ^ 2 ∂P := by
    linarith
  have hM_lower : ∫ ω, ‖walkPos ω (Fin.last N)‖ ^ 2 ∂P ≤ ∫ ω, (stepMax ω) ^ 2 ∂P := by
    refine integral_mono hXN2_int hM2_int fun ω =>
      pow_le_pow_left₀ (norm_nonneg _) (norm_le_walkMax (walkPos ω) (Fin.last N)) 2
  have hD_lower : ∫ ω, ‖walkPos ω (Fin.last N)‖ ^ 2 ∂P ≤ ∫ ω, (stepDiam ω) ^ 2 ∂P := by
    refine le_trans hM_lower (integral_mono hM2_int hD2_int fun ω => ?_)
    have h1 := (part1_equiv (EuclideanSpace ℝ (Fin d)) N (walkPos ω) (walkPos_zero ω)).1
    exact pow_le_pow_left₀ (stepMax_nonneg ω) h1 2
  have hD_upper : ∫ ω, (stepDiam ω) ^ 2 ∂P ≤ 16 * ∫ ω, ‖walkPos ω (Fin.last N)‖ ^ 2 ∂P := by
    have h4 : ∫ ω, (stepDiam ω) ^ 2 ∂P ≤ 4 * ∫ ω, (stepMax ω) ^ 2 ∂P := by
      rw [← integral_const_mul]
      refine integral_mono hD2_int (hM2_int.const_mul 4) fun ω => ?_
      have h2 := (part1_equiv (EuclideanSpace ℝ (Fin d)) N (walkPos ω) (walkPos_zero ω)).2
      have hsq : (stepDiam ω) ^ 2 ≤ (2 * stepMax ω) ^ 2 :=
        pow_le_pow_left₀ (stepDiam_nonneg ω) h2 2
      linarith
    linarith
  exact ⟨⟨hM_lower, hM_upper⟩, ⟨hD_lower, hD_upper⟩⟩

end LevyAndDoob

/-! ### Section 3: Part 3 — 2D Isotropic Gaussian Walk -/

section GaussianWalk

instance isProbabilityMeasure_gaussian2D (v : ℝ≥0) : IsProbabilityMeasure (gaussian2D v) := by
  unfold gaussian2D
  exact Measure.isProbabilityMeasure_map measurable_pairToE2.aemeasurable

lemma gaussian2D_symm (v : ℝ≥0) : (gaussian2D v).map (fun x => -x) = gaussian2D v := by
  unfold gaussian2D
  rw [Measure.map_map measurable_neg measurable_pairToE2]
  have hcomp : (fun x => -x) ∘ pairToE2 = pairToE2 ∘ Prod.map Neg.neg Neg.neg := by
    ext p i
    fin_cases i <;> simp [pairToE2]
  rw [hcomp, ← Measure.map_map measurable_pairToE2 (measurable_neg.prodMap measurable_neg)]
  have hprod : ((gaussianReal 0 v).prod (gaussianReal 0 v)).map (Prod.map Neg.neg Neg.neg) =
      (gaussianReal 0 v).prod (gaussianReal 0 v) := by
    rw [← Measure.map_prod_map _ _ measurable_neg measurable_neg,
      gaussianReal_map_neg, neg_zero]
  rw [hprod]

lemma gaussian2D_integrable_norm_sq (v : ℝ≥0) :
    Integrable (fun z : EuclideanSpace ℝ (Fin 2) => ‖z‖ ^ 2) (gaussian2D v) := by
  unfold gaussian2D
  rw [integrable_map_measure
    (continuous_norm.measurable.pow_const 2).aestronglyMeasurable measurable_pairToE2.aemeasurable]
  have hsq : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) := by
    have h2 : MemLp id 2 (gaussianReal 0 v) := memLp_id_gaussianReal 2
    simpa [pow_two] using h2.integrable_sq
  have h1 : Integrable (fun p : ℝ × ℝ => p.1 ^ 2) ((gaussianReal 0 v).prod (gaussianReal 0 v)) :=
    hsq.comp_fst (gaussianReal 0 v)
  have h2 : Integrable (fun p : ℝ × ℝ => p.2 ^ 2) ((gaussianReal 0 v).prod (gaussianReal 0 v)) :=
    hsq.comp_snd (gaussianReal 0 v)
  exact (h1.add h2).congr (Eventually.of_forall fun p => by simp [pairToE2_norm_sq])

lemma gaussian2D_integral_norm_sq (v : ℝ≥0) :
    ∫ z, ‖z‖ ^ 2 ∂(gaussian2D v) = 2 * (v : ℝ) := by
  unfold gaussian2D
  rw [integral_map measurable_pairToE2.aemeasurable
    (continuous_norm.measurable.pow_const 2).aestronglyMeasurable]
  simp_rw [pairToE2_norm_sq]
  have hsq : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) := by
    have h2 : MemLp id 2 (gaussianReal 0 v) := memLp_id_gaussianReal 2
    simpa [pow_two] using h2.integrable_sq
  have h1D : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 v) = (v : ℝ) := by
    have hvar := variance_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral measurable_id.aemeasurable] at hvar
    simpa [integral_id_gaussianReal] using hvar
  rw [integral_add (hsq.comp_fst _) (hsq.comp_snd _),
    integral_prod (fun p : ℝ × ℝ => p.1 ^ 2) (hsq.comp_fst _),
    integral_prod (fun p : ℝ × ℝ => p.2 ^ 2) (hsq.comp_snd _)]
  simp [h1D, two_mul]

lemma gaussian2D_mean_zero (v : ℝ≥0) :
    ∫ z, z ∂(gaussian2D v) = 0 := by
  have hneg : ∫ z, z ∂(gaussian2D v) = -∫ z, z ∂(gaussian2D v) := by
    have hmap : ∫ z, z ∂((gaussian2D v).map (fun x => -x)) = ∫ z, -z ∂(gaussian2D v) :=
      integral_map measurable_neg.aemeasurable
        (measurable_id.aestronglyMeasurable : AEStronglyMeasurable (fun z => z) _)
    rw [gaussian2D_symm v, integral_neg] at hmap
    exact hmap
  have h2 : (2 : ℝ) • ∫ z, z ∂(gaussian2D v) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp hneg
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

lemma gaussian2D_rayleigh_tail (w : ℝ≥0) (hw : 0 < w) (r : ℝ) (hr : 0 ≤ r) :
    (gaussian2D w).real {z | r ≤ ‖z‖} = Real.exp (-(r ^ 2) / (2 * (w : ℝ))) := by
  have hw0 : w ≠ 0 := ne_of_gt hw
  have hw_pos : (0 : ℝ) < (w : ℝ) := hw
  have hset_meas : MeasurableSet {z : EuclideanSpace ℝ (Fin 2) | r ≤ ‖z‖} :=
    measurableSet_le measurable_const continuous_norm.measurable
  -- Express measure as 2D Lebesgue lintegral
  have hmeas_eq : (gaussian2D w) {z | r ≤ ‖z‖} =
      ∫⁻ p : ℝ × ℝ,
        Set.indicator {p : ℝ × ℝ | r ≤ ‖pairToE2 p‖}
          (fun p => gaussianPDF 0 w p.1 * gaussianPDF 0 w p.2) p := by
    unfold gaussian2D
    rw [Measure.map_apply measurable_pairToE2 hset_meas, gaussianReal_of_var_ne_zero 0 hw0,
      Measure.prod_apply (hset_meas.preimage measurable_pairToE2)]
    have hsec : ∀ x : ℝ, MeasurableSet (Prod.mk x ⁻¹' (pairToE2 ⁻¹' {z | r ≤ ‖z‖})) := fun x =>
      (hset_meas.preimage measurable_pairToE2).preimage (measurable_const.prodMk measurable_id)
    have hdens_val : ∀ x : ℝ,
        (volume.withDensity (gaussianPDF 0 w)) (Prod.mk x ⁻¹' (pairToE2 ⁻¹' {z | r ≤ ‖z‖})) =
          ∫⁻ y in Prod.mk x ⁻¹' (pairToE2 ⁻¹' {z | r ≤ ‖z‖}), gaussianPDF 0 w y :=
      fun x => withDensity_apply _ (hsec x)
    have hmeas_sec : Measurable (fun x : ℝ =>
        (volume.withDensity (gaussianPDF 0 w)) (Prod.mk x ⁻¹' (pairToE2 ⁻¹' {z | r ≤ ‖z‖}))) := by
      simp_rw [hdens_val]
      have hrewrite : (fun x : ℝ => ∫⁻ y in Prod.mk x ⁻¹' (pairToE2 ⁻¹' {z | r ≤ ‖z‖}),
          gaussianPDF 0 w y) = fun x : ℝ => ∫⁻ y : ℝ,
          Set.indicator (pairToE2 ⁻¹' {z | r ≤ ‖z‖}) (fun p : ℝ × ℝ => gaussianPDF 0 w p.2) (x, y) := by
        funext x
        rw [← lintegral_indicator (hsec x)]
        refine lintegral_congr fun y => ?_
        by_cases hy : r ≤ ‖pairToE2 (x, y)‖
        · rw [Set.indicator_of_mem (show y ∈ Prod.mk x ⁻¹' (pairToE2 ⁻¹' {z | r ≤ ‖z‖}) from hy),
            Set.indicator_of_mem (show (x, y) ∈ pairToE2 ⁻¹' {z | r ≤ ‖z‖} from hy)]
        · rw [Set.indicator_of_notMem (show y ∉ Prod.mk x ⁻¹' (pairToE2 ⁻¹' {z | r ≤ ‖z‖}) from hy),
            Set.indicator_of_notMem (show (x, y) ∉ pairToE2 ⁻¹' {z | r ≤ ‖z‖} from hy)]
      rw [hrewrite]
      exact Measurable.lintegral_prod_right'
        (((measurable_gaussianPDF 0 w).comp measurable_snd).indicator
          (hset_meas.preimage measurable_pairToE2))
    rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 w) hmeas_sec]
    have hpull : ∀ x : ℝ,
        (gaussianPDF 0 w * fun x =>
          (volume.withDensity (gaussianPDF 0 w)) (Prod.mk x ⁻¹' (pairToE2 ⁻¹' {z | r ≤ ‖z‖}))) x =
        ∫⁻ y : ℝ, Set.indicator {p : ℝ × ℝ | r ≤ ‖pairToE2 p‖}
          (fun p => gaussianPDF 0 w p.1 * gaussianPDF 0 w p.2) (x, y) := by
      intro x
      simp only [Pi.mul_apply, hdens_val x]
      rw [← lintegral_indicator (hsec x),
        ← lintegral_const_mul _ ((measurable_gaussianPDF 0 w).indicator (hsec x))]
      refine lintegral_congr fun y => ?_
      by_cases hy : r ≤ ‖pairToE2 (x, y)‖
      · rw [Set.indicator_of_mem (show y ∈ Prod.mk x ⁻¹' (pairToE2 ⁻¹' {z | r ≤ ‖z‖}) from hy),
          Set.indicator_of_mem (show (x, y) ∈ {p : ℝ × ℝ | r ≤ ‖pairToE2 p‖} from hy)]
      · rw [Set.indicator_of_notMem (show y ∉ Prod.mk x ⁻¹' (pairToE2 ⁻¹' {z | r ≤ ‖z‖}) from hy),
          Set.indicator_of_notMem (show (x, y) ∉ {p : ℝ × ℝ | r ≤ ‖pairToE2 p‖} from hy), mul_zero]
    rw [lintegral_congr hpull, ← lintegral_prod, ← Measure.volume_eq_prod]
    exact (((measurable_gaussianPDF 0 w).comp measurable_fst).mul
      ((measurable_gaussianPDF 0 w).comp measurable_snd)).indicator
      (hset_meas.preimage measurable_pairToE2) |>.aemeasurable
  -- Convert to polar coordinates
  rw [measureReal_def, hmeas_eq, ← lintegral_comp_polarCoord_symm]
  have hpolar_val : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 •
        Set.indicator {q : ℝ × ℝ | r ≤ ‖pairToE2 q‖}
          (fun q => gaussianPDF 0 w q.1 * gaussianPDF 0 w q.2) (polarCoord.symm p) =
      Set.indicator (Set.Ici r)
        (fun ρ => ENNReal.ofReal (ρ * (2 * Real.pi * (w : ℝ))⁻¹ *
          Real.exp (-(ρ ^ 2) / (2 * (w : ℝ))))) p.1 := by
    intro ⟨ρ, θ⟩ hmem
    have hρ : 0 < ρ := hmem.1
    have hnorm : ‖pairToE2 (polarCoord.symm (ρ, θ))‖ = ρ := by
      rw [pairToE2_norm]
      have hsym : polarCoord.symm (ρ, θ) = (ρ * Real.cos θ, ρ * Real.sin θ) := rfl
      rw [hsym]
      have hsq : (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 = ρ ^ 2 := by
        calc (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2
            = ρ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
          _ = ρ ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
          _ = ρ ^ 2 := mul_one _
      rw [hsq, Real.sqrt_sq (le_of_lt hρ)]
    by_cases hρr : r ≤ ρ
    · have hmem' : polarCoord.symm (ρ, θ) ∈ {q : ℝ × ℝ | r ≤ ‖pairToE2 q‖} := by
        change r ≤ ‖pairToE2 (polarCoord.symm (ρ, θ))‖
        rw [hnorm]; exact hρr
      rw [Set.indicator_of_mem hmem', Set.indicator_of_mem (Set.mem_Ici.mpr hρr)]
      simp only [smul_eq_mul, gaussianPDF, gaussianPDFReal, sub_zero]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (le_of_lt hρ)]
      congr 1
      have hsym : polarCoord.symm (ρ, θ) = (ρ * Real.cos θ, ρ * Real.sin θ) := rfl
      rw [hsym]
      have hsqrt : (Real.sqrt (2 * Real.pi * (w : ℝ)))⁻¹ *
          (Real.sqrt (2 * Real.pi * (w : ℝ)))⁻¹ = (2 * Real.pi * (w : ℝ))⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
      have hexp : Real.exp (-(ρ * Real.cos θ) ^ 2 / (2 * (w : ℝ))) *
          Real.exp (-(ρ * Real.sin θ) ^ 2 / (2 * (w : ℝ))) =
          Real.exp (-(ρ ^ 2) / (2 * (w : ℝ))) := by
        rw [← Real.exp_add]
        congr 1
        have hcs := Real.cos_sq_add_sin_sq θ
        have hnum : -(ρ * Real.cos θ) ^ 2 + -(ρ * Real.sin θ) ^ 2 = -(ρ ^ 2) := by
          calc -(ρ * Real.cos θ) ^ 2 + -(ρ * Real.sin θ) ^ 2
              = -(ρ ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
            _ = -(ρ ^ 2) := by rw [hcs, mul_one]
        rw [← add_div, hnum]
      calc ρ * (((Real.sqrt (2 * Real.pi * (w : ℝ)))⁻¹ *
              Real.exp (-(ρ * Real.cos θ) ^ 2 / (2 * (w : ℝ)))) *
            ((Real.sqrt (2 * Real.pi * (w : ℝ)))⁻¹ *
              Real.exp (-(ρ * Real.sin θ) ^ 2 / (2 * (w : ℝ)))))
          = ρ * (((Real.sqrt (2 * Real.pi * (w : ℝ)))⁻¹ *
              (Real.sqrt (2 * Real.pi * (w : ℝ)))⁻¹) *
            (Real.exp (-(ρ * Real.cos θ) ^ 2 / (2 * (w : ℝ))) *
              Real.exp (-(ρ * Real.sin θ) ^ 2 / (2 * (w : ℝ))))) := by ring
        _ = ρ * ((2 * Real.pi * (w : ℝ))⁻¹ * Real.exp (-(ρ ^ 2) / (2 * (w : ℝ)))) := by
            rw [hsqrt, hexp]
        _ = ρ * (2 * Real.pi * (w : ℝ))⁻¹ * Real.exp (-(ρ ^ 2) / (2 * (w : ℝ))) := by ring
    · have hmem' : polarCoord.symm (ρ, θ) ∉ {q : ℝ × ℝ | r ≤ ‖pairToE2 q‖} := by
        change ¬ r ≤ ‖pairToE2 (polarCoord.symm (ρ, θ))‖
        rw [hnorm]; exact hρr
      rw [Set.indicator_of_notMem hmem', Set.indicator_of_notMem (show ρ ∉ Set.Ici r from hρr),
        smul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hpolar_val]
  -- Evaluate the product lintegral on Ioi 0 ×ˢ Ioo (-π) π
  have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
  rw [htarget, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
  swap
  · refine Measurable.aemeasurable ?_
    exact (Measurable.ennreal_ofReal
      (((measurable_id.mul measurable_const).mul
        (((measurable_id.pow_const 2).neg.div_const _).exp)))).indicator measurableSet_Ici
      |>.comp measurable_fst
  simp_rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
  have h2pi : Real.pi - -Real.pi = 2 * Real.pi := by ring
  have hm_rad : Measurable (fun x : ℝ => (Set.Ici r).indicator
      (fun ρ => ENNReal.ofReal (ρ * (2 * Real.pi * (w : ℝ))⁻¹ *
        Real.exp (-(ρ ^ 2) / (2 * (w : ℝ))))) x) :=
    (Measurable.ennreal_ofReal
      (((measurable_id.mul measurable_const).mul
        (((measurable_id.pow_const 2).neg.div_const _).exp)))).indicator measurableSet_Ici
  rw [h2pi, lintegral_mul_const _ hm_rad]
  rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
  have hinter : (Set.Ici r ∩ Set.Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] Set.Ioi r := by
    have hsub : Set.Ioi r ⊆ Set.Ici r ∩ Set.Ioi (0 : ℝ) := fun x hx =>
      ⟨le_of_lt (Set.mem_Ioi.mp hx), lt_of_le_of_lt hr (Set.mem_Ioi.mp hx)⟩
    have hdiff : (Set.Ici r ∩ Set.Ioi (0 : ℝ)) \ Set.Ioi r ⊆ {r} := by
      intro x ⟨⟨hx1, _⟩, hx2⟩
      exact le_antisymm (not_lt.mp hx2) hx1
    exact MeasureTheory.ae_eq_set.mpr ⟨measure_mono_null hdiff (by simp),
      by simp [Set.sdiff_eq_empty.mpr hsub]⟩
  rw [setLIntegral_congr hinter]
  -- Evaluate the 1D improper integral using FTC on (r, ∞)
  let F : ℝ → ℝ := fun ρ => -Real.exp (-(ρ ^ 2) / (2 * (w : ℝ)))
  let F' : ℝ → ℝ := fun ρ => (ρ / (w : ℝ)) * Real.exp (-(ρ ^ 2) / (2 * (w : ℝ)))
  have hderiv : ∀ ρ ∈ Set.Ici r, HasDerivAt F (F' ρ) ρ := by
    intro ρ _
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2) / (2 * (w : ℝ))) (-(ρ / (w : ℝ))) ρ := by
      have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * ρ) ρ := by simpa using hasDerivAt_pow 2 ρ
      have hneg : HasDerivAt (fun x : ℝ => -(x ^ 2) / (2 * (w : ℝ)))
          (-(2 * ρ) / (2 * (w : ℝ))) ρ := hp.neg.div_const (2 * (w : ℝ))
      convert hneg using 1
      field_simp
    have h2 : HasDerivAt F (-(Real.exp (-(ρ ^ 2) / (2 * (w : ℝ))) * -(ρ / (w : ℝ)))) ρ :=
      (h1.exp).neg
    convert h2 using 1
    dsimp [F']; ring
  have hnonneg : ∀ ρ ∈ Set.Ioi r, 0 ≤ F' ρ := fun ρ hρ => by
    dsimp [F']
    have hρ0 : 0 ≤ ρ := le_trans hr (le_of_lt hρ)
    positivity
  have htend : Tendsto F atTop (𝓝 0) := by
    have hquad : Tendsto (fun ρ : ℝ => -(ρ ^ 2) / (2 * (w : ℝ))) atTop atBot := by
      have hsq : Tendsto (fun ρ : ℝ => ρ ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      have hdiv : Tendsto (fun ρ : ℝ => ρ ^ 2 / (2 * (w : ℝ))) atTop atTop :=
        hsq.atTop_div_const (by positivity)
      have hcomp : (fun ρ : ℝ => -(ρ ^ 2) / (2 * (w : ℝ))) =
          (fun y : ℝ => -y) ∘ (fun ρ : ℝ => ρ ^ 2 / (2 * (w : ℝ))) := by
        funext ρ; simp [neg_div]
      rw [hcomp]
      exact tendsto_neg_atTop_atBot.comp hdiv
    have hexp0 : Tendsto (fun ρ : ℝ => Real.exp (-(ρ ^ 2) / (2 * (w : ℝ)))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hquad
    simpa [F] using hexp0.neg
  have hint_F' : IntegrableOn F' (Set.Ioi r) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend
  have hval_F' : ∫ ρ in Set.Ioi r, F' ρ = Real.exp (-(r ^ 2) / (2 * (w : ℝ))) := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend]
    simp [F]
  -- Pull the 2π factor inside the lintegral
  have hmul_in :
      (∫⁻ ρ in Set.Ioi r, ENNReal.ofReal (ρ * (2 * Real.pi * (w : ℝ))⁻¹ *
          Real.exp (-(ρ ^ 2) / (2 * (w : ℝ))))) * ENNReal.ofReal (2 * Real.pi) =
      ∫⁻ ρ in Set.Ioi r, ENNReal.ofReal (F' ρ) := by
    have hm_g : Measurable (fun ρ : ℝ => ENNReal.ofReal (ρ * (2 * Real.pi * (w : ℝ))⁻¹ *
        Real.exp (-(ρ ^ 2) / (2 * (w : ℝ))))) :=
      Measurable.ennreal_ofReal
        (((measurable_id.mul measurable_const).mul
          (((measurable_id.pow_const 2).neg.div_const _).exp)))
    rw [← lintegral_mul_const _ hm_g]
    refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
    have hρ0 : 0 ≤ ρ := le_trans hr (le_of_lt hρ)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [F']
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  rw [hmul_in, ← ofReal_integral_eq_lintegral_ofReal hint_F'
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ; exact hnonneg ρ hρ),
    hval_F', ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _))]

lemma gaussian2D_rayleigh_mean (w : ℝ≥0) (hw : 0 < w) :
    ∫ z, ‖z‖ ∂(gaussian2D w) = Real.sqrt (Real.pi / 2 * (w : ℝ)) := by
  have hw_pos : (0 : ℝ) < (w : ℝ) := hw
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin 2) => ‖z‖) (gaussian2D w) :=
    (integrable_id_of_integrable_norm_sq (gaussian2D_integrable_norm_sq w)).norm
  rw [hint.integral_eq_integral_meas_le (Eventually.of_forall fun z => norm_nonneg z)]
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), (gaussian2D w).real {z | t ≤ ‖z‖} =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(1 / (2 * (w : ℝ))) * t ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [gaussian2D_rayleigh_tail w hw t (le_of_lt ht)]
    congr 1; ring
  rw [hcongr]
  -- Half of full real Gaussian integral
  set b : ℝ := 1 / (2 * (w : ℝ))
  have hb : 0 < b := by positivity
  have hfull : ∫ t : ℝ, Real.exp (-b * t ^ 2) = Real.sqrt (Real.pi / b) := integral_gaussian b
  have hsplit : ∫ t : ℝ, Real.exp (-b * t ^ 2) =
      (∫ t in Set.Iic (0 : ℝ), Real.exp (-b * t ^ 2)) +
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-b * t ^ 2)) := by
    have hint_g : Integrable (fun t : ℝ => Real.exp (-b * t ^ 2)) volume := integrable_exp_neg_mul_sq hb
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint_g.integrableOn hint_g.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
  have heven : ∫ t in Set.Iic (0 : ℝ), Real.exp (-b * t ^ 2) =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-b * t ^ 2) := by
    have h1 : ∫ t in Set.Iio (0 : ℝ), Real.exp (-b * t ^ 2) =
        ∫ t in Set.Iic (0 : ℝ), Real.exp (-b * t ^ 2) :=
      setIntegral_congr_set Iio_ae_eq_Iic
    rw [← h1]
    have h2 : ∫ t in Set.Iio (0 : ℝ), Real.exp (-b * t ^ 2) =
        ∫ t in Neg.neg ⁻¹' Set.Iio (0 : ℝ), Real.exp (-b * (-t) ^ 2) := by
      have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      rw [← hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding]
    rw [h2]
    have hpre : (Neg.neg ⁻¹' Set.Iio (0 : ℝ)) = Set.Ioi (0 : ℝ) := by
      ext t; simp
    rw [hpre]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring_nf
  have hhalf : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-b * t ^ 2) = Real.sqrt (Real.pi / b) / 2 := by
    linarith
  rw [hhalf]
  have hsimp : Real.sqrt (Real.pi / b) / 2 = Real.sqrt (Real.pi / 2 * (w : ℝ)) := by
    have h1 : Real.pi / b = 4 * (Real.pi / 2 * (w : ℝ)) := by
      dsimp [b]; field_simp; ring
    rw [h1, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  exact hsimp

lemma gaussian2D_add (v₁ v₂ : ℝ≥0) :
    ((gaussian2D v₁).prod (gaussian2D v₂)).map (fun p => p.1 + p.2) = gaussian2D (v₁ + v₂) := by
  unfold gaussian2D
  have hadd_m : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => p.1 + p.2) :=
    (continuous_fst.add continuous_snd).measurable
  have haddR_m : Measurable (fun q : ℝ × ℝ => q.1 + q.2) :=
    (continuous_fst.add continuous_snd).measurable
  rw [Measure.map_prod_map _ _ measurable_pairToE2 measurable_pairToE2,
    Measure.map_map hadd_m (measurable_pairToE2.prodMap measurable_pairToE2)]
  -- Rearrange ((x₁, y₁), (x₂, y₂)) ↦ ((x₁, x₂), (y₁, y₂)) ↦ (x₁ + x₂, y₁ + y₂) ↦ pairToE2
  let swap : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) :=
    fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2))
  have hswap_meas : Measurable swap :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  have hcomp : (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => p.1 + p.2) ∘
      Prod.map pairToE2 pairToE2 =
      pairToE2 ∘ (Prod.map (fun q : ℝ × ℝ => q.1 + q.2) (fun q : ℝ × ℝ => q.1 + q.2)) ∘ swap := by
    ext ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ i
    fin_cases i <;> simp [pairToE2, swap]
  rw [hcomp,
    ← Measure.map_map measurable_pairToE2 ((haddR_m.prodMap haddR_m).comp hswap_meas),
    ← Measure.map_map (haddR_m.prodMap haddR_m) hswap_meas]
  have hswap_map : (((gaussianReal 0 v₁).prod (gaussianReal 0 v₁)).prod
      ((gaussianReal 0 v₂).prod (gaussianReal 0 v₂))).map swap =
      ((gaussianReal 0 v₁).prod (gaussianReal 0 v₂)).prod
        ((gaussianReal 0 v₁).prod (gaussianReal 0 v₂)) := by
    symm
    refine Measure.prod_eq fun s t hs ht => ?_
    set μ₁ := gaussianReal 0 v₁
    set μ₂ := gaussianReal 0 v₂
    rw [Measure.map_apply hswap_meas (hs.prod ht)]
    have hpre_meas : MeasurableSet (swap ⁻¹' (s ×ˢ t)) := (hs.prod ht).preimage hswap_meas
    rw [← lintegral_indicator_one hpre_meas]
    have hind_eq : ∀ q : (ℝ × ℝ) × (ℝ × ℝ),
        (swap ⁻¹' (s ×ˢ t)).indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞) q =
          s.indicator 1 (q.1.1, q.2.1) * t.indicator 1 (q.1.2, q.2.2) := by
      intro ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩
      by_cases h1 : (x₁, x₂) ∈ s <;> by_cases h2 : (y₁, y₂) ∈ t <;> simp [swap, h1, h2]
    simp_rw [hind_eq]
    have hm_all : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
        s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (q.1.1, q.2.1) *
        t.indicator (1 : ℝ × ℝ → ℝ≥0∞) (q.1.2, q.2.2)) :=
      ((measurable_const.indicator hs).comp
          ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).mul
        ((measurable_const.indicator ht).comp
          ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
    rw [lintegral_prod _ hm_all.aemeasurable]
    have hinner : ∀ p₁ : ℝ × ℝ,
        ∫⁻ p₂ : ℝ × ℝ, s.indicator 1 (p₁.1, p₂.1) * t.indicator 1 (p₁.2, p₂.2) ∂(μ₂.prod μ₂) =
        (∫⁻ x₂, s.indicator 1 (p₁.1, x₂) ∂μ₂) * (∫⁻ y₂, t.indicator 1 (p₁.2, y₂) ∂μ₂) := by
      intro ⟨x₁, y₁⟩
      have hm_in : Measurable (fun p₂ : ℝ × ℝ =>
          s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x₁, p₂.1) *
          t.indicator (1 : ℝ × ℝ → ℝ≥0∞) (y₁, p₂.2)) :=
        ((measurable_const.indicator hs).comp (measurable_const.prodMk measurable_fst)).mul
          ((measurable_const.indicator ht).comp (measurable_const.prodMk measurable_snd))
      rw [lintegral_prod _ hm_in.aemeasurable]
      have hm_t : Measurable (fun y₂ : ℝ => t.indicator (1 : ℝ × ℝ → ℝ≥0∞) (y₁, y₂)) :=
        (measurable_const.indicator ht).comp (measurable_const.prodMk measurable_id)
      have hm_s : Measurable (fun x₂ : ℝ => s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x₁, x₂)) :=
        (measurable_const.indicator hs).comp (measurable_const.prodMk measurable_id)
      simp_rw [lintegral_const_mul _ hm_t]
      rw [lintegral_mul_const _ hm_s]
    simp_rw [hinner]
    have hms : Measurable (fun x₁ : ℝ => ∫⁻ x₂, s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x₁, x₂) ∂μ₂) :=
      Measurable.lintegral_prod_right' ((measurable_const.indicator hs))
    have hmt : Measurable (fun y₁ : ℝ => ∫⁻ y₂, t.indicator (1 : ℝ × ℝ → ℝ≥0∞) (y₁, y₂) ∂μ₂) :=
      Measurable.lintegral_prod_right' ((measurable_const.indicator ht))
    have hm_outer : Measurable (fun p₁ : ℝ × ℝ =>
        (∫⁻ x₂, s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (p₁.1, x₂) ∂μ₂) *
        (∫⁻ y₂, t.indicator (1 : ℝ × ℝ → ℝ≥0∞) (p₁.2, y₂) ∂μ₂)) :=
      (hms.comp measurable_fst).mul (hmt.comp measurable_snd)
    rw [lintegral_prod _ hm_outer.aemeasurable]
    simp_rw [lintegral_const_mul _ hmt]
    rw [lintegral_mul_const _ hms]
    have h1s : ∫⁻ a, ∫⁻ x₂, s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (a, x₂) ∂μ₂ ∂μ₁ = (μ₁.prod μ₂) s := by
      rw [← lintegral_prod (s.indicator (1 : ℝ × ℝ → ℝ≥0∞))
        (measurable_const.indicator hs).aemeasurable, lintegral_indicator_one hs]
    have h1t : ∫⁻ a, ∫⁻ y₂, t.indicator (1 : ℝ × ℝ → ℝ≥0∞) (a, y₂) ∂μ₂ ∂μ₁ = (μ₁.prod μ₂) t := by
      rw [← lintegral_prod (t.indicator (1 : ℝ × ℝ → ℝ≥0∞))
        (measurable_const.indicator ht).aemeasurable, lintegral_indicator_one ht]
    rw [h1s, h1t]
  rw [hswap_map, ← Measure.map_prod_map _ _ haddR_m haddR_m]
  have hconv : ((gaussianReal 0 v₁).prod (gaussianReal 0 v₂)).map (fun q : ℝ × ℝ => q.1 + q.2) =
      gaussianReal 0 (v₁ + v₂) := by
    have h := gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := v₁) (v₂ := v₂)
    simpa [Measure.conv, add_zero] using h
  rw [hconv]

lemma gaussian2D_walk_law (N : ℕ) (v : ℝ≥0) :
    (Measure.pi (fun _ : Fin N => gaussian2D v)).map (fun ω => walkPos ω (Fin.last N)) =
      gaussian2D (N • v) := by
  induction N with
  | zero =>
    have hconst : (fun ω : Fin 0 → EuclideanSpace ℝ (Fin 2) => walkPos ω (Fin.last 0)) =
        fun _ => (0 : EuclideanSpace ℝ (Fin 2)) := by
      funext ω; exact walkPos_zero ω
    rw [hconst, Measure.map_const, measure_univ, one_smul]
    unfold gaussian2D
    rw [zero_smul, gaussianReal_zero_var, Measure.dirac_prod_dirac,
      Measure.map_dirac' measurable_pairToE2, pairToE2_zero]
  | succ N ih =>
    set P := Measure.pi (fun _ : Fin (N + 1) => gaussian2D v)
    set PN := Measure.pi (fun _ : Fin N => gaussian2D v)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => EuclideanSpace ℝ (Fin 2)) 0
    have hmp : MeasurePreserving e P ((gaussian2D v).prod PN) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) => gaussian2D v) 0
    have hadd_m : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => p.1 + p.2) :=
      (continuous_fst.add continuous_snd).measurable
    have hsplit : (fun ω : Fin (N + 1) → EuclideanSpace ℝ (Fin 2) => walkPos ω (Fin.last (N + 1))) =
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => p.1 + p.2) ∘
          Prod.map id (fun ω' : Fin N → EuclideanSpace ℝ (Fin 2) => walkPos ω' (Fin.last N)) ∘ e := by
      funext ω
      simp only [Function.comp_apply, walkPos_last, Fin.sum_univ_succ]
      rfl
    rw [hsplit,
      ← Measure.map_map hadd_m
        ((measurable_id.prodMap (continuous_walkPos (Fin.last N)).measurable).comp e.measurable),
      ← Measure.map_map (measurable_id.prodMap (continuous_walkPos (Fin.last N)).measurable) e.measurable,
      hmp.map_eq,
      ← Measure.map_prod_map _ _ measurable_id (continuous_walkPos (Fin.last N)).measurable,
      Measure.map_id, ih, gaussian2D_add, succ_nsmul']

lemma part3_gaussian_walk (N : ℕ) (σ : ℝ) (hσ : 0 < σ) :
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    let P : Measure (Fin N → EuclideanSpace ℝ (Fin 2)) :=
      Measure.pi (fun _ : Fin N => gaussian2D v)
    (P.map (fun ω => walkPos ω (Fin.last N)) = gaussian2D (N • v)) ∧
    (∫ ω, ‖walkPos ω (Fin.last N)‖ ^ 2 ∂P = 2 * (N : ℝ) * σ ^ 2) ∧
    (1 ≤ N →
      (∀ r : ℝ, 0 ≤ r →
        P.real {ω | r ≤ stepDiam ω} ≤
          2 * Real.exp (-(r ^ 2) / (8 * (N : ℝ) * σ ^ 2))) ∧
      (Real.sqrt (Real.pi / 2 * (N : ℝ)) * σ ≤ ∫ ω, stepDiam ω ∂P ∧
       ∫ ω, stepDiam ω ∂P ≤ 2 * Real.sqrt (2 * Real.pi * (N : ℝ)) * σ) ∧
      (2 * (N : ℝ) * σ ^ 2 ≤ ∫ ω, (stepDiam ω) ^ 2 ∂P ∧
       ∫ ω, (stepDiam ω) ^ 2 ∂P ≤ 32 * (N : ℝ) * σ ^ 2)) := by
  intro v P
  have hlaw : P.map (fun ω => walkPos ω (Fin.last N)) = gaussian2D (N • v) :=
    gaussian2D_walk_law N v
  have hL2 : ∫ ω, ‖walkPos ω (Fin.last N)‖ ^ 2 ∂P = 2 * (N : ℝ) * σ ^ 2 := by
    rw [l2_walkPos_identity 2 N (fun _ => gaussian2D v)
      (fun _ => gaussian2D_integrable_norm_sq v) (fun _ => gaussian2D_mean_zero v)]
    simp only [gaussian2D_integral_norm_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    change (N : ℝ) * (2 * σ ^ 2) = 2 * (N : ℝ) * σ ^ 2
    ring
  refine ⟨hlaw, hL2, fun hN => ?_⟩
  have hv_pos : (0 : ℝ≥0) < v := by
    change (0 : ℝ) < σ ^ 2
    positivity
  have hNv_coe : ((N • v : ℝ≥0) : ℝ) = (N : ℝ) * σ ^ 2 := by
    rw [NNReal.coe_nsmul, nsmul_eq_mul]
    rfl
  have hNv_pos : (0 : ℝ≥0) < N • v := by
    change (0 : ℝ) < ((N • v : ℝ≥0) : ℝ)
    rw [hNv_coe]
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    positivity
  -- Exact tail of ‖X_N‖
  have hXN_tail : ∀ t : ℝ, 0 ≤ t →
      P.real {ω | t ≤ ‖walkPos ω (Fin.last N)‖} = Real.exp (-(t ^ 2) / (2 * (N : ℝ) * σ ^ 2)) := by
    intro t ht
    have hmeas_t : MeasurableSet {z : EuclideanSpace ℝ (Fin 2) | t ≤ ‖z‖} :=
      measurableSet_le measurable_const continuous_norm.measurable
    have h1 : P.real {ω | t ≤ ‖walkPos ω (Fin.last N)‖} =
        (gaussian2D (N • v)).real {z | t ≤ ‖z‖} := by
      rw [← hlaw, measureReal_def, measureReal_def,
        Measure.map_apply (continuous_walkPos (Fin.last N)).measurable hmeas_t]
      rfl
    rw [h1, gaussian2D_rayleigh_tail (N • v) hNv_pos t ht, hNv_coe, mul_assoc]
  -- Tail bound on stepDiam
  have htail : ∀ r : ℝ, 0 ≤ r →
      P.real {ω | r ≤ stepDiam ω} ≤ 2 * Real.exp (-(r ^ 2) / (8 * (N : ℝ) * σ ^ 2)) := by
    intro r hr
    have hlevy := (levy_maximal 2 N (fun _ => gaussian2D v) (fun _ => gaussian2D_symm v)
      (r / 2) (by linarith)).2
    rw [show 2 * (r / 2) = r by ring] at hlevy
    rw [hXN_tail (r / 2) (by linarith)] at hlevy
    refine le_trans hlevy (le_of_eq ?_)
    congr 2
    ring
  -- Exact first moment of ‖X_N‖
  have hXN_mean : ∫ ω, ‖walkPos ω (Fin.last N)‖ ∂P = Real.sqrt (Real.pi / 2 * (N : ℝ)) * σ := by
    have h1 : ∫ ω, ‖walkPos ω (Fin.last N)‖ ∂P = ∫ z, ‖z‖ ∂(gaussian2D (N • v)) := by
      rw [← hlaw, integral_map (continuous_walkPos (Fin.last N)).measurable.aemeasurable
        continuous_norm.measurable.aestronglyMeasurable]
    rw [h1, gaussian2D_rayleigh_mean (N • v) hNv_pos, hNv_coe, ← mul_assoc,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (le_of_lt hσ)]
  -- Integrability of stepMax and stepDiam
  have hM_int : Integrable (fun ω => stepMax ω) P := by
    refine ((integrable_const (1 : ℝ)).add
      (integrable_stepMax_sq 2 N (fun _ => gaussian2D v)
        (fun _ => gaussian2D_integrable_norm_sq v))).mono'
      continuous_stepMax.measurable.aestronglyMeasurable ?_
    filter_upwards with ω
    simp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (stepMax_nonneg ω)]
    nlinarith [sq_nonneg (stepMax ω - 1), stepMax_nonneg ω]
  have hD_int : Integrable (fun ω => stepDiam ω) P := by
    refine (hM_int.const_mul 2).mono' continuous_stepDiam.measurable.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (stepDiam_nonneg ω)]
    exact (part1_equiv (EuclideanSpace ℝ (Fin 2)) N (walkPos ω) (walkPos_zero ω)).2
  have hXN_int : Integrable (fun ω => ‖walkPos ω (Fin.last N)‖) P :=
    integrable_walkPos_last_norm 2 N (fun _ => gaussian2D v)
      (fun _ => gaussian2D_integrable_norm_sq v)
  -- First moment bounds
  have hL1_lower : Real.sqrt (Real.pi / 2 * (N : ℝ)) * σ ≤ ∫ ω, stepDiam ω ∂P := by
    rw [← hXN_mean]
    refine integral_mono hXN_int hD_int fun ω =>
      le_trans (norm_le_walkMax (walkPos ω) (Fin.last N))
        (part1_equiv (EuclideanSpace ℝ (Fin 2)) N (walkPos ω) (walkPos_zero ω)).1
  have hL1_upper : ∫ ω, stepDiam ω ∂P ≤ 2 * Real.sqrt (2 * Real.pi * (N : ℝ)) * σ := by
    have hD_le_2M : ∫ ω, stepDiam ω ∂P ≤ 2 * ∫ ω, stepMax ω ∂P := by
      rw [← integral_const_mul]
      exact integral_mono hD_int (hM_int.const_mul 2) fun ω =>
        (part1_equiv (EuclideanSpace ℝ (Fin 2)) N (walkPos ω) (walkPos_zero ω)).2
    have hM_le_2X : ∫ ω, stepMax ω ∂P ≤ 2 * ∫ ω, ‖walkPos ω (Fin.last N)‖ ∂P := by
      rw [hM_int.integral_eq_integral_meas_le (Eventually.of_forall stepMax_nonneg),
        hXN_int.integral_eq_integral_meas_le (Eventually.of_forall fun ω => norm_nonneg _),
        ← integral_const_mul]
      have htail_int : IntegrableOn (fun t : ℝ => P.real {ω | t ≤ ‖walkPos ω (Fin.last N)‖})
          (Set.Ioi 0) volume := by
        have h := integrable_exp_neg_mul_sq (b := 1 / (2 * (N : ℝ) * σ ^ 2)) (by positivity)
        refine h.integrableOn.congr_fun (fun t ht => ?_) measurableSet_Ioi
        rw [hXN_tail t (le_of_lt ht)]
        ring_nf
      have hMtail_int : IntegrableOn (fun t : ℝ => P.real {ω | t ≤ stepMax ω})
          (Set.Ioi 0) volume := by
        refine (htail_int.const_mul 2).mono' ?_ ?_
        · refine Measurable.aestronglyMeasurable ?_
          refine Measurable.ennreal_toReal ?_
          exact Antitone.measurable (fun s t hst => measure_mono (fun ω h => le_trans hst h))
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [Real.norm_of_nonneg measureReal_nonneg]
          exact (levy_maximal 2 N (fun _ => gaussian2D v) (fun _ => gaussian2D_symm v)
            t (le_of_lt ht)).1
      refine setIntegral_mono_on hMtail_int (htail_int.const_mul 2) measurableSet_Ioi fun t ht => ?_
      exact (levy_maximal 2 N (fun _ => gaussian2D v) (fun _ => gaussian2D_symm v)
        t (le_of_lt ht)).1
    have h4 : 4 * (Real.sqrt (Real.pi / 2 * (N : ℝ)) * σ) =
        2 * Real.sqrt (2 * Real.pi * (N : ℝ)) * σ := by
      have hsqrt : 2 * Real.sqrt (Real.pi / 2 * (N : ℝ)) = Real.sqrt (2 * Real.pi * (N : ℝ)) := by
        rw [show (2 : ℝ) = Real.sqrt 4 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
          ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
        congr 1; ring
      nlinarith
    linarith
  -- Second moment bounds from Doob L²
  have hdoob := (doob_l2_maximal 2 N (fun _ => gaussian2D v)
    (fun _ => gaussian2D_integrable_norm_sq v) (fun _ => gaussian2D_mean_zero v)).2
  rw [hL2] at hdoob
  refine ⟨htail, ⟨hL1_lower, hL1_upper⟩, hdoob.1, by linarith [hdoob.2]⟩

end GaussianWalk

/-! ### Section 4: Part 4 — 2D Unit-Step Walk -/

section UnitStepWalk

lemma norm_unitVec (θ : ℝ) : ‖unitVec θ‖ = 1 := by
  unfold unitVec
  rw [pairToE2_norm, Real.cos_sq_add_sin_sq, Real.sqrt_one]

lemma continuous_unitVec : Continuous unitVec :=
  continuous_pairToE2.comp (Real.continuous_cos.prodMk Real.continuous_sin)

lemma measurable_unitVec : Measurable unitVec :=
  continuous_unitVec.measurable

instance isProbabilityMeasure_unitAngleMeasure : IsProbabilityMeasure unitAngleMeasure := by
  constructor
  unfold unitAngleMeasure
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
  have h2pi : Real.pi - -Real.pi = 2 * Real.pi := by ring
  rw [h2pi, ENNReal.inv_mul_cancel]
  · simp [Real.pi_pos]
  · exact ENNReal.ofReal_ne_top

instance isProbabilityMeasure_unitStepMeasure : IsProbabilityMeasure unitStepMeasure := by
  unfold unitStepMeasure
  exact Measure.isProbabilityMeasure_map measurable_unitVec.aemeasurable

lemma unitStepMeasure_symm : unitStepMeasure.map (fun x => -x) = unitStepMeasure := by
  let shift : ℝ → ℝ := fun θ => if θ ≤ 0 then θ + Real.pi else θ - Real.pi
  have hshift_meas : Measurable shift :=
    Measurable.ite measurableSet_Iic (measurable_id.add measurable_const)
      (measurable_id.sub measurable_const)
  have hshift_vec : ∀ θ : ℝ, unitVec (shift θ) = -unitVec θ := by
    intro θ
    ext i
    dsimp [shift, unitVec, pairToE2]
    split_ifs <;> fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi,
      Real.cos_sub_pi, Real.sin_sub_pi]
  have hshift_pres : unitAngleMeasure.map shift = unitAngleMeasure := by
    ext (s : Set ℝ) hs
    rw [Measure.map_apply hshift_meas hs]
    unfold unitAngleMeasure
    simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (hs.preimage hshift_meas),
      Measure.restrict_apply hs]
    congr 1
    -- Split [-π, π] into {-π} ∪ (-π, 0] ∪ (0, π]
    have hsplit1 : ((shift ⁻¹' s) ∩ Set.Icc (-Real.pi) Real.pi : Set ℝ) =ᵐ[volume]
        (((shift ⁻¹' s) ∩ Set.Ioc (-Real.pi) 0) ∪ ((shift ⁻¹' s) ∩ Set.Ioc 0 Real.pi) : Set ℝ) := by
      have hsub : Set.Ioc (-Real.pi) 0 ∪ Set.Ioc 0 Real.pi = Set.Ioc (-Real.pi) Real.pi :=
        Set.Ioc_union_Ioc_eq_Ioc (by linarith [Real.pi_pos]) (le_of_lt Real.pi_pos)
      rw [← Set.inter_union_distrib_left, hsub]
      have hdiff : ((shift ⁻¹' s) ∩ Set.Icc (-Real.pi) Real.pi) \
          ((shift ⁻¹' s) ∩ Set.Ioc (-Real.pi) Real.pi) ⊆ {-Real.pi} := by
        intro x ⟨⟨hx0, hx1, hx2⟩, hnot⟩
        by_contra hne
        exact hnot ⟨hx0, lt_of_le_of_ne hx1 (Ne.symm hne), hx2⟩
      refine MeasureTheory.ae_eq_set.mpr ⟨measure_mono_null hdiff (by simp), ?_⟩
      have : ((shift ⁻¹' s) ∩ Set.Ioc (-Real.pi) Real.pi) \
          ((shift ⁻¹' s) ∩ Set.Icc (-Real.pi) Real.pi) = ∅ := by
        ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨hx1, hx2, hx3⟩, hnot⟩; exact hnot ⟨hx1, le_of_lt hx2, hx3⟩
      rw [this, measure_empty]
    have hsplit2 : (s ∩ Set.Icc (-Real.pi) Real.pi : Set ℝ) =ᵐ[volume]
        ((s ∩ Set.Ioc (-Real.pi) 0) ∪ (s ∩ Set.Ioc 0 Real.pi) : Set ℝ) := by
      have hsub : Set.Ioc (-Real.pi) 0 ∪ Set.Ioc 0 Real.pi = Set.Ioc (-Real.pi) Real.pi :=
        Set.Ioc_union_Ioc_eq_Ioc (by linarith [Real.pi_pos]) (le_of_lt Real.pi_pos)
      rw [← Set.inter_union_distrib_left, hsub]
      have hdiff : (s ∩ Set.Icc (-Real.pi) Real.pi) \ (s ∩ Set.Ioc (-Real.pi) Real.pi) ⊆ {-Real.pi} := by
        intro x ⟨⟨hx0, hx1, hx2⟩, hnot⟩
        by_contra hne
        exact hnot ⟨hx0, lt_of_le_of_ne hx1 (Ne.symm hne), hx2⟩
      refine MeasureTheory.ae_eq_set.mpr ⟨measure_mono_null hdiff (by simp), ?_⟩
      have : (s ∩ Set.Ioc (-Real.pi) Real.pi) \ (s ∩ Set.Icc (-Real.pi) Real.pi) = ∅ := by
        ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨hx1, hx2, hx3⟩, hnot⟩; exact hnot ⟨hx1, le_of_lt hx2, hx3⟩
      rw [this, measure_empty]
    rw [measure_congr hsplit1, measure_congr hsplit2,
      measure_union (Set.disjoint_left.mpr fun x h1 h2 => not_lt_of_ge h1.2.2 h2.2.1)
        ((hs.preimage hshift_meas).inter measurableSet_Ioc),
      measure_union (Set.disjoint_left.mpr fun x h1 h2 => not_lt_of_ge h1.2.2 h2.2.1)
        (hs.inter measurableSet_Ioc)]
    have hpiece1 : volume ((shift ⁻¹' s) ∩ Set.Ioc (-Real.pi) 0) =
        volume (s ∩ Set.Ioc 0 Real.pi) := by
      have heq : (shift ⁻¹' s) ∩ Set.Ioc (-Real.pi) 0 =
          (fun x => x + Real.pi) ⁻¹' (s ∩ Set.Ioc 0 Real.pi) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, shift]
        constructor
        · rintro ⟨hx, h1, h2⟩
          rw [if_pos h2] at hx
          exact ⟨hx, by linarith, by linarith⟩
        · rintro ⟨hx, h1, h2⟩
          have hle : x ≤ 0 := by linarith
          rw [if_pos hle]
          exact ⟨hx, by linarith, hle⟩
      rw [heq, measure_preimage_add_right]
    have hpiece2 : volume ((shift ⁻¹' s) ∩ Set.Ioc 0 Real.pi) =
        volume (s ∩ Set.Ioc (-Real.pi) 0) := by
      have heq : (shift ⁻¹' s) ∩ Set.Ioc 0 Real.pi =
          (fun x => x + (-Real.pi)) ⁻¹' (s ∩ Set.Ioc (-Real.pi) 0) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, shift]
        constructor
        · rintro ⟨hx, h1, h2⟩
          rw [if_neg (not_le.mpr h1)] at hx
          exact ⟨by simpa [sub_eq_add_neg] using hx, by linarith, by linarith⟩
        · rintro ⟨hx, h1, h2⟩
          have hgt : ¬ x ≤ 0 := by linarith
          rw [if_neg hgt]
          exact ⟨by simpa [sub_eq_add_neg] using hx, by linarith, by linarith⟩
      rw [heq, measure_preimage_add_right]
    rw [hpiece1, hpiece2, add_comm]
  unfold unitStepMeasure
  rw [Measure.map_map measurable_neg measurable_unitVec]
  have hcomp : (fun x => -x) ∘ unitVec = unitVec ∘ shift := by
    funext θ; exact (hshift_vec θ).symm
  rw [hcomp, ← Measure.map_map measurable_unitVec hshift_meas, hshift_pres]

lemma unitStepMeasure_ae_norm_eq_one :
    ∀ᵐ x ∂unitStepMeasure, ‖x‖ = 1 := by
  unfold unitStepMeasure
  rw [ae_map_iff measurable_unitVec.aemeasurable (measurableSet_eq_fun continuous_norm.measurable measurable_const)]
  exact Eventually.of_forall norm_unitVec

lemma unitStepMeasure_integrable_norm_sq :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) => ‖x‖ ^ 2) unitStepMeasure := by
  refine (integrable_const (1 : ℝ)).mono' (continuous_norm.pow 2).measurable.aestronglyMeasurable ?_
  filter_upwards [unitStepMeasure_ae_norm_eq_one] with x hx
  simp [hx]

lemma unitStepMeasure_integral_norm_sq :
    ∫ x, ‖x‖ ^ 2 ∂unitStepMeasure = 1 := by
  have hcongr : (fun x : EuclideanSpace ℝ (Fin 2) => ‖x‖ ^ 2) =ᵐ[unitStepMeasure] fun _ => (1 : ℝ) := by
    filter_upwards [unitStepMeasure_ae_norm_eq_one] with x hx
    simp [hx]
  rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]

lemma unitStepMeasure_mean_zero :
    ∫ x, x ∂unitStepMeasure = 0 := by
  have hneg : ∫ x, x ∂unitStepMeasure = -∫ x, x ∂unitStepMeasure := by
    have hmap : ∫ x, x ∂(unitStepMeasure.map (fun x => -x)) = ∫ x, -x ∂unitStepMeasure :=
      integral_map measurable_neg.aemeasurable
        (measurable_id.aestronglyMeasurable : AEStronglyMeasurable (fun x => x) _)
    rw [unitStepMeasure_symm, integral_neg] at hmap
    exact hmap
  have h2 : (2 : ℝ) • ∫ x, x ∂unitStepMeasure = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp hneg
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

lemma unit_walk_support (N : ℕ) (hN : 1 ≤ N) (θ : Fin N → ℝ) :
    1 ≤ stepDiam (fun i => unitVec (θ i)) ∧
    stepDiam (fun i => unitVec (θ i)) ≤ (N : ℝ) := by
  let d : Fin N → EuclideanSpace ℝ (Fin 2) := fun i => unitVec (θ i)
  constructor
  · have h1 := norm_sub_le_walkDiam (walkPos d) ⟨1, by omega⟩ 0
    have hpos1 : walkPos d ⟨1, by omega⟩ = d ⟨0, by omega⟩ := by
      have hsucc := walkPos_succ d ⟨0, by omega⟩
      have h0 : walkPos d (⟨0, by omega⟩ : Fin N).castSucc = 0 := walkPos_zero d
      rw [h0, zero_add] at hsucc
      exact hsucc
    rw [hpos1, walkPos_zero, sub_zero] at h1
    change 1 ≤ walkDiam (walkPos d)
    simpa [d, norm_unitVec] using h1
  · unfold stepDiam
    rw [walkDiam_le_iff]
    intro j k
    have hsub_le : ∀ a b : Fin (N + 1), a ≤ b → ‖walkPos d b - walkPos d a‖ ≤ (N : ℝ) := by
      intro a b hab
      unfold walkPos
      have hsub : Finset.univ.filter (fun i : Fin N => i.val < a.val) ⊆
          Finset.univ.filter (fun i : Fin N => i.val < b.val) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact lt_of_lt_of_le hi hab
      rw [← Finset.sum_sdiff_eq_sub hsub]
      calc ‖∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < b.val) \
              Finset.univ.filter (fun i : Fin N => i.val < a.val), d i‖
          ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < b.val) \
              Finset.univ.filter (fun i : Fin N => i.val < a.val), ‖d i‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin N, ‖d i‖ :=
            Finset.sum_le_univ_sum_of_nonneg (fun i => norm_nonneg (d i))
        _ = (N : ℝ) := by simp [d, norm_unitVec]
    rcases le_total j k with hjk | hkj
    · rw [norm_sub_rev]; exact hsub_le j k hjk
    · exact hsub_le k j hkj

lemma unit_walk_one (θ : Fin 1 → ℝ) : stepDiam (fun i => unitVec (θ i)) = 1 := by
  have h := unit_walk_support 1 le_rfl θ
  norm_num at h
  linarith

lemma norm_unitVec_add (θ₀ θ₁ : ℝ) :
    ‖unitVec θ₀ + unitVec θ₁‖ = 2 * |Real.cos ((θ₁ - θ₀) / 2)| := by
  have hsq : ‖unitVec θ₀ + unitVec θ₁‖ ^ 2 = (2 * |Real.cos ((θ₁ - θ₀) / 2)|) ^ 2 := by
    have hadd : unitVec θ₀ + unitVec θ₁ =
        pairToE2 (Real.cos θ₀ + Real.cos θ₁, Real.sin θ₀ + Real.sin θ₁) := by
      ext i; fin_cases i <;> simp [unitVec, pairToE2]
    rw [hadd, pairToE2_norm_sq, mul_pow, sq_abs]
    have hcos_sub : Real.cos (θ₁ - θ₀) = Real.cos θ₁ * Real.cos θ₀ + Real.sin θ₁ * Real.sin θ₀ :=
      Real.cos_sub θ₁ θ₀
    have hcos_dbl : Real.cos (θ₁ - θ₀) = 2 * Real.cos ((θ₁ - θ₀) / 2) ^ 2 - 1 := by
      have h := Real.cos_two_mul ((θ₁ - θ₀) / 2)
      rw [show 2 * ((θ₁ - θ₀) / 2) = θ₁ - θ₀ by ring] at h
      exact h
    have h0 := Real.cos_sq_add_sin_sq θ₀
    have h1 := Real.cos_sq_add_sin_sq θ₁
    nlinarith
  have h1 : 0 ≤ ‖unitVec θ₀ + unitVec θ₁‖ := norm_nonneg _
  have h2 : 0 ≤ 2 * |Real.cos ((θ₁ - θ₀) / 2)| := by positivity
  nlinarith

lemma unit_walk_two_formula (θ₀ θ₁ : ℝ) :
    stepDiam ![unitVec θ₀, unitVec θ₁] = max 1 (2 * |Real.cos ((θ₁ - θ₀) / 2)|) := by
  set d : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![unitVec θ₀, unitVec θ₁]
  have hp0 : walkPos d 0 = 0 := walkPos_zero d
  have hp1 : walkPos d 1 = unitVec θ₀ := by
    have h := walkPos_succ d (0 : Fin 2)
    simpa [d, walkPos_zero] using h
  have hp2 : walkPos d 2 = unitVec θ₀ + unitVec θ₁ := by
    have h := walkPos_succ d (1 : Fin 2)
    have h1 : walkPos d (1 : Fin 2).castSucc = unitVec θ₀ := hp1
    rw [h1] at h
    exact h
  apply le_antisymm
  · unfold stepDiam
    rw [walkDiam_le_iff]
    intro j k
    fin_cases j <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hp0, hp1, hp2,
        sub_self, norm_zero, sub_zero, zero_sub, norm_neg, add_sub_cancel_left,
        sub_add_cancel_left, norm_unitVec, norm_unitVec_add]
    all_goals first
      | exact le_trans zero_le_one (le_max_left _ _)
      | exact le_max_left _ _
      | exact le_max_right _ _
  · unfold stepDiam
    refine max_le ?_ ?_
    · have h := norm_sub_le_walkDiam (walkPos d) 1 0
      simpa [hp1, hp0, norm_unitVec] using h
    · have h := norm_sub_le_walkDiam (walkPos d) 2 0
      simpa [hp2, hp0, norm_unitVec_add] using h

-- Reduction of P2-expectations of F(stepDiam ω) to (1/π) ∫_0^π F(max 1 (2 cos(u/2))) du
private lemma unitStep_two_integral_eq {F : ℝ → ℝ} (hFm : Measurable F)
    (hFbdd : ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C) :
    ∫ ω, F (stepDiam ω) ∂(Measure.pi (fun _ : Fin 2 => unitStepMeasure)) =
      (1 / Real.pi) * ∫ u in (0 : ℝ)..Real.pi, F (max 1 (2 * Real.cos (u / 2))) := by
  set P2 := Measure.pi (fun _ : Fin 2 => unitStepMeasure)
  let e := MeasurableEquiv.finTwoArrow (α := EuclideanSpace ℝ (Fin 2))
  have hmp : MeasurePreserving e P2 (unitStepMeasure.prod unitStepMeasure) :=
    measurePreserving_finTwoArrow unitStepMeasure
  -- Rewrite P2 integral via unitAngleMeasure × unitAngleMeasure
  have hstep_eq : ∀ p : ℝ × ℝ,
      stepDiam (e.symm (unitVec p.1, unitVec p.2)) =
        max 1 (2 * |Real.cos ((p.2 - p.1) / 2)|) := by
    intro ⟨θ₀, θ₁⟩
    have heq : e.symm (unitVec θ₀, unitVec θ₁) = ![unitVec θ₀, unitVec θ₁] := by
      ext i; fin_cases i <;> rfl
    rw [heq]
    exact unit_walk_two_formula θ₀ θ₁
  let g : ℝ → ℝ := fun u => F (max 1 (2 * |Real.cos (u / 2)|))
  have hg_meas : Measurable g :=
    hFm.comp (measurable_const.max (measurable_const.mul ((Real.continuous_cos.comp
      (continuous_id.div_const 2)).abs.measurable)))
  obtain ⟨C, hC⟩ := hFbdd
  have hg_bdd : ∀ u, ‖g u‖ ≤ C := fun u => hC _
  have h1 : ∫ ω, F (stepDiam ω) ∂P2 =
      ∫ p : ℝ × ℝ, g (p.2 - p.1) ∂(unitAngleMeasure.prod unitAngleMeasure) := by
    have hcomp1 : ∫ ω, F (stepDiam ω) ∂P2 =
        ∫ q, F (stepDiam (e.symm q)) ∂(unitStepMeasure.prod unitStepMeasure) := by
      rw [← hmp.symm.integral_comp']
    rw [hcomp1]
    have hprod_map : unitStepMeasure.prod unitStepMeasure =
        (unitAngleMeasure.prod unitAngleMeasure).map (Prod.map unitVec unitVec) := by
      unfold unitStepMeasure
      rw [Measure.map_prod_map _ _ measurable_unitVec measurable_unitVec]
    have hmap : ∫ q, F (stepDiam (e.symm q)) ∂((unitAngleMeasure.prod unitAngleMeasure).map
        (Prod.map unitVec unitVec)) =
        ∫ p : ℝ × ℝ, F (stepDiam (e.symm (unitVec p.1, unitVec p.2))) ∂
          (unitAngleMeasure.prod unitAngleMeasure) :=
      integral_map (measurable_unitVec.prodMap measurable_unitVec).aemeasurable
        ((hFm.comp (continuous_stepDiam.measurable.comp e.symm.measurable)).aestronglyMeasurable :
          AEStronglyMeasurable (fun q => F (stepDiam (e.symm q))) _)
    rw [hprod_map, hmap]
    refine integral_congr_ae (Eventually.of_forall fun ⟨θ₀, θ₁⟩ => ?_)
    simp only [g, hstep_eq (θ₀, θ₁)]
  rw [h1]
  -- Expand unitAngleMeasure × unitAngleMeasure via Fubini
  have hint_prod : Integrable (fun p : ℝ × ℝ => g (p.2 - p.1))
      (unitAngleMeasure.prod unitAngleMeasure) := by
    refine (integrable_const C).mono'
      (hg_meas.comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable ?_
    exact Eventually.of_forall fun p => hg_bdd _
  rw [integral_prod _ hint_prod]
  -- Convert each unitAngleMeasure integral to (2π)⁻¹ * intervalIntegral (-π)..π
  have hunit_int : ∀ (f : ℝ → ℝ),
      ∫ θ, f θ ∂unitAngleMeasure = (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, f θ := by
    intro f
    unfold unitAngleMeasure
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity),
      smul_eq_mul, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      setIntegral_congr_set Ioc_ae_eq_Icc]
  have hper : Function.Periodic g (2 * Real.pi) := by
    intro u
    dsimp [g]
    have hcos : Real.cos ((u + 2 * Real.pi) / 2) = -Real.cos (u / 2) := by
      rw [show (u + 2 * Real.pi) / 2 = u / 2 + Real.pi by ring, Real.cos_add_pi]
    rw [hcos, abs_neg]
  have hinner_const : ∀ θ₀ : ℝ,
      ∫ θ₁, g (θ₁ - θ₀) ∂unitAngleMeasure =
        (2 * Real.pi)⁻¹ * ∫ u in (-Real.pi)..Real.pi, g u := by
    intro θ₀
    rw [hunit_int]
    congr 1
    rw [intervalIntegral.integral_comp_sub_right (fun u => g u) θ₀]
    have hshift := hper.intervalIntegral_add_eq (-Real.pi - θ₀) (-Real.pi)
    have heq1 : -Real.pi - θ₀ + 2 * Real.pi = Real.pi - θ₀ := by ring
    have heq2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
    rw [heq1, heq2] at hshift
    exact hshift
  simp_rw [hinner_const]
  rw [integral_const, probReal_univ, one_smul]
  -- Split ∫_{-π}^{π} g u du = 2 * ∫_0^π g u du by evenness
  have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b := by
    intro a b
    refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := C))
      hg_meas.aestronglyMeasurable (Eventually.of_forall fun u => hg_bdd u)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg_int (-Real.pi) 0) (hg_int 0 Real.pi)]
  have heven : ∫ u in (-Real.pi)..(0 : ℝ), g u = ∫ u in (0 : ℝ)..Real.pi, g u := by
    have hneg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi) (f := g)
    simp only [neg_zero] at hneg
    rw [← hneg]
    refine intervalIntegral.integral_congr fun u _ => ?_
    dsimp [g]
    rw [neg_div, Real.cos_neg]
  rw [heven]
  have hpos_cos : ∫ u in (0 : ℝ)..Real.pi, g u =
      ∫ u in (0 : ℝ)..Real.pi, F (max 1 (2 * Real.cos (u / 2))) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (le_of_lt Real.pi_pos)] at hu
    dsimp [g]
    have hcos_nn : 0 ≤ Real.cos (u / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2]⟩
    rw [abs_of_nonneg hcos_nn]
  rw [hpos_cos]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

lemma part4_two_step :
    let P2 : Measure (Fin 2 → EuclideanSpace ℝ (Fin 2)) :=
      Measure.pi (fun _ : Fin 2 => unitStepMeasure)
    (∀ r : ℝ, 1 ≤ r → r ≤ 2 →
      P2.real {ω | stepDiam ω ≤ r} = 1 - (2 / Real.pi) * Real.arccos (r / 2)) ∧
    (∫ ω, stepDiam ω ∂P2 = 1 / 3 + 2 * Real.sqrt 3 / Real.pi) ∧
    (∫ ω, (stepDiam ω) ^ 2 ∂P2 = 5 / 3 + Real.sqrt 3 / Real.pi) := by
  intro P2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  -- (1) Exact CDF
  have hcdf : ∀ r : ℝ, 1 ≤ r → r ≤ 2 →
      P2.real {ω | stepDiam ω ≤ r} = 1 - (2 / Real.pi) * Real.arccos (r / 2) := by
    intro r hr1 hr2
    set F : ℝ → ℝ := (Set.Iic r).indicator (fun _ => (1 : ℝ))
    have hFm : Measurable F := measurable_const.indicator measurableSet_Iic
    have hFbdd : ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C := ⟨1, fun x => by
      dsimp [F]; by_cases h : x ≤ r <;> simp [h]⟩
    have hmeas_ev : MeasurableSet {ω : Fin 2 → EuclideanSpace ℝ (Fin 2) | stepDiam ω ≤ r} :=
      measurableSet_le continuous_stepDiam.measurable measurable_const
    have hP_int : P2.real {ω | stepDiam ω ≤ r} = ∫ ω, F (stepDiam ω) ∂P2 := by
      have hind : (fun ω : Fin 2 → EuclideanSpace ℝ (Fin 2) => F (stepDiam ω)) =
          {ω : Fin 2 → EuclideanSpace ℝ (Fin 2) | stepDiam ω ≤ r}.indicator
            (1 : (Fin 2 → EuclideanSpace ℝ (Fin 2)) → ℝ) := by
        ext ω; by_cases h : stepDiam ω ≤ r <;> simp [F, h]
      rw [hind, integral_indicator_one hmeas_ev]
    rw [hP_int, unitStep_two_integral_eq hFm hFbdd]
    set a : ℝ := 2 * Real.arccos (r / 2)
    have ha0 : 0 ≤ a := by
      have := Real.arccos_nonneg (r / 2)
      dsimp [a]; linarith
    have ha_le : a ≤ Real.pi := by
      have h1 : Real.arccos (r / 2) ≤ Real.pi / 2 := by
        rw [Real.arccos_le_pi_div_two]
        linarith
      dsimp [a]; linarith
    have hF_int : ∀ x y : ℝ, IntervalIntegrable
        (fun u => F (max 1 (2 * Real.cos (u / 2)))) volume x y := by
      intro x y
      refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := (1 : ℝ))) ?_
        (Eventually.of_forall fun u => by dsimp [F]; by_cases h : max 1 (2 * Real.cos (u / 2)) ≤ r <;> simp [h])
      exact (hFm.comp (measurable_const.max (measurable_const.mul
        (Real.continuous_cos.comp (continuous_id.div_const 2)).measurable))).aestronglyMeasurable
    rw [← intervalIntegral.integral_add_adjacent_intervals (hF_int 0 a) (hF_int a Real.pi)]
    have hpart1 : ∫ u in (0 : ℝ)..a, F (max 1 (2 * Real.cos (u / 2))) = 0 := by
      rw [intervalIntegral.integral_of_le ha0, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
      have hgt : r < 2 * Real.cos (u / 2) := by
        have hlt : u / 2 < Real.arccos (r / 2) := by dsimp [a] at hu; linarith [hu.2]
        have hcos_gt : Real.cos (Real.arccos (r / 2)) < Real.cos (u / 2) :=
          Real.strictAntiOn_cos ⟨by linarith [hu.1], by linarith [hu.2, ha_le]⟩
            ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ hlt
        rw [Real.cos_arccos (by linarith) (by linarith)] at hcos_gt
        linarith
      have hnot : ¬ max 1 (2 * Real.cos (u / 2)) ≤ r := by
        intro hle; linarith [le_trans (le_max_right _ _) hle]
      simp [F, hnot]
    have hpart2 : ∫ u in a..Real.pi, F (max 1 (2 * Real.cos (u / 2))) = Real.pi - a := by
      have hcongr : ∫ u in a..Real.pi, F (max 1 (2 * Real.cos (u / 2))) =
          ∫ _ in a..Real.pi, (1 : ℝ) := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le ha_le] at hu
        have hle : 2 * Real.cos (u / 2) ≤ r := by
          have hge : Real.arccos (r / 2) ≤ u / 2 := by dsimp [a] at hu; linarith [hu.1]
          have hcos_le : Real.cos (u / 2) ≤ Real.cos (Real.arccos (r / 2)) :=
            Real.strictAntiOn_cos.antitoneOn
              ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
              ⟨by linarith [ha0, hu.1], by linarith [hu.2]⟩ hge
          rw [Real.cos_arccos (by linarith) (by linarith)] at hcos_le
          linarith
        have hmem : max 1 (2 * Real.cos (u / 2)) ≤ r := max_le hr1 hle
        simp [F, hmem]
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    rw [hpart1, zero_add, hpart2]
    dsimp [a]
    field_simp
  -- Helper: on [0, 2π/3], max 1 (2 cos(u/2)) = 2 cos(u/2); on [2π/3, π], it is 1
  have hmax_left : ∀ u ∈ Set.uIcc (0 : ℝ) (2 * Real.pi / 3),
      max 1 (2 * Real.cos (u / 2)) = 2 * Real.cos (u / 2) := by
    intro u hu
    rw [Set.uIcc_of_le (by positivity)] at hu
    refine max_eq_right ?_
    have hcos : Real.cos (Real.pi / 3) ≤ Real.cos (u / 2) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [hu.1], by linarith [hu.2, hpi_pos]⟩
        ⟨by linarith [hpi_pos], by linarith [hpi_pos]⟩ (by linarith [hu.2])
    rw [Real.cos_pi_div_three] at hcos
    linarith
  have hmax_right : ∀ u ∈ Set.uIcc (2 * Real.pi / 3) Real.pi,
      max 1 (2 * Real.cos (u / 2)) = 1 := by
    intro u hu
    rw [Set.uIcc_of_le (by linarith [hpi_pos])] at hu
    refine max_eq_left ?_
    have hcos : Real.cos (u / 2) ≤ Real.cos (Real.pi / 3) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [hpi_pos], by linarith [hpi_pos]⟩
        ⟨by linarith [hu.1, hpi_pos], by linarith [hu.2]⟩ (by linarith [hu.1])
    rw [Real.cos_pi_div_three] at hcos
    linarith
  -- (2) Exact first moment (use bounded truncation F(x) = min x 2, which agrees with id on [0, 2])
  have hmean : ∫ ω, stepDiam ω ∂P2 = 1 / 3 + 2 * Real.sqrt 3 / Real.pi := by
    set F : ℝ → ℝ := fun x => min (max x 0) 2
    have hFm : Measurable F := (measurable_id.max measurable_const).min measurable_const
    have hFbdd : ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C := ⟨2, fun x => by
      dsimp [F]
      rw [abs_of_nonneg (le_min (le_max_right _ _) (by norm_num))]
      exact min_le_right _ _⟩
    have hP2_ae : ∀ᵐ ω ∂P2, stepDiam ω ≤ 2 := by
      have hprod : ∀ᵐ ω ∂P2, ∀ i : Fin 2, ‖ω i‖ = 1 := by
        rw [ae_all_iff]
        intro i
        have hmp_i := measurePreserving_eval (fun _ : Fin 2 => unitStepMeasure) i
        exact hmp_i.quasiMeasurePreserving.ae unitStepMeasure_ae_norm_eq_one
      filter_upwards [hprod] with ω hω
      unfold stepDiam
      rw [walkDiam_le_iff]
      intro j k
      have hle : ∀ a b : Fin 3, a ≤ b → ‖walkPos ω b - walkPos ω a‖ ≤ 2 := by
        intro a b hab
        unfold walkPos
        have hsub : Finset.univ.filter (fun i : Fin 2 => i.val < a.val) ⊆
            Finset.univ.filter (fun i : Fin 2 => i.val < b.val) := by
          intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact lt_of_lt_of_le hi hab
        rw [← Finset.sum_sdiff_eq_sub hsub]
        calc ‖∑ i ∈ Finset.univ.filter (fun i : Fin 2 => i.val < b.val) \
                Finset.univ.filter (fun i : Fin 2 => i.val < a.val), ω i‖
            ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin 2 => i.val < b.val) \
                Finset.univ.filter (fun i : Fin 2 => i.val < a.val), ‖ω i‖ := norm_sum_le _ _
          _ ≤ ∑ i : Fin 2, ‖ω i‖ := Finset.sum_le_univ_sum_of_nonneg (fun i => norm_nonneg _)
          _ = 2 := by simp [hω]
      rcases le_total j k with hjk | hkj
      · rw [norm_sub_rev]; exact hle j k hjk
      · exact hle k j hkj
    have hcongr_P2 : (fun ω => stepDiam ω) =ᵐ[P2] fun ω => F (stepDiam ω) := by
      filter_upwards [hP2_ae] with ω hω
      dsimp [F]
      rw [max_eq_left (stepDiam_nonneg ω), min_eq_left hω]
    rw [integral_congr_ae hcongr_P2, unitStep_two_integral_eq hFm hFbdd]
    have hF_id : ∀ u : ℝ, F (max 1 (2 * Real.cos (u / 2))) = max 1 (2 * Real.cos (u / 2)) := by
      intro u
      dsimp [F]
      have h1 : (0 : ℝ) ≤ max 1 (2 * Real.cos (u / 2)) := le_trans zero_le_one (le_max_left _ _)
      have h2 : max 1 (2 * Real.cos (u / 2)) ≤ 2 := max_le (by norm_num) (by linarith [Real.cos_le_one (u / 2)])
      rw [max_eq_left h1, min_eq_left h2]
    simp_rw [hF_id]
    have hcont : Continuous (fun u : ℝ => max 1 (2 * Real.cos (u / 2))) :=
      continuous_const.max (continuous_const.mul (Real.continuous_cos.comp (continuous_id.div_const 2)))
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (2 * Real.pi / 3))
      (hcont.intervalIntegrable (2 * Real.pi / 3) Real.pi)]
    have hI1 : ∫ u in (0 : ℝ)..(2 * Real.pi / 3), max 1 (2 * Real.cos (u / 2)) = 2 * Real.sqrt 3 := by
      rw [intervalIntegral.integral_congr hmax_left]
      have hd : ∀ u ∈ Set.uIcc (0 : ℝ) (2 * Real.pi / 3),
          HasDerivAt (fun x : ℝ => 4 * Real.sin (x / 2)) (2 * Real.cos (u / 2)) u := by
        intro u _
        have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) u := by
          simpa using (hasDerivAt_id u).div_const 2
        have h2 : HasDerivAt (fun x : ℝ => Real.sin (x / 2)) (Real.cos (u / 2) * (1 / 2)) u :=
          h1.sin
        have h3 : HasDerivAt (fun x : ℝ => 4 * Real.sin (x / 2))
            (4 * (Real.cos (u / 2) * (1 / 2))) u := h2.const_mul 4
        convert h3 using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.mul (Real.continuous_cos.comp (continuous_id.div_const 2))).intervalIntegrable _ _)]
      have harg : 2 * Real.pi / 3 / 2 = Real.pi / 3 := by ring
      rw [harg, Real.sin_pi_div_three, zero_div, Real.sin_zero]
      ring
    have hI2 : ∫ u in (2 * Real.pi / 3)..Real.pi, max 1 (2 * Real.cos (u / 2)) = Real.pi / 3 := by
      rw [intervalIntegral.integral_congr hmax_right, intervalIntegral.integral_const,
        smul_eq_mul, mul_one]
      ring
    rw [hI1, hI2]
    field_simp
    ring
  -- (3) Exact second moment
  have hsq : ∫ ω, (stepDiam ω) ^ 2 ∂P2 = 5 / 3 + Real.sqrt 3 / Real.pi := by
    set F : ℝ → ℝ := fun x => (min (max x 0) 2) ^ 2
    have hFm : Measurable F := ((measurable_id.max measurable_const).min measurable_const).pow_const 2
    have hFbdd : ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C := ⟨4, fun x => by
      dsimp [F]
      rw [abs_of_nonneg (sq_nonneg _)]
      have hnn : 0 ≤ min (max x 0) 2 := le_min (le_max_right _ _) (by norm_num)
      have hle : min (max x 0) 2 ≤ 2 := min_le_right _ _
      nlinarith⟩
    have hP2_ae : ∀ᵐ ω ∂P2, stepDiam ω ≤ 2 := by
      have hprod : ∀ᵐ ω ∂P2, ∀ i : Fin 2, ‖ω i‖ = 1 := by
        rw [ae_all_iff]
        intro i
        exact (measurePreserving_eval (fun _ : Fin 2 => unitStepMeasure) i).quasiMeasurePreserving.ae
          unitStepMeasure_ae_norm_eq_one
      filter_upwards [hprod] with ω hω
      unfold stepDiam
      rw [walkDiam_le_iff]
      intro j k
      have hle : ∀ a b : Fin 3, a ≤ b → ‖walkPos ω b - walkPos ω a‖ ≤ 2 := by
        intro a b hab
        unfold walkPos
        have hsub : Finset.univ.filter (fun i : Fin 2 => i.val < a.val) ⊆
            Finset.univ.filter (fun i : Fin 2 => i.val < b.val) := by
          intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact lt_of_lt_of_le hi hab
        rw [← Finset.sum_sdiff_eq_sub hsub]
        calc ‖∑ i ∈ Finset.univ.filter (fun i : Fin 2 => i.val < b.val) \
                Finset.univ.filter (fun i : Fin 2 => i.val < a.val), ω i‖
            ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin 2 => i.val < b.val) \
                Finset.univ.filter (fun i : Fin 2 => i.val < a.val), ‖ω i‖ := norm_sum_le _ _
          _ ≤ ∑ i : Fin 2, ‖ω i‖ := Finset.sum_le_univ_sum_of_nonneg (fun i => norm_nonneg _)
          _ = 2 := by simp [hω]
      rcases le_total j k with hjk | hkj
      · rw [norm_sub_rev]; exact hle j k hjk
      · exact hle k j hkj
    have hcongr_P2 : (fun ω => (stepDiam ω) ^ 2) =ᵐ[P2] fun ω => F (stepDiam ω) := by
      filter_upwards [hP2_ae] with ω hω
      dsimp [F]
      rw [max_eq_left (stepDiam_nonneg ω), min_eq_left hω]
    rw [integral_congr_ae hcongr_P2, unitStep_two_integral_eq hFm hFbdd]
    have hF_sq : ∀ u : ℝ, F (max 1 (2 * Real.cos (u / 2))) = (max 1 (2 * Real.cos (u / 2))) ^ 2 := by
      intro u
      dsimp [F]
      have h1 : (0 : ℝ) ≤ max 1 (2 * Real.cos (u / 2)) := le_trans zero_le_one (le_max_left _ _)
      have h2 : max 1 (2 * Real.cos (u / 2)) ≤ 2 := max_le (by norm_num) (by linarith [Real.cos_le_one (u / 2)])
      rw [max_eq_left h1, min_eq_left h2]
    simp_rw [hF_sq]
    have hcont : Continuous (fun u : ℝ => (max 1 (2 * Real.cos (u / 2))) ^ 2) :=
      (continuous_const.max (continuous_const.mul (Real.continuous_cos.comp (continuous_id.div_const 2)))).pow 2
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (2 * Real.pi / 3))
      (hcont.intervalIntegrable (2 * Real.pi / 3) Real.pi)]
    have hI1 : ∫ u in (0 : ℝ)..(2 * Real.pi / 3), (max 1 (2 * Real.cos (u / 2))) ^ 2 =
        4 * Real.pi / 3 + Real.sqrt 3 := by
      have hcongr : ∫ u in (0 : ℝ)..(2 * Real.pi / 3), (max 1 (2 * Real.cos (u / 2))) ^ 2 =
          ∫ u in (0 : ℝ)..(2 * Real.pi / 3), (2 + 2 * Real.cos u) := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [hmax_left u hu]
        have hdbl := Real.cos_two_mul (u / 2)
        rw [show 2 * (u / 2) = u by ring] at hdbl
        linarith
      rw [hcongr]
      have hd : ∀ u ∈ Set.uIcc (0 : ℝ) (2 * Real.pi / 3),
          HasDerivAt (fun x : ℝ => 2 * x + 2 * Real.sin x) (2 + 2 * Real.cos u) u := by
        intro u _
        have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by
          simpa using (hasDerivAt_id u).const_mul 2
        have h2 : HasDerivAt (fun x : ℝ => 2 * Real.sin x) (2 * Real.cos u) u :=
          (Real.hasDerivAt_sin u).const_mul 2
        exact h1.add h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.add (continuous_const.mul Real.continuous_cos)).intervalIntegrable _ _)]
      have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
        rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
          Real.sin_pi_div_three]
      rw [hsin, Real.sin_zero]
      ring
    have hI2 : ∫ u in (2 * Real.pi / 3)..Real.pi, (max 1 (2 * Real.cos (u / 2))) ^ 2 = Real.pi / 3 := by
      have hcongr : ∫ u in (2 * Real.pi / 3)..Real.pi, (max 1 (2 * Real.cos (u / 2))) ^ 2 =
          ∫ _ in (2 * Real.pi / 3)..Real.pi, (1 : ℝ) := by
        refine intervalIntegral.integral_congr fun u hu => by rw [hmax_right u hu]; norm_num
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
      ring
    rw [hI1, hI2]
    field_simp
    ring
  exact ⟨hcdf, hmean, hsq⟩

lemma part4_general_N (N : ℕ) (hN : 1 ≤ N) :
    let PN : Measure (Fin N → EuclideanSpace ℝ (Fin 2)) :=
      Measure.pi (fun _ : Fin N => unitStepMeasure)
    (∫ ω, ‖walkPos ω (Fin.last N)‖ ^ 2 ∂PN = (N : ℝ)) ∧
    ((N : ℝ) ≤ ∫ ω, (stepDiam ω) ^ 2 ∂PN ∧
     ∫ ω, (stepDiam ω) ^ 2 ∂PN ≤ 16 * (N : ℝ)) ∧
    (∀ r : ℝ, 0 ≤ r →
      PN.real {ω | 2 * r ≤ stepDiam ω} ≤ 8 * Real.exp (-(r ^ 2) / (4 * (N : ℝ)))) := by
  intro PN
  have hL2 : ∫ ω, ‖walkPos ω (Fin.last N)‖ ^ 2 ∂PN = (N : ℝ) := by
    rw [l2_walkPos_identity 2 N (fun _ => unitStepMeasure)
      (fun _ => unitStepMeasure_integrable_norm_sq) (fun _ => unitStepMeasure_mean_zero)]
    simp [unitStepMeasure_integral_norm_sq]
  have hdoob := (doob_l2_maximal 2 N (fun _ => unitStepMeasure)
    (fun _ => unitStepMeasure_integrable_norm_sq) (fun _ => unitStepMeasure_mean_zero)).2
  rw [hL2] at hdoob
  -- Hoeffding + union bound + Lévy
  have htail : ∀ r : ℝ, 0 ≤ r →
      PN.real {ω | 2 * r ≤ stepDiam ω} ≤ 8 * Real.exp (-(r ^ 2) / (4 * (N : ℝ))) := by
    intro r hr
    have hlevy := (levy_maximal 2 N (fun _ => unitStepMeasure) (fun _ => unitStepMeasure_symm) r hr).2
    -- For any coordinate c : Fin 2 and sign s ∈ {1, -1}, Hoeffding gives tail ≤ exp(-r² / (4N))
    have hcoord_tail : ∀ (c : Fin 2) (s : ℝ), |s| = 1 →
        PN.real {ω | r / Real.sqrt 2 ≤ ∑ i : Fin N, s * (ω i) c} ≤
          Real.exp (-(r ^ 2) / (4 * (N : ℝ))) := by
      intro c s hs
      let Y : Fin N → (Fin N → EuclideanSpace ℝ (Fin 2)) → ℝ := fun i ω => s * (ω i) c
      have hind : iIndepFun Y PN := by
        have hbase : iIndepFun (fun i (ω : Fin N → EuclideanSpace ℝ (Fin 2)) => ω i) PN :=
          iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
        exact hbase.comp (fun _ x => s * x c)
          (fun _ => measurable_const.mul (EuclideanSpace.proj c).continuous.measurable)
      have hsubG : ∀ i ∈ (Finset.univ : Finset (Fin N)), HasSubgaussianMGF (Y i) 1 PN := by
        intro i _
        have hmp_i := measurePreserving_eval (fun _ : Fin N => unitStepMeasure) i
        have hmeas_Y : AEMeasurable (Y i) PN :=
          (measurable_const.mul ((EuclideanSpace.proj c).continuous.measurable.comp
            (measurable_pi_apply i))).aemeasurable
        have hbdd_Y : ∀ᵐ ω ∂PN, Y i ω ∈ Set.Icc (-1 : ℝ) 1 := by
          filter_upwards [hmp_i.quasiMeasurePreserving.ae unitStepMeasure_ae_norm_eq_one] with ω hω
          have hcoord_le : |(ω i) c| ≤ ‖ω i‖ := by
            have h1 := Real.norm_eq_abs ((ω i) c)
            rw [← h1]
            exact PiLp.norm_apply_le (ω i) c
          rw [Set.mem_Icc, ← abs_le]
          dsimp [Y]
          rw [abs_mul, hs, one_mul, ← hω]
          exact hcoord_le
        have hmean_Y : PN[Y i] = 0 := by
          have hL1 := integrable_id_of_integrable_norm_sq unitStepMeasure_integrable_norm_sq
          change ∫ ω, s * (ω i) c ∂PN = 0
          rw [integral_const_mul]
          have hmap : ∫ ω, (ω i) c ∂PN = ∫ x, x c ∂unitStepMeasure := by
            have h : ∫ x, x c ∂(PN.map (Function.eval i)) = ∫ ω, (ω i) c ∂PN :=
              integral_map (measurable_pi_apply i).aemeasurable
                ((EuclideanSpace.proj (𝕜 := ℝ) c).continuous.measurable.aestronglyMeasurable :
                  AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 2) => x c) _)
            rw [hmp_i.map_eq] at h
            exact h.symm
          rw [hmap]
          have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) c).integral_comp_comm hL1
          change s * ∫ x, EuclideanSpace.proj (𝕜 := ℝ) c x ∂unitStepMeasure = 0
          rw [hcomp, unitStepMeasure_mean_zero, map_zero, mul_zero]
        have hhoeff := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hmeas_Y hbdd_Y hmean_Y
        have hc1 : (‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2 : ℝ≥0) ^ 2 = 1 := by
          ext; norm_num
        rwa [hc1] at hhoeff
      have hbound := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind hsubG
        (ε := r / Real.sqrt 2) (by positivity)
      refine le_trans hbound (le_of_eq ?_)
      congr 1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        NNReal.coe_natCast]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rw [div_pow, hsq2]
      have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      field_simp
      ring
    -- Union bound over 4 signed coordinates
    have hsub_union : {ω : Fin N → EuclideanSpace ℝ (Fin 2) | r ≤ ‖walkPos ω (Fin.last N)‖} ⊆
        ({ω | r / Real.sqrt 2 ≤ ∑ i : Fin N, (1 : ℝ) * (ω i) 0} ∪
         {ω | r / Real.sqrt 2 ≤ ∑ i : Fin N, (-1 : ℝ) * (ω i) 0}) ∪
        ({ω | r / Real.sqrt 2 ≤ ∑ i : Fin N, (1 : ℝ) * (ω i) 1} ∪
         {ω | r / Real.sqrt 2 ≤ ∑ i : Fin N, (-1 : ℝ) * (ω i) 1}) := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω
      have hnorm_sq : r ^ 2 ≤ (walkPos ω (Fin.last N) 0) ^ 2 + (walkPos ω (Fin.last N) 1) ^ 2 := by
        have hsq := pow_le_pow_left₀ hr hω 2
        rw [EuclideanSpace.norm_sq_eq] at hsq
        simpa [Fin.sum_univ_two] using hsq
      have hcoord_sum : ∀ c : Fin 2, walkPos ω (Fin.last N) c = ∑ i : Fin N, (ω i) c := by
        intro c
        rw [walkPos_last]
        change EuclideanSpace.proj c (∑ i : Fin N, ω i) = ∑ i : Fin N, EuclideanSpace.proj c (ω i)
        rw [map_sum]
      have hge_half : r ^ 2 / 2 ≤ (walkPos ω (Fin.last N) 0) ^ 2 ∨
          r ^ 2 / 2 ≤ (walkPos ω (Fin.last N) 1) ^ 2 := by
        by_contra h
        push Not at h
        linarith
      have hsq_to_abs : ∀ x : ℝ, r ^ 2 / 2 ≤ x ^ 2 → r / Real.sqrt 2 ≤ x ∨ r / Real.sqrt 2 ≤ -x := by
        intro x hx
        have h1 : (r / Real.sqrt 2) ^ 2 ≤ |x| ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by norm_num), sq_abs]
          exact hx
        have h2 : r / Real.sqrt 2 ≤ |x| := by nlinarith [abs_nonneg x, div_nonneg hr (Real.sqrt_nonneg 2)]
        rcases le_or_gt 0 x with hx0 | hx0
        · rw [abs_of_nonneg hx0] at h2; exact Or.inl h2
        · rw [abs_of_neg hx0] at h2; exact Or.inr h2
      rcases hge_half with h0 | h1
      · refine Or.inl ?_
        rcases hsq_to_abs _ h0 with hp | hn
        · left; change r / Real.sqrt 2 ≤ ∑ i : Fin N, (1 : ℝ) * (ω i) 0
          simpa [hcoord_sum 0] using hp
        · right; change r / Real.sqrt 2 ≤ ∑ i : Fin N, (-1 : ℝ) * (ω i) 0
          simpa [hcoord_sum 0, Finset.mul_sum] using hn
      · refine Or.inr ?_
        rcases hsq_to_abs _ h1 with hp | hn
        · left; change r / Real.sqrt 2 ≤ ∑ i : Fin N, (1 : ℝ) * (ω i) 1
          simpa [hcoord_sum 1] using hp
        · right; change r / Real.sqrt 2 ≤ ∑ i : Fin N, (-1 : ℝ) * (ω i) 1
          simpa [hcoord_sum 1, Finset.mul_sum] using hn
    have h4 : PN.real {ω | r ≤ ‖walkPos ω (Fin.last N)‖} ≤
        4 * Real.exp (-(r ^ 2) / (4 * (N : ℝ))) := by
      have hu1 := measureReal_mono (μ := PN) hsub_union
      have hu2 := measureReal_union_le
        (μ := PN)
        ({ω | r / Real.sqrt 2 ≤ ∑ i : Fin N, (1 : ℝ) * (ω i) 0} ∪
         {ω | r / Real.sqrt 2 ≤ ∑ i : Fin N, (-1 : ℝ) * (ω i) 0})
        ({ω | r / Real.sqrt 2 ≤ ∑ i : Fin N, (1 : ℝ) * (ω i) 1} ∪
         {ω | r / Real.sqrt 2 ≤ ∑ i : Fin N, (-1 : ℝ) * (ω i) 1})
      have hu3 := measureReal_union_le (μ := PN)
        {ω | r / Real.sqrt 2 ≤ ∑ i : Fin N, (1 : ℝ) * (ω i) 0}
        {ω | r / Real.sqrt 2 ≤ ∑ i : Fin N, (-1 : ℝ) * (ω i) 0}
      have hu4 := measureReal_union_le (μ := PN)
        {ω | r / Real.sqrt 2 ≤ ∑ i : Fin N, (1 : ℝ) * (ω i) 1}
        {ω | r / Real.sqrt 2 ≤ ∑ i : Fin N, (-1 : ℝ) * (ω i) 1}
      have hb0p := hcoord_tail 0 1 (by norm_num)
      have hb0n := hcoord_tail 0 (-1) (by norm_num)
      have hb1p := hcoord_tail 1 1 (by norm_num)
      have hb1n := hcoord_tail 1 (-1) (by norm_num)
      linarith
    linarith
  exact ⟨hL2, hdoob, htail⟩

end UnitStepWalk

end OMA.S_mo_78044.Proof

theorem OMA.solution : type_of% @OMA.S_mo_78044.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.S_mo_78044.Proof.part1_equiv
  · exact OMA.S_mo_78044.Proof.part1_sharp_lower
  · exact OMA.S_mo_78044.Proof.part1_sharp_upper
  · exact OMA.S_mo_78044.Proof.levy_maximal
  · intro d N μ hprob hL2 hmean
    exact ⟨OMA.S_mo_78044.Proof.l2_walkPos_identity d N μ hL2 hmean,
      (OMA.S_mo_78044.Proof.doob_l2_maximal d N μ hL2 hmean).1,
      (OMA.S_mo_78044.Proof.doob_l2_maximal d N μ hL2 hmean).2⟩
  · intro w hw
    exact ⟨OMA.S_mo_78044.Proof.gaussian2D_rayleigh_tail w hw,
      OMA.S_mo_78044.Proof.gaussian2D_rayleigh_mean w hw,
      OMA.S_mo_78044.Proof.gaussian2D_integral_norm_sq w⟩
  · exact OMA.S_mo_78044.Proof.part3_gaussian_walk
  · exact OMA.S_mo_78044.Proof.unit_walk_support
  · exact OMA.S_mo_78044.Proof.unit_walk_one
  · exact OMA.S_mo_78044.Proof.unit_walk_two_formula
  · exact OMA.S_mo_78044.Proof.part4_two_step
  · exact OMA.S_mo_78044.Proof.part4_general_N

