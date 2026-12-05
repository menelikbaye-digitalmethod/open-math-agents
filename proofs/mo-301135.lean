import OMAStatements.S_mo_301135

namespace OMA.P_mo_301135

open OMA.S_mo_301135 MeasureTheory Set Filter

/-! ### Part 1: Layer-cake identity for sorted vectors on `[0, 1]` -/

private noncomputable def q0 {n : ℕ} (v : Fin n → ℝ) (t : ℝ) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => t < v i)).card

private lemma q1 {n : ℕ} (v : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (t : ℝ) :
    q0 (v ∘ σ) t = q0 v t := by
  unfold q0
  refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    exact σ.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Equiv.apply_symm_apply]
    exact hj

private lemma q2 {n : ℕ} {a b : Fin n → ℝ}
    (ha : Monotone a) (hb : Monotone b) (t : ℝ) :
    Finset.univ.filter (fun i : Fin n => t < a i) ⊆ Finset.univ.filter (fun i : Fin n => t < b i) ∨
    Finset.univ.filter (fun i : Fin n => t < b i) ⊆ Finset.univ.filter (fun i : Fin n => t < a i) := by
  by_cases h : Finset.univ.filter (fun i : Fin n => t < a i) ⊆
      Finset.univ.filter (fun i : Fin n => t < b i)
  · exact Or.inl h
  · right
    rw [Finset.not_subset] at h
    obtain ⟨i, hiA, hiB⟩ := h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiA hiB
    intro j hjB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjB ⊢
    have hij : i ≤ j := by
      by_contra hji
      push Not at hji
      have := hb (le_of_lt hji)
      linarith
    exact lt_of_lt_of_le hiA (ha hij)

private lemma q3 {n : ℕ} {a b : Fin n → ℝ}
    (ha : Monotone a) (hb : Monotone b) (t : ℝ) :
    |(q0 a t : ℝ) - (q0 b t : ℝ)| =
      ∑ i : Fin n, |(if t < a i then (1 : ℝ) else 0) - (if t < b i then (1 : ℝ) else 0)| := by
  set Sa := Finset.univ.filter (fun i : Fin n => t < a i)
  set Sb := Finset.univ.filter (fun i : Fin n => t < b i)
  have hterm : ∀ S T : Finset (Fin n), S ⊆ T →
      |(S.card : ℝ) - (T.card : ℝ)| =
        ∑ i : Fin n, |(if i ∈ S then (1 : ℝ) else 0) - (if i ∈ T then (1 : ℝ) else 0)| := by
    intro S T hST
    have hle : S.card ≤ T.card := Finset.card_le_card hST
    have hcard : ((T \ S).card : ℝ) = (T.card : ℝ) - (S.card : ℝ) := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hST, Nat.cast_sub hle]
    have hleR : (S.card : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hle
    have hL : |(S.card : ℝ) - (T.card : ℝ)| = ((T \ S).card : ℝ) := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith), hcard]
    rw [hL]
    have hR : ∀ i : Fin n,
        |(if i ∈ S then (1 : ℝ) else 0) - (if i ∈ T then (1 : ℝ) else 0)| =
        if i ∈ T \ S then (1 : ℝ) else 0 := by
      intro i
      by_cases hiS : i ∈ S
      · have hiT : i ∈ T := hST hiS
        simp [hiS, hiT]
      · by_cases hiT : i ∈ T
        · simp [hiS, hiT]
        · simp [hiS, hiT]
    simp_rw [hR]
    simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rcases q2 ha hb t with hAB | hBA
  · have := hterm Sa Sb hAB
    simpa only [q0, Sa, Sb, Finset.mem_filter, Finset.mem_univ, true_and] using this
  · have := hterm Sb Sa hBA
    rw [abs_sub_comm] at this
    simp_rw [abs_sub_comm (if _ ∈ Sb then (1 : ℝ) else 0)] at this
    simpa only [q0, Sa, Sb, Finset.mem_filter, Finset.mem_univ, true_and] using this

private lemma q4 {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ∫ t in Set.Icc (0 : ℝ) 1,
      |(if t < x then (1 : ℝ) else 0) - (if t < y then (1 : ℝ) else 0)| = |x - y| := by
  have hord : ∀ u v : ℝ, u ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 → u ≤ v →
      ∫ t in Set.Icc (0 : ℝ) 1,
        |(if t < u then (1 : ℝ) else 0) - (if t < v then (1 : ℝ) else 0)| = v - u := by
    intro u v hu hv huv
    have hpt : (fun t : ℝ => |(if t < u then (1 : ℝ) else 0) - (if t < v then (1 : ℝ) else 0)|) =
        Set.indicator (Set.Ico u v) (fun _ => (1 : ℝ)) := by
      ext t
      by_cases htu : t < u
      · have htv : t < v := lt_of_lt_of_le htu huv
        have hnot : t ∉ Set.Ico u v := fun h => not_lt.mpr h.1 htu
        simp [htu, htv, hnot]
      · by_cases htv : t < v
        · have hmem : t ∈ Set.Ico u v := ⟨not_lt.mp htu, htv⟩
          simp [htu, htv, hmem]
        · have hnot : t ∉ Set.Ico u v := fun h => htv h.2
          simp [htu, htv, hnot]
    rw [hpt, MeasureTheory.integral_indicator measurableSet_Ico]
    simp only [MeasureTheory.integral_const, smul_eq_mul, mul_one,
      Measure.restrict_restrict measurableSet_Ico, Measure.real_def, Measure.restrict_apply_univ]
    have hinter : Set.Ico u v ∩ Set.Icc (0 : ℝ) 1 = Set.Ico u v := by
      apply Set.inter_eq_left.mpr
      intro t ht
      exact ⟨le_trans hu.1 ht.1, le_trans (le_of_lt ht.2) hv.2⟩
    rw [hinter, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)]
  rcases le_total x y with hxy | hyx
  · rw [hord x y hx hy hxy, abs_sub_comm, abs_of_nonneg (by linarith)]
  · simp_rw [abs_sub_comm (if _ < x then (1 : ℝ) else 0)]
    rw [hord y x hy hx hyx, abs_of_nonneg (by linarith)]

private lemma q5 {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ i, b i ∈ Set.Icc (0 : ℝ) 1) :
    (∑ i : Fin n, |a (Tuple.sort a i) - b (Tuple.sort b i)|) =
      ∫ t in Set.Icc (0 : ℝ) 1, |(q0 a t : ℝ) - (q0 b t : ℝ)| := by
  let a' : Fin n → ℝ := a ∘ Tuple.sort a
  let b' : Fin n → ℝ := b ∘ Tuple.sort b
  have ha' : Monotone a' := Tuple.monotone_sort a
  have hb' : Monotone b' := Tuple.monotone_sort b
  have heq : (fun t : ℝ => |(q0 a t : ℝ) - (q0 b t : ℝ)|) =
      fun t : ℝ => ∑ i : Fin n,
        |(if t < a' i then (1 : ℝ) else 0) - (if t < b' i then (1 : ℝ) else 0)| := by
    ext t
    rw [← q1 a (Tuple.sort a) t, ← q1 b (Tuple.sort b) t]
    exact q3 ha' hb' t
  rw [heq, MeasureTheory.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    exact (q4 (ha (Tuple.sort a i)) (hb (Tuple.sort b i))).symm
  · intro i _
    have hm1 : Measurable (fun t : ℝ => if t < a' i then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_Iio) measurable_const measurable_const
    have hm2 : Measurable (fun t : ℝ => if t < b' i then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_Iio) measurable_const measurable_const
    have hm : Measurable (fun t : ℝ =>
        |(if t < a' i then (1 : ℝ) else 0) - (if t < b' i then (1 : ℝ) else 0)|) :=
      (hm1.sub hm2).abs
    refine Integrable.of_bound hm.aestronglyMeasurable 2 (Eventually.of_forall (fun t => ?_))
    rw [Real.norm_eq_abs, abs_abs]
    split_ifs <;> norm_num

/-! ### Part 2: Binomial absolute difference & Fourier upper bound -/

private def q6 {n : ℕ} (p : ℝ) (S : Finset (Fin n)) : ℝ :=
  p ^ S.card * (1 - p) ^ (n - S.card)

private def q7 (n : ℕ) (p : ℝ) : ℝ :=
  ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
    |(S.card : ℝ) - (T.card : ℝ)| * q6 p S * q6 p T

private def q8 (n : ℕ) (p : ℝ) : ℝ :=
  ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
    (if S.card = T.card then (1 : ℝ) else 0) * q6 p S * q6 p T

private lemma q9 (s t : ℕ) (p : ℝ) :
    |(s : ℝ) - (t : ℝ)| * (1 - p) * (1 - p) +
    |((s + 1 : ℕ) : ℝ) - ((t + 1 : ℕ) : ℝ)| * p * p +
    |((s + 1 : ℕ) : ℝ) - (t : ℝ)| * p * (1 - p) +
    |(s : ℝ) - ((t + 1 : ℕ) : ℝ)| * (1 - p) * p =
    |(s : ℝ) - (t : ℝ)| + (if s = t then 2 * p * (1 - p) else 0) := by
  push_cast
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · have hne : s ≠ t := ne_of_lt hlt
    have hs1 : (s : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hs : (s : ℝ) ≤ (t : ℝ) := by linarith
    simp only [hne, ↓reduceIte, add_zero]
    rw [abs_of_nonpos (by linarith : (s : ℝ) - (t : ℝ) ≤ 0),
        abs_of_nonpos (by linarith : (s : ℝ) + 1 - ((t : ℝ) + 1) ≤ 0),
        abs_of_nonpos (by linarith : (s : ℝ) + 1 - (t : ℝ) ≤ 0),
        abs_of_nonpos (by linarith : (s : ℝ) - ((t : ℝ) + 1) ≤ 0)]
    ring
  · simp only [↓reduceIte, sub_self, abs_zero, zero_mul, zero_add]
    have h1 : (s : ℝ) + 1 - (s : ℝ) = 1 := by ring
    have h2 : (s : ℝ) - ((s : ℝ) + 1) = -1 := by ring
    rw [h1, h2, abs_one, abs_neg, abs_one]
    ring
  · have hne : s ≠ t := ne_of_gt hgt
    have ht1 : (t : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    have ht : (t : ℝ) ≤ (s : ℝ) := by linarith
    simp only [hne, ↓reduceIte, add_zero]
    rw [abs_of_nonneg (by linarith : 0 ≤ (s : ℝ) - (t : ℝ)),
        abs_of_nonneg (by linarith : 0 ≤ (s : ℝ) + 1 - ((t : ℝ) + 1)),
        abs_of_nonneg (by linarith : 0 ≤ (s : ℝ) + 1 - (t : ℝ)),
        abs_of_nonneg (by linarith : 0 ≤ (s : ℝ) - ((t : ℝ) + 1))]
    ring

private def q10 (n : ℕ) : Finset (Fin (n + 1)) ≃ Finset (Fin n) × Bool where
  toFun S :=
    (Finset.univ.filter (fun i : Fin n => i.castSucc ∈ S), decide (Fin.last n ∈ S))
  invFun P :=
    let base := P.1.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩
    if P.2 then insert (Fin.last n) base else base
  left_inv S := by
    ext x
    by_cases hx : x = Fin.last n
    · subst hx
      by_cases hmem : Fin.last n ∈ S
      · simp [hmem]
      · simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨i, _, hi⟩ => absurd hi (Fin.castSucc_ne_last i), False.elim⟩
    · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hx
      by_cases hmem : Fin.last n ∈ S <;>
        simp [hmem, Fin.castSucc_ne_last i]
  right_inv P := by
    rcases P with ⟨A, b⟩
    cases b
    · ext
      · simp
      · simp [Fin.castSucc_ne_last]
    · ext
      · simp [Fin.castSucc_ne_last]
      · simp

private lemma q11 (n : ℕ) (p : ℝ) (A : Finset (Fin n)) :
    q6 p ((q10 n).symm (A, false)) = q6 p A * (1 - p) := by
  have hcard : ((q10 n).symm (A, false)).card = A.card := by
    simp [q10]
  have hle : A.card ≤ n := by
    have := Finset.card_le_univ A
    simpa using this
  unfold q6
  rw [hcard, show n + 1 - A.card = (n - A.card) + 1 from by omega, pow_succ]
  ring

private lemma q12 (n : ℕ) (p : ℝ) (A : Finset (Fin n)) :
    q6 p ((q10 n).symm (A, true)) = q6 p A * p := by
  have hnot : Fin.last n ∉ A.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
    simp [Fin.castSucc_ne_last]
  have hcard : ((q10 n).symm (A, true)).card = A.card + 1 := by
    simp [q10, Finset.card_insert_of_notMem hnot]
  unfold q6
  rw [hcard, show n + 1 - (A.card + 1) = n - A.card from by omega, pow_succ]
  ring

private lemma q13 (n : ℕ) (A : Finset (Fin n)) :
    ((q10 n).symm (A, false)).card = A.card := by
  simp [q10]

private lemma q14 (n : ℕ) (A : Finset (Fin n)) :
    ((q10 n).symm (A, true)).card = A.card + 1 := by
  have hnot : Fin.last n ∉ A.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
    simp [Fin.castSucc_ne_last]
  simp [q10, Finset.card_insert_of_notMem hnot]

private lemma q15 (n : ℕ) (p : ℝ) :
    q7 (n + 1) p = q7 n p + 2 * p * (1 - p) * q8 n p := by
  unfold q7 q8
  rw [Fintype.sum_equiv (q10 n) _
    (fun P => ∑ T : Finset (Fin (n + 1)),
      |(((q10 n).symm P).card : ℝ) - (T.card : ℝ)| *
        q6 p ((q10 n).symm P) * q6 p T)
    (fun S => by simp)]
  have hinner_equiv : ∀ P : Finset (Fin n) × Bool,
      (∑ T : Finset (Fin (n + 1)),
        |(((q10 n).symm P).card : ℝ) - (T.card : ℝ)| *
          q6 p ((q10 n).symm P) * q6 p T) =
      ∑ Q : Finset (Fin n) × Bool,
        |(((q10 n).symm P).card : ℝ) - (((q10 n).symm Q).card : ℝ)| *
          q6 p ((q10 n).symm P) *
          q6 p ((q10 n).symm Q) := by
    intro P
    exact Fintype.sum_equiv (q10 n) _ _ (fun T => by simp)
  simp_rw [hinner_equiv]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool,
    q11, q12, q13, q14]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  -- Combine inner sums
  have hinner : ∀ S : Finset (Fin n),
      (∑ T : Finset (Fin n),
        (|((S.card + 1 : ℕ) : ℝ) - ((T.card + 1 : ℕ) : ℝ)| * (q6 p S * p) * (q6 p T * p) +
         |((S.card + 1 : ℕ) : ℝ) - (T.card : ℝ)| * (q6 p S * p) * (q6 p T * (1 - p)))) +
      (∑ T : Finset (Fin n),
        (|(S.card : ℝ) - ((T.card + 1 : ℕ) : ℝ)| * (q6 p S * (1 - p)) * (q6 p T * p) +
         |(S.card : ℝ) - (T.card : ℝ)| * (q6 p S * (1 - p)) * (q6 p T * (1 - p)))) =
      (∑ T : Finset (Fin n), |(S.card : ℝ) - (T.card : ℝ)| * q6 p S * q6 p T) +
      (∑ T : Finset (Fin n), 2 * p * (1 - p) *
        ((if S.card = T.card then (1 : ℝ) else 0) * q6 p S * q6 p T)) := by
    intro S
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro T _
    have h4 := q9 S.card T.card p
    have hfactor :
        (|((S.card + 1 : ℕ) : ℝ) - ((T.card + 1 : ℕ) : ℝ)| * (q6 p S * p) * (q6 p T * p) +
         |((S.card + 1 : ℕ) : ℝ) - (T.card : ℝ)| * (q6 p S * p) * (q6 p T * (1 - p))) +
        (|(S.card : ℝ) - ((T.card + 1 : ℕ) : ℝ)| * (q6 p S * (1 - p)) * (q6 p T * p) +
         |(S.card : ℝ) - (T.card : ℝ)| * (q6 p S * (1 - p)) * (q6 p T * (1 - p))) =
        (|(S.card : ℝ) - (T.card : ℝ)| * (1 - p) * (1 - p) +
         |((S.card + 1 : ℕ) : ℝ) - ((T.card + 1 : ℕ) : ℝ)| * p * p +
         |((S.card + 1 : ℕ) : ℝ) - (T.card : ℝ)| * p * (1 - p) +
         |(S.card : ℝ) - ((T.card + 1 : ℕ) : ℝ)| * (1 - p) * p) *
        (q6 p S * q6 p T) := by ring
    rw [hfactor, h4]
    split_ifs <;> ring
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  exact hinner S

private lemma q16 (p : ℝ) : q7 0 p = 0 := by
  simp [q7]

private lemma q17 (n : ℕ) (p : ℝ) :
    q7 n p = 2 * p * (1 - p) * ∑ k ∈ Finset.range n, q8 k p := by
  induction n with
  | zero => simp [q16]
  | succ n ih =>
    rw [q15, ih, Finset.sum_range_succ]
    ring

private lemma q18 (k : ℕ) (p : ℝ) :
    q8 k p = ∑ j ∈ Finset.range (k + 1),
      ((k.choose j : ℝ) * p ^ j * (1 - p) ^ (k - j)) ^ 2 := by
  unfold q8
  have hgroup : ∀ (f : ℕ → ℝ),
      ∑ S : Finset (Fin k), f S.card = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * f j := by
    intro f
    have hmaps : ∀ S ∈ (Finset.univ : Finset (Finset (Fin k))), S.card ∈ Finset.range (k + 1) := by
      intro S _
      rw [Finset.mem_range]
      have := Finset.card_le_univ S
      simp only [Fintype.card_fin] at this
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_congr rfl
    intro j _
    have hconst : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = j), f S.card =
        ((Finset.univ.filter (fun S : Finset (Fin k) => S.card = j)).card : ℝ) * f j := by
      rw [Finset.sum_congr rfl (fun S hS => by
        simp only [Finset.mem_filter] at hS; rw [hS.2])]
      simp [Finset.sum_const]
    rw [hconst]
    congr 1
    have hfilt : Finset.univ.filter (fun S : Finset (Fin k) => S.card = j) =
        Finset.powersetCard j (Finset.univ : Finset (Fin k)) := by
      ext S
      simp [Finset.mem_powersetCard]
    rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hinner : ∀ S : Finset (Fin k),
      ∑ T : Finset (Fin k),
        (if S.card = T.card then (1 : ℝ) else 0) * q6 p S * q6 p T =
      (k.choose S.card : ℝ) * (p ^ S.card * (1 - p) ^ (k - S.card)) ^ 2 := by
    intro S
    have h1 := hgroup (fun j => (if S.card = j then (1 : ℝ) else 0) * q6 p S *
      (p ^ j * (1 - p) ^ (k - j)))
    have h2 : ∑ T : Finset (Fin k),
        (if S.card = T.card then (1 : ℝ) else 0) * q6 p S * q6 p T =
        ∑ T : Finset (Fin k),
          (if S.card = T.card then (1 : ℝ) else 0) * q6 p S *
            (p ^ T.card * (1 - p) ^ (k - T.card)) := rfl
    rw [h2, h1, Finset.sum_eq_single S.card]
    · simp only [↓reduceIte, one_mul, q6]; ring
    · intro j _ hj; rw [if_neg hj.symm]; ring
    · intro hnot
      exfalso; apply hnot
      rw [Finset.mem_range]
      have := Finset.card_le_univ S
      simp only [Fintype.card_fin] at this
      omega
  simp_rw [hinner]
  rw [hgroup (fun j => (k.choose j : ℝ) * (p ^ j * (1 - p) ^ (k - j)) ^ 2)]
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma q19 (m : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp [intervalIntegral.integral_const]
  · simp only [hm, ↓reduceIte]
    have hmC : (Complex.I * (m : ℂ)) ≠ 0 := by
      apply mul_ne_zero Complex.I_ne_zero
      exact_mod_cast hm
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)) / (Complex.I * (m : ℂ)))
          (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) θ := by
      intro θ _
      have h1 : HasDerivAt (fun x : ℝ => Complex.I * (m : ℂ) * (x : ℂ)) (Complex.I * (m : ℂ)) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * (m : ℂ))
      have h2 := h1.cexp.div_const (Complex.I * (m : ℂ))
      simpa [mul_div_cancel_right₀ _ hmC] using h2
    have hint : IntervalIntegrable (fun θ : ℝ => Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)))
        volume 0 (2 * Real.pi) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h2pi : Complex.exp (Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have heq : Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [heq]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [h2pi]
    simp

private lemma q20 (k : ℕ) (p : ℝ) :
    q8 k p =
      (1 / (2 * Real.pi)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 - 4 * p * (1 - p) * Real.sin (θ / 2) ^ 2) ^ k := by
  have hcomplex :
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (((1 - 4 * p * (1 - p) * Real.sin (θ / 2) ^ 2) ^ k : ℝ) : ℂ) =
      (2 * Real.pi : ℂ) * (q8 k p : ℂ) := by
    have hpt : ∀ θ : ℝ,
        (((1 - 4 * p * (1 - p) * Real.sin (θ / 2) ^ 2) ^ k : ℝ) : ℂ) =
        ∑ j ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (k + 1),
          ((k.choose j : ℂ) * (k.choose l : ℂ) * (p : ℂ) ^ (j + l) *
            ((1 - p : ℝ) : ℂ) ^ ((k - j) + (k - l))) *
          Complex.exp (Complex.I * (((j : ℤ) - (l : ℤ)) : ℂ) * (θ : ℂ)) := by
      intro θ
      have hbase : ((1 - 4 * p * (1 - p) * Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) =
          ((p : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) + ((1 - p : ℝ) : ℂ)) *
          ((p : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ))) + ((1 - p : ℝ) : ℂ)) := by
        have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
          have := Real.cos_two_mul' (θ / 2)
          rw [show 2 * (θ / 2) = θ by ring] at this
          have hsc := Real.sin_sq_add_cos_sq (θ / 2)
          linarith
        have hsum_exp : Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ))) =
            2 * (Real.cos θ : ℂ) := by
          rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
              show -((θ : ℂ) * Complex.I) = -(θ : ℂ) * Complex.I by ring,
              Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
          push_cast
          ring
        have hmul_exp : Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-(Complex.I * (θ : ℂ))) = 1 := by
          rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
        have hL : ((p : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) + ((1 - p : ℝ) : ℂ)) *
            ((p : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ))) + ((1 - p : ℝ) : ℂ)) =
            (p : ℂ) ^ 2 * (Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-(Complex.I * (θ : ℂ)))) +
            (p : ℂ) * ((1 - p : ℝ) : ℂ) *
              (Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ)))) +
            ((1 - p : ℝ) : ℂ) ^ 2 := by ring
        rw [hL, hmul_exp, hsum_exp, hcos]
        push_cast
        ring
      rw [Complex.ofReal_pow, hbase, mul_pow, add_pow, add_pow, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      have hexp : (Complex.exp (Complex.I * (θ : ℂ))) ^ j *
          (Complex.exp (-(Complex.I * (θ : ℂ)))) ^ l =
          Complex.exp (Complex.I * (((j : ℤ) - (l : ℤ)) : ℂ) * (θ : ℂ)) := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [mul_pow, mul_pow]
      linear_combination
        ((p : ℂ) ^ j * ((1 - p : ℝ) : ℂ) ^ (k - j) * (k.choose j : ℂ) *
         ((p : ℂ) ^ l * ((1 - p : ℝ) : ℂ) ^ (k - l) * (k.choose l : ℂ))) * hexp
    simp_rw [hpt]
    rw [intervalIntegral.integral_finsetSum]
    · have hinner_int : ∀ j ∈ Finset.range (k + 1),
          (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ l ∈ Finset.range (k + 1),
            ((k.choose j : ℂ) * (k.choose l : ℂ) * (p : ℂ) ^ (j + l) *
              ((1 - p : ℝ) : ℂ) ^ ((k - j) + (k - l))) *
            Complex.exp (Complex.I * (((j : ℤ) - (l : ℤ)) : ℂ) * (θ : ℂ))) =
          ∑ l ∈ Finset.range (k + 1),
            ((k.choose j : ℂ) * (k.choose l : ℂ) * (p : ℂ) ^ (j + l) *
              ((1 - p : ℝ) : ℂ) ^ ((k - j) + (k - l))) *
            (if (j : ℤ) - (l : ℤ) = 0 then (2 * Real.pi : ℂ) else 0) := by
        intro j _
        rw [intervalIntegral.integral_finsetSum]
        · apply Finset.sum_congr rfl
          intro l _
          rw [intervalIntegral.integral_const_mul, ← Int.cast_sub, q19]
        · intro l _
          exact (continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
      rw [Finset.sum_congr rfl hinner_int, q18]
      push_cast
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_eq_single j]
      · simp only [sub_self, ↓reduceIte]
        rw [pow_add, pow_add]
        ring
      · intro l _ hlj
        have hne : (j : ℤ) - (l : ℤ) ≠ 0 := by omega
        simp [hne]
      · intro hnot; exact absurd hj hnot
    · intro j _
      exact (continuous_finsetSum _ fun l _ =>
        continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
  have hre := congrArg Complex.re hcomplex
  rw [intervalIntegral.integral_ofReal] at hre
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.re_ofNat] at hre
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [hre]
  field_simp

private lemma q21 {u s : ℝ} (_hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (n : ℕ) :
    u * ∑ k ∈ Finset.range n, (1 - u * s) ^ k ≤ ∑ k ∈ Finset.range n, (1 - s) ^ k := by
  by_cases hs : s = 0
  · subst hs
    simp only [mul_zero, sub_zero, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
    nlinarith
  · have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
    have hL : s * (u * ∑ k ∈ Finset.range n, (1 - u * s) ^ k) = 1 - (1 - u * s) ^ n := by
      have h1 := geom_sum_mul_neg (1 - u * s) n
      have heq : 1 - (1 - u * s) = u * s := by ring
      rw [heq] at h1
      linarith
    have hR : s * (∑ k ∈ Finset.range n, (1 - s) ^ k) = 1 - (1 - s) ^ n := by
      have h1 := geom_sum_mul_neg (1 - s) n
      have heq : 1 - (1 - s) = s := by ring
      rw [heq] at h1
      linarith
    have hbase : 1 - s ≤ 1 - u * s := by nlinarith
    have hpow : (1 - s) ^ n ≤ (1 - u * s) ^ n :=
      pow_le_pow_left₀ (by linarith) hbase n
    nlinarith

private lemma q22 (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    q7 n p ≤ q7 n (1 / 2) := by
  have hrep : ∀ q : ℝ,
      q7 n q = (1 / (4 * Real.pi)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (4 * q * (1 - q)) * ∑ k ∈ Finset.range n, (1 - (4 * q * (1 - q)) * Real.sin (θ / 2) ^ 2) ^ k := by
    intro q
    rw [q17]
    simp_rw [q20]
    rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum]
    · rw [intervalIntegral.integral_const_mul]
      ring
    · intro k _
      exact ((continuous_const.sub (continuous_const.mul
        ((Real.continuous_sin.comp (continuous_id.div_const 2)).pow 2))).pow k).intervalIntegrable _ _
  rw [hrep p, hrep (1 / 2)]
  have h4pi : 0 < 1 / (4 * Real.pi) := by positivity
  apply mul_le_mul_of_nonneg_left _ (le_of_lt h4pi)
  apply intervalIntegral.integral_mono_on (by positivity)
  · exact (continuous_const.mul (continuous_finsetSum _ fun k _ =>
      (continuous_const.sub (continuous_const.mul
        ((Real.continuous_sin.comp (continuous_id.div_const 2)).pow 2))).pow k)).intervalIntegrable _ _
  · exact (continuous_const.mul (continuous_finsetSum _ fun k _ =>
      (continuous_const.sub (continuous_const.mul
        ((Real.continuous_sin.comp (continuous_id.div_const 2)).pow 2))).pow k)).intervalIntegrable _ _
  · intro θ _
    have hu0 : 0 ≤ 4 * p * (1 - p) := by nlinarith
    have hu1 : 4 * p * (1 - p) ≤ 1 := by nlinarith [sq_nonneg (2 * p - 1)]
    have hs0 : 0 ≤ Real.sin (θ / 2) ^ 2 := sq_nonneg _
    have hs1 : Real.sin (θ / 2) ^ 2 ≤ 1 := by
      have := Real.sin_sq_add_cos_sq (θ / 2)
      nlinarith [sq_nonneg (Real.cos (θ / 2))]
    have hhalf : (4 * (1 / 2 : ℝ) * (1 - 1 / 2)) = 1 := by norm_num
    rw [hhalf, one_mul]
    simpa only [one_mul] using q21 hu0 hu1 hs0 hs1 n

private lemma q23 (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), k.choose j ^ 2 = (2 * k).choose k := by
  have h := Nat.add_choose_eq k k k
  rw [show k + k = 2 * k from by ring, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => k.choose i * k.choose j)] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [sq, Nat.choose_symm (by omega : j ≤ k)]

private lemma q24 (k : ℕ) :
    q8 k (1 / 2) = ((2 * k).choose k : ℝ) / (4 : ℝ) ^ k := by
  rw [q18]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      ((k.choose j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (k - j)) ^ 2 =
      ((k.choose j) ^ 2 : ℝ) / (4 : ℝ) ^ k := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hhalf : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
    rw [hhalf, mul_assoc, ← pow_add, show j + (k - j) = k from by omega, mul_pow]
    have h4 : ((1 / 2 : ℝ) ^ k) ^ 2 = 1 / (4 : ℝ) ^ k := by
      rw [← pow_mul, show k * 2 = 2 * k from mul_comm k 2, pow_mul,
          show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, one_div_pow]
    rw [h4]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  congr 1
  exact_mod_cast q23 k

private lemma q25 (m r : ℕ) :
    (r + 1) * (m + 1).choose (r + 1) = (m + 1) * m.choose r := by
  induction m generalizing r with
  | zero =>
    cases r with
    | zero => norm_num
    | succ r =>
      have : (1 : ℕ).choose (r + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [this]
  | succ m ih =>
    cases r with
    | zero => simp
    | succ r =>
      have h1 := ih (r + 1)
      have h2 := ih r
      have hA : (m + 2).choose (r + 2) = (m + 1).choose (r + 1) + (m + 1).choose (r + 2) :=
        Nat.choose_succ_succ (m + 1) (r + 1)
      have hB : (m + 1).choose (r + 1) = m.choose r + m.choose (r + 1) :=
        Nat.choose_succ_succ m r
      calc (r + 2) * (m + 2).choose (r + 2)
          = (r + 2) * ((m + 1).choose (r + 1) + (m + 1).choose (r + 2)) := by rw [hA]
        _ = (r + 1) * (m + 1).choose (r + 1) + (m + 1).choose (r + 1) +
            (r + 2) * (m + 1).choose (r + 2) := by ring
        _ = (m + 1) * m.choose r + (m + 1).choose (r + 1) + (m + 1) * m.choose (r + 1) := by
            rw [h2, h1]
        _ = (m + 1) * (m.choose r + m.choose (r + 1)) + (m + 1).choose (r + 1) := by ring
        _ = (m + 2) * (m + 1).choose (r + 1) := by rw [← hB]; ring

private lemma q26 (n : ℕ) :
    (n + 1) * (2 * (n + 1)).choose (n + 1) = 2 * (2 * n + 1) * (2 * n).choose n := by
  have hsym : (2 * n + 1).choose (n + 1) = (2 * n + 1).choose n := by
    rw [← Nat.choose_symm (by omega : n + 1 ≤ 2 * n + 1)]
    congr 1; omega
  have hpas : (2 * n + 2).choose (n + 1) = (2 * n + 1).choose n + (2 * n + 1).choose (n + 1) := by
    rw [Nat.choose_succ_succ]
  rw [hsym] at hpas
  have h3 := q25 (2 * n) n
  rw [hsym] at h3
  have hgoal : (n + 1) * (2 * n + 2).choose (n + 1) = 2 * (2 * n + 1) * (2 * n).choose n := by
    rw [hpas]
    linarith
  simpa [show 2 * (n + 1) = 2 * n + 2 from by ring] using hgoal

private lemma q27 (n : ℕ) :
    q7 n (1 / 2) = (n : ℝ) * ((2 * n).choose n : ℝ) / (4 : ℝ) ^ n := by
  induction n with
  | zero => simp [q16]
  | succ n ih =>
    rw [q15, ih, q24]
    have hstep : ((n + 1 : ℕ) : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ) =
        2 * (2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ) := by
      exact_mod_cast q26 n
    have h4 : (4 : ℝ) ^ (n + 1) = 4 * (4 : ℝ) ^ n := by rw [pow_succ]; ring
    have h4ne : (4 : ℝ) ^ n ≠ 0 := by positivity
    rw [h4]
    field_simp
    linarith

/-! ### Part 3: Measure-theoretic evaluation of `expectedSortedDiff` -/

private def q28 {n : ℕ} (t : ℝ) (S : Finset (Fin n)) : Set (Fin n → ℝ) :=
  Set.univ.pi (fun i : Fin n => if i ∈ S then Set.Ioi t else Set.Iic t)

private lemma q29 {n : ℕ} (t : ℝ) (S : Finset (Fin n)) :
    MeasurableSet (q28 t S) := by
  apply MeasurableSet.univ_pi
  intro i
  split_ifs
  · exact measurableSet_Ioi
  · exact measurableSet_Iic

private lemma q30 {n : ℕ} (t : ℝ) (S : Finset (Fin n)) (x : Fin n → ℝ) :
    x ∈ q28 t S ↔ Finset.univ.filter (fun i : Fin n => t < x i) = S := by
  constructor
  · intro hx
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hi := hx i (Set.mem_univ i)
    by_cases hS : i ∈ S
    · simp only [hS, ↓reduceIte, Set.mem_Ioi] at hi
      exact ⟨fun _ => hS, fun _ => hi⟩
    · simp only [hS, ↓reduceIte, Set.mem_Iic] at hi
      exact ⟨fun h => absurd h (not_lt.mpr hi), fun h => absurd h hS⟩
  · intro h i _
    rw [← h]
    by_cases hti : t < x i
    · simp [hti]
    · simp [hti, not_lt.mp hti]

private lemma q31 {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (t : ℝ) (S : Finset (Fin n)) :
    ((Measure.pi (fun _ : Fin n => μ)) (q28 t S)).toReal =
      q6 (μ (Set.Ioi t)).toReal S := by
  unfold q28
  rw [Measure.pi_pi, ENNReal.toReal_prod]
  set p : ℝ := (μ (Set.Ioi t)).toReal
  have hIic : (μ (Set.Iic t)).toReal = 1 - p := by
    have hcompl : Set.Iic t = (Set.Ioi t)ᶜ := by ext x; simp
    rw [hcompl, measure_compl measurableSet_Ioi (measure_ne_top μ _), measure_univ]
    rw [ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top, ENNReal.toReal_one]
  have hprod : ∏ i : Fin n, (μ (if i ∈ S then Set.Ioi t else Set.Iic t)).toReal =
      (∏ _i ∈ S, p) * (∏ _i ∈ Sᶜ, (1 - p)) := by
    rw [← Finset.prod_mul_prod_compl S]
    congr 1
    · apply Finset.prod_congr rfl; intro i hi; simp [hi, p]
    · apply Finset.prod_congr rfl
      intro i hi
      have hni : i ∉ S := Finset.mem_compl.mp hi
      simp [hni, hIic]
  rw [hprod, Finset.prod_const, Finset.prod_const, Finset.card_compl, Fintype.card_fin]
  rfl

private lemma q32 {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    (∫ ab : (Fin n → ℝ) × (Fin n → ℝ), |(q0 ab.1 t : ℝ) - (q0 ab.2 t : ℝ)|
      ∂((Measure.pi (fun _ : Fin n => μ)).prod (Measure.pi (fun _ : Fin n => μ)))) =
    q7 n (μ (Set.Ioi t)).toReal := by
  let ν : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => μ)
  have hpt : ∀ ab : (Fin n → ℝ) × (Fin n → ℝ),
      |(q0 ab.1 t : ℝ) - (q0 ab.2 t : ℝ)| =
      ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
        (q28 t S ×ˢ q28 t T).indicator (fun _ => |(S.card : ℝ) - (T.card : ℝ)|) ab := by
    intro ⟨a, b⟩
    set Sa := Finset.univ.filter (fun i : Fin n => t < a i)
    set Sb := Finset.univ.filter (fun i : Fin n => t < b i)
    rw [Finset.sum_eq_single Sa]
    · rw [Finset.sum_eq_single Sb]
      · have hmem : (a, b) ∈ q28 t Sa ×ˢ q28 t Sb :=
          ⟨(q30 t Sa a).mpr rfl, (q30 t Sb b).mpr rfl⟩
        simp [hmem, q0, Sa, Sb]
      · intro T _ hTS
        have hnot : (a, b) ∉ q28 t Sa ×ˢ q28 t T := fun h => hTS ((q30 t T b).mp h.2).symm
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro S _ hSS
      apply Finset.sum_eq_zero
      intro T _
      have hnot : (a, b) ∉ q28 t S ×ˢ q28 t T := fun h => hSS ((q30 t S a).mp h.1).symm
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hfun : (fun ab : (Fin n → ℝ) × (Fin n → ℝ) => |(q0 ab.1 t : ℝ) - (q0 ab.2 t : ℝ)|) =
      fun ab => ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
        (q28 t S ×ˢ q28 t T).indicator (fun _ => |(S.card : ℝ) - (T.card : ℝ)|) ab :=
    funext hpt
  rw [hfun, MeasureTheory.integral_finsetSum]
  · unfold q7
    apply Finset.sum_congr rfl
    intro S _
    rw [MeasureTheory.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro T _
      rw [MeasureTheory.integral_indicator ((q29 t S).prod (q29 t T))]
      simp only [MeasureTheory.integral_const, smul_eq_mul, Measure.real_def,
        Measure.restrict_apply_univ, Measure.prod_prod, ENNReal.toReal_mul, q31]
      ring
    · intro T _
      exact (integrable_const _).indicator ((q29 t S).prod (q29 t T))
  · intro S _
    apply integrable_finsetSum
    intro T _
    exact (integrable_const _).indicator ((q29 t S).prod (q29 t T))

private lemma q33 {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    ∀ᵐ x ∂(Measure.pi (fun _ : Fin n => μ)), ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro i
  have hnull : (Measure.pi (fun _ : Fin n => μ)) {x : Fin n → ℝ | x i ∉ Set.Icc (0 : ℝ) 1} = 0 := by
    have hbox : {x : Fin n → ℝ | x i ∉ Set.Icc (0 : ℝ) 1} =
        Set.univ.pi (fun j : Fin n => if j = i then (Set.Icc (0 : ℝ) 1)ᶜ else Set.univ) := by
      ext x
      simp only [Set.mem_univ_pi]
      constructor
      · intro hx j
        by_cases hj : j = i
        · subst hj; simpa using hx
        · simp [hj]
      · intro h
        have := h i
        simpa using this
    rw [hbox, Measure.pi_pi]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hsupp]
  exact measure_mono_null (fun x hx => hx) hnull

private lemma q34 {n : ℕ} (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    expectedSortedDiff n μ =
      ∫ t in Set.Icc (0 : ℝ) 1, q7 n (μ (Set.Ioi t)).toReal := by
  let ν : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => μ)
  let ν₂ : Measure ((Fin n → ℝ) × (Fin n → ℝ)) := ν.prod ν
  let vol01 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have : IsFiniteMeasure vol01 := by
    constructor
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hae1 : ∀ᵐ ab ∂ν₂, ∀ i : Fin n, ab.1 i ∈ Set.Icc (0 : ℝ) 1 := by
    have h := q33 (n := n) μ hsupp
    exact Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst h
  have hae2 : ∀ᵐ ab ∂ν₂, ∀ i : Fin n, ab.2 i ∈ Set.Icc (0 : ℝ) 1 := by
    have h := q33 (n := n) μ hsupp
    exact Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd h
  have hae : ∀ᵐ ab ∂ν₂,
      (∑ i : Fin n, |ab.1 (Tuple.sort ab.1 i) - ab.2 (Tuple.sort ab.2 i)|) =
      ∫ t in Set.Icc (0 : ℝ) 1, |(q0 ab.1 t : ℝ) - (q0 ab.2 t : ℝ)| := by
    filter_upwards [hae1, hae2] with ab h1 h2
    exact q5 h1 h2
  unfold expectedSortedDiff
  rw [MeasureTheory.integral_congr_ae hae]
  have hint : Integrable (Function.uncurry fun (ab : (Fin n → ℝ) × (Fin n → ℝ)) (t : ℝ) =>
      |(q0 ab.1 t : ℝ) - (q0 ab.2 t : ℝ)|) (ν₂.prod vol01) := by
    have hm_exceed : ∀ (proj : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ → Fin n → ℝ),
        (∀ i : Fin n, Measurable (fun p => proj p i)) →
        Measurable (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ => (q0 (proj p) p.2 : ℝ)) := by
      intro proj hproj
      have heq : (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ => (q0 (proj p) p.2 : ℝ)) =
          fun p => ∑ i : Fin n, if p.2 < proj p i then (1 : ℝ) else 0 := by
        ext p
        unfold q0
        rw [Finset.card_filter]
        simp
      rw [heq]
      apply Finset.measurable_sum
      intro i _
      have hset : MeasurableSet {p : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ | p.2 < proj p i} :=
        measurableSet_lt measurable_snd (hproj i)
      exact Measurable.ite hset measurable_const measurable_const
    have hm1 := hm_exceed (fun p => p.1.1) (fun i => (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))
    have hm2 := hm_exceed (fun p => p.1.2) (fun i => (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))
    have hm : Measurable (Function.uncurry fun (ab : (Fin n → ℝ) × (Fin n → ℝ)) (t : ℝ) =>
        |(q0 ab.1 t : ℝ) - (q0 ab.2 t : ℝ)|) := (hm1.sub hm2).abs
    refine Integrable.of_bound hm.aestronglyMeasurable (n : ℝ) (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry, Real.norm_eq_abs, abs_abs]
    have h1 : (q0 p.1.1 p.2 : ℝ) ≤ (n : ℝ) := by
      have : q0 p.1.1 p.2 ≤ n := by
        unfold q0
        simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin n => p.2 < p.1.1 i))
      exact_mod_cast this
    have h2 : (q0 p.1.2 p.2 : ℝ) ≤ (n : ℝ) := by
      have : q0 p.1.2 p.2 ≤ n := by
        unfold q0
        simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin n => p.2 < p.1.2 i))
      exact_mod_cast this
    have h10 : (0 : ℝ) ≤ q0 p.1.1 p.2 := Nat.cast_nonneg _
    have h20 : (0 : ℝ) ≤ q0 p.1.2 p.2 := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith
  rw [MeasureTheory.integral_integral_swap hint]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Icc
  intro t _
  exact q32 μ t

private lemma q35 : IsProbabilityMeasure berHalf := by
  constructor
  unfold berHalf
  simp [ENNReal.inv_two_add_inv_two]

private lemma q36 : berHalf (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  unfold berHalf
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Icc.compl]
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  simp [h0, h1]

private lemma q37 : IsProbabilityMeasure unif01 := by
  constructor
  unfold unif01
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

private lemma q38 : unif01 (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  unfold unif01
  rw [Measure.restrict_apply measurableSet_Icc.compl, Set.compl_inter_self, measure_empty]

private theorem q39 : type_of% @OMA.S_mo_301135.main := by
  have : IsProbabilityMeasure berHalf := q35
  have : IsProbabilityMeasure unif01 := q37
  have hber_eq : ∀ n : ℕ, expectedSortedDiff n berHalf =
      (n : ℝ) * ((2 * n).choose n : ℝ) / (4 : ℝ) ^ n := by
    intro n
    rw [q34 berHalf q36]
    have hae : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        q7 n (berHalf (Set.Ioi t)).toReal = q7 n (1 / 2) := by
      have h01 : volume ({(0 : ℝ), (1 : ℝ)} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
      have hmem : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), t ∈ Set.Ioo (0 : ℝ) 1 := by
        have hdiff : Set.Icc (0 : ℝ) 1 \ Set.Ioo (0 : ℝ) 1 ⊆ {(0 : ℝ), (1 : ℝ)} := by
          intro x ⟨hx1, hx2⟩
          simp only [Set.mem_Icc, Set.mem_Ioo, not_and_or, not_lt] at hx1 hx2
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          rcases hx2 with h | h <;> [left; right] <;> linarith
        have hnull : volume (Set.Icc (0 : ℝ) 1 \ Set.Ioo (0 : ℝ) 1) = 0 :=
          measure_mono_null hdiff h01
        have hae_not : ∀ᵐ t ∂volume, t ∉ Set.Icc (0 : ℝ) 1 \ Set.Ioo (0 : ℝ) 1 := by
          rw [ae_iff]
          simp only [not_not]
          exact hnull
        rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards [hae_not] with t ht hIcc
        by_contra hnot
        exact ht ⟨hIcc, hnot⟩
      filter_upwards [hmem] with t ht
      have hval : (berHalf (Set.Ioi t)).toReal = 1 / 2 := by
        unfold berHalf
        simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ measurableSet_Ioi]
        have h0 : (0 : ℝ) ∉ Set.Ioi t := not_lt.mpr (le_of_lt ht.1)
        have h1 : (1 : ℝ) ∈ Set.Ioi t := ht.2
        simp [h0, h1]
      rw [hval]
    rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_const, smul_eq_mul,
      Measure.real_def, Measure.restrict_apply_univ, Real.volume_Icc]
    simp only [sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]
    exact q27 n
  refine ⟨?_, ?_, ?_⟩
  · intro n μ _ hprob hsupp
    rw [q34 μ hsupp]
    have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        q7 n (μ (Set.Ioi t)).toReal ≤ (n : ℝ) * ((2 * n).choose n : ℝ) / (4 : ℝ) ^ n := by
      intro t _
      have hp0 : 0 ≤ (μ (Set.Ioi t)).toReal := ENNReal.toReal_nonneg
      have hp1 : (μ (Set.Ioi t)).toReal ≤ 1 := by
        rw [← ENNReal.toReal_one]
        exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
      rw [← q27 n]
      exact q22 n hp0 hp1
    have hint : IntegrableOn (fun t : ℝ => q7 n (μ (Set.Ioi t)).toReal) (Set.Icc (0 : ℝ) 1) := by
      have hm_p : Measurable (fun t : ℝ => (μ (Set.Ioi t)).toReal) := by
        have hanti : Antitone (fun t : ℝ => (μ (Set.Ioi t)).toReal) := by
          intro s t hst
          exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Set.Ioi_subset_Ioi hst))
        exact hanti.measurable
      have hm : Measurable (fun t : ℝ => q7 n (μ (Set.Ioi t)).toReal) := by
        unfold q7 q6
        refine Finset.measurable_sum _ fun S _ => Finset.measurable_sum _ fun T _ => ?_
        have hmW : ∀ U : Finset (Fin n), Measurable (fun t : ℝ =>
            (μ (Set.Ioi t)).toReal ^ U.card * (1 - (μ (Set.Ioi t)).toReal) ^ (n - U.card)) :=
          fun U => (hm_p.pow_const _).mul ((measurable_const.sub hm_p).pow_const _)
        exact (measurable_const.mul (hmW S)).mul (hmW T)
      have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
        constructor; rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top
      refine Integrable.of_bound hm.aestronglyMeasurable
        ((n : ℝ) * ((2 * n).choose n : ℝ) / (4 : ℝ) ^ n) ?_
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards with t ht
      have hnn : 0 ≤ q7 n (μ (Set.Ioi t)).toReal := by
        unfold q7 q6
        have hp0 : 0 ≤ (μ (Set.Ioi t)).toReal := ENNReal.toReal_nonneg
        have hp1 : (μ (Set.Ioi t)).toReal ≤ 1 := by
          rw [← ENNReal.toReal_one]
          exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
        apply Finset.sum_nonneg; intro S _
        apply Finset.sum_nonneg; intro T _
        have h1 : 0 ≤ (1 - (μ (Set.Ioi t)).toReal) := by linarith
        positivity
      rw [Real.norm_of_nonneg hnn]
      exact hbd t ht
    have hle := MeasureTheory.setIntegral_mono_on hint (integrableOn_const (by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) measurableSet_Icc hbd
    simpa [MeasureTheory.integral_const, Measure.real_def, Measure.restrict_apply_univ,
      Real.volume_Icc] using hle
  · intro n _
    exact hber_eq n
  · rw [hber_eq 1, q34 unif01 q38]
    have hbin1 : ∀ p : ℝ, q7 1 p = 2 * p * (1 - p) := by
      intro p
      rw [q15, q16]
      have h0 : q8 0 p = 1 := by
        unfold q8 q6
        have hu : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
          ext S
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact Subsingleton.elim S ∅
        rw [hu]
        simp
      rw [h0]; ring
    have hcongr : ∫ t in Set.Icc (0 : ℝ) 1, q7 1 (unif01 (Set.Ioi t)).toReal =
        ∫ t in (0 : ℝ)..(1 : ℝ), 2 * (1 - t) * t := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Icc
      intro t ht
      dsimp only
      rw [hbin1]
      have hu : (unif01 (Set.Ioi t)).toReal = 1 - t := by
        unfold unif01
        rw [Measure.restrict_apply measurableSet_Ioi]
        have hinter : Set.Ioi t ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc t 1 := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
          exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨h1, le_trans ht.1 (le_of_lt h1), h2⟩⟩
        rw [hinter, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith [ht.2])]
      rw [hu]; ring
    rw [hcongr]
    have hval : ∫ t in (0 : ℝ)..(1 : ℝ), 2 * (1 - t) * t = 1 / 3 := by
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun x : ℝ => x ^ 2 - (2 / 3 : ℝ) * x ^ 3) (2 * (1 - t) * t) t := by
        intro t _
        have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        have h2 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * t ^ 2) t := by
          simpa using hasDerivAt_pow 3 t
        have h3 := h1.sub (h2.const_mul (2 / 3 : ℝ))
        have hdeq : 2 * t - 2 / 3 * (3 * t ^ 2) = 2 * (1 - t) * t := by ring
        rw [← hdeq]
        exact h3
      have hcont : Continuous (fun x : ℝ => 2 * (1 - x) * x) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
      norm_num
    rw [hval]
    norm_num

end OMA.P_mo_301135

theorem OMA.solution : type_of% @OMA.S_mo_301135.main :=
  OMA.P_mo_301135.q39
