import OMAStatements.S_mo_403420

open MeasureTheory

namespace OMAAux403420

lemma mink {m n : ℕ} (hn : 0 < n) (A : Fin m → Fin n → ℝ) (b c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : 1 ≤ c ^ m * b ^ n) :
    ∃ (p : Fin m → ℤ) (q : Fin n → ℤ), (p, q) ≠ (0, 0) ∧
      ‖(fun j : Fin n => (q j : ℝ))‖ ≤ b ∧
      ‖Matrix.mulVec A (fun j => (q j : ℝ)) - (fun i => (p i : ℝ))‖ ≤ c := by
  classical
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inl ⟨0, hn⟩⟩
  let f : ((Fin n ⊕ Fin m) → ℝ) →ₗ[ℝ] ((Fin n ⊕ Fin m) → ℝ) :=
    { toFun := fun x => Sum.elim (fun j => x (Sum.inl j))
        (fun i => (∑ j, A i j * x (Sum.inl j)) - x (Sum.inr i))
      map_add' := by
        intro x y
        funext k
        cases k with
        | inl j => simp
        | inr i => simp [mul_add, Finset.sum_add_distrib]; ring
      map_smul' := by
        intro t x
        funext k
        cases k with
        | inl j => simp
        | inr i =>
          simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Sum.elim_inr]
          rw [mul_sub, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          ring }
  have hff : ∀ x, f (f x) = x := by
    intro x
    funext k
    cases k with
    | inl j => simp [f]
    | inr i => simp [f]
  have hdet : |LinearMap.det f| = 1 := by
    have h1 : f ∘ₗ f = LinearMap.id := by
      apply LinearMap.ext
      intro x
      exact hff x
    have h2 : LinearMap.det f * LinearMap.det f = 1 := by
      rw [← LinearMap.det_comp, h1, LinearMap.det_id]
    have h3 : |LinearMap.det f| * |LinearMap.det f| = 1 := by
      rw [← abs_mul, h2, abs_one]
    have h4 : 0 ≤ |LinearMap.det f| := abs_nonneg _
    nlinarith
  have hdet0 : LinearMap.det f ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hdet
    exact zero_ne_one hdet
  let r : (Fin n ⊕ Fin m) → ℝ := Sum.elim (fun _ => b) (fun _ => c)
  let B : Set ((Fin n ⊕ Fin m) → ℝ) := Set.Icc (-r) r
  let s : Set ((Fin n ⊕ Fin m) → ℝ) := f ⁻¹' B
  have hBvol : volume B = ENNReal.ofReal (2 * b) ^ n * ENNReal.ofReal (2 * c) ^ m := by
    simp only [B]
    rw [Real.volume_Icc_pi, Fintype.prod_sum_type]
    simp [r, two_mul]
  have hsvol : volume s = volume B := by
    have h1 := Measure.addHaar_preimage_linearMap (volume : Measure ((Fin n ⊕ Fin m) → ℝ)) hdet0 B
    rw [abs_inv, hdet, inv_one, ENNReal.ofReal_one, one_mul] at h1
    exact h1
  have fund := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin n ⊕ Fin m))
    (volume : Measure ((Fin n ⊕ Fin m) → ℝ))
  have hF : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin n ⊕ Fin m))) = 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun, volume_pi, Measure.pi_pi]
    simp
  have h_symm : ∀ v ∈ s, -v ∈ s := by
    intro v hv
    simp only [s, B, Set.mem_preimage, Set.mem_Icc, map_neg] at hv ⊢
    constructor
    · exact neg_le_neg hv.2
    · have := neg_le_neg hv.1
      simpa using this
  have h_conv : Convex ℝ s := (convex_Icc (-r) r).linear_preimage f
  have h_cpt : IsCompact s := by
    have h1 : s = f '' B := by
      ext x
      simp only [s, Set.mem_preimage, Set.mem_image]
      constructor
      · intro hx
        exact ⟨f x, hx, hff x⟩
      · rintro ⟨y, hy, rfl⟩
        rw [hff]
        exact hy
    rw [h1]
    exact (isCompact_Icc).image (LinearMap.continuous_of_finiteDimensional f)
  have hvol : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin n ⊕ Fin m))) *
      2 ^ Module.finrank ℝ ((Fin n ⊕ Fin m) → ℝ) ≤ volume s := by
    rw [hF, hsvol, hBvol, Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin, one_mul, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    have h2 : (2 : ENNReal) ^ (n + m) = ENNReal.ofReal (2 ^ (n + m)) := by
      rw [ENNReal.ofReal_pow (by norm_num)]; simp
    rw [h2]
    apply ENNReal.ofReal_le_ofReal
    have h3 : (0:ℝ) ≤ 2 ^ n * 2 ^ m := by positivity
    calc (2:ℝ) ^ (n + m) = 2 ^ n * 2 ^ m * 1 := by ring
      _ ≤ 2 ^ n * 2 ^ m * (c ^ m * b ^ n) := mul_le_mul_of_nonneg_left h h3
      _ = (2 * b) ^ n * (2 * c) ^ m := by ring
  have hcount : Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n ⊕ Fin m)))).toAddSubgroup := by
    change Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n ⊕ Fin m))))
    infer_instance
  have hdisc : DiscreteTopology (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n ⊕ Fin m)))).toAddSubgroup := by
    change DiscreteTopology (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n ⊕ Fin m))))
    infer_instance
  obtain ⟨x, hx0, hxs⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure fund h_symm h_conv h_cpt hvol
  have hint := ((Pi.basisFun ℝ (Fin n ⊕ Fin m)).mem_span_iff_repr_mem ℤ
    (x : (Fin n ⊕ Fin m) → ℝ)).mp x.2
  choose z hz using hint
  simp only [Pi.basisFun_repr, algebraMap_int_eq, eq_intCast] at hz
  simp only [s, B, Set.mem_preimage, Set.mem_Icc] at hxs
  refine ⟨fun i => z (Sum.inr i), fun j => z (Sum.inl j), ?_, ?_, ?_⟩
  · intro h0
    apply hx0
    apply Subtype.ext
    funext k
    cases k with
    | inl j =>
      have := congrArg (fun pq => pq.2 j) h0
      simp at this
      simp [← hz, this]
    | inr i =>
      have := congrArg (fun pq => pq.1 i) h0
      simp at this
      simp [← hz, this]
  · rw [pi_norm_le_iff_of_nonneg hb]
    intro j
    have h1 := hxs.1 (Sum.inl j)
    have h2 := hxs.2 (Sum.inl j)
    simp [f, r] at h1 h2
    rw [Real.norm_eq_abs, abs_le, hz]
    exact ⟨h1, h2⟩
  · rw [pi_norm_le_iff_of_nonneg hc]
    intro i
    have h1 := hxs.1 (Sum.inr i)
    have h2 := hxs.2 (Sum.inr i)
    simp [f, r] at h1 h2
    rw [Real.norm_eq_abs, abs_le]
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, hz]
    constructor <;> linarith

lemma level_null {m n : ℕ} (v : Fin n → ℝ) (hv : v ≠ 0) (i : Fin m) (y : ℝ) :
    volume {A : Fin m → Fin n → ℝ | Matrix.mulVec A v i = y} = 0 := by
  classical
  let f : (Fin m → Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun A => ∑ j, A i j * v j
      map_add' := by intro A B; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro t A; simp [Finset.mul_sum, mul_assoc] }
  have hfA : ∀ A : Fin m → Fin n → ℝ, Matrix.mulVec A v i = f A := by
    intro A; rfl
  obtain ⟨j0, hj0⟩ : ∃ j0, v j0 ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hv (funext hcon)
  have hker : LinearMap.ker f ≠ ⊤ := by
    intro htop
    have hmem : (Pi.single i (Pi.single j0 (1:ℝ)) : Fin m → Fin n → ℝ) ∈ LinearMap.ker f := by
      rw [htop]; trivial
    rw [LinearMap.mem_ker] at hmem
    simp [f, Pi.single_apply] at hmem
    exact hj0 hmem
  by_cases hne : {A : Fin m → Fin n → ℝ | Matrix.mulVec A v i = y}.Nonempty
  · obtain ⟨A0, hA0⟩ := hne
    have hsub : {A : Fin m → Fin n → ℝ | Matrix.mulVec A v i = y} ⊆
        (fun A => -A0 + A) ⁻¹' (LinearMap.ker f : Set (Fin m → Fin n → ℝ)) := by
      intro A hA
      simp only [Set.mem_setOf_eq] at hA hA0
      simp only [Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, map_add, map_neg]
      rw [← hfA, ← hfA, hA, hA0]
      ring
    apply measure_mono_null hsub
    rw [measure_preimage_add]
    exact Measure.addHaar_submodule volume _ hker
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    exact measure_empty

lemma gen_null {m n : ℕ} (hm : 0 < m) (v : Fin n → ℝ) (hv : v ≠ 0) (i : Fin m) (p : ℝ) (k : ℕ) :
    ∀ᵐ (A : Fin m → Fin n → ℝ) ∂(volume : Measure (Fin m → Fin n → ℝ)),
      |Matrix.mulVec A v i - p| ^ m * (k : ℝ) ^ n ≠ 1 := by
  rw [ae_iff]
  simp only [ne_eq, not_not]
  by_cases hne : {A : Fin m → Fin n → ℝ | |Matrix.mulVec A v i - p| ^ m * (k : ℝ) ^ n = 1}.Nonempty
  · obtain ⟨A0, hA0⟩ := hne
    simp only [Set.mem_setOf_eq] at hA0
    obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ^ m * (k : ℝ) ^ n = 1 := ⟨_, abs_nonneg _, hA0⟩
    have hsub : {A : Fin m → Fin n → ℝ | |Matrix.mulVec A v i - p| ^ m * (k : ℝ) ^ n = 1} ⊆
        {A | Matrix.mulVec A v i = p + r} ∪ {A | Matrix.mulVec A v i = p - r} := by
      intro A hA
      simp only [Set.mem_setOf_eq] at hA
      have hk : (k : ℝ) ^ n ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hA; exact zero_ne_one hA
      have h1 : |Matrix.mulVec A v i - p| ^ m = r ^ m := by
        apply mul_right_cancel₀ hk
        rw [hA, hr]
      have h2 : |Matrix.mulVec A v i - p| = r := by
        rwa [pow_left_inj₀ (abs_nonneg _) hr0 hm.ne'] at h1
      rcases (abs_eq hr0).mp h2 with h3 | h3
      · left; simp only [Set.mem_setOf_eq]; linarith
      · right; simp only [Set.mem_setOf_eq]; linarith
    apply measure_mono_null hsub
    apply measure_union_null
    · exact level_null v hv i _
    · exact level_null v hv i _
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]; exact measure_empty

lemma gen_ae {m n : ℕ} (hm : 0 < m) :
    ∀ᵐ (A : Fin m → Fin n → ℝ) ∂(volume : Measure (Fin m → Fin n → ℝ)),
      ∀ (q : Fin n → ℤ), q ≠ 0 → ∀ (p : ℤ) (i : Fin m) (k : ℕ),
        |Matrix.mulVec A (fun j => (q j : ℝ)) i - p| ^ m * (k : ℝ) ^ n ≠ 1 := by
  rw [ae_all_iff]
  intro q
  by_cases hq : q = 0
  · exact Filter.Eventually.of_forall (fun A h => absurd hq h)
  · have hv : (fun j => (q j : ℝ)) ≠ 0 := by
      intro h0
      apply hq
      funext j
      have := congrFun h0 j
      simpa using this
    have h1 : ∀ᵐ (A : Fin m → Fin n → ℝ) ∂(volume : Measure (Fin m → Fin n → ℝ)), ∀ (p : ℤ) (i : Fin m) (k : ℕ),
        |Matrix.mulVec A (fun j => (q j : ℝ)) i - p| ^ m * (k : ℝ) ^ n ≠ 1 := by
      rw [ae_all_iff]; intro p
      rw [ae_all_iff]; intro i
      rw [ae_all_iff]; intro k
      exact gen_null hm _ hv i (p : ℝ) k
    filter_upwards [h1] with A hA
    intro _
    exact hA

lemma norm_eq_abs_some {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ) : ∃ i, ‖x‖ = |x i| := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨i, hi⟩ := Finite.exists_max (fun i => |x i|)
  refine ⟨i, le_antisymm ?_ ?_⟩
  · rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
    intro j
    rw [Real.norm_eq_abs]
    exact hi j
  · have := norm_le_pi_norm x i
    rwa [Real.norm_eq_abs] at this

lemma key {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (A : Fin m → Fin n → ℝ)
    (hA : ∀ (q : Fin n → ℤ), q ≠ 0 → ∀ (p : ℤ) (i : Fin m) (k : ℕ),
        |Matrix.mulVec A (fun j => (q j : ℝ)) i - p| ^ m * (k : ℝ) ^ n ≠ 1)
    (Q : ℕ) (hQ : 1 ≤ Q) :
    ∃ (p : Fin m → ℤ) (q : Fin n → ℤ), (p, q) ≠ (0, 0) ∧
      ‖(fun j : Fin n => (q j : ℝ))‖ ≤ Q ∧
      ‖Matrix.mulVec A (fun j => (q j : ℝ)) - (fun i => (p i : ℝ))‖ ^ m *
        ((Q : ℝ) + 1) ^ n < 1 := by
  classical
  by_contra H
  push_neg at H
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hK2 : (2 : ℝ) ≤ ((Q : ℝ) + 1) ^ n := by
    calc (2 : ℝ) ≤ (Q : ℝ) + 1 := by linarith
      _ ≤ ((Q : ℝ) + 1) ^ n := le_self_pow₀ (by linarith) hn.ne'
  have hstrict : ∀ (p : Fin m → ℤ) (q : Fin n → ℤ), (p, q) ≠ (0, 0) →
      ‖(fun j : Fin n => (q j : ℝ))‖ ≤ Q →
      1 < ‖Matrix.mulVec A (fun j => (q j : ℝ)) - (fun i => (p i : ℝ))‖ ^ m *
        ((Q : ℝ) + 1) ^ n := by
    intro p q hpq hq
    have h1 := H p q hpq hq
    rcases lt_or_eq_of_le h1 with h2 | h2
    · exact h2
    · exfalso
      by_cases hq0 : q = 0
      · have hp0 : p ≠ 0 := by
          intro hp; apply hpq; rw [hp, hq0]
        obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
          by_contra hcon; push_neg at hcon; exact hp0 (funext hcon)
        have hge : 1 ≤ ‖Matrix.mulVec A (fun j => (q j : ℝ)) - (fun i => (p i : ℝ))‖ := by
          have h3 := norm_le_pi_norm (Matrix.mulVec A (fun j => (q j : ℝ)) - (fun i => (p i : ℝ))) i
          have h4 : Matrix.mulVec A (fun j => (q j : ℝ)) = 0 := by
            rw [hq0]
            funext i'
            simp [Matrix.mulVec, dotProduct]
          rw [h4] at h3 ⊢
          simp only [Pi.sub_apply, Pi.zero_apply, zero_sub, norm_neg, Real.norm_eq_abs] at h3 ⊢
          have h5 : (1 : ℝ) ≤ |((p i : ℤ) : ℝ)| := by
            rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hi
          linarith
        have h6 : 1 ≤ ‖Matrix.mulVec A (fun j => (q j : ℝ)) - (fun i => (p i : ℝ))‖ ^ m :=
          one_le_pow₀ hge
        nlinarith
      · obtain ⟨i, hi⟩ := norm_eq_abs_some hm
          (Matrix.mulVec A (fun j => (q j : ℝ)) - (fun i => (p i : ℝ)))
        apply hA q hq0 (p i) i (Q + 1)
        rw [hi] at h2
        simp only [Pi.sub_apply] at h2
        push_cast
        exact h2.symm
  let S : Set ((Fin m → ℤ) × (Fin n → ℤ)) := {pq | pq ≠ (0, 0) ∧
      ‖(fun j : Fin n => (pq.2 j : ℝ))‖ ≤ Q ∧
      ‖Matrix.mulVec A (fun j => (pq.2 j : ℝ)) - (fun i => (pq.1 i : ℝ))‖ ≤ 1}
  have hpb : ∀ (p : Fin m → ℤ) (q : Fin n → ℤ), ‖(fun j : Fin n => (q j : ℝ))‖ ≤ Q →
      ‖Matrix.mulVec A (fun j => (q j : ℝ)) - (fun i => (p i : ℝ))‖ ≤ 1 →
      ∀ i, |(p i : ℝ)| ≤ ∑ j, |A i j| * (Q : ℝ) + 1 := by
    intro p q hq hx i
    have hqj : ∀ j, |(q j : ℝ)| ≤ Q := by
      intro j
      have := (norm_le_pi_norm (fun j => (q j : ℝ)) j).trans hq
      rwa [Real.norm_eq_abs] at this
    have h1 := (norm_le_pi_norm (Matrix.mulVec A (fun j => (q j : ℝ)) - (fun i => (p i : ℝ))) i).trans hx
    simp only [Pi.sub_apply, Real.norm_eq_abs] at h1
    have h2 : |Matrix.mulVec A (fun j => (q j : ℝ)) i| ≤ ∑ j, |A i j| * (Q : ℝ) := by
      simp only [Matrix.mulVec, dotProduct]
      calc |∑ j, A i j * (q j : ℝ)| ≤ ∑ j, |A i j * (q j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, |A i j| * (Q : ℝ) := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hqj j) (abs_nonneg _)
    have : (p i : ℝ) = Matrix.mulVec A (fun j => (q j : ℝ)) i -
        (Matrix.mulVec A (fun j => (q j : ℝ)) i - p i) := by ring
    rw [this]
    calc _ ≤ |Matrix.mulVec A (fun j => (q j : ℝ)) i| +
          |Matrix.mulVec A (fun j => (q j : ℝ)) i - p i| := abs_sub _ _
      _ ≤ _ := by linarith
  have hSfin : S.Finite := by
    let C : Fin m → ℤ := fun i => ⌈∑ j, |A i j| * (Q : ℝ) + 1⌉
    let D : Fin n → ℤ := fun _ => (Q : ℤ)
    apply ((Set.finite_Icc (-C) C).prod (Set.finite_Icc (-D) D)).subset
    rintro ⟨p, q⟩ ⟨_, hq, hx⟩
    have hqj : ∀ j, |(q j : ℝ)| ≤ Q := by
      intro j
      have := (norm_le_pi_norm (fun j => (q j : ℝ)) j).trans hq
      rwa [Real.norm_eq_abs] at this
    have hpi := hpb p q hq hx
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro i
      have h3 := hpi i
      have h4 := Int.le_ceil (∑ j, |A i j| * (Q : ℝ) + 1)
      have h5 := neg_abs_le (p i : ℝ)
      have h6 : ((-(C i) : ℤ) : ℝ) ≤ (p i : ℝ) := by
        simp only [C]
        push_cast
        linarith
      exact_mod_cast h6
    · intro i
      have h3 := hpi i
      have h4 := Int.le_ceil (∑ j, |A i j| * (Q : ℝ) + 1)
      have h5 := le_abs_self (p i : ℝ)
      have h6 : (p i : ℝ) ≤ ((C i : ℤ) : ℝ) := by
        simp only [C]
        linarith
      exact_mod_cast h6
    · intro j
      have h1 := neg_abs_le (q j : ℝ)
      have h2 := hqj j
      have h3 : ((-(D j) : ℤ) : ℝ) ≤ (q j : ℝ) := by simp only [D]; push_cast; linarith
      exact_mod_cast h3
    · intro j
      have h1 := le_abs_self (q j : ℝ)
      have h2 := hqj j
      have h3 : (q j : ℝ) ≤ ((D j : ℤ) : ℝ) := by simp only [D]; push_cast; linarith
      exact_mod_cast h3
  have hposof : ∀ y : ℝ, 0 ≤ y → 1 < y ^ m * ((Q : ℝ) + 1) ^ n → 0 < y := by
    intro y hy h
    rcases lt_or_eq_of_le hy with h1 | h1
    · exact h1
    · rw [← h1, zero_pow hm.ne', zero_mul] at h
      linarith
  obtain ⟨δ, hδ0, hδ1, hδK, hδS⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 1 < δ ^ m * ((Q : ℝ) + 1) ^ n ∧
      ∀ pq ∈ S, δ ≤ ‖Matrix.mulVec A (fun j => (pq.2 j : ℝ)) - (fun i => (pq.1 i : ℝ))‖ := by
    by_cases hSne : S.Nonempty
    · obtain ⟨a, haS, hamin⟩ := Set.exists_min_image S
        (fun pq => ‖Matrix.mulVec A (fun j => (pq.2 j : ℝ)) - (fun i => (pq.1 i : ℝ))‖) hSfin hSne
      have ha := hstrict a.1 a.2 haS.1 haS.2.1
      have hapos := hposof _ (norm_nonneg _) ha
      refine ⟨min 1 ‖Matrix.mulVec A (fun j => (a.2 j : ℝ)) - (fun i => (a.1 i : ℝ))‖,
        lt_min one_pos hapos, min_le_left _ _, ?_,
        fun pq hpq => (min_le_right _ _).trans (hamin pq hpq)⟩
      rcases min_cases (1 : ℝ) ‖Matrix.mulVec A (fun j => (a.2 j : ℝ)) - (fun i => (a.1 i : ℝ))‖
        with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1, one_pow, one_mul]; linarith
      · rw [h1]; exact ha
    · refine ⟨1, one_pos, le_refl _, ?_, fun pq hpq => absurd ⟨pq, hpq⟩ hSne⟩
      rw [one_pow, one_mul]; linarith
  set M := δ ^ m * ((Q : ℝ) + 1) ^ n with hM
  have hev : ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Iio 1), (1 < t ^ (m + n) * M ∧ 0 < t) ∧ t < 1 := by
    have h1 : Filter.Tendsto (fun t : ℝ => t ^ (m + n) * M) (nhds 1) (nhds (1 ^ (m + n) * M)) :=
      ((continuous_pow (m + n)).mul continuous_const).tendsto 1
    rw [one_pow, one_mul] at h1
    have h2 := h1.eventually (eventually_gt_nhds hδK)
    have h3 : ∀ᶠ t in nhds (1 : ℝ), 0 < t := eventually_gt_nhds one_pos
    have h4 : ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Iio 1), t < 1 :=
      eventually_nhdsWithin_of_forall (fun t ht => ht)
    exact ((h2.and h3).filter_mono nhdsWithin_le_nhds).and h4
  obtain ⟨t, ⟨ht1, ht0⟩, ht2⟩ := hev.exists
  have hQpos : (0 : ℝ) < (Q : ℝ) + 1 := by linarith
  obtain ⟨p, q, hpq, hqb, hxc⟩ := mink hn A ((Q + 1) * t) (δ * t) (by positivity) (by positivity)
    (by
      have : (δ * t) ^ m * (((Q : ℝ) + 1) * t) ^ n = t ^ (m + n) * M := by
        rw [mul_pow, mul_pow, hM, pow_add]; ring
      rw [this]; exact ht1.le)
  have hqQ : ‖(fun j : Fin n => (q j : ℝ))‖ ≤ Q := by
    rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg Q)]
    intro j
    have h1 : ‖(q j : ℝ)‖ ≤ (Q + 1) * t := (norm_le_pi_norm (fun j => (q j : ℝ)) j).trans hqb
    have hb : ((Q : ℝ) + 1) * t < (Q : ℝ) + 1 := by nlinarith
    show ‖(q j : ℝ)‖ ≤ Q
    rw [Real.norm_eq_abs, ← Int.cast_abs] at h1 ⊢
    have h2 : ((|q j| : ℤ) : ℝ) < ((Q : ℤ) : ℝ) + 1 := by rw [Int.cast_natCast]; linarith
    have h3 : |q j| < (Q : ℤ) + 1 := by exact_mod_cast h2
    have h4 : |q j| ≤ (Q : ℤ) := by omega
    exact_mod_cast h4
  have hct : δ * t < δ := by nlinarith
  have hmem : (p, q) ∈ S := ⟨hpq, hqQ, by linarith⟩
  have := hδS (p, q) hmem
  simp only at this
  linarith

end OMAAux403420

theorem OMA.solution : type_of% @OMA.S_mo_403420.main := by
  intro m n hm hn _
  filter_upwards [OMAAux403420.gen_ae (n := n) hm] with A hA
  refine ⟨2 ^ n, ?_⟩
  intro T hT
  have hT1 : (1 : ℝ) < T := lt_of_lt_of_le (one_lt_pow₀ (by norm_num) hn.ne') hT
  classical
  have hex : ∃ k : ℕ, T ≤ (k : ℝ) ^ n := by
    obtain ⟨k, hk⟩ := exists_nat_ge T
    refine ⟨k, hk.trans ?_⟩
    have hk1 : (1 : ℝ) ≤ k := by linarith
    exact le_self_pow₀ hk1 hn.ne'
  have hK : T ≤ ((Nat.find hex : ℕ) : ℝ) ^ n := Nat.find_spec hex
  have hK2 : 2 ≤ Nat.find hex := by
    by_contra hlt
    push_neg at hlt
    have h1 : ((Nat.find hex : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : Nat.find hex ≤ 1)
    have h0 : ((Nat.find hex : ℕ) : ℝ) ^ n ≤ 1 := pow_le_one₀ (Nat.cast_nonneg _) h1
    linarith
  have hQ : ((Nat.find hex - 1 : ℕ) : ℝ) ^ n < T := by
    have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    push_neg at this
    exact this
  obtain ⟨p, q, hpq, hq, hx⟩ := OMAAux403420.key hm hn A hA (Nat.find hex - 1) (by omega)
  have hcast : ((Nat.find hex - 1 : ℕ) : ℝ) + 1 = ((Nat.find hex : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast] at hx
  refine ⟨p, q, hpq, ?_, ?_⟩
  · have hT0 : 0 < T := by linarith
    rw [lt_div_iff₀ hT0]
    have h1 : 0 ≤ ‖Matrix.mulVec A (fun j => (q j : ℝ)) - (fun i => (p i : ℝ))‖ ^ m := by
      positivity
    have := mul_le_mul_of_nonneg_left hK h1
    linarith
  · calc ‖(fun j : Fin n => (q j : ℝ))‖ ^ n ≤ ((Nat.find hex - 1 : ℕ) : ℝ) ^ n :=
          pow_le_pow_left₀ (norm_nonneg _) hq n
      _ < T := hQ
