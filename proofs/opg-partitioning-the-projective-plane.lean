import OMAStatements.S_opg_partitioning_the_projective_plane

open OMA.S_opg_partitioning_the_projective_plane

namespace OPGPartitionProjectivePlane

private abbrev E := EuclideanSpace ℝ (Fin 3)

private def S2 : Set E := {v : E | ‖v‖ = 1}

private lemma inner_eq (u v : E) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_sq_eq (u : E) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]
  ring

private lemma inner_self_of_mem_S2 {u : E} (hu : u ∈ S2) : inner ℝ u u = 1 := by
  rw [real_inner_self_eq_norm_sq, hu, one_pow]

private lemma neg_mem_S2 {u : E} (hu : u ∈ S2) : -u ∈ S2 := by
  simpa [S2] using hu

private lemma ne_zero_of_mem_S2 {u : E} (hu : u ∈ S2) : u ≠ 0 := by
  intro h
  have : ‖u‖ = 0 := by simp [h]
  rw [hu] at this
  norm_num at this

private noncomputable def cross3 (u v : E) : E :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

private lemma cross3_apply_0 (u v : E) : cross3 u v 0 = u 1 * v 2 - u 2 * v 1 := rfl
private lemma cross3_apply_1 (u v : E) : cross3 u v 1 = u 2 * v 0 - u 0 * v 2 := rfl
private lemma cross3_apply_2 (u v : E) : cross3 u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

private lemma inner_cross3_left (u v : E) : inner ℝ (cross3 u v) u = 0 := by
  rw [inner_eq, cross3_apply_0, cross3_apply_1, cross3_apply_2]
  ring

private lemma inner_cross3_right (u v : E) : inner ℝ (cross3 u v) v = 0 := by
  rw [inner_eq, cross3_apply_0, cross3_apply_1, cross3_apply_2]
  ring

private lemma norm_sq_cross3 (u v : E) :
    ‖cross3 u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - (inner ℝ u v) ^ 2 := by
  rw [norm_sq_eq, norm_sq_eq, norm_sq_eq, inner_eq,
    cross3_apply_0, cross3_apply_1, cross3_apply_2]
  ring

private lemma cross3_mem_S2 {u v : E} (hu : u ∈ S2) (hv : v ∈ S2)
    (huv : inner ℝ u v = 0) : cross3 u v ∈ S2 := by
  have hsq : ‖cross3 u v‖ ^ 2 = 1 := by
    rw [norm_sq_cross3, hu, hv, huv]
    norm_num
  have hnn : 0 ≤ ‖cross3 u v‖ := norm_nonneg _
  change ‖cross3 u v‖ = 1
  nlinarith

private lemma orthonormal_triple {e₀ e₁ e₂ : E}
    (h0 : e₀ ∈ S2) (h1 : e₁ ∈ S2) (h2 : e₂ ∈ S2)
    (h01 : inner ℝ e₀ e₁ = 0) (h02 : inner ℝ e₀ e₂ = 0) (h12 : inner ℝ e₁ e₂ = 0) :
    Orthonormal ℝ ![e₀, e₁, e₂] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, ↓reduceIte, Fin.isValue]
  · exact inner_self_of_mem_S2 h0
  · exact h01
  · exact h02
  · rw [real_inner_comm]; exact h01
  · exact inner_self_of_mem_S2 h1
  · exact h12
  · rw [real_inner_comm]; exact h02
  · rw [real_inner_comm]; exact h12
  · exact inner_self_of_mem_S2 h2

private noncomputable def obOfTriple {e₀ e₁ e₂ : E}
    (h0 : e₀ ∈ S2) (h1 : e₁ ∈ S2) (h2 : e₂ ∈ S2)
    (h01 : inner ℝ e₀ e₁ = 0) (h02 : inner ℝ e₀ e₂ = 0) (h12 : inner ℝ e₁ e₂ = 0) :
    OrthonormalBasis (Fin 3) ℝ E :=
  (basisOfOrthonormalOfCardEqFinrank (orthonormal_triple h0 h1 h2 h01 h02 h12)
    (by simp [E])).toOrthonormalBasis (by
    rw [coe_basisOfOrthonormalOfCardEqFinrank]
    exact orthonormal_triple h0 h1 h2 h01 h02 h12)

private lemma obOfTriple_apply {e₀ e₁ e₂ : E}
    (h0 : e₀ ∈ S2) (h1 : e₁ ∈ S2) (h2 : e₂ ∈ S2)
    (h01 : inner ℝ e₀ e₁ = 0) (h02 : inner ℝ e₀ e₂ = 0) (h12 : inner ℝ e₁ e₂ = 0) :
    obOfTriple h0 h1 h2 h01 h02 h12 0 = e₀ ∧
    obOfTriple h0 h1 h2 h01 h02 h12 1 = e₁ ∧
    obOfTriple h0 h1 h2 h01 h02 h12 2 = e₂ := by
  simp [obOfTriple, coe_basisOfOrthonormalOfCardEqFinrank]

private lemma expand_triple {e₀ e₁ e₂ : E}
    (h0 : e₀ ∈ S2) (h1 : e₁ ∈ S2) (h2 : e₂ ∈ S2)
    (h01 : inner ℝ e₀ e₁ = 0) (h02 : inner ℝ e₀ e₂ = 0) (h12 : inner ℝ e₁ e₂ = 0) (x : E) :
    x = inner ℝ e₀ x • e₀ + inner ℝ e₁ x • e₁ + inner ℝ e₂ x • e₂ := by
  let b := obOfTriple h0 h1 h2 h01 h02 h12
  have hb := obOfTriple_apply h0 h1 h2 h01 h02 h12
  have hx := (b.sum_repr' x).symm
  rw [Fin.sum_univ_three] at hx
  simpa [b, hb.1, hb.2.1, hb.2.2, add_assoc] using hx

private lemma inner_expand_triple {e₀ e₁ e₂ : E}
    (h0 : e₀ ∈ S2) (h1 : e₁ ∈ S2) (h2 : e₂ ∈ S2)
    (h01 : inner ℝ e₀ e₁ = 0) (h02 : inner ℝ e₀ e₂ = 0) (h12 : inner ℝ e₁ e₂ = 0) (x y : E) :
    inner ℝ x y =
      inner ℝ e₀ x * inner ℝ e₀ y + inner ℝ e₁ x * inner ℝ e₁ y + inner ℝ e₂ x * inner ℝ e₂ y := by
  have hx := expand_triple h0 h1 h2 h01 h02 h12 x
  have hy := expand_triple h0 h1 h2 h01 h02 h12 y
  have h10 : inner ℝ e₁ e₀ = 0 := by rw [real_inner_comm]; exact h01
  have h20 : inner ℝ e₂ e₀ = 0 := by rw [real_inner_comm]; exact h02
  have h21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm]; exact h12
  nth_rewrite 1 [hx, hy]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, inner_self_of_mem_S2 h0, inner_self_of_mem_S2 h1, inner_self_of_mem_S2 h2,
    h01, h02, h12, h10, h20, h21]
  ring

private lemma eq_or_neg_of_perp_two {e₀ e₁ e₂ x : E}
    (h0 : e₀ ∈ S2) (h1 : e₁ ∈ S2) (h2 : e₂ ∈ S2)
    (h01 : inner ℝ e₀ e₁ = 0) (h02 : inner ℝ e₀ e₂ = 0) (h12 : inner ℝ e₁ e₂ = 0)
    (hx : x ∈ S2) (hx0 : inner ℝ e₀ x = 0) (hx1 : inner ℝ e₁ x = 0) :
    x = e₂ ∨ x = -e₂ := by
  have hexp := expand_triple h0 h1 h2 h01 h02 h12 x
  rw [hx0, hx1, zero_smul, zero_smul, zero_add, zero_add] at hexp
  have hsq : (inner ℝ e₂ x) ^ 2 = 1 := by
    have h1' := inner_expand_triple h0 h1 h2 h01 h02 h12 x x
    rw [inner_self_of_mem_S2 hx, hx0, hx1] at h1'
    nlinarith
  have hc : inner ℝ e₂ x = 1 ∨ inner ℝ e₂ x = -1 := by
    rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]
  rcases hc with h | h
  · left; rw [hexp, h, one_smul]
  · right; rw [hexp, h, neg_one_smul]

private lemma exists_perp_unit (u : E) (hu : u ∈ S2) :
    ∃ v ∈ S2, inner ℝ u v = 0 := by
  let e0 : E := EuclideanSpace.single 0 1
  let e1 : E := EuclideanSpace.single 1 1
  have h0 : ‖e0‖ = 1 := by simp [e0]
  have h1 : ‖e1‖ = 1 := by simp [e1]
  have he01 : inner ℝ e0 e1 = 0 := by
    rw [inner_eq]; simp [e0, e1]
  by_cases h : cross3 u e0 = 0
  · refine ⟨e1, h1, ?_⟩
    have h1' : u 2 = 0 := by
      have := congrArg (fun w : E => w 1) h
      simp [cross3_apply_1, e0] at this
      exact this
    have h2' : u 1 = 0 := by
      have := congrArg (fun w : E => w 2) h
      simp [cross3_apply_2, e0] at this
      linarith
    rw [inner_eq]
    simp [e1, h2']
  · let w := cross3 u e0
    have hw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr h
    refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
    · change ‖‖w‖⁻¹ • w‖ = 1
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw]
    · rw [inner_smul_right, real_inner_comm, inner_cross3_left, mul_zero]

/-! ### Section 2: Equivalence on S2 and Closure -/

private def liftSet (S : Set (Projectivization ℝ E)) : Set E :=
  {v : E | ∃ hv : v ∈ S2, Projectivization.mk ℝ v (ne_zero_of_mem_S2 hv) ∈ S}

private lemma liftSet_subset_S2 (S : Set (Projectivization ℝ E)) : liftSet S ⊆ S2 :=
  fun _ hv => hv.1

private lemma liftSet_neg {S : Set (Projectivization ℝ E)} {v : E} (hv : v ∈ liftSet S) :
    -v ∈ liftSet S := by
  refine ⟨neg_mem_S2 hv.1, ?_⟩
  have hmk : Projectivization.mk ℝ (-v) (ne_zero_of_mem_S2 (neg_mem_S2 hv.1)) =
      Projectivization.mk ℝ v (ne_zero_of_mem_S2 hv.1) := by
    rw [Projectivization.mk_eq_mk_iff]
    exact ⟨Units.mk0 (-1 : ℝ) (by norm_num), by simp⟩
  rw [hmk]
  exact hv.2

private lemma rep_eq_smul_of_mk {v : E} (hv : v ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ (Projectivization.mk ℝ v hv).rep = c • v := by
  have hmk := Projectivization.mk_rep (Projectivization.mk ℝ v hv)
  rw [Projectivization.mk_eq_mk_iff] at hmk
  obtain ⟨u, hu⟩ := hmk
  exact ⟨u.val, u.ne_zero, hu.symm⟩

private lemma triple_nonneg_of_octahedral {T : Set (Projectivization ℝ E)}
    (hT : IsOctahedral T) {u v w : E}
    (hu : u ∈ liftSet T) (hv : v ∈ liftSet T) (hw : w ∈ liftSet T) :
    0 ≤ inner ℝ u v * inner ℝ u w * inner ℝ v w := by
  obtain ⟨b, hb⟩ := hT
  have hsign : ∀ x ∈ liftSet T, (∀ i, 0 ≤ inner ℝ (b i) x) ∨ (∀ i, inner ℝ (b i) x ≤ 0) := by
    intro x hx
    obtain ⟨c, hc0, hrep⟩ := rep_eq_smul_of_mk (ne_zero_of_mem_S2 hx.1)
    have hbx := hb _ hx.2
    rw [hrep] at hbx
    rcases lt_or_gt_of_ne hc0 with hc | hc
    · rcases hbx with hpos | hneg
      · right; intro i
        have := hpos i
        rw [inner_smul_right] at this
        nlinarith
      · left; intro i
        have := hneg i
        rw [inner_smul_right] at this
        nlinarith
    · rcases hbx with hpos | hneg
      · left; intro i
        have := hpos i
        rw [inner_smul_right] at this
        nlinarith
      · right; intro i
        have := hneg i
        rw [inner_smul_right] at this
        nlinarith
  have hex : ∀ x ∈ liftSet T, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ i, 0 ≤ inner ℝ (b i) (s • x) := by
    intro x hx
    rcases hsign x hx with hpos | hneg
    · exact ⟨1, Or.inl rfl, fun i => by simpa using hpos i⟩
    · exact ⟨-1, Or.inr rfl, fun i => by simp [inner_smul_right]; linarith [hneg i]⟩
  obtain ⟨su, hsu, hbu⟩ := hex u hu
  obtain ⟨sv, hsv, hbv⟩ := hex v hv
  obtain ⟨sw, hsw, hbw⟩ := hex w hw
  have hinner_nonneg : ∀ x y : E, (∀ i, 0 ≤ inner ℝ (b i) x) → (∀ i, 0 ≤ inner ℝ (b i) y) →
      0 ≤ inner ℝ x y := by
    intro x y hx hy
    have hxy : inner ℝ x y = ∑ i : Fin 3, inner ℝ (b i) x * inner ℝ (b i) y := by
      have hx' := (b.sum_repr' x).symm
      have hy' := (b.sum_repr' y).symm
      calc inner ℝ x y = inner ℝ (∑ i, inner ℝ (b i) x • b i) (∑ j, inner ℝ (b j) y • b j) := by
            nth_rewrite 1 [hx', hy']; rfl
        _ = ∑ i, inner ℝ (inner ℝ (b i) x • b i) (∑ j, inner ℝ (b j) y • b j) := sum_inner _ _ _
        _ = ∑ i, ∑ j, inner ℝ (b i) x * inner ℝ (b j) y * inner ℝ (b i) (b j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [inner_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
            ring
        _ = ∑ i, inner ℝ (b i) x * inner ℝ (b i) y := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single i]
            · rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
            · intro j _ hji; rw [b.orthonormal.2 hji.symm, mul_zero]
            · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hxy]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (hy i)
  have h1 : 0 ≤ inner ℝ (su • u) (sv • v) := hinner_nonneg _ _ hbu hbv
  have h2 : 0 ≤ inner ℝ (su • u) (sw • w) := hinner_nonneg _ _ hbu hbw
  have h3 : 0 ≤ inner ℝ (sv • v) (sw • w) := hinner_nonneg _ _ hbv hbw
  have hprod : 0 ≤ (inner ℝ (su • u) (sv • v)) * (inner ℝ (su • u) (sw • w)) *
      (inner ℝ (sv • v) (sw • w)) := mul_nonneg (mul_nonneg h1 h2) h3
  have hsu2 : su ^ 2 = 1 := by rcases hsu with rfl | rfl <;> norm_num
  have hsv2 : sv ^ 2 = 1 := by rcases hsv with rfl | rfl <;> norm_num
  have hsw2 : sw ^ 2 = 1 := by rcases hsw with rfl | rfl <;> norm_num
  have heq : inner ℝ (su • u) (sv • v) * inner ℝ (su • u) (sw • w) *
      inner ℝ (sv • v) (sw • w) =
      su ^ 2 * sv ^ 2 * sw ^ 2 * (inner ℝ u v * inner ℝ u w * inner ℝ v w) := by
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring
  rw [heq, hsu2, hsv2, hsw2] at hprod
  linarith

private lemma mk_eq_iff_eq_or_neg {u v : E} (hu : u ∈ S2) (hv : v ∈ S2) :
    Projectivization.mk ℝ u (ne_zero_of_mem_S2 hu) =
      Projectivization.mk ℝ v (ne_zero_of_mem_S2 hv) ↔ u = v ∨ u = -v := by
  rw [Projectivization.mk_eq_mk_iff]
  constructor
  · rintro ⟨c, hc⟩
    rw [Units.smul_def] at hc
    change ‖u‖ = 1 at hu
    change ‖v‖ = 1 at hv
    have hn : |c.val| = 1 := by
      have := congrArg norm hc
      simp only [norm_smul, Real.norm_eq_abs, hu, hv, mul_one] at this
      exact this
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hn with h | h
    · left; rw [← hc, h, one_smul]
    · right; rw [← hc, h, neg_one_smul]
  · rintro (rfl | rfl)
    · exact ⟨1, by simp⟩
    · exact ⟨Units.mk0 (-1 : ℝ) (by norm_num), by simp⟩

private lemma triple_nonneg_of_weakly {S : Set (Projectivization ℝ E)}
    (hS : IsWeaklyOctahedral S) {u v w : E}
    (hu : u ∈ liftSet S) (hv : v ∈ liftSet S) (hw : w ∈ liftSet S) :
    0 ≤ inner ℝ u v * inner ℝ u w * inner ℝ v w := by
  let pu := Projectivization.mk ℝ u (ne_zero_of_mem_S2 hu.1)
  let pv := Projectivization.mk ℝ v (ne_zero_of_mem_S2 hv.1)
  let pw := Projectivization.mk ℝ w (ne_zero_of_mem_S2 hw.1)
  by_cases huv : pu = pv
  · rcases (mk_eq_iff_eq_or_neg hu.1 hv.1).mp huv with rfl | rfl
    · rw [inner_self_of_mem_S2 hu.1, one_mul]; exact mul_self_nonneg _
    · rw [inner_neg_left, inner_neg_left, inner_self_of_mem_S2 hv.1]
      have : -1 * -inner ℝ v w * inner ℝ v w = (inner ℝ v w) ^ 2 := by ring
      rw [this]; exact sq_nonneg _
  · by_cases huw : pu = pw
    · rcases (mk_eq_iff_eq_or_neg hu.1 hw.1).mp huw with rfl | rfl
      · rw [inner_self_of_mem_S2 hu.1, mul_one]
        rw [real_inner_comm v u]; exact mul_self_nonneg _
      · rw [inner_neg_left, inner_neg_left, inner_self_of_mem_S2 hw.1, real_inner_comm v w]
        have : -inner ℝ v w * -1 * inner ℝ v w = (inner ℝ v w) ^ 2 := by ring
        rw [this]; exact sq_nonneg _
    · by_cases hvw : pv = pw
      · rcases (mk_eq_iff_eq_or_neg hv.1 hw.1).mp hvw with rfl | rfl
        · rw [inner_self_of_mem_S2 hv.1, mul_one]; exact mul_self_nonneg _
        · rw [inner_neg_right, inner_neg_left, inner_self_of_mem_S2 hw.1]
          have : -inner ℝ u w * inner ℝ u w * -1 = (inner ℝ u w) ^ 2 := by ring
          rw [this]; exact sq_nonneg _
      · let T : Set (Projectivization ℝ E) := {pu, pv, pw}
        have hTsub : T ⊆ S := by
          intro x hx
          rcases hx with rfl | rfl | rfl
          · exact hu.2
          · exact hv.2
          · exact hw.2
        have hTcard : T.ncard = 3 := Set.ncard_eq_three.mpr ⟨pu, pv, pw, huv, huw, hvw, rfl⟩
        exact triple_nonneg_of_octahedral (hS T hTsub hTcard)
          ⟨hu.1, Set.mem_insert _ _⟩
          ⟨hv.1, Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩
          ⟨hw.1, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩

private def IsTripleNonneg (X : Set E) : Prop :=
  ∀ u ∈ X, ∀ v ∈ X, ∀ w ∈ X, 0 ≤ inner ℝ u v * inner ℝ u w * inner ℝ v w

private lemma closure_isTripleNonneg {X : Set E} (hX : IsTripleNonneg X) :
    IsTripleNonneg (closure X) := by
  intro u hu v hv w hw
  let F : E × E × E → ℝ := fun p => inner ℝ p.1 p.2.1 * inner ℝ p.1 p.2.2 * inner ℝ p.2.1 p.2.2
  have hcont : Continuous F := by
    refine Continuous.mul (Continuous.mul ?_ ?_) ?_
    · exact continuous_inner.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    · exact continuous_inner.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    · exact continuous_inner.comp
        ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd))
  have hmem : (u, v, w) ∈ closure (X ×ˢ (X ×ˢ X)) := by
    rw [closure_prod_eq, closure_prod_eq]
    exact ⟨hu, hv, hw⟩
  have hclosed : IsClosed {p : E × E × E | 0 ≤ F p} :=
    isClosed_le continuous_const hcont
  have hsub : X ×ˢ (X ×ˢ X) ⊆ {p : E × E × E | 0 ≤ F p} := by
    rintro ⟨a, b, c⟩ ⟨ha, hb, hc⟩
    exact hX a ha b hb c hc
  exact closure_minimal hsub hclosed hmem

private lemma closure_subset_S2 {X : Set E} (hX : X ⊆ S2) : closure X ⊆ S2 :=
  closure_minimal hX (isClosed_eq continuous_norm continuous_const)

private lemma closure_symm {X : Set E} (hX : ∀ v ∈ X, -v ∈ X) {v : E} (hv : v ∈ closure X) :
    -v ∈ closure X := by
  have himg : Neg.neg '' X ⊆ X := by
    rintro _ ⟨x, hx, rfl⟩
    exact hX x hx
  exact closure_mono himg (image_closure_subset_closure_image continuous_neg ⟨v, hv, rfl⟩)

private lemma octahedral_of_basis_in_lift {S : Set (Projectivization ℝ E)}
    {Y : Set E} (hYcov : ∀ v ∈ liftSet S, v ∈ Y ∨ -v ∈ Y)
    (hYpos : ∀ u ∈ Y, ∀ v ∈ Y, 0 ≤ inner ℝ u v)
    {e₀ e₁ e₂ : E} (h0 : e₀ ∈ S2) (h1 : e₁ ∈ S2) (h2 : e₂ ∈ S2)
    (h01 : inner ℝ e₀ e₁ = 0) (h02 : inner ℝ e₀ e₂ = 0) (h12 : inner ℝ e₁ e₂ = 0)
    (he0 : e₀ ∈ Y) (he1 : e₁ ∈ Y) (he2 : e₂ ∈ Y) :
    IsOctahedral S := by
  let b := obOfTriple h0 h1 h2 h01 h02 h12
  have hb := obOfTriple_apply h0 h1 h2 h01 h02 h12
  refine ⟨b, ?_⟩
  intro p hp
  have hrne : p.rep ≠ 0 := Projectivization.rep_nonzero p
  have hrpos : 0 < ‖p.rep‖ := norm_pos_iff.mpr hrne
  let v : E := ‖p.rep‖⁻¹ • p.rep
  have hvS2 : v ∈ S2 := by
    change ‖‖p.rep‖⁻¹ • p.rep‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hrpos.ne']
  have hvS : v ∈ liftSet S := by
    refine ⟨hvS2, ?_⟩
    have hmk : Projectivization.mk ℝ v (ne_zero_of_mem_S2 hvS2) = p := by
      rw [← Projectivization.mk_rep p, Projectivization.mk_eq_mk_iff]
      exact ⟨Units.mk0 ‖p.rep‖⁻¹ (inv_ne_zero hrpos.ne'), by simp [v, Units.smul_def]⟩
    rw [hmk]
    exact hp
  have hrep : p.rep = ‖p.rep‖ • v := by
    simp [v, smul_smul, mul_inv_cancel₀ hrpos.ne']
  rcases hYcov v hvS with hvY | hnvY
  · left
    intro i
    rw [hrep, inner_smul_right]
    apply mul_nonneg hrpos.le
    fin_cases i
    · change 0 ≤ inner ℝ (b 0) v; rw [hb.1]; exact hYpos e₀ he0 v hvY
    · change 0 ≤ inner ℝ (b 1) v; rw [hb.2.1]; exact hYpos e₁ he1 v hvY
    · change 0 ≤ inner ℝ (b 2) v; rw [hb.2.2]; exact hYpos e₂ he2 v hvY
  · right
    intro i
    rw [hrep, inner_smul_right]
    have hle : inner ℝ (b i) v ≤ 0 := by
      have hge : 0 ≤ inner ℝ (b i) (-v) := by
        fin_cases i
        · change 0 ≤ inner ℝ (b 0) (-v); rw [hb.1]; exact hYpos e₀ he0 (-v) hnvY
        · change 0 ≤ inner ℝ (b 1) (-v); rw [hb.2.1]; exact hYpos e₁ he1 (-v) hnvY
        · change 0 ≤ inner ℝ (b 2) (-v); rw [hb.2.2]; exact hYpos e₂ he2 (-v) hnvY
      rw [inner_neg_right] at hge
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos hrpos.le hle

/-! ### Section 3: Lifting Lemma -/

private def UnbalancedFourCycle (X : Set E) : Prop :=
  ∃ u₁ ∈ X, ∃ u₂ ∈ X, ∃ u₃ ∈ X, ∃ u₄ ∈ X,
    0 < inner ℝ u₁ u₂ ∧ 0 < inner ℝ u₂ u₃ ∧ 0 < inner ℝ u₃ u₄ ∧ inner ℝ u₄ u₁ < 0

private def HasPosLift (X : Set E) : Prop :=
  ∃ Y ⊆ X, IsClosed Y ∧ (∀ v ∈ X, v ∈ Y ∨ -v ∈ Y) ∧ (∀ u ∈ Y, ∀ v ∈ Y, 0 ≤ inner ℝ u v)

private lemma subset_four_planes_of_unbalanced {X : Set E}
    (hXsub : X ⊆ S2) (hXsymm : ∀ v ∈ X, -v ∈ X) (hXt : IsTripleNonneg X)
    (hunb : UnbalancedFourCycle X) :
    ∃ u₁ ∈ S2, ∃ u₂ ∈ S2, ∃ u₃ ∈ S2, ∃ u₄ ∈ S2,
      ∀ w ∈ X, inner ℝ w u₁ = 0 ∨ inner ℝ w u₂ = 0 ∨ inner ℝ w u₃ = 0 ∨ inner ℝ w u₄ = 0 := by
  obtain ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, u₄, hu₄, h12, h23, h34, h41⟩ := hunb
  refine ⟨u₁, hXsub hu₁, u₂, hXsub hu₂, u₃, hXsub hu₃, u₄, hXsub hu₄, ?_⟩
  intro w hw
  by_contra hne
  push_neg at hne
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hne
  have hstep : ∀ w' ∈ X, 0 < inner ℝ w' u₁ → inner ℝ w' u₂ ≠ 0 → inner ℝ w' u₃ ≠ 0 →
      inner ℝ w' u₄ ≠ 0 → False := by
    intro w' hw' hw1 hw2 hw3 hw4
    have h2 : 0 < inner ℝ w' u₂ := by
      have ht := hXt w' hw' u₁ hu₁ u₂ hu₂
      rcases lt_or_gt_of_ne hw2 with hlt | hgt
      · exfalso; nlinarith [mul_neg_of_pos_of_neg hw1 hlt]
      · exact hgt
    have h3 : 0 < inner ℝ w' u₃ := by
      have ht := hXt w' hw' u₂ hu₂ u₃ hu₃
      rcases lt_or_gt_of_ne hw3 with hlt | hgt
      · exfalso; nlinarith [mul_neg_of_pos_of_neg h2 hlt]
      · exact hgt
    have h4 : 0 < inner ℝ w' u₄ := by
      have ht := hXt w' hw' u₃ hu₃ u₄ hu₄
      rcases lt_or_gt_of_ne hw4 with hlt | hgt
      · exfalso; nlinarith [mul_neg_of_pos_of_neg h3 hlt]
      · exact hgt
    have ht := hXt w' hw' u₄ hu₄ u₁ hu₁
    have hpos : 0 < inner ℝ w' u₄ * inner ℝ w' u₁ := mul_pos h4 hw1
    nlinarith
  rcases lt_or_gt_of_ne hn1 with hlt | hgt
  · exact hstep (-w) (hXsymm w hw) (by rw [inner_neg_left]; linarith)
      (by rw [inner_neg_left]; exact neg_ne_zero.mpr hn2)
      (by rw [inner_neg_left]; exact neg_ne_zero.mpr hn3)
      (by rw [inner_neg_left]; exact neg_ne_zero.mpr hn4)
  · exact hstep w hw hgt hn2 hn3 hn4

private lemma inner_nonneg_of_pos_base {X : Set E} (hXt : IsTripleNonneg X)
    {x₀ u v : E} (hx₀ : x₀ ∈ X) (hu : u ∈ X) (hv : v ∈ X)
    (h1 : 0 < inner ℝ x₀ u) (h2 : 0 < inner ℝ x₀ v) : 0 ≤ inner ℝ u v := by
  have ht := hXt x₀ hx₀ u hu v hv
  nlinarith [mul_pos h1 h2]

private lemma five_cycle_pos {e₀ e₁ e₂ x₀ w₁ w₂ : E}
    (h0 : e₀ ∈ S2) (h1 : e₁ ∈ S2) (h2 : e₂ ∈ S2)
    (h01 : inner ℝ e₀ e₁ = 0) (h02 : inner ℝ e₀ e₂ = 0) (h12 : inner ℝ e₁ e₂ = 0)
    (hx0 : 0 < inner ℝ e₀ x₀) (hx1 : 0 < inner ℝ e₁ x₀)
    (hw1_0 : 0 < inner ℝ e₀ w₁) (hw1_1 : inner ℝ e₁ w₁ = 0) (hw1_x : inner ℝ x₀ w₁ = 0)
    (hw2_0 : inner ℝ e₀ w₂ = 0) (hw2_1 : 0 < inner ℝ e₁ w₂) (hw2_x : inner ℝ x₀ w₂ = 0) :
    0 < inner ℝ w₁ w₂ := by
  have ex1 := inner_expand_triple h0 h1 h2 h01 h02 h12 x₀ w₁
  have ex2 := inner_expand_triple h0 h1 h2 h01 h02 h12 x₀ w₂
  have ew := inner_expand_triple h0 h1 h2 h01 h02 h12 w₁ w₂
  rw [hw1_x, hw1_1, mul_zero, add_zero] at ex1
  rw [hw2_x, hw2_0, mul_zero, zero_add] at ex2
  rw [hw1_1, hw2_0, mul_zero, zero_mul, add_zero, zero_add] at ew
  set a := inner ℝ e₀ x₀
  set b := inner ℝ e₁ x₀
  set c := inner ℝ e₂ x₀
  set r := inner ℝ e₀ w₁
  set s := inner ℝ e₂ w₁
  set p := inner ℝ e₁ w₂
  set q := inner ℝ e₂ w₂
  have hsc : s * c = -(a * r) := by linarith
  have hqc : q * c = -(b * p) := by linarith
  have hcne : c ≠ 0 := by
    intro hc0
    rw [hc0, mul_zero] at hsc
    nlinarith [mul_pos hx0 hw1_0]
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hcne
  have hprod : c ^ 2 * (s * q) = (s * c) * (q * c) := by ring
  rw [hsc, hqc] at hprod
  have hrhs : 0 < -(a * r) * -(b * p) := by
    have : -(a * r) * -(b * p) = (a * r) * (b * p) := by ring
    rw [this]
    exact mul_pos (mul_pos hx0 hw1_0) (mul_pos hx1 hw2_1)
  rw [ew]
  nlinarith

private lemma hasPosLift_of_not_unbalanced {X : Set E}
    (hXclosed : IsClosed X) (hXsub : X ⊆ S2) (hXsymm : ∀ v ∈ X, -v ∈ X)
    (hXt : IsTripleNonneg X) (hno4 : ¬ UnbalancedFourCycle X) :
    HasPosLift X := by
  by_cases hXemp : X = ∅
  · refine ⟨∅, hXemp.symm ▸ Set.Subset.refl _, isClosed_empty, ?_, ?_⟩
    · intro v hv; rw [hXemp] at hv; exact hv.elim
    · intro u hu; exact hu.elim
  obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hXemp
  let Y₀ : Set E := {v ∈ X | 0 < inner ℝ x₀ v}
  let Y₁ : Set E := {w ∈ X | inner ℝ x₀ w = 0 ∧ ∃ u ∈ Y₀, 0 < inner ℝ u w}
  let Z : Set E := {w ∈ X | inner ℝ x₀ w = 0 ∧ ∀ u ∈ Y₀, inner ℝ u w = 0}
  have hY0pos : ∀ u ∈ Y₀, ∀ v ∈ Y₀, 0 ≤ inner ℝ u v := fun u hu v hv =>
    inner_nonneg_of_pos_base hXt hx₀ hu.1 hv.1 hu.2 hv.2
  have hY01pos : ∀ u ∈ Y₀, ∀ w ∈ Y₁, 0 ≤ inner ℝ u w := by
    intro u hu w hw
    obtain ⟨hwX, _, u', hu', hu'w⟩ := hw
    by_contra hlt
    push_neg at hlt
    apply hno4
    refine ⟨u', hu'.1, x₀, hx₀, u, hu.1, -w, hXsymm w hwX, ?_, hu.2, ?_, ?_⟩
    · rw [real_inner_comm]; exact hu'.2
    · rw [inner_neg_right]; linarith
    · rw [inner_neg_left, real_inner_comm]; linarith
  have hY1pos : ∀ w₁ ∈ Y₁, ∀ w₂ ∈ Y₁, 0 ≤ inner ℝ w₁ w₂ := by
    intro w₁ hw₁ w₂ hw₂
    obtain ⟨hw₁X, hw₁0, u₁, hu₁, hu₁w₁⟩ := hw₁
    obtain ⟨hw₂X, hw₂0, u₂, hu₂, hu₂w₂⟩ := hw₂
    by_contra hlt
    push_neg at hlt
    have hu1w2 : inner ℝ u₁ w₂ = 0 := by
      have hge := hY01pos u₁ hu₁ w₂ ⟨hw₂X, hw₂0, u₂, hu₂, hu₂w₂⟩
      by_contra hne
      have hpos : 0 < inner ℝ u₁ w₂ := lt_of_le_of_ne hge (Ne.symm hne)
      have ht := hXt u₁ hu₁.1 w₁ hw₁X w₂ hw₂X
      nlinarith [mul_pos hu₁w₁ hpos]
    have hu2w1 : inner ℝ u₂ w₁ = 0 := by
      have hge := hY01pos u₂ hu₂ w₁ ⟨hw₁X, hw₁0, u₁, hu₁, hu₁w₁⟩
      by_contra hne
      have hpos : 0 < inner ℝ u₂ w₁ := lt_of_le_of_ne hge (Ne.symm hne)
      have ht := hXt u₂ hu₂.1 w₁ hw₁X w₂ hw₂X
      nlinarith [mul_pos hpos hu₂w₂]
    have hu12ge := hY0pos u₁ hu₁ u₂ hu₂
    by_cases hu12 : inner ℝ u₁ u₂ = 0
    · let e₂ := cross3 u₁ u₂
      have he₂ := cross3_mem_S2 (hXsub hu₁.1) (hXsub hu₂.1) hu12
      have hpos := five_cycle_pos (hXsub hu₁.1) (hXsub hu₂.1) he₂ hu12
        (by rw [real_inner_comm]; exact inner_cross3_left u₁ u₂)
        (by rw [real_inner_comm]; exact inner_cross3_right u₁ u₂)
        (by rw [real_inner_comm]; exact hu₁.2)
        (by rw [real_inner_comm]; exact hu₂.2)
        hu₁w₁ hu2w1 hw₁0 hu1w2 hu₂w₂ hw₂0
      linarith
    · have hu12pos : 0 < inner ℝ u₁ u₂ := lt_of_le_of_ne hu12ge (Ne.symm hu12)
      apply hno4
      refine ⟨w₂, hw₂X, u₂, hu₂.1, u₁, hu₁.1, w₁, hw₁X, ?_, ?_, hu₁w₁, ?_⟩
      · rw [real_inner_comm]; exact hu₂w₂
      · rw [real_inner_comm]; exact hu12pos
      · exact hlt
  have hY01_all : ∀ a ∈ Y₀ ∪ Y₁, ∀ b ∈ Y₀ ∪ Y₁, 0 ≤ inner ℝ a b := by
    intro a ha b hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact hY0pos a ha b hb
    · exact hY01pos a ha b hb
    · rw [real_inner_comm]; exact hY01pos b hb a ha
    · exact hY1pos a ha b hb
  have hfinish : ∀ W ⊆ X, (∀ v ∈ X, v ∈ W ∨ -v ∈ W) → (∀ a ∈ W, ∀ b ∈ W, 0 ≤ inner ℝ a b) →
      HasPosLift X := by
    intro W hWX hWcov hWpos
    refine ⟨closure W, closure_minimal hWX hXclosed, isClosed_closure, ?_, ?_⟩
    · intro v hv
      rcases hWcov v hv with h | h
      · exact Or.inl (subset_closure h)
      · exact Or.inr (subset_closure h)
    · intro u hu v hv
      have hmem : (u, v) ∈ closure (W ×ˢ W) := by
        rw [closure_prod_eq]; exact ⟨hu, hv⟩
      have hcl : IsClosed {p : E × E | (0 : ℝ) ≤ inner ℝ p.1 p.2} :=
        isClosed_le continuous_const continuous_inner
      exact closure_minimal (fun p hp => hWpos p.1 hp.1 p.2 hp.2) hcl hmem
  by_cases hZemp : Z = ∅
  · apply hfinish (Y₀ ∪ Y₁) (Set.union_subset (fun _ h => h.1) (fun _ h => h.1))
    · intro v hv
      rcases lt_trichotomy (inner ℝ x₀ v) 0 with hlt | heq | hgt
      · exact Or.inr (Or.inl ⟨hXsymm v hv, by rw [inner_neg_right]; linarith⟩)
      · by_cases hex : ∃ u ∈ Y₀, 0 < inner ℝ u v
        · exact Or.inl (Or.inr ⟨hv, heq, hex⟩)
        · by_cases hex' : ∃ u ∈ Y₀, inner ℝ u v < 0
          · obtain ⟨u, hu, huv⟩ := hex'
            exact Or.inr (Or.inr ⟨hXsymm v hv, by rw [inner_neg_right, heq, neg_zero],
              ⟨u, hu, by rw [inner_neg_right]; linarith⟩⟩)
          · exfalso
            have hvZ : v ∈ Z := by
              refine ⟨hv, heq, fun u hu => ?_⟩
              push_neg at hex hex'
              linarith [hex u hu, hex' u hu]
            rw [hZemp] at hvZ
            exact hvZ
      · exact Or.inl (Or.inl ⟨hv, hgt⟩)
    · exact hY01_all
  · obtain ⟨z₀, hz₀⟩ := Set.nonempty_iff_ne_empty.mpr hZemp
    by_cases hZone : ∀ z ∈ Z, z = z₀ ∨ z = -z₀
    · -- At most one line in Z: show z₀ cannot have opposite strict signs with two elements of Y₁
      have hnosplit : ¬ (∃ w₁ ∈ Y₁, ∃ w₂ ∈ Y₁, 0 < inner ℝ z₀ w₁ ∧ inner ℝ z₀ w₂ < 0) := by
        rintro ⟨w₁, hw₁, w₂, hw₂, h1, h2⟩
        have hw12ge := hY1pos w₁ hw₁ w₂ hw₂
        by_cases hw12 : inner ℝ w₁ w₂ = 0
        · obtain ⟨hw₁X, hw₁0, u₁, hu₁, hu₁w₁⟩ := hw₁
          have h10 : inner ℝ w₁ x₀ = 0 := by rw [real_inner_comm]; exact hw₁0
          have h20 : inner ℝ w₂ x₀ = 0 := by rw [real_inner_comm]; exact hw₂.2.1
          have hz0_exp := expand_triple (hXsub hw₁X) (hXsub hw₂.1) (hXsub hx₀)
            hw12 h10 h20 z₀
          rw [hz₀.2.1, zero_smul, add_zero] at hz0_exp
          have hu1z : inner ℝ u₁ z₀ = 0 := hz₀.2.2 u₁ hu₁
          have hu1z' := congrArg (fun t => inner ℝ u₁ t) hz0_exp
          simp only [hu1z, inner_add_right, inner_smul_right] at hu1z'
          rw [real_inner_comm z₀ w₁, real_inner_comm z₀ w₂] at hu1z'
          have hu1w2pos : 0 < inner ℝ u₁ w₂ := by
            have hge := hY01pos u₁ hu₁ w₂ hw₂
            nlinarith
          apply hno4
          refine ⟨u₁, hu₁.1, w₁, hw₁X, z₀, hz₀.1, -w₂, hXsymm w₂ hw₂.1, hu₁w₁,
            by rw [real_inner_comm]; exact h1,
            by rw [inner_neg_right]; linarith,
            by rw [inner_neg_left, real_inner_comm]; linarith⟩
        · have hw12pos : 0 < inner ℝ w₁ w₂ := lt_of_le_of_ne hw12ge (Ne.symm hw12)
          have ht := hXt z₀ hz₀.1 w₁ hw₁.1 w₂ hw₂.1
          nlinarith [mul_neg_of_pos_of_neg h1 h2]
      have hchoice : (∀ w ∈ Y₁, 0 ≤ inner ℝ z₀ w) ∨ (∀ w ∈ Y₁, inner ℝ z₀ w ≤ 0) := by
        by_contra hboth
        push_neg at hboth
        obtain ⟨⟨w₂, hw₂, h2⟩, ⟨w₁, hw₁, h1⟩⟩ := hboth
        exact hnosplit ⟨w₁, hw₁, w₂, hw₂, h1, h2⟩
      have hadd : ∀ z' ∈ Z, (∀ w ∈ Y₁, 0 ≤ inner ℝ z' w) → (∀ z ∈ Z, z = z' ∨ z = -z') →
          HasPosLift X := by
        intro z' hz' hzy1 hzall
        apply hfinish (Y₀ ∪ Y₁ ∪ {z'})
        · exact Set.union_subset (Set.union_subset (fun _ h => h.1) (fun _ h => h.1))
            (Set.singleton_subset_iff.mpr hz'.1)
        · intro v hv
          rcases lt_trichotomy (inner ℝ x₀ v) 0 with hlt | heq | hgt
          · exact Or.inr (Or.inl (Or.inl ⟨hXsymm v hv, by rw [inner_neg_right]; linarith⟩))
          · by_cases hex : ∃ u ∈ Y₀, 0 < inner ℝ u v
            · exact Or.inl (Or.inl (Or.inr ⟨hv, heq, hex⟩))
            · by_cases hex' : ∃ u ∈ Y₀, inner ℝ u v < 0
              · obtain ⟨u, hu, huv⟩ := hex'
                exact Or.inr (Or.inl (Or.inr ⟨hXsymm v hv,
                  by rw [inner_neg_right, heq, neg_zero],
                  ⟨u, hu, by rw [inner_neg_right]; linarith⟩⟩))
              · have hvZ : v ∈ Z := by
                  refine ⟨hv, heq, fun u hu => ?_⟩
                  push_neg at hex hex'
                  linarith [hex u hu, hex' u hu]
                rcases hzall v hvZ with rfl | rfl
                · exact Or.inl (Or.inr rfl)
                · exact Or.inr (Or.inr (by simp))
          · exact Or.inl (Or.inl (Or.inl ⟨hv, hgt⟩))
        · intro a ha b hb
          rcases ha with ha | rfl <;> rcases hb with hb | rfl
          · exact hY01_all a ha b hb
          · rcases ha with ha | ha
            · rw [hz'.2.2 a ha]
            · rw [real_inner_comm]; exact hzy1 a ha
          · rcases hb with hb | hb
            · rw [real_inner_comm, hz'.2.2 b hb]
            · exact hzy1 b hb
          · rw [inner_self_of_mem_S2 (hXsub hz'.1)]; norm_num
      rcases hchoice with hpos | hneg
      · exact hadd z₀ hz₀ hpos hZone
      · refine hadd (-z₀) ⟨hXsymm z₀ hz₀.1, by rw [inner_neg_right, hz₀.2.1, neg_zero],
          fun u hu => by rw [inner_neg_right, hz₀.2.2 u hu, neg_zero]⟩
          (fun w hw => by rw [inner_neg_left]; linarith [hneg w hw])
          (fun z hz => by
            rcases hZone z hz with rfl | rfl
            · exact Or.inr (by simp)
            · exact Or.inl rfl)
    · -- At least two independent lines in Z ⊆ x₀^⊥: then Y₀ = {x₀} and Y₁ = ∅!
      push_neg at hZone
      obtain ⟨z₁, hz₁, hne1, hne2⟩ := hZone
      have hz01 : inner ℝ z₀ z₁ ≠ 1 ∧ inner ℝ z₀ z₁ ≠ -1 := by
        constructor <;> intro heq
        · apply hne1
          have hsub : ‖z₁ - z₀‖ ^ 2 = 0 := by
            rw [norm_sub_sq_real, hXsub hz₁.1, hXsub hz₀.1, real_inner_comm, heq]
            norm_num
          have : z₁ - z₀ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsub)
          exact sub_eq_zero.mp this
        · apply hne2
          have hadd : ‖z₁ + z₀‖ ^ 2 = 0 := by
            rw [norm_add_sq_real, hXsub hz₁.1, hXsub hz₀.1, real_inner_comm, heq]
            norm_num
          have : z₁ + z₀ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hadd)
          exact eq_neg_of_add_eq_zero_left this
      -- Gram-Schmidt in x₀^⊥: z' := cross3 x₀ z₀
      let z' := cross3 x₀ z₀
      have hz'S2 : z' ∈ S2 := cross3_mem_S2 (hXsub hx₀) (hXsub hz₀.1) hz₀.2.1
      have hz'x : inner ℝ x₀ z' = 0 := by rw [real_inner_comm]; exact inner_cross3_left x₀ z₀
      have hz'z : inner ℝ z₀ z' = 0 := by rw [real_inner_comm]; exact inner_cross3_right x₀ z₀
      have hY0eq : ∀ u ∈ Y₀, u = x₀ := by
        intro u hu
        have hu0 : inner ℝ z₀ u = 0 := by rw [real_inner_comm]; exact hz₀.2.2 u hu
        have hu1 : inner ℝ z₁ u = 0 := by rw [real_inner_comm]; exact hz₁.2.2 u hu
        have hz1exp := expand_triple (hXsub hx₀) (hXsub hz₀.1) hz'S2 hz₀.2.1 hz'x hz'z z₁
        rw [hz₁.2.1, zero_smul, zero_add] at hz1exp
        have hz1z'ne : inner ℝ z' z₁ ≠ 0 := by
          intro h0
          rw [h0, zero_smul, add_zero] at hz1exp
          have hsq : (inner ℝ z₀ z₁) ^ 2 = 1 := by
            have := congrArg (fun t => ‖t‖ ^ 2) hz1exp
            rw [hXsub hz₁.1, one_pow, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
              hXsub hz₀.1, one_pow, mul_one] at this
            exact this.symm
          rcases sq_eq_one_iff.mp hsq with h | h
          · exact hz01.1 h
          · exact hz01.2 h
        have huz' : inner ℝ z' u = 0 := by
          have := congrArg (fun t => inner ℝ t u) hz1exp
          simp only [hu1, inner_add_left, inner_smul_left, RCLike.conj_to_real, hu0, mul_zero,
            zero_add] at this
          exact (mul_eq_zero.mp this.symm).resolve_left hz1z'ne
        rcases eq_or_neg_of_perp_two (hXsub hz₀.1) hz'S2 (hXsub hx₀) hz'z
          (by rw [real_inner_comm]; exact hz₀.2.1) (by rw [real_inner_comm]; exact hz'x)
          (hXsub hu.1) hu0 huz' with h | h
        · exact h
        · exfalso
          have h2 := hu.2
          rw [h, inner_neg_right, inner_self_of_mem_S2 (hXsub hx₀)] at h2
          linarith
      have hXeq : ∀ v ∈ X, v = x₀ ∨ v = -x₀ ∨ v ∈ Z := by
        intro v hv
        rcases lt_trichotomy (inner ℝ x₀ v) 0 with hlt | heq | hgt
        · right; left
          have := hY0eq (-v) ⟨hXsymm v hv, by rw [inner_neg_right]; linarith⟩
          exact neg_eq_iff_eq_neg.mp this
        · right; right
          refine ⟨hv, heq, fun u hu => ?_⟩
          rw [hY0eq u hu]
          exact heq
        · left; exact hY0eq v ⟨hv, hgt⟩
      -- Lift Z using basepoint z₀ ∈ Z
      let Z₀ : Set E := {z ∈ Z | 0 < inner ℝ z₀ z}
      have hZ0pos : ∀ a ∈ Z₀, ∀ b ∈ Z₀, 0 ≤ inner ℝ a b := fun a ha b hb =>
        inner_nonneg_of_pos_base hXt hz₀.1 ha.1.1 hb.1.1 ha.2 hb.2
      have hZperp : ∀ z ∈ Z, inner ℝ z₀ z = 0 → z = z' ∨ z = -z' := fun z hz h0 =>
        eq_or_neg_of_perp_two (hXsub hx₀) (hXsub hz₀.1) hz'S2 hz₀.2.1 hz'x hz'z
          (hXsub hz.1) hz.2.1 h0
      by_cases hz'Z : z' ∈ Z
      · have hnosplit : ¬ (∃ w₁ ∈ Z₀, ∃ w₂ ∈ Z₀, 0 < inner ℝ z' w₁ ∧ inner ℝ z' w₂ < 0) := by
          rintro ⟨w₁, hw₁, w₂, hw₂, h1, h2⟩
          have hw12ge := hZ0pos w₁ hw₁ w₂ hw₂
          by_cases hw12 : inner ℝ w₁ w₂ = 0
          · apply hno4
            refine ⟨z₀, hz₀.1, w₁, hw₁.1.1, z', hz'Z.1, -w₂, hXsymm w₂ hw₂.1.1, hw₁.2,
              by rw [real_inner_comm]; exact h1,
              by rw [inner_neg_right]; linarith,
              by rw [inner_neg_left, real_inner_comm]; linarith [hw₂.2]⟩
          · have hw12pos : 0 < inner ℝ w₁ w₂ := lt_of_le_of_ne hw12ge (Ne.symm hw12)
            have ht := hXt z' hz'Z.1 w₁ hw₁.1.1 w₂ hw₂.1.1
            nlinarith [mul_neg_of_pos_of_neg h1 h2]
        have hch : (∀ w ∈ Z₀, 0 ≤ inner ℝ z' w) ∨ (∀ w ∈ Z₀, inner ℝ z' w ≤ 0) := by
          by_contra hboth; push_neg at hboth
          obtain ⟨⟨w₂, hw₂, h2⟩, ⟨w₁, hw₁, h1⟩⟩ := hboth
          exact hnosplit ⟨w₁, hw₁, w₂, hw₂, h1, h2⟩
        have hliftZ : ∀ z'' ∈ Z, (∀ w ∈ Z₀, 0 ≤ inner ℝ z'' w) → (z'' = z' ∨ z'' = -z') →
            HasPosLift X := by
          intro z'' hz'' hpos hzz
          apply hfinish ({x₀} ∪ Z₀ ∪ {z''})
          · exact Set.union_subset (Set.union_subset (Set.singleton_subset_iff.mpr hx₀)
              (fun _ h => h.1.1)) (Set.singleton_subset_iff.mpr hz''.1)
          · intro v hv
            rcases hXeq v hv with rfl | rfl | hvZ
            · exact Or.inl (Or.inl (Or.inl rfl))
            · exact Or.inr (Or.inl (Or.inl (by simp)))
            · rcases lt_trichotomy (inner ℝ z₀ v) 0 with hlt | heq | hgt
              · exact Or.inr (Or.inl (Or.inr ⟨⟨hXsymm v hv,
                  by rw [inner_neg_right, hvZ.2.1, neg_zero],
                  fun u hu => by rw [inner_neg_right, hvZ.2.2 u hu, neg_zero]⟩,
                  by rw [inner_neg_right]; linarith⟩))
              · rcases hZperp v hvZ heq with rfl | rfl
                · rcases hzz with rfl | h
                  · exact Or.inl (Or.inr rfl)
                  · exact Or.inr (Or.inr (by simp [h]))
                · rcases hzz with rfl | h
                  · exact Or.inr (Or.inr (by simp))
                  · exact Or.inl (Or.inr (by simp [h]))
              · exact Or.inl (Or.inl (Or.inr ⟨hvZ, hgt⟩))
          · intro a ha b hb
            rcases ha with (rfl | ha) | rfl <;> rcases hb with (rfl | hb) | rfl
            · rw [inner_self_of_mem_S2 (hXsub hx₀)]; norm_num
            · rw [hb.1.2.1]
            · rw [hz''.2.1]
            · rw [real_inner_comm, ha.1.2.1]
            · exact hZ0pos a ha b hb
            · rw [real_inner_comm]; exact hpos a ha
            · rw [real_inner_comm, hz''.2.1]
            · exact hpos b hb
            · rw [inner_self_of_mem_S2 (hXsub hz''.1)]; norm_num
        rcases hch with hp | hn
        · exact hliftZ z' hz'Z hp (Or.inl rfl)
        · exact hliftZ (-z') ⟨hXsymm z' hz'Z.1, by rw [inner_neg_right, hz'Z.2.1, neg_zero],
            fun u hu => by rw [inner_neg_right, hz'Z.2.2 u hu, neg_zero]⟩
            (fun w hw => by rw [inner_neg_left]; linarith [hn w hw]) (Or.inr rfl)
      · apply hfinish ({x₀} ∪ Z₀)
        · exact Set.union_subset (Set.singleton_subset_iff.mpr hx₀) (fun _ h => h.1.1)
        · intro v hv
          rcases hXeq v hv with rfl | rfl | hvZ
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr (Or.inl (by simp))
          · rcases lt_trichotomy (inner ℝ z₀ v) 0 with hlt | heq | hgt
            · exact Or.inr (Or.inr ⟨⟨hXsymm v hv,
                by rw [inner_neg_right, hvZ.2.1, neg_zero],
                fun u hu => by rw [inner_neg_right, hvZ.2.2 u hu, neg_zero]⟩,
                by rw [inner_neg_right]; linarith⟩)
            · exfalso
              rcases hZperp v hvZ heq with rfl | rfl
              · exact hz'Z hvZ
              · apply hz'Z
                refine ⟨by simpa using hXsymm (-z') hvZ.1,
                  by have := hvZ.2.1; rw [inner_neg_right] at this; linarith,
                  fun u hu => by have := hvZ.2.2 u hu; rw [inner_neg_right] at this; linarith⟩
            · exact Or.inl (Or.inr ⟨hvZ, hgt⟩)
        · intro a ha b hb
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · rw [inner_self_of_mem_S2 (hXsub hx₀)]; norm_num
          · rw [hb.1.2.1]
          · rw [real_inner_comm, ha.1.2.1]
          · exact hZ0pos a ha b hb

/-! ### Section 4: Strict Separator, Great Circle 2-Cover, and No 3-Cover -/

private lemma compact_of_closed_subset_S2 {Y : Set E} (hYc : IsClosed Y) (hYsub : Y ⊆ S2) :
    IsCompact Y := by
  have hS2c : IsCompact S2 := by
    have heq : S2 = Metric.sphere (0 : E) 1 := by ext x; simp [S2, Metric.mem_sphere]
    rw [heq]
    exact isCompact_sphere (0 : E) 1
  exact hS2c.of_isClosed_subset hYc hYsub

private lemma strict_separator_of_posLift {Y : Set E}
    (_hYc : IsClosed Y) (hYsub : Y ⊆ S2) (hYpos : ∀ u ∈ Y, ∀ v ∈ Y, 0 ≤ inner ℝ u v) :
    ∃ n ∈ S2, ∀ u ∈ Y, 0 < inner ℝ n u := by
  by_cases hYemp : Y = ∅
  · refine ⟨EuclideanSpace.single 0 1, by simp [S2], fun u hu => by rw [hYemp] at hu; exact hu.elim⟩
  obtain ⟨u₀, hu₀⟩ := Set.nonempty_iff_ne_empty.mpr hYemp
  by_cases h0 : ∀ u ∈ Y, 0 < inner ℝ u₀ u
  · exact ⟨u₀, hYsub hu₀, h0⟩
  push_neg at h0
  obtain ⟨u₁, hu₁, hu01le⟩ := h0
  have hu01 : inner ℝ u₀ u₁ = 0 := le_antisymm hu01le (hYpos u₀ hu₀ u₁ hu₁)
  let n₁ : E := (Real.sqrt 2)⁻¹ • (u₀ + u₁)
  have hn₁S2 : n₁ ∈ S2 := by
    have hsq : ‖u₀ + u₁‖ ^ 2 = 2 := by
      have h0' : ‖u₀‖ = 1 := hYsub hu₀
      have h1' : ‖u₁‖ = 1 := hYsub hu₁
      rw [norm_add_sq_real, h0', h1', hu01]; norm_num
    have hnrm : ‖u₀ + u₁‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg (u₀ + u₁)), hsq]
    change ‖(Real.sqrt 2)⁻¹ • (u₀ + u₁)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))),
      hnrm, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne']
  by_cases h1 : ∀ u ∈ Y, 0 < inner ℝ n₁ u
  · exact ⟨n₁, hn₁S2, h1⟩
  push_neg at h1
  obtain ⟨u₂, hu₂, hn1u2le⟩ := h1
  have hsum_le : inner ℝ u₀ u₂ + inner ℝ u₁ u₂ ≤ 0 := by
    simp only [n₁, inner_smul_left, inner_add_left, RCLike.conj_to_real] at hn1u2le
    have hsp : (0 : ℝ) < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
    nlinarith
  have hu02 : inner ℝ u₀ u₂ = 0 :=
    le_antisymm (by linarith [hYpos u₁ hu₁ u₂ hu₂]) (hYpos u₀ hu₀ u₂ hu₂)
  have hu12 : inner ℝ u₁ u₂ = 0 :=
    le_antisymm (by linarith [hYpos u₀ hu₀ u₂ hu₂]) (hYpos u₁ hu₁ u₂ hu₂)
  let n₂ : E := (Real.sqrt 3)⁻¹ • (u₀ + u₁ + u₂)
  refine ⟨n₂, ?_, ?_⟩
  · have hsq : ‖u₀ + u₁ + u₂‖ ^ 2 = 3 := by
      rw [← real_inner_self_eq_norm_sq]
      have h10 : inner ℝ u₁ u₀ = 0 := by rw [real_inner_comm]; exact hu01
      have h20 : inner ℝ u₂ u₀ = 0 := by rw [real_inner_comm]; exact hu02
      have h21 : inner ℝ u₂ u₁ = 0 := by rw [real_inner_comm]; exact hu12
      simp only [inner_add_left, inner_add_right, inner_self_of_mem_S2 (hYsub hu₀),
        inner_self_of_mem_S2 (hYsub hu₁), inner_self_of_mem_S2 (hYsub hu₂),
        hu01, hu02, hu12, h10, h20, h21]
      norm_num
    have hnrm : ‖u₀ + u₁ + u₂‖ = Real.sqrt 3 := by
      rw [← Real.sqrt_sq (norm_nonneg (u₀ + u₁ + u₂)), hsq]
    change ‖(Real.sqrt 3)⁻¹ • (u₀ + u₁ + u₂)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))),
      hnrm, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne']
  · intro u hu
    simp only [n₂, inner_smul_left, inner_add_left, RCLike.conj_to_real]
    apply mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))
    have c0 : 0 ≤ inner ℝ u₀ u := hYpos u₀ hu₀ u hu
    have c1 : 0 ≤ inner ℝ u₁ u := hYpos u₁ hu₁ u hu
    have c2 : 0 ≤ inner ℝ u₂ u := hYpos u₂ hu₂ u hu
    have hsq := inner_expand_triple (hYsub hu₀) (hYsub hu₁) (hYsub hu₂) hu01 hu02 hu12 u u
    rw [inner_self_of_mem_S2 (hYsub hu)] at hsq
    by_contra hle
    push_neg at hle
    have z0 : inner ℝ u₀ u = 0 := by linarith
    have z1 : inner ℝ u₁ u = 0 := by linarith
    have z2 : inner ℝ u₂ u = 0 := by linarith
    rw [z0, z1, z2] at hsq
    norm_num at hsq

private noncomputable def circlePt (e₁ e₂ : E) (t : ℝ) : E :=
  Real.cos t • e₁ + Real.sin t • e₂

private lemma circlePt_mem_S2 {e₁ e₂ : E} (h1 : e₁ ∈ S2) (h2 : e₂ ∈ S2)
    (h12 : inner ℝ e₁ e₂ = 0) (t : ℝ) : circlePt e₁ e₂ t ∈ S2 := by
  have h1' : ‖e₁‖ = 1 := h1
  have h2' : ‖e₂‖ = 1 := h2
  have hsq : ‖circlePt e₁ e₂ t‖ ^ 2 = 1 := by
    rw [circlePt, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      h1', h2', mul_one, mul_one, sq_abs, sq_abs,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, h12]
    have := Real.cos_sq_add_sin_sq t
    linarith
  change ‖circlePt e₁ e₂ t‖ = 1
  nlinarith [norm_nonneg (circlePt e₁ e₂ t)]

private lemma inner_circlePt {e₁ e₂ : E} (h1 : e₁ ∈ S2) (h2 : e₂ ∈ S2)
    (h12 : inner ℝ e₁ e₂ = 0) (s t : ℝ) :
    inner ℝ (circlePt e₁ e₂ s) (circlePt e₁ e₂ t) = Real.cos (s - t) := by
  have h21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm]; exact h12
  simp only [circlePt, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, inner_self_of_mem_S2 h1, inner_self_of_mem_S2 h2, h12, h21,
    mul_one, mul_zero, add_zero, zero_add]
  rw [Real.cos_sub]
  ring

private lemma circlePt_add_pi (e₁ e₂ : E) (t : ℝ) :
    circlePt e₁ e₂ (t + Real.pi) = -circlePt e₁ e₂ t := by
  simp only [circlePt, Real.cos_add_pi, Real.sin_add_pi, neg_smul, neg_add]

private lemma circlePt_add_int_mul_pi (e₁ e₂ : E) (t : ℝ) (k : ℤ) :
    circlePt e₁ e₂ (t + k * Real.pi) = circlePt e₁ e₂ t ∨
    circlePt e₁ e₂ (t + k * Real.pi) = -circlePt e₁ e₂ t := by
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left
    have hcos : Real.cos (t + ((m + m : ℤ) : ℝ) * Real.pi) = Real.cos t := by
      have : t + ((m + m : ℤ) : ℝ) * Real.pi = t + (m : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [this, Real.cos_add_int_mul_two_pi]
    have hsin : Real.sin (t + ((m + m : ℤ) : ℝ) * Real.pi) = Real.sin t := by
      have : t + ((m + m : ℤ) : ℝ) * Real.pi = t + (m : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [this, Real.sin_add_int_mul_two_pi]
    rw [circlePt, circlePt, hcos, hsin]
  · right
    have heq : t + ((2 * m + 1 : ℤ) : ℝ) * Real.pi = (t + Real.pi) + (m : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    have hcos : Real.cos (t + ((2 * m + 1 : ℤ) : ℝ) * Real.pi) = -Real.cos t := by
      rw [heq, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
    have hsin : Real.sin (t + ((2 * m + 1 : ℤ) : ℝ) * Real.pi) = -Real.sin t := by
      rw [heq, Real.sin_add_int_mul_two_pi, Real.sin_add_pi]
    rw [circlePt, circlePt, hcos, hsin, neg_smul, neg_smul, ← neg_add]

private lemma circlePt_continuous (e₁ e₂ : E) : Continuous (circlePt e₁ e₂) :=
  (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)

private lemma exists_shift_mod_two_pi (a t : ℝ) :
    ∃ k : ℤ, a - Real.pi ≤ t + k * (2 * Real.pi) ∧ t + k * (2 * Real.pi) < a + Real.pi := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let k : ℤ := -⌊(t - (a - Real.pi)) / (2 * Real.pi)⌋
  refine ⟨k, ?_, ?_⟩
  · have h1 := Int.floor_le ((t - (a - Real.pi)) / (2 * Real.pi))
    have h2 : (⌊(t - (a - Real.pi)) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) ≤ t - (a - Real.pi) :=
      (le_div_iff₀ h2pi).mp h1
    simp only [k, Int.cast_neg, neg_mul]
    linarith
  · have h1 := Int.lt_floor_add_one ((t - (a - Real.pi)) / (2 * Real.pi))
    have h2 : t - (a - Real.pi) <
        ((⌊(t - (a - Real.pi)) / (2 * Real.pi)⌋ : ℝ) + 1) * (2 * Real.pi) :=
      (div_lt_iff₀ h2pi).mp h1
    simp only [k, Int.cast_neg, neg_mul]
    linarith

private lemma exists_shift_mod_pi (a t : ℝ) :
    ∃ k : ℤ, a ≤ t + k * Real.pi ∧ t + k * Real.pi < a + Real.pi := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  let k : ℤ := -⌊(t - a) / Real.pi⌋
  refine ⟨k, ?_, ?_⟩
  · have h1 := Int.floor_le ((t - a) / Real.pi)
    have h2 : (⌊(t - a) / Real.pi⌋ : ℝ) * Real.pi ≤ t - a := (le_div_iff₀ hpi).mp h1
    simp only [k, Int.cast_neg, neg_mul]
    linarith
  · have h1 := Int.lt_floor_add_one ((t - a) / Real.pi)
    have h2 : t - a < ((⌊(t - a) / Real.pi⌋ : ℝ) + 1) * Real.pi := (div_lt_iff₀ hpi).mp h1
    simp only [k, Int.cast_neg, neg_mul]
    linarith

private lemma cos_nonneg_imp_abs_le_pi_div_two {x : ℝ} (h1 : -Real.pi ≤ x) (h2 : x ≤ Real.pi)
    (hc : 0 ≤ Real.cos x) : -Real.pi / 2 ≤ x ∧ x ≤ Real.pi / 2 := by
  constructor
  · by_contra hlt
    push_neg at hlt
    have hneg : Real.cos x < 0 := by
      have : Real.cos x = Real.cos (-x) := (Real.cos_neg x).symm
      rw [this]
      exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
    linarith
  · by_contra hlt
    push_neg at hlt
    have hneg : Real.cos x < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hlt (by linarith)
    linarith

private lemma circle_arc_of_posLift {e₁ e₂ : E} (h1 : e₁ ∈ S2) (h2 : e₂ ∈ S2)
    (h12 : inner ℝ e₁ e₂ = 0) {Y : Set E} (hYc : IsClosed Y)
    (hYpos : ∀ u ∈ Y, ∀ v ∈ Y, 0 ≤ inner ℝ u v) {a : ℝ} (ha : circlePt e₁ e₂ a ∈ Y) :
    ∃ α β : ℝ, α ≤ β ∧ β - α ≤ Real.pi / 2 ∧
      circlePt e₁ e₂ α ∈ Y ∧ circlePt e₁ e₂ β ∈ Y ∧
      ∀ t : ℝ, (circlePt e₁ e₂ t ∈ Y ∨ -circlePt e₁ e₂ t ∈ Y) →
        ∃ k : ℤ, α ≤ t + k * Real.pi ∧ t + k * Real.pi ≤ β := by
  let S : Set ℝ := {s ∈ Set.Icc (a - Real.pi / 2) (a + Real.pi / 2) | circlePt e₁ e₂ s ∈ Y}
  have hSc : IsClosed S :=
    isClosed_Icc.inter (hYc.preimage (circlePt_continuous e₁ e₂))
  have hScomp : IsCompact S := isCompact_Icc.of_isClosed_subset hSc (fun _ h => h.1)
  have hSne : S.Nonempty := ⟨a, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ha⟩
  let α := sInf S
  let β := sSup S
  have hαS : α ∈ S := hScomp.isClosed.csInf_mem hSne hScomp.bddBelow
  have hβS : β ∈ S := hScomp.isClosed.csSup_mem hSne hScomp.bddAbove
  have hαβ : α ≤ β := le_trans (csInf_le hScomp.bddBelow ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ha⟩)
    (le_csSup hScomp.bddAbove ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ha⟩)
  have hdiff_le_pi : β - α ≤ Real.pi := by linarith [hαS.1.1, hβS.1.2]
  have hcos : 0 ≤ Real.cos (β - α) := by
    rw [← inner_circlePt h1 h2 h12 β α]
    exact hYpos _ hβS.2 _ hαS.2
  have hdiff : β - α ≤ Real.pi / 2 :=
    (cos_nonneg_imp_abs_le_pi_div_two (by linarith [Real.pi_pos]) hdiff_le_pi hcos).2
  refine ⟨α, β, hαβ, hdiff, hαS.2, hβS.2, ?_⟩
  have hmemY : ∀ t : ℝ, circlePt e₁ e₂ t ∈ Y → ∃ m : ℤ, α ≤ t + m * (2 * Real.pi) ∧
      t + m * (2 * Real.pi) ≤ β := by
    intro t ht
    obtain ⟨m, hm1, hm2⟩ := exists_shift_mod_two_pi a t
    let s := t + m * (2 * Real.pi)
    have hsY : circlePt e₁ e₂ s ∈ Y := by
      have : circlePt e₁ e₂ s = circlePt e₁ e₂ t := by
        simp [circlePt, s, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
      rw [this]; exact ht
    have hcs : 0 ≤ Real.cos (s - a) := by
      rw [← inner_circlePt h1 h2 h12 s a]
      exact hYpos _ hsY _ ha
    have hsI : s ∈ Set.Icc (a - Real.pi / 2) (a + Real.pi / 2) := by
      have h := cos_nonneg_imp_abs_le_pi_div_two (by linarith) (by linarith) hcs
      constructor <;> linarith
    have hsS : s ∈ S := ⟨hsI, hsY⟩
    exact ⟨m, csInf_le hScomp.bddBelow hsS, le_csSup hScomp.bddAbove hsS⟩
  intro t ht
  rcases ht with htY | hntY
  · obtain ⟨m, h1', h2'⟩ := hmemY t htY
    refine ⟨2 * m, ?_, ?_⟩
    · push_cast; linarith
    · push_cast; linarith
  · have htpi : circlePt e₁ e₂ (t + Real.pi) ∈ Y := by
      rw [circlePt_add_pi]; exact hntY
    obtain ⟨m, h1', h2'⟩ := hmemY (t + Real.pi) htpi
    refine ⟨2 * m + 1, ?_, ?_⟩
    · push_cast; linarith
    · push_cast; linarith

private lemma circle_not_covered_by_one {e₁ e₂ : E} (h1 : e₁ ∈ S2) (h2 : e₂ ∈ S2)
    (h12 : inner ℝ e₁ e₂ = 0) {Y : Set E} (hYpos : ∀ u ∈ Y, ∀ v ∈ Y, 0 ≤ inner ℝ u v) :
    ¬ ∀ t : ℝ, circlePt e₁ e₂ t ∈ Y ∨ -circlePt e₁ e₂ t ∈ Y := by
  intro hall
  have htrip : ∀ u v w : E, (u ∈ Y ∨ -u ∈ Y) → (v ∈ Y ∨ -v ∈ Y) → (w ∈ Y ∨ -w ∈ Y) →
      0 ≤ inner ℝ u v * inner ℝ u w * inner ℝ v w := by
    intro u v w hu hv hw
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> rcases hw with hw | hw
    · exact mul_nonneg (mul_nonneg (hYpos _ hu _ hv) (hYpos _ hu _ hw)) (hYpos _ hv _ hw)
    · have h := mul_nonneg (mul_nonneg (hYpos _ hu _ hv) (hYpos _ hu _ hw)) (hYpos _ hv _ hw)
      simp only [inner_neg_right] at h; linarith
    · have h := mul_nonneg (mul_nonneg (hYpos _ hu _ hv) (hYpos _ hu _ hw)) (hYpos _ hv _ hw)
      simp only [inner_neg_right, inner_neg_left] at h; linarith
    · have h := mul_nonneg (mul_nonneg (hYpos _ hu _ hv) (hYpos _ hu _ hw)) (hYpos _ hv _ hw)
      simp only [inner_neg_right, inner_neg_left, neg_neg] at h; linarith
    · have h := mul_nonneg (mul_nonneg (hYpos _ hu _ hv) (hYpos _ hu _ hw)) (hYpos _ hv _ hw)
      simp only [inner_neg_left] at h; linarith
    · have h := mul_nonneg (mul_nonneg (hYpos _ hu _ hv) (hYpos _ hu _ hw)) (hYpos _ hv _ hw)
      simp only [inner_neg_left, inner_neg_right, neg_neg] at h; linarith
    · have h := mul_nonneg (mul_nonneg (hYpos _ hu _ hv) (hYpos _ hu _ hw)) (hYpos _ hv _ hw)
      simp only [inner_neg_left, inner_neg_right, neg_neg] at h; linarith
    · have h := mul_nonneg (mul_nonneg (hYpos _ hu _ hv) (hYpos _ hu _ hw)) (hYpos _ hv _ hw)
      simp only [inner_neg_left, inner_neg_right, neg_neg] at h; linarith
  have h := htrip (circlePt e₁ e₂ 0) (circlePt e₁ e₂ (Real.pi / 3))
    (circlePt e₁ e₂ (2 * Real.pi / 3)) (hall 0) (hall _) (hall _)
  rw [inner_circlePt h1 h2 h12, inner_circlePt h1 h2 h12, inner_circlePt h1 h2 h12] at h
  have hc1 : Real.cos (0 - Real.pi / 3) = 1 / 2 := by
    rw [zero_sub, Real.cos_neg, Real.cos_pi_div_three]
  have hc2 : Real.cos (0 - 2 * Real.pi / 3) = -1 / 2 := by
    rw [zero_sub, Real.cos_neg, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  have hc3 : Real.cos (Real.pi / 3 - 2 * Real.pi / 3) = 1 / 2 := by
    rw [show Real.pi / 3 - 2 * Real.pi / 3 = -(Real.pi / 3) by ring, Real.cos_neg,
      Real.cos_pi_div_three]
  rw [hc1, hc2, hc3] at h
  norm_num at h

private lemma circle_two_cover {e₁ e₂ : E} (h1 : e₁ ∈ S2) (h2 : e₂ ∈ S2)
    (h12 : inner ℝ e₁ e₂ = 0) {Y₁ Y₂ : Set E}
    (hY1c : IsClosed Y₁) (hY2c : IsClosed Y₂)
    (hY1pos : ∀ u ∈ Y₁, ∀ v ∈ Y₁, 0 ≤ inner ℝ u v)
    (hY2pos : ∀ u ∈ Y₂, ∀ v ∈ Y₂, 0 ≤ inner ℝ u v)
    (hcov : ∀ t : ℝ, (circlePt e₁ e₂ t ∈ Y₁ ∨ -circlePt e₁ e₂ t ∈ Y₁) ∨
      (circlePt e₁ e₂ t ∈ Y₂ ∨ -circlePt e₁ e₂ t ∈ Y₂)) :
    ∃ θ : ℝ,
      circlePt e₁ e₂ θ ∈ Y₁ ∧ circlePt e₁ e₂ (θ + Real.pi / 2) ∈ Y₁ ∧
      ((circlePt e₁ e₂ (θ + Real.pi / 2) ∈ Y₂ ∧ -circlePt e₁ e₂ θ ∈ Y₂) ∨
       (-circlePt e₁ e₂ (θ + Real.pi / 2) ∈ Y₂ ∧ circlePt e₁ e₂ θ ∈ Y₂)) := by
  have hex1 : ∃ a : ℝ, circlePt e₁ e₂ a ∈ Y₁ := by
    by_contra h
    push_neg at h
    apply circle_not_covered_by_one h1 h2 h12 hY2pos
    intro t
    rcases hcov t with (h1' | h1') | h2'
    · exact absurd h1' (h t)
    · exfalso; apply h (t + Real.pi); rw [circlePt_add_pi]; exact h1'
    · exact h2'
  have hex2 : ∃ a : ℝ, circlePt e₁ e₂ a ∈ Y₂ := by
    by_contra h
    push_neg at h
    apply circle_not_covered_by_one h1 h2 h12 hY1pos
    intro t
    rcases hcov t with h1' | (h2' | h2')
    · exact h1'
    · exact absurd h2' (h t)
    · exfalso; apply h (t + Real.pi); rw [circlePt_add_pi]; exact h2'
  obtain ⟨a₁, ha₁⟩ := hex1
  obtain ⟨a₂, ha₂⟩ := hex2
  obtain ⟨α₁, β₁, hαβ₁, hd₁, hα₁Y, hβ₁Y, hcov₁⟩ := circle_arc_of_posLift h1 h2 h12 hY1c hY1pos ha₁
  obtain ⟨α₂', β₂', hαβ₂', hd₂', hα₂'Y, hβ₂'Y, hcov₂'⟩ :=
    circle_arc_of_posLift h1 h2 h12 hY2c hY2pos ha₂
  obtain ⟨m, hm1, hm2⟩ := exists_shift_mod_pi α₁ α₂'
  let α₂ := α₂' + m * Real.pi
  let β₂ := β₂' + m * Real.pi
  have hαβ₂ : α₂ ≤ β₂ := by linarith
  have hd₂ : β₂ - α₂ ≤ Real.pi / 2 := by linarith
  have hcov₂ : ∀ t : ℝ, (circlePt e₁ e₂ t ∈ Y₂ ∨ -circlePt e₁ e₂ t ∈ Y₂) →
      ∃ k : ℤ, α₂ ≤ t + k * Real.pi ∧ t + k * Real.pi ≤ β₂ := by
    intro t ht
    obtain ⟨k, hk1, hk2⟩ := hcov₂' t ht
    refine ⟨k + m, ?_, ?_⟩ <;> push_cast <;> linarith
  have hno_gap : ∀ t : ℝ, (∃ k : ℤ, α₁ ≤ t + k * Real.pi ∧ t + k * Real.pi ≤ β₁) ∨
      (∃ k : ℤ, α₂ ≤ t + k * Real.pi ∧ t + k * Real.pi ≤ β₂) := by
    intro t
    rcases hcov t with ht1 | ht2
    · exact Or.inl (hcov₁ t ht1)
    · exact Or.inr (hcov₂ t ht2)
  have hle1 : α₂ ≤ β₁ := by
    by_contra hlt
    push_neg at hlt
    let L := max β₁ (β₂ - Real.pi)
    have hL : L < α₂ := max_lt hlt (by linarith [Real.pi_pos])
    let t := (L + α₂) / 2
    have hLt : L < t := by dsimp only [t]; linarith
    have htα₂ : t < α₂ := by dsimp only [t]; linarith
    have hβ₁t : β₁ < t := lt_of_le_of_lt (le_max_left _ _) hLt
    have hβ₂t : β₂ - Real.pi < t := lt_of_le_of_lt (le_max_right _ _) hLt
    rcases hno_gap t with ⟨k, hk1, hk2⟩ | ⟨k, hk1, hk2⟩
    · have hk0 : k ≠ 0 := by rintro rfl; simp at hk2; linarith
      rcases Int.lt_or_gt_of_ne hk0 with hkn | hkp
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hkn
        nlinarith [Real.pi_pos]
      · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkp
        nlinarith [Real.pi_pos]
    · have hk0 : k ≠ 0 := by rintro rfl; simp at hk1; linarith
      rcases Int.lt_or_gt_of_ne hk0 with hkn | hkp
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hkn
        nlinarith [Real.pi_pos]
      · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkp
        nlinarith [Real.pi_pos]
  have hle2 : α₁ + Real.pi ≤ β₂ := by
    by_contra hlt
    push_neg at hlt
    let L := max β₂ (β₁)
    have hL : L < α₁ + Real.pi := max_lt hlt (by linarith [Real.pi_pos])
    let t := (L + (α₁ + Real.pi)) / 2
    have hLt : L < t := by dsimp only [t]; linarith
    have ht1 : t < α₁ + Real.pi := by dsimp only [t]; linarith
    have hβ₂t : β₂ < t := lt_of_le_of_lt (le_max_left _ _) hLt
    have hβ₁t : β₁ < t := lt_of_le_of_lt (le_max_right _ _) hLt
    rcases hno_gap t with ⟨k, hk1, hk2⟩ | ⟨k, hk1, hk2⟩
    · have hk0 : k ≠ 0 := by rintro rfl; simp at hk2; linarith
      rcases Int.lt_or_gt_of_ne hk0 with hkn | hkp
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hkn
        nlinarith [Real.pi_pos]
      · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkp
        nlinarith [Real.pi_pos]
    · have hk0 : k ≠ 0 := by rintro rfl; simp at hk2; linarith
      rcases Int.lt_or_gt_of_ne hk0 with hkn | hkp
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hkn
        nlinarith [Real.pi_pos]
      · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkp
        nlinarith [Real.pi_pos]
  have hβ₁eq : β₁ = α₁ + Real.pi / 2 := by linarith
  have hα₂eq : α₂ = α₁ + Real.pi / 2 := by linarith
  have hβ₂eq : β₂ = α₁ + Real.pi := by linarith
  refine ⟨α₁, hα₁Y, hβ₁eq ▸ hβ₁Y, ?_⟩
  rcases Int.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · left
    have hcos_eq : ∀ x : ℝ, circlePt e₁ e₂ (x + ((r + r : ℤ) : ℝ) * Real.pi) = circlePt e₁ e₂ x := by
      intro x
      have h' : x + ((r + r : ℤ) : ℝ) * Real.pi = x + (r : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [circlePt, circlePt, h', Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    constructor
    · rw [← hα₂eq]; dsimp only [α₂]; rw [hcos_eq]; exact hα₂'Y
    · rw [← circlePt_add_pi, ← hβ₂eq]; dsimp only [β₂]; rw [hcos_eq]; exact hβ₂'Y
  · right
    have hcos_neg : ∀ x : ℝ,
        circlePt e₁ e₂ (x + ((2 * r + 1 : ℤ) : ℝ) * Real.pi) = -circlePt e₁ e₂ x := by
      intro x
      have h' : x + ((2 * r + 1 : ℤ) : ℝ) * Real.pi = (x + Real.pi) + (r : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [circlePt, circlePt, h', Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
        Real.cos_add_pi, Real.sin_add_pi, neg_smul, neg_smul, ← neg_add]
    constructor
    · rw [← hα₂eq]; dsimp only [α₂]; rw [hcos_neg, neg_neg]; exact hα₂'Y
    · have := hcos_neg β₂'
      have h' : circlePt e₁ e₂ (α₁ + Real.pi) = -circlePt e₁ e₂ β₂' := by rw [← hβ₂eq]; exact this
      rw [circlePt_add_pi] at h'
      have heq : circlePt e₁ e₂ α₁ = circlePt e₁ e₂ β₂' := neg_inj.mp h'
      rw [heq]; exact hβ₂'Y

private lemma no_three_cover {Y₀ Y₁ Y₂ : Set E}
    (hY0c : IsClosed Y₀) (hY1c : IsClosed Y₁) (hY2c : IsClosed Y₂)
    (hY0sub : Y₀ ⊆ S2) (hY1sub : Y₁ ⊆ S2) (hY2sub : Y₂ ⊆ S2)
    (hY0pos : ∀ u ∈ Y₀, ∀ v ∈ Y₀, 0 ≤ inner ℝ u v)
    (hY1pos : ∀ u ∈ Y₁, ∀ v ∈ Y₁, 0 ≤ inner ℝ u v)
    (hY2pos : ∀ u ∈ Y₂, ∀ v ∈ Y₂, 0 ≤ inner ℝ u v)
    (hcov : ∀ v ∈ S2, (v ∈ Y₀ ∨ -v ∈ Y₀) ∨ (v ∈ Y₁ ∨ -v ∈ Y₁) ∨ (v ∈ Y₂ ∨ -v ∈ Y₂)) :
    False := by
  obtain ⟨n₀, hn₀S2, hn₀pos⟩ := strict_separator_of_posLift hY0c hY0sub hY0pos
  obtain ⟨e₁, he₁S2, he₁n₀⟩ := exists_perp_unit n₀ hn₀S2
  let e₂ := cross3 n₀ e₁
  have he₂S2 : e₂ ∈ S2 := cross3_mem_S2 hn₀S2 he₁S2 he₁n₀
  have he₂n₀ : inner ℝ n₀ e₂ = 0 := by rw [real_inner_comm]; exact inner_cross3_left n₀ e₁
  have he₁₂ : inner ℝ e₁ e₂ = 0 := by rw [real_inner_comm]; exact inner_cross3_right n₀ e₁
  have hcovC0 : ∀ t : ℝ, (circlePt e₁ e₂ t ∈ Y₁ ∨ -circlePt e₁ e₂ t ∈ Y₁) ∨
      (circlePt e₁ e₂ t ∈ Y₂ ∨ -circlePt e₁ e₂ t ∈ Y₂) := by
    intro t
    have hptS2 := circlePt_mem_S2 he₁S2 he₂S2 he₁₂ t
    have hptn0 : inner ℝ n₀ (circlePt e₁ e₂ t) = 0 := by
      simp [circlePt, inner_add_right, inner_smul_right, he₁n₀, he₂n₀]
    rcases hcov _ hptS2 with (h0 | h0) | h12'
    · exfalso; linarith [hn₀pos _ h0]
    · exfalso
      have := hn₀pos _ h0
      rw [inner_neg_right, hptn0, neg_zero] at this
      linarith
    · exact h12'
  obtain ⟨θ, hqY₁, hq'Y₁, hY₂case⟩ :=
    circle_two_cover he₁S2 he₂S2 he₁₂ hY1c hY2c hY1pos hY2pos hcovC0
  let q := circlePt e₁ e₂ θ
  let q' := circlePt e₁ e₂ (θ + Real.pi / 2)
  have hqS2 : q ∈ S2 := circlePt_mem_S2 he₁S2 he₂S2 he₁₂ θ
  have hq'S2 : q' ∈ S2 := circlePt_mem_S2 he₁S2 he₂S2 he₁₂ (θ + Real.pi / 2)
  have hqq' : inner ℝ q q' = 0 := by
    rw [inner_circlePt he₁S2 he₂S2 he₁₂]
    have : θ - (θ + Real.pi / 2) = -(Real.pi / 2) := by ring
    rw [this, Real.cos_neg, Real.cos_pi_div_two]
  have hqn0 : inner ℝ n₀ q = 0 := by
    simp [q, circlePt, inner_add_right, inner_smul_right, he₁n₀, he₂n₀]
  have hq'n0 : inner ℝ n₀ q' = 0 := by
    simp [q', circlePt, inner_add_right, inner_smul_right, he₁n₀, he₂n₀]
  have hY2_sign : ∀ x : E, (x ∈ Y₂ ∨ -x ∈ Y₂) → inner ℝ x q * inner ℝ x q' ≤ 0 := by
    intro x hx
    have haux : ∀ y ∈ Y₂, inner ℝ y q * inner ℝ y q' ≤ 0 := by
      intro y hy
      rcases hY₂case with ⟨hq'2, hnq2⟩ | ⟨hnq'2, hq2⟩
      · have h1' := hY2pos y hy q' hq'2
        have h2' := hY2pos y hy (-q) hnq2
        rw [inner_neg_right] at h2'
        nlinarith
      · have h1' := hY2pos y hy (-q') hnq'2
        have h2' := hY2pos y hy q hq2
        rw [inner_neg_right] at h1'
        nlinarith
    rcases hx with hx | hx
    · exact haux x hx
    · have := haux (-x) hx
      simp only [inner_neg_left] at this
      linarith
  -- Construct orthogonal pair on D(phi) = span(u(phi), n₀) for phi = π/6 and phi = π/3
  have hDpair : ∀ φ : ℝ, 0 < Real.cos φ → 0 < Real.sin φ →
      ∃ α : ℝ, 0 < Real.cos α ∧ 0 < Real.sin α ∧
        (Real.cos α • circlePt q q' φ + Real.sin α • n₀) ∈ Y₁ ∧
        (Real.sin α • circlePt q q' φ - Real.cos α • n₀) ∈ Y₁ := by
    intro φ hcφ hsφ
    let u := circlePt q q' φ
    have huS2 : u ∈ S2 := circlePt_mem_S2 hqS2 hq'S2 hqq' φ
    have hun0 : inner ℝ u n₀ = 0 := by
      rw [real_inner_comm]
      simp [u, circlePt, inner_add_right, inner_smul_right, hqn0, hq'n0]
    have hcovD : ∀ t : ℝ, (circlePt u n₀ t ∈ Y₀ ∨ -circlePt u n₀ t ∈ Y₀) ∨
        (circlePt u n₀ t ∈ Y₁ ∨ -circlePt u n₀ t ∈ Y₁) := by
      have hopen : ∀ t : ℝ, Real.cos t ≠ 0 →
          (circlePt u n₀ t ∈ Y₀ ∨ -circlePt u n₀ t ∈ Y₀) ∨
          (circlePt u n₀ t ∈ Y₁ ∨ -circlePt u n₀ t ∈ Y₁) := by
        intro t hct
        have hS := circlePt_mem_S2 huS2 hn₀S2 hun0 t
        rcases hcov _ hS with h0 | h1' | h2'
        · exact Or.inl h0
        · exact Or.inr h1'
        · exfalso
          have hle := hY2_sign _ h2'
          have hq'q : inner ℝ q' q = 0 := by rw [real_inner_comm]; exact hqq'
          have hxq : inner ℝ (circlePt u n₀ t) q = Real.cos t * Real.cos φ := by
            simp only [circlePt, u, inner_add_left, inner_smul_left, RCLike.conj_to_real,
              inner_self_of_mem_S2 hqS2, hq'q, hqn0]
            ring
          have hxq' : inner ℝ (circlePt u n₀ t) q' = Real.cos t * Real.sin φ := by
            simp only [circlePt, u, inner_add_left, inner_smul_left, RCLike.conj_to_real,
              inner_self_of_mem_S2 hq'S2, hqq', hq'n0]
            ring
          rw [hxq, hxq'] at hle
          have hpos : 0 < (Real.cos t) ^ 2 * (Real.cos φ * Real.sin φ) :=
            mul_pos (sq_pos_of_ne_zero hct) (mul_pos hcφ hsφ)
          nlinarith
      intro t
      by_cases hct : Real.cos t ≠ 0
      · exact hopen t hct
      · push_neg at hct
        let K01 : Set E := (Y₀ ∪ Neg.neg '' Y₀) ∪ (Y₁ ∪ Neg.neg '' Y₁)
        have hK01c : IsClosed K01 :=
          (hY0c.union ((Homeomorph.neg E).isClosedMap _ hY0c)).union
            (hY1c.union ((Homeomorph.neg E).isClosedMap _ hY1c))
        have hseq : Filter.Tendsto (fun n : ℕ => circlePt u n₀ (t + 1 / (((n + 9 : ℕ) : ℝ) + 1)))
            Filter.atTop (nhds (circlePt u n₀ t)) := by
          have h1' : Filter.Tendsto (fun n : ℕ => t + 1 / (((n + 9 : ℕ) : ℝ) + 1)) Filter.atTop (nhds t) := by
            have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 9 : ℕ) : ℝ) + 1)) Filter.atTop (nhds 0) :=
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 9)
            simpa only [add_zero] using tendsto_const_nhds.add h0
          exact (circlePt_continuous u n₀).continuousAt.tendsto.comp h1'
        have hmem_seq : ∀ n : ℕ, circlePt u n₀ (t + 1 / (((n + 9 : ℕ) : ℝ) + 1)) ∈ K01 := by
          intro n
          have hε0 : 0 < 1 / (((n + 9 : ℕ) : ℝ) + 1) := by positivity
          have hε1 : 1 / (((n + 9 : ℕ) : ℝ) + 1) < Real.pi / 2 := by
            have : (1 : ℝ) / (((n + 9 : ℕ) : ℝ) + 1) ≤ 1 / 10 := by
              apply one_div_le_one_div_of_le (by norm_num)
              push_cast; linarith
            linarith [Real.pi_gt_three]
          have hne : Real.cos (t + 1 / (((n + 9 : ℕ) : ℝ) + 1)) ≠ 0 := by
            rw [Real.cos_add, hct, zero_mul, zero_sub, neg_ne_zero]
            have hs1 : Real.sin t ≠ 0 := by
              have := Real.cos_sq_add_sin_sq t
              rw [hct] at this
              intro hs0; rw [hs0] at this; norm_num at this
            have hs2 : Real.sin (1 / (((n + 9 : ℕ) : ℝ) + 1)) ≠ 0 :=
              (Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith [Real.pi_pos])).ne'
            exact mul_ne_zero hs1 hs2
          rcases hopen _ hne with (h | h) | (h | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr ⟨-circlePt u n₀ _, h, neg_neg _⟩)
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr ⟨-circlePt u n₀ _, h, neg_neg _⟩)
        have hlim : circlePt u n₀ t ∈ K01 := hK01c.mem_of_tendsto hseq (Filter.Eventually.of_forall hmem_seq)
        rcases hlim with (h | ⟨y, hy, heq⟩) | (h | ⟨y, hy, heq⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (by rw [← heq, neg_neg]; exact hy))
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (by rw [← heq, neg_neg]; exact hy))
    obtain ⟨β, hβ0, hβ'0, hY1case⟩ :=
      circle_two_cover huS2 hn₀S2 hun0 hY0c hY1c hY0pos hY1pos hcovD
    -- Find α ∈ [0, π/2) such that circlePt u n₀ α and circlePt u n₀ (α + π/2) are the same pair of lines
    have hshift : ∃ k : ℤ, 0 ≤ β + k * (Real.pi / 2) ∧ β + k * (Real.pi / 2) < Real.pi / 2 := by
      have hp2 : (0 : ℝ) < Real.pi / 2 := by positivity
      let k : ℤ := -⌊β / (Real.pi / 2)⌋
      refine ⟨k, ?_, ?_⟩
      · have := (le_div_iff₀ hp2).mp (Int.floor_le (β / (Real.pi / 2)))
        simp only [k, Int.cast_neg, neg_mul]; linarith
      · have := (div_lt_iff₀ hp2).mp (Int.lt_floor_add_one (β / (Real.pi / 2)))
        simp only [k, Int.cast_neg, neg_mul]; linarith
    obtain ⟨k, hk0, hk1⟩ := hshift
    let α := β + k * (Real.pi / 2)
    have hpair_mem : ∀ X : Set E, (circlePt u n₀ β ∈ X ∨ -circlePt u n₀ β ∈ X) →
        (circlePt u n₀ (β + Real.pi / 2) ∈ X ∨ -circlePt u n₀ (β + Real.pi / 2) ∈ X) →
        (circlePt u n₀ α ∈ X ∨ -circlePt u n₀ α ∈ X) ∧
        (circlePt u n₀ (α + Real.pi / 2) ∈ X ∨ -circlePt u n₀ (α + Real.pi / 2) ∈ X) := by
      intro X hA hB
      have hstep_mod : ∀ m : ℤ,
          circlePt u n₀ (β + m * (Real.pi / 2)) = circlePt u n₀ β ∨
          circlePt u n₀ (β + m * (Real.pi / 2)) = -circlePt u n₀ β ∨
          circlePt u n₀ (β + m * (Real.pi / 2)) = circlePt u n₀ (β + Real.pi / 2) ∨
          circlePt u n₀ (β + m * (Real.pi / 2)) = -circlePt u n₀ (β + Real.pi / 2) := by
        intro m
        rcases Int.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · have heq : β + ((r + r : ℤ) : ℝ) * (Real.pi / 2) = β + (r : ℝ) * Real.pi := by
            push_cast; ring
          rw [heq]
          rcases circlePt_add_int_mul_pi u n₀ β r with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · have heq : β + ((2 * r + 1 : ℤ) : ℝ) * (Real.pi / 2) =
              (β + Real.pi / 2) + (r : ℝ) * Real.pi := by
            push_cast; ring
          rw [heq]
          rcases circlePt_add_int_mul_pi u n₀ (β + Real.pi / 2) r with h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
      have huse : ∀ m : ℤ,
          circlePt u n₀ (β + m * (Real.pi / 2)) ∈ X ∨ -circlePt u n₀ (β + m * (Real.pi / 2)) ∈ X := by
        intro m
        rcases hstep_mod m with h | h | h | h
        · rw [h]; exact hA
        · rw [h, neg_neg]; exact hA.symm
        · rw [h]; exact hB
        · rw [h, neg_neg]; exact hB.symm
      refine ⟨huse k, ?_⟩
      have heq : α + Real.pi / 2 = β + ((k + 1 : ℤ) : ℝ) * (Real.pi / 2) := by
        simp only [α]; push_cast; ring
      rw [heq]
      exact huse (k + 1)
    have hαY0 := (hpair_mem Y₀ (Or.inl hβ0) (Or.inl hβ'0)).1
    have hαY1 := hpair_mem Y₁
      (by rcases hY1case with ⟨_, h⟩ | ⟨_, h⟩; exact Or.inr h; exact Or.inl h)
      (by rcases hY1case with ⟨h, _⟩ | ⟨h, _⟩; exact Or.inl h; exact Or.inr h)
    have hαpos : 0 < α := by
      rcases lt_or_eq_of_le hk0 with hlt | heq
      · exact hlt
      · exfalso
        have hα0 : α = 0 := heq.symm
        have huY0 : u ∈ Y₀ ∨ -u ∈ Y₀ := by
          rw [hα0] at hαY0
          simpa [circlePt] using hαY0
        rcases huY0 with h | h
        · have := hn₀pos u h; rw [real_inner_comm] at this; linarith
        · have := hn₀pos (-u) h; rw [inner_neg_right, real_inner_comm, hun0, neg_zero] at this; linarith
    have hαlt : α < Real.pi / 2 := hk1
    have hcα : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hαlt⟩
    have hsα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hαpos (by linarith [Real.pi_pos])
    have hq'q : inner ℝ q' q = 0 := by rw [real_inner_comm]; exact hqq'
    refine ⟨α, hcα, hsα, ?_, ?_⟩
    · rcases hαY1.1 with h | h
      · exact h
      · exfalso
        have hdot := hY1pos _ h q hqY₁
        have hcalc : inner ℝ (-circlePt u n₀ α) q = -(Real.cos α * Real.cos φ) := by
          simp only [inner_neg_left, circlePt, u, inner_add_left, inner_smul_left,
            RCLike.conj_to_real, inner_self_of_mem_S2 hqS2, hq'q, hqn0]
          ring
        rw [hcalc] at hdot
        nlinarith [mul_pos hcα hcφ]
    · have heq : Real.sin α • u - Real.cos α • n₀ = -circlePt u n₀ (α + Real.pi / 2) := by
        simp only [circlePt, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, neg_smul, neg_add,
          neg_neg, sub_eq_add_neg]
      rw [heq]
      rcases hαY1.2 with h | h
      · exfalso
        have hdot := hY1pos _ h q hqY₁
        have hcalc : inner ℝ (circlePt u n₀ (α + Real.pi / 2)) q = -(Real.sin α * Real.cos φ) := by
          simp only [circlePt, u, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
            inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_self_of_mem_S2 hqS2,
            hq'q, hqn0]
          ring
        rw [hcalc] at hdot
        nlinarith [mul_pos hsα hcφ]
      · exact h
  have hc1 : 0 < Real.cos (Real.pi / 6) := by
    rw [Real.cos_pi_div_six]; positivity
  have hs1 : 0 < Real.sin (Real.pi / 6) := by
    rw [Real.sin_pi_div_six]; norm_num
  have hc2 : 0 < Real.cos (Real.pi / 3) := by
    rw [Real.cos_pi_div_three]; norm_num
  have hs2 : 0 < Real.sin (Real.pi / 3) := by
    rw [Real.sin_pi_div_three]; positivity
  obtain ⟨α₁, hcα₁, hsα₁, ha₁, hb₁⟩ := hDpair (Real.pi / 6) hc1 hs1
  obtain ⟨α₂, hcα₂, hsα₂, ha₂, hb₂⟩ := hDpair (Real.pi / 3) hc2 hs2
  have hu12 : inner ℝ (circlePt q q' (Real.pi / 6)) (circlePt q q' (Real.pi / 3)) =
      Real.sqrt 3 / 2 := by
    rw [inner_circlePt hqS2 hq'S2 hqq',
      show Real.pi / 6 - Real.pi / 3 = -(Real.pi / 6) by ring, Real.cos_neg, Real.cos_pi_div_six]
  have hu21 : inner ℝ (circlePt q q' (Real.pi / 3)) (circlePt q q' (Real.pi / 6)) =
      Real.sqrt 3 / 2 := by rw [real_inner_comm]; exact hu12
  have hun : ∀ φ, inner ℝ (circlePt q q' φ) n₀ = 0 := fun φ => by
    rw [real_inner_comm]; simp [circlePt, inner_add_right, inner_smul_right, hqn0, hq'n0]
  have hnu : ∀ φ, inner ℝ n₀ (circlePt q q' φ) = 0 := fun φ => by
    rw [real_inner_comm]; exact hun φ
  have h12' : 0 ≤ inner ℝ (Real.cos α₁ • circlePt q q' (Real.pi / 6) + Real.sin α₁ • n₀)
      (Real.sin α₂ • circlePt q q' (Real.pi / 3) - Real.cos α₂ • n₀) := hY1pos _ ha₁ _ hb₂
  have h21' : 0 ≤ inner ℝ (Real.cos α₂ • circlePt q q' (Real.pi / 3) + Real.sin α₂ • n₀)
      (Real.sin α₁ • circlePt q q' (Real.pi / 6) - Real.cos α₁ • n₀) := hY1pos _ ha₂ _ hb₁
  simp only [inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    hun, hnu, inner_self_of_mem_S2 hn₀S2, hu12] at h12'
  simp only [inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    hun, hnu, inner_self_of_mem_S2 hn₀S2, hu21] at h21'
  have hi1 : Real.sin α₁ * Real.cos α₂ ≤ Real.cos α₁ * Real.sin α₂ * (Real.sqrt 3 / 2) := by
    linarith
  have hi2 : Real.sin α₂ * Real.cos α₁ ≤ Real.cos α₂ * Real.sin α₁ * (Real.sqrt 3 / 2) := by
    linarith
  have hmul : (Real.sin α₁ * Real.cos α₂) * (Real.sin α₂ * Real.cos α₁) ≤
      (Real.cos α₁ * Real.sin α₂ * (Real.sqrt 3 / 2)) *
      (Real.cos α₂ * Real.sin α₁ * (Real.sqrt 3 / 2)) :=
    mul_le_mul hi1 hi2 (mul_nonneg hsα₂.le hcα₁.le) (by positivity)
  have hsq3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hposP : 0 < Real.sin α₁ * Real.cos α₂ * (Real.sin α₂ * Real.cos α₁) :=
    mul_pos (mul_pos hsα₁ hcα₂) (mul_pos hsα₂ hcα₁)
  nlinarith

private lemma exists_not_perp_finset_near (F : Finset E) (hF : ∀ u ∈ F, u ∈ S2)
    (x : E) (hx : x ∈ S2) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ S2, ‖y - x‖ < ε ∧ ∀ u ∈ F, inner ℝ y u ≠ 0 := by
  -- Pick a unit vector v ⊥ x and look at circlePt x v t for small t
  -- Better: find v ∈ S2 with v ⊥ x such that ∀ u ∈ F, inner x u = 0 → inner v u ≠ 0
  obtain ⟨e₁, he₁S2, he₁x⟩ := exists_perp_unit x hx
  let e₂ := cross3 x e₁
  have he₂S2 : e₂ ∈ S2 := cross3_mem_S2 hx he₁S2 he₁x
  have he₂x : inner ℝ x e₂ = 0 := by rw [real_inner_comm]; exact inner_cross3_left x e₁
  have he₁₂ : inner ℝ e₁ e₂ = 0 := by rw [real_inner_comm]; exact inner_cross3_right x e₁
  -- On circlePt e₁ e₂ θ, for each u ∈ F with inner x u = 0, u ⊥ x so u ∈ span(e₁, e₂),
  -- hence inner (circlePt e₁ e₂ θ) u = 0 for at most 2 values of θ in [0, π) — simpler:
  -- use a finite set of bad angles or just pick a rational slope s so (e₁ + s • e₂) ̸⊥ u!
  have hv_exists : ∃ v ∈ S2, inner ℝ x v = 0 ∧ ∀ u ∈ F, inner ℝ x u = 0 → inner ℝ v u ≠ 0 := by
    -- Look at w(s) = e₁ + s • e₂ for s : ℝ. For each u ∈ F with inner x u = 0,
    -- inner (e₁ + s • e₂) u = inner e₁ u + s * inner e₂ u.
    -- Since u ∈ S2 and inner x u = 0, (inner e₁ u, inner e₂ u) ≠ (0, 0), so at most one s gives 0!
    let bad : Finset ℝ := F.image fun u => -(inner ℝ e₁ u) / (inner ℝ e₂ u)
    obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset bad
    let w := e₁ + s • e₂
    have hwne : w ≠ 0 := by
      intro h0
      have := congrArg (fun z => inner ℝ e₁ z) h0
      simp [w, inner_add_right, inner_smul_right, inner_self_of_mem_S2 he₁S2, he₁₂] at this
      exact ne_zero_of_mem_S2 he₁S2 this
    have hwnpos : 0 < ‖w‖ := norm_pos_iff.mpr hwne
    refine ⟨‖w‖⁻¹ • w, ?_, ?_, ?_⟩
    · change ‖‖w‖⁻¹ • w‖ = 1
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwnpos.ne']
    · simp [w, inner_smul_right, inner_add_right, he₁x, he₂x]
    · intro u hu hxu
      rw [inner_smul_left, RCLike.conj_to_real]
      apply mul_ne_zero (inv_ne_zero hwnpos.ne')
      simp only [w, inner_add_left, inner_smul_left, RCLike.conj_to_real]
      intro h0
      by_cases h2u : inner ℝ e₂ u = 0
      · rw [h2u, mul_zero, add_zero] at h0
        have hsq := inner_expand_triple hx he₁S2 he₂S2 he₁x he₂x he₁₂ u u
        rw [inner_self_of_mem_S2 (hF u hu), hxu, h0, h2u] at hsq
        norm_num at hsq
      · apply hs
        refine Finset.mem_image.mpr ⟨u, hu, ?_⟩
        field_simp [h2u]
        linarith
  obtain ⟨v, hvS2, hxv, hvF⟩ := hv_exists
  -- Now look at y(t) = (x + t • v) / ‖x + t • v‖ for small t > 0!
  -- inner (x + t • v) u = inner x u + t * inner v u.
  -- For each u ∈ F, either inner x u ≠ 0 (at most one t makes it 0) or inner x u = 0 (then inner v u ≠ 0, so NEVER 0 for t > 0!).
  let badT : Finset ℝ := F.image fun u => -(inner ℝ x u) / (inner ℝ v u)
  have hinf : (Set.Ioo (0 : ℝ) (min 1 (ε / 2))).Infinite :=
    Set.Ioo_infinite (lt_min one_pos (by linarith))
  obtain ⟨t, htI, htbad⟩ := hinf.exists_notMem_finset badT
  have ht0 : 0 < t := htI.1
  have ht1 : t < ε / 2 := lt_of_lt_of_le htI.2 (min_le_right _ _)
  let w := x + t • v
  have hwn2 : ‖w‖ ^ 2 = 1 + t ^ 2 := by
    rw [norm_add_sq_real, hx, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, hvS2, mul_one,
      inner_smul_right, hxv]
    ring
  have hwn_ge : 1 ≤ ‖w‖ := by nlinarith [norm_nonneg w, sq_nonneg t]
  have hwn_pos : 0 < ‖w‖ := by linarith
  let y := ‖w‖⁻¹ • w
  refine ⟨y, ?_, ?_, ?_⟩
  · change ‖‖w‖⁻¹ • w‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn_pos.ne']
  · have hdist : ‖y - x‖ ^ 2 ≤ 2 * t ^ 2 := by
      have hyw : ‖y‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn_pos.ne']
      have hx' : ‖x‖ = 1 := hx
      have hvx : inner ℝ v x = 0 := by rw [real_inner_comm]; exact hxv
      rw [norm_sub_sq_real, hyw, hx']
      have hyx : inner ℝ y x = ‖w‖⁻¹ := by
        simp only [y, w, inner_smul_left, inner_add_left, RCLike.conj_to_real,
          inner_self_of_mem_S2 hx, hvx, mul_zero, add_zero, mul_one]
      rw [hyx]
      have htlt1 : t < 1 := lt_of_lt_of_le htI.2 (min_le_left _ _)
      have hmul : (1 - t ^ 2) * ‖w‖ ≤ 1 := by
        have hsq : ((1 - t ^ 2) * ‖w‖) ^ 2 ≤ 1 := by
          rw [mul_pow, hwn2]
          have h1 : (1 - t ^ 2) ^ 2 * (1 + t ^ 2) = 1 - t ^ 2 * (1 + t ^ 2 * (1 - t ^ 2)) := by ring
          have h2 : 0 ≤ 1 - t ^ 2 := by nlinarith
          have h3 : 0 ≤ t ^ 2 * (1 + t ^ 2 * (1 - t ^ 2)) := by positivity
          linarith
        nlinarith [norm_nonneg w]
      have hinv : 1 - t ^ 2 ≤ ‖w‖⁻¹ := by
        have := (le_div_iff₀ hwn_pos).mpr hmul
        rwa [one_div] at this
      nlinarith
    have : ‖y - x‖ ^ 2 < ε ^ 2 := by nlinarith [sq_nonneg t]
    nlinarith [norm_nonneg (y - x)]
  · intro u hu
    rw [inner_smul_left, RCLike.conj_to_real]
    apply mul_ne_zero (inv_ne_zero hwn_pos.ne')
    simp only [w, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    intro h0
    by_cases hxu : inner ℝ x u = 0
    · rw [hxu, zero_add] at h0
      exact (mul_eq_zero.mp h0).elim ht0.ne' (hvF u hu hxu)
    · by_cases hvu : inner ℝ v u = 0
      · rw [hvu, mul_zero, add_zero] at h0; exact hxu h0
      · apply htbad
        refine Finset.mem_image.mpr ⟨u, hu, ?_⟩
        field_simp [hvu]
        linarith

/-! ### Section 5: Polar Duality and Disjointness of Open Duals -/

private def dualOpen (Y : Set E) : Set E :=
  {v ∈ S2 | ∀ w ∈ Y, 0 < inner ℝ v w}

private def dualClosed (Y : Set E) : Set E :=
  {v ∈ S2 | ∀ w ∈ Y, 0 ≤ inner ℝ v w}

private lemma dualOpen_open_in_S2 {Y : Set E} (hYc : IsClosed Y) (hYsub : Y ⊆ S2)
    (hYne : Y.Nonempty) :
    ∀ v ∈ dualOpen Y, ∃ δ > 0, ∀ v' ∈ S2, ‖v' - v‖ < δ → v' ∈ dualOpen Y := by
  intro v hv
  have hYcomp : IsCompact Y := compact_of_closed_subset_S2 hYc hYsub
  have hcont : Continuous (fun w : E => inner ℝ v w) := continuous_const.inner continuous_id
  obtain ⟨w₀, hw₀, hmin⟩ := hYcomp.exists_isMinOn hYne hcont.continuousOn
  have hδ : 0 < inner ℝ v w₀ := hv.2 w₀ hw₀
  refine ⟨inner ℝ v w₀, hδ, fun v' hv'S2 hdist => ⟨hv'S2, fun w hw => ?_⟩⟩
  have hle : inner ℝ v w₀ ≤ inner ℝ v w := hmin hw
  have hcs : |inner ℝ (v' - v) w| ≤ ‖v' - v‖ * ‖w‖ := abs_real_inner_le_norm (v' - v) w
  rw [hYsub hw, mul_one, inner_sub_left] at hcs
  have := (abs_le.mp hcs).1
  linarith

private lemma dualOpen_disjoint_neg {Y : Set E} (hYne : Y.Nonempty) :
    Disjoint (dualOpen Y) (Neg.neg '' dualOpen Y) := by
  rw [Set.disjoint_left]
  rintro v hv ⟨v', hv', hneg⟩
  obtain ⟨w, hw⟩ := hYne
  have h1 := hv.2 w hw
  have h2 := hv'.2 w hw
  rw [← hneg, inner_neg_left] at h1
  linarith

private lemma dualOpen_disjoint_pair {K : Fin 4 → Set E} {Y : Fin 4 → Set E}
    (hYc : ∀ i, IsClosed (Y i)) (hYsub : ∀ i, Y i ⊆ S2) (hYne : ∀ i, (Y i).Nonempty)
    (hYpos : ∀ i, ∀ u ∈ Y i, ∀ v ∈ Y i, 0 ≤ inner ℝ u v)
    (hKeq : ∀ i, K i = Y i ∪ Neg.neg '' Y i)
    (hKt : ∀ i, IsTripleNonneg (K i))
    (hcov : ∀ v ∈ S2, ∃ i, v ∈ K i)
    {i j : Fin 4} (hij : i ≠ j) :
    Disjoint (dualOpen (Y i) ∪ Neg.neg '' dualOpen (Y i))
      (dualOpen (Y j) ∪ Neg.neg '' dualOpen (Y j)) := by
  rw [Set.disjoint_left]
  intro p hpi hpj
  -- Find the other two indices k, l : Fin 4
  have hex_kl : ∃ k l : Fin 4, k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ k ≠ l ∧
      ∀ m : Fin 4, m = i ∨ m = j ∨ m = k ∨ m = l := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
      (first
        | exact ⟨2, 3, by decide, by decide, by decide, by decide, by decide, fun m => by fin_cases m <;> simp⟩
        | exact ⟨1, 3, by decide, by decide, by decide, by decide, by decide, fun m => by fin_cases m <;> simp⟩
        | exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide, fun m => by fin_cases m <;> simp⟩
        | exact ⟨0, 3, by decide, by decide, by decide, by decide, by decide, fun m => by fin_cases m <;> simp⟩
        | exact ⟨0, 2, by decide, by decide, by decide, by decide, by decide, fun m => by fin_cases m <;> simp⟩
        | exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide, fun m => by fin_cases m <;> simp⟩)
  obtain ⟨k, l, hki, hkj, hli, hlj, hkl, hall4⟩ := hex_kl
  have hpS2 : p ∈ S2 := by
    rcases hpi with h | ⟨p', hp', rfl⟩
    · exact h.1
    · exact neg_mem_S2 hp'.1
  have hnot_perp : ∀ m : Fin 4, ∀ r : E, (r ∈ dualOpen (Y m) ∨ r ∈ Neg.neg '' dualOpen (Y m)) →
      ∀ x ∈ K m, inner ℝ r x ≠ 0 := by
    intro m r hr x hx
    rw [hKeq m] at hx
    rcases hr with hr | ⟨r', hr', rfl⟩ <;> rcases hx with hx | ⟨x', hx', rfl⟩
    · exact (hr.2 x hx).ne'
    · rw [inner_neg_right]; exact neg_ne_zero.mpr (hr.2 x' hx').ne'
    · rw [inner_neg_left]; exact neg_ne_zero.mpr (hr'.2 x hx).ne'
    · rw [inner_neg_left, inner_neg_right, neg_neg]; exact (hr'.2 x' hx').ne'
  -- Step 1: p^⊥ ⊆ K k ∪ K l
  obtain ⟨e₁, he₁S2, he₁p⟩ := exists_perp_unit p hpS2
  let e₂ := cross3 p e₁
  have he₂S2 : e₂ ∈ S2 := cross3_mem_S2 hpS2 he₁S2 he₁p
  have he₂p : inner ℝ p e₂ = 0 := by rw [real_inner_comm]; exact inner_cross3_left p e₁
  have he₁₂ : inner ℝ e₁ e₂ = 0 := by rw [real_inner_comm]; exact inner_cross3_right p e₁
  have hcovP : ∀ t : ℝ, (circlePt e₁ e₂ t ∈ Y k ∨ -circlePt e₁ e₂ t ∈ Y k) ∨
      (circlePt e₁ e₂ t ∈ Y l ∨ -circlePt e₁ e₂ t ∈ Y l) := by
    intro t
    have hptS2 := circlePt_mem_S2 he₁S2 he₂S2 he₁₂ t
    have hptp : inner ℝ p (circlePt e₁ e₂ t) = 0 := by
      simp [circlePt, inner_add_right, inner_smul_right, he₁p, he₂p]
    obtain ⟨m, hm⟩ := hcov _ hptS2
    rcases hall4 m with hmi | hmj | hmk | hml
    · rw [hmi] at hm; exact absurd hptp (hnot_perp i p hpi _ hm)
    · rw [hmj] at hm; exact absurd hptp (hnot_perp j p hpj _ hm)
    · left; rw [hmk, hKeq k] at hm
      rcases hm with h | ⟨y, hy, heq⟩
      · exact Or.inl h
      · exact Or.inr (by rw [← heq, neg_neg]; exact hy)
    · right; rw [hml, hKeq l] at hm
      rcases hm with h | ⟨y, hy, heq⟩
      · exact Or.inl h
      · exact Or.inr (by rw [← heq, neg_neg]; exact hy)
  obtain ⟨θ, hqYk, hq'Yk, hYlcase⟩ :=
    circle_two_cover he₁S2 he₂S2 he₁₂ (hYc k) (hYc l) (hYpos k) (hYpos l) hcovP
  let q := circlePt e₁ e₂ θ
  let q' := circlePt e₁ e₂ (θ + Real.pi / 2)
  have hqS2 : q ∈ S2 := circlePt_mem_S2 he₁S2 he₂S2 he₁₂ θ
  have hq'S2 : q' ∈ S2 := circlePt_mem_S2 he₁S2 he₂S2 he₁₂ (θ + Real.pi / 2)
  have hqq' : inner ℝ q q' = 0 := by
    rw [inner_circlePt he₁S2 he₂S2 he₁₂, show θ - (θ + Real.pi / 2) = -(Real.pi / 2) by ring,
      Real.cos_neg, Real.cos_pi_div_two]
  have hqp : inner ℝ p q = 0 := by
    simp [q, circlePt, inner_add_right, inner_smul_right, he₁p, he₂p]
  have hq'p : inner ℝ p q' = 0 := by
    simp [q', circlePt, inner_add_right, inner_smul_right, he₁p, he₂p]
  have hKk_sign : ∀ x ∈ K k, 0 ≤ inner ℝ x q * inner ℝ x q' := by
    intro x hx
    rw [hKeq k] at hx
    rcases hx with hx | ⟨x', hx', rfl⟩
    · exact mul_nonneg (hYpos k x hx q hqYk) (hYpos k x hx q' hq'Yk)
    · simp only [inner_neg_left, neg_mul, mul_neg, neg_neg]
      exact mul_nonneg (hYpos k x' hx' q hqYk) (hYpos k x' hx' q' hq'Yk)
  -- Step 2: Perturb p to p' = (p + ε(q + q')) / ‖...‖ inside the open intersection
  have hopen_symm : ∀ m : Fin 4, ∀ r, (r ∈ dualOpen (Y m) ∨ r ∈ Neg.neg '' dualOpen (Y m)) →
      ∃ δ > 0, ∀ r' ∈ S2, ‖r' - r‖ < δ → (r' ∈ dualOpen (Y m) ∨ r' ∈ Neg.neg '' dualOpen (Y m)) := by
    intro m r hr
    rcases hr with hr | ⟨r₀, hr₀, rfl⟩
    · obtain ⟨δ, hδ, h⟩ := dualOpen_open_in_S2 (hYc m) (hYsub m) (hYne m) r hr
      exact ⟨δ, hδ, fun r' hr' hd => Or.inl (h r' hr' hd)⟩
    · obtain ⟨δ, hδ, h⟩ := dualOpen_open_in_S2 (hYc m) (hYsub m) (hYne m) r₀ hr₀
      refine ⟨δ, hδ, fun r' hr' hd => Or.inr ⟨-r', h (-r') (neg_mem_S2 hr') ?_, neg_neg r'⟩⟩
      have : -r' - r₀ = -(r' - -r₀) := by abel
      rw [this, norm_neg]
      exact hd
  obtain ⟨δ₁, hδ₁, hopen₁⟩ := hopen_symm i p hpi
  obtain ⟨δ₂, hδ₂, hopen₂⟩ := hopen_symm j p hpj
  let ε : ℝ := min (1 / 2) (min δ₁ δ₂ / 4)
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 / 2 := min_le_left _ _
  have hεd1 : 2 * ε < δ₁ := by
    have : ε ≤ min δ₁ δ₂ / 4 := min_le_right _ _
    linarith [min_le_left δ₁ δ₂]
  have hεd2 : 2 * ε < δ₂ := by
    have : ε ≤ min δ₁ δ₂ / 4 := min_le_right _ _
    linarith [min_le_right δ₁ δ₂]
  let v_raw := p + ε • q + ε • q'
  have hqp' : inner ℝ q p = 0 := by rw [real_inner_comm]; exact hqp
  have hq'p' : inner ℝ q' p = 0 := by rw [real_inner_comm]; exact hq'p
  have hq'q : inner ℝ q' q = 0 := by rw [real_inner_comm]; exact hqq'
  have hv_norm2 : ‖v_raw‖ ^ 2 = 1 + 2 * ε ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [v_raw, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, inner_self_of_mem_S2 hpS2, inner_self_of_mem_S2 hqS2,
      inner_self_of_mem_S2 hq'S2, hqp, hq'p, hqq', hqp', hq'p', hq'q]
    ring
  have hv_ge1 : 1 ≤ ‖v_raw‖ := by nlinarith [norm_nonneg v_raw, sq_nonneg ε]
  have hv_pos : 0 < ‖v_raw‖ := by linarith
  let p' := ‖v_raw‖⁻¹ • v_raw
  have hp'S2 : p' ∈ S2 := by
    change ‖‖v_raw‖⁻¹ • v_raw‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_pos.ne']
  have hp'_dist : ‖p' - p‖ < 2 * ε := by
    have hsq : ‖p' - p‖ ^ 2 ≤ 2 * ε ^ 2 := by
      have hp'n : ‖p'‖ = 1 := hp'S2
      have hpn : ‖p‖ = 1 := hpS2
      rw [norm_sub_sq_real, hp'n, hpn]
      have hpp' : inner ℝ p' p = ‖v_raw‖⁻¹ := by
        simp only [p', v_raw, inner_smul_left, inner_add_left, RCLike.conj_to_real,
          inner_self_of_mem_S2 hpS2, hqp', hq'p']
        ring
      rw [hpp']
      have hmul : (1 - ε ^ 2) * ‖v_raw‖ ≤ 1 := by
        have hsq' : ((1 - ε ^ 2) * ‖v_raw‖) ^ 2 ≤ 1 := by
          rw [mul_pow, hv_norm2]
          have h1 : (1 - ε ^ 2) ^ 2 * (1 + 2 * ε ^ 2) = 1 - ε ^ 4 * (3 - 2 * ε ^ 2) := by ring
          have h2 : 0 ≤ 3 - 2 * ε ^ 2 := by nlinarith [hε1]
          have h3 : 0 ≤ ε ^ 4 * (3 - 2 * ε ^ 2) := by positivity
          linarith
        nlinarith [norm_nonneg v_raw]
      have hinv : 1 - ε ^ 2 ≤ ‖v_raw‖⁻¹ := by
        have := (le_div_iff₀ hv_pos).mpr hmul
        rwa [one_div] at this
      nlinarith
    have : ‖p' - p‖ ^ 2 < (2 * ε) ^ 2 := by nlinarith [sq_nonneg ε]
    nlinarith [norm_nonneg (p' - p)]
  have hp'i := hopen₁ p' hp'S2 (lt_trans hp'_dist hεd1)
  have hp'j := hopen₂ p' hp'S2 (lt_trans hp'_dist hεd2)
  -- Step 3: Three explicit vectors in (p')^⊥ ∩ {(x·q)(x·q') < 0} ⊆ K l with negative triple product!
  let r₁ : E := q' - ε • p
  let r₂ : E := q - ε • p
  have hr1p' : inner ℝ p' r₁ = 0 := by
    simp only [p', v_raw, r₁, inner_smul_left, inner_add_left, inner_sub_right, inner_smul_right,
      RCLike.conj_to_real, inner_self_of_mem_S2 hpS2, inner_self_of_mem_S2 hq'S2,
      hqp, hq'p, hqq', hqp', hq'p', hq'q]
    ring
  have hr2p' : inner ℝ p' r₂ = 0 := by
    simp only [p', v_raw, r₂, inner_smul_left, inner_add_left, inner_sub_right, inner_smul_right,
      RCLike.conj_to_real, inner_self_of_mem_S2 hpS2, inner_self_of_mem_S2 hqS2,
      hqp, hq'p, hqq', hqp', hq'p', hq'q]
    ring
  have hr1_norm2 : inner ℝ r₁ r₁ = 1 + ε ^ 2 := by
    simp only [r₁, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, inner_self_of_mem_S2 hq'S2, inner_self_of_mem_S2 hpS2, hq'p, hq'p']
    ring
  have hr2_norm2 : inner ℝ r₂ r₂ = 1 + ε ^ 2 := by
    simp only [r₂, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, inner_self_of_mem_S2 hqS2, inner_self_of_mem_S2 hpS2, hqp, hqp']
    ring
  have hr12 : inner ℝ r₁ r₂ = ε ^ 2 := by
    simp only [r₁, r₂, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, inner_self_of_mem_S2 hpS2, hqp, hq'p, hqq', hq'q, hqp', hq'p']
    ring
  have hr21 : inner ℝ r₂ r₁ = ε ^ 2 := by rw [real_inner_comm]; exact hr12
  have hr1q : inner ℝ r₁ q = 0 := by
    simp only [r₁, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hq'q, hqp]
    ring
  have hr1q' : inner ℝ r₁ q' = 1 := by
    simp only [r₁, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      inner_self_of_mem_S2 hq'S2, hq'p]
    ring
  have hr2q : inner ℝ r₂ q = 1 := by
    simp only [r₂, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      inner_self_of_mem_S2 hqS2, hqp]
    ring
  have hr2q' : inner ℝ r₂ q' = 0 := by
    simp only [r₂, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hqq', hq'p]
    ring
  let δ : ℝ := ε ^ 2 / (4 * (1 + ε ^ 2))
  have hδ0 : 0 < δ := by positivity
  have hδ1' : δ < 1 / 4 := by
    have : ε ^ 2 < 1 + ε ^ 2 := by linarith
    dsimp only [δ]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hmemKl : ∀ a b : ℝ, 0 < a → 0 < b →
      ‖a • r₁ - b • r₂‖⁻¹ • (a • r₁ - b • r₂) ∈ K l := by
    intro a b ha hb
    have hnorm2 : ‖a • r₁ - b • r₂‖ ^ 2 = (a - b) ^ 2 * ε ^ 2 + a ^ 2 + b ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hr1_norm2, hr2_norm2, hr12, hr21]
      ring
    have hnpos : 0 < ‖a • r₁ - b • r₂‖ := by
      have hpos2 : 0 < ‖a • r₁ - b • r₂‖ ^ 2 := by rw [hnorm2]; positivity
      by_contra hle
      push_neg at hle
      have h0 : ‖a • r₁ - b • r₂‖ = 0 := le_antisymm hle (norm_nonneg _)
      rw [h0] at hpos2; norm_num at hpos2
    let x := ‖a • r₁ - b • r₂‖⁻¹ • (a • r₁ - b • r₂)
    have hxS2 : x ∈ S2 := by
      change ‖‖a • r₁ - b • r₂‖⁻¹ • (a • r₁ - b • r₂)‖ = 1
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnpos.ne']
    have hxp' : inner ℝ p' x = 0 := by
      simp only [x, inner_smul_right, inner_sub_right, hr1p', hr2p', mul_zero, sub_self]
    have hxqq' : inner ℝ x q * inner ℝ x q' < 0 := by
      have h1' : inner ℝ x q = ‖a • r₁ - b • r₂‖⁻¹ * (-b) := by
        simp only [x, inner_smul_left, inner_sub_left, RCLike.conj_to_real, hr1q, hr2q]
        ring
      have h2' : inner ℝ x q' = ‖a • r₁ - b • r₂‖⁻¹ * a := by
        simp only [x, inner_smul_left, inner_sub_left, RCLike.conj_to_real, hr1q', hr2q']
        ring
      rw [h1', h2']
      have : ‖a • r₁ - b • r₂‖⁻¹ * -b * (‖a • r₁ - b • r₂‖⁻¹ * a) =
          -(‖a • r₁ - b • r₂‖⁻¹ ^ 2 * (a * b)) := by ring
      rw [this]
      linarith [mul_pos (sq_pos_of_pos (inv_pos.mpr hnpos)) (mul_pos ha hb)]
    obtain ⟨m, hm⟩ := hcov x hxS2
    rcases hall4 m with hmi | hmj | hmk | hml
    · rw [hmi] at hm; exact absurd hxp' (hnot_perp i p' hp'i x hm)
    · rw [hmj] at hm; exact absurd hxp' (hnot_perp j p' hp'j x hm)
    · rw [hmk] at hm; exfalso; linarith [hKk_sign x hm]
    · rw [hml] at hm; exact hm
  let z₁ := r₁ - δ • r₂
  let z₂ := r₁ - r₂
  let z₃ := δ • r₁ - r₂
  have hz1K : ‖z₁‖⁻¹ • z₁ ∈ K l := by simpa [z₁] using hmemKl 1 δ one_pos hδ0
  have hz2K : ‖z₂‖⁻¹ • z₂ ∈ K l := by simpa [z₂] using hmemKl 1 1 one_pos one_pos
  have hz3K : ‖z₃‖⁻¹ • z₃ ∈ K l := by simpa [z₃] using hmemKl δ 1 hδ0 one_pos
  have htrip := hKt l _ hz1K _ hz2K _ hz3K
  have hnz1 : 0 < ‖z₁‖ := by
    have hsq : ‖z₁‖ ^ 2 = (1 - δ) ^ 2 * ε ^ 2 + 1 + δ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [z₁, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hr1_norm2, hr2_norm2, hr12, hr21]
      ring
    have hpos2 : 0 < ‖z₁‖ ^ 2 := by rw [hsq]; positivity
    by_contra hle; push_neg at hle
    have h0 : ‖z₁‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0] at hpos2; norm_num at hpos2
  have hnz2 : 0 < ‖z₂‖ := by
    have hsq : ‖z₂‖ ^ 2 = 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [z₂, inner_sub_left, inner_sub_right, hr1_norm2, hr2_norm2, hr12, hr21]
      ring
    have hpos2 : 0 < ‖z₂‖ ^ 2 := by rw [hsq]; norm_num
    by_contra hle; push_neg at hle
    have h0 : ‖z₂‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0] at hpos2; norm_num at hpos2
  have hnz3 : 0 < ‖z₃‖ := by
    have hsq : ‖z₃‖ ^ 2 = (δ - 1) ^ 2 * ε ^ 2 + δ ^ 2 + 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [z₃, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hr1_norm2, hr2_norm2, hr12, hr21]
      ring
    have hpos2 : 0 < ‖z₃‖ ^ 2 := by rw [hsq]; positivity
    by_contra hle; push_neg at hle
    have h0 : ‖z₃‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0] at hpos2; norm_num at hpos2
  have hscale : inner ℝ (‖z₁‖⁻¹ • z₁) (‖z₂‖⁻¹ • z₂) *
      inner ℝ (‖z₁‖⁻¹ • z₁) (‖z₃‖⁻¹ • z₃) * inner ℝ (‖z₂‖⁻¹ • z₂) (‖z₃‖⁻¹ • z₃) =
      (‖z₁‖⁻¹ * ‖z₂‖⁻¹ * ‖z₃‖⁻¹) ^ 2 * (inner ℝ z₁ z₂ * inner ℝ z₁ z₃ * inner ℝ z₂ z₃) := by
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring
  rw [hscale] at htrip
  have hpos_sc : 0 < (‖z₁‖⁻¹ * ‖z₂‖⁻¹ * ‖z₃‖⁻¹) ^ 2 :=
    sq_pos_of_pos (mul_pos (mul_pos (inv_pos.mpr hnz1) (inv_pos.mpr hnz2)) (inv_pos.mpr hnz3))
  have hraw : 0 ≤ inner ℝ z₁ z₂ * inner ℝ z₁ z₃ * inner ℝ z₂ z₃ :=
    nonneg_of_mul_nonneg_right htrip hpos_sc
  have hd12 : inner ℝ z₁ z₂ = 1 + δ := by
    simp only [z₁, z₂, inner_sub_left, inner_sub_right, inner_smul_left, RCLike.conj_to_real,
      hr1_norm2, hr2_norm2, hr12, hr21]
    ring
  have hd23 : inner ℝ z₂ z₃ = 1 + δ := by
    simp only [z₂, z₃, inner_sub_left, inner_sub_right, inner_smul_right,
      hr1_norm2, hr2_norm2, hr12, hr21]
    ring
  have hd13 : inner ℝ z₁ z₃ = 2 * δ * (1 + ε ^ 2) - ε ^ 2 * (1 + δ ^ 2) := by
    simp only [z₁, z₃, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hr1_norm2, hr2_norm2, hr12, hr21]
    ring
  have hd13neg : inner ℝ z₁ z₃ < 0 := by
    rw [hd13]
    have h2δ : 2 * δ * (1 + ε ^ 2) = ε ^ 2 / 2 := by
      dsimp only [δ]
      field_simp [show (1 : ℝ) + ε ^ 2 ≠ 0 by positivity]
      ring
    rw [h2δ]
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε0
    have hδ2 : 0 ≤ ε ^ 2 * δ ^ 2 := by positivity
    linarith
  rw [hd12, hd23] at hraw
  have hprod_neg : (1 + δ) * inner ℝ z₁ z₃ * (1 + δ) < 0 := by
    have h1 : (1 + δ) * inner ℝ z₁ z₃ < 0 := mul_neg_of_pos_of_neg (by linarith) hd13neg
    exact mul_neg_of_neg_of_pos h1 (by linarith)
  linarith

private lemma self_dual_of_disjoint {K : Fin 4 → Set E} {Y : Fin 4 → Set E}
    (hYc : ∀ i, IsClosed (Y i)) (hYsub : ∀ i, Y i ⊆ S2) (hYne : ∀ i, (Y i).Nonempty)
    (hYpos : ∀ i, ∀ u ∈ Y i, ∀ v ∈ Y i, 0 ≤ inner ℝ u v)
    (hKeq : ∀ i, K i = Y i ∪ Neg.neg '' Y i)
    (hcov : ∀ v ∈ S2, ∃ i, v ∈ K i)
    (hRne : ∀ i, (dualOpen (Y i)).Nonempty)
    (hRdisj : ∀ i j, i ≠ j →
      Disjoint (dualOpen (Y i) ∪ Neg.neg '' dualOpen (Y i))
        (dualOpen (Y j) ∪ Neg.neg '' dualOpen (Y j))) :
    ∀ i, Y i = dualClosed (Y i) ∧ dualOpen (Y i) ⊆ Y i := by
  have hCsub_cl : ∀ i, dualClosed (Y i) ⊆ closure (dualOpen (Y i)) := by
    intro i v hv
    obtain ⟨x₀, hx₀⟩ := hRne i
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t := min (1 / 2) (ε / 5)
    have ht0 : 0 < t := lt_min (by norm_num) (by linarith)
    have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let w := (1 - t) • v + t • x₀
    have hwpos : ∀ u ∈ Y i, 0 < inner ℝ w u := by
      intro u hu
      simp only [w, inner_add_left, inner_smul_left, RCLike.conj_to_real]
      have h1 := mul_nonneg (show 0 ≤ 1 - t by linarith) (hv.2 u hu)
      have h2 := mul_pos ht0 (hx₀.2 u hu)
      linarith
    have hwne : w ≠ 0 := by
      intro h0
      obtain ⟨u, hu⟩ := hYne i
      have := hwpos u hu
      rw [h0, inner_zero_left] at this
      linarith
    have hwnpos : 0 < ‖w‖ := norm_pos_iff.mpr hwne
    let v' := ‖w‖⁻¹ • w
    refine ⟨v', ⟨?_, fun u hu => ?_⟩, ?_⟩
    · change ‖‖w‖⁻¹ • w‖ = 1
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwnpos.ne']
    · rw [inner_smul_left, RCLike.conj_to_real]
      exact mul_pos (inv_pos.mpr hwnpos) (hwpos u hu)
    · rw [dist_eq_norm]
      have hvw : ‖v - w‖ ≤ 2 * t := by
        have : v - w = t • (v - x₀) := by simp only [w, sub_smul, one_smul, smul_sub]; abel
        rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
        have htri : ‖v - x₀‖ ≤ 2 := by
          calc ‖v - x₀‖ ≤ ‖v‖ + ‖x₀‖ := norm_sub_le v x₀
            _ = 1 + 1 := by rw [hv.1, hx₀.1]
            _ = 2 := by norm_num
        nlinarith
      have hwv' : ‖w - v'‖ = |‖w‖ - 1| := by
        have : w - v' = (1 - ‖w‖⁻¹) • w := by simp [v', sub_smul, one_smul]
        rw [this, norm_smul, Real.norm_eq_abs]
        have h1 : |1 - ‖w‖⁻¹| * ‖w‖ = |(1 - ‖w‖⁻¹) * ‖w‖| := by
          rw [abs_mul, abs_of_pos hwnpos]
        rw [h1]
        congr 1
        field_simp [hwnpos.ne']
      have hw1 : |‖w‖ - 1| ≤ 2 * t := by
        have := abs_norm_sub_norm_le w v
        rw [hv.1] at this
        have hsym : ‖w - v‖ = ‖v - w‖ := norm_sub_rev w v
        linarith
      calc ‖v - v'‖ = ‖(v - w) + (w - v')‖ := by congr 1; abel
        _ ≤ ‖v - w‖ + ‖w - v'‖ := norm_add_le _ _
        _ ≤ 2 * t + 2 * t := by linarith
        _ < ε := by
          have : t ≤ ε / 5 := min_le_right _ _
          linarith
  have hRsubY : ∀ i, dualOpen (Y i) ⊆ Y i := by
    intro i v hv
    have hnotj : ∀ j, j ≠ i → v ∉ K j := by
      intro j hji hvKj
      have hKj_cl : K j ⊆ closure (dualOpen (Y j) ∪ Neg.neg '' dualOpen (Y j)) := by
        rw [hKeq j, closure_union]
        apply Set.union_subset_union
        · exact Set.Subset.trans
            (show Y j ⊆ dualClosed (Y j) from fun u hu => ⟨hYsub j hu, fun w hw => hYpos j u hu w hw⟩)
            (hCsub_cl j)
        · calc Neg.neg '' Y j ⊆ Neg.neg '' dualClosed (Y j) :=
                Set.image_mono (fun u hu => ⟨hYsub j hu, fun w hw => hYpos j u hu w hw⟩)
            _ ⊆ Neg.neg '' closure (dualOpen (Y j)) := Set.image_mono (hCsub_cl j)
            _ ⊆ closure (Neg.neg '' dualOpen (Y j)) :=
                image_closure_subset_closure_image continuous_neg
      have hv_cl := hKj_cl hvKj
      obtain ⟨δ, hδ, hopen⟩ := dualOpen_open_in_S2 (hYc i) (hYsub i) (hYne i) v hv
      rw [Metric.mem_closure_iff] at hv_cl
      obtain ⟨u, hu, hdist⟩ := hv_cl δ hδ
      have huS2 : u ∈ S2 := by
        rcases hu with h | ⟨u', hu', rfl⟩
        · exact h.1
        · exact neg_mem_S2 hu'.1
      have hui : u ∈ dualOpen (Y i) := hopen u huS2 (by rwa [dist_comm, dist_eq_norm] at hdist)
      exact Set.disjoint_left.mp (hRdisj i j hji.symm) (Or.inl hui) hu
    obtain ⟨m, hm⟩ := hcov v hv.1
    have hmi : m = i := by
      by_contra hne
      exact hnotj m hne hm
    rw [hmi, hKeq i] at hm
    rcases hm with h | ⟨y, hy, hneg⟩
    · exact h
    · exfalso
      obtain ⟨w, hw⟩ := hYne i
      have h1 := hv.2 w hw
      have h2 := hYpos i y hy w hw
      rw [← hneg, inner_neg_left] at h1
      linarith
  intro i
  refine ⟨Set.Subset.antisymm ?_ ?_, hRsubY i⟩
  · exact fun u hu => ⟨hYsub i hu, fun w hw => hYpos i u hu w hw⟩
  · exact Set.Subset.trans (hCsub_cl i) (closure_minimal (hRsubY i) (hYc i))

/-! ### Section 6: Cone Separation and 4-Inequality Finale -/

private lemma exists_sep_pair {Y₁ Y₂ : Set E}
    (hY1c : IsClosed Y₁) (hY2c : IsClosed Y₂)
    (hY1sub : Y₁ ⊆ S2) (hY2sub : Y₂ ⊆ S2)
    (hY1ne : Y₁.Nonempty) (hY2ne : Y₂.Nonempty)
    (hR1ne : (dualOpen Y₁).Nonempty) (hR2ne : (dualOpen Y₂).Nonempty)
    (hY1sd : Y₁ = dualClosed Y₁) (hY2sd : Y₂ = dualClosed Y₂)
    (hdisj : Disjoint (dualOpen Y₁ ∪ Neg.neg '' dualOpen Y₁)
      (dualOpen Y₂ ∪ Neg.neg '' dualOpen Y₂)) :
    (∃ u ∈ Y₁, -u ∈ Y₂) ∧ (∃ v ∈ Y₁, v ∈ Y₂) := by
  -- Helper: separate open convex cones A = {x | ∀ w ∈ Y₁, 0 < ⟪x, w⟫} and B = {x | ∀ w ∈ Y₂', 0 < ⟪x, w⟫}
  have hsep : ∀ {Z : Set E}, IsClosed Z → Z ⊆ S2 → Z.Nonempty → (dualOpen Z).Nonempty →
      Z = dualClosed Z → Disjoint (dualOpen Y₁) (dualOpen Z) →
      ∃ u ∈ Y₁, -u ∈ Z := by
    intro Z hZc hZsub hZne hRZne hZsd hDZ
    let A : Set E := {x : E | ∀ w ∈ Y₁, 0 < inner ℝ x w}
    let B : Set E := {x : E | ∀ w ∈ Z, 0 < inner ℝ x w}
    have hAconv : Convex ℝ A := by
      intro x hx y hy a b ha hb hab w hw
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [zero_mul, zero_add, hb1, one_mul]; exact hy w hw
      · have h1 := mul_pos ha' (hx w hw)
        have h2 := mul_nonneg hb (hy w hw).le
        linarith
    have hBconv : Convex ℝ B := by
      intro x hx y hy a b ha hb hab w hw
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [zero_mul, zero_add, hb1, one_mul]; exact hy w hw
      · have h1 := mul_pos ha' (hx w hw)
        have h2 := mul_nonneg hb (hy w hw).le
        linarith
    have hAopen : IsOpen A := by
      rw [Metric.isOpen_iff]
      intro x hx
      have hcomp := compact_of_closed_subset_S2 hY1c hY1sub
      have hcont : Continuous (fun w : E => inner ℝ x w) := continuous_const.inner continuous_id
      obtain ⟨w₀, hw₀, hmin⟩ := hcomp.exists_isMinOn hY1ne hcont.continuousOn
      refine ⟨inner ℝ x w₀, hx w₀ hw₀, fun x' hx' w hw => ?_⟩
      have hle : inner ℝ x w₀ ≤ inner ℝ x w := hmin hw
      have hcs : |inner ℝ (x' - x) w| ≤ ‖x' - x‖ * ‖w‖ := abs_real_inner_le_norm (x' - x) w
      rw [hY1sub hw, mul_one, inner_sub_left] at hcs
      rw [Metric.mem_ball, dist_eq_norm] at hx'
      linarith [(abs_le.mp hcs).1]
    have hAne : A.Nonempty := by
      obtain ⟨x, hx⟩ := hR1ne; exact ⟨x, hx.2⟩
    have hBne : B.Nonempty := by
      obtain ⟨x, hx⟩ := hRZne; exact ⟨x, hx.2⟩
    have hABdisj : Disjoint A B := by
      rw [Set.disjoint_left]
      intro x hxA hxB
      have hxne : x ≠ 0 := by
        intro h0; obtain ⟨w, hw⟩ := hY1ne; have := hxA w hw; rw [h0, inner_zero_left] at this; linarith
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hxne
      let u := ‖x‖⁻¹ • x
      have huS2 : u ∈ S2 := by
        change ‖‖x‖⁻¹ • x‖ = 1
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxpos.ne']
      have hu1 : u ∈ dualOpen Y₁ := ⟨huS2, fun w hw => by
        rw [inner_smul_left, RCLike.conj_to_real]; exact mul_pos (inv_pos.mpr hxpos) (hxA w hw)⟩
      have hu2 : u ∈ dualOpen Z := ⟨huS2, fun w hw => by
        rw [inner_smul_left, RCLike.conj_to_real]; exact mul_pos (inv_pos.mpr hxpos) (hxB w hw)⟩
      exact Set.disjoint_left.mp hDZ hu1 hu2
    obtain ⟨f₀, c₀, hAf₀, hBf₀⟩ := geometric_hahn_banach_open hAconv hAopen hBconv hABdisj
    let f : StrongDual ℝ E := -f₀
    let c : ℝ := -c₀
    have hAf : ∀ x ∈ A, c < f x := fun x hx => by
      change -c₀ < -f₀ x; linarith [hAf₀ x hx]
    have hBf : ∀ y ∈ B, f y ≤ c := fun y hy => by
      change -f₀ y ≤ -c₀; linarith [hBf₀ y hy]
    have hAcone : ∀ x ∈ A, ∀ t : ℝ, 0 < t → t • x ∈ A := fun x hx t ht w hw => by
      rw [inner_smul_left, RCLike.conj_to_real]; exact mul_pos ht (hx w hw)
    have hBcone : ∀ y ∈ B, ∀ t : ℝ, 0 < t → t • y ∈ B := fun y hy t ht w hw => by
      rw [inner_smul_left, RCLike.conj_to_real]; exact mul_pos ht (hy w hw)
    have hc0 : c = 0 := by
      obtain ⟨x, hx⟩ := hAne
      obtain ⟨y, hy⟩ := hBne
      have hcle : c ≤ 0 := by
        by_contra hcpos; push_neg at hcpos
        have hfx : 0 ≤ f x := by
          by_contra hneg; push_neg at hneg
          have := hAf (1 • x) (hAcone x hx 1 one_pos)
          simp at this; linarith
        let t := c / (f x + 1)
        have ht : 0 < t := div_pos hcpos (by linarith)
        have := hAf (t • x) (hAcone x hx t ht)
        rw [map_smul, smul_eq_mul] at this
        have htmul : t * f x < c := by
          dsimp only [t]
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
          nlinarith
        linarith
      have hcge : 0 ≤ c := by
        by_contra hcneg; push_neg at hcneg
        have hfy : f y ≤ 0 := by
          by_contra hpos; push_neg at hpos
          let t := 1 / f y
          have := hBf (t • y) (hBcone y hy t (by positivity))
          rw [map_smul, smul_eq_mul, one_div_mul_cancel hpos.ne'] at this
          linarith
        let t := (-c) / (-f y + 1)
        have ht : 0 < t := div_pos (by linarith) (by linarith)
        have := hBf (t • y) (hBcone y hy t ht)
        rw [map_smul, smul_eq_mul] at this
        have htmul : c < t * f y := by
          dsimp only [t]
          rw [div_mul_eq_mul_div, lt_div_iff₀ (by linarith)]
          nlinarith
        linarith
      linarith
    rw [hc0] at hAf hBf
    let n : E := (InnerProductSpace.toDual ℝ E).symm f
    have hnf : ∀ x : E, inner ℝ n x = f x := fun x =>
      InnerProductSpace.toDual_symm_apply (x := x) (y := f)
    have hnne : n ≠ 0 := by
      intro h0
      obtain ⟨x, hx⟩ := hAne
      have := hAf x hx
      rw [← hnf, h0, inner_zero_left] at this
      linarith
    have hnpos : 0 < ‖n‖ := norm_pos_iff.mpr hnne
    let u := ‖n‖⁻¹ • n
    have huS2 : u ∈ S2 := by
      change ‖‖n‖⁻¹ • n‖ = 1
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnpos.ne']
    have huA : ∀ x ∈ A, 0 < inner ℝ u x := fun x hx => by
      rw [inner_smul_left, RCLike.conj_to_real, hnf]
      exact mul_pos (inv_pos.mpr hnpos) (hAf x hx)
    have huB : ∀ y ∈ B, inner ℝ u y ≤ 0 := fun y hy => by
      rw [inner_smul_left, RCLike.conj_to_real, hnf]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hnpos).le (hBf y hy)
    have huY1 : u ∈ Y₁ := by
      rw [hY1sd]
      refine ⟨huS2, fun w hw => ?_⟩
      -- w ∈ Y₁ = dualClosed Y₁ ⊆ closure (dualOpen Y₁) ⊆ closure A
      obtain ⟨x₀, hx₀⟩ := hAne
      by_contra hlt; push_neg at hlt
      let t := min (1 / 2) ((-inner ℝ u w) / (2 * (|inner ℝ u x₀| + 1)))
      have ht0 : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
      have hwtA : (1 - t) • w + t • x₀ ∈ A := by
        intro z hz
        simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
        have h1 : 0 ≤ (1 - t) * inner ℝ w z := by
          apply mul_nonneg (by linarith [min_le_left (1 / 2 : ℝ) ((-inner ℝ u w) / (2 * (|inner ℝ u x₀| + 1)))])
          have hw' : w ∈ dualClosed Y₁ := hY1sd ▸ hw
          exact hw'.2 z hz
        have h2 : 0 < t * inner ℝ x₀ z := mul_pos ht0 (hx₀ z hz)
        linarith
      have hpos := huA _ hwtA
      simp only [inner_add_right, inner_smul_right] at hpos
      have ht1 : t ≤ 1 / 2 := min_le_left _ _
      have ht2 : t * (|inner ℝ u x₀| + 1) ≤ (-inner ℝ u w) / 2 := by
        have := min_le_right (1 / 2 : ℝ) ((-inner ℝ u w) / (2 * (|inner ℝ u x₀| + 1)))
        rw [le_div_iff₀ (by positivity)] at this
        linarith
      have habs : inner ℝ u x₀ ≤ |inner ℝ u x₀| := le_abs_self _
      nlinarith
    have hnuZ : -u ∈ Z := by
      rw [hZsd]
      refine ⟨neg_mem_S2 huS2, fun w hw => ?_⟩
      obtain ⟨y₀, hy₀⟩ := hBne
      by_contra hlt; push_neg at hlt
      rw [inner_neg_left] at hlt
      have huw : 0 < inner ℝ u w := by linarith
      let t := min (1 / 2) (inner ℝ u w / (2 * (|inner ℝ u y₀| + 1)))
      have ht0 : 0 < t := lt_min (by norm_num) (div_pos huw (by positivity))
      have hwtB : (1 - t) • w + t • y₀ ∈ B := by
        intro z hz
        simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
        have h1 : 0 ≤ (1 - t) * inner ℝ w z := by
          apply mul_nonneg (by linarith [min_le_left (1 / 2 : ℝ) (inner ℝ u w / (2 * (|inner ℝ u y₀| + 1)))])
          have hw' : w ∈ dualClosed Z := hZsd ▸ hw
          exact hw'.2 z hz
        have h2 : 0 < t * inner ℝ y₀ z := mul_pos ht0 (hy₀ z hz)
        linarith
      have hle := huB _ hwtB
      simp only [inner_add_right, inner_smul_right] at hle
      have ht1 : t ≤ 1 / 2 := min_le_left _ _
      have ht2 : t * (|inner ℝ u y₀| + 1) ≤ inner ℝ u w / 2 := by
        have := min_le_right (1 / 2 : ℝ) (inner ℝ u w / (2 * (|inner ℝ u y₀| + 1)))
        rw [le_div_iff₀ (by positivity)] at this
        linarith
      have habs : -inner ℝ u y₀ ≤ |inner ℝ u y₀| := neg_le_abs _
      nlinarith
    exact ⟨u, huY1, hnuZ⟩
  constructor
  · exact hsep hY2c hY2sub hY2ne hR2ne hY2sd
      (hdisj.mono Set.subset_union_left Set.subset_union_left)
  · have hnegZ_closed : IsClosed (Neg.neg '' Y₂) := (Homeomorph.neg E).isClosedMap _ hY2c
    have hnegZ_sub : Neg.neg '' Y₂ ⊆ S2 := by rintro _ ⟨y, hy, rfl⟩; exact neg_mem_S2 (hY2sub hy)
    have hnegZ_ne : (Neg.neg '' Y₂).Nonempty := hY2ne.image _
    have hdual_neg : dualOpen (Neg.neg '' Y₂) = Neg.neg '' dualOpen Y₂ := by
      ext v; constructor
      · rintro ⟨hvS2, hv⟩
        refine ⟨-v, ⟨neg_mem_S2 hvS2, fun w hw => ?_⟩, neg_neg v⟩
        have := hv (-w) ⟨w, hw, rfl⟩
        simpa [inner_neg_left, inner_neg_right] using this
      · rintro ⟨v', hv', rfl⟩
        refine ⟨neg_mem_S2 hv'.1, fun w hw => ?_⟩
        rcases hw with ⟨w', hw', rfl⟩
        simpa [inner_neg_left, inner_neg_right] using hv'.2 w' hw'
    have hnegZ_Rne : (dualOpen (Neg.neg '' Y₂)).Nonempty := by
      rw [hdual_neg]; exact hR2ne.image _
    have hnegZ_sd : Neg.neg '' Y₂ = dualClosed (Neg.neg '' Y₂) := by
      ext v; constructor
      · rintro ⟨v', hv', rfl⟩
        refine ⟨neg_mem_S2 (hY2sub hv'), fun w hw => ?_⟩
        rcases hw with ⟨w', hw', rfl⟩
        have hv'' : v' ∈ dualClosed Y₂ := hY2sd ▸ hv'
        simpa [inner_neg_left, inner_neg_right] using hv''.2 w' hw'
      · rintro ⟨hvS2, hv⟩
        refine ⟨-v, ?_, neg_neg v⟩
        rw [hY2sd]
        refine ⟨neg_mem_S2 hvS2, fun w hw => ?_⟩
        have := hv (-w) ⟨w, hw, rfl⟩
        simpa [inner_neg_left, inner_neg_right] using this
    obtain ⟨v, hv1, hnv2⟩ := hsep hnegZ_closed hnegZ_sub hnegZ_ne hnegZ_Rne hnegZ_sd
      (by rw [hdual_neg]; exact hdisj.mono Set.subset_union_left Set.subset_union_right)
    rcases hnv2 with ⟨v', hv', heq⟩
    have hv'eq : v' = v := neg_inj.mp heq
    exact ⟨v, hv1, hv'eq ▸ hv'⟩

private lemma unit_eq_one_of_sq_add_zero {x y : ℝ} (hx : 0 ≤ x) (hsq : x ^ 2 + y ^ 2 = 1)
    (hy : y = 0) : x = 1 := by
  subst hy; nlinarith

private lemma unit_eq_one_of_zero_add_sq {x y : ℝ} (hy : 0 ≤ y) (hsq : x ^ 2 + y ^ 2 = 1)
    (hx : x = 0) : y = 1 := by
  subst hx; nlinarith

private lemma four_ineq_eq {a₁ a₃ d₁ d₃ p₁ p₃ q₁ q₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₃ : 0 ≤ a₃) (hd₁ : 0 ≤ d₁) (hd₃ : 0 ≤ d₃)
    (hp₁ : 0 ≤ p₁) (hp₃ : 0 ≤ p₃) (hq₁ : 0 ≤ q₁) (hq₃ : 0 ≤ q₃)
    (ha : a₁ ^ 2 + a₃ ^ 2 = 1) (hd : d₁ ^ 2 + d₃ ^ 2 = 1)
    (hp : p₁ ^ 2 + p₃ ^ 2 = 1) (hq : q₁ ^ 2 + q₃ ^ 2 = 1)
    (h1 : a₁ * d₁ ≤ a₃ * d₃) (h2 : p₁ * q₁ ≤ p₃ * q₃)
    (h3 : a₃ * p₃ ≤ a₁ * p₁) (h4 : d₃ * q₃ ≤ d₁ * q₁) :
    a₁ * d₁ = a₃ * d₃ ∧ p₁ * q₁ = p₃ * q₃ ∧ a₃ * p₃ = a₁ * p₁ ∧ d₃ * q₃ = d₁ * q₁ := by
  by_cases hz1 : a₁ = 0
  · have ha3_1 : a₃ = 1 := unit_eq_one_of_zero_add_sq ha₃ ha hz1
    have hp3_0 : p₃ = 0 := by rw [hz1, ha3_1] at h3; linarith
    have hp1_1 : p₁ = 1 := unit_eq_one_of_sq_add_zero hp₁ hp hp3_0
    have hq1_0 : q₁ = 0 := by rw [hp1_1, hp3_0] at h2; linarith
    have hq3_1 : q₃ = 1 := unit_eq_one_of_zero_add_sq hq₃ hq hq1_0
    have hd3_0 : d₃ = 0 := by rw [hq3_1, hq1_0] at h4; linarith
    have hd1_1 : d₁ = 1 := unit_eq_one_of_sq_add_zero hd₁ hd hd3_0
    simp [hz1, ha3_1, hp3_0, hp1_1, hq1_0, hq3_1, hd3_0, hd1_1]
  by_cases hz2 : a₃ = 0
  · have ha1_1 : a₁ = 1 := unit_eq_one_of_sq_add_zero ha₁ ha hz2
    have hd1_0 : d₁ = 0 := by rw [ha1_1, hz2] at h1; linarith
    have hd3_1 : d₃ = 1 := unit_eq_one_of_zero_add_sq hd₃ hd hd1_0
    have hq3_0 : q₃ = 0 := by rw [hd3_1, hd1_0] at h4; linarith
    have hq1_1 : q₁ = 1 := unit_eq_one_of_sq_add_zero hq₁ hq hq3_0
    have hp1_0 : p₁ = 0 := by rw [hq1_1, hq3_0] at h2; linarith
    have hp3_1 : p₃ = 1 := unit_eq_one_of_zero_add_sq hp₃ hp hp1_0
    simp [hz2, ha1_1, hd1_0, hd3_1, hq3_0, hq1_1, hp1_0, hp3_1]
  by_cases hz3 : d₁ = 0
  · have hd3_1 : d₃ = 1 := unit_eq_one_of_zero_add_sq hd₃ hd hz3
    have hq3_0 : q₃ = 0 := by rw [hd3_1, hz3] at h4; linarith
    have hq1_1 : q₁ = 1 := unit_eq_one_of_sq_add_zero hq₁ hq hq3_0
    have hp1_0 : p₁ = 0 := by rw [hq1_1, hq3_0] at h2; linarith
    have hp3_1 : p₃ = 1 := unit_eq_one_of_zero_add_sq hp₃ hp hp1_0
    have ha3_0 : a₃ = 0 := by rw [hp3_1, hp1_0] at h3; linarith
    exact absurd ha3_0 hz2
  by_cases hz4 : d₃ = 0
  · have hd1_1 : d₁ = 1 := unit_eq_one_of_sq_add_zero hd₁ hd hz4
    have ha1_0 : a₁ = 0 := by rw [hd1_1, hz4] at h1; linarith
    exact absurd ha1_0 hz1
  by_cases hz5 : p₁ = 0
  · have hp3_1 : p₃ = 1 := unit_eq_one_of_zero_add_sq hp₃ hp hz5
    have ha3_0 : a₃ = 0 := by rw [hp3_1, hz5] at h3; linarith
    exact absurd ha3_0 hz2
  by_cases hz6 : p₃ = 0
  · have hp1_1 : p₁ = 1 := unit_eq_one_of_sq_add_zero hp₁ hp hz6
    have hq1_0 : q₁ = 0 := by rw [hp1_1, hz6] at h2; linarith
    have hq3_1 : q₃ = 1 := unit_eq_one_of_zero_add_sq hq₃ hq hq1_0
    have hd3_0 : d₃ = 0 := by rw [hq3_1, hq1_0] at h4; linarith
    exact absurd hd3_0 hz4
  by_cases hz7 : q₁ = 0
  · have hq3_1 : q₃ = 1 := unit_eq_one_of_zero_add_sq hq₃ hq hz7
    have hd3_0 : d₃ = 0 := by rw [hq3_1, hz7] at h4; linarith
    exact absurd hd3_0 hz4
  by_cases hz8 : q₃ = 0
  · have hq1_1 : q₁ = 1 := unit_eq_one_of_sq_add_zero hq₁ hq hz8
    have hp1_0 : p₁ = 0 := by rw [hq1_1, hz8] at h2; linarith
    exact absurd hp1_0 hz5
  have pa₁ : 0 < a₁ := lt_of_le_of_ne ha₁ (Ne.symm hz1)
  have pa₃ : 0 < a₃ := lt_of_le_of_ne ha₃ (Ne.symm hz2)
  have pd₁ : 0 < d₁ := lt_of_le_of_ne hd₁ (Ne.symm hz3)
  have pd₃ : 0 < d₃ := lt_of_le_of_ne hd₃ (Ne.symm hz4)
  have pp₁ : 0 < p₁ := lt_of_le_of_ne hp₁ (Ne.symm hz5)
  have pp₃ : 0 < p₃ := lt_of_le_of_ne hp₃ (Ne.symm hz6)
  have pq₁ : 0 < q₁ := lt_of_le_of_ne hq₁ (Ne.symm hz7)
  have pq₃ : 0 < q₃ := lt_of_le_of_ne hq₃ (Ne.symm hz8)
  have hm12 : (a₁ * d₁) * (p₁ * q₁) ≤ (a₃ * d₃) * (p₃ * q₃) :=
    mul_le_mul h1 h2 (mul_pos pp₁ pq₁).le (mul_pos pa₃ pd₃).le
  have hm34 : (a₃ * p₃) * (d₃ * q₃) ≤ (a₁ * p₁) * (d₁ * q₁) :=
    mul_le_mul h3 h4 (mul_pos pd₃ pq₃).le (mul_pos pa₁ pp₁).le
  have heq_all : (a₁ * d₁) * (p₁ * q₁) = (a₃ * d₃) * (p₃ * q₃) := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hne
    have hlt : a₁ * d₁ < a₃ * d₃ := lt_of_le_of_ne h1 hne
    have : (a₁ * d₁) * (p₁ * q₁) < (a₃ * d₃) * (p₃ * q₃) :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt (mul_pos pp₁ pq₁))
        (mul_le_mul_of_nonneg_left h2 (mul_pos pa₃ pd₃).le)
    linarith
  · by_contra hne
    have hlt : p₁ * q₁ < p₃ * q₃ := lt_of_le_of_ne h2 hne
    have : (a₁ * d₁) * (p₁ * q₁) < (a₃ * d₃) * (p₃ * q₃) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 (mul_pos pp₁ pq₁).le)
        (mul_lt_mul_of_pos_left hlt (mul_pos pa₃ pd₃))
    linarith
  · by_contra hne
    have hlt : a₃ * p₃ < a₁ * p₁ := lt_of_le_of_ne h3 hne
    have : (a₃ * p₃) * (d₃ * q₃) < (a₁ * p₁) * (d₁ * q₁) :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt (mul_pos pd₃ pq₃))
        (mul_le_mul_of_nonneg_left h4 (mul_pos pa₁ pp₁).le)
    linarith
  · by_contra hne
    have hlt : d₃ * q₃ < d₁ * q₁ := lt_of_le_of_ne h4 hne
    have : (a₃ * p₃) * (d₃ * q₃) < (a₁ * p₁) * (d₁ * q₁) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right h3 (mul_pos pd₃ pq₃).le)
        (mul_lt_mul_of_pos_left hlt (mul_pos pa₁ pp₁))
    linarith

private lemma plane_covered_of_ortho_pair {Y₁ Y₂ : Set E}
    (hY1sd : Y₁ = dualClosed Y₁) (hY2sd : Y₂ = dualClosed Y₂)
    {u v w : E} (huS2 : u ∈ S2) (hvS2 : v ∈ S2) (hwS2 : w ∈ S2)
    (huv : inner ℝ u v = 0) (huw : inner ℝ u w = 0) (hvw : inner ℝ v w = 0)
    (hu1 : u ∈ Y₁) (hv1 : v ∈ Y₁) (hnu2 : -u ∈ Y₂) (hv2 : v ∈ Y₂)
    {x : E} (hxS2 : x ∈ S2) (hxw : inner ℝ w x = 0) :
    (x ∈ Y₁ ∨ -x ∈ Y₁) ∨ (x ∈ Y₂ ∨ -x ∈ Y₂) := by
  have hexp := expand_triple huS2 hvS2 hwS2 huv huw hvw x
  rw [hxw, zero_smul, add_zero] at hexp
  set a := inner ℝ u x
  set b := inner ℝ v x
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · left; left; rw [hY1sd]; refine ⟨hxS2, fun y hy => ?_⟩
    rw [hexp, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real]
    have h1 : 0 ≤ inner ℝ u y := (hY1sd ▸ hu1).2 y hy
    have h2 : 0 ≤ inner ℝ v y := (hY1sd ▸ hv1).2 y hy
    nlinarith
  · right; right; rw [hY2sd]; refine ⟨neg_mem_S2 hxS2, fun y hy => ?_⟩
    rw [hexp, neg_add, inner_add_left, inner_neg_left, inner_neg_left,
      inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
    have h1 : 0 ≤ inner ℝ (-u) y := (hY2sd ▸ hnu2).2 y hy
    have h2 : 0 ≤ inner ℝ v y := (hY2sd ▸ hv2).2 y hy
    rw [inner_neg_left] at h1
    nlinarith
  · right; left; rw [hY2sd]; refine ⟨hxS2, fun y hy => ?_⟩
    rw [hexp, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real]
    have h1 : 0 ≤ inner ℝ (-u) y := (hY2sd ▸ hnu2).2 y hy
    have h2 : 0 ≤ inner ℝ v y := (hY2sd ▸ hv2).2 y hy
    rw [inner_neg_left] at h1
    nlinarith
  · left; right; rw [hY1sd]; refine ⟨neg_mem_S2 hxS2, fun y hy => ?_⟩
    rw [hexp, neg_add, inner_add_left, inner_neg_left, inner_neg_left,
      inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
    have h1 : 0 ≤ inner ℝ u y := (hY1sd ▸ hu1).2 y hy
    have h2 : 0 ≤ inner ℝ v y := (hY1sd ▸ hv1).2 y hy
    nlinarith

private lemma mem_or_neg_mem_of_disjoint_plane {Y : Set E}
    (hYsd : Y = dualClosed Y) (hRne : (dualOpen Y).Nonempty)
    {w : E} (hwS2 : w ∈ S2) (hdisj : ∀ x ∈ dualOpen Y, inner ℝ w x ≠ 0) :
    w ∈ Y ∨ -w ∈ Y := by
  have hsign : (∀ x ∈ dualOpen Y, 0 < inner ℝ w x) ∨ (∀ x ∈ dualOpen Y, inner ℝ w x < 0) := by
    by_contra hboth
    push_neg at hboth
    obtain ⟨⟨x₁, hx₁, h1⟩, ⟨x₂, hx₂, h2⟩⟩ := hboth
    have h1' : inner ℝ w x₁ < 0 := lt_of_le_of_ne h1 (hdisj x₁ hx₁)
    have h2' : 0 < inner ℝ w x₂ := lt_of_le_of_ne h2 (Ne.symm (hdisj x₂ hx₂))
    let a := inner ℝ w x₂
    let b := -inner ℝ w x₁
    have ha : 0 < a := h2'
    have hb : 0 < b := by linarith
    let z := a • x₁ + b • x₂
    have hzw : inner ℝ w z = 0 := by
      simp only [z, inner_add_right, inner_smul_right, a, b]; ring
    have hzpos : ∀ y ∈ Y, 0 < inner ℝ z y := fun y hy => by
      simp only [z, inner_add_left, inner_smul_left, RCLike.conj_to_real]
      exact add_pos (mul_pos ha (hx₁.2 y hy)) (mul_pos hb (hx₂.2 y hy))
    have hzne : z ≠ 0 := by
      intro h0
      obtain ⟨x₀, hx₀⟩ := hRne
      -- Y is nonempty because dualOpen Y ⊆ Y is not assumed here, use x₁ ≠ -x₂? No, pick y ∈ Y?
      -- Wait: if z = 0, then a • x₁ = -b • x₂, so x₁ = -(b/a) • x₂; taking norms a = b and x₁ = -x₂,
      -- impossible since inner x₁ w ≠ 0... wait if Y = ∅ then hYsd says Y = S2, nonempty!
      have hYne : Y.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have : w ∈ Y := by rw [hYsd]; exact ⟨hwS2, fun u hu => by rw [hemp] at hu; exact hu.elim⟩
        rw [hemp] at this; exact this
      obtain ⟨y, hy⟩ := hYne
      have := hzpos y hy
      rw [h0, inner_zero_left] at this
      linarith
    have hznpos : 0 < ‖z‖ := norm_pos_iff.mpr hzne
    let z' := ‖z‖⁻¹ • z
    have hz'R : z' ∈ dualOpen Y := ⟨by
      change ‖‖z‖⁻¹ • z‖ = 1
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hznpos.ne'],
      fun y hy => by
        rw [inner_smul_left, RCLike.conj_to_real]
        exact mul_pos (inv_pos.mpr hznpos) (hzpos y hy)⟩
    have hz'w : inner ℝ w z' = 0 := by rw [inner_smul_right, hzw, mul_zero]
    exact hdisj z' hz'R hz'w
  have hYcl : Y ⊆ closure (dualOpen Y) := by
    intro y hy
    obtain ⟨x₀, hx₀⟩ := hRne
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t := min (1 / 2) (ε / 5)
    have ht0 : 0 < t := lt_min (by norm_num) (by linarith)
    let z := (1 - t) • y + t • x₀
    have hy' : y ∈ dualClosed Y := hYsd ▸ hy
    have hzpos : ∀ u ∈ Y, 0 < inner ℝ z u := fun u hu => by
      simp only [z, inner_add_left, inner_smul_left, RCLike.conj_to_real]
      have h1 := mul_nonneg (show 0 ≤ 1 - t by linarith [min_le_left (1 / 2 : ℝ) (ε / 5)]) (hy'.2 u hu)
      have h2 := mul_pos ht0 (hx₀.2 u hu)
      linarith
    have hzne : z ≠ 0 := by
      intro h0; have := hzpos y hy; rw [h0, inner_zero_left] at this; linarith
    have hznpos : 0 < ‖z‖ := norm_pos_iff.mpr hzne
    refine ⟨‖z‖⁻¹ • z, ⟨by
      change ‖‖z‖⁻¹ • z‖ = 1
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hznpos.ne'],
      fun u hu => by rw [inner_smul_left, RCLike.conj_to_real]; exact mul_pos (inv_pos.mpr hznpos) (hzpos u hu)⟩, ?_⟩
    rw [dist_eq_norm]
    have hyz : ‖y - z‖ ≤ 2 * t := by
      have : y - z = t • (y - x₀) := by simp only [z, sub_smul, one_smul, smul_sub]; abel
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
      have : ‖y - x₀‖ ≤ 2 := by
        calc ‖y - x₀‖ ≤ ‖y‖ + ‖x₀‖ := norm_sub_le y x₀
          _ = 1 + 1 := by rw [hy'.1, hx₀.1]
          _ = 2 := by norm_num
      nlinarith
    have hzv : ‖z - ‖z‖⁻¹ • z‖ = |‖z‖ - 1| := by
      have : z - ‖z‖⁻¹ • z = (1 - ‖z‖⁻¹) • z := by simp [sub_smul, one_smul]
      have h1 : |1 - ‖z‖⁻¹| * ‖z‖ = |(1 - ‖z‖⁻¹) * ‖z‖| := by rw [abs_mul, abs_of_pos hznpos]
      rw [this, norm_smul, Real.norm_eq_abs, h1]
      congr 1; field_simp [hznpos.ne']
    have hz1 : |‖z‖ - 1| ≤ 2 * t := by
      have := abs_norm_sub_norm_le z y
      rw [hy'.1] at this
      rw [norm_sub_rev] at this
      linarith
    calc ‖y - ‖z‖⁻¹ • z‖ = ‖(y - z) + (z - ‖z‖⁻¹ • z)‖ := by congr 1; abel
      _ ≤ ‖y - z‖ + ‖z - ‖z‖⁻¹ • z‖ := norm_add_le _ _
      _ ≤ 2 * t + 2 * t := by linarith
      _ < ε := by
        have : t ≤ ε / 5 := min_le_right _ _
        linarith
  rcases hsign with hpos | hneg
  · left; rw [hYsd]
    refine ⟨hwS2, fun y hy => ?_⟩
    have hcl : IsClosed {x : E | 0 ≤ inner ℝ w x} :=
      isClosed_le continuous_const (continuous_const.inner continuous_id)
    exact closure_minimal (fun x hx => (hpos x hx).le) hcl (hYcl hy)
  · right; rw [hYsd]
    refine ⟨neg_mem_S2 hwS2, fun y hy => ?_⟩
    have hcl : IsClosed {x : E | 0 ≤ inner ℝ (-w) x} :=
      isClosed_le continuous_const (continuous_const.inner continuous_id)
    exact closure_minimal (fun x hx => show (0 : ℝ) ≤ inner ℝ (-w) x by rw [inner_neg_left]; linarith [hneg x hx]) hcl (hYcl hy)

private lemma four_self_dual_octahedral {Y : Fin 4 → Set E}
    (hYc : ∀ i, IsClosed (Y i)) (hYsub : ∀ i, Y i ⊆ S2) (hYne : ∀ i, (Y i).Nonempty)
    (hYpos : ∀ i, ∀ u ∈ Y i, ∀ v ∈ Y i, 0 ≤ inner ℝ u v)
    (hRne : ∀ i, (dualOpen (Y i)).Nonempty)
    (hRsubY : ∀ i, dualOpen (Y i) ⊆ Y i)
    (hYsd : ∀ i, Y i = dualClosed (Y i))
    (hRdisj : ∀ i j, i ≠ j →
      Disjoint (dualOpen (Y i) ∪ Neg.neg '' dualOpen (Y i))
        (dualOpen (Y j) ∪ Neg.neg '' dualOpen (Y j))) :
    ∀ i : Fin 4, ∃ e₀ e₁ e₂ : E, e₀ ∈ S2 ∧ e₁ ∈ S2 ∧ e₂ ∈ S2 ∧
      inner ℝ e₀ e₁ = 0 ∧ inner ℝ e₀ e₂ = 0 ∧ inner ℝ e₁ e₂ = 0 ∧
      e₀ ∈ Y i ∧ e₁ ∈ Y i ∧ e₂ ∈ Y i := by
  -- Helper: flipping Y i to -Y i preserves all hypotheses
  have hflip_props : ∀ (Z : Set E), IsClosed Z → Z ⊆ S2 → Z.Nonempty →
      (∀ u ∈ Z, ∀ v ∈ Z, 0 ≤ inner ℝ u v) → (dualOpen Z).Nonempty →
      dualOpen Z ⊆ Z → Z = dualClosed Z →
      let Z' := Neg.neg '' Z
      IsClosed Z' ∧ Z' ⊆ S2 ∧ Z'.Nonempty ∧
      (∀ u ∈ Z', ∀ v ∈ Z', 0 ≤ inner ℝ u v) ∧
      dualOpen Z' = Neg.neg '' dualOpen Z ∧ (dualOpen Z').Nonempty ∧
      dualOpen Z' ⊆ Z' ∧ Z' = dualClosed Z' := by
    intro Z hZc hZsub hZne hZpos hRZne hRZsub hZsd
    have hdual : dualOpen (Neg.neg '' Z) = Neg.neg '' dualOpen Z := by
      ext v; constructor
      · rintro ⟨hvS2, hv⟩
        exact ⟨-v, ⟨neg_mem_S2 hvS2, fun w hw => by
          simpa [inner_neg_left, inner_neg_right] using hv (-w) ⟨w, hw, rfl⟩⟩, neg_neg v⟩
      · rintro ⟨v', hv', rfl⟩
        exact ⟨neg_mem_S2 hv'.1, fun w ⟨w', hw', hw'eq⟩ => by
          rw [← hw'eq]; simpa [inner_neg_left, inner_neg_right] using hv'.2 w' hw'⟩
    refine ⟨(Homeomorph.neg E).isClosedMap _ hZc,
      by rintro _ ⟨u, hu, rfl⟩; exact neg_mem_S2 (hZsub hu),
      hZne.image _,
      by rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩; simpa [inner_neg_left, inner_neg_right] using hZpos u hu v hv,
      hdual,
      by rw [hdual]; exact hRZne.image _,
      by rw [hdual]; exact Set.image_mono hRZsub, ?_⟩
    ext v; constructor
    · rintro ⟨v', hv', rfl⟩
      exact ⟨neg_mem_S2 (hZsub hv'), fun w ⟨w', hw', hw'eq⟩ => by
        rw [← hw'eq]; simpa [inner_neg_left, inner_neg_right] using (hZsd ▸ hv').2 w' hw'⟩
    · rintro ⟨hvS2, hv⟩
      refine ⟨-v, ?_, neg_neg v⟩
      rw [hZsd]
      exact ⟨neg_mem_S2 hvS2, fun w hw => by
        simpa [inner_neg_left, inner_neg_right] using hv (-w) ⟨w, hw, rfl⟩⟩
  -- Step 1: Separate (0, 1)
  obtain ⟨⟨u₁, hu₁0, hnu₁1⟩, ⟨v₁, hv₁0, hv₁1⟩⟩ := exists_sep_pair
    (hYc 0) (hYc 1) (hYsub 0) (hYsub 1) (hYne 0) (hYne 1) (hRne 0) (hRne 1)
    (hYsd 0) (hYsd 1) (hRdisj 0 1 (by decide))
  have hu₁v₁ : inner ℝ u₁ v₁ = 0 := by
    have h1 := hYpos 0 u₁ hu₁0 v₁ hv₁0
    have h2 := hYpos 1 (-u₁) hnu₁1 v₁ hv₁1
    rw [inner_neg_left] at h2
    linarith
  let w₁ := cross3 u₁ v₁
  have hw₁S2 : w₁ ∈ S2 := cross3_mem_S2 (hYsub 0 hu₁0) (hYsub 0 hv₁0) hu₁v₁
  have hu₁w₁ : inner ℝ u₁ w₁ = 0 := by rw [real_inner_comm]; exact inner_cross3_left u₁ v₁
  have hv₁w₁ : inner ℝ v₁ w₁ = 0 := by rw [real_inner_comm]; exact inner_cross3_right u₁ v₁
  -- w₁^⊥ ⊆ (Y 0 ∪ -Y 0) ∪ (Y 1 ∪ -Y 1), so dualOpen (Y 2) and dualOpen (Y 3) miss w₁^⊥
  have hdisj_w₁ : ∀ m : Fin 4, m ≠ 0 → m ≠ 1 → ∀ x ∈ dualOpen (Y m), inner ℝ w₁ x ≠ 0 := by
    intro m hm0 hm1 x hx hwx
    have hcov01 := plane_covered_of_ortho_pair (hYsd 0) (hYsd 1) (hYsub 0 hu₁0) (hYsub 0 hv₁0)
      hw₁S2 hu₁v₁ hu₁w₁ hv₁w₁ hu₁0 hv₁0 hnu₁1 hv₁1 hx.1 hwx
    have hxm : x ∈ dualOpen (Y m) ∪ Neg.neg '' dualOpen (Y m) := Or.inl hx
    have hnot_in : ∀ k : Fin 4, k ≠ m → ¬ (x ∈ Y k ∨ -x ∈ Y k) := by
      intro k hkm hxk
      -- x ∈ dualOpen (Y m) is open, Y k ⊆ closure (dualOpen (Y k))
      -- Actually simpler: x ∈ Y k ∪ -Y k contradicts dualOpen (Y m) disjoint from Y k?
      -- Wait: if x ∈ Y k, then for any y ∈ dualOpen (Y m),Wait: use hRdisj directly via open ball!
      -- Even simpler: x ∈ dualOpen (Y m) and if x ∈ Y k = dualClosed (Y k), take x_t = (1-t)x + t*r_k ∈ dualOpen (Y k)!
      have hbad : ∀ (Z : Set E), IsClosed Z → Z ⊆ S2 → Z.Nonempty → (dualOpen Z).Nonempty →
          Z = dualClosed Z → Disjoint (dualOpen (Y m)) (dualOpen Z) → x ∉ Z := by
        intro Z hZc hZsub hZne hRZne hZsd hDZ hxZ
        obtain ⟨δ, hδ, hopen⟩ := dualOpen_open_in_S2 (hYc m) (hYsub m) (hYne m) x hx
        obtain ⟨x₀, hx₀⟩ := hRZne
        let t := min (1 / 2) (δ / 5)
        have ht0 : 0 < t := lt_min (by norm_num) (by linarith)
        let z := (1 - t) • x + t • x₀
        have hx' : x ∈ dualClosed Z := hZsd ▸ hxZ
        have hzpos : ∀ u ∈ Z, 0 < inner ℝ z u := fun u hu => by
          simp only [z, inner_add_left, inner_smul_left, RCLike.conj_to_real]
          have h1 := mul_nonneg (show 0 ≤ 1 - t by linarith [min_le_left (1 / 2 : ℝ) (δ / 5)]) (hx'.2 u hu)
          have h2 := mul_pos ht0 (hx₀.2 u hu)
          linarith
        have hzne : z ≠ 0 := by intro h0; have := hzpos x hxZ; rw [h0, inner_zero_left] at this; linarith
        have hznpos : 0 < ‖z‖ := norm_pos_iff.mpr hzne
        let z' := ‖z‖⁻¹ • z
        have hz'S2 : z' ∈ S2 := by
          change ‖‖z‖⁻¹ • z‖ = 1; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hznpos.ne']
        have hz'Z : z' ∈ dualOpen Z := ⟨hz'S2, fun u hu => by
          rw [inner_smul_left, RCLike.conj_to_real]; exact mul_pos (inv_pos.mpr hznpos) (hzpos u hu)⟩
        have hdist : ‖z' - x‖ < δ := by
          have hxz : ‖x - z‖ ≤ 2 * t := by
            have : x - z = t • (x - x₀) := by simp only [z, sub_smul, one_smul, smul_sub]; abel
            rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
            have : ‖x - x₀‖ ≤ 2 := by
              calc ‖x - x₀‖ ≤ ‖x‖ + ‖x₀‖ := norm_sub_le x x₀
                _ = 1 + 1 := by rw [hx.1, hx₀.1]
                _ = 2 := by norm_num
            nlinarith
          have hzv : ‖z - z'‖ = |‖z‖ - 1| := by
            have : z - z' = (1 - ‖z‖⁻¹) • z := by simp [z', sub_smul, one_smul]
            have h1 : |1 - ‖z‖⁻¹| * ‖z‖ = |(1 - ‖z‖⁻¹) * ‖z‖| := by rw [abs_mul, abs_of_pos hznpos]
            rw [this, norm_smul, Real.norm_eq_abs, h1]
            congr 1; field_simp [hznpos.ne']
          have hz1 : |‖z‖ - 1| ≤ 2 * t := by
            have := abs_norm_sub_norm_le z x; rw [hx.1, norm_sub_rev] at this; linarith
          rw [norm_sub_rev]
          calc ‖x - z'‖ = ‖(x - z) + (z - z')‖ := by congr 1; abel
            _ ≤ ‖x - z‖ + ‖z - z'‖ := norm_add_le _ _
            _ ≤ 2 * t + 2 * t := by linarith
            _ < δ := by
              have : t ≤ δ / 5 := min_le_right _ _
              linarith
        exact Set.disjoint_left.mp hDZ (hopen z' hz'S2 hdist) hz'Z
      rcases hxk with hx1 | hnx1
      · exact hbad (Y k) (hYc k) (hYsub k) (hYne k) (hRne k) (hYsd k)
          ((hRdisj m k hkm.symm).mono Set.subset_union_left Set.subset_union_left) hx1
      · obtain ⟨hc', hs', hne', _, hd', hrne', _, hsd'⟩ :=
          hflip_props (Y k) (hYc k) (hYsub k) (hYne k) (hYpos k) (hRne k) (hRsubY k) (hYsd k)
        exact hbad (Neg.neg '' Y k) hc' hs' hne' hrne' hsd'
          (by rw [hd']; exact (hRdisj m k hkm.symm).mono Set.subset_union_left Set.subset_union_right)
          ⟨-x, hnx1, neg_neg x⟩
    rcases hcov01 with h0 | h1
    · exact hnot_in 0 hm0.symm h0
    · exact hnot_in 1 hm1.symm h1
  -- So w₁ ∈ ±Y 2 and w₁ ∈ ±Y 3
  have hw1_2 := mem_or_neg_mem_of_disjoint_plane (hYsd 2) (hRne 2) hw₁S2
    (hdisj_w₁ 2 (by decide) (by decide))
  have hw1_3 := mem_or_neg_mem_of_disjoint_plane (hYsd 3) (hRne 3) hw₁S2
    (hdisj_w₁ 3 (by decide) (by decide))
  -- Normalize signs of Y 2, Y 3 so w₁ ∈ Y2' and w₁ ∈ Y3'
  have hmain_norm : ∀ (Z₀ Z₁ Z₂ Z₃ : Set E),
      (IsClosed Z₀ ∧ Z₀ ⊆ S2 ∧ Z₀.Nonempty ∧ (∀ u ∈ Z₀, ∀ v ∈ Z₀, 0 ≤ inner ℝ u v) ∧
        (dualOpen Z₀).Nonempty ∧ dualOpen Z₀ ⊆ Z₀ ∧ Z₀ = dualClosed Z₀) →
      (IsClosed Z₁ ∧ Z₁ ⊆ S2 ∧ Z₁.Nonempty ∧ (∀ u ∈ Z₁, ∀ v ∈ Z₁, 0 ≤ inner ℝ u v) ∧
        (dualOpen Z₁).Nonempty ∧ dualOpen Z₁ ⊆ Z₁ ∧ Z₁ = dualClosed Z₁) →
      (IsClosed Z₂ ∧ Z₂ ⊆ S2 ∧ Z₂.Nonempty ∧ (∀ u ∈ Z₂, ∀ v ∈ Z₂, 0 ≤ inner ℝ u v) ∧
        (dualOpen Z₂).Nonempty ∧ dualOpen Z₂ ⊆ Z₂ ∧ Z₂ = dualClosed Z₂) →
      (IsClosed Z₃ ∧ Z₃ ⊆ S2 ∧ Z₃.Nonempty ∧ (∀ u ∈ Z₃, ∀ v ∈ Z₃, 0 ≤ inner ℝ u v) ∧
        (dualOpen Z₃).Nonempty ∧ dualOpen Z₃ ⊆ Z₃ ∧ Z₃ = dualClosed Z₃) →
      Disjoint (dualOpen Z₀ ∪ Neg.neg '' dualOpen Z₀) (dualOpen Z₁ ∪ Neg.neg '' dualOpen Z₁) →
      Disjoint (dualOpen Z₀ ∪ Neg.neg '' dualOpen Z₀) (dualOpen Z₂ ∪ Neg.neg '' dualOpen Z₂) →
      Disjoint (dualOpen Z₀ ∪ Neg.neg '' dualOpen Z₀) (dualOpen Z₃ ∪ Neg.neg '' dualOpen Z₃) →
      Disjoint (dualOpen Z₁ ∪ Neg.neg '' dualOpen Z₁) (dualOpen Z₂ ∪ Neg.neg '' dualOpen Z₂) →
      Disjoint (dualOpen Z₁ ∪ Neg.neg '' dualOpen Z₁) (dualOpen Z₃ ∪ Neg.neg '' dualOpen Z₃) →
      Disjoint (dualOpen Z₂ ∪ Neg.neg '' dualOpen Z₂) (dualOpen Z₃ ∪ Neg.neg '' dualOpen Z₃) →
      ∀ (e₁ e₂ e₃ : E), e₁ ∈ S2 → e₂ ∈ S2 → e₃ ∈ S2 →
      inner ℝ e₁ e₂ = 0 → inner ℝ e₁ e₃ = 0 → inner ℝ e₂ e₃ = 0 →
      e₂ ∈ Z₀ → e₃ ∈ Z₀ → -e₂ ∈ Z₁ → e₃ ∈ Z₁ → e₁ ∈ Z₂ → e₂ ∈ Z₂ → e₁ ∈ Z₃ → -e₂ ∈ Z₃ →
      (∃ a b c : E, a ∈ S2 ∧ b ∈ S2 ∧ c ∈ S2 ∧ inner ℝ a b = 0 ∧ inner ℝ a c = 0 ∧ inner ℝ b c = 0 ∧
        a ∈ Z₀ ∧ b ∈ Z₀ ∧ c ∈ Z₀) ∧
      (∃ a b c : E, a ∈ S2 ∧ b ∈ S2 ∧ c ∈ S2 ∧ inner ℝ a b = 0 ∧ inner ℝ a c = 0 ∧ inner ℝ b c = 0 ∧
        a ∈ Z₁ ∧ b ∈ Z₁ ∧ c ∈ Z₁) ∧
      (∃ a b c : E, a ∈ S2 ∧ b ∈ S2 ∧ c ∈ S2 ∧ inner ℝ a b = 0 ∧ inner ℝ a c = 0 ∧ inner ℝ b c = 0 ∧
        a ∈ Z₂ ∧ b ∈ Z₂ ∧ c ∈ Z₂) ∧
      (∃ a b c : E, a ∈ S2 ∧ b ∈ S2 ∧ c ∈ S2 ∧ inner ℝ a b = 0 ∧ inner ℝ a c = 0 ∧ inner ℝ b c = 0 ∧
        a ∈ Z₃ ∧ b ∈ Z₃ ∧ c ∈ Z₃) := by
    intro Z₀ Z₁ Z₂ Z₃ hZ0 hZ1 hZ2 hZ3 hd01 hd02 hd03 hd12 hd13 hd23
      e₁ e₂ e₃ he1 he2 he3 h12 h13 h23 he20 he30 hne21 he31 he12 he22 he13 hne23
    obtain ⟨⟨u₂, hu20, hnu22⟩, _⟩ := exists_sep_pair hZ0.1 hZ2.1 hZ0.2.1 hZ2.2.1
      hZ0.2.2.1 hZ2.2.2.1 hZ0.2.2.2.2.1 hZ2.2.2.2.2.1 hZ0.2.2.2.2.2.2 hZ2.2.2.2.2.2.2 hd02
    obtain ⟨_, ⟨w₃, hw30, hw33⟩⟩ := exists_sep_pair hZ0.1 hZ3.1 hZ0.2.1 hZ3.2.1
      hZ0.2.2.1 hZ3.2.2.1 hZ0.2.2.2.2.1 hZ3.2.2.2.2.1 hZ0.2.2.2.2.2.2 hZ3.2.2.2.2.2.2 hd03
    obtain ⟨_, ⟨p, hp1, hp2⟩⟩ := exists_sep_pair hZ1.1 hZ2.1 hZ1.2.1 hZ2.2.1
      hZ1.2.2.1 hZ2.2.2.1 hZ1.2.2.2.2.1 hZ2.2.2.2.2.1 hZ1.2.2.2.2.2.2 hZ2.2.2.2.2.2.2 hd12
    obtain ⟨⟨q, hq1, hnq3⟩, _⟩ := exists_sep_pair hZ1.1 hZ3.1 hZ1.2.1 hZ3.2.1
      hZ1.2.2.1 hZ3.2.2.1 hZ1.2.2.2.2.1 hZ3.2.2.2.2.1 hZ1.2.2.2.2.2.2 hZ3.2.2.2.2.2.2 hd13
    have hu2_e2 : inner ℝ e₂ u₂ = 0 := by
      have h1 := hZ0.2.2.2.1 e₂ he20 u₂ hu20
      have h2 := hZ2.2.2.2.1 e₂ he22 (-u₂) hnu22
      rw [inner_neg_right] at h2; linarith
    have hw3_e2 : inner ℝ e₂ w₃ = 0 := by
      have h1 := hZ0.2.2.2.1 e₂ he20 w₃ hw30
      have h2 := hZ3.2.2.2.1 (-e₂) hne23 w₃ hw33
      rw [inner_neg_left] at h2; linarith
    have hp_e2 : inner ℝ e₂ p = 0 := by
      have h1 := hZ1.2.2.2.1 (-e₂) hne21 p hp1
      have h2 := hZ2.2.2.2.1 e₂ he22 p hp2
      rw [inner_neg_left] at h1; linarith
    have hq_e2 : inner ℝ e₂ q = 0 := by
      have h1 := hZ1.2.2.2.1 (-e₂) hne21 q hq1
      have h2 := hZ3.2.2.2.1 (-e₂) hne23 (-q) hnq3
      rw [inner_neg_left] at h1; rw [inner_neg_left, inner_neg_right, neg_neg] at h2; linarith
    set a₁ := -inner ℝ e₁ u₂
    set a₃ := inner ℝ e₃ u₂
    set d₁ := inner ℝ e₁ w₃
    set d₃ := inner ℝ e₃ w₃
    set p₁ := inner ℝ e₁ p
    set p₃ := inner ℝ e₃ p
    set q₁ := -inner ℝ e₁ q
    set q₃ := inner ℝ e₃ q
    have ha₁ : 0 ≤ a₁ := by
      have := hZ2.2.2.2.1 e₁ he12 (-u₂) hnu22; rw [inner_neg_right] at this; exact this
    have ha₃ : 0 ≤ a₃ := hZ0.2.2.2.1 e₃ he30 u₂ hu20
    have hd₁ : 0 ≤ d₁ := hZ3.2.2.2.1 e₁ he13 w₃ hw33
    have hd₃ : 0 ≤ d₃ := hZ0.2.2.2.1 e₃ he30 w₃ hw30
    have hp₁ : 0 ≤ p₁ := hZ2.2.2.2.1 e₁ he12 p hp2
    have hp₃ : 0 ≤ p₃ := hZ1.2.2.2.1 e₃ he31 p hp1
    have hq₁ : 0 ≤ q₁ := by
      have := hZ3.2.2.2.1 e₁ he13 (-q) hnq3; rw [inner_neg_right] at this; exact this
    have hq₃ : 0 ≤ q₃ := hZ1.2.2.2.1 e₃ he31 q hq1
    have ha_sq : a₁ ^ 2 + a₃ ^ 2 = 1 := by
      have h := inner_expand_triple he1 he2 he3 h12 h13 h23 u₂ u₂
      rw [inner_self_of_mem_S2 (hZ0.2.1 hu20), hu2_e2] at h
      dsimp only [a₁, a₃]; nlinarith
    have hd_sq : d₁ ^ 2 + d₃ ^ 2 = 1 := by
      have h := inner_expand_triple he1 he2 he3 h12 h13 h23 w₃ w₃
      rw [inner_self_of_mem_S2 (hZ0.2.1 hw30), hw3_e2] at h
      dsimp only [d₁, d₃]; nlinarith
    have hp_sq : p₁ ^ 2 + p₃ ^ 2 = 1 := by
      have h := inner_expand_triple he1 he2 he3 h12 h13 h23 p p
      rw [inner_self_of_mem_S2 (hZ1.2.1 hp1), hp_e2] at h
      dsimp only [p₁, p₃]; nlinarith
    have hq_sq : q₁ ^ 2 + q₃ ^ 2 = 1 := by
      have h := inner_expand_triple he1 he2 he3 h12 h13 h23 q q
      rw [inner_self_of_mem_S2 (hZ1.2.1 hq1), hq_e2] at h
      dsimp only [q₁, q₃]; nlinarith
    have hi1 : a₁ * d₁ ≤ a₃ * d₃ := by
      have h := hZ0.2.2.2.1 u₂ hu20 w₃ hw30
      rw [inner_expand_triple he1 he2 he3 h12 h13 h23 u₂ w₃, hu2_e2, hw3_e2] at h
      dsimp only [a₁, a₃, d₁, d₃]; linarith
    have hi2 : p₁ * q₁ ≤ p₃ * q₃ := by
      have h := hZ1.2.2.2.1 p hp1 q hq1
      rw [inner_expand_triple he1 he2 he3 h12 h13 h23 p q, hp_e2, hq_e2] at h
      dsimp only [p₁, p₃, q₁, q₃]; linarith
    have hi3 : a₃ * p₃ ≤ a₁ * p₁ := by
      have h := hZ2.2.2.2.1 (-u₂) hnu22 p hp2
      rw [inner_neg_left, inner_expand_triple he1 he2 he3 h12 h13 h23 u₂ p, hu2_e2, hp_e2] at h
      dsimp only [a₁, a₃, p₁, p₃]; linarith
    have hi4 : d₃ * q₃ ≤ d₁ * q₁ := by
      have h := hZ3.2.2.2.1 w₃ hw33 (-q) hnq3
      rw [inner_neg_right, inner_expand_triple he1 he2 he3 h12 h13 h23 w₃ q, hw3_e2, hq_e2] at h
      dsimp only [d₁, d₃, q₁, q₃]; linarith
    obtain ⟨heq1, heq2, heq3, heq4⟩ :=
      four_ineq_eq ha₁ ha₃ hd₁ hd₃ hp₁ hp₃ hq₁ hq₃ ha_sq hd_sq hp_sq hq_sq hi1 hi2 hi3 hi4
    refine ⟨⟨e₂, u₂, w₃, he2, hZ0.2.1 hu20, hZ0.2.1 hw30, hu2_e2, hw3_e2, ?_, he20, hu20, hw30⟩,
      ⟨-e₂, p, q, neg_mem_S2 he2, hZ1.2.1 hp1, hZ1.2.1 hq1,
        by rw [inner_neg_left, hp_e2, neg_zero], by rw [inner_neg_left, hq_e2, neg_zero], ?_,
        hne21, hp1, hq1⟩,
      ⟨e₂, -u₂, p, he2, neg_mem_S2 (hZ0.2.1 hu20), hZ2.2.1 hp2,
        by rw [inner_neg_right, hu2_e2, neg_zero], hp_e2, ?_, he22, hnu22, hp2⟩,
      ⟨-e₂, w₃, -q, neg_mem_S2 he2, hZ3.2.1 hw33, neg_mem_S2 (hZ1.2.1 hq1),
        by rw [inner_neg_left, hw3_e2, neg_zero],
        by rw [inner_neg_left, inner_neg_right, neg_neg, hq_e2], ?_, hne23, hw33, hnq3⟩⟩
    · rw [inner_expand_triple he1 he2 he3 h12 h13 h23 u₂ w₃, hu2_e2, hw3_e2]
      dsimp only [a₁, a₃, d₁, d₃] at heq1; linarith
    · rw [inner_expand_triple he1 he2 he3 h12 h13 h23 p q, hp_e2, hq_e2]
      dsimp only [p₁, p₃, q₁, q₃] at heq2; linarith
    · rw [inner_neg_left, inner_expand_triple he1 he2 he3 h12 h13 h23 u₂ p, hu2_e2, hp_e2]
      dsimp only [a₁, a₃, p₁, p₃] at heq3; linarith
    · rw [inner_neg_right, inner_expand_triple he1 he2 he3 h12 h13 h23 w₃ q, hw3_e2, hq_e2]
      dsimp only [d₁, d₃, q₁, q₃] at heq4; linarith
  -- Build normalized Z₂, Z₃ with w₁ ∈ Z₂ and w₁ ∈ Z₃
  have hbuild_Z : ∀ (k : Fin 4), w₁ ∈ Y k ∨ -w₁ ∈ Y k →
      ∃ (Z : Set E), (Z = Y k ∨ Z = Neg.neg '' Y k) ∧ w₁ ∈ Z ∧
      (IsClosed Z ∧ Z ⊆ S2 ∧ Z.Nonempty ∧ (∀ u ∈ Z, ∀ v ∈ Z, 0 ≤ inner ℝ u v) ∧
        (dualOpen Z).Nonempty ∧ dualOpen Z ⊆ Z ∧ Z = dualClosed Z) ∧
      dualOpen Z ∪ Neg.neg '' dualOpen Z = dualOpen (Y k) ∪ Neg.neg '' dualOpen (Y k) := by
    intro k hk
    rcases hk with h | h
    · exact ⟨Y k, Or.inl rfl, h, ⟨hYc k, hYsub k, hYne k, hYpos k, hRne k, hRsubY k, hYsd k⟩, rfl⟩
    · obtain ⟨hc', hs', hne', hp', hd', hrne', hrsub', hsd'⟩ :=
        hflip_props (Y k) (hYc k) (hYsub k) (hYne k) (hYpos k) (hRne k) (hRsubY k) (hYsd k)
      refine ⟨Neg.neg '' Y k, Or.inr rfl, ⟨-w₁, h, neg_neg w₁⟩,
        ⟨hc', hs', hne', hp', hrne', hrsub', hsd'⟩, ?_⟩
      rw [hd', Set.image_image]
      simp only [neg_neg, Set.image_id']
      exact Set.union_comm _ _
  obtain ⟨Z₂, hZ2eq, hw1Z2, hZ2, hR2eq⟩ := hbuild_Z 2 hw1_2
  obtain ⟨Z₃, hZ3eq, hw1Z3, hZ3, hR3eq⟩ := hbuild_Z 3 hw1_3
  have hd02 : Disjoint (dualOpen (Y 0) ∪ Neg.neg '' dualOpen (Y 0))
      (dualOpen Z₂ ∪ Neg.neg '' dualOpen Z₂) := hR2eq ▸ hRdisj 0 2 (by decide)
  have hd03 : Disjoint (dualOpen (Y 0) ∪ Neg.neg '' dualOpen (Y 0))
      (dualOpen Z₃ ∪ Neg.neg '' dualOpen Z₃) := hR3eq ▸ hRdisj 0 3 (by decide)
  have hd12 : Disjoint (dualOpen (Y 1) ∪ Neg.neg '' dualOpen (Y 1))
      (dualOpen Z₂ ∪ Neg.neg '' dualOpen Z₂) := hR2eq ▸ hRdisj 1 2 (by decide)
  have hd13 : Disjoint (dualOpen (Y 1) ∪ Neg.neg '' dualOpen (Y 1))
      (dualOpen Z₃ ∪ Neg.neg '' dualOpen Z₃) := hR3eq ▸ hRdisj 1 3 (by decide)
  have hd23 : Disjoint (dualOpen Z₂ ∪ Neg.neg '' dualOpen Z₂)
      (dualOpen Z₃ ∪ Neg.neg '' dualOpen Z₃) := hR2eq ▸ hR3eq ▸ hRdisj 2 3 (by decide)
  -- Separate Z₂ from Z₃ to get e₂ := u₂₃ ∈ Z₂ ∩ (-Z₃), with e₂ ⊥ w₁
  obtain ⟨⟨e₂, he2Z2, hne2Z3⟩, _⟩ := exists_sep_pair hZ2.1 hZ3.1 hZ2.2.1 hZ3.2.1
    hZ2.2.2.1 hZ3.2.2.1 hZ2.2.2.2.2.1 hZ3.2.2.2.2.1 hZ2.2.2.2.2.2.2 hZ3.2.2.2.2.2.2 hd23
  have hw1e2 : inner ℝ w₁ e₂ = 0 := by
    have h1 := hZ2.2.2.2.1 w₁ hw1Z2 e₂ he2Z2
    have h2 := hZ3.2.2.2.1 w₁ hw1Z3 (-e₂) hne2Z3
    rw [inner_neg_right] at h2; linarith
  let e₃' := cross3 w₁ e₂
  have he3'S2 : e₃' ∈ S2 := cross3_mem_S2 hw₁S2 (hZ2.2.1 he2Z2) hw1e2
  have hw1e3' : inner ℝ w₁ e₃' = 0 := by rw [real_inner_comm]; exact inner_cross3_left w₁ e₂
  have he2e3' : inner ℝ e₂ e₃' = 0 := by rw [real_inner_comm]; exact inner_cross3_right w₁ e₂
  -- Now e₃'^⊥ ⊆ (Z₂ ∪ -Z₂) ∪ (Z₃ ∪ -Z₃), so dualOpen (Y 0) and dualOpen (Y 1) miss e₃'^⊥
  have hdisj_e3' : ∀ m : Fin 4, m ≠ 2 → m ≠ 3 → ∀ x ∈ dualOpen (Y m), inner ℝ e₃' x ≠ 0 := by
    intro m hm2 hm3 x hx he3x
    have hcov23 := plane_covered_of_ortho_pair hZ2.2.2.2.2.2.2 hZ3.2.2.2.2.2.2
      (hZ2.2.1 he2Z2) hw₁S2 he3'S2 (by rw [real_inner_comm]; exact hw1e2) he2e3' hw1e3'
      he2Z2 hw1Z2 hne2Z3 hw1Z3 hx.1 he3x
    have hbadZ : ∀ (Z : Set E), IsClosed Z → Z ⊆ S2 → Z.Nonempty → (dualOpen Z).Nonempty →
        Z = dualClosed Z → Disjoint (dualOpen (Y m)) (dualOpen Z) → x ∉ Z := by
      intro Z hZc hZsub hZne hRZne hZsd hDZ hxZ
      obtain ⟨δ, hδ, hopen⟩ := dualOpen_open_in_S2 (hYc m) (hYsub m) (hYne m) x hx
      obtain ⟨x₀, hx₀⟩ := hRZne
      let t := min (1 / 2) (δ / 5)
      have ht0 : 0 < t := lt_min (by norm_num) (by linarith)
      let z := (1 - t) • x + t • x₀
      have hx' : x ∈ dualClosed Z := hZsd ▸ hxZ
      have hzpos : ∀ u ∈ Z, 0 < inner ℝ z u := fun u hu => by
        simp only [z, inner_add_left, inner_smul_left, RCLike.conj_to_real]
        have h1 := mul_nonneg (show 0 ≤ 1 - t by linarith [min_le_left (1 / 2 : ℝ) (δ / 5)]) (hx'.2 u hu)
        have h2 := mul_pos ht0 (hx₀.2 u hu)
        linarith
      have hzne : z ≠ 0 := by intro h0; have := hzpos x hxZ; rw [h0, inner_zero_left] at this; linarith
      have hznpos : 0 < ‖z‖ := norm_pos_iff.mpr hzne
      let z' := ‖z‖⁻¹ • z
      have hz'S2 : z' ∈ S2 := by
        change ‖‖z‖⁻¹ • z‖ = 1; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hznpos.ne']
      have hz'Z : z' ∈ dualOpen Z := ⟨hz'S2, fun u hu => by
        rw [inner_smul_left, RCLike.conj_to_real]; exact mul_pos (inv_pos.mpr hznpos) (hzpos u hu)⟩
      have hdist : ‖z' - x‖ < δ := by
        have hxz : ‖x - z‖ ≤ 2 * t := by
          have : x - z = t • (x - x₀) := by simp only [z, sub_smul, one_smul, smul_sub]; abel
          rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
          have : ‖x - x₀‖ ≤ 2 := by
            calc ‖x - x₀‖ ≤ ‖x‖ + ‖x₀‖ := norm_sub_le x x₀
              _ = 1 + 1 := by rw [hx.1, hx₀.1]
              _ = 2 := by norm_num
          nlinarith
        have hzv : ‖z - z'‖ = |‖z‖ - 1| := by
          have : z - z' = (1 - ‖z‖⁻¹) • z := by simp [z', sub_smul, one_smul]
          have h1 : |1 - ‖z‖⁻¹| * ‖z‖ = |(1 - ‖z‖⁻¹) * ‖z‖| := by rw [abs_mul, abs_of_pos hznpos]
          rw [this, norm_smul, Real.norm_eq_abs, h1]
          congr 1; field_simp [hznpos.ne']
        have hz1 : |‖z‖ - 1| ≤ 2 * t := by
          have := abs_norm_sub_norm_le z x; rw [hx.1, norm_sub_rev] at this; linarith
        rw [norm_sub_rev]
        calc ‖x - z'‖ = ‖(x - z) + (z - z')‖ := by congr 1; abel
          _ ≤ ‖x - z‖ + ‖z - z'‖ := norm_add_le _ _
          _ ≤ 2 * t + 2 * t := by linarith
          _ < δ := by
            have : t ≤ δ / 5 := min_le_right _ _
            linarith
      exact Set.disjoint_left.mp hDZ (hopen z' hz'S2 hdist) hz'Z
    have hdisj_m2 : Disjoint (dualOpen (Y m) ∪ Neg.neg '' dualOpen (Y m))
        (dualOpen Z₂ ∪ Neg.neg '' dualOpen Z₂) := hR2eq ▸ hRdisj m 2 hm2
    have hdisj_m3 : Disjoint (dualOpen (Y m) ∪ Neg.neg '' dualOpen (Y m))
        (dualOpen Z₃ ∪ Neg.neg '' dualOpen Z₃) := hR3eq ▸ hRdisj m 3 hm3
    rcases hcov23 with (hx2 | hnx2) | (hx3 | hnx3)
    · exact hbadZ Z₂ hZ2.1 hZ2.2.1 hZ2.2.2.1 hZ2.2.2.2.2.1 hZ2.2.2.2.2.2.2
        (hdisj_m2.mono Set.subset_union_left Set.subset_union_left) hx2
    · obtain ⟨hc', hs', hne', _, hd', hrne', _, hsd'⟩ :=
        hflip_props Z₂ hZ2.1 hZ2.2.1 hZ2.2.2.1 hZ2.2.2.2.1 hZ2.2.2.2.2.1 hZ2.2.2.2.2.2.1 hZ2.2.2.2.2.2.2
      exact hbadZ (Neg.neg '' Z₂) hc' hs' hne' hrne' hsd'
        (by rw [hd']; exact hdisj_m2.mono Set.subset_union_left Set.subset_union_right)
        ⟨-x, hnx2, neg_neg x⟩
    · exact hbadZ Z₃ hZ3.1 hZ3.2.1 hZ3.2.2.1 hZ3.2.2.2.2.1 hZ3.2.2.2.2.2.2
        (hdisj_m3.mono Set.subset_union_left Set.subset_union_left) hx3
    · obtain ⟨hc', hs', hne', _, hd', hrne', _, hsd'⟩ :=
        hflip_props Z₃ hZ3.1 hZ3.2.1 hZ3.2.2.1 hZ3.2.2.2.1 hZ3.2.2.2.2.1 hZ3.2.2.2.2.2.1 hZ3.2.2.2.2.2.2
      exact hbadZ (Neg.neg '' Z₃) hc' hs' hne' hrne' hsd'
        (by rw [hd']; exact hdisj_m3.mono Set.subset_union_left Set.subset_union_right)
        ⟨-x, hnx3, neg_neg x⟩
  have he3'_0 := mem_or_neg_mem_of_disjoint_plane (hYsd 0) (hRne 0) he3'S2
    (hdisj_e3' 0 (by decide) (by decide))
  have he3'_1 := mem_or_neg_mem_of_disjoint_plane (hYsd 1) (hRne 1) he3'S2
    (hdisj_e3' 1 (by decide) (by decide))
  -- Choose e₃ = ±e₃' so e₃ ∈ Y 0!
  have he3_ex : ∃ e₃ ∈ S2, inner ℝ w₁ e₃ = 0 ∧ inner ℝ e₂ e₃ = 0 ∧ e₃ ∈ Y 0 ∧
      (e₃ ∈ Y 1 ∨ -e₃ ∈ Y 1) := by
    rcases he3'_0 with h | h
    · exact ⟨e₃', he3'S2, hw1e3', he2e3', h, he3'_1⟩
    · refine ⟨-e₃', neg_mem_S2 he3'S2, by rw [inner_neg_right, hw1e3', neg_zero],
        by rw [inner_neg_right, he2e3', neg_zero], h, ?_⟩
      rcases he3'_1 with h1 | h1
      · exact Or.inr (by simpa using h1)
      · exact Or.inl h1
  obtain ⟨e₃, he3S2, hw1e3, he2e3, he3Y0, he3Y1⟩ := he3_ex
  -- Helper to lift basis from Z_i back to Y i
  have hback : ∀ (k : Fin 4) (Z : Set E), (Z = Y k ∨ Z = Neg.neg '' Y k) →
      (∃ a b c : E, a ∈ S2 ∧ b ∈ S2 ∧ c ∈ S2 ∧ inner ℝ a b = 0 ∧ inner ℝ a c = 0 ∧ inner ℝ b c = 0 ∧
        a ∈ Z ∧ b ∈ Z ∧ c ∈ Z) →
      ∃ a b c : E, a ∈ S2 ∧ b ∈ S2 ∧ c ∈ S2 ∧ inner ℝ a b = 0 ∧ inner ℝ a c = 0 ∧ inner ℝ b c = 0 ∧
        a ∈ Y k ∧ b ∈ Y k ∧ c ∈ Y k := by
    intro k Z hZ ⟨a, b, c, ha, hb, hc, hab, hac, hbc, haZ, hbZ, hcZ⟩
    rcases hZ with rfl | rfl
    · exact ⟨a, b, c, ha, hb, hc, hab, hac, hbc, haZ, hbZ, hcZ⟩
    · rcases haZ with ⟨a', ha', rfl⟩
      rcases hbZ with ⟨b', hb', rfl⟩
      rcases hcZ with ⟨c', hc', rfl⟩
      refine ⟨a', b', c', by simpa using neg_mem_S2 ha, by simpa using neg_mem_S2 hb,
        by simpa using neg_mem_S2 hc, ?_, ?_, ?_, ha', hb', hc'⟩
      · simpa [inner_neg_left, inner_neg_right] using hab
      · simpa [inner_neg_left, inner_neg_right] using hac
      · simpa [inner_neg_left, inner_neg_right] using hbc
  -- Now normalize (Z₁, e₂', Z₂', Z₃') according to whether e₃ ∈ Y 1 or -e₃ ∈ Y 1, and whether ±e₂ ∈ Y 0!
  have hY0props : IsClosed (Y 0) ∧ Y 0 ⊆ S2 ∧ (Y 0).Nonempty ∧
      (∀ u ∈ Y 0, ∀ v ∈ Y 0, 0 ≤ inner ℝ u v) ∧ (dualOpen (Y 0)).Nonempty ∧
      dualOpen (Y 0) ⊆ Y 0 ∧ Y 0 = dualClosed (Y 0) :=
    ⟨hYc 0, hYsub 0, hYne 0, hYpos 0, hRne 0, hRsubY 0, hYsd 0⟩
  have hY1props : IsClosed (Y 1) ∧ Y 1 ⊆ S2 ∧ (Y 1).Nonempty ∧
      (∀ u ∈ Y 1, ∀ v ∈ Y 1, 0 ≤ inner ℝ u v) ∧ (dualOpen (Y 1)).Nonempty ∧
      dualOpen (Y 1) ⊆ Y 1 ∧ Y 1 = dualClosed (Y 1) :=
    ⟨hYc 1, hYsub 1, hYne 1, hYpos 1, hRne 1, hRsubY 1, hYsd 1⟩
  have hconclude : ∀ (Z₁ Z₂' Z₃' : Set E) (e₂' : E),
      (Z₁ = Y 1 ∨ Z₁ = Neg.neg '' Y 1) →
      ((Z₂' = Z₂ ∧ Z₃' = Z₃) ∨ (Z₂' = Z₃ ∧ Z₃' = Z₂)) →
      (IsClosed Z₁ ∧ Z₁ ⊆ S2 ∧ Z₁.Nonempty ∧ (∀ u ∈ Z₁, ∀ v ∈ Z₁, 0 ≤ inner ℝ u v) ∧
        (dualOpen Z₁).Nonempty ∧ dualOpen Z₁ ⊆ Z₁ ∧ Z₁ = dualClosed Z₁) →
      dualOpen Z₁ ∪ Neg.neg '' dualOpen Z₁ = dualOpen (Y 1) ∪ Neg.neg '' dualOpen (Y 1) →
      e₂' ∈ S2 → inner ℝ w₁ e₂' = 0 → inner ℝ e₂' e₃ = 0 →
      e₂' ∈ Y 0 → -e₂' ∈ Z₁ → e₃ ∈ Z₁ → w₁ ∈ Z₂' → e₂' ∈ Z₂' → w₁ ∈ Z₃' → -e₂' ∈ Z₃' →
      ∀ i : Fin 4, ∃ a b c : E, a ∈ S2 ∧ b ∈ S2 ∧ c ∈ S2 ∧
        inner ℝ a b = 0 ∧ inner ℝ a c = 0 ∧ inner ℝ b c = 0 ∧
        a ∈ Y i ∧ b ∈ Y i ∧ c ∈ Y i := by
    intro Z₁ Z₂' Z₃' e₂' hZ1eq hZ23swap hZ1 hR1eq he2'S2 hw1e2' he2'e3
      he2'0 hne2'1 he31 hw1Z2' he2'Z2' hw1Z3' hne2'Z3'
    rcases hZ23swap with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [h2] at hw1Z2' he2'Z2'
      rw [h3] at hw1Z3' hne2'Z3'
      obtain ⟨b0, b1, b2, b3⟩ := hmain_norm (Y 0) Z₁ Z₂ Z₃ hY0props hZ1 hZ2 hZ3
        (hR1eq ▸ hRdisj 0 1 (by decide)) hd02 hd03 (hR1eq ▸ hd12) (hR1eq ▸ hd13) hd23
        w₁ e₂' e₃ hw₁S2 he2'S2 he3S2 hw1e2' hw1e3 he2'e3
        he2'0 he3Y0 hne2'1 he31 hw1Z2' he2'Z2' hw1Z3' hne2'Z3'
      intro i; fin_cases i
      · exact b0
      · exact hback 1 Z₁ hZ1eq b1
      · exact hback 2 Z₂ hZ2eq b2
      · exact hback 3 Z₃ hZ3eq b3
    · rw [h2] at hw1Z2' he2'Z2'
      rw [h3] at hw1Z3' hne2'Z3'
      obtain ⟨b0, b1, b3, b2⟩ := hmain_norm (Y 0) Z₁ Z₃ Z₂ hY0props hZ1 hZ3 hZ2
        (hR1eq ▸ hRdisj 0 1 (by decide)) hd03 hd02 (hR1eq ▸ hd13) (hR1eq ▸ hd12) hd23.symm
        w₁ e₂' e₃ hw₁S2 he2'S2 he3S2 hw1e2' hw1e3 he2'e3
        he2'0 he3Y0 hne2'1 he31 hw1Z2' he2'Z2' hw1Z3' hne2'Z3'
      intro i; fin_cases i
      · exact b0
      · exact hback 1 Z₁ hZ1eq b1
      · exact hback 2 Z₂ hZ2eq b2
      · exact hback 3 Z₃ hZ3eq b3
  rcases he3Y1 with he3_1 | hne3_1
  · -- Subcase (a): e₃ ∈ Y 1, so u₁ ⊥ e₃ ⇒ u₁ = ±e₂
    have hu1e3 : inner ℝ u₁ e₃ = 0 := by
      have h1 := hYpos 0 u₁ hu₁0 e₃ he3Y0
      have h2 := hYpos 1 (-u₁) hnu₁1 e₃ he3_1
      rw [inner_neg_left] at h2; linarith
    have hu1_pm : u₁ = e₂ ∨ u₁ = -e₂ :=
      eq_or_neg_of_perp_two hw₁S2 he3S2 (hZ2.2.1 he2Z2) hw1e3 hw1e2
        (by rw [real_inner_comm]; exact he2e3) (hYsub 0 hu₁0)
        (by rw [real_inner_comm]; exact hu₁w₁) (by rw [real_inner_comm]; exact hu1e3)
    rcases hu1_pm with rfl | hu1neg
    · exact hconclude (Y 1) Z₂ Z₃ u₁ (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩) hY1props rfl
        (hYsub 0 hu₁0) hw1e2 he2e3 hu₁0 hnu₁1 he3_1 hw1Z2 he2Z2 hw1Z3 hne2Z3
    · refine hconclude (Y 1) Z₃ Z₂ u₁ (Or.inl rfl) (Or.inr ⟨rfl, rfl⟩) hY1props rfl
        (hYsub 0 hu₁0) (by rw [hu1neg, inner_neg_right, hw1e2, neg_zero])
        (by rw [hu1neg, inner_neg_left, he2e3, neg_zero])
        hu₁0 hnu₁1 he3_1 hw1Z3 (by rw [hu1neg]; exact hne2Z3) hw1Z2 (by rw [hu1neg, neg_neg]; exact he2Z2)
  · -- Subcase (b): -e₃ ∈ Y 1, so v₁ ⊥ e₃ ⇒ v₁ = ±e₂; flip Y 1 to -Y 1!
    have hv1e3 : inner ℝ v₁ e₃ = 0 := by
      have h1 := hYpos 0 v₁ hv₁0 e₃ he3Y0
      have h2 := hYpos 1 v₁ hv₁1 (-e₃) hne3_1
      rw [inner_neg_right] at h2; linarith
    have hv1_pm : v₁ = e₂ ∨ v₁ = -e₂ :=
      eq_or_neg_of_perp_two hw₁S2 he3S2 (hZ2.2.1 he2Z2) hw1e3 hw1e2
        (by rw [real_inner_comm]; exact he2e3) (hYsub 0 hv₁0)
        (by rw [real_inner_comm]; exact hv₁w₁) (by rw [real_inner_comm]; exact hv1e3)
    obtain ⟨hc', hs', hne', hp', hd', hrne', hrsub', hsd'⟩ :=
      hflip_props (Y 1) (hYc 1) (hYsub 1) (hYne 1) (hYpos 1) (hRne 1) (hRsubY 1) (hYsd 1)
    have hR1eq : dualOpen (Neg.neg '' Y 1) ∪ Neg.neg '' dualOpen (Neg.neg '' Y 1) =
        dualOpen (Y 1) ∪ Neg.neg '' dualOpen (Y 1) := by
      rw [hd', Set.image_image]; simp only [neg_neg, Set.image_id']; exact Set.union_comm _ _
    have he3_neg1 : e₃ ∈ Neg.neg '' Y 1 := ⟨-e₃, hne3_1, neg_neg e₃⟩
    have hnv1_neg1 : -v₁ ∈ Neg.neg '' Y 1 := ⟨v₁, hv₁1, rfl⟩
    rcases hv1_pm with rfl | hv1neg
    · exact hconclude (Neg.neg '' Y 1) Z₂ Z₃ v₁ (Or.inr rfl) (Or.inl ⟨rfl, rfl⟩)
        ⟨hc', hs', hne', hp', hrne', hrsub', hsd'⟩ hR1eq
        (hYsub 0 hv₁0) hw1e2 he2e3 hv₁0 hnv1_neg1 he3_neg1 hw1Z2 he2Z2 hw1Z3 hne2Z3
    · refine hconclude (Neg.neg '' Y 1) Z₃ Z₂ v₁ (Or.inr rfl) (Or.inr ⟨rfl, rfl⟩)
        ⟨hc', hs', hne', hp', hrne', hrsub', hsd'⟩ hR1eq
        (hYsub 0 hv₁0) (by rw [hv1neg, inner_neg_right, hw1e2, neg_zero])
        (by rw [hv1neg, inner_neg_left, he2e3, neg_zero])
        hv₁0 hnv1_neg1 he3_neg1 hw1Z3 (by rw [hv1neg]; exact hne2Z3) hw1Z2
        (by rw [hv1neg, neg_neg]; exact he2Z2)

/-! ### Section 7: Assembly of Main Proof -/

private theorem main_proof (S : Fin 4 → Set (Projectivization ℝ E))
    (hdisj : Pairwise fun i j => Disjoint (S i) (S j))
    (huniv : (⋃ i, S i) = Set.univ)
    (hweak : ∀ i, IsWeaklyOctahedral (S i)) :
    ∀ i, IsOctahedral (S i) := by
  let A : Fin 4 → Set E := fun i => liftSet (S i)
  let K : Fin 4 → Set E := fun i => closure (A i)
  have hAsub : ∀ i, A i ⊆ S2 := fun i => liftSet_subset_S2 (S i)
  have hAsymm : ∀ i, ∀ v ∈ A i, -v ∈ A i := fun i _ hv => liftSet_neg hv
  have hAt : ∀ i, IsTripleNonneg (A i) := fun i _ hu _ hv _ hw =>
    triple_nonneg_of_weakly (hweak i) hu hv hw
  have hKc : ∀ i, IsClosed (K i) := fun _ => isClosed_closure
  have hKsub : ∀ i, K i ⊆ S2 := fun i => closure_subset_S2 (hAsub i)
  have hKsymm : ∀ i, ∀ v ∈ K i, -v ∈ K i := fun i _ hv => closure_symm (hAsymm i) hv
  have hKt : ∀ i, IsTripleNonneg (K i) := fun i => closure_isTripleNonneg (hAt i)
  have hAcov : ∀ v ∈ S2, ∃ i, v ∈ A i := by
    intro v hv
    have hmem : Projectivization.mk ℝ v (ne_zero_of_mem_S2 hv) ∈ (⋃ i, S i) := by
      rw [huniv]; trivial
    rw [Set.mem_iUnion] at hmem
    obtain ⟨i, hi⟩ := hmem
    exact ⟨i, hv, hi⟩
  have hKcov : ∀ v ∈ S2, ∃ i, v ∈ K i := by
    intro v hv
    obtain ⟨i, hi⟩ := hAcov v hv
    exact ⟨i, subset_closure hi⟩
  -- Step 1: No K i can have an unbalanced 4-cycle!
  have hno4 : ∀ i, ¬ UnbalancedFourCycle (K i) := by
    intro i₀ hunb₀
    -- Collect planes for every j having an unbalanced 4-cycle
    have hex_planes : ∀ j : Fin 4, ∃ F : Finset E, (∀ u ∈ F, u ∈ S2) ∧
        (UnbalancedFourCycle (K j) → ∀ w ∈ K j, ∃ u ∈ F, inner ℝ w u = 0) := by
      intro j
      by_cases h : UnbalancedFourCycle (K j)
      · obtain ⟨u₁, h1, u₂, h2, u₃, h3, u₄, h4, hcov'⟩ :=
          subset_four_planes_of_unbalanced (hKsub j) (hKsymm j) (hKt j) h
        refine ⟨{u₁, u₂, u₃, u₄}, ?_, fun _ w hw => ?_⟩
        · intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl <;> assumption
        · rcases hcov' w hw with h' | h' | h' | h'
          · exact ⟨u₁, by simp, h'⟩
          · exact ⟨u₂, by simp, h'⟩
          · exact ⟨u₃, by simp, h'⟩
          · exact ⟨u₄, by simp, h'⟩
      · exact ⟨∅, fun _ h' => (Finset.notMem_empty _ h').elim, fun h' => absurd h' h⟩
    choose F hFS2 hFcov using hex_planes
    let Fall : Finset E := Finset.univ.biUnion F
    have hFallS2 : ∀ u ∈ Fall, u ∈ S2 := by
      intro u hu
      rw [Finset.mem_biUnion] at hu
      obtain ⟨j, _, hj⟩ := hu
      exact hFS2 j u hj
    -- For every j with ¬ UnbalancedFourCycle (K j), lift K j!
    -- Even simpler: build a lift Y j for each j ≠ i₀ (taking Y j = ∅ if UnbalancedFourCycle (K j))
    have hgood_cov : ∀ v ∈ S2, ∃ j : Fin 4, j ≠ i₀ ∧ ¬ UnbalancedFourCycle (K j) ∧ v ∈ K j := by
      intro v hv
      -- Every neighborhood of v in S2 contains a point y not perpendicular to any u ∈ Fall,
      -- which cannot lie in any K j with UnbalancedFourCycle (K j)!
      let U : Set E := ⋃ (j : Fin 4) (_ : j ≠ i₀ ∧ ¬ UnbalancedFourCycle (K j)), K j
      have hUc : IsClosed U :=
        isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => hKc j
      suffices hvU : v ∈ U by
        rw [Set.mem_iUnion] at hvU
        obtain ⟨j, hj⟩ := hvU
        rw [Set.mem_iUnion] at hj
        obtain ⟨⟨hji, hno⟩, hmem⟩ := hj
        exact ⟨j, hji, hno, hmem⟩
      rw [← hUc.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨y, hyS2, hydist, hynp⟩ := exists_not_perp_finset_near Fall hFallS2 v hv hε
      obtain ⟨j, hj⟩ := hKcov y hyS2
      have hnotunb : ¬ UnbalancedFourCycle (K j) := by
        intro hunbj
        obtain ⟨u, huFj, hyu⟩ := hFcov j hunbj y hj
        exact hynp u (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, huFj⟩) hyu
      have hji : j ≠ i₀ := fun heq => hnotunb (heq ▸ hunb₀)
      refine ⟨y, ?_, by rwa [dist_comm, dist_eq_norm]⟩
      rw [Set.mem_iUnion]; refine ⟨j, ?_⟩
      rw [Set.mem_iUnion]; exact ⟨⟨hji, hnotunb⟩, hj⟩
    -- Pick the three indices other than i₀
    have h3 : ∃ j₀ j₁ j₂ : Fin 4, j₀ ≠ i₀ ∧ j₁ ≠ i₀ ∧ j₂ ≠ i₀ ∧
        ∀ j : Fin 4, j ≠ i₀ → j = j₀ ∨ j = j₁ ∨ j = j₂ := by
      fin_cases i₀
      · exact ⟨1, 2, 3, by decide, by decide, by decide, fun j hj => by fin_cases j <;> simp_all⟩
      · exact ⟨0, 2, 3, by decide, by decide, by decide, fun j hj => by fin_cases j <;> simp_all⟩
      · exact ⟨0, 1, 3, by decide, by decide, by decide, fun j hj => by fin_cases j <;> simp_all⟩
      · exact ⟨0, 1, 2, by decide, by decide, by decide, fun j hj => by fin_cases j <;> simp_all⟩
    obtain ⟨j₀, j₁, j₂, hj0, hj1, hj2, hall3⟩ := h3
    have hlift_or_empty : ∀ j : Fin 4, ∃ Y : Set E, IsClosed Y ∧ Y ⊆ S2 ∧
        (∀ u ∈ Y, ∀ v ∈ Y, 0 ≤ inner ℝ u v) ∧
        (¬ UnbalancedFourCycle (K j) → ∀ v ∈ K j, v ∈ Y ∨ -v ∈ Y) := by
      intro j
      by_cases h : UnbalancedFourCycle (K j)
      · exact ⟨∅, isClosed_empty, Set.empty_subset _, fun _ hu => hu.elim, fun h' => absurd h h'⟩
      · obtain ⟨Y, hYK, hYc, hYcov, hYpos⟩ :=
          hasPosLift_of_not_unbalanced (hKc j) (hKsub j) (hKsymm j) (hKt j) h
        exact ⟨Y, hYc, hYK.trans (hKsub j), hYpos, fun _ => hYcov⟩
    obtain ⟨Y₀, hY0c, hY0sub, hY0pos, hY0cov⟩ := hlift_or_empty j₀
    obtain ⟨Y₁, hY1c, hY1sub, hY1pos, hY1cov⟩ := hlift_or_empty j₁
    obtain ⟨Y₂, hY2c, hY2sub, hY2pos, hY2cov⟩ := hlift_or_empty j₂
    apply no_three_cover hY0c hY1c hY2c hY0sub hY1sub hY2sub hY0pos hY1pos hY2pos
    intro v hv
    obtain ⟨j, hji, hnoj, hvKj⟩ := hgood_cov v hv
    rcases hall3 j hji with hj | hj | hj
    · rw [hj] at hnoj hvKj; exact Or.inl (hY0cov hnoj v hvKj)
    · rw [hj] at hnoj hvKj; exact Or.inr (Or.inl (hY1cov hnoj v hvKj))
    · rw [hj] at hnoj hvKj; exact Or.inr (Or.inr (hY2cov hnoj v hvKj))
  -- Step 2: Lift all four K i!
  choose Y hYK hYc hYcov hYpos using fun i =>
    hasPosLift_of_not_unbalanced (hKc i) (hKsub i) (hKsymm i) (hKt i) (hno4 i)
  have hYsub : ∀ i, Y i ⊆ S2 := fun i => (hYK i).trans (hKsub i)
  have hKeq : ∀ i, K i = Y i ∪ Neg.neg '' Y i := by
    intro i; ext v; constructor
    · intro hv
      rcases hYcov i v hv with h | h
      · exact Or.inl h
      · exact Or.inr ⟨-v, h, neg_neg v⟩
    · rintro (h | ⟨y, hy, rfl⟩)
      · exact hYK i h
      · exact hKsymm i y (hYK i hy)
  -- Step 3: Show each D_i := S2 \ ⋃_{j ≠ i} K j is nonempty (by no_three_cover), hence Y i and dualOpen (Y i) are nonempty!
  have hDne : ∀ i : Fin 4, ∃ x ∈ S2, ∀ j : Fin 4, j ≠ i → x ∉ K j := by
    intro i
    by_contra hall
    push_neg at hall
    have h3 : ∃ j₀ j₁ j₂ : Fin 4, j₀ ≠ i ∧ j₁ ≠ i ∧ j₂ ≠ i ∧
        ∀ j : Fin 4, j ≠ i → j = j₀ ∨ j = j₁ ∨ j = j₂ := by
      fin_cases i
      · exact ⟨1, 2, 3, by decide, by decide, by decide, fun j hj => by fin_cases j <;> simp_all⟩
      · exact ⟨0, 2, 3, by decide, by decide, by decide, fun j hj => by fin_cases j <;> simp_all⟩
      · exact ⟨0, 1, 3, by decide, by decide, by decide, fun j hj => by fin_cases j <;> simp_all⟩
      · exact ⟨0, 1, 2, by decide, by decide, by decide, fun j hj => by fin_cases j <;> simp_all⟩
    obtain ⟨j₀, j₁, j₂, hj0, hj1, hj2, hall3⟩ := h3
    apply no_three_cover (hYc j₀) (hYc j₁) (hYc j₂) (hYsub j₀) (hYsub j₁) (hYsub j₂)
      (hYpos j₀) (hYpos j₁) (hYpos j₂)
    intro v hv
    obtain ⟨j, hji, hvKj⟩ := hall v hv
    rcases hall3 j hji with hj | hj | hj
    · rw [hj] at hvKj; exact Or.inl (hYcov j₀ v hvKj)
    · rw [hj] at hvKj; exact Or.inr (Or.inl (hYcov j₁ v hvKj))
    · rw [hj] at hvKj; exact Or.inr (Or.inr (hYcov j₂ v hvKj))
  have hYne_and_Rne : ∀ i : Fin 4, (Y i).Nonempty ∧ (dualOpen (Y i)).Nonempty := by
    intro i
    obtain ⟨x₀, hx₀S2, hx₀not⟩ := hDne i
    have hx₀Ki : x₀ ∈ K i := by
      obtain ⟨m, hm⟩ := hKcov x₀ hx₀S2
      by_cases hmi : m = i
      · exact hmi ▸ hm
      · exact absurd hm (hx₀not m hmi)
    -- Pick x = ±x₀ in Y i, still outside ⋃_{j ≠ i} K j
    have hex_x : ∃ x ∈ Y i, ∀ j : Fin 4, j ≠ i → x ∉ K j := by
      rcases hYcov i x₀ hx₀Ki with h | h
      · exact ⟨x₀, h, hx₀not⟩
      · exact ⟨-x₀, h, fun j hji hmem => hx₀not j hji (by simpa using hKsymm j (-x₀) hmem)⟩
    obtain ⟨x, hxYi, hxnot⟩ := hex_x
    refine ⟨⟨x, hxYi⟩, ⟨x, hYsub i hxYi, fun w hw => ?_⟩⟩
    have hge := hYpos i x hxYi w hw
    rcases lt_or_eq_of_le hge with hlt | heq
    · exact hlt
    · exfalso
      -- x is in the open set S2 \ ⋃_{j ≠ i} K j
      let Uother : Set E := ⋃ (j : Fin 4) (_ : j ≠ i), K j
      have hUoc : IsClosed Uother :=
        isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => hKc j
      have hxnotU : x ∉ Uother := by
        rw [Set.mem_iUnion]; push_neg; intro j
        rw [Set.mem_iUnion]; push_neg; intro hji; exact hxnot j hji
      have hopen : IsOpen Uotherᶜ := hUoc.isOpen_compl
      rw [Metric.isOpen_iff] at hopen
      obtain ⟨δ, hδ, hball⟩ := hopen x hxnotU
      let ε := min (1 / 2) (δ / 4)
      have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
      let z := x - ε • w
      have hzn2 : ‖z‖ ^ 2 = 1 + ε ^ 2 := by
        rw [norm_sub_sq_real, hYsub i hxYi, norm_smul, Real.norm_eq_abs, abs_of_pos hε0,
          hYsub i hw, mul_one, inner_smul_right, ← heq]
        ring
      have hzn_ge : 1 ≤ ‖z‖ := by nlinarith [norm_nonneg z, sq_nonneg ε]
      have hzn_pos : 0 < ‖z‖ := by linarith
      let x' := ‖z‖⁻¹ • z
      have hx'S2 : x' ∈ S2 := by
        change ‖‖z‖⁻¹ • z‖ = 1
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hzn_pos.ne']
      have hwx0 : inner ℝ w x = 0 := by rw [real_inner_comm]; exact heq.symm
      have hdist : dist x' x < δ := by
        rw [dist_eq_norm]
        have hsq : ‖x' - x‖ ^ 2 ≤ 2 * ε ^ 2 := by
          have hx'n : ‖x'‖ = 1 := hx'S2
          have hxn : ‖x‖ = 1 := hYsub i hxYi
          rw [norm_sub_sq_real, hx'n, hxn]
          have hdot : inner ℝ x' x = ‖z‖⁻¹ := by
            simp only [x', z, inner_smul_left, inner_sub_left, RCLike.conj_to_real,
              inner_self_of_mem_S2 (hYsub i hxYi), hwx0, mul_zero,
              sub_zero, mul_one]
          rw [hdot]
          have hε1 : ε ≤ 1 / 2 := min_le_left _ _
          have hmul : (1 - ε ^ 2) * ‖z‖ ≤ 1 := by
            have hsq' : ((1 - ε ^ 2) * ‖z‖) ^ 2 ≤ 1 := by
              rw [mul_pow, hzn2]
              have h1 : (1 - ε ^ 2) ^ 2 * (1 + ε ^ 2) = 1 - ε ^ 2 * (1 + ε ^ 2 * (1 - ε ^ 2)) := by ring
              have h2 : 0 ≤ 1 - ε ^ 2 := by nlinarith [hε1]
              have h3 : 0 ≤ ε ^ 2 * (1 + ε ^ 2 * (1 - ε ^ 2)) := by positivity
              linarith
            nlinarith [norm_nonneg z]
          have hinv : 1 - ε ^ 2 ≤ ‖z‖⁻¹ := by
            have := (le_div_iff₀ hzn_pos).mpr hmul
            rwa [one_div] at this
          nlinarith
        have hlt2 : ‖x' - x‖ ^ 2 < δ ^ 2 := by
          have : ε ≤ δ / 4 := min_le_right _ _
          nlinarith
        nlinarith [norm_nonneg (x' - x)]
      have hx'notU : x' ∉ Uother := hball hdist
      have hx'Ki : x' ∈ K i := by
        obtain ⟨m, hm⟩ := hKcov x' hx'S2
        by_cases hmi : m = i
        · exact hmi ▸ hm
        · exfalso; apply hx'notU
          rw [Set.mem_iUnion]; refine ⟨m, ?_⟩
          rw [Set.mem_iUnion]; exact ⟨hmi, hm⟩
      have hx'Yi : x' ∈ Y i := by
        rcases hYcov i x' hx'Ki with h | h
        · exact h
        · exfalso
          have hdot := hYpos i (-x') h x hxYi
          have hcalc : inner ℝ (-x') x = -‖z‖⁻¹ := by
            simp only [inner_neg_left, x', z, inner_smul_left, inner_sub_left, RCLike.conj_to_real,
              inner_self_of_mem_S2 (hYsub i hxYi), hwx0, mul_zero,
              sub_zero, mul_one]
          rw [hcalc] at hdot
          linarith [inv_pos.mpr hzn_pos]
      have hx'w := hYpos i x' hx'Yi w hw
      have hcalc : inner ℝ x' w = -(‖z‖⁻¹ * ε) := by
        simp only [x', z, inner_smul_left, inner_sub_left, RCLike.conj_to_real,
          ← heq, inner_self_of_mem_S2 (hYsub i hw)]
        ring
      rw [hcalc] at hx'w
      linarith [mul_pos (inv_pos.mpr hzn_pos) hε0]
  have hYne : ∀ i, (Y i).Nonempty := fun i => (hYne_and_Rne i).1
  have hRne : ∀ i, (dualOpen (Y i)).Nonempty := fun i => (hYne_and_Rne i).2
  -- Step 4: Disjointness of open duals (Theorem B) and self-duality
  have hRdisj : ∀ i j : Fin 4, i ≠ j →
      Disjoint (dualOpen (Y i) ∪ Neg.neg '' dualOpen (Y i))
        (dualOpen (Y j) ∪ Neg.neg '' dualOpen (Y j)) := fun i j hij =>
    dualOpen_disjoint_pair hYc hYsub hYne hYpos hKeq hKt hKcov hij
  have hsd_all := self_dual_of_disjoint hYc hYsub hYne hYpos hKeq hKcov hRne hRdisj
  -- Step 5: Obtain orthonormal basis in each Y i, hence each S i is octahedral!
  have hbases := four_self_dual_octahedral hYc hYsub hYne hYpos hRne
    (fun i => (hsd_all i).2) (fun i => (hsd_all i).1) hRdisj
  intro i
  obtain ⟨e₀, e₁, e₂, h0, h1, h2, h01, h02, h12, he0, he1, he2⟩ := hbases i
  exact octahedral_of_basis_in_lift (fun v hv => hYcov i v (subset_closure hv))
    (hYpos i) h0 h1 h2 h01 h02 h12 he0 he1 he2

end OPGPartitionProjectivePlane

theorem OMA.solution : type_of% @OMA.S_opg_partitioning_the_projective_plane.main :=
  OPGPartitionProjectivePlane.main_proof
