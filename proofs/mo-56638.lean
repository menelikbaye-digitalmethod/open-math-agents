import OMAStatements.S_mo_56638

/-!
Construction of an incomplete complex inner product space (bivariate polynomials with a
perturbed rapidly growing moment inner product) and two commuting positive-form coordinate
shift operators whose product has a negative quadratic form at the constant polynomial.
-/

namespace MO56638Proof

open scoped InnerProductSpace ComplexConjugate

abbrev V := (ℕ × ℕ) →₀ ℂ

def sBase (m n : ℕ) : ℝ := (10 : ℝ) ^ (m ^ 2 + n ^ 2)

def s (m n : ℕ) : ℝ := sBase m n - if m = 1 ∧ n = 1 then 200 else 0

def ip (f g : V) : ℂ :=
  f.sum fun p fp => g.sum fun q gq =>
    (s (p.1 + q.1) (p.2 + q.2) : ℂ) * starRingEnd ℂ fp * gq

def shiftA (p : ℕ × ℕ) : ℕ × ℕ := (p.1 + 1, p.2)

def shiftB (p : ℕ × ℕ) : ℕ × ℕ := (p.1, p.2 + 1)

noncomputable def opA : V →ₗ[ℂ] V := Finsupp.lmapDomain ℂ ℂ shiftA

noncomputable def opB : V →ₗ[ℂ] V := Finsupp.lmapDomain ℂ ℂ shiftB

lemma opA_opB_comm (v : V) : opA (opB v) = opB (opA v) := by
  change Finsupp.mapDomain shiftA (Finsupp.mapDomain shiftB v) =
    Finsupp.mapDomain shiftB (Finsupp.mapDomain shiftA v)
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp,
    show shiftA ∘ shiftB = shiftB ∘ shiftA by funext p; simp [shiftA, shiftB]]

lemma ip_conj_symm (f g : V) : starRingEnd ℂ (ip g f) = ip f g := by
  unfold ip
  simp only [Finsupp.sum, map_sum, map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply,
    RingHom.id_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [add_comm q.1 p.1, add_comm q.2 p.2]
  ring

lemma ip_add_left (f₁ f₂ g : V) : ip (f₁ + f₂) g = ip f₁ g + ip f₂ g := by
  unfold ip
  rw [Finsupp.sum_add_index']
  · intro p
    simp
  · intro p c₁ c₂
    simp only [map_add, mul_add, add_mul, Finsupp.sum, Finset.sum_add_distrib]

lemma ip_smul_left (f g : V) (c : ℂ) : ip (c • f) g = starRingEnd ℂ c * ip f g := by
  unfold ip
  rw [Finsupp.sum_smul_index']
  · simp only [Finsupp.sum, smul_eq_mul, map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  · intro p
    simp

lemma ip_eq_sum (f g : V) (S : Finset (ℕ × ℕ)) (hf : f.support ⊆ S) (hg : g.support ⊆ S) :
    ip f g = ∑ p ∈ S, ∑ q ∈ S,
      (s (p.1 + q.1) (p.2 + q.2) : ℂ) * starRingEnd ℂ (f p) * g q := by
  unfold ip Finsupp.sum
  rw [Finset.sum_subset hf]
  · refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only
    rw [Finset.sum_subset hg]
    intro q _ hq
    simp [Finsupp.notMem_support_iff.mp hq]
  · intro p _ hp
    simp [Finsupp.notMem_support_iff.mp hp]

lemma ip_opA_self (f : V) (S : Finset (ℕ × ℕ)) (hf : f.support ⊆ S) :
    ip (opA f) f = ∑ p ∈ S, ∑ q ∈ S,
      (s (p.1 + q.1 + 1) (p.2 + q.2) : ℂ) * starRingEnd ℂ (f p) * f q := by
  unfold ip opA
  change Finsupp.sum (Finsupp.mapDomain shiftA f) _ = _
  rw [Finsupp.sum_mapDomain_index]
  · unfold Finsupp.sum
    rw [Finset.sum_subset hf]
    · refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only
      rw [Finset.sum_subset hf]
      · refine Finset.sum_congr rfl fun q _ => ?_
        simp only [shiftA]
        ring_nf
      · intro q _ hq
        simp [Finsupp.notMem_support_iff.mp hq]
    · intro p _ hp
      simp [Finsupp.notMem_support_iff.mp hp]
  · intro p
    simp
  · intro p c₁ c₂
    simp only [map_add, mul_add, add_mul, Finsupp.sum, Finset.sum_add_distrib]

lemma ip_opB_self (f : V) (S : Finset (ℕ × ℕ)) (hf : f.support ⊆ S) :
    ip (opB f) f = ∑ p ∈ S, ∑ q ∈ S,
      (s (p.1 + q.1) (p.2 + q.2 + 1) : ℂ) * starRingEnd ℂ (f p) * f q := by
  unfold ip opB
  change Finsupp.sum (Finsupp.mapDomain shiftB f) _ = _
  rw [Finsupp.sum_mapDomain_index]
  · unfold Finsupp.sum
    rw [Finset.sum_subset hf]
    · refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only
      rw [Finset.sum_subset hf]
      · refine Finset.sum_congr rfl fun q _ => ?_
        simp only [shiftB]
        ring_nf
      · intro q _ hq
        simp [Finsupp.notMem_support_iff.mp hq]
    · intro p _ hp
      simp [Finsupp.notMem_support_iff.mp hp]
  · intro p
    simp
  · intro p c₁ c₂
    simp only [map_add, mul_add, add_mul, Finsupp.sum, Finset.sum_add_distrib]

def Q (a b : ℕ) (S : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℂ) : ℂ :=
  ∑ p ∈ S, ∑ q ∈ S,
    (sBase (p.1 + q.1 + a) (p.2 + q.2 + b) : ℂ) * starRingEnd ℂ (f p) * f q

lemma Q_im (a b : ℕ) (S : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℂ) : (Q a b S f).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  unfold Q
  simp only [map_sum, map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [add_comm q.1 p.1, add_comm q.2 p.2]
  ring

lemma geom_inv_ten_le (K : ℕ) :
    ∑ d ∈ Finset.Icc 1 K, ((10 : ℝ) ^ d)⁻¹ ≤ 1 / 9 := by
  suffices h : ∑ d ∈ Finset.Icc 1 K, ((10 : ℝ) ^ d)⁻¹ = (1 - ((10 : ℝ) ^ K)⁻¹) / 9 by
    rw [h]
    have hpos : (0 : ℝ) ≤ ((10 : ℝ) ^ K)⁻¹ := by positivity
    linarith
  induction K with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), ih]
    field_simp
    ring

lemma sum_decay_1d (m M : ℕ) :
    ∑ k ∈ Finset.range (M + 1), ((10 : ℝ) ^ (((m : ℤ) - (k : ℤ)).natAbs ^ 2))⁻¹ ≤ 11 / 9 := by
  let S := Finset.range (M + 1)
  have hsplit1 :
      ∑ k ∈ S, ((10 : ℝ) ^ (((m : ℤ) - (k : ℤ)).natAbs ^ 2))⁻¹ =
        (∑ k ∈ S.filter (fun k => k = m), ((10 : ℝ) ^ (((m : ℤ) - (k : ℤ)).natAbs ^ 2))⁻¹) +
        (∑ k ∈ S.filter (fun k => k ≠ m), ((10 : ℝ) ^ (((m : ℤ) - (k : ℤ)).natAbs ^ 2))⁻¹) :=
    (Finset.sum_filter_add_sum_filter_not S (fun k => k = m) _).symm
  have hsplit2 :
      ∑ k ∈ S.filter (fun k => k ≠ m), ((10 : ℝ) ^ (((m : ℤ) - (k : ℤ)).natAbs ^ 2))⁻¹ =
        (∑ k ∈ (S.filter (fun k => k ≠ m)).filter (fun k => k < m),
          ((10 : ℝ) ^ (((m : ℤ) - (k : ℤ)).natAbs ^ 2))⁻¹) +
        (∑ k ∈ (S.filter (fun k => k ≠ m)).filter (fun k => ¬ k < m),
          ((10 : ℝ) ^ (((m : ℤ) - (k : ℤ)).natAbs ^ 2))⁻¹) :=
    (Finset.sum_filter_add_sum_filter_not _ (fun k => k < m) _).symm
  have hEq :
      ∑ k ∈ S.filter (fun k => k = m), ((10 : ℝ) ^ (((m : ℤ) - (k : ℤ)).natAbs ^ 2))⁻¹ ≤ 1 := by
    by_cases hm : m ∈ S
    · have hflt : S.filter (fun k => k = m) = {m} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hm, h⟩⟩
      rw [hflt]
      simp
    · have hflt : S.filter (fun k => k = m) = ∅ := by
        ext k
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hk, rfl⟩
        exact hm hk
      rw [hflt]
      simp
  have hLt :
      ∑ k ∈ (S.filter (fun k => k ≠ m)).filter (fun k => k < m),
        ((10 : ℝ) ^ (((m : ℤ) - (k : ℤ)).natAbs ^ 2))⁻¹ ≤ 1 / 9 := by
    let A := (S.filter (fun k => k ≠ m)).filter (fun k => k < m)
    have hle :
        ∑ k ∈ A, ((10 : ℝ) ^ (((m : ℤ) - (k : ℤ)).natAbs ^ 2))⁻¹ ≤
        ∑ k ∈ A, ((10 : ℝ) ^ (m - k))⁻¹ := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hkm : k < m := (Finset.mem_filter.mp hk).2
      have hnat : ((m : ℤ) - (k : ℤ)).natAbs = m - k := by omega
      rw [hnat]
      have hpow : m - k ≤ (m - k) ^ 2 := by nlinarith
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hpow)
    have himgEq :
        ∑ k ∈ A, ((10 : ℝ) ^ (m - k))⁻¹ =
        ∑ d ∈ A.image (fun k => m - k), ((10 : ℝ) ^ d)⁻¹ := by
      symm
      refine Finset.sum_image fun k₁ hk₁ k₂ hk₂ h => ?_
      have h1 : k₁ < m := (Finset.mem_filter.mp hk₁).2
      have h2 : k₂ < m := (Finset.mem_filter.mp hk₂).2
      omega
    have hsub : A.image (fun k => m - k) ⊆ Finset.Icc 1 m := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨k, hk, rfl⟩
      have hkm : k < m := (Finset.mem_filter.mp hk).2
      simp only [Finset.mem_Icc]
      omega
    have himg : ∑ d ∈ A.image (fun k => m - k), ((10 : ℝ) ^ d)⁻¹ ≤
        ∑ d ∈ Finset.Icc 1 m, ((10 : ℝ) ^ d)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    exact hle.trans (himgEq ▸ himg.trans (geom_inv_ten_le m))
  have hGt :
      ∑ k ∈ (S.filter (fun k => k ≠ m)).filter (fun k => ¬ k < m),
        ((10 : ℝ) ^ (((m : ℤ) - (k : ℤ)).natAbs ^ 2))⁻¹ ≤ 1 / 9 := by
    let B := (S.filter (fun k => k ≠ m)).filter (fun k => ¬ k < m)
    have hle :
        ∑ k ∈ B, ((10 : ℝ) ^ (((m : ℤ) - (k : ℤ)).natAbs ^ 2))⁻¹ ≤
        ∑ k ∈ B, ((10 : ℝ) ^ (k - m))⁻¹ := by
      refine Finset.sum_le_sum fun k hk => ?_
      simp only [B, Finset.mem_filter] at hk
      have hmk : m < k := by omega
      have hnat : ((m : ℤ) - (k : ℤ)).natAbs = k - m := by omega
      rw [hnat]
      have hpow : k - m ≤ (k - m) ^ 2 := by nlinarith
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hpow)
    have himgEq :
        ∑ k ∈ B, ((10 : ℝ) ^ (k - m))⁻¹ =
        ∑ d ∈ B.image (fun k => k - m), ((10 : ℝ) ^ d)⁻¹ := by
      symm
      refine Finset.sum_image fun k₁ hk₁ k₂ hk₂ h => ?_
      simp only [B, Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
      omega
    have hsub : B.image (fun k => k - m) ⊆ Finset.Icc 1 M := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨k, hk, rfl⟩
      simp only [B, Finset.mem_filter, Finset.mem_range, S] at hk
      simp only [Finset.mem_Icc]
      omega
    have himg : ∑ d ∈ B.image (fun k => k - m), ((10 : ℝ) ^ d)⁻¹ ≤
        ∑ d ∈ Finset.Icc 1 M, ((10 : ℝ) ^ d)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    exact hle.trans (himgEq ▸ himg.trans (geom_inv_ten_le M))
  linarith

def distSq (p q : ℕ × ℕ) : ℕ :=
  ((p.1 : ℤ) - (q.1 : ℤ)).natAbs ^ 2 + ((p.2 : ℤ) - (q.2 : ℤ)).natAbs ^ 2

lemma distSq_comm (p q : ℕ × ℕ) : distSq p q = distSq q p := by
  unfold distSq
  have h1 : ((p.1 : ℤ) - (q.1 : ℤ)).natAbs = ((q.1 : ℤ) - (p.1 : ℤ)).natAbs := by
    rw [← Int.natAbs_neg ((p.1 : ℤ) - (q.1 : ℤ)), neg_sub]
  have h2 : ((p.2 : ℤ) - (q.2 : ℤ)).natAbs = ((q.2 : ℤ) - (p.2 : ℤ)).natAbs := by
    rw [← Int.natAbs_neg ((p.2 : ℤ) - (q.2 : ℤ)), neg_sub]
  rw [h1, h2]

lemma sum_decay_2d_erase (S : Finset (ℕ × ℕ)) {p : ℕ × ℕ} (hp : p ∈ S) :
    ∑ q ∈ S.erase p, ((10 : ℝ) ^ distSq p q)⁻¹ ≤ 1 / 2 := by
  let M : ℕ := S.sup (fun q => max q.1 q.2)
  have hsub : S ⊆ Finset.range (M + 1) ×ˢ Finset.range (M + 1) := by
    intro q hq
    have hle : max q.1 q.2 ≤ M := Finset.le_sup (f := fun r : ℕ × ℕ => max r.1 r.2) hq
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨by omega, by omega⟩
  have hS :
      ∑ q ∈ S, ((10 : ℝ) ^ distSq p q)⁻¹ ≤ 121 / 81 := by
    calc
      ∑ q ∈ S, ((10 : ℝ) ^ distSq p q)⁻¹
        ≤ ∑ q ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1), ((10 : ℝ) ^ distSq p q)⁻¹ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = (∑ k₁ ∈ Finset.range (M + 1), ((10 : ℝ) ^ (((p.1 : ℤ) - (k₁ : ℤ)).natAbs ^ 2))⁻¹) *
          (∑ k₂ ∈ Finset.range (M + 1), ((10 : ℝ) ^ (((p.2 : ℤ) - (k₂ : ℤ)).natAbs ^ 2))⁻¹) := by
          rw [Finset.sum_product, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
          unfold distSq
          rw [pow_add, mul_inv]
      _ ≤ (11 / 9) * (11 / 9) := by
          refine mul_le_mul (sum_decay_1d p.1 M) (sum_decay_1d p.2 M) ?_ (by norm_num)
          exact Finset.sum_nonneg fun _ _ => by positivity
      _ = 121 / 81 := by norm_num
  have hadd := Finset.add_sum_erase S (fun q => ((10 : ℝ) ^ distSq p q)⁻¹) hp
  have hpp : ((10 : ℝ) ^ distSq p p)⁻¹ = 1 := by
    unfold distSq
    simp
  linarith

lemma exp_id (a b : ℕ) (p q : ℕ × ℕ) :
    2 * ((p.1 + q.1 + a) ^ 2 + (p.2 + q.2 + b) ^ 2 + distSq p q) =
      (2 * p.1 + a) ^ 2 + (2 * q.1 + a) ^ 2 + (2 * p.2 + b) ^ 2 + (2 * q.2 + b) ^ 2 := by
  unfold distSq
  zify
  rw [sq_abs, sq_abs]
  ring

lemma off_diag_bound (a b : ℕ) (f : ℕ × ℕ → ℂ) (p q : ℕ × ℕ) :
    -(sBase (p.1 + q.1 + a) (p.2 + q.2 + b) * (starRingEnd ℂ (f p) * f q).re) ≤
      (1 / 2 : ℝ) * ((10 : ℝ) ^ distSq p q)⁻¹ *
        ((10 : ℝ) ^ ((2 * p.1 + a) ^ 2 + (2 * p.2 + b) ^ 2) * ‖f p‖ ^ 2 +
         (10 : ℝ) ^ ((2 * q.1 + a) ^ 2 + (2 * q.2 + b) ^ 2) * ‖f q‖ ^ 2) := by
  let Up := (10 : ℝ) ^ ((2 * p.1 + a) ^ 2 + (2 * p.2 + b) ^ 2) * ‖f p‖ ^ 2
  let Uq := (10 : ℝ) ^ ((2 * q.1 + a) ^ 2 + (2 * q.2 + b) ^ 2) * ‖f q‖ ^ 2
  let T := sBase (p.1 + q.1 + a) (p.2 + q.2 + b) * (‖f p‖ * ‖f q‖)
  have hre : -(starRingEnd ℂ (f p) * f q).re ≤ ‖f p‖ * ‖f q‖ := by
    have h1 : -(starRingEnd ℂ (f p) * f q).re ≤ ‖starRingEnd ℂ (f p) * f q‖ :=
      (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    simpa [norm_mul, Complex.norm_conj] using h1
  have hsBase_nonneg : 0 ≤ sBase (p.1 + q.1 + a) (p.2 + q.2 + b) := by
    unfold sBase
    positivity
  have h1 : -(sBase (p.1 + q.1 + a) (p.2 + q.2 + b) * (starRingEnd ℂ (f p) * f q).re) ≤ T := by
    dsimp [T]
    nlinarith [hsBase_nonneg]
  have hsq : ((10 : ℝ) ^ distSq p q * T) ^ 2 = Up * Uq := by
    dsimp [Up, Uq, T, sBase]
    have hexp := exp_id a b p q
    calc
      ((10 : ℝ) ^ distSq p q * ((10 : ℝ) ^ ((p.1 + q.1 + a) ^ 2 + (p.2 + q.2 + b) ^ 2) *
          (‖f p‖ * ‖f q‖))) ^ 2
        = ((10 : ℝ) ^ ((p.1 + q.1 + a) ^ 2 + (p.2 + q.2 + b) ^ 2 + distSq p q)) ^ 2 *
            (‖f p‖ ^ 2 * ‖f q‖ ^ 2) := by
          rw [pow_add]
          ring
      _ = (10 : ℝ) ^ (2 * ((p.1 + q.1 + a) ^ 2 + (p.2 + q.2 + b) ^ 2 + distSq p q)) *
            (‖f p‖ ^ 2 * ‖f q‖ ^ 2) := by
          rw [← pow_mul']
      _ = (10 : ℝ) ^ ((2 * p.1 + a) ^ 2 + (2 * q.1 + a) ^ 2 +
            (2 * p.2 + b) ^ 2 + (2 * q.2 + b) ^ 2) * (‖f p‖ ^ 2 * ‖f q‖ ^ 2) := by
          rw [hexp]
      _ = ((10 : ℝ) ^ ((2 * p.1 + a) ^ 2 + (2 * p.2 + b) ^ 2) * ‖f p‖ ^ 2) *
            ((10 : ℝ) ^ ((2 * q.1 + a) ^ 2 + (2 * q.2 + b) ^ 2) * ‖f q‖ ^ 2) := by
          have hadd :
              (2 * p.1 + a) ^ 2 + (2 * q.1 + a) ^ 2 + (2 * p.2 + b) ^ 2 + (2 * q.2 + b) ^ 2 =
                ((2 * p.1 + a) ^ 2 + (2 * p.2 + b) ^ 2) +
                ((2 * q.1 + a) ^ 2 + (2 * q.2 + b) ^ 2) := by ring
          rw [hadd, pow_add]
          ring
  have hsq_le : ((10 : ℝ) ^ distSq p q * T) ^ 2 ≤ ((Up + Uq) / 2) ^ 2 := by
    rw [hsq]
    nlinarith [sq_nonneg (Up - Uq)]
  have hprod : (10 : ℝ) ^ distSq p q * T ≤ (Up + Uq) / 2 := by
    have hnonneg1 : 0 ≤ (10 : ℝ) ^ distSq p q * T := by
      dsimp [T, sBase]
      positivity
    have hnonneg2 : 0 ≤ (Up + Uq) / 2 := by
      dsimp [Up, Uq]
      positivity
    nlinarith
  have hpos : (0 : ℝ) < (10 : ℝ) ^ distSq p q := by positivity
  have hT : T ≤ (1 / 2 : ℝ) * ((10 : ℝ) ^ distSq p q)⁻¹ * (Up + Uq) := by
    calc
      T = ((10 : ℝ) ^ distSq p q)⁻¹ * ((10 : ℝ) ^ distSq p q * T) := by
        field_simp
      _ ≤ ((10 : ℝ) ^ distSq p q)⁻¹ * ((Up + Uq) / 2) := by
        gcongr
      _ = (1 / 2 : ℝ) * ((10 : ℝ) ^ distSq p q)⁻¹ * (Up + Uq) := by ring
  exact h1.trans hT

lemma Q_re_ge (a b : ℕ) (S : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℂ) :
    (1 / 2 : ℝ) * ∑ p ∈ S, (10 : ℝ) ^ ((2 * p.1 + a) ^ 2 + (2 * p.2 + b) ^ 2) * ‖f p‖ ^ 2 ≤
      (Q a b S f).re := by
  let U : ℕ × ℕ → ℝ := fun p =>
    (10 : ℝ) ^ ((2 * p.1 + a) ^ 2 + (2 * p.2 + b) ^ 2) * ‖f p‖ ^ 2
  let term : ℕ × ℕ → ℕ × ℕ → ℝ := fun p q =>
    sBase (p.1 + q.1 + a) (p.2 + q.2 + b) * (starRingEnd ℂ (f p) * f q).re
  have hQre : (Q a b S f).re = ∑ p ∈ S, ∑ q ∈ S, term p q := by
    unfold Q
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, mul_assoc, term]
  have hdiag : ∀ p : ℕ × ℕ, term p p = U p := by
    intro p
    dsimp [term, U, sBase]
    have hmul : (starRingEnd ℂ (f p) * f p).re = ‖f p‖ ^ 2 := by
      have hc : starRingEnd ℂ (f p) * f p = (Complex.normSq (f p) : ℂ) := by
        rw [Complex.conj_mul', Complex.normSq_eq_norm_sq]
        simp
      rw [hc, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hmul]
    have hexp : (p.1 + p.1 + a) ^ 2 + (p.2 + p.2 + b) ^ 2 =
        (2 * p.1 + a) ^ 2 + (2 * p.2 + b) ^ 2 := by ring
    rw [hexp]
  have hsplit : (Q a b S f).re =
      (∑ p ∈ S, U p) + ∑ p ∈ S, ∑ q ∈ S.erase p, term p q := by
    rw [hQre, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← hdiag p, Finset.add_sum_erase S (term p) hp]
  have hoff : -(∑ p ∈ S, ∑ q ∈ S.erase p, term p q) ≤
      (1 / 2 : ℝ) * ∑ p ∈ S, U p := by
    calc
      -(∑ p ∈ S, ∑ q ∈ S.erase p, term p q)
        = ∑ p ∈ S, ∑ q ∈ S.erase p, -(term p q) := by
          simp only [← Finset.sum_neg_distrib]
      _ ≤ ∑ p ∈ S, ∑ q ∈ S.erase p,
          ((1 / 2 : ℝ) * ((10 : ℝ) ^ distSq p q)⁻¹ * (U p + U q)) := by
          refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
          exact off_diag_bound a b f p q
      _ = (1 / 2 : ℝ) * (∑ p ∈ S, ∑ q ∈ S.erase p, ((10 : ℝ) ^ distSq p q)⁻¹ * U p) +
          (1 / 2 : ℝ) * (∑ p ∈ S, ∑ q ∈ S.erase p, ((10 : ℝ) ^ distSq p q)⁻¹ * U q) := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      _ = ∑ p ∈ S, U p * (∑ q ∈ S.erase p, ((10 : ℝ) ^ distSq p q)⁻¹) := by
          have hswap :
              ∑ p ∈ S, ∑ q ∈ S.erase p, ((10 : ℝ) ^ distSq p q)⁻¹ * U q =
              ∑ p ∈ S, ∑ q ∈ S.erase p, ((10 : ℝ) ^ distSq p q)⁻¹ * U p := by
            have hfilter :
                ∀ g : ℕ × ℕ → ℕ × ℕ → ℝ,
                (∑ p ∈ S, ∑ q ∈ S.erase p, g p q) =
                  ∑ p ∈ S, ∑ q ∈ S, if q = p then 0 else g p q := by
              intro g
              refine Finset.sum_congr rfl fun p hp => ?_
              have h2 : ∑ q ∈ S.erase p, g p q =
                  ∑ q ∈ S.erase p, (if q = p then 0 else g p q) := by
                refine Finset.sum_congr rfl fun q hq => ?_
                have hne : q ≠ p := (Finset.mem_erase.mp hq).1
                simp [hne]
              rw [h2, ← Finset.add_sum_erase S (fun q => if q = p then 0 else g p q) hp]
              simp
            rw [hfilter, hfilter, Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
            by_cases hqp : q = p
            · subst hqp; simp
            · have hpq : p ≠ q := Ne.symm hqp
              simp [hqp, hpq, distSq_comm]
          rw [hswap]
          have hfactor :
              ∑ p ∈ S, ∑ q ∈ S.erase p, ((10 : ℝ) ^ distSq p q)⁻¹ * U p =
              ∑ p ∈ S, U p * (∑ q ∈ S.erase p, ((10 : ℝ) ^ distSq p q)⁻¹) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => mul_comm _ _
          rw [hfactor]
          ring
      _ ≤ ∑ p ∈ S, U p * (1 / 2 : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          refine mul_le_mul_of_nonneg_left (sum_decay_2d_erase S hp) ?_
          dsimp [U]
          positivity
      _ = (1 / 2 : ℝ) * ∑ p ∈ S, U p := by
          rw [← Finset.sum_mul]
          ring
  linarith

def baseSet : Finset (ℕ × ℕ) := {(0, 0), (0, 1), (1, 0), (1, 1)}

lemma ip_self_re_ge (f : V) :
    (1 / 4 : ℝ) * ∑ p ∈ f.support ∪ baseSet,
        (10 : ℝ) ^ ((2 * p.1) ^ 2 + (2 * p.2) ^ 2) * ‖f p‖ ^ 2 ≤
      (ip f f).re := by
  let S := f.support ∪ baseSet
  have hfS : f.support ⊆ S := Finset.subset_union_left
  have hbS : baseSet ⊆ S := Finset.subset_union_right
  have hip : ip f f = Q 0 0 S f -
      ∑ p ∈ S, ∑ q ∈ S,
        (if p.1 + q.1 = 1 ∧ p.2 + q.2 = 1 then (200 : ℂ) * starRingEnd ℂ (f p) * f q else 0) := by
    rw [ip_eq_sum f f S hfS hfS]
    unfold Q s
    simp only [add_zero]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> push_cast <;> ring
  have hpert :
      ∑ p ∈ S, ∑ q ∈ S,
        (if p.1 + q.1 = 1 ∧ p.2 + q.2 = 1 then (200 : ℂ) * starRingEnd ℂ (f p) * f q else 0) =
      200 * (starRingEnd ℂ (f (0, 0)) * f (1, 1) + starRingEnd ℂ (f (1, 1)) * f (0, 0) +
             starRingEnd ℂ (f (1, 0)) * f (0, 1) + starRingEnd ℂ (f (0, 1)) * f (1, 0)) := by
    have hsum1 : ∀ p ∈ S,
        (∑ q ∈ S, if p.1 + q.1 = 1 ∧ p.2 + q.2 = 1
          then (200 : ℂ) * starRingEnd ℂ (f p) * f q else 0) =
        if p = (0, 0) then 200 * starRingEnd ℂ (f (0, 0)) * f (1, 1)
        else if p = (1, 1) then 200 * starRingEnd ℂ (f (1, 1)) * f (0, 0)
        else if p = (1, 0) then 200 * starRingEnd ℂ (f (1, 0)) * f (0, 1)
        else if p = (0, 1) then 200 * starRingEnd ℂ (f (0, 1)) * f (1, 0)
        else 0 := by
      intro p _
      have h00 : (0, 0) ∈ S := hbS (by simp [baseSet])
      have h01 : (0, 1) ∈ S := hbS (by simp [baseSet])
      have h10 : (1, 0) ∈ S := hbS (by simp [baseSet])
      have h11 : (1, 1) ∈ S := hbS (by simp [baseSet])
      rcases p with ⟨p1, p2⟩
      rcases p1 with _ | _ | p1 <;> rcases p2 with _ | _ | p2
      · rw [Finset.sum_eq_single (1, 1)]
        · simp
        · intro q _ hq; split_ifs with h <;> [exfalso; rfl]; apply hq; ext <;> omega
        · intro h; exact (h h11).elim
      · rw [Finset.sum_eq_single (1, 0)]
        · simp
        · intro q _ hq; split_ifs with h <;> [exfalso; rfl]; apply hq; ext <;> omega
        · intro h; exact (h h10).elim
      · rw [Finset.sum_eq_zero]
        · simp
        · intro q _; split_ifs with h <;> [omega; rfl]
      · rw [Finset.sum_eq_single (0, 1)]
        · simp
        · intro q _ hq; split_ifs with h <;> [exfalso; rfl]; apply hq; ext <;> omega
        · intro h; exact (h h01).elim
      · rw [Finset.sum_eq_single (0, 0)]
        · simp
        · intro q _ hq; split_ifs with h <;> [exfalso; rfl]; apply hq; ext <;> omega
        · intro h; exact (h h00).elim
      · rw [Finset.sum_eq_zero]
        · simp
        · intro q _; split_ifs with h <;> [omega; rfl]
      · rw [Finset.sum_eq_zero]
        · simp
        · intro q _; split_ifs with h <;> [omega; rfl]
      · rw [Finset.sum_eq_zero]
        · simp
        · intro q _; split_ifs with h <;> [omega; rfl]
      · rw [Finset.sum_eq_zero]
        · simp
        · intro q _; split_ifs with h <;> [omega; rfl]
    rw [Finset.sum_congr rfl hsum1]
    rw [← Finset.sum_subset hbS]
    · simp only [baseSet]
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_singleton]
      simp only [Prod.mk.injEq, Nat.zero_ne_one, Nat.one_ne_zero, and_self, and_true, true_and,
        ↓reduceIte]
      ring
    · intro p _ hp
      simp only [baseSet, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      simp [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]
  have hre_ip : (ip f f).re = (Q 0 0 S f).re -
      200 * ((starRingEnd ℂ (f (0, 0)) * f (1, 1)).re +
             (starRingEnd ℂ (f (1, 1)) * f (0, 0)).re +
             (starRingEnd ℂ (f (1, 0)) * f (0, 1)).re +
             (starRingEnd ℂ (f (0, 1)) * f (1, 0)).re) := by
    rw [hip, hpert]
    simp
  have hQ := Q_re_ge 0 0 S f
  simp only [add_zero] at hQ
  let U : ℕ × ℕ → ℝ := fun p =>
    (10 : ℝ) ^ ((2 * p.1) ^ 2 + (2 * p.2) ^ 2) * ‖f p‖ ^ 2
  have hbase_le :
      U (0, 0) + U (0, 1) + U (1, 0) + U (1, 1) ≤ ∑ p ∈ S, U p := by
    have hsum_base :
        ∑ p ∈ baseSet, U p = U (0, 0) + U (0, 1) + U (1, 0) + U (1, 1) := by
      simp only [baseSet]
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_singleton]
      ring
    rw [← hsum_base]
    exact Finset.sum_le_sum_of_subset_of_nonneg hbS fun _ _ _ => by dsimp [U]; positivity
  have hc1 : (starRingEnd ℂ (f (0, 0)) * f (1, 1)).re ≤ ‖f (0, 0)‖ * ‖f (1, 1)‖ := by
    have h := (le_abs_self _).trans (Complex.abs_re_le_norm (starRingEnd ℂ (f (0, 0)) * f (1, 1)))
    simpa [norm_mul, Complex.norm_conj] using h
  have hc2 : (starRingEnd ℂ (f (1, 1)) * f (0, 0)).re ≤ ‖f (0, 0)‖ * ‖f (1, 1)‖ := by
    have h := (le_abs_self _).trans (Complex.abs_re_le_norm (starRingEnd ℂ (f (1, 1)) * f (0, 0)))
    simpa [norm_mul, Complex.norm_conj, mul_comm] using h
  have hc3 : (starRingEnd ℂ (f (1, 0)) * f (0, 1)).re ≤ ‖f (1, 0)‖ * ‖f (0, 1)‖ := by
    have h := (le_abs_self _).trans (Complex.abs_re_le_norm (starRingEnd ℂ (f (1, 0)) * f (0, 1)))
    simpa [norm_mul, Complex.norm_conj] using h
  have hc4 : (starRingEnd ℂ (f (0, 1)) * f (1, 0)).re ≤ ‖f (1, 0)‖ * ‖f (0, 1)‖ := by
    have h := (le_abs_self _).trans (Complex.abs_re_le_norm (starRingEnd ℂ (f (0, 1)) * f (1, 0)))
    simpa [norm_mul, Complex.norm_conj, mul_comm] using h
  have hU00 : U (0, 0) = ‖f (0, 0)‖ ^ 2 := by norm_num [U]
  have hU01 : U (0, 1) = 10 ^ 4 * ‖f (0, 1)‖ ^ 2 := by norm_num [U]
  have hU10 : U (1, 0) = 10 ^ 4 * ‖f (1, 0)‖ ^ 2 := by norm_num [U]
  have hU11 : U (1, 1) = 10 ^ 8 * ‖f (1, 1)‖ ^ 2 := by norm_num [U]
  have hquad1 : 0 ≤ (1 / 4 : ℝ) * (U (0, 0) + U (1, 1)) - 400 * (‖f (0, 0)‖ * ‖f (1, 1)‖) := by
    rw [hU00, hU11]
    nlinarith [sq_nonneg (‖f (0, 0)‖ - 800 * ‖f (1, 1)‖)]
  have hquad2 : 0 ≤ (1 / 4 : ℝ) * (U (1, 0) + U (0, 1)) - 400 * (‖f (1, 0)‖ * ‖f (0, 1)‖) := by
    rw [hU10, hU01]
    nlinarith [sq_nonneg (‖f (1, 0)‖ - ‖f (0, 1)‖)]
  linarith

lemma ip_re_nonneg (f : V) : 0 ≤ (ip f f).re := by
  have h := ip_self_re_ge f
  have hnonneg : 0 ≤ (1 / 4 : ℝ) * ∑ p ∈ f.support ∪ baseSet,
      (10 : ℝ) ^ ((2 * p.1) ^ 2 + (2 * p.2) ^ 2) * ‖f p‖ ^ 2 := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => by positivity)
  exact hnonneg.trans h

lemma ip_definite (f : V) (hf : ip f f = 0) : f = 0 := by
  have hre : (ip f f).re = 0 := by rw [hf]; simp
  have hle := ip_self_re_ge f
  rw [hre] at hle
  have hsum_le : ∑ p ∈ f.support ∪ baseSet,
      (10 : ℝ) ^ ((2 * p.1) ^ 2 + (2 * p.2) ^ 2) * ‖f p‖ ^ 2 ≤ 0 := by linarith
  have hsum_eq : ∑ p ∈ f.support ∪ baseSet,
      (10 : ℝ) ^ ((2 * p.1) ^ 2 + (2 * p.2) ^ 2) * ‖f p‖ ^ 2 = 0 :=
    le_antisymm hsum_le (Finset.sum_nonneg fun _ _ => by positivity)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)] at hsum_eq
  ext p
  by_cases hp : p ∈ f.support
  · have hpS : p ∈ f.support ∪ baseSet := Finset.mem_union_left _ hp
    have hterm := hsum_eq p hpS
    have hpow : (0 : ℝ) < (10 : ℝ) ^ ((2 * p.1) ^ 2 + (2 * p.2) ^ 2) := by positivity
    have hnorm : ‖f p‖ ^ 2 = 0 := (mul_eq_zero.mp hterm).resolve_left hpow.ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  · exact Finsupp.notMem_support_iff.mp hp

lemma ip_opA_nonneg (f : V) : ∃ r : ℝ, 0 ≤ r ∧ ip (opA f) f = (r : ℂ) := by
  let S := f.support ∪ baseSet
  have hfS : f.support ⊆ S := Finset.subset_union_left
  have hbS : baseSet ⊆ S := Finset.subset_union_right
  have hip : ip (opA f) f = Q 1 0 S f -
      ∑ p ∈ S, ∑ q ∈ S,
        (if p.1 + q.1 + 1 = 1 ∧ p.2 + q.2 = 1
          then (200 : ℂ) * starRingEnd ℂ (f p) * f q else 0) := by
    rw [ip_opA_self f S hfS]
    unfold Q s
    simp only [add_zero]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> push_cast <;> ring_nf
  have hpert :
      ∑ p ∈ S, ∑ q ∈ S,
        (if p.1 + q.1 + 1 = 1 ∧ p.2 + q.2 = 1
          then (200 : ℂ) * starRingEnd ℂ (f p) * f q else 0) =
      200 * (starRingEnd ℂ (f (0, 0)) * f (0, 1) + starRingEnd ℂ (f (0, 1)) * f (0, 0)) := by
    have hsum1 : ∀ p ∈ S,
        (∑ q ∈ S, if p.1 + q.1 + 1 = 1 ∧ p.2 + q.2 = 1
          then (200 : ℂ) * starRingEnd ℂ (f p) * f q else 0) =
        if p = (0, 0) then 200 * starRingEnd ℂ (f (0, 0)) * f (0, 1)
        else if p = (0, 1) then 200 * starRingEnd ℂ (f (0, 1)) * f (0, 0)
        else 0 := by
      intro p _
      have h00 : (0, 0) ∈ S := hbS (by simp [baseSet])
      have h01 : (0, 1) ∈ S := hbS (by simp [baseSet])
      rcases p with ⟨p1, p2⟩
      rcases p1 with _ | p1 <;> rcases p2 with _ | _ | p2
      · rw [Finset.sum_eq_single (0, 1)]
        · simp
        · intro q _ hq; split_ifs with h <;> [exfalso; rfl]; apply hq; ext <;> omega
        · intro h; exact (h h01).elim
      · rw [Finset.sum_eq_single (0, 0)]
        · simp
        · intro q _ hq; split_ifs with h <;> [exfalso; rfl]; apply hq; ext <;> omega
        · intro h; exact (h h00).elim
      · rw [Finset.sum_eq_zero]
        · simp
        · intro q _; split_ifs with h <;> [omega; rfl]
      · rw [Finset.sum_eq_zero]
        · simp
        · intro q _; split_ifs with h <;> [omega; rfl]
      · rw [Finset.sum_eq_zero]
        · simp
        · intro q _; split_ifs with h <;> [omega; rfl]
      · rw [Finset.sum_eq_zero]
        · simp
        · intro q _; split_ifs with h <;> [omega; rfl]
    rw [Finset.sum_congr rfl hsum1]
    rw [← Finset.sum_subset hbS]
    · simp only [baseSet]
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_singleton]
      simp only [Prod.mk.injEq, Nat.zero_ne_one, Nat.one_ne_zero, and_self, and_true, true_and,
        ↓reduceIte]
      ring
    · intro p _ hp
      simp only [baseSet, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      simp [hp.1, hp.2.1]
  have him : (ip (opA f) f).im = 0 := by
    rw [hip, hpert]
    have hQim := Q_im 1 0 S f
    have hconj : starRingEnd ℂ (starRingEnd ℂ (f (0, 0)) * f (0, 1) +
        starRingEnd ℂ (f (0, 1)) * f (0, 0)) =
        starRingEnd ℂ (f (0, 0)) * f (0, 1) + starRingEnd ℂ (f (0, 1)) * f (0, 0) := by
      simp only [map_add, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
    have hsum_im : (starRingEnd ℂ (f (0, 0)) * f (0, 1) +
        starRingEnd ℂ (f (0, 1)) * f (0, 0)).im = 0 := Complex.conj_eq_iff_im.mp hconj
    simp [hQim, hsum_im]
  have hre : 0 ≤ (ip (opA f) f).re := by
    have hre_eq : (ip (opA f) f).re = (Q 1 0 S f).re -
        200 * ((starRingEnd ℂ (f (0, 0)) * f (0, 1)).re +
               (starRingEnd ℂ (f (0, 1)) * f (0, 0)).re) := by
      rw [hip, hpert]
      simp
    have hQ := Q_re_ge 1 0 S f
    let U : ℕ × ℕ → ℝ := fun p =>
      (10 : ℝ) ^ ((2 * p.1 + 1) ^ 2 + (2 * p.2 + 0) ^ 2) * ‖f p‖ ^ 2
    have hsub : ({(0, 0), (0, 1)} : Finset (ℕ × ℕ)) ⊆ S := by
      intro p hp
      apply hbS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> simp [baseSet]
    have hpair_le : U (0, 0) + U (0, 1) ≤ ∑ p ∈ S, U p := by
      have hsum_pair : ∑ p ∈ ({(0, 0), (0, 1)} : Finset (ℕ × ℕ)), U p = U (0, 0) + U (0, 1) := by
        simp
      rw [← hsum_pair]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by dsimp [U]; positivity
    have hc1 : (starRingEnd ℂ (f (0, 0)) * f (0, 1)).re ≤ ‖f (0, 0)‖ * ‖f (0, 1)‖ := by
      have h := (le_abs_self _).trans (Complex.abs_re_le_norm (starRingEnd ℂ (f (0, 0)) * f (0, 1)))
      simpa [norm_mul, Complex.norm_conj] using h
    have hc2 : (starRingEnd ℂ (f (0, 1)) * f (0, 0)).re ≤ ‖f (0, 0)‖ * ‖f (0, 1)‖ := by
      have h := (le_abs_self _).trans (Complex.abs_re_le_norm (starRingEnd ℂ (f (0, 1)) * f (0, 0)))
      simpa [norm_mul, Complex.norm_conj, mul_comm] using h
    have hU00 : U (0, 0) = 10 * ‖f (0, 0)‖ ^ 2 := by norm_num [U]
    have hU01 : U (0, 1) = 10 ^ 5 * ‖f (0, 1)‖ ^ 2 := by norm_num [U]
    have hquad : 0 ≤ (1 / 2 : ℝ) * (U (0, 0) + U (0, 1)) - 400 * (‖f (0, 0)‖ * ‖f (0, 1)‖) := by
      rw [hU00, hU01]
      nlinarith [sq_nonneg (‖f (0, 0)‖ - 40 * ‖f (0, 1)‖)]
    linarith
  refine ⟨(ip (opA f) f).re, hre, ?_⟩
  exact Complex.ext rfl (by simp [him])

lemma ip_opB_nonneg (f : V) : ∃ r : ℝ, 0 ≤ r ∧ ip (opB f) f = (r : ℂ) := by
  let S := f.support ∪ baseSet
  have hfS : f.support ⊆ S := Finset.subset_union_left
  have hbS : baseSet ⊆ S := Finset.subset_union_right
  have hip : ip (opB f) f = Q 0 1 S f -
      ∑ p ∈ S, ∑ q ∈ S,
        (if p.1 + q.1 = 1 ∧ p.2 + q.2 + 1 = 1
          then (200 : ℂ) * starRingEnd ℂ (f p) * f q else 0) := by
    rw [ip_opB_self f S hfS]
    unfold Q s
    simp only [add_zero]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> push_cast <;> ring_nf
  have hpert :
      ∑ p ∈ S, ∑ q ∈ S,
        (if p.1 + q.1 = 1 ∧ p.2 + q.2 + 1 = 1
          then (200 : ℂ) * starRingEnd ℂ (f p) * f q else 0) =
      200 * (starRingEnd ℂ (f (0, 0)) * f (1, 0) + starRingEnd ℂ (f (1, 0)) * f (0, 0)) := by
    have hsum1 : ∀ p ∈ S,
        (∑ q ∈ S, if p.1 + q.1 = 1 ∧ p.2 + q.2 + 1 = 1
          then (200 : ℂ) * starRingEnd ℂ (f p) * f q else 0) =
        if p = (0, 0) then 200 * starRingEnd ℂ (f (0, 0)) * f (1, 0)
        else if p = (1, 0) then 200 * starRingEnd ℂ (f (1, 0)) * f (0, 0)
        else 0 := by
      intro p _
      have h00 : (0, 0) ∈ S := hbS (by simp [baseSet])
      have h10 : (1, 0) ∈ S := hbS (by simp [baseSet])
      rcases p with ⟨p1, p2⟩
      rcases p1 with _ | _ | p1 <;> rcases p2 with _ | p2
      · rw [Finset.sum_eq_single (1, 0)]
        · simp
        · intro q _ hq; split_ifs with h <;> [exfalso; rfl]; apply hq; ext <;> omega
        · intro h; exact (h h10).elim
      · rw [Finset.sum_eq_zero]
        · simp
        · intro q _; split_ifs with h <;> [omega; rfl]
      · rw [Finset.sum_eq_single (0, 0)]
        · simp
        · intro q _ hq; split_ifs with h <;> [exfalso; rfl]; apply hq; ext <;> omega
        · intro h; exact (h h00).elim
      · rw [Finset.sum_eq_zero]
        · simp
        · intro q _; split_ifs with h <;> [omega; rfl]
      · rw [Finset.sum_eq_zero]
        · simp
        · intro q _; split_ifs with h <;> [omega; rfl]
      · rw [Finset.sum_eq_zero]
        · simp
        · intro q _; split_ifs with h <;> [omega; rfl]
    rw [Finset.sum_congr rfl hsum1]
    rw [← Finset.sum_subset hbS]
    · simp only [baseSet]
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_singleton]
      simp only [Prod.mk.injEq, Nat.zero_ne_one, Nat.one_ne_zero, and_self, and_true, true_and,
        ↓reduceIte]
      ring
    · intro p _ hp
      simp only [baseSet, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      simp [hp.1, hp.2.2.1]
  have him : (ip (opB f) f).im = 0 := by
    rw [hip, hpert]
    have hQim := Q_im 0 1 S f
    have hconj : starRingEnd ℂ (starRingEnd ℂ (f (0, 0)) * f (1, 0) +
        starRingEnd ℂ (f (1, 0)) * f (0, 0)) =
        starRingEnd ℂ (f (0, 0)) * f (1, 0) + starRingEnd ℂ (f (1, 0)) * f (0, 0) := by
      simp only [map_add, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
    have hsum_im : (starRingEnd ℂ (f (0, 0)) * f (1, 0) +
        starRingEnd ℂ (f (1, 0)) * f (0, 0)).im = 0 := Complex.conj_eq_iff_im.mp hconj
    simp [hQim, hsum_im]
  have hre : 0 ≤ (ip (opB f) f).re := by
    have hre_eq : (ip (opB f) f).re = (Q 0 1 S f).re -
        200 * ((starRingEnd ℂ (f (0, 0)) * f (1, 0)).re +
               (starRingEnd ℂ (f (1, 0)) * f (0, 0)).re) := by
      rw [hip, hpert]
      simp
    have hQ := Q_re_ge 0 1 S f
    let U : ℕ × ℕ → ℝ := fun p =>
      (10 : ℝ) ^ ((2 * p.1 + 0) ^ 2 + (2 * p.2 + 1) ^ 2) * ‖f p‖ ^ 2
    have hsub : ({(0, 0), (1, 0)} : Finset (ℕ × ℕ)) ⊆ S := by
      intro p hp
      apply hbS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> simp [baseSet]
    have hpair_le : U (0, 0) + U (1, 0) ≤ ∑ p ∈ S, U p := by
      have hsum_pair : ∑ p ∈ ({(0, 0), (1, 0)} : Finset (ℕ × ℕ)), U p = U (0, 0) + U (1, 0) := by
        simp
      rw [← hsum_pair]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by dsimp [U]; positivity
    have hc1 : (starRingEnd ℂ (f (0, 0)) * f (1, 0)).re ≤ ‖f (0, 0)‖ * ‖f (1, 0)‖ := by
      have h := (le_abs_self _).trans (Complex.abs_re_le_norm (starRingEnd ℂ (f (0, 0)) * f (1, 0)))
      simpa [norm_mul, Complex.norm_conj] using h
    have hc2 : (starRingEnd ℂ (f (1, 0)) * f (0, 0)).re ≤ ‖f (0, 0)‖ * ‖f (1, 0)‖ := by
      have h := (le_abs_self _).trans (Complex.abs_re_le_norm (starRingEnd ℂ (f (1, 0)) * f (0, 0)))
      simpa [norm_mul, Complex.norm_conj, mul_comm] using h
    have hU00 : U (0, 0) = 10 * ‖f (0, 0)‖ ^ 2 := by norm_num [U]
    have hU10 : U (1, 0) = 10 ^ 5 * ‖f (1, 0)‖ ^ 2 := by norm_num [U]
    have hquad : 0 ≤ (1 / 2 : ℝ) * (U (0, 0) + U (1, 0)) - 400 * (‖f (0, 0)‖ * ‖f (1, 0)‖) := by
      rw [hU00, hU10]
      nlinarith [sq_nonneg (‖f (0, 0)‖ - 40 * ‖f (1, 0)‖)]
    linarith
  refine ⟨(ip (opB f) f).re, hre, ?_⟩
  exact Complex.ext rfl (by simp [him])

lemma ip_opAB_neg :
    let v₀ : V := Finsupp.single (0, 0) (1 : ℂ)
    ip (opA (opB v₀)) v₀ = ((-100 : ℝ) : ℂ) := by
  intro v₀
  have h1 : opB v₀ = Finsupp.single (0, 1) (1 : ℂ) := by
    change Finsupp.mapDomain shiftB (Finsupp.single (0, 0) 1) = _
    simp [shiftB]
  have h2 : opA (opB v₀) = Finsupp.single (1, 1) (1 : ℂ) := by
    rw [h1]
    change Finsupp.mapDomain shiftA (Finsupp.single (0, 1) 1) = _
    simp [shiftA]
  rw [h2]
  unfold ip
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  simp only [s, sBase, map_one, mul_one]
  norm_num

end MO56638Proof

theorem OMA.solution : type_of% @OMA.S_mo_56638.main := by
  let cd : InnerProductSpace.Core ℂ MO56638Proof.V :=
    { inner := MO56638Proof.ip
      conj_inner_symm := MO56638Proof.ip_conj_symm
      re_inner_nonneg := MO56638Proof.ip_re_nonneg
      add_left := MO56638Proof.ip_add_left
      smul_left := MO56638Proof.ip_smul_left
      definite := MO56638Proof.ip_definite }
  let g : NormedAddCommGroup MO56638Proof.V := cd.toNormedAddCommGroup
  let _instG : NormedAddCommGroup MO56638Proof.V := g
  let h : InnerProductSpace ℂ MO56638Proof.V :=
    { norm_smul_le := fun c x => (cd.toNormedSpaceCore.norm_smul c x).le
      inner := cd.inner
      norm_sq_eq_re_inner := fun x => Real.sq_sqrt (cd.re_inner_nonneg x)
      conj_inner_symm := cd.conj_inner_symm
      add_left := cd.add_left
      smul_left := cd.smul_left }
  have hNotFin : ¬ Module.Finite ℂ MO56638Proof.V := by
    intro hfin
    have hfinIdx : Finite (ℕ × ℕ) :=
      Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis (ℕ × ℕ) ℂ MO56638Proof.V)
    exact not_finite (ℕ × ℕ)
  refine ⟨MO56638Proof.V, g, h, hNotFin, MO56638Proof.opA, MO56638Proof.opB,
    MO56638Proof.ip_opA_nonneg, MO56638Proof.ip_opB_nonneg, MO56638Proof.opA_opB_comm,
    Finsupp.single (0, 0) 1, -100, by norm_num, MO56638Proof.ip_opAB_neg⟩
