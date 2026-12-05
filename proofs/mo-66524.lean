import OMAStatements.S_mo_66524
import Mathlib

/-!
Proof outline. Write α = v⬝Av, w = tv - Av and, for t ≠ α, B = A + (t-α)⁻¹ w wᵀ, so Bv = tv.
For the quadratic forms q_A(x) = x⬝Ax - t x⬝x and q_B, one has q_B(x) = q_A(x) + (w⬝x)²/(t-α)
and q_A(y + (β - (w⬝y)/(t-α)) v) = q_B(y) + β²(α-t). The number of eigenvalues on one side of t
is the largest dimension of a subspace on which the corresponding signed form is negative
(spectral theorem). Comparing these subspaces gives the exact inertia shift by one in the
direction of the sign of α - t. A symmetric rank-one H is c uuᵀ; the eigenvector equation forces
H = (t-α)⁻¹ wwᵀ when t ≠ α, and Av = tv with u ⊥ v when t = α. In the latter case the matrix
determinant lemma (adjugate form, via the fraction field of ℝ[X]) identifies the characteristic
polynomial of A + c uuᵀ with the secular polynomial.
-/

open Matrix Polynomial Finset OMA.S_mo_66524

namespace MO66524



noncomputable def Q {n : ℕ} (A : Mat n) (t : ℝ) (x : Vec n) : ℝ :=
  x ⬝ᵥ (A *ᵥ x) - t * (x ⬝ᵥ x)

lemma isHerm {n : ℕ} {A : Mat n} (hA : A.IsSymm) : A.IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_eq_transpose_of_trivial]; exact hA

lemma Q_diag {n : ℕ} (A U : Mat n) (d : Fin n → ℝ) (hU : U * Uᵀ = 1)
    (hA : A = U * diagonal d * Uᵀ) (t : ℝ) (x : Vec n) :
    Q A t x = ∑ i, (d i - t) * ((Uᵀ *ᵥ x) i)^2 := by
  subst hA
  have h1 : x ⬝ᵥ ((U * diagonal d * Uᵀ) *ᵥ x) = (Uᵀ *ᵥ x) ⬝ᵥ (diagonal d *ᵥ (Uᵀ *ᵥ x)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  have h2 : x ⬝ᵥ x = (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ x) := by
    have : x ⬝ᵥ x = x ⬝ᵥ ((U * Uᵀ) *ᵥ x) := by rw [hU, one_mulVec]
    rw [this, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  unfold Q
  rw [h1, h2]
  simp only [dotProduct, mulVec_diagonal, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma spec {n : ℕ} {A : Mat n} (hA : A.IsHermitian) :
    let U : Mat n := (hA.eigenvectorUnitary : Mat n)
    U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ A = U * diagonal hA.eigenvalues * Uᵀ := by
  intro U
  have hsU : (star U) = Uᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hsU]; exact Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
  · rw [← hsU]; exact Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  · have := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    rw [← hsU]
    simpa [RCLike.ofReal_real_eq_id] using this


noncomputable def cnt {n : ℕ} (A : Mat n) (t ε : ℝ) : ℕ :=
  (A.charpoly.roots.filter (fun r => ε * (r - t) < 0)).card

lemma cnt_eq {n : ℕ} {A : Mat n} (hA : A.IsHermitian) (t ε : ℝ) :
    cnt A t ε = Fintype.card {i // ε * (hA.eigenvalues i - t) < 0} := by
  unfold cnt
  rw [hA.roots_charpoly_eq_eigenvalues, Multiset.filter_map, Multiset.card_map,
    Fintype.card_subtype]
  simp [RCLike.ofReal_real_eq_id]
  rfl

lemma eps_Q {n : ℕ} {A : Mat n} (hA : A.IsHermitian) (t ε : ℝ) (x : Vec n) :
    ε * Q A t x = ∑ i, ε * (hA.eigenvalues i - t) *
      ((((hA.eigenvectorUnitary : Mat n))ᵀ *ᵥ x) i)^2 := by
  obtain ⟨h1, -, h3⟩ := spec hA
  rw [Q_diag A _ _ h1 h3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma bound {n : ℕ} {A : Mat n} (hA : A.IsHermitian) (t ε : ℝ)
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (f : E →ₗ[ℝ] Vec n)
    (hf : ∀ e, e ≠ 0 → ε * Q A t (f e) < 0) : Module.finrank ℝ E ≤ cnt A t ε := by
  set U : Mat n := (hA.eigenvectorUnitary : Mat n)
  let P : Fin n → Prop := fun i => ε * (hA.eigenvalues i - t) < 0
  let h : E →ₗ[ℝ] ({i // P i} → ℝ) :=
    (LinearMap.funLeft ℝ ℝ (Subtype.val : {i // P i} → Fin n)) ∘ₗ (Uᵀ.mulVecLin ∘ₗ f)
  have hinj : Function.Injective h := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro e he
    by_contra hne
    have hlt := hf e hne
    rw [eps_Q hA] at hlt
    refine absurd hlt (not_lt.mpr (Finset.sum_nonneg fun i _ => ?_))
    by_cases hi : P i
    · have : (Uᵀ *ᵥ f e) i = 0 := congrFun he ⟨i, hi⟩
      simp [U, this]
    · exact mul_nonneg (not_lt.mp hi) (sq_nonneg _)
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rw [cnt_eq hA]
  simpa using this

lemma achieve {n : ℕ} {A : Mat n} (hA : A.IsHermitian) (t ε : ℝ) :
    ∃ f : (Fin (cnt A t ε) → ℝ) →ₗ[ℝ] Vec n, ∀ e, e ≠ 0 → ε * Q A t (f e) < 0 := by
  obtain ⟨h1, h2, h3⟩ := spec hA
  set U : Mat n := (hA.eigenvectorUnitary : Mat n)
  let P : Fin n → Prop := fun i => ε * (hA.eigenvalues i - t) < 0
  classical
  let ext : ({i // P i} → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    LinearMap.pi (fun i => if h : P i then LinearMap.proj (R := ℝ) (φ := fun _ : {i // P i} => ℝ) ⟨i, h⟩ else 0)
  let eqv : (Fin (cnt A t ε) → ℝ) ≃ₗ[ℝ] ({i // P i} → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFinOfCardEq (cnt_eq hA t ε).symm)
  refine ⟨U.mulVecLin ∘ₗ ext ∘ₗ eqv.toLinearMap, fun e he => ?_⟩
  set c := eqv e
  have hc : c ≠ 0 := by
    intro h0; apply he; simpa [c] using congrArg eqv.symm h0
  obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
    by_contra hh; push Not at hh; exact hc (funext hh)
  rw [eps_Q hA]
  have hy : Uᵀ *ᵥ (U.mulVecLin ∘ₗ ext ∘ₗ eqv.toLinearMap) e = ext c := by
    simp [c, mulVec_mulVec, h2]
  rw [hy]
  have hext : ∀ i, ext c i = if h : P i then c ⟨i, h⟩ else 0 := by
    intro i; by_cases h : P i <;> simp [ext, h]
  calc ∑ i, ε * (hA.eigenvalues i - t) * (ext c i)^2
      < ∑ _i : Fin n, (0:ℝ) := by
        refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j.1, Finset.mem_univ _, ?_⟩
        · rw [hext]; by_cases h : P i
          · simp only [h, dite_true]; exact mul_nonpos_of_nonpos_of_nonneg h.le (sq_nonneg _)
          · simp [h]
        · rw [hext]; simp only [j.2, dite_true]
          exact mul_neg_of_neg_of_pos j.2 (by positivity)
    _ = 0 := by simp


def dotL {n : ℕ} (w : Vec n) : Vec n →ₗ[ℝ] ℝ where
  toFun x := w ⬝ᵥ x
  map_add' x y := dotProduct_add w x y
  map_smul' r x := by simp [dotProduct_smul]

lemma Q_shift {n : ℕ} {A : Mat n} (hA : A.IsSymm) (v : Vec n) (hv : v ⬝ᵥ v = 1) (t δ : ℝ)
    (x : Vec n) :
    Q A t (x + δ • v) = Q A t x - 2 * δ * ((t • v - A *ᵥ v) ⬝ᵥ x) +
      δ^2 * (v ⬝ᵥ (A *ᵥ v) - t) := by
  have hs : v ⬝ᵥ (A *ᵥ x) = (A *ᵥ v) ⬝ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq]
  have hs2 : x ⬝ᵥ (A *ᵥ v) = (A *ᵥ v) ⬝ᵥ x := dotProduct_comm _ _
  unfold Q
  simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, sub_dotProduct, smul_eq_mul, hs, hs2, hv]
  rw [dotProduct_comm v x]
  ring

lemma vvm' {n : ℕ} (w x : Vec n) : vecMulVec w w *ᵥ x = (w ⬝ᵥ x) • w := by
  ext i
  simp [vecMulVec, mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma vvm {n : ℕ} (w x : Vec n) : x ⬝ᵥ (vecMulVec w w *ᵥ x) = (w ⬝ᵥ x)^2 := by
  rw [vvm', dotProduct_smul, smul_eq_mul, dotProduct_comm x w, sq]

lemma Q_update {n : ℕ} (A : Mat n) (t c : ℝ) (w x : Vec n) :
    Q (A + c • vecMulVec w w) t x = Q A t x + c * (w ⬝ᵥ x)^2 := by
  unfold Q
  rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, vvm, smul_eq_mul]
  ring


lemma symm_update {n : ℕ} {A : Mat n} (hA : A.IsSymm) (c : ℝ) (w : Vec n) :
    (A + c • vecMulVec w w).IsSymm := by
  refine hA.add (Matrix.IsSymm.smul ?_ c)
  unfold Matrix.IsSymm; rw [transpose_vecMulVec]

lemma key {n : ℕ} {A : Mat n} (hA : A.IsSymm) (v : Vec n) (hv : v ⬝ᵥ v = 1) (t : ℝ)
    (ht : t ≠ v ⬝ᵥ (A *ᵥ v)) (y : Vec n) (β : ℝ) :
    Q A t (y + (β - (t - v ⬝ᵥ (A *ᵥ v))⁻¹ * ((t • v - A *ᵥ v) ⬝ᵥ y)) • v) =
      Q (A + (t - v ⬝ᵥ (A *ᵥ v))⁻¹ • vecMulVec (t • v - A *ᵥ v) (t • v - A *ᵥ v)) t y +
        β^2 * (v ⬝ᵥ (A *ᵥ v) - t) := by
  rw [Q_shift hA v hv, Q_update]
  set c := (t - v ⬝ᵥ (A *ᵥ v))⁻¹
  set p := (t • v - A *ᵥ v) ⬝ᵥ y
  have hc : c * (t - v ⬝ᵥ (A *ᵥ v)) = 1 := inv_mul_cancel₀ (sub_ne_zero.mpr ht)
  linear_combination (2*β*p - c*p^2) * hc

lemma shift {n : ℕ} {A : Mat n} (hA : A.IsSymm) (v : Vec n) (hv : v ⬝ᵥ v = 1) (t : ℝ)
    (ht : t ≠ v ⬝ᵥ (A *ᵥ v)) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    cnt A t ε = cnt (A + (t - v ⬝ᵥ (A *ᵥ v))⁻¹ • vecMulVec (t • v - A *ᵥ v) (t • v - A *ᵥ v)) t ε
      + (if ε * (v ⬝ᵥ (A *ᵥ v) - t) < 0 then 1 else 0) := by
  set α := v ⬝ᵥ (A *ᵥ v)
  set w := t • v - A *ᵥ v
  set c := (t - α)⁻¹
  set B := A + c • vecMulVec w w
  have hB : B.IsSymm := symm_update hA c w
  have hAh := isHerm hA
  have hBh := isHerm hB
  have hc : c * (t - α) = 1 := inv_mul_cancel₀ (sub_ne_zero.mpr ht)
  have hε2 : ε * ε = 1 := by rcases hε with h | h <;> subst h <;> norm_num
  set s := ε * (α - t)
  have hs0 : s ≠ 0 := by
    have : α - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
    exact mul_ne_zero (fun h => by simp [h] at hε2) this
  -- the map y ↦ y - c (w⬝y) v + β v
  let g : Vec n × ℝ →ₗ[ℝ] Vec n :=
    LinearMap.fst ℝ (Vec n) ℝ + (LinearMap.snd ℝ (Vec n) ℝ - c • (dotL w ∘ₗ LinearMap.fst ℝ (Vec n) ℝ)).smulRight v
  have hg : ∀ y β, g (y, β) = y + (β - c * (w ⬝ᵥ y)) • v := by
    intro y β; simp [g, dotL]
  have hgQ : ∀ y β, ε * Q A t (g (y, β)) = ε * Q B t y + β^2 * s := by
    intro y β; rw [hg, key hA v hv t ht]; ring
  -- lower bound for cnt A
  have hge : cnt B t ε + (if s < 0 then 1 else 0) ≤ cnt A t ε := by
    obtain ⟨fB, hfB⟩ := achieve hBh t ε
    by_cases hneg : s < 0
    · rw [if_pos hneg]
      let F := g ∘ₗ (LinearMap.prodMap fB LinearMap.id)
      have := bound hAh t ε F (fun e he => by
        obtain ⟨e1, β⟩ := e
        change ε * Q A t (g (fB e1, β)) < 0
        rw [hgQ]
        by_cases he1 : e1 = 0
        · have hβ : β ≠ 0 := by rintro rfl; exact he (by simp [he1])
          have : Q B t (fB e1) = 0 := by simp [he1, Q]
          rw [this, mul_zero, zero_add]
          exact mul_neg_of_pos_of_neg (by positivity) hneg
        · have := hfB e1 he1
          nlinarith [sq_nonneg β])
      simpa [Module.finrank_prod] using this
    · rw [if_neg hneg, add_zero]
      let F := g ∘ₗ (LinearMap.inl ℝ (Vec n) ℝ) ∘ₗ fB
      have := bound hAh t ε F (fun e he => by
        change ε * Q A t (g (fB e, 0)) < 0
        rw [hgQ]; simpa using hfB e he)
      simpa using this
  -- upper bound for cnt A
  have hle : cnt A t ε ≤ cnt B t ε + (if s < 0 then 1 else 0) := by
    obtain ⟨fA, hfA⟩ := achieve hAh t ε
    have hBQ : ∀ y, ε * Q B t y = ε * Q A t y + (ε * c) * (w ⬝ᵥ y)^2 := by
      intro y; simp only [B, Q_update]; ring
    by_cases hneg : s < 0
    · rw [if_pos hneg]
      let φ : (Fin (cnt A t ε) → ℝ) →ₗ[ℝ] ℝ := dotL w ∘ₗ fA
      let K := LinearMap.ker φ
      have hK := bound hBh t ε (fA ∘ₗ K.subtype) (fun e he => by
        have hφ : w ⬝ᵥ fA e = 0 := e.2
        change ε * Q B t (fA e) < 0
        rw [hBQ, hφ]
        have : (e : Fin (cnt A t ε) → ℝ) ≠ 0 := fun h => he (Subtype.ext h)
        simpa using hfA _ this)
      have hrn := LinearMap.finrank_range_add_finrank_ker φ
      have hr : Module.finrank ℝ (LinearMap.range φ) ≤ 1 := by
        simpa using Submodule.finrank_le (LinearMap.range φ)
      simp only [Module.finrank_fin_fun] at hrn
      change Module.finrank ℝ K ≤ _ at hK
      change Module.finrank ℝ (LinearMap.range φ) + Module.finrank ℝ K = _ at hrn
      omega
    · rw [if_neg hneg, add_zero]
      have hspos : 0 < s := lt_of_le_of_ne (not_lt.mp hneg) (Ne.symm hs0)
      have hεc : ε * c < 0 := by
        have : ε * c = - (1 / s) := by
          simp only [s, c]
          have : α - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
          field_simp
          rcases hε with h | h <;> subst h <;> ring
        rw [this]; simp [hspos]
      have := bound hBh t ε fA (fun e he => by
        rw [hBQ]; nlinarith [hfA e he, sq_nonneg (w ⬝ᵥ fA e)])
      simpa using this
  change cnt A t ε = cnt B t ε + (if s < 0 then 1 else 0)
  omega



lemma det_field {K : Type*} [Field K] {m : Type*} [Fintype m] [DecidableEq m]
    (P : Matrix m m K) (hP : P.det ≠ 0) (a b : m → K) :
    (P + vecMulVec a b).det = P.det + b ⬝ᵥ (P.adjugate *ᵥ a) := by
  rw [vecMulVec_eq Unit, det_add_replicateCol_mul_replicateRow (isUnit_iff_ne_zero.mpr hP),
    det_unique (1 + replicateRow Unit b * P⁻¹ * replicateCol Unit a)]
  rw [Matrix.inv_def, Ring.inverse_eq_inv']
  simp only [Matrix.add_apply, one_apply_eq, Matrix.mul_apply, replicateRow_apply,
    replicateCol_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [dotProduct, mulVec, Finset.mul_sum, mul_add, mul_one]
  congr 1
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

lemma det_dom {R : Type*} [CommRing R] [IsDomain R] {m : Type*} [Fintype m] [DecidableEq m]
    (P : Matrix m m R) (hP : P.det ≠ 0) (a b : m → R) :
    (P + vecMulVec a b).det = P.det + b ⬝ᵥ (P.adjugate *ᵥ a) := by
  let K := FractionRing R
  let f : R →+* K := algebraMap R K
  have hf : Function.Injective f := IsFractionRing.injective R K
  apply hf
  have e1 : f.mapMatrix (P + vecMulVec a b) = f.mapMatrix P + vecMulVec (f ∘ a) (f ∘ b) := by
    ext i j; simp [vecMulVec]
  have e2 : f ∘ (P.adjugate *ᵥ a) = (f.mapMatrix P).adjugate *ᵥ (f ∘ a) := by
    rw [← RingHom.map_adjugate]; ext i; simp [RingHom.map_mulVec]
  rw [RingHom.map_det, e1, map_add, RingHom.map_det, RingHom.map_dotProduct, e2]
  have hP' : (f.mapMatrix P).det ≠ 0 := by
    rw [← RingHom.map_det]; exact fun h => hP (hf (by rw [h, map_zero]))
  exact det_field _ hP' _ _



lemma rank_one_struct {n : ℕ} (H : Mat n) (hH : H.IsSymm) (hr : H.rank = 1) :
    ∃ c : ℝ, ∃ u : Vec n, c ≠ 0 ∧ u ≠ 0 ∧ H = c • vecMulVec u u := by
  have hr' := hr
  unfold Matrix.rank at hr'
  obtain ⟨⟨u, hu⟩, hu0, hall⟩ := finrank_eq_one_iff'.mp hr'
  have hu0' : u ≠ 0 := fun h => hu0 (Subtype.ext h)
  have hcol : ∀ j, ∃ b : ℝ, ∀ i, H i j = b * u i := by
    intro j
    obtain ⟨b, hb⟩ := hall ⟨H *ᵥ Pi.single j 1, LinearMap.mem_range_self _ _⟩
    refine ⟨b, fun i => ?_⟩
    have := congrArg (fun z : LinearMap.range H.mulVecLin => (z : Vec n) i) hb
    simp [mulVec_single] at this
    rw [this]
  choose b hb using hcol
  obtain ⟨k, hk⟩ : ∃ k, u k ≠ 0 := by
    by_contra h; push Not at h; exact hu0' (funext h)
  have hsym : ∀ i j, H i j = H j i := fun i j => by
    conv_lhs => rw [← hH.eq]
    rfl
  have hbj : ∀ j, b j = (b k / u k) * u j := by
    intro j
    have := hsym k j
    rw [hb, hb] at this
    field_simp
    linarith [this]
  have hHeq : H = (b k / u k) • vecMulVec u u := by
    ext i j; rw [hb, hbj]; simp [vecMulVec]; ring
  refine ⟨b k / u k, u, ?_, hu0', hHeq⟩
  intro h0
  rw [h0, zero_smul] at hHeq
  rw [hHeq, Matrix.rank_zero] at hr
  exact zero_ne_one hr

lemma rank_update {n : ℕ} (c : ℝ) (w : Vec n) (hc : c ≠ 0) (hw : w ≠ 0) :
    (c • vecMulVec w w).rank = 1 := by
  apply le_antisymm
  · rw [← smul_vecMulVec]; exact rank_vecMulVec_le _ _
  · by_contra h
    push Not at h
    have h0 : (c • vecMulVec w w).rank = 0 := by omega
    unfold Matrix.rank at h0
    rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h0
    have := LinearMap.congr_fun h0 w
    simp only [mulVecLin_apply, LinearMap.zero_apply, smul_mulVec] at this
    have hww : w ⬝ᵥ w ≠ 0 := by
      intro h; exact hw (dotProduct_self_eq_zero.mp h)
    have e : vecMulVec w w *ᵥ w = (w ⬝ᵥ w) • w := by
      ext i
      simp [vecMulVec, mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [e, smul_smul] at this
    exact hw ((smul_eq_zero.mp this).resolve_left (mul_ne_zero hc hww))


lemma charpoly_update {n : ℕ} (A : Mat n) (c : ℝ) (u : Vec n) :
    (A + OMA.S_mo_66524.update c u).charpoly = secular A c u := by
  have e : charmatrix (A + OMA.S_mo_66524.update c u) =
      charmatrix A + vecMulVec (-(Polynomial.C c) • (fun i => Polynomial.C (u i)))
        (fun i => Polynomial.C (u i)) := by
    refine Matrix.ext fun i j => ?_
    by_cases h : i = j
    · subst h; simp [charmatrix_apply, OMA.S_mo_66524.update, vecMulVec, map_mul]; ring
    · simp [charmatrix_apply, OMA.S_mo_66524.update, vecMulVec, h, map_mul]; ring
  unfold Matrix.charpoly secular
  rw [e, det_dom _ (Matrix.charpoly_monic A).ne_zero, mulVec_smul, dotProduct_smul, smul_eq_mul]
  unfold Matrix.charpoly
  ring

lemma below_eq {n : ℕ} (A : Mat n) (t : ℝ) : below A t = cnt A t 1 := by
  unfold below cnt; congr 1; exact Multiset.filter_congr fun x _ => by simp

lemma above_eq {n : ℕ} (A : Mat n) (t : ℝ) : above A t = cnt A t (-1) := by
  unfold above cnt; congr 1; exact Multiset.filter_congr fun x _ => by
    constructor <;> intro h <;> linarith

lemma second_iff {n : ℕ} {B : Mat n} (hB : B.IsSymm) (t : ℝ) :
    secondRoot B.charpoly t ↔ below B t ≤ 1 ∧ above B t + 2 ≤ n := by
  have hBh := isHerm hB
  have hcard : Multiset.card B.charpoly.roots = n := by
    rw [hBh.roots_charpoly_eq_eigenvalues]; simp
  have hsplit := Multiset.filter_add_not (fun s => s ≤ t) B.charpoly.roots
  have hnot : B.charpoly.roots.filter (fun s => ¬ s ≤ t) = B.charpoly.roots.filter (fun s => t < s) :=
    Multiset.filter_congr fun x _ => by simp
  rw [hnot] at hsplit
  have := congrArg Multiset.card hsplit
  rw [Multiset.card_add, hcard] at this
  unfold secondRoot
  unfold below above
  omega

lemma vvm_apply {n : ℕ} (c : ℝ) (u v : Vec n) : OMA.S_mo_66524.update c u *ᵥ v = (c * (u ⬝ᵥ v)) • u := by
  unfold OMA.S_mo_66524.update; rw [smul_mulVec, vvm', smul_smul]

lemma wv {n : ℕ} (A : Mat n) (v : Vec n) (hv : v ⬝ᵥ v = 1) (t : ℝ) :
    OMA.S_mo_66524.residual A v t ⬝ᵥ v = t - ray A v := by
  unfold OMA.S_mo_66524.residual ray
  rw [sub_dotProduct, smul_dotProduct, hv, smul_eq_mul, mul_one, dotProduct_comm]

lemma part2 {n : ℕ} (A : Mat n) (v : Vec n) (t : ℝ) (hA : A.IsSymm) (hv : v ⬝ᵥ v = 1)
    (ht : t ≠ ray A v) :
    (OMA.S_mo_66524.update (t-ray A v)⁻¹ (OMA.S_mo_66524.residual A v t)).rank = 1 ∧
      (A + OMA.S_mo_66524.update (t-ray A v)⁻¹ (OMA.S_mo_66524.residual A v t)) *ᵥ v = t • v ∧
      below A t = below (A + OMA.S_mo_66524.update (t-ray A v)⁻¹ (OMA.S_mo_66524.residual A v t)) t +
        (if ray A v < t then 1 else 0) ∧
      above A t = above (A + OMA.S_mo_66524.update (t-ray A v)⁻¹ (OMA.S_mo_66524.residual A v t)) t +
        (if t < ray A v then 1 else 0) := by
  have hne : t - ray A v ≠ 0 := sub_ne_zero.mpr ht
  have hwv := wv A v hv t
  have hw : OMA.S_mo_66524.residual A v t ≠ 0 := by
    intro h; rw [h, zero_dotProduct] at hwv; exact hne hwv.symm
  refine ⟨rank_update _ _ (inv_ne_zero hne) hw, ?_, ?_, ?_⟩
  · rw [add_mulVec, vvm_apply, hwv, inv_mul_cancel₀ hne, one_smul]
    unfold OMA.S_mo_66524.residual; abel
  · rw [below_eq, below_eq]
    have := shift hA v hv t ht 1 (Or.inl rfl)
    simp only [one_mul, sub_neg] at this
    exact this
  · rw [above_eq, above_eq]
    have := shift hA v hv t ht (-1) (Or.inr rfl)
    have e : (-1 * (v ⬝ᵥ (A *ᵥ v) - t) < 0) ↔ t < ray A v := by
      unfold ray; constructor <;> intro h <;> linarith
    simp only [e] at this
    exact this

end MO66524

open MO66524 in
theorem OMA.solution : type_of% @OMA.S_mo_66524.main := by
  refine ⟨?_, ?_⟩
  · intro n A H v t hA hH hr hv
    obtain ⟨c, u, hc, hu, rfl⟩ := rank_one_struct H hH hr
    have hHv : (c • vecMulVec u u) *ᵥ v = (c * (u ⬝ᵥ v)) • u := vvm_apply c u v
    have hwv := wv A v hv t
    have hsymB : (A + c • vecMulVec u u).IsSymm := symm_update hA c u
    constructor
    · rintro ⟨heig, hsec⟩
      have hw : OMA.S_mo_66524.residual A v t = (c * (u ⬝ᵥ v)) • u := by
        unfold OMA.S_mo_66524.residual; rw [← heig, add_mulVec, hHv]; abel
      have hcp : c * (u ⬝ᵥ v)^2 = t - ray A v := by
        rw [← hwv, hw, smul_dotProduct, smul_eq_mul]; ring
      by_cases ht : t = ray A v
      · right
        have hp : u ⬝ᵥ v = 0 := by
          have h0 : c * (u ⬝ᵥ v)^2 = 0 := by rw [hcp, ht, sub_self]
          exact pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp h0).resolve_left hc)
        refine ⟨ht, ?_, c, u, hc, hu, hp, rfl, ?_⟩
        · rw [add_mulVec, hHv, hp, mul_zero, zero_smul, add_zero] at heig; exact heig
        · rw [← charpoly_update]; exact hsec
      · left
        have hne : t - ray A v ≠ 0 := sub_ne_zero.mpr ht
        have hp0 : u ⬝ᵥ v ≠ 0 := by
          intro h; rw [h] at hcp; simp at hcp; exact hne hcp.symm
        have hH' : c • vecMulVec u u =
            OMA.S_mo_66524.update (t - ray A v)⁻¹ (OMA.S_mo_66524.residual A v t) := by
          rw [hw]; unfold OMA.S_mo_66524.update
          rw [smul_vecMulVec, vecMulVec_smul, smul_smul, smul_smul, ← hcp]
          congr 1; field_simp
        obtain ⟨-, -, hb, ha⟩ := part2 A v t hA hv ht
        rw [← hH'] at hb ha
        rw [second_iff hsymB] at hsec
        refine ⟨ht, hH', ?_, ?_⟩ <;> split_ifs at * <;> omega
    · rintro (⟨ht, hH', hb1, ha1⟩ | ⟨ht, hAv, c', u', hc', hu', hp', hH', hsec'⟩)
      · obtain ⟨-, heig, hb, ha⟩ := part2 A v t hA hv ht
        rw [← hH'] at heig hb ha
        refine ⟨heig, ?_⟩
        rw [second_iff hsymB]
        constructor <;> split_ifs at * <;> omega
      · refine ⟨?_, ?_⟩
        · rw [add_mulVec, hH', vvm_apply, hp', mul_zero, zero_smul, add_zero, hAv]
        · rw [hH', charpoly_update]; exact hsec'
  · intro n A v t hA hv ht
    exact part2 A v t hA hv ht
