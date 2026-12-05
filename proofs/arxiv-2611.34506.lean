import OMAStatements.S_arxiv_2611_34506
import Mathlib

/-!
Proof of Theorem 1.1 of arXiv:2611.34506 (Bonan Sun) and of the GTZ bound for `k = 2`.

Write `b_r = w_r^(-1/2) U_r` for the rows. Then `∑ w_r (b_r · x)^2 = |x|^2` for all `x`, and the
weighted bound for the pair `{i, j}` says `|x|^2 ≤ (b_i · x)^2 + (b_j · x)^2`. The lemma `key`
proves this for any finite family of positive weights with sum at most 1, by induction on the
number of rows, following the paper.

* Two rows: `|x|^2 = w_i y_i^2 + w_j y_j^2 ≤ y_i^2 + y_j^2`.
* Three rows: the determinants `μ_i = det(b_j, b_k)` (cyclically) satisfy
  `∑ μ_r (b_r · x) = 0`. Choose `k` maximizing `μ_k^2 / (w_k (1 - w_k))`; then Cauchy–Schwarz
  gives `w_k y_k^2 ≤ (1 - w_i) y_i^2 + (1 - w_j) y_j^2` (`three_ineq`). If the maximum were `0`,
  all three rows would be parallel and the identity would fail at a vector orthogonal to them.
* Four or more rows: the rank-one forms `(b_r · x)^2` lie in a 3-dimensional space, so there is
  a nontrivial relation `∑ γ_r (b_r · x)^2 = 0`, normalized to `∑ γ_r ≤ 0`. Moving the weights
  along `γ` until the first one vanishes keeps the identity and the sum bound and removes a row.

The spectral-norm statements follow because `‖M‖ ≤ c` as soon as `|M y|^2 ≤ c^2 |y|^2` for all
`y` (`bridge`), applied to `M = U_I⁻¹ diag(√w_i, √w_j)` and, with `w_r = 1/n`, to `M = U_I⁻¹`.
-/

namespace OMA.P_arxiv_2611_34506

open Matrix Finset


/-- The three-row inequality. -/
lemma three_ineq (wi wj wk mi mj mk yi yj yk : ℝ) (hwi : 0 < wi) (hwj : 0 < wj) (hwk : 0 < wk)
    (hs : wi + wj + wk ≤ 1) (hrel : mi * yi + mj * yj + mk * yk = 0) (hmk : mk ≠ 0)
    (hi : mi ^ 2 / (wi * (1 - wi)) ≤ mk ^ 2 / (wk * (1 - wk)))
    (hj : mj ^ 2 / (wj * (1 - wj)) ≤ mk ^ 2 / (wk * (1 - wk))) :
    wk * yk ^ 2 ≤ (1 - wi) * yi ^ 2 + (1 - wj) * yj ^ 2 := by
  have hA : 0 < 1 - wi := by linarith
  have hB : 0 < 1 - wj := by linarith
  have hC : 0 < 1 - wk := by linarith
  set A := 1 - wi
  set B := 1 - wj
  set C := 1 - wk
  set M := mk ^ 2 / (wk * C)
  set R := A * yi ^ 2 + B * yj ^ 2
  have hR : 0 ≤ R := by positivity
  have hM : 0 ≤ M := by positivity
  have hcs : (mi * yi + mj * yj) ^ 2 ≤ (mi ^ 2 / A + mj ^ 2 / B) * R := by
    have : (mi ^ 2 / A + mj ^ 2 / B) * R - (mi * yi + mj * yj) ^ 2
        = (B * mi * yj - A * mj * yi) ^ 2 / (A * B) := by
      simp only [R]; field_simp; ring
    have : 0 ≤ (B * mi * yj - A * mj * yi) ^ 2 / (A * B) := by positivity
    linarith
  have h1 : mi ^ 2 / A ≤ M * wi := by
    rw [div_le_iff₀ hA]
    rw [div_le_iff₀ (by positivity)] at hi
    nlinarith
  have h2 : mj ^ 2 / B ≤ M * wj := by
    rw [div_le_iff₀ hB]
    rw [div_le_iff₀ (by positivity)] at hj
    nlinarith
  have h3 : (mi ^ 2 / A + mj ^ 2 / B) * R ≤ M * C * R := by
    apply mul_le_mul_of_nonneg_right _ hR
    have : M * (wi + wj) ≤ M * C := mul_le_mul_of_nonneg_left (by linarith) hM
    linarith
  have h4 : M * C = mk ^ 2 / wk := by simp only [M]; field_simp
  have hk : (mk * yk) ^ 2 = (mi * yi + mj * yj) ^ 2 := by
    have : mk * yk = -(mi * yi + mj * yj) := by linarith
    rw [this]; ring
  have h5 : mk ^ 2 * yk ^ 2 ≤ mk ^ 2 / wk * R := by
    rw [← h4]; nlinarith
  have h6 : wk * (mk ^ 2 * yk ^ 2) ≤ mk ^ 2 * R := by
    have := mul_le_mul_of_nonneg_left h5 hwk.le
    rwa [show wk * (mk ^ 2 / wk * R) = mk ^ 2 * R by field_simp] at this
  have hmk2 : 0 < mk ^ 2 := by positivity
  have : mk ^ 2 * (wk * yk ^ 2) ≤ mk ^ 2 * R := by linarith
  exact le_of_mul_le_mul_left this hmk2

lemma dot2 (u x : Fin 2 → ℝ) : u ⬝ᵥ x = u 0 * x 0 + u 1 * x 1 := by
  simp [dotProduct, Fin.sum_univ_two]

lemma dot_self2 (x : Fin 2 → ℝ) : x ⬝ᵥ x = x 0 ^ 2 + x 1 ^ 2 := by
  rw [dot2]; ring


def D (u v : Fin 2 → ℝ) : ℝ := u 0 * v 1 - u 1 * v 0

lemma tri (bi bj bk : Fin 2 → ℝ) (wi wj wk : ℝ) (hwi : 0 < wi) (hwj : 0 < wj) (hwk : 0 < wk)
    (hs : wi + wj + wk ≤ 1)
    (hid : ∀ x, wi * (bi ⬝ᵥ x) ^ 2 + wj * (bj ⬝ᵥ x) ^ 2 + wk * (bk ⬝ᵥ x) ^ 2 = x ⬝ᵥ x)
    (hi : D bj bk ^ 2 / (wi * (1 - wi)) ≤ D bi bj ^ 2 / (wk * (1 - wk)))
    (hj : D bk bi ^ 2 / (wj * (1 - wj)) ≤ D bi bj ^ 2 / (wk * (1 - wk))) :
    ∀ x, x ⬝ᵥ x ≤ (bi ⬝ᵥ x) ^ 2 + (bj ⬝ᵥ x) ^ 2 := by
  have hA : 0 < wi * (1 - wi) := mul_pos hwi (by linarith)
  have hB : 0 < wj * (1 - wj) := mul_pos hwj (by linarith)
  have hmk : D bi bj ≠ 0 := by
    intro h0
    rw [h0] at hi hj
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at hi hj
    rw [div_le_iff₀ hA, zero_mul] at hi
    rw [div_le_iff₀ hB, zero_mul] at hj
    have h1 : D bj bk = 0 := by nlinarith [sq_nonneg (D bj bk)]
    have h2 : D bk bi = 0 := by nlinarith [sq_nonneg (D bk bi)]
    simp only [D] at h0 h1 h2
    have ei := hid ![-(bi 1), bi 0]
    have ej := hid ![-(bj 1), bj 0]
    have ek := hid ![-(bk 1), bk 0]
    have e1 := hid ![1, 0]
    simp only [dot2, Matrix.cons_val_zero, Matrix.cons_val_one] at ei ej ek e1
    have ti : bi 0 ^ 2 + bi 1 ^ 2 = 0 := by
      rw [show bi 0 * -bi 1 + bi 1 * bi 0 = 0 by ring,
        show bj 0 * -bi 1 + bj 1 * bi 0 = 0 by linear_combination h0,
        show bk 0 * -bi 1 + bk 1 * bi 0 = 0 by linear_combination -h2] at ei
      linear_combination -ei
    have tj : bj 0 ^ 2 + bj 1 ^ 2 = 0 := by
      rw [show bj 0 * -bj 1 + bj 1 * bj 0 = 0 by ring,
        show bi 0 * -bj 1 + bi 1 * bj 0 = 0 by linear_combination -h0,
        show bk 0 * -bj 1 + bk 1 * bj 0 = 0 by linear_combination h1] at ej
      linear_combination -ej
    have tk : bk 0 ^ 2 + bk 1 ^ 2 = 0 := by
      rw [show bk 0 * -bk 1 + bk 1 * bk 0 = 0 by ring,
        show bi 0 * -bk 1 + bi 1 * bk 0 = 0 by linear_combination h2,
        show bj 0 * -bk 1 + bj 1 * bk 0 = 0 by linear_combination -h1] at ek
      linear_combination -ek
    have zi : bi 0 = 0 := by
      have := sq_nonneg (bi 1)
      have := sq_nonneg (bi 0)
      exact (pow_eq_zero_iff two_ne_zero).mp (by linarith)
    have zj : bj 0 = 0 := by
      have := sq_nonneg (bj 1)
      have := sq_nonneg (bj 0)
      exact (pow_eq_zero_iff two_ne_zero).mp (by linarith)
    have zk : bk 0 = 0 := by
      have := sq_nonneg (bk 1)
      have := sq_nonneg (bk 0)
      exact (pow_eq_zero_iff two_ne_zero).mp (by linarith)
    rw [zi, zj, zk] at e1
    norm_num at e1
  intro x
  have hrel : D bj bk * (bi ⬝ᵥ x) + D bk bi * (bj ⬝ᵥ x) + D bi bj * (bk ⬝ᵥ x) = 0 := by
    simp only [D, dot2]; ring
  have h3 := three_ineq wi wj wk _ _ _ _ _ _ hwi hwj hwk hs hrel hmk hi hj
  linear_combination h3 - hid x

lemma small {ι : Type*} [DecidableEq ι] (b : ι → Fin 2 → ℝ) (S : Finset ι) (w : ι → ℝ)
    (hc : S.card ≤ 3) (hpos : ∀ r ∈ S, 0 < w r) (hsum : ∑ r ∈ S, w r ≤ 1)
    (hid : ∀ x, ∑ r ∈ S, w r * (b r ⬝ᵥ x) ^ 2 = x ⬝ᵥ x) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ∀ x, x ⬝ᵥ x ≤ (b i ⬝ᵥ x) ^ 2 + (b j ⬝ᵥ x) ^ 2 := by
  rcases (by omega : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3) with h | h | h | h
  · have hS : S = ∅ := Finset.card_eq_zero.mp h
    have := hid ![1, 0]
    simp [hS] at this
  · obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp h
    exfalso
    have e := hid ![-(b r 1), b r 0]
    have e1 := hid ![1, 0]
    simp only [Finset.sum_singleton, dot2, dot_self2, Matrix.cons_val_zero,
      Matrix.cons_val_one] at e e1
    have h0 : b r 0 = 0 := by nlinarith [sq_nonneg (b r 0), sq_nonneg (b r 1)]
    rw [h0] at e1
    norm_num at e1
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h
    refine ⟨i, by simp, j, by simp, hij, fun x => ?_⟩
    have e := hid x
    rw [Finset.sum_pair hij] at e hsum
    have hi := hpos i (by simp)
    have hj := hpos j (by simp)
    nlinarith [sq_nonneg (b i ⬝ᵥ x), sq_nonneg (b j ⬝ᵥ x)]
  · obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := Finset.card_eq_three.mp h
    have hsum' : ∀ F : ι → ℝ, ∑ r ∈ ({i, j, k} : Finset ι), F r = F i + F j + F k := by
      intro F
      rw [Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk]; ring
    rw [hsum'] at hsum
    simp only [hsum'] at hid
    have hi := hpos i (by simp)
    have hj := hpos j (by simp)
    have hk := hpos k (by simp)
    set fi := D (b j) (b k) ^ 2 / (w i * (1 - w i))
    set fj := D (b k) (b i) ^ 2 / (w j * (1 - w j))
    set fk := D (b i) (b j) ^ 2 / (w k * (1 - w k))
    by_cases hK : fi ≤ fk ∧ fj ≤ fk
    · exact ⟨i, by simp, j, by simp, hij,
        tri (b i) (b j) (b k) (w i) (w j) (w k) hi hj hk hsum hid hK.1 hK.2⟩
    by_cases hI : fj ≤ fi ∧ fk ≤ fi
    · exact ⟨j, by simp, k, by simp, hjk,
        tri (b j) (b k) (b i) (w j) (w k) (w i) hj hk hi (by linarith)
          (fun x => by linarith [hid x]) hI.1 hI.2⟩
    have hJ : fk ≤ fj ∧ fi ≤ fj := by
      constructor
      · by_contra hc; push Not at hc
        rcases le_total fi fk with h1 | h1
        · exact hK ⟨h1, hc.le⟩
        · exact hI ⟨by linarith, h1⟩
      · by_contra hc; push Not at hc
        rcases le_total fi fk with h1 | h1
        · exact hK ⟨h1, by linarith⟩
        · exact hI ⟨hc.le, h1⟩
    exact ⟨k, by simp, i, by simp, hik.symm,
      tri (b k) (b i) (b j) (w k) (w i) (w j) hk hi hj (by linarith)
        (fun x => by linarith [hid x]) hJ.1 hJ.2⟩

/-- The two-dimensional rank-one decomposition lemma behind Theorem 1.1. -/
theorem key {ι : Type*} [DecidableEq ι] (b : ι → Fin 2 → ℝ) :
    ∀ (m : ℕ) (S : Finset ι) (w : ι → ℝ), S.card ≤ m → (∀ r ∈ S, 0 < w r) →
      ∑ r ∈ S, w r ≤ 1 → (∀ x, ∑ r ∈ S, w r * (b r ⬝ᵥ x) ^ 2 = x ⬝ᵥ x) →
      ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ∀ x, x ⬝ᵥ x ≤ (b i ⬝ᵥ x) ^ 2 + (b j ⬝ᵥ x) ^ 2 := by
  intro m
  induction m with
  | zero =>
    intro S w hc _ _ hid
    have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
    have := hid ![1, 0]
    simp [hS] at this
  | succ m ih =>
    intro S w hc hpos hsum hid
    by_cases h4 : 4 ≤ S.card
    · let q : S → (Fin 3 → ℝ) := fun r => ![b r 0 ^ 2, b r 0 * b r 1, b r 1 ^ 2]
      have hnli : ¬ LinearIndependent ℝ q := by
        intro hli
        have := hli.fintype_card_le_finrank
        simp only [Fintype.card_coe, Module.finrank_fin_fun] at this
        omega
      obtain ⟨g, hg, r1, hr1⟩ := Fintype.not_linearIndependent_iff.mp hnli
      let γ0 : ι → ℝ := fun r => if h : r ∈ S then g ⟨r, h⟩ else 0
      have hconv : ∀ F : ι → ℝ, ∑ r ∈ S, γ0 r * F r = ∑ r : S, g r * F r := by
        intro F
        rw [← Finset.sum_coe_sort S]
        refine Finset.sum_congr rfl ?_
        rintro ⟨r, h⟩ _
        simp [γ0, h]
      have hq0 : ∑ r : S, g r * b r 0 ^ 2 = 0 := by
        simpa [q, Finset.sum_apply] using congrFun hg 0
      have hq1 : ∑ r : S, g r * (b r 0 * b r 1) = 0 := by
        simpa [q, Finset.sum_apply] using congrFun hg 1
      have hq2 : ∑ r : S, g r * b r 1 ^ 2 = 0 := by
        simpa [q, Finset.sum_apply] using congrFun hg 2
      have hγq : ∀ x, ∑ r ∈ S, γ0 r * (b r ⬝ᵥ x) ^ 2 = 0 := by
        intro x
        rw [hconv]
        calc ∑ r : S, g r * (b r ⬝ᵥ x) ^ 2
            = x 0 ^ 2 * ∑ r : S, g r * b r 0 ^ 2 + 2 * x 0 * x 1 * ∑ r : S, g r * (b r 0 * b r 1)
              + x 1 ^ 2 * ∑ r : S, g r * b r 1 ^ 2 := by
              simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [dot2]; ring
          _ = 0 := by rw [hq0, hq1, hq2]; ring
      obtain ⟨γ, hγ, hγsum, hγne⟩ : ∃ γ : ι → ℝ, (∀ x, ∑ r ∈ S, γ r * (b r ⬝ᵥ x) ^ 2 = 0) ∧
          ∑ r ∈ S, γ r ≤ 0 ∧ ∃ r ∈ S, γ r ≠ 0 := by
        by_cases hs : ∑ r ∈ S, γ0 r ≤ 0
        · exact ⟨γ0, hγq, hs, r1, r1.2, by simp [γ0, hr1]⟩
        · refine ⟨fun r => -γ0 r, ?_, ?_, r1, r1.2, by simp [γ0, hr1]⟩
          · intro x
            simp only [neg_mul, Finset.sum_neg_distrib, hγq x, neg_zero]
          · simp only [Finset.sum_neg_distrib]
            linarith
      have hneg : ∃ r ∈ S, γ r < 0 := by
        by_contra hcon
        push Not at hcon
        obtain ⟨r, hr, hr0⟩ := hγne
        have : 0 < ∑ r ∈ S, γ r :=
          Finset.sum_pos' hcon ⟨r, hr, lt_of_le_of_ne (hcon r hr) (Ne.symm hr0)⟩
        linarith
      set T := S.filter (fun r => γ r < 0) with hTdef
      have hT : T.Nonempty := by
        obtain ⟨r, hr, h⟩ := hneg
        exact ⟨r, by simp [T, hr, h]⟩
      obtain ⟨r0, hr0T, hmin⟩ := T.exists_min_image (fun r => w r / (-γ r)) hT
      have hr0S : r0 ∈ S := (Finset.mem_filter.mp hr0T).1
      have hr0g : γ r0 < 0 := (Finset.mem_filter.mp hr0T).2
      set θ := w r0 / (-γ r0) with hθdef
      have hθ : 0 < θ := div_pos (hpos r0 hr0S) (by linarith)
      set w' : ι → ℝ := fun r => w r + θ * γ r with hw'def
      have hw'nn : ∀ r ∈ S, 0 ≤ w' r := by
        intro r hr
        by_cases hgr : γ r < 0
        · have := hmin r (by simp [T, hr, hgr])
          rw [le_div_iff₀ (by linarith)] at this
          simp only [w']
          linarith
        · push Not at hgr
          simp only [w']
          have := hpos r hr
          nlinarith
      have hw'0 : w' r0 = 0 := by
        have hne : γ r0 ≠ 0 := hr0g.ne
        simp only [w', θ]
        rw [show w r0 / -γ r0 * γ r0 = -w r0 by
          rw [div_mul_eq_mul_div, div_eq_iff (neg_ne_zero.mpr hne)]; ring]
        ring
      set S' := S.filter (fun r => 0 < w' r) with hS'def
      have hsub : S' ⊆ S := Finset.filter_subset _ _
      have hr0n : r0 ∉ S' := by simp [S', hw'0]
      have hcard : S'.card < S.card := Finset.card_lt_card ⟨hsub, fun h => hr0n (h hr0S)⟩
      have hsumeq : ∀ F : ι → ℝ, ∑ r ∈ S', w' r * F r = ∑ r ∈ S, w' r * F r := by
        intro F
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun r hr => ?_
        split_ifs with h
        · rfl
        · have : w' r = 0 := le_antisymm (not_lt.mp h) (hw'nn r hr)
          simp [this]
      have hs1 : ∑ r ∈ S', w' r ≤ 1 := by
        have := hsumeq (fun _ => 1)
        simp only [mul_one] at this
        rw [this]
        simp only [w', Finset.sum_add_distrib, ← Finset.mul_sum]
        nlinarith
      have hs2 : ∀ x, ∑ r ∈ S', w' r * (b r ⬝ᵥ x) ^ 2 = x ⬝ᵥ x := by
        intro x
        rw [hsumeq]
        simp only [w', add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hγ x, hid x]
        ring
      obtain ⟨i, hi, j, hj, hij, hx⟩ := ih S' w' (by omega)
        (fun r hr => (Finset.mem_filter.mp hr).2) hs1 hs2
      exact ⟨i, hsub hi, j, hsub hj, hij, hx⟩
    · exact small b S w (by omega) hpos hsum hid


open scoped Matrix.Norms.L2Operator

lemma bridge (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ y : Fin 2 → ℝ, (M *ᵥ y) ⬝ᵥ (M *ᵥ y) ≤ c ^ 2 * (y ⬝ᵥ y)) : ‖M‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun y => ?_
  have h1 : ‖((toEuclideanLin.trans LinearMap.toContinuousLinearMap) M) y‖ ^ 2 ≤ (c * ‖y‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq]
    have := h y.ofLp
    simpa [dot_self2, Fin.sum_univ_two, sq] using this
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h1

lemma rows_sum {n : ℕ} (U : Matrix (Fin n) (Fin 2) ℝ) (hU : Uᵀ * U = 1) (x : Fin 2 → ℝ) :
    ∑ r, (U r ⬝ᵥ x) ^ 2 = x ⬝ᵥ x := by
  have e : ∑ r, (U r ⬝ᵥ x) ^ 2 = (U *ᵥ x) ⬝ᵥ (U *ᵥ x) := by
    simp [dotProduct, mulVec, sq]
  rw [e]
  calc (U *ᵥ x) ⬝ᵥ (U *ᵥ x) = (x ᵥ* Uᵀ) ⬝ᵥ (U *ᵥ x) := by rw [vecMul_transpose]
    _ = x ⬝ᵥ (Uᵀ *ᵥ (U *ᵥ x)) := (dotProduct_mulVec _ _ _).symm
    _ = x ⬝ᵥ x := by rw [mulVec_mulVec, hU, one_mulVec]

lemma pair {n : ℕ} (U : Matrix (Fin n) (Fin 2) ℝ) (hU : Uᵀ * U = 1) (w : Fin n → ℝ)
    (hw : ∀ r, 0 < w r) (hs : ∑ r, w r ≤ 1) :
    ∃ i j : Fin n, i < j ∧ ∀ x, x ⬝ᵥ x ≤ (U i ⬝ᵥ x) ^ 2 / w i + (U j ⬝ᵥ x) ^ 2 / w j := by
  set b : Fin n → Fin 2 → ℝ := fun r => (√(w r))⁻¹ • U r
  have hb : ∀ r x, (b r ⬝ᵥ x) ^ 2 = (U r ⬝ᵥ x) ^ 2 / w r := by
    intro r x
    simp only [b, smul_dotProduct, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt (hw r).le]
    ring
  obtain ⟨i, -, j, -, hij, hx⟩ := key b _ Finset.univ w le_rfl (fun r _ => hw r) hs (by
    intro x
    rw [← rows_sum U hU x]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hb]
    field_simp [(hw r).ne'])
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i, j, h, fun x => by rw [← hb, ← hb]; exact hx x⟩
  · exact ⟨j, i, h, fun x => by rw [← hb, ← hb, add_comm]; exact hx x⟩

lemma sub_mulVec {n : ℕ} (U : Matrix (Fin n) (Fin 2) ℝ) (i j : Fin n) (x : Fin 2 → ℝ) :
    (U.submatrix ![i, j] id *ᵥ x) 0 = U i ⬝ᵥ x ∧ (U.submatrix ![i, j] id *ᵥ x) 1 = U j ⬝ᵥ x :=
  ⟨rfl, rfl⟩

lemma unit_of {n : ℕ} (U : Matrix (Fin n) (Fin 2) ℝ) (i j : Fin n) (c d : ℝ)
    (hx : ∀ x, x ⬝ᵥ x ≤ c * (U i ⬝ᵥ x) ^ 2 + d * (U j ⬝ᵥ x) ^ 2) :
    IsUnit (U.submatrix ![i, j] id).det := by
  rw [isUnit_iff_ne_zero]
  intro h
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have h1 := hx v
  have e0 := congrFun hv 0
  have e1 := congrFun hv 1
  rw [(sub_mulVec U i j v).1] at e0
  rw [(sub_mulVec U i j v).2] at e1
  simp only [Pi.zero_apply] at e0 e1
  rw [e0, e1, dot_self2] at h1
  apply hv0
  ext t
  fin_cases t <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

theorem main_proof :
    (∀ n : ℕ, 2 ≤ n → ∀ U : Matrix (Fin n) (Fin 2) ℝ, Uᵀ * U = 1 →
      ∀ w : Fin n → ℝ, (∀ r, 0 < w r ∧ w r < 1) → ∑ r, w r ≤ 1 →
      ∃ i j : Fin n, i < j ∧ IsUnit (U.submatrix ![i, j] id) ∧
        ‖(U.submatrix ![i, j] id)⁻¹ * diagonal ![√(w i), √(w j)]‖ ≤ 1) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ U : Matrix (Fin n) (Fin 2) ℝ, Uᵀ * U = 1 →
      ∃ i j : Fin n, i < j ∧ IsUnit (U.submatrix ![i, j] id) ∧
        ‖(U.submatrix ![i, j] id)⁻¹‖ ≤ √n) := by
  constructor
  · intro n _ U hU w hw hs
    obtain ⟨i, j, hij, hx⟩ := pair U hU w (fun r => (hw r).1) hs
    have hwi := (hw i).1
    have hwj := (hw j).1
    have hx' : ∀ x, x ⬝ᵥ x ≤ (w i)⁻¹ * (U i ⬝ᵥ x) ^ 2 + (w j)⁻¹ * (U j ⬝ᵥ x) ^ 2 := by
      intro x; have := hx x; rw [div_eq_inv_mul, div_eq_inv_mul] at this; exact this
    have hdet := unit_of U i j _ _ hx'
    set A := U.submatrix ![i, j] id
    refine ⟨i, j, hij, (Matrix.isUnit_iff_isUnit_det A).mpr hdet, ?_⟩
    apply bridge _ 1 zero_le_one
    intro y
    set v := (A⁻¹ * diagonal ![√(w i), √(w j)]) *ᵥ y
    have hAv : A *ᵥ v = diagonal ![√(w i), √(w j)] *ᵥ y := by
      simp only [v, mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hdet,
        Matrix.one_mul]
    have h0 : U i ⬝ᵥ v = √(w i) * y 0 := by
      rw [← (sub_mulVec U i j v).1]
      change (A *ᵥ v) 0 = _
      rw [hAv, mulVec_diagonal]; rfl
    have h1 : U j ⬝ᵥ v = √(w j) * y 1 := by
      rw [← (sub_mulVec U i j v).2]
      change (A *ᵥ v) 1 = _
      rw [hAv, mulVec_diagonal]; rfl
    have := hx v
    rw [h0, h1, mul_pow, mul_pow, Real.sq_sqrt hwi.le, Real.sq_sqrt hwj.le] at this
    rw [one_pow, one_mul, dot_self2 y]
    have e1 : w i * y 0 ^ 2 / w i = y 0 ^ 2 := by field_simp
    have e2 : w j * y 1 ^ 2 / w j = y 1 ^ 2 := by field_simp
    linarith
  · intro n hn U hU
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    obtain ⟨i, j, hij, hx⟩ := pair U hU (fun _ => 1 / (n : ℝ)) (fun _ => by positivity)
      (by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; field_simp; rfl)
    have hx' : ∀ x, x ⬝ᵥ x ≤ (n : ℝ) * (U i ⬝ᵥ x) ^ 2 + (n : ℝ) * (U j ⬝ᵥ x) ^ 2 := by
      intro x; have := hx x; simp only [one_div, div_inv_eq_mul] at this; linarith
    have hdet := unit_of U i j _ _ hx'
    set A := U.submatrix ![i, j] id
    refine ⟨i, j, hij, (Matrix.isUnit_iff_isUnit_det A).mpr hdet, ?_⟩
    apply bridge _ _ (Real.sqrt_nonneg _)
    intro y
    set v := A⁻¹ *ᵥ y
    have hAv : A *ᵥ v = y := by
      simp only [v, mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, one_mulVec]
    have h0 : U i ⬝ᵥ v = y 0 := by
      rw [← (sub_mulVec U i j v).1]; change (A *ᵥ v) 0 = _; rw [hAv]
    have h1 : U j ⬝ᵥ v = y 1 := by
      rw [← (sub_mulVec U i j v).2]; change (A *ᵥ v) 1 = _; rw [hAv]
    have := hx' v
    rw [h0, h1] at this
    rw [Real.sq_sqrt hn0.le, dot_self2 y]
    linarith

end OMA.P_arxiv_2611_34506

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_34506.main :=
  OMA.P_arxiv_2611_34506.main_proof
