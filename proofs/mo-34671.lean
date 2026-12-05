import OMAStatements.S_mo_34671
/- References:
Gerald Edgar, A calculus question related to quantization dimension, 2010, https://mathoverflow.net/questions/34671
Open Math Agents, proofs/mo-477402.lean, 2026, https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-477402.lean
-/
open Real Filter Set
open scoped Topology

namespace QuantDim
noncomputable def weight (p s r q : ℝ) := exp ((log p + r * log s) * q)
noncomputable def pressure (p s P S : ℝ) (z : ℝ × ℝ) :=
  weight p s z.1 z.2 + weight P S z.1 z.2

lemma power_eq {p s : ℝ} (hp : 0 < p) (hs : 0 < s) (r q : ℝ) :
    (p * s ^ r) ^ q = weight p s r q := by
  rw [Real.rpow_def_of_pos (mul_pos hp (Real.rpow_pos_of_pos hs _)), Real.log_mul hp.ne'
    (Real.rpow_pos_of_pos hs _).ne', Real.log_rpow hs]
  unfold weight
  ring_nf

lemma logbase_neg {p s r : ℝ} (hp : 0 < p) (hp' : p < 1) (hs : 0 < s)
    (hs' : s < 1) (hr : 0 < r) : log p + r * log s < 0 :=
  add_neg (log_neg hp hp') (mul_neg_of_pos_of_neg hr (log_neg hs hs'))

lemma roots {p s P S r : ℝ} (hp : 0 < p) (hP : 0 < P) (hs : 0 < s)
    (hS : 0 < S) (hs' : s < 1) (hS' : S < 1) (hpP : p + P=1) (hr : 0 < r) :
    ∃ q ∈ Ioo (0:ℝ) 1, pressure p s P S (r, q) = 1 ∧
      ∀ t, pressure p s P S (r, t) = 1 → t=q := by
  let f := fun q => pressure p s P S (r, q)
  have hl := logbase_neg hp (by linarith : p < 1) hs hs' hr
  have hL := logbase_neg hP (by linarith : P < 1) hS hS' hr
  have hdec : StrictAnti f := by
    intro a b hab
    apply add_lt_add <;> apply exp_lt_exp.mpr
    · exact mul_lt_mul_of_neg_left hab hl
    · exact mul_lt_mul_of_neg_left hab hL
  have h0 : 1 < f 0 := by norm_num [f, pressure, weight]
  have h1 : f 1 < 1 := by
    have hterm (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hy' : y < 1) :
        weight x y r 1 < x := by
      unfold weight
      rw [mul_one, ← exp_log hx]
      apply exp_lt_exp.mpr
      rw [Real.log_exp]
      linarith [mul_neg_of_pos_of_neg hr (log_neg hy hy')]
    calc
      f 1 < p + P := add_lt_add (hterm p s hp hs hs') (hterm P S hP hS hS')
      _ = 1 := hpP
  have hc : Continuous f := by unfold f pressure weight; fun_prop
  obtain ⟨q, hq, he⟩ := intermediate_value_Icc' (f := f) zero_le_one hc.continuousOn ⟨h1.le, h0.le⟩
  refine ⟨q, ⟨lt_of_le_of_ne hq.1 ?_, lt_of_le_of_ne hq.2 ?_⟩, he, fun t ht => hdec.injective (ht.trans he.symm)⟩
  · rintro rfl; linarith
  · rintro rfl; linarith

lemma entropy_term {p w : ℝ} (hp : 0 < p) (hw : 0 < w) :
    w * (log p - log w) ≤ p - w := by
  rw [← log_div hp.ne' hw.ne']
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hp hw)) hw.le
  calc
    _ ≤ w * (p / w - 1) := h
    _ = p - w := by field_simp


lemma root_deriv {F : ℝ × ℝ → ℝ} {Q : ℝ → ℝ} {r A B : ℝ}
    (hF : ContDiff ℝ 1 F) (hB : B ≠ 0)
    (hA' : HasDerivAt (fun x => F (x, Q r)) A r)
    (hB' : HasDerivAt (fun t => F (r, t)) B (Q r))
    (huniq : ∀ᶠ x in 𝓝 r, ∀ t, F (x, t) = F (r, Q r) → t = Q x) :
    HasDerivAt Q (-A / B) r := by
  let L := fderiv ℝ F (r, Q r)
  have hf : HasStrictFDerivAt F L (r, Q r) := hF.contDiffAt.hasStrictFDerivAt (by norm_num)
  have hL : L ∘L ContinuousLinearMap.inr ℝ ℝ ℝ = B • ContinuousLinearMap.id ℝ ℝ := by
    have h := (hf.hasFDerivAt.comp (Q r) (hasFDerivAt_prodMk_right (𝕜 := ℝ) r (Q r))).unique hB'.hasFDerivAt
    convert h using 1
    ext
    simp [mul_comm]
  have hL1 : L ∘L ContinuousLinearMap.inl ℝ ℝ ℝ = A • ContinuousLinearMap.id ℝ ℝ := by
    have h := (hf.hasFDerivAt.comp r (hasFDerivAt_prodMk_left (𝕜 := ℝ) r (Q r))).unique hA'.hasFDerivAt
    convert h using 1
    ext
    simp [mul_comm]
  have hi : (B • ContinuousLinearMap.id ℝ ℝ) ∘L (B⁻¹ • ContinuousLinearMap.id ℝ ℝ) =
      ContinuousLinearMap.id ℝ ℝ := by ext; simp [hB]
  have hj : (B⁻¹ • ContinuousLinearMap.id ℝ ℝ) ∘L (B • ContinuousLinearMap.id ℝ ℝ) =
      ContinuousLinearMap.id ℝ ℝ := by ext; simp [hB]
  have hinv : (L ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    rw [hL]
    exact ContinuousLinearMap.IsInvertible.of_inverse hi hj
  let ψ := hf.implicitFunctionOfProdDomain hinv
  have hd : HasDerivAt ψ (-A / B) r := by
    have hd := (hf.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv).hasFDerivAt.hasDerivAt
    rw [hL, hL1, ContinuousLinearMap.inverse_eq hi hj] at hd
    simpa [ψ, div_eq_mul_inv, mul_comm] using hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [huniq, hf.eventually_apply_implicitFunctionOfProdDomain hinv] with x hu hx
  exact (hu _ hx).symm

end QuantDim

open QuantDim

theorem OMA.solution : type_of% @OMA.S_mo_34671.main := by
  classical
  intro s S p P hs hs' hS hS' hp hP hpP
  have hex (r : ℝ) : ∃ q : ℝ, 0 < r → q ∈ Ioo (0:ℝ) 1 ∧ pressure p s P S (r, q) = 1 ∧
      ∀ t, pressure p s P S (r, t) = 1 → t = q := by
    by_cases h : 0 < r
    · obtain ⟨q, hq⟩ := roots hp hP hs hS hs' hS' hpP h
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun hr => (h hr).elim⟩
  choose Q hQ using hex
  let D := fun r => r * Q r / (1 - Q r)
  have alg (r d : ℝ) (hr : 0 < r) (hd : 0 < d) :
      r * (d / (r + d)) / (1 - d / (r + d)) = d := by
    have hn : r + d ≠ 0 := by positivity
    have hn' : 1 - d / (r + d) ≠ 0 := (sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))).ne'
    apply (div_eq_iff hn').mpr
    field_simp [hn]
    ring
  refine ⟨D, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨⟨hq0, hq1⟩, he, _⟩ := hQ r hr
    have hden := sub_pos.mpr hq1
    have hd : 0 < D r := div_pos (mul_pos hr hq0) hden
    refine ⟨hd, ?_⟩
    have heq : D r / (r + D r) = Q r := by
      apply (div_eq_iff (by positivity : r + D r ≠ 0)).mpr
      dsimp [D]
      field_simp
      ring
    rw [heq, power_eq hp hs, power_eq hP hS]
    exact he
  · intro r hr d hd he
    rw [power_eq hp hs, power_eq hP hS] at he
    have hq := (hQ r hr).2.2 _ he
    change d = r * Q r / (1 - Q r)
    rw [← hq, alg r d hr hd]
  · intro r hr
    obtain ⟨⟨hq0, hq1⟩, he, _⟩ := hQ r hr
    let q := Q r
    let w := weight p s r q
    let W := weight P S r q
    let b := log p + r * log s
    let c := log P + r * log S
    let A := w * (log s * q) + W * (log S * q)
    let B := w * b + W * c
    have hw : 0 < w := exp_pos _
    have hW : 0 < W := exp_pos _
    have hb : b < 0 := logbase_neg hp (by linarith) hs hs' hr
    have hc : c < 0 := logbase_neg hP (by linarith) hS hS' hr
    have hB : B < 0 := add_neg (mul_neg_of_pos_of_neg hw hb) (mul_neg_of_pos_of_neg hW hc)
    have dwx (p s : ℝ) : HasDerivAt (fun x => weight p s x q)
        (weight p s r q * (log s * q)) r := by
      simpa [weight] using ((((hasDerivAt_id' r).mul_const (log s)).const_add (log p)).mul_const q).exp
    have dwt (p s : ℝ) : HasDerivAt (fun t => weight p s r t)
        (weight p s r q * (log p + r * log s)) q := by
      simpa [weight] using (((hasDerivAt_id' q).const_mul (log p + r * log s)).exp)
    have hQ' : HasDerivAt Q (-A / B) r := by
      apply root_deriv (F := pressure p s P S)
      · unfold pressure weight; fun_prop
      · exact hB.ne
      · exact (dwx p s).add (dwx P S)
      · exact (dwt p s).add (dwt P S)
      · filter_upwards [Ioi_mem_nhds hr] with x hx
        intro t ht
        exact (hQ x hx).2.2 t (ht.trans he)
    have hden : 0 < 1 - q := sub_pos.mpr hq1
    have hd := ((hasDerivAt_id' r).mul hQ').div ((hasDerivAt_const r (1:ℝ)).sub hQ') hden.ne'
    refine ⟨hd.differentiableAt, ?_⟩
    change 0 ≤ deriv ((fun x : ℝ => x) * Q / ((fun _ : ℝ => (1:ℝ)) - Q)) r
    rw [hd.deriv]
    apply div_nonneg _ (sq_nonneg _)
    change 0 ≤ (1 * q + r * (-A / B)) * (1 - q) - r * q * (0 - -A / B)
    have hlog : log w = b * q := log_exp _
    have hLog : log W = c * q := log_exp _
    have hwW : w + W=1 := he
    have ent := add_le_add (entropy_term hp hw) (entropy_term hP hW)
    rw [hlog, hLog] at ent
    have ent' : w * (log p - b * q) + W * (log P - c * q) ≤ 0 := by linarith
    have hn : q * (1 - q) * B - r * A ≤ 0 := by
      calc
        _ = q * (w * (log p - b * q) + W * (log P - c * q)) := by dsimp [B, A, b, c]; ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq0.le ent'
    calc
      0 ≤ (q * (1 - q) * B - r * A) / B := div_nonneg_of_nonpos hn hB.le
      _ = _ := by field_simp [hB.ne]; ring
