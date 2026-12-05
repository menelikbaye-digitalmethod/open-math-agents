import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H1_R1_H3_R1

/-! Four translates of a triangular partition localize the character coordinate. -/

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R3.H1.R4.H1.R1.H3.R1.H4: hypothesis H4 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R3.H1.R4.H1.R1.H3.R1
-- Credit: @asieke
-- H4 := let A := fun (s N : ℕ) [NeZero N] (p : ℝ) (v : ZMod N → ℝ) =>   ∃ (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i) ℝ)     (b : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, w i ∈ Icc 1 s) ∧     (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧     (∀ z, b z ∈ Icc 0 1) ∧ (∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L b ∧     d + log (2+L) ≤ p ∧ ∀ u, v u = ∑' z : Fin d → ℤ, b fun i => z i - aeval       (Sum.elim (fun _ => (u.val : ℝ)) fun j => (z (j.castLE i.2.le) : ℝ)) (P i)  ∀ s ≥ 1, ∃ K : ℕ, 2 ≤ K ∧ ∀ (N : ℕ) [NeZero N] (q : ℝ), 13 ≤ q →  ∀ v, A s N q v → ∀ (c : AddChar (ZMod N) ℂ) (t : Bool × Bool) (F : ZMod N → ℝ),  let m := fun u => (1+(if t.2 then 1 else -1)*(if t.1 then (c u).re else (c u).im))/2  exp (-q) ≤ (𝔼 u, F u*m u*v u) →  ∃ g, A s N ((q+2)^K) g ∧ exp (-((q+2)^K)) ≤ 𝔼 u, F u*g u

open Real Set MvPolynomial
open scoped NNReal BigOperators

namespace Mask142

def hat (x : ℝ) : ℝ := max 0 (1 - 4 * |x|)

lemma hat_range (x : ℝ) : hat x ∈ Icc 0 1 := by
  exact ⟨le_max_left .., max_le zero_le_one (by linarith [abs_nonneg x])⟩

lemma hat_small {x : ℝ} (h : hat x ≠ 0) : |x| < 1/4 := by
  by_contra! hh
  exact h (max_eq_left (by linarith))

lemma hat_dist (x y : ℝ) : |hat x - hat y| ≤ 4 * |x-y| := by
  have h := abs_abs_sub_abs_le_abs_sub x y
  unfold hat
  rcases le_total 0 (1-4*|x|) with hx | hx <;>
    rcases le_total 0 (1-4*|y|) with hy | hy <;>
    simp [hx, hy] <;>
    exact abs_le.mpr ⟨by linarith [(abs_le.mp h).1, (abs_le.mp h).2, abs_nonneg (x-y)],
      by linarith [(abs_le.mp h).1, (abs_le.mp h).2, abs_nonneg (x-y)]⟩

lemma hat_unique {x : ℝ} {j n : ℤ} (hj : hat (j-x) ≠ 0) (hn : hat (n-x) ≠ 0) : j = n := by
  have hj' := abs_lt.mp (hat_small hj)
  have hn' := abs_lt.mp (hat_small hn)
  have h₁ : (j : ℝ) < n+1 := by linarith
  have h₂ : (n : ℝ) < j+1 := by linarith
  norm_cast at h₁ h₂
  omega

lemma hat_partition (x : ℝ) :
    ∑ k : Fin 4, ∑' j : ℤ, hat ((j:ℝ) - (x - (k:ℕ)/4)) = 1 := by
  classical
  let f (n : ℤ) := hat ((n:ℝ)/4-x)
  let n := ⌊4*x⌋
  have hlo : (n:ℝ) ≤ 4*x := Int.floor_le _
  have hhi : 4*x < (n:ℝ)+1 := Int.lt_floor_add_one _
  let S : Finset ℤ := {n, n+1}
  have hzero (m : ℤ) (hm : m ∉ S) : f m = 0 := by
    by_contra h
    have ha := abs_lt.mp (hat_small h)
    have h₁ : (n:ℝ)-1 < m := by linarith
    have h₂ : (m:ℝ) < n+2 := by linarith
    norm_cast at h₁ h₂
    simp [S] at hm
    omega
  have hf : HasSum f 1 := by
    have hn : n ≠ n+1 := by omega
    convert hasSum_sum_of_ne_finset_zero (L := .unconditional _) (s := S) hzero using 1
    simp only [S, hn, Finset.mem_singleton, not_false_eq_true, Finset.sum_insert,
      Finset.sum_singleton, f, hat, Int.cast_add, Int.cast_one]
    rw [abs_of_nonpos (by linarith : (n:ℝ)/4-x ≤ 0),
      abs_of_nonneg (by linarith : 0 ≤ ((n:ℝ)+1)/4-x),
      max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  let e := (Equiv.prodComm (Fin 4) ℤ).trans (Int.divModEquiv 4).symm
  have he := e.hasSum_iff.mpr hf
  have he' : HasSum (fun p : Fin 4 × ℤ => hat ((p.2:ℝ) - (x - (p.1:ℕ)/4))) 1 := by
    convert he using 1
    funext p
    dsimp [e, f, Int.divModEquiv]
    push_cast
    congr 1
    ring
  simpa only [tsum_fintype] using (he'.prod_fiberwise fun k => (he'.summable.prod_factor k).hasSum).tsum_eq

noncomputable def wave (t : Bool × Bool) (x : ℝ) : ℝ :=
  (1 + (if t.2 then 1 else -1) * (if t.1 then cos (2*π*x) else sin (2*π*x))) / 2

lemma wave_range (t : Bool × Bool) (x : ℝ) : wave t x ∈ Icc 0 1 := by
  obtain ⟨a,b⟩ := t
  cases a <;> cases b <;> simp [wave] <;>
    constructor <;> linarith [neg_one_le_cos (2*π*x),cos_le_one (2*π*x),
      neg_one_le_sin (2*π*x),sin_le_one (2*π*x)]

lemma wave_period (t : Bool × Bool) (x : ℝ) (j : ℤ) : wave t (x-j) = wave t x := by
  simp [wave, show 2*π*(x-j) = 2*π*x - j*(2*π) by ring,
    cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]

lemma wave_dist (t : Bool × Bool) (x y : ℝ) : |wave t x - wave t y| ≤ 4 * |x-y| := by
  have h : |2*π*x-2*π*y| ≤ 8 * |x-y| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*π)]
    exact mul_le_mul_of_nonneg_right (by linarith [pi_lt_four]) (abs_nonneg _)
  have hc := abs_le.mp ((abs_cos_sub_cos_le _ _).trans h)
  have hs := abs_le.mp ((abs_sin_sub_sin_le _ _).trans h)
  obtain ⟨a,b⟩ := t
  cases a <;> cases b <;> simp only [wave, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul]
    <;> apply abs_le.mpr <;> constructor <;> linarith

lemma char_wave {N : ℕ} [NeZero N] (c : AddChar (ZMod N) ℂ) :
    ∃ α : ℝ, ∀ t : Bool × Bool, ∀ u : ZMod N,
      wave t (α * u.val) =
        (1+(if t.2 then 1 else -1)*(if t.1 then (c u).re else (c u).im))/2 := by
  let θ := (c 1).arg
  refine ⟨θ / (2*π), fun t u => ?_⟩
  have hone : Complex.exp ((θ:ℂ)*Complex.I) = c 1 := by
    simpa [θ] using Complex.norm_mul_exp_arg_mul_I (c 1)
  have hu : c u = Complex.exp (((θ * u.val : ℝ):ℂ)*Complex.I) := by
    calc
      c u = c (u.val • (1:ZMod N)) := by simp
      _ = (c 1)^u.val := c.map_nsmul_eq_pow ..
      _ = _ := by rw [← hone, ← Complex.exp_nat_mul]; push_cast; congr 1; ring
  rw [hu]
  have hθ : 2*π*(θ/(2*π)*u.val) = θ*u.val := by field_simp
  unfold wave
  simp only [hθ, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]


lemma mul_range {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) : a*b ∈ Icc 0 1 :=
  ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩

lemma mul_dist {a b c d : ℝ} (hb : b ∈ Icc 0 1) (hc : c ∈ Icc 0 1) :
    |a*b-c*d| ≤ |a-c| + |b-d| := by
  calc
    _ = |(a-c)*b+c*(b-d)| := by congr 1; ring
    _ ≤ |(a-c)*b|+|c*(b-d)| := abs_add_le ..
    _ ≤ _ := by
      rw [abs_mul, abs_mul, abs_of_nonneg hb.1, abs_of_nonneg hc.1]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hb.2)
        (mul_le_of_le_one_left (abs_nonneg _) hc.2)

abbrev Row (d : ℕ) := (i : Fin d) → MvPolynomial (Unit ⊕ Fin i) ℝ

def weights {d : ℕ} (w : Fin d → ℕ) (i : Fin d) : Unit ⊕ Fin i → ℕ :=
  Sum.elim 1 fun j => w (j.castLE i.2.le)

def good {d : ℕ} (w : Fin d → ℕ) (P : Row d) :=
  ∀ i, P i ∈ restrictSupport ℝ {m | m.weight (weights w i) ≤ w i}

def incl (n : ℕ) : Unit ⊕ Fin n → Unit ⊕ Fin (n+1) := Sum.map id Fin.succ

noncomputable def rows {d : ℕ} (P : Row d) (α a : ℝ) : Row (d+1) :=
  Fin.cases (C α * X (Sum.inl ()) - C a) (fun i => rename (incl i) (P i))

lemma rows_good {d : ℕ} (w : Fin d → ℕ) (P : Row d) (hp : good w P) (α a : ℝ) :
    good (Fin.cons 1 w) (rows P α a) := by
  classical
  intro i
  cases i using Fin.cases with
  | zero =>
    change C α * X (Sum.inl ()) - C a ∈ _
    apply Submodule.sub_mem
    · rw [C_mul_X_eq_monomial, monomial_mem_restrictSupport]
      left
      change (Finsupp.single (Sum.inl ()) 1).weight (weights (Fin.cons 1 w) 0) ≤ 1
      rw [Finsupp.weight_single]
      simp [weights]
    · change monomial 0 a ∈ _
      rw [monomial_mem_restrictSupport]
      left
      exact (map_zero _).le.trans (Nat.zero_le _)
  | succ i =>
    change rename (incl i) (P i) ∈ _
    have hinj : Function.Injective (incl i) := Sum.map_injective.mpr ⟨Function.injective_id, Fin.succ_injective _⟩
    rw [mem_restrictSupport_iff, support_rename_of_injective hinj]
    intro m hm
    obtain ⟨m, hm', rfl⟩ := Finset.mem_image.mp hm
    have h := ((mem_restrictSupport_iff ℝ).mp (hp i)) hm'
    change m.weight (weights w i) ≤ w i at h
    change (Finsupp.mapDomain (incl i) m).weight (weights (Fin.cons 1 w) i.succ) ≤ w i
    have he : weights (Fin.cons 1 w) i.succ ∘ incl i = weights w i := by
      funext j
      cases j <;> rfl
    simpa [Finsupp.weight, he] using h

noncomputable def residual {d : ℕ} (P : Row d) (u : ℝ) (z : Fin d → ℤ) (i : Fin d) : ℝ :=
  z i - aeval (Sum.elim (fun _ => u) fun j => (z (j.castLE i.2.le) : ℝ)) (P i)

lemma residual_zero {d : ℕ} (P : Row d) (α a u : ℝ) (z : Fin (d+1) → ℤ) :
    residual (rows P α a) u z 0 = z 0 - (α*u-a) := by
  unfold residual
  rw [show rows P α a 0 = C α * X (Sum.inl ()) - C a from rfl, map_sub, map_mul, aeval_X, aeval_C, aeval_C]
  rfl

lemma residual_succ {d : ℕ} (P : Row d) (α a u : ℝ) (z : Fin (d+1) → ℤ) (i : Fin d) :
    residual (rows P α a) u z i.succ = residual P u (Fin.tail z) i := by
  simp only [residual, rows, Fin.cases_succ, aeval_rename]
  congr 3
  funext j
  cases j <;> rfl

noncomputable def obs {d : ℕ} (b : (Fin d → ℝ) → ℝ) (t : Bool × Bool) (a : ℝ)
    (z : Fin (d+1) → ℝ) : ℝ :=
  (hat (z 0) * wave t (a - z 0)) * b (Fin.tail z)

lemma obs_range {d : ℕ} (b : (Fin d → ℝ) → ℝ) (hb : ∀ z, b z ∈ Icc 0 1)
    (t : Bool × Bool) (a : ℝ) (z : Fin (d+1) → ℝ) : obs b t a z ∈ Icc 0 1 :=
  mul_range (mul_range (hat_range _) (wave_range ..)) (hb _)

lemma obs_small {d : ℕ} (b : (Fin d → ℝ) → ℝ)
    (hb : ∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 1/4)
    (t : Bool × Bool) (a : ℝ) (z : Fin (d+1) → ℝ) (hz : obs b t a z ≠ 0)
    (i : Fin (d+1)) : |z i| ≤ 1/4 := by
  change _ * _ ≠ 0 at hz
  rcases mul_ne_zero_iff.mp hz with ⟨hm, hb'⟩
  cases i using Fin.cases with
  | zero => exact (hat_small (mul_ne_zero_iff.mp hm).1).le
  | succ i => exact hb _ hb' i

lemma obs_lip {d : ℕ} (b : (Fin d → ℝ) → ℝ) (hb : ∀ z, b z ∈ Icc 0 1)
    (L : ℝ≥0) (hl : LipschitzWith L b) (t : Bool × Bool) (a : ℝ) :
    LipschitzWith (L+8) (obs b t a) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have htail : dist (Fin.tail x) (Fin.tail y) ≤ dist x y :=
    (dist_pi_le_iff dist_nonneg).mpr fun i => dist_le_pi_dist x y i.succ
  have h0 : |x 0-y 0| ≤ dist x y := dist_le_pi_dist x y 0
  have h1 := hat_dist (x 0) (y 0)
  have h2 := wave_dist t (a-x 0) (a-y 0)
  rw [show a-x 0-(a-y 0) = -(x 0-y 0) by ring, abs_neg] at h2
  have h3 := @mul_dist (hat (x 0)) _ _ (wave t (a-y 0)) (wave_range t (a-x 0)) (hat_range (y 0))
  have h4 := @mul_dist (hat (x 0)*wave t (a-x 0)) _ _ (b (Fin.tail y))
    (hb (Fin.tail x)) (mul_range (hat_range (y 0)) (wave_range t (a-y 0)))
  have h5 := (hl.dist_le_mul (Fin.tail x) (Fin.tail y)).trans
    (mul_le_mul_of_nonneg_left htail L.2)
  rw [Real.dist_eq] at h5 ⊢
  simp only [obs, NNReal.coe_add, NNReal.coe_ofNat]
  linarith


lemma split_hat {d : ℕ} (x M : ℝ) (f : (Fin d → ℤ) → ℝ) :
    (∑' z : Fin (d+1) → ℤ, (hat ((z 0:ℝ)-x)*M)*f (Fin.tail z)) =
      ((∑' j : ℤ, hat ((j:ℝ)-x))*M) * ∑' z, f z := by
  classical
  by_cases hn : ∃ n : ℤ, hat ((n:ℝ)-x) ≠ 0
  · obtain ⟨n, hn⟩ := hn
    have hz (j : ℤ) (hj : j ≠ n) : hat ((j:ℝ)-x) = 0 := by
      by_contra h
      exact hj (hat_unique h hn)
    rw [tsum_eq_single n hz]
    let g (z : Fin (d+1) → ℤ) := (hat ((z 0:ℝ)-x)*M)*f (Fin.tail z)
    have hinj : Function.Injective (Fin.cons (α := fun _ : Fin (d+1) => ℤ) n) :=
      Fin.cons_right_injective (α := fun _ : Fin (d+1) => ℤ) n
    have hs : Function.support g ⊆ Set.range (Fin.cons (α := fun _ : Fin (d+1) => ℤ) n) := by
      intro z h
      have h0 : z 0 = n := by
        by_contra h0
        exact h (by simp [g, hz _ h0])
      exact ⟨Fin.tail z, h0 ▸ Fin.cons_self_tail z⟩
    change ∑' z, g z = _
    rw [← hinj.tsum_eq hs]
    simp [g, tsum_mul_left]
  · push Not at hn
    simp [hn]

lemma chart_value {d : ℕ} (P : Row d) (b : (Fin d → ℝ) → ℝ)
    (α a u : ℝ) (t : Bool × Bool) :
    (∑' z, obs b t a (residual (rows P α a) u z)) =
      ((∑' j : ℤ, hat ((j:ℝ)-(α*u-a))) * wave t (α*u)) * ∑' z, b (residual P u z) := by
  rw [← split_hat (α*u-a) (wave t (α*u)) (fun z => b (residual P u z))]
  apply tsum_congr
  intro z
  have htail : Fin.tail (residual (rows P α a) u z) = residual P u (Fin.tail z) :=
    funext (residual_succ P α a u z)
  rw [obs, residual_zero, htail, show a-((z 0:ℝ)-(α*u-a)) = α*u - z 0 by ring,
    wave_period]

lemma cost {d : ℕ} {L : ℝ≥0} {q : ℝ} (hq : 13 ≤ q) (hc : (d:ℝ)+log (2+L) ≤ q) :
    ((d+1:ℕ):ℝ)+log (2+((L+8:ℝ≥0):ℝ)) ≤ (q+2)^2 := by
  push_cast
  have h := log_le_log (by positivity : 0 < 2+((L:ℝ)+8))
    (by linarith [L.2] : 2+((L:ℝ)+8) ≤ 5*(2+L))
  rw [log_mul (by norm_num) (by positivity)] at h
  nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5), sq_nonneg q]

lemma score_cost {q : ℝ} (hq : 13 ≤ q) : 4 * exp (-((q+2)^2)) ≤ exp (-q) := by
  conv_lhs => lhs; rw [← exp_log (by norm_num : (0:ℝ)<4)]
  rw [← exp_add, exp_le_exp]
  nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4), sq_nonneg q]

end Mask142

open Mask142

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H1_R1_H3_R1.H4 := by
  classical
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H1_R1_H3_R1.H4
  dsimp only
  intro s hs
  refine ⟨2, le_rfl, ?_⟩
  intro N _ q hq v hv c t F hscore
  obtain ⟨d,w,P,b,L,hw,hi,hP,hb,hsupp,hl,hcost,he⟩ := hv
  obtain ⟨α, hα⟩ := char_wave c
  let x (u : ZMod N) : ℝ := α*u.val
  let a (k : Fin 4) : ℝ := (k:ℕ)/4
  let h (k : Fin 4) (u : ZMod N) := ∑' j : ℤ, hat ((j:ℝ)-(x u-a k))
  let g (k : Fin 4) (u : ZMod N) := (h k u*wave t (x u))*v u
  have hsum (u : ZMod N) : ∑ k, F u*g k u = F u*wave t (x u)*v u := by
    calc
      _ = ∑ k, h k u * (F u*wave t (x u)*v u) := Finset.sum_congr rfl fun k _ => by
        dsimp only [g]
        ring
      _ = _ := by rw [← Finset.sum_mul, show ∑ k, h k u = 1 from hat_partition _, one_mul]
  have htotal : exp (-q) ≤ ∑ k, 𝔼 u, F u*g k u := by
    rw [← Finset.expect_sum_comm]
    simpa only [hsum, x, hα] using hscore
  have hex : ∃ k, exp (-((q+2)^2)) ≤ 𝔼 u, F u*g k u := by
    by_contra! hn
    have hh := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun k _ => hn k)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at hh
    exact (score_cost hq).not_gt (htotal.trans_lt hh)
  obtain ⟨k,hk⟩ := hex
  refine ⟨g k, ⟨d+1, Fin.cons 1 w, rows P α (a k), obs b t (a k), L+8, ?_, ?_,
    rows_good w P hP α (a k), obs_range b hb t (a k), obs_small b hsupp t (a k),
    obs_lip b hb L hl t (a k), cost hq hcost, ?_⟩, hk⟩
  · intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact (hi j).1
    | succ i =>
      cases j using Fin.cases with
      | zero => exact False.elim (by change i.val+1 ≤ 0 at hij; omega)
      | succ j => exact hw (Fin.succ_le_succ_iff.mp hij)
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨le_rfl,hs⟩
    | succ i => exact hi i
  · intro u
    change g k u = ∑' z, obs b t (a k) (residual (rows P α (a k)) u.val z)
    rw [chart_value]
    exact congrArg ((h k u*wave t (x u))* ·) (he u)
