import OMAStatements.S_mo_426020

open MeasureTheory Set Polynomial Filter
open scoped ENNReal Topology ComplexConjugate

open OMA.S_mo_426020

private theorem orbit_continuous (n : ℕ) : Continuous (fun c => orbit c n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact (ih.pow 2).add continuous_id

private theorem orbit_norm_grows {c z : ℂ} (h₂ : 2 < ‖z‖) (hc : ‖c‖ ≤ ‖z‖) :
    ‖z‖ < ‖z^2+c‖ := by
  have ht := norm_sub_le (z^2+c) c
  rw [add_sub_cancel_right, norm_pow] at ht
  nlinarith [mul_pos (show 0 < ‖z‖ by linarith) (show 0 < ‖z‖ - 2 by linarith)]

private theorem escaped_persists {c : ℂ} {n : ℕ} (h : 2 < ‖orbit c n‖) :
    2 < ‖orbit c (n+1)‖ := by
  by_cases hc : ‖c‖ ≤ 2
  · exact h.trans (orbit_norm_grows h (hc.trans h.le))
  · have hc' : 2 < ‖c‖ := lt_of_not_ge hc
    have H (m : ℕ) : ‖c‖ ≤ ‖orbit c (m+1)‖ := by
      induction m with
      | zero => simp [orbit]
      | succ m ih => exact ih.trans (orbit_norm_grows (hc'.trans_le ih) ih).le
    cases n with
    | zero => exact (by simpa [orbit] using hc')
    | succ n => exact h.trans (orbit_norm_grows h (H n))

private theorem normSq_alive_iff (z : ℂ) : Complex.normSq z ≤ 4 ↔ ‖z‖ ≤ 2 := by
  rw [Complex.normSq_eq_norm_sq]
  constructor <;> intro H <;> nlinarith [norm_nonneg z]

private theorem alive_earlier {c : ℂ} {j n : ℕ} (hjn : j ≤ n)
    (h : Complex.normSq (orbit c n) ≤ 4) : Complex.normSq (orbit c j) ≤ 4 := by
  induction n, hjn using Nat.le_induction with
  | base => exact h
  | succ n hle ih =>
    apply ih
    by_contra hn
    exact (not_le_of_gt (escaped_persists (lt_of_not_ge (fun ha => hn ((normSq_alive_iff _).2 ha)))))
      ((normSq_alive_iff _).1 h)

private noncomputable def orbitPoly (A : ℂ[X]) : ℕ → ℂ[X]
  | 0 => A
  | n+1 => orbitPoly A n ^ 2 + A

private theorem eval_orbitPoly (A : ℂ[X]) (n : ℕ) (z : ℂ) :
    (orbitPoly A n).eval z = orbit (A.eval z) (n+1) := by
  induction n with
  | zero => simp [orbitPoly, orbit]
  | succ n ih =>
    rw [orbitPoly, eval_add, eval_pow, ih]
    rfl

private theorem degree_orbitPoly {A : ℂ[X]} (hA : A.natDegree = 1) (n : ℕ) :
    (orbitPoly A n).natDegree = 2^n := by
  induction n with
  | zero => simpa [orbitPoly] using hA
  | succ n ih =>
    have hp : (orbitPoly A n ^ 2).natDegree = 2^n * 2 := by rw [natDegree_pow, ih, Nat.mul_comm]
    have hb : 0 < (2:ℕ)^n := by positivity
    have hlt : A.natDegree < (orbitPoly A n ^ 2).natDegree := by rw [hA, hp]; omega
    rw [orbitPoly, natDegree_add_eq_left_of_natDegree_lt hlt, hp, pow_succ]

private theorem affine_degree (p q : ℂ) (hp : p ≠ 0) :
    (C p * X + C q).natDegree = 1 := by
  have hpx : (C p * X).natDegree = 1 := by simp [natDegree_C_mul hp]
  rw [natDegree_add_eq_left_of_natDegree_lt, hpx]
  rw [natDegree_C, hpx]
  exact zero_lt_one

private theorem norm_cut_roots (u v : ℂ) (hu : u ≠ 0) (n : ℕ) :
    ∃ roots : Finset ℝ, roots.card ≤ 2^(n+1) ∧
      ∀ x : ℝ, Complex.normSq (orbit (u*(x:ℂ)+v) (n+1)) - 4 = 0 → x ∈ roots := by
  classical
  let A : ℂ[X] := C u * X + C v
  let P := orbitPoly A n
  let K : ℂ →+* ℂ := (starRingEnd ℂ)
  let Q : ℂ[X] := P.map K * P - C 4
  have hp : P.natDegree = 2^n := degree_orbitPoly (affine_degree u v hu) n
  have hk : Function.Injective K := star_injective
  have hpn : P ≠ 0 := by
    intro H
    rw [H, natDegree_zero] at hp
    have hb : 0 < (2:ℕ)^n := by positivity
    omega
  have hmp : P.map K ≠ 0 := (Polynomial.map_ne_zero_iff hk).2 hpn
  have hm : (P.map K * P).natDegree = 2^(n+1) := by
    rw [natDegree_mul hmp hpn, natDegree_map_eq_of_injective hk, hp, pow_succ]
    omega
  have hq : Q.natDegree = 2^(n+1) := by
    change (P.map K * P - C 4).natDegree = _
    rw [natDegree_sub_eq_left_of_natDegree_lt, hm]
    rw [natDegree_C, hm]
    positivity
  have hqn : Q ≠ 0 := by
    intro H
    rw [H, natDegree_zero] at hq
    have hp : 0 < (2:ℕ)^(n+1) := by positivity
    omega
  refine ⟨Q.roots.toFinset.image Complex.re, ?_, ?_⟩
  · exact Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans ((card_roots' Q).trans_eq hq))
  · intro x hx
    have he : P.eval (x:ℂ) = orbit (u*(x:ℂ)+v) (n+1) := by
      change (orbitPoly A n).eval (x:ℂ) = _
      rw [eval_orbitPoly]
      simp [A]
    have hh : (P.map K).eval (x:ℂ) = star (P.eval (x:ℂ)) := by
      have H := eval_map_apply (p:=P) (f:=K) (x:ℂ)
      simpa [K] using H
    have hz : Q.IsRoot (x:ℂ) := by
      change (P.map K * P - C 4).eval (x:ℂ) = 0
      rw [eval_sub, eval_mul, eval_C, hh, he]
      change conj (orbit (u*(x:ℂ)+v) (n+1)) * orbit (u*(x:ℂ)+v) (n+1) - 4 = 0
      rw [← Complex.normSq_eq_conj_mul_self]
      have H : Complex.normSq (orbit (u*(x:ℂ)+v) (n+1)) = 4 := sub_eq_zero.mp hx
      exact sub_eq_zero.mpr (by exact_mod_cast H)
    refine Finset.mem_image.mpr ⟨(x:ℂ), ?_, by simp⟩
    simpa only [Multiset.mem_toFinset, mem_roots hqn] using hz

private noncomputable def signValue {α : Type*} (F : α → ℝ) (x : α) : ℝ :=
  if F x ≤ 0 then 1 else 0

private theorem signValue_measurable {α : Type*} [MeasurableSpace α] {F : α → ℝ}
    (hF : Measurable F) : Measurable (signValue F) := by
  exact Measurable.ite (measurableSet_le hF measurable_const) measurable_const measurable_const

private theorem signValue_range {α : Type*} (F : α → ℝ) (x : α) :
    signValue F x ∈ Icc (0:ℝ) 1 := by
  unfold signValue
  split <;> norm_num

private theorem signValue_integrable {F : ℝ → ℝ} (hF : Continuous F) (a b : ℝ) :
    IntervalIntegrable (signValue F) volume a b := by
  apply (intervalIntegrable_const (c:= (1:ℝ))).mono_fun (signValue_measurable hF.measurable).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (signValue_range F x).1, norm_one]
  exact (signValue_range F x).2

private theorem zero_between {F : ℝ → ℝ} (hF : Continuous F) {l r x y : ℝ} (hx : x ∈ Icc l r)
    (hy : y ∈ Icc l r) (hxy : signValue F x ≠ signValue F y) :
    ∃ z ∈ Icc l r, F z = 0 := by
  have H (s t : ℝ) (hs : s ∈ Icc l r) (ht : t ∈ Icc l r) (hp : F s ≤ 0) (hn : 0 ≤ F t) :
      ∃ z ∈ Icc l r, F z = 0 := by
    exact isPreconnected_Icc.intermediate_value hs ht hF.continuousOn ⟨hp, hn⟩
  by_cases hx' : F x ≤ 0 <;> by_cases hy' : F y ≤ 0
  · simp [signValue, hx', hy'] at hxy
  · exact H x y hx hy hx' (le_of_not_ge hy')
  · exact H y x hy hx hy' (le_of_not_ge hx')
  · simp [signValue, hx', hy'] at hxy

private theorem midpoint_sign_error {F : ℝ → ℝ} (hF : Continuous F) (roots : Finset ℝ)
    (hroots : ∀ x, F x = 0 → x ∈ roots) {a b : ℝ} {m : ℕ} (hab : a < b) (hm : 0 < m) :
    |(∫ x in a..b, signValue F x) - ((b-a)/m) * ∑ i ∈ Finset.range m,
        signValue F (midpoint a b m i)| ≤ (2 * roots.card : ℝ) * ((b-a)/m) := by
  classical
  let w := (b-a)/(m:ℝ)
  let e := edge a b m
  let t := midpoint a b m
  have hw : 0 < w := by dsimp [w]; positivity
  have he (i : ℕ) : e i = a + (i:ℝ)*w := rfl
  have ht (i : ℕ) : t i = a + ((i:ℝ)+1/2)*w := rfl
  have he_succ (i : ℕ) : e (i+1) = e i + w := by rw [he, he]; push_cast; ring
  have hem : StrictMono e := by
    intro i j hij
    rw [he, he]
    have hcast : (i:ℝ) < (j:ℝ) := by exact_mod_cast hij
    exact add_lt_add_right (mul_lt_mul_of_pos_right hcast hw) _
  have he0 : e 0 = a := by simp [he]
  have heN : e m = b := by
    rw [he]; dsimp [w]
    have hm' : (m:ℝ) ≠ 0 := by positivity
    field_simp [hm']
    ring
  have t_mem (i : ℕ) : t i ∈ Icc (e i) (e (i+1)) := by
    rw [ht, he_succ, he]
    constructor <;> nlinarith
  let bad (i : ℕ) := ∃ x ∈ Icc (e i) (e (i+1)), F x = 0
  let B := (Finset.range m).filter bad
  have hb (i : ℕ) (hi : i ∈ B) : ∃ x ∈ Icc (e i) (e (i+1)), F x = 0 :=
    (Finset.mem_filter.mp hi).2
  let root (i : ℕ) : ℝ := if hi : bad i then Classical.choose hi else 0
  have hroot (i : ℕ) (hi : i ∈ B) : root i ∈ Icc (e i) (e (i+1)) ∧ F (root i) = 0 := by
    have hib : bad i := hb i hi
    dsimp only [root]
    rw [dif_pos hib]
    exact Classical.choose_spec hib
  let code (i : ℕ) := (root i, decide (root i = e i))
  have hcard : B.card ≤ 2*roots.card := by
    have H := Finset.card_le_card_of_injOn (s:=B) (t:=roots ×ˢ (Finset.univ : Finset Bool)) code
      (fun i hi => Finset.mem_product.mpr ⟨hroots _ (hroot i hi).2, Finset.mem_univ _⟩) ?_
    · simpa [Finset.card_product, Nat.mul_comm] using H
    · intro i hi j hj hij
      have hx := congrArg Prod.fst hij
      have hy := congrArg Prod.snd hij
      have Hlt (p q : ℕ) (hp : p ∈ B) (hq : q ∈ B) (hpq : p < q) (hz : root p = root q) :
          decide (root p = e p) ≠ decide (root q = e q) := by
        have hs := (hroot p hp).1.2
        have ht := (hroot q hq).1.1
        have hsq : e (p+1) ≤ e q := hem.monotone hpq
        have hq' : root q = e q := by linarith
        have hp' : root p ≠ e p := by
          have hpt := hem hpq
          linarith
        simp [hp', hq']
      rcases lt_trichotomy i j with h | h | h
      · exact (Hlt i j hi hj h hx hy).elim
      · exact h
      · exact (Hlt j i hj hi h hx.symm hy.symm).elim
  let err (i : ℕ) : ℝ := (∫ x in e i..e (i+1), signValue F x) - w*signValue F (t i)
  have hconst (i : ℕ) (hn : ¬bad i) : err i = 0 := by
    have heq : EqOn (signValue F) (fun _ => signValue F (t i)) (uIcc (e i) (e (i+1))) := by
      intro x hx
      rw [uIcc_of_le (hem.monotone i.le_succ)] at hx
      by_contra hne
      exact hn (zero_between hF hx (t_mem i) hne)
    change (∫ x in e i..e (i+1), signValue F x) - w*signValue F (t i) = 0
    rw [intervalIntegral.integral_congr heq,
      intervalIntegral.integral_const, smul_eq_mul, he_succ]
    ring
  have hbound (i : ℕ) : |err i| ≤ w := by
    have hp := intervalIntegral.integral_nonneg (μ:=volume) (hem.monotone i.le_succ)
      (fun x _ => (signValue_range F x).1)
    have hq := intervalIntegral.integral_mono_on (μ:=volume) (hem.monotone i.le_succ)
      (signValue_integrable hF _ _) intervalIntegrable_const (fun x _ => (signValue_range F x).2)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hq
    have heD : e (i+1)-e i = w := by rw [he_succ]; ring
    rw [heD] at hq
    have h₀ : 0 ≤ w*signValue F (t i) := mul_nonneg hw.le (signValue_range F _).1
    have h₁ : w*signValue F (t i) ≤ w := mul_le_of_le_one_right hw.le (signValue_range F _).2
    change |(∫ x in e i..e (i+1), signValue F x) - w*signValue F (t i)| ≤ w
    apply abs_le.mpr
    constructor <;> linarith
  have hsum : ∑ i ∈ Finset.range m, err i =
      (∫ x in a..b, signValue F x) - w * ∑ i ∈ Finset.range m, signValue F (t i) := by
    simp only [err, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [intervalIntegral.sum_integral_adjacent_intervals
      (fun k _ => signValue_integrable hF (e k) (e (k+1))), he0, heN]
  change |(∫ x in a..b, signValue F x) - w * ∑ i ∈ Finset.range m, signValue F (t i)| ≤ _
  rw [← hsum]
  calc
    |∑ i ∈ Finset.range m, err i| ≤ ∑ i ∈ Finset.range m, |err i| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le (Finset.range m) err
    _ = ∑ i ∈ B, |err i| := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i hi
      change |err i| = if bad i then |err i| else 0
      by_cases h : bad i
      · rw [if_pos h]
      · rw [if_neg h, hconst i h, abs_zero]
    _ ≤ ∑ i ∈ B, w := Finset.sum_le_sum (fun i _ => hbound i)
    _ = (B.card:ℝ)*w := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hw.le

private theorem bounded_integrable {G : ℝ → ℝ} (hG : Measurable G) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x, |G x| ≤ C) (a b : ℝ) : IntervalIntegrable G volume a b := by
  apply (intervalIntegrable_const (c:=C)).mono_fun hG.aestronglyMeasurable
  filter_upwards with x
  simpa only [Real.norm_eq_abs, abs_of_nonneg hC] using hbound x

private theorem integral_bound {G : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b) (hG : ∀ x, |G x| ≤ C) :
    |∫ x in a..b, G x| ≤ C*(b-a) := by
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=b) (f:=G)
      (fun x _ => by simpa only [Real.norm_eq_abs] using hG x))

private theorem interval_swap {G : ℝ × ℝ → ℝ} (hG : Measurable G) (hB : ∀ p, |G p| ≤ 1)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (∫ x in a..b, ∫ y in c..d, G (x,y)) = ∫ y in c..d, ∫ x in a..b, G (x,y) := by
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  let ν := (volume : Measure ℝ).restrict (Ioc c d)
  have hμ : IsFiniteMeasure μ := by dsimp [μ, ν]; infer_instance
  have hν : IsFiniteMeasure ν := by dsimp [μ, ν]; infer_instance
  have hI : Integrable G (μ.prod ν) := by
    apply (integrable_const (μ:=μ.prod ν) (1:ℝ)).mono hG.aestronglyMeasurable
    filter_upwards with x
    simpa only [Real.norm_eq_abs, abs_one] using hB x
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  exact integral_integral_swap hI

private theorem rect_error {G : ℝ × ℝ → ℝ} (hG : Measurable G) (hB : ∀ p, |G p| ≤ 1)
    {a b c d : ℝ} {m k : ℕ} (hab : a < b) (hcd : c < d) (hm : 0 < m) (hk : 0 < k)
    {Cx Cy : ℝ} (hCx : 0 ≤ Cx) (hCy : 0 ≤ Cy)
    (hx : ∀ y, |(∫ x in a..b, G (x,y)) - ((b-a)/m) * ∑ i ∈ Finset.range m,
      G (midpoint a b m i,y)| ≤ Cx)
    (hy : ∀ x, |(∫ y in c..d, G (x,y)) - ((d-c)/k) * ∑ j ∈ Finset.range k,
      G (x,midpoint c d k j)| ≤ Cy) :
    |(∫ x in a..b, ∫ y in c..d, G (x,y)) - ((b-a)/m)*((d-c)/k) *
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range k, G (midpoint a b m i,midpoint c d k j)| ≤
      Cx*(d-c) + (b-a)*Cy := by
  let w := (b-a)/(m:ℝ)
  let v := (d-c)/(k:ℝ)
  let X := midpoint a b m
  let Y := midpoint c d k
  let A (y : ℝ) := ∫ x in a..b, G (x,y)
  let B (y : ℝ) := w * ∑ i ∈ Finset.range m, G (X i,y)
  let K (x : ℝ) := ∫ y in c..d, G (x,y)
  let L (x : ℝ) := v * ∑ j ∈ Finset.range k, G (x,Y j)
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hwm : w*(m:ℝ) = b-a := by dsimp [w]; field_simp
  have hxl (y : ℝ) : Measurable (fun x => G (x,y)) := hG.comp (measurable_id.prodMk measurable_const)
  have hyl (x : ℝ) : Measurable (fun y => G (x,y)) := hG.comp (measurable_const.prodMk measurable_id)
  have hA : Measurable A := by
    simp only [A, intervalIntegral.integral_of_le hab.le]
    exact (hG.stronglyMeasurable.integral_prod_left' (μ:=volume.restrict (Ioc a b))).measurable
  have hAi : IntervalIntegrable A volume c d := bounded_integrable hA (sub_nonneg.mpr hab.le)
    (fun y => by simpa only [one_mul] using integral_bound hab.le (fun x => hB (x,y))) c d
  have hBi : IntervalIntegrable B volume c d := by
    apply IntervalIntegrable.const_mul
    have H := IntervalIntegrable.sum (Finset.range m) (f:=fun i y => G (X i,y))
      (fun i _ => bounded_integrable (hyl _) zero_le_one (fun y => hB (X i,y)) c d)
    have he : (∑ i ∈ Finset.range m, fun y => G (X i,y)) = fun y => ∑ i ∈ Finset.range m, G (X i,y) := by
      funext y
      exact Finset.sum_apply y _ _
    rwa [he] at H
  have hK : (∫ y in c..d, B y) = w * ∑ i ∈ Finset.range m, K (X i) := by
    change (∫ y in c..d, w * ∑ i ∈ Finset.range m, G (X i,y)) = _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    exact fun i _ => bounded_integrable (hyl _) zero_le_one (fun y => hB (X i,y)) c d
  have houter : |(∫ y in c..d, A y) - w * ∑ i ∈ Finset.range m, K (X i)| ≤ Cx*(d-c) := by
    rw [← hK, ← intervalIntegral.integral_sub hAi hBi]
    exact integral_bound hcd.le hx
  have hinner : |w * ∑ i ∈ Finset.range m, K (X i) - w * ∑ i ∈ Finset.range m, L (X i)| ≤ (b-a)*Cy := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hw, ← hwm, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hw
    calc
      |∑ i ∈ Finset.range m, (K (X i) - L (X i))| ≤ ∑ i ∈ Finset.range m, |K (X i) - L (X i)| := by
        simpa only [Real.norm_eq_abs] using norm_sum_le (Finset.range m) (fun i => K (X i) - L (X i))
      _ ≤ ∑ _i ∈ Finset.range m, Cy := Finset.sum_le_sum (fun i _ => hy (X i))
      _ = (m:ℝ)*Cy := by simp [nsmul_eq_mul]
  have hchange : w * ∑ i ∈ Finset.range m, L (X i) = w*v *
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range k, G (X i,Y j) := by
    simp only [L, ← Finset.mul_sum, mul_assoc]
  rw [interval_swap hG hB hab.le hcd.le]
  change |(∫ y in c..d, A y) - w*v * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range k, G (X i,Y j)| ≤ _
  rw [← hchange]
  refine (abs_sub_le (∫ y in c..d, A y) (w * ∑ i ∈ Finset.range m, K (X i))
    (w * ∑ i ∈ Finset.range m, L (X i))).trans (add_le_add houter hinner)


private noncomputable def bit (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  signValue (fun q : ℝ × ℝ => Complex.normSq (orbit (point q.1 q.2) n) - 4) p

private theorem cut_continuous (n : ℕ) :
    Continuous (fun q : ℝ × ℝ => Complex.normSq (orbit (point q.1 q.2) n) - 4) := by
  have hp : Continuous (fun q : ℝ × ℝ => point q.1 q.2) := by
    unfold point
    exact (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  exact (Complex.continuous_normSq.comp ((orbit_continuous n).comp hp)).sub continuous_const

private theorem bit_measurable (n : ℕ) : Measurable (bit n) :=
  signValue_measurable (cut_continuous n).measurable

private theorem bit_bound (n : ℕ) (p : ℝ × ℝ) : |bit n p| ≤ 1 := by
  have H := signValue_range (fun q : ℝ × ℝ => Complex.normSq (orbit (point q.1 q.2) n)-4) p
  exact (abs_of_nonneg H.1).trans_le H.2

private theorem bit_eq (n : ℕ) (x y : ℝ) : bit n (x,y) =
    if Complex.normSq (orbit (point x y) n) ≤ 4 then 1 else 0 := by
  simp [bit, signValue]

private theorem escapeSum (N : ℕ) (x y : ℝ) :
    escapeScore N (point x y) = ∑ n ∈ Finset.range N, bit n (x,y) := by
  simp only [escapeScore, bit_eq]

private theorem escapeScore_spec (N : ℕ) (z : ℂ) :
    ∃ T ≤ N, escapeScore N z = (T:ℝ) ∧
      (∀ j < T, ‖orbit z j‖ ≤ 2) ∧ (T < N → 2 < ‖orbit z T‖) := by
  classical
  let p (n : ℕ) := N ≤ n ∨ 2 < ‖orbit z n‖
  have he : ∃ n, p n := ⟨N, Or.inl le_rfl⟩
  let T := Nat.find he
  have hTN : T ≤ N := Nat.find_min' he (show p N from Or.inl le_rfl)
  have hL (j : ℕ) (hj : j < T) : ‖orbit z j‖ ≤ 2 := by
    exact le_of_not_gt fun h => (Nat.find_min he hj) (Or.inr h)
  have hE (h : T < N) : 2 < ‖orbit z T‖ := (Nat.find_spec he).resolve_left (not_le_of_gt h)
  refine ⟨T, hTN, ?_, hL, hE⟩
  have H (i : ℕ) (hi : i ∈ Finset.range N) :
      (if Complex.normSq (orbit z i) ≤ 4 then (1:ℝ) else 0) = if i < T then 1 else 0 := by
    by_cases h : i < T
    · rw [if_pos h, if_pos ((normSq_alive_iff _).2 (hL i h))]
    · have hT : T < N := (le_of_not_gt h).trans_lt (Finset.mem_range.mp hi)
      have hn : ¬ Complex.normSq (orbit z i) ≤ 4 := fun hz =>
        (not_le_of_gt (hE hT)) ((normSq_alive_iff _).1 (alive_earlier (le_of_not_gt h) hz))
      rw [if_neg h, if_neg hn]
  have hf : (Finset.range N).filter (fun i => i < T) = Finset.range T := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun h => ⟨h.trans_le hTN,h⟩⟩
  unfold escapeScore
  rw [Finset.sum_congr rfl H, ← Finset.sum_filter, hf]
  simp

set_option maxHeartbeats 800000 in
private theorem bit_rect_error (n : ℕ) {a b c d : ℝ} {m k : ℕ}
    (hab : a < b) (hcd : c < d) (hm : 0 < m) (hk : 0 < k) :
    |(∫ x in a..b, ∫ y in c..d, bit n (x,y)) - ((b-a)/m)*((d-c)/k) *
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range k, bit n (midpoint a b m i,midpoint c d k j)| ≤
      ((2*(2:ℝ)^n)*((b-a)/m))*(d-c) + (b-a)*((2*(2:ℝ)^n)*((d-c)/k)) := by
  apply rect_error (bit_measurable n) (bit_bound n) hab hcd hm hk (by positivity) (by positivity)
  · intro y
    cases n with
    | zero =>
      have h : ∀ x : ℝ, bit 0 (x,y) = 1 := fun x => by simp [bit_eq, orbit]
      simp only [h, intervalIntegral.integral_const, smul_eq_mul, mul_one, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      have he : (b-a)/(m:ℝ)*(m:ℝ) = b-a := by field_simp
      rw [he, sub_self, abs_zero]
      positivity
    | succ n =>
      obtain ⟨R, hR, hcover⟩ := norm_cut_roots 1 ((y:ℂ)*Complex.I) one_ne_zero n
      let F := (fun q : ℝ × ℝ => Complex.normSq (orbit (point q.1 q.2) (n+1)) - 4) ∘ (fun x : ℝ => (x,y))
      have hcF : Continuous (fun x : ℝ => (x,y)) := continuous_id.prodMk continuous_const
      have hm' : Continuous F := Continuous.comp (cut_continuous (n+1)) hcF
      have H := midpoint_sign_error hm' R (fun x hx => hcover x (by simpa [F,point] using hx)) hab hm
      refine H.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hR) (by norm_num)
  · intro x
    cases n with
    | zero =>
      have h : ∀ y : ℝ, bit 0 (x,y) = 1 := fun y => by simp [bit_eq, orbit]
      simp only [h, intervalIntegral.integral_const, smul_eq_mul, mul_one, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      have he : (d-c)/(k:ℝ)*(k:ℝ) = d-c := by field_simp
      rw [he, sub_self, abs_zero]
      positivity
    | succ n =>
      obtain ⟨R, hR, hcover⟩ := norm_cut_roots Complex.I (x:ℂ) Complex.I_ne_zero n
      let F := (fun q : ℝ × ℝ => Complex.normSq (orbit (point q.1 q.2) (n+1)) - 4) ∘ (fun y : ℝ => (x,y))
      have hcF : Continuous (fun y : ℝ => (x,y)) := continuous_const.prodMk continuous_id
      have hm' : Continuous F := Continuous.comp (cut_continuous (n+1)) hcF
      have H := midpoint_sign_error hm' R (fun y hy => hcover y (by simpa [F,point,mul_comm,add_comm] using hy)) hcd hk
      refine H.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hR) (by norm_num)

private theorem powerSum (N : ℕ) : (∑ n ∈ Finset.range N, (2:ℝ)^n) = 2^N-1 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

private theorem score_rect_error (N : ℕ) {a b c d : ℝ} {m k : ℕ}
    (hab : a < b) (hcd : c < d) (hm : 0 < m) (hk : 0 < k) :
    |pixelMean N a b c d - midpointMean N m k a b c d| ≤ 2*((2:ℝ)^N-1)*(1/(m:ℝ)+1/(k:ℝ)) := by
  let X := midpoint a b m
  let Y := midpoint c d k
  let U (n : ℕ) : ℝ := ∫ x in a..b, ∫ y in c..d, bit n (x,y)
  let V (n : ℕ) : ℝ := ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range k, bit n (X i,Y j)
  let A := (b-a)*(d-c)
  let M := (m:ℝ)*(k:ℝ)
  have hA : 0 < A := by dsimp [A]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have heI : (∫ x in a..b, ∫ y in c..d, escapeScore N (point x y)) = ∑ n ∈ Finset.range N, U n := by
    simp only [escapeSum]
    have hinner (x : ℝ) : (∫ y in c..d, ∑ n ∈ Finset.range N, bit n (x,y)) =
        ∑ n ∈ Finset.range N, ∫ y in c..d, bit n (x,y) := by
      apply intervalIntegral.integral_finsetSum
      exact fun n _ => bounded_integrable ((bit_measurable n).comp (measurable_const.prodMk measurable_id))
        zero_le_one (fun y => bit_bound n (x,y)) c d
    simp only [hinner, U]
    apply intervalIntegral.integral_finsetSum
    intro n hn
    have hG : Measurable (fun x => ∫ y in c..d, bit n (x,y)) := by
      simp only [intervalIntegral.integral_of_le hcd.le]
      exact ((bit_measurable n).stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc c d))).measurable
    exact bounded_integrable hG (sub_nonneg.mpr hcd.le)
      (fun x => by simpa only [one_mul] using integral_bound hcd.le (fun y => bit_bound n (x,y))) a b
  have heS : (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range k, escapeScore N (point (X i) (Y j))) =
      ∑ n ∈ Finset.range N, V n := by
    simp only [escapeSum, V]
    calc
      _ = ∑ i ∈ Finset.range m, ∑ n ∈ Finset.range N, ∑ j ∈ Finset.range k, bit n (X i,Y j) := by
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hScale (n : ℕ) : |U n / A - V n / M| ≤ 2*(2:ℝ)^n*(1/(m:ℝ)+1/(k:ℝ)) := by
    have h₀ : ((b-a)/m)*((d-c)/k) = A/M := by dsimp [A,M]; rw [div_mul_div_comm]
    have h₁ : ((2*(2:ℝ)^n)*((b-a)/m))*(d-c) + (b-a)*((2*(2:ℝ)^n)*((d-c)/k)) =
        (2*(2:ℝ)^n*(1/(m:ℝ)+1/(k:ℝ)))*A := by dsimp [A]; ring
    have H := bit_rect_error n hab hcd hm hk
    rw [h₀,h₁] at H
    apply (le_of_mul_le_mul_right _ hA)
    have hId : (U n/A - V n/M)*A = U n - A/M*V n := by
      rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hA)]
      congr 1
      ring
    calc
      |U n/A - V n/M| * A = |(U n/A - V n/M)*A| := by rw [abs_mul, abs_of_pos hA]
      _ = |U n - A/M*V n| := by rw [hId]
      _ ≤ _ := H
  change |(∫ x in a..b, ∫ y in c..d, escapeScore N (point x y)) / A -
    (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range k, escapeScore N (point (X i) (Y j))) / M| ≤ _
  rw [heI,heS, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
  calc
    |∑ n ∈ Finset.range N, (U n/A - V n/M)| ≤ ∑ n ∈ Finset.range N, |U n/A - V n/M| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le (Finset.range N) (fun n => U n/A - V n/M)
    _ ≤ ∑ n ∈ Finset.range N, 2*(2:ℝ)^n*(1/(m:ℝ)+1/(k:ℝ)) := Finset.sum_le_sum (fun n _ => hScale n)
    _ = _ := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum, powerSum]

private theorem escapeTwo (x y : ℝ) :
    escapeScore 2 (point x y) = 1 + (if x^2+y^2 ≤ 4 then 1 else 0) := by
  have hre : (point x y).re = x := by simp [point, Complex.mul_re]
  have him : (point x y).im = y := by simp [point, Complex.mul_im]
  have hnorm : Complex.normSq (point x y) = x^2+y^2 := by
    simp [Complex.normSq_apply, hre, him, pow_two]
  simp only [escapeScore, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have h0 : orbit (point x y) 0 = 0 := rfl
  have h1 : orbit (point x y) 1 = point x y := by simp [orbit]
  norm_num [h0, h1, hnorm]

private theorem cutComparison {x y : ℝ} (hx : 2 < x) : ¬ x^2+y^2 ≤ 4 := by
  have H := pow_lt_pow_left₀ hx (by norm_num : (0:ℝ) ≤ 2) (show 2 ≠ (0:ℕ) by decide)
  nlinarith [sq_nonneg y]

private theorem thinMid : midpointMean 2 2 2 (7/4) (23/8) (-1/100) (1/100) = 1 := by
  norm_num [midpointMean, OMA.S_mo_426020.midpoint, Finset.sum_range_succ, escapeTwo]

private theorem thinGauss : gaussTwoMean 2 (7/4) (23/8) (-1/100) (1/100) = 3/2 := by
  let t := Real.sqrt 3
  let xl := (37:ℝ)/16 - 9/(16*t)
  let xr := (37:ℝ)/16 + 9/(16*t)
  let yl := -(1/(100*t))
  let yr := 1/(100*t)
  have hts : t^2 = 3 := Real.sq_sqrt (by norm_num)
  have ht₀ : 0 ≤ t := Real.sqrt_nonneg _
  have ht : 1 ≤ t := by nlinarith
  have ht' : t ≤ 26/15 := by nlinarith
  have ho : 0 ≤ xl := by
    dsimp [xl]
    have H : 9/(16*t) ≤ (37:ℝ)/16 := (div_le_iff₀ (by positivity)).2 (by nlinarith)
    linarith
  have hxl : xl ≤ 199/100 := by
    dsimp [xl]
    have H : (129:ℝ)/400 ≤ 9/(16*t) := (le_div_iff₀ (by positivity)).2 (by nlinarith)
    linarith
  have hxr : 2 < xr := by
    dsimp [xr]
    have H : 0 ≤ 9/(16*t) := by positivity
    linarith
  have hy : 0 ≤ yr ∧ yr ≤ 1/100 := by
    dsimp [yr]
    exact ⟨by positivity, (div_le_iff₀ (by positivity)).2 (by nlinarith)⟩
  have hi : xl^2 + yr^2 ≤ 4 := by
    have H₁ := pow_le_pow_left₀ ho hxl 2
    have H₂ := pow_le_pow_left₀ hy.1 hy.2 2
    nlinarith
  have hi' : xl^2 + yl^2 ≤ 4 := by have H : yl = -yr := rfl; rw [H, neg_sq]; exact hi
  have E : gaussTwoMean 2 (7/4) (23/8) (-1/100) (1/100) =
      (escapeScore 2 (point xl yl) + escapeScore 2 (point xl yr) +
        escapeScore 2 (point xr yl) + escapeScore 2 (point xr yr))/4 := by
    unfold gaussTwoMean
    dsimp [xl,xr,yl,yr,t]
    ring
  rw [E, escapeTwo, escapeTwo, escapeTwo, escapeTwo, if_pos hi', if_pos hi,
    if_neg (cutComparison (y:=yl) hxr), if_neg (cutComparison (y:=yr) hxr)]
  norm_num

private theorem thinIntegralBounds :
    1 ≤ pixelMean 2 (7/4) (23/8) (-1/100) (1/100) ∧
    pixelMean 2 (7/4) (23/8) (-1/100) (1/100) ≤ 1+2/9 := by
  let a : ℝ := 7/4
  let b : ℝ := 23/8
  let c : ℝ := -1/100
  let d : ℝ := 1/100
  let G (x y : ℝ) := escapeScore 2 (point x y)
  let F (x : ℝ) := ∫ y in c..d, G x y
  let H (x : ℝ) := (if x ≤ (2:ℝ) then (2:ℝ) else 1)*(d-c)
  have hab : a < b := by norm_num [a,b]
  have hcd : c < d := by norm_num [c,d]
  have hB (x y : ℝ) : 1 ≤ G x y ∧ G x y ≤ 2 := by
    dsimp [G]
    rw [escapeTwo]
    split <;> norm_num
  have hG : Measurable (fun p : ℝ × ℝ => G p.1 p.2) := by
    have E : (fun p : ℝ × ℝ => G p.1 p.2) = fun p => 1 + bit 1 p := by
      funext p
      rcases p with ⟨x,y⟩
      simp only [G, escapeTwo, bit_eq]
      simp [orbit, point, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, pow_two]
    rw [E]
    exact measurable_const.add (bit_measurable 1)
  have hi (x : ℝ) : IntervalIntegrable (G x) volume c d :=
    bounded_integrable (hG.comp (measurable_const.prodMk measurable_id)) (by norm_num)
      (fun y => (abs_of_pos (zero_lt_one.trans_le (hB x y).1)).trans_le (hB x y).2) c d
  have hP (x : ℝ) : d-c ≤ F x ∧ F x ≤ H x := by
    constructor
    · have h := intervalIntegral.integral_mono_on (μ:=volume) hcd.le intervalIntegrable_const (hi x)
        (fun y _ => (hB x y).1)
      simpa only [F, intervalIntegral.integral_const, smul_eq_mul, mul_one] using h
    · let r : ℝ := if x ≤ 2 then 2 else 1
      have hb (y : ℝ) : G x y ≤ r := by
        by_cases hx : x ≤ 2
        · simpa only [r, if_pos hx] using (hB x y).2
        · simp only [r, if_neg hx, G, escapeTwo, if_neg (cutComparison (y:=y) (lt_of_not_ge hx)), add_zero, le_refl]
      have h := intervalIntegral.integral_mono_on hcd.le (hi x) intervalIntegrable_const (fun y _ => hb y)
      simpa only [F, H, r, intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h
  have hFm : Measurable F := by
    simp only [F, intervalIntegral.integral_of_le hcd.le]
    exact (hG.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc c d))).measurable
  have hFi := bounded_integrable hFm (by positivity : 0 ≤ 2*(d-c))
    (fun x => by
      rw [abs_of_nonneg ((sub_nonneg.mpr hcd.le).trans (hP x).1)]
      refine (hP x).2.trans ?_
      unfold H
      split <;> linarith) a b
  have hHm : Measurable H := (Measurable.ite measurableSet_Iic measurable_const measurable_const).mul_const _
  have hHi (s t : ℝ) := bounded_integrable hHm (by positivity : 0 ≤ 2*(d-c))
    (fun x => by unfold H; split <;> rw [abs_of_nonneg (by positivity)] <;> linarith) s t
  have ha2 : a ≤ 2 := by norm_num [a]
  have h2b : (2:ℝ) ≤ b := by norm_num [b]
  have hIntH : (∫ x in a..b, H x) = (2-a)*(2*(d-c))+(b-2)*(d-c) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hHi a 2) (hHi 2 b)]
    have H₁ : (∫ x in a..(2:ℝ), H x) = ∫ _x in a..(2:ℝ), (2*(d-c)) := by
      apply intervalIntegral.integral_congr_Ioo_of_le ha2
      intro x hx
      simp [H, hx.2.le]
    have H₂ : (∫ x in (2:ℝ)..b, H x) = ∫ _x in (2:ℝ)..b, (d-c) := by
      apply intervalIntegral.integral_congr_Ioo_of_le h2b
      intro x hx
      simp [H, not_le_of_gt hx.1]
    rw [H₁,H₂, intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  have hLower := intervalIntegral.integral_mono_on (μ:=volume) hab.le intervalIntegrable_const hFi
    (fun x _ => (hP x).1)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hLower
  have hUpper := intervalIntegral.integral_mono_on (μ:=volume) hab.le hFi (hHi a b) (fun x _ => (hP x).2)
  rw [hIntH] at hUpper
  change 1 ≤ (∫ x in a..b, F x)/((b-a)*(d-c)) ∧ (∫ x in a..b, F x)/((b-a)*(d-c)) ≤ 1+2/9
  have harea : 0 < (b-a)*(d-c) := by positivity
  constructor
  · apply (le_div_iff₀ harea).2
    simpa only [one_mul] using hLower
  · apply (div_le_iff₀ harea).2
    apply hUpper.trans
    norm_num [a,b,c,d]

private theorem gauss_can_be_worse :
    |pixelMean 2 (7/4) (23/8) (-1/100) (1/100) - midpointMean 2 2 2 (7/4) (23/8) (-1/100) (1/100)| <
      |pixelMean 2 (7/4) (23/8) (-1/100) (1/100) - gaussTwoMean 2 (7/4) (23/8) (-1/100) (1/100)| := by
  obtain ⟨h₁,h₂⟩ := thinIntegralBounds
  rw [thinMid, thinGauss, abs_of_nonneg (sub_nonneg.mpr h₁), abs_of_nonpos (by linarith)]
  linarith


private theorem score_locally_constant (N : ℕ) (z : ℂ)
    (hz : ∀ n < N, Complex.normSq (orbit z n) ≠ 4) :
    ∀ᶠ w in 𝓝 z, escapeScore N w = escapeScore N z := by
  have H (n : ℕ) (hn : n ∈ Finset.range N) : ∀ᶠ w in 𝓝 z,
      (if Complex.normSq (orbit w n) ≤ 4 then (1:ℝ) else 0) =
        (if Complex.normSq (orbit z n) ≤ 4 then (1:ℝ) else 0) := by
    have hc : Continuous (fun w : ℂ => Complex.normSq (orbit w n)) :=
      Complex.continuous_normSq.comp (orbit_continuous n)
    rcases lt_or_gt_of_ne (hz n (Finset.mem_range.mp hn)) with h | h
    · filter_upwards [hc.continuousAt.eventually_lt continuousAt_const h] with w hw
      rw [if_pos hw.le, if_pos h.le]
    · filter_upwards [continuousAt_const.eventually_lt hc.continuousAt h] with w hw
      rw [if_neg hw.not_ge, if_neg h.not_ge]
  have E := (Filter.eventually_all_finset (Finset.range N)).2 H
  filter_upwards [E] with w hw
  exact Finset.sum_congr rfl hw

theorem OMA.solution : type_of% @OMA.S_mo_426020.main := by
  exact ⟨escapeScore_spec, score_locally_constant,
    fun N _ _ _ _ _ _ hm hk hab hcd => score_rect_error N hab hcd hm hk, gauss_can_be_worse⟩
