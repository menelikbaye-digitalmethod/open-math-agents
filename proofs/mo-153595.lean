import OMAStatements.S_mo_153595

open OMA.S_mo_153595
open scoped BigOperators

namespace PrivacyReleaseProof

private noncomputable def slack (x y : ℝ) : ℝ := x * Real.log (x / y) - x + y

private theorem scalar_upper {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    slack x y ≤ (x - y) ^ 2 / y := by
  rcases hx.eq_or_lt with rfl | hx
  · unfold slack
    simp only [zero_mul, sub_zero, zero_add, zero_sub, neg_sq]
    rw [pow_two, mul_div_cancel_right₀ y hy.ne']
  have hlog := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx hy)) hx.le
  have hfactor : x * (x / y - 1) - x + y = (x - y) ^ 2 / y := by
    field_simp [hy.ne']
    ring
  unfold slack
  rw [← hfactor]
  linarith only [hlog]

private theorem scalar_lower {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx1 : x ≤ 1) (hy1 : y ≤ 1) (hac : y = 0 → x = 0) :
    (x - y) ^ 2 ≤ 4 * slack x y := by
  rcases hx.eq_or_lt with rfl | hx
  · simp only [slack, zero_sub, neg_sq, zero_mul, sub_zero, zero_add]
    nlinarith only [hy, mul_nonneg hy (sub_nonneg.mpr hy1)]
  have hypos : 0 < y := lt_of_le_of_ne hy (fun h => hx.ne' (hac h.symm))
  let a := Real.sqrt x
  let b := Real.sqrt y
  have ha0 : 0 < a := Real.sqrt_pos.mpr hx
  have hb0 : 0 < b := Real.sqrt_pos.mpr hypos
  have ha2 : a ^ 2 = x := Real.sq_sqrt hx.le
  have hb2 : b ^ 2 = y := Real.sq_sqrt hy
  have ha1 : a ≤ 1 := by simpa [a] using Real.sqrt_le_sqrt hx1
  have hb1 : b ≤ 1 := by simpa [b] using Real.sqrt_le_sqrt hy1
  have hab : b / a = Real.sqrt (y / x) := by rw [Real.sqrt_div hy]
  have hinv : Real.log (y / x) = -Real.log (x / y) := by
    rw [Real.log_div hypos.ne' hx.ne', Real.log_div hx.ne' hypos.ne']
    ring
  have hlog := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
  rw [hab, Real.log_sqrt (div_nonneg hy hx.le), hinv, ← hab] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * x by linarith only [hx])
  have hxb : x * (b / a) = a * b := by
    rw [← ha2]
    field_simp [ha0.ne']
  have hleft : 2 * x * (-Real.log (x / y) / 2) = -(x * Real.log (x / y)) := by ring
  have hright : 2 * x * (b / a - 1) = 2 * (a * b) - 2 * x := by
    rw [show 2 * x * (b / a - 1) = 2 * (x * (b / a)) - 2 * x by ring, hxb]
  rw [hleft, hright] at hmul
  have hroot : (a - b) ^ 2 ≤ slack x y := by unfold slack; nlinarith only [ha2, hb2, hmul]
  have hsquare : (a + b) ^ 2 ≤ 4 := by
    nlinarith only [mul_nonneg (show 0 ≤ 2 - (a + b) by linarith only [ha1, hb1])
      (show 0 ≤ 2 + (a + b) by linarith only [ha0, hb0])]
  calc
    (x - y) ^ 2 = (a - b) ^ 2 * (a + b) ^ 2 := by rw [← ha2, ← hb2]; ring
    _ ≤ (a - b) ^ 2 * 4 := mul_le_mul_of_nonneg_left hsquare (sq_nonneg _)
    _ ≤ 4 * slack x y := by linarith only [hroot]

private theorem pmf_le_one {X : Type*} [Fintype X] {p : X → ℝ}
    (hp : Distribution p) (x : X) : p x ≤ 1 := by
  rw [← hp.2]
  exact Finset.single_le_sum (fun i _ => hp.1 i) (Finset.mem_univ x)

private theorem sum_slack {X : Type*} [Fintype X] {p q : X → ℝ}
    (hp : Distribution p) (hq : Distribution q) : (∑ x, slack (q x) (p x)) = kl q p := by
  simp only [slack, Finset.sum_add_distrib, Finset.sum_sub_distrib, hp.2, hq.2]
  unfold kl
  ring

private theorem kl_lower {X : Type*} [Fintype X] {p q : X → ℝ}
    (hp : Distribution p) (hq : Distribution q) (hac : ∀ x, p x = 0 → q x = 0) :
    squaredNorm (fun x => q x - p x) ≤ 4 * kl q p := by
  rw [← sum_slack hp hq, Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ =>
    scalar_lower (hq.1 x) (hp.1 x) (pmf_le_one hq x) (pmf_le_one hp x) (hac x)

private theorem kl_nonneg {X : Type*} [Fintype X] {p q : X → ℝ}
    (hp : Distribution p) (hq : Distribution q) (hac : ∀ x, p x = 0 → q x = 0) :
    0 ≤ kl q p := by
  have hnorm : 0 ≤ squaredNorm (fun x => q x - p x) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [kl_lower hp hq hac, hnorm]

private theorem kl_zero {X : Type*} [Fintype X] {p q : X → ℝ}
    (hp : Distribution p) (hq : Distribution q) (hac : ∀ x, p x = 0 → q x = 0) :
    kl q p = 0 ↔ q = p := by
  constructor
  · intro hk
    have hnorm := kl_lower hp hq hac
    rw [hk, mul_zero] at hnorm
    funext x
    have hsq : (q x - p x) ^ 2 ≤ 0 :=
      (Finset.single_le_sum (fun i _ => sq_nonneg (q i - p i)) (Finset.mem_univ x)).trans hnorm
    nlinarith only [hsq, sq_nonneg (q x - p x)]
  · rintro rfl
    simp [kl]

private theorem kl_upper {X : Type*} [Fintype X] {p q : X → ℝ}
    (hp : Distribution p) (hq : Distribution q) {η : ℝ} (hη : 0 < η)
    (hηle : ∀ x, η ≤ p x) : η * kl q p ≤ squaredNorm (fun x => q x - p x) := by
  rw [← sum_slack hp hq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  have hpos := hη.trans_le (hηle x)
  have hbound := scalar_upper (hq.1 x) hpos
  have hdiv := (div_le_div_of_nonneg_left (sq_nonneg (q x - p x)) hη (hηle x))
  have h := mul_le_mul_of_nonneg_left (hbound.trans hdiv) hη.le
  have hcancel : η * ((q x - p x) ^ 2 / η) = (q x - p x) ^ 2 := by
    rw [mul_comm, div_mul_cancel₀ _ hη.ne']
  simpa only [hcancel] using h


private theorem push_sum {X V : Type*} [Fintype X] [Fintype V] {C : V → X → ℝ}
    (hC : Kernel C) (p : X → ℝ) : (∑ v, push C p v) = ∑ x, p x := by
  unfold push
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hC.2, one_mul]

private theorem push_distribution {X V : Type*} [Fintype X] [Fintype V]
    {C : V → X → ℝ} (hC : Kernel C) {p : X → ℝ} (hp : Distribution p) :
    Distribution (push C p) :=
  ⟨fun v => Finset.sum_nonneg fun x _ => mul_nonneg (hC.1 v x) (hp.1 x),
    (push_sum hC p).trans hp.2⟩

private theorem push_support {X V : Type*} [Fintype X] [Fintype V] {C : V → X → ℝ}
    (hC : Kernel C) {p : X → ℝ} (hp : ∀ x, 0 < p x) (q : X → ℝ) (v : V)
    (hv : push C p v = 0) : push C q v = 0 := by
  have hz (x : X) : C v x * p x = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => mul_nonneg (hC.1 v x) (hp x).le)).mp
      hv x (Finset.mem_univ x)
  exact Finset.sum_eq_zero fun x _ => by
    rw [(mul_eq_zero.mp (hz x)).resolve_right (hp x).ne', zero_mul]

private theorem push_sub {X V : Type*} [Fintype X] (C : V → X → ℝ) (q p : X → ℝ) :
    push C (fun x => q x - p x) = fun v => push C q v - push C p v := by
  funext v
  simp only [push, mul_sub, Finset.sum_sub_distrib]

private theorem joint_information {X Z : Type*} [Fintype X] [Fintype Z]
    (p : X → ℝ) (w : Z → ℝ) (q : Z → X → ℝ) :
    information p w q =
      ∑ x, ∑ z, (w z * q z x) * Real.log ((w z * q z x) / (p x * w z)) := by
  unfold information kl
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hz : w z = 0
  · simp [hz]
  · rw [mul_comm (p x) (w z), mul_div_mul_left _ _ hz, mul_assoc]

private theorem posterior_equiv {X Z : Type*} [Fintype X] [Fintype Z] {p : X → ℝ}
    (hp : Distribution p) (hpos : ∀ x, 0 < p x) (K : X → Z → ℝ) :
    (∀ x, Distribution (K x)) ↔
      ∃ (w : Z → ℝ) (q : Z → X → ℝ), Release p w q ∧
        ∀ x z, p x * K x z = w z * q z x := by
  constructor
  · intro hK
    let w (z : Z) := ∑ x, p x * K x z
    have hw_nonneg (z : Z) : 0 ≤ w z := Finset.sum_nonneg fun x _ =>
      mul_nonneg (hp.1 x) ((hK x).1 z)
    have hw : Distribution w := by
      refine ⟨hw_nonneg, ?_⟩
      change (∑ z : Z, ∑ x : X, p x * K x z) = 1
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, fun x => (hK x).2, mul_one, hp.2]
    let q (z : Z) (x : X) := if w z = 0 then p x else p x * K x z / w z
    have hq (z : Z) : Distribution (q z) := by
      by_cases hz : w z = 0
      · simpa only [q, if_pos hz] using hp
      · refine ⟨fun x => ?_, ?_⟩
        · simpa only [q, if_neg hz] using
            div_nonneg (mul_nonneg (hp.1 x) ((hK x).1 z)) (hw_nonneg z)
        · simp only [q, if_neg hz, ← Finset.sum_div]
          change w z / w z = 1
          exact div_self hz
    have hjoint (x : X) (z : Z) : p x * K x z = w z * q z x := by
      by_cases hz : w z = 0
      · simp only [q, if_pos hz, hz, zero_mul]
        exact (Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ => mul_nonneg (hp.1 i) ((hK i).1 z))).mp hz x (Finset.mem_univ x)
      · simp only [q, if_neg hz]
        rw [mul_comm (w z) (p x * K x z / w z), div_mul_cancel₀ _ hz]
    refine ⟨w, q, ⟨hw, hq, ?_⟩, hjoint⟩
    intro x
    simp only [← hjoint, ← Finset.mul_sum, (hK x).2, mul_one]
  · rintro ⟨w, q, hr, hjoint⟩ x
    refine ⟨fun z => ?_, ?_⟩
    · have hz : 0 ≤ p x * K x z := hjoint x z ▸ mul_nonneg (hr.1.1 z) ((hr.2.1 z).1 x)
      by_contra! h
      exact hz.not_gt (mul_neg_of_pos_of_neg (hpos x) h)
    · apply (mul_left_cancel₀ (hpos x).ne')
      rw [Finset.mul_sum, mul_one]
      simpa only [hjoint] using hr.2.2 x

private theorem needed_kernel {X V Z : Type*} [Fintype X] [Fintype V] [Fintype Z]
    {p : X → ℝ} {C : V → X → ℝ} (hp : Distribution p) (hpos : ∀ x, 0 < p x)
    (hC : Kernel C) {w : Z → ℝ} {q : Z → X → ℝ} (hr : Release p w q)
    (hzero : information (push C p) w (fun z => push C (q z)) = 0)
    (huseful : 0 < information p w q) : ∃ h : X → ℝ, h ≠ 0 ∧ push C h = 0 := by
  have hpre (z : Z) : 0 ≤ kl (q z) p :=
    kl_nonneg hp (hr.2.1 z) fun x hx => ((hpos x).ne' hx).elim
  have hpost (z : Z) : 0 ≤ kl (push C (q z)) (push C p) :=
    kl_nonneg (push_distribution hC hp) (push_distribution hC (hr.2.1 z))
      (push_support hC hpos (q z))
  have hsome : ∃ z : Z, 0 < w z * kl (q z) p := by
    by_contra! h
    exact (not_lt_of_ge (Finset.sum_nonpos fun z _ => h z)) huseful
  obtain ⟨z, hboth⟩ := hsome
  have hpair : 0 < w z ∧ 0 < kl (q z) p := by
    rcases mul_pos_iff.mp hboth with ha | ha
    · exact ha
    · exact (not_lt_of_ge (hr.1.1 z) ha.1).elim
  have hpostzero : w z * kl (push C (q z)) (push C p) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hr.1.1 i) (hpost i))).mp
      hzero z (Finset.mem_univ z)
  have hsame : push C (q z) = push C p :=
    (kl_zero (push_distribution hC hp) (push_distribution hC (hr.2.1 z))
      (push_support hC hpos (q z))).mp ((mul_eq_zero.mp hpostzero).resolve_left hpair.1.ne')
  have hdiff : q z ≠ p := fun heq => hpair.2.ne'
    ((kl_zero hp (hr.2.1 z) (fun x hx => ((hpos x).ne' hx).elim)).mpr heq)
  refine ⟨fun x => q z x - p x, ?_, ?_⟩
  · intro heq
    apply hdiff
    funext x
    exact sub_eq_zero.mp (congrFun heq x)
  · rw [push_sub, hsame]
    exact funext fun v => sub_self _

private theorem binary_release {X V : Type*} [Fintype X] [Fintype V]
    {p : X → ℝ} {C : V → X → ℝ} (hp : Distribution p) (hpos : ∀ x, 0 < p x)
    (hC : Kernel C) (hker : ∃ h : X → ℝ, h ≠ 0 ∧ push C h = 0) :
    ∃ q : Bool → X → ℝ,
      Release p (fun _ => 1 / 2) q ∧
      information (push C p) (fun _ : Bool => 1 / 2) (fun z => push C (q z)) = 0 ∧
      0 < information p (fun _ : Bool => 1 / 2) q := by
  obtain ⟨h, hne, hch⟩ := hker
  have hsum := push_sum hC h
  rw [hch] at hsum
  have hzero : (∑ x, h x) = 0 := by simpa using hsum.symm
  let M := 1 + ∑ x, |h x| / p x
  have hsnonneg : 0 ≤ ∑ x, |h x| / p x :=
    Finset.sum_nonneg fun x _ => div_nonneg (abs_nonneg _) (hpos x).le
  have hM : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one hsnonneg
  let t := 1 / M
  have ht : 0 < t := div_pos zero_lt_one hM
  have hscale (x : X) : |t * h x| ≤ p x := by
    have hsingle : |h x| / p x ≤ ∑ y, |h y| / p y :=
      Finset.single_le_sum (fun y _ => div_nonneg (abs_nonneg _) (hpos y).le) (Finset.mem_univ x)
    have hle : |h x| / p x ≤ M := by dsimp [M]; linarith only [hsingle]
    have hb := (div_le_iff₀ (hpos x)).mp hle
    rw [abs_mul, abs_of_nonneg ht.le]
    change (1 / M) * |h x| ≤ p x
    rw [div_mul_eq_mul_div, one_mul]
    exact (div_le_iff₀ hM).mpr (by simpa only [mul_comm] using hb)
  let s (b : Bool) := if b then t else -t
  let q (b : Bool) : X → ℝ := fun x => p x + s b * h x
  have hq (b : Bool) : Distribution (q b) := by
    refine ⟨fun x => ?_, ?_⟩
    · have hscale' := abs_le.mp (hscale x)
      cases b <;> simp only [q, s, Bool.false_eq_true, if_false, if_true]
      · linarith only [hscale'.2]
      · linarith only [hscale'.1]
    · simp only [q, Finset.sum_add_distrib, ← Finset.mul_sum, hp.2, hzero, mul_zero, add_zero]
  have hrelease : Release p (fun _ => 1 / 2) q := by
    refine ⟨⟨fun _ => by norm_num, by norm_num [Fintype.sum_bool]⟩, hq, ?_⟩
    intro x
    simp only [Fintype.sum_bool, q, s, if_true, Bool.false_eq_true, if_false]
    ring
  have hpriv (b : Bool) : push C (q b) = push C p := by
    funext v
    have hv : push C h v = 0 := congrFun hch v
    unfold push at hv
    simp only [q, push, mul_add, Finset.sum_add_distrib]
    have hsum' : (∑ x, C v x * (s b * h x)) = s b * (∑ x, C v x * h x) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hsum', hv, mul_zero, add_zero]
  have hpdiff : q true ≠ p := by
    intro heq
    apply hne
    funext x
    have hex : p x + t * h x = p x := by simpa [q, s] using congrFun heq x
    have hmul : t * h x = 0 := by linarith only [hex]
    exact (mul_eq_zero.mp hmul).resolve_left ht.ne'
  have hqtrue : 0 < kl (q true) p := lt_of_le_of_ne
    (kl_nonneg hp (hq true) fun x hx => ((hpos x).ne' hx).elim)
    (fun hv => hpdiff ((kl_zero hp (hq true) (fun x hx => ((hpos x).ne' hx).elim)).mp hv.symm))
  have hqfalse : 0 ≤ kl (q false) p :=
    kl_nonneg hp (hq false) fun x hx => ((hpos x).ne' hx).elim
  refine ⟨q, hrelease, ?_, ?_⟩
  · simp [information, hpriv, kl]
  · simp only [information, Fintype.sum_bool]
    linarith only [hqtrue, hqfalse]

private theorem quantitative {X V Z : Type*} [Fintype X] [Fintype V] [Fintype Z]
    {p : X → ℝ} {C : V → X → ℝ} (hp : Distribution p) (hpos : ∀ x, 0 < p x)
    (hC : Kernel C) {w : Z → ℝ} {q : Z → X → ℝ} {η κ : ℝ}
    (hr : Release p w q) (hη : 0 < η) (hlower : ∀ x, η ≤ p x) (hκ : 0 < κ)
    (hnorm : ∀ h : X → ℝ, (∑ x, h x) = 0 → κ * squaredNorm h ≤ squaredNorm (push C h)) :
    κ * η * information p w q ≤ 4 * information (push C p) w (fun z => push C (q z)) := by
  have hpoint (z : Z) : κ * η * kl (q z) p ≤ 4 * kl (push C (q z)) (push C p) := by
    have hsum : (∑ x, (q z x - p x)) = 0 := by
      rw [Finset.sum_sub_distrib, (hr.2.1 z).2, hp.2, sub_self]
    calc
      _ = κ * (η * kl (q z) p) := by ring
      _ ≤ κ * squaredNorm (fun x => q z x - p x) :=
        mul_le_mul_of_nonneg_left (kl_upper hp (hr.2.1 z) hη hlower) hκ.le
      _ ≤ squaredNorm (push C (fun x => q z x - p x)) := hnorm _ hsum
      _ ≤ _ := by
        rw [push_sub]
        exact kl_lower (push_distribution hC hp) (push_distribution hC (hr.2.1 z))
          (push_support hC hpos (q z))
  simp only [information, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  simpa only [mul_left_comm, mul_comm, mul_assoc] using
    mul_le_mul_of_nonneg_left (hpoint z) (hr.1.1 z)

end PrivacyReleaseProof

theorem OMA.solution : type_of% @OMA.S_mo_153595.main := by
  intro X V _ _ p C hp hpos hC
  refine ⟨?_, ?_, ?_, PrivacyReleaseProof.binary_release hp hpos hC, ?_⟩
  · intro Z _ w q
    exact PrivacyReleaseProof.joint_information p w q
  · intro Z _ K
    exact PrivacyReleaseProof.posterior_equiv hp hpos K
  · intro Z _ w q hr hz hu
    exact PrivacyReleaseProof.needed_kernel hp hpos hC hr hz hu
  · intro Z _ w q η κ hr hη hlow hκ hnorm
    exact PrivacyReleaseProof.quantitative hp hpos hC hr hη hlow hκ hnorm
