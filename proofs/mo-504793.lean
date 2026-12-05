import OMAStatements.S_mo_504793

namespace OMA.P_mo_504793

open OMA.S_mo_504793

noncomputable section

/-- Counterexample group `ℚ_[2] ⋊ ℤ`, where `n ∈ ℤ` acts on `ℚ_[2]` by multiplication by `2 ^ n`. -/
structure Aff2 where
  x : ℚ_[2]
  n : ℤ

lemma Aff2.ext {a b : Aff2} (hx : a.x = b.x) (hn : a.n = b.n) : a = b := by
  cases a; cases b; congr

def toProd : Aff2 ≃ ℚ_[2] × ℤ where
  toFun g := (g.x, g.n)
  invFun p := ⟨p.1, p.2⟩
  left_inv g := by cases g; rfl
  right_inv p := by cases p; rfl

instance : TopologicalSpace Aff2 :=
  TopologicalSpace.induced toProd inferInstance

def toProdHomeo : Aff2 ≃ₜ ℚ_[2] × ℤ where
  toEquiv := toProd
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance : T2Space Aff2 :=
  toProdHomeo.isEmbedding.t2Space

instance : LocallyCompactSpace Aff2 :=
  toProdHomeo.isClosedEmbedding.locallyCompactSpace

instance : TotallyDisconnectedSpace Aff2 :=
  ⟨fun s _ hs a ha b hb =>
    toProdHomeo.injective ((hs.image _ toProdHomeo.continuous.continuousOn).subsingleton
      ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)⟩

lemma two_ne_zero_padic : (2 : ℚ_[2]) ≠ 0 := by
  norm_num

instance : Group Aff2 where
  one := ⟨0, 0⟩
  mul a b := ⟨a.x + (2 : ℚ_[2]) ^ a.n * b.x, a.n + b.n⟩
  inv a := ⟨-((2 : ℚ_[2]) ^ (-a.n) * a.x), -a.n⟩
  mul_assoc a b c := by
    apply Aff2.ext
    · change (a.x + (2 : ℚ_[2]) ^ a.n * b.x) + (2 : ℚ_[2]) ^ (a.n + b.n) * c.x =
        a.x + (2 : ℚ_[2]) ^ a.n * (b.x + (2 : ℚ_[2]) ^ b.n * c.x)
      rw [zpow_add₀ two_ne_zero_padic]
      ring
    · exact add_assoc a.n b.n c.n
  one_mul a := by
    apply Aff2.ext
    · change (0 : ℚ_[2]) + (2 : ℚ_[2]) ^ (0 : ℤ) * a.x = a.x
      simp
    · exact zero_add a.n
  mul_one a := by
    apply Aff2.ext
    · change a.x + (2 : ℚ_[2]) ^ a.n * 0 = a.x
      simp
    · exact add_zero a.n
  inv_mul_cancel a := by
    apply Aff2.ext
    · change -((2 : ℚ_[2]) ^ (-a.n) * a.x) + (2 : ℚ_[2]) ^ (-a.n) * a.x = 0
      exact neg_add_cancel _
    · exact neg_add_cancel a.n

lemma continuous_aff2_x : Continuous (fun g : Aff2 => g.x) :=
  continuous_fst.comp toProdHomeo.continuous

lemma continuous_aff2_n : Continuous (fun g : Aff2 => g.n) :=
  continuous_snd.comp toProdHomeo.continuous

instance : IsTopologicalGroup Aff2 where
  continuous_mul := by
    rw [continuous_induced_rng]
    refine Continuous.prodMk ?_ ?_
    · have h1 : Continuous (fun p : Aff2 × Aff2 => p.1.x) :=
        continuous_aff2_x.comp continuous_fst
      have h2 : Continuous (fun p : Aff2 × Aff2 => (2 : ℚ_[2]) ^ p.1.n) :=
        continuous_of_discreteTopology.comp (continuous_aff2_n.comp continuous_fst)
      have h3 : Continuous (fun p : Aff2 × Aff2 => p.2.x) :=
        continuous_aff2_x.comp continuous_snd
      exact h1.add (h2.mul h3)
    · have h1 : Continuous (fun p : Aff2 × Aff2 => p.1.n) :=
        continuous_aff2_n.comp continuous_fst
      have h2 : Continuous (fun p : Aff2 × Aff2 => p.2.n) :=
        continuous_aff2_n.comp continuous_snd
      exact h1.add h2
  continuous_inv := by
    rw [continuous_induced_rng]
    refine Continuous.prodMk ?_ ?_
    · have h1 : Continuous (fun a : Aff2 => (2 : ℚ_[2]) ^ (-a.n)) :=
        continuous_of_discreteTopology.comp continuous_aff2_n.neg
      exact (h1.mul continuous_aff2_x).neg
    · exact continuous_aff2_n.neg

lemma norm_two_zpow (k : ℤ) : ‖(2 : ℚ_[2]) ^ k‖ = (2 : ℝ) ^ (-k) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa using (Padic.norm_p_zpow (p := 2) k)

lemma norm_add_eq_of_lt {a b : ℚ_[2]} (h : ‖b‖ < ‖a‖) : ‖a + b‖ = ‖a‖ := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le]

lemma norm_sub_eq_of_lt {a b : ℚ_[2]} (h : ‖b‖ < ‖a‖) : ‖a - b‖ = ‖a‖ := by
  rw [sub_eq_add_neg]
  exact norm_add_eq_of_lt (by simpa using h)

/-- The compact open subgroup `K0 = ℤ_[2] × {0}` of `Aff2`. -/
def K0 : CompactOpenSubgroup Aff2 where
  carrier := {g : Aff2 | ‖g.x‖ ≤ 1 ∧ g.n = 0}
  mul_mem' := by
    rintro a b ⟨ha, han⟩ ⟨hb, hbn⟩
    refine ⟨?_, by change a.n + b.n = 0; omega⟩
    change ‖a.x + (2 : ℚ_[2]) ^ a.n * b.x‖ ≤ 1
    rw [han, zpow_zero, one_mul]
    exact (IsUltrametricDist.norm_add_le_max a.x b.x).trans (max_le ha hb)
  one_mem' := ⟨by change ‖(0 : ℚ_[2])‖ ≤ 1; simp, rfl⟩
  inv_mem' := by
    rintro a ⟨ha, han⟩
    refine ⟨?_, by change -a.n = 0; omega⟩
    change ‖-((2 : ℚ_[2]) ^ (-a.n) * a.x)‖ ≤ 1
    rw [han, neg_zero, zpow_zero, one_mul, norm_neg]
    exact ha
  isOpen' := by
    have h : ({g : Aff2 | ‖g.x‖ ≤ 1 ∧ g.n = 0} : Set Aff2) =
        toProdHomeo ⁻¹' (Metric.closedBall (0 : ℚ_[2]) 1 ×ˢ {(0 : ℤ)}) := by
      ext g
      simp [toProdHomeo, toProd, Metric.mem_closedBall, dist_zero_right]
    rw [h]
    exact ((IsUltrametricDist.isOpen_closedBall (0 : ℚ_[2]) one_ne_zero).prod
      (isOpen_discrete _)).preimage toProdHomeo.continuous
  isCompact' := by
    have h : ({g : Aff2 | ‖g.x‖ ≤ 1 ∧ g.n = 0} : Set Aff2) =
        toProdHomeo ⁻¹' (Metric.closedBall (0 : ℚ_[2]) 1 ×ˢ {(0 : ℤ)}) := by
      ext g
      simp [toProdHomeo, toProd, Metric.mem_closedBall, dist_zero_right]
    rw [h]
    exact toProdHomeo.isCompact_preimage.mpr
      ((isCompact_closedBall (0 : ℚ_[2]) 1).prod isCompact_singleton)

lemma shift_zpow (m : ℤ) : (⟨0, 1⟩ : Aff2) ^ m = ⟨0, m⟩ := by
  induction m using Int.induction_on with
  | zero => rfl
  | succ k ih =>
    rw [zpow_add, ih, zpow_one]
    apply Aff2.ext
    · change (0 : ℚ_[2]) + (2 : ℚ_[2]) ^ (k : ℤ) * 0 = 0
      simp
    · rfl
  | pred k ih =>
    rw [zpow_sub, ih, zpow_one]
    apply Aff2.ext
    · change (0 : ℚ_[2]) + (2 : ℚ_[2]) ^ (-k : ℤ) * -((2 : ℚ_[2]) ^ (-1 : ℤ) * 0) = 0
      simp
    · change (-k : ℤ) + (-1 : ℤ) = -(k : ℤ) - 1
      omega

lemma compactly_generated_Aff2 :
    ∃ C : Set Aff2, IsCompact C ∧ Subgroup.closure C = ⊤ := by
  refine ⟨(K0.toSubgroup : Set Aff2) ∪ {⟨0, 1⟩},
    K0.isCompact'.union isCompact_singleton, ?_⟩
  rw [eq_top_iff]
  intro g _
  have ht : (⟨0, 1⟩ : Aff2) ∈ Subgroup.closure ((K0.toSubgroup : Set Aff2) ∪ {⟨0, 1⟩}) :=
    Subgroup.subset_closure (Or.inr rfl)
  have hpow : ∀ m : ℤ, (⟨0, m⟩ : Aff2) ∈
      Subgroup.closure ((K0.toSubgroup : Set Aff2) ∪ {⟨0, 1⟩}) := fun m => by
    rw [← shift_zpow m]
    exact Subgroup.zpow_mem _ ht m
  obtain ⟨k, hk⟩ := exists_nat_gt ‖g.x‖
  have h2k : ‖g.x‖ ≤ (2 : ℝ) ^ (k : ℤ) := by
    have hnat : (k : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := k))
    rw [zpow_natCast]
    exact hk.le.trans hnat
  have hu : (⟨(2 : ℚ_[2]) ^ (k : ℤ) * g.x, 0⟩ : Aff2) ∈ K0.toSubgroup := by
    refine ⟨?_, rfl⟩
    rw [norm_mul, norm_two_zpow]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (k : ℤ) := by positivity
    calc
      (2 : ℝ) ^ (-(k : ℤ)) * ‖g.x‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) * (2 : ℝ) ^ (k : ℤ) := by
        gcongr
      _ = 1 := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
  have hu_cl : (⟨(2 : ℚ_[2]) ^ (k : ℤ) * g.x, 0⟩ : Aff2) ∈
      Subgroup.closure ((K0.toSubgroup : Set Aff2) ∪ {⟨0, 1⟩}) :=
    Subgroup.subset_closure (Or.inl hu)
  have hprod : (⟨0, -(k : ℤ)⟩ : Aff2) * ⟨(2 : ℚ_[2]) ^ (k : ℤ) * g.x, 0⟩ *
      ⟨0, (k : ℤ) + g.n⟩ = g := by
    apply Aff2.ext
    · change (0 + (2 : ℚ_[2]) ^ (-(k : ℤ)) * ((2 : ℚ_[2]) ^ (k : ℤ) * g.x)) +
        (2 : ℚ_[2]) ^ (-(k : ℤ) + 0) * 0 = g.x
      rw [mul_zero, add_zero, zero_add, ← mul_assoc, ← zpow_add₀ two_ne_zero_padic]
      simp
    · change (-(k : ℤ) + 0) + ((k : ℤ) + g.n) = g.n
      omega
  rw [← hprod]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (hpow _) hu_cl) (hpow _)

/-- The filtration condition: `f(x + h, m) = f(x, m)` whenever `‖h‖ ≤ 2^(-N) * ‖x‖`. -/
def inAN (N : ℕ) (f : HeckeAlgebra Aff2 K0) : Prop :=
  ∀ (x h : ℚ_[2]) (m : ℤ), ‖h‖ ≤ (2 : ℝ) ^ (-(N : ℤ)) * ‖x‖ →
    f.toFun ⟨x + h, m⟩ = f.toFun ⟨x, m⟩

lemma inAN_mono {N M : ℕ} (hNM : N ≤ M) {f : HeckeAlgebra Aff2 K0} (hf : inAN N f) :
    inAN M f := by
  intro x h m hh
  apply hf x h m
  have hpow : (2 : ℝ) ^ (-(M : ℤ)) ≤ (2 : ℝ) ^ (-(N : ℤ)) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  exact hh.trans (mul_le_mul_of_nonneg_right hpow (norm_nonneg x))

lemma inAN_of_support_bounded (N : ℕ) (hN : 1 ≤ N) (f : HeckeAlgebra Aff2 K0)
    (hb : ∀ g : Aff2, f.toFun g ≠ 0 → ‖g.x‖ ≤ (2 : ℝ) ^ (N : ℤ)) : inAN N f := by
  intro x h m hh
  by_cases hx : ‖x‖ ≤ (2 : ℝ) ^ (N : ℤ)
  · have hh1 : ‖h‖ ≤ 1 := by
      calc
        ‖h‖ ≤ (2 : ℝ) ^ (-(N : ℤ)) * ‖x‖ := hh
        _ ≤ (2 : ℝ) ^ (-(N : ℤ)) * (2 : ℝ) ^ (N : ℤ) := by gcongr
        _ = 1 := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
    have hk : (⟨h, 0⟩ : Aff2) ∈ K0.toSubgroup := ⟨hh1, rfl⟩
    have hmul : (⟨h, 0⟩ : Aff2) * ⟨x, m⟩ = ⟨x + h, m⟩ := by
      apply Aff2.ext
      · change h + (2 : ℚ_[2]) ^ (0 : ℤ) * x = x + h
        simp [add_comm]
      · exact zero_add m
    rw [← hmul, f.left_inv ⟨h, 0⟩ hk ⟨x, m⟩]
  · push Not at hx
    have hxpos : 0 < ‖x‖ := lt_trans (by positivity) hx
    have hpow_lt : (2 : ℝ) ^ (-(N : ℤ)) < 1 := by
      rw [zpow_neg]
      have hgt : (1 : ℝ) < (2 : ℝ) ^ (N : ℤ) := by
        calc
          (1 : ℝ) = (2 : ℝ) ^ (0 : ℤ) := by simp
          _ < (2 : ℝ) ^ (N : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by omega)
      exact inv_lt_one_of_one_lt₀ hgt
    have hhlt : ‖h‖ < ‖x‖ :=
      hh.trans_lt (by nlinarith)
    have hxh : ‖x + h‖ = ‖x‖ := norm_add_eq_of_lt hhlt
    have hf1 : f.toFun ⟨x + h, m⟩ = 0 := by
      by_contra hne
      linarith [hb ⟨x + h, m⟩ hne]
    have hf2 : f.toFun ⟨x, m⟩ = 0 := by
      by_contra hne
      linarith [hb ⟨x, m⟩ hne]
    rw [hf1, hf2]

lemma exists_inAN (f : HeckeAlgebra Aff2 K0) : ∃ N : ℕ, 1 ≤ N ∧ inAN N f := by
  have hcomp : IsCompact ((fun g : Aff2 => ‖g.x‖) '' tsupport f.toFun) :=
    f.compact_support.image (continuous_norm.comp continuous_aff2_x)
  obtain ⟨M, hM⟩ := hcomp.bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt (max M 1)
  refine ⟨n + 1, by omega, inAN_of_support_bounded (n + 1) (by omega) f fun g hg => ?_⟩
  have hgx : ‖g.x‖ ≤ M := hM ⟨g, subset_tsupport f.toFun hg, rfl⟩
  have hnat : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + 1 : ℕ) := by
    exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := n + 1))
  rw [zpow_natCast]
  have h1 : M ≤ (n : ℝ) := (le_max_left M 1).trans hn.le
  have h2 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  exact hgx.trans (h1.trans (h2.trans hnat))

lemma leftRel_K0_iff {a b : Aff2} :
    a⁻¹ * b ∈ K0.toSubgroup ↔ a.n = b.n ∧ ‖b.x - a.x‖ ≤ (2 : ℝ) ^ (-a.n) := by
  constructor
  · rintro ⟨hx, hn⟩
    have han : a.n = b.n := by
      change -a.n + b.n = 0 at hn
      omega
    refine ⟨han, ?_⟩
    change ‖-((2 : ℚ_[2]) ^ (-a.n) * a.x) + (2 : ℚ_[2]) ^ (-a.n) * b.x‖ ≤ 1 at hx
    have heq : -((2 : ℚ_[2]) ^ (-a.n) * a.x) + (2 : ℚ_[2]) ^ (-a.n) * b.x =
        (2 : ℚ_[2]) ^ (-a.n) * (b.x - a.x) := by ring
    rw [heq, norm_mul, norm_two_zpow, neg_neg] at hx
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-a.n) := by positivity
    calc
      ‖b.x - a.x‖ = (2 : ℝ) ^ (-a.n) * ((2 : ℝ) ^ a.n * ‖b.x - a.x‖) := by
        rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        simp
      _ ≤ (2 : ℝ) ^ (-a.n) * 1 := by gcongr
      _ = (2 : ℝ) ^ (-a.n) := mul_one _
  · rintro ⟨han, hx⟩
    refine ⟨?_, by change -a.n + b.n = 0; omega⟩
    change ‖-((2 : ℚ_[2]) ^ (-a.n) * a.x) + (2 : ℚ_[2]) ^ (-a.n) * b.x‖ ≤ 1
    have heq : -((2 : ℚ_[2]) ^ (-a.n) * a.x) + (2 : ℚ_[2]) ^ (-a.n) * b.x =
        (2 : ℚ_[2]) ^ (-a.n) * (b.x - a.x) := by ring
    rw [heq, norm_mul, norm_two_zpow, neg_neg]
    calc
      (2 : ℝ) ^ a.n * ‖b.x - a.x‖ ≤ (2 : ℝ) ^ a.n * (2 : ℝ) ^ (-a.n) := by gcongr
      _ = 1 := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp

/-- Well-defined predicate on left cosets `Aff2 ⧸ K0`: `2^(-k) < ‖x‖ ∧ ‖x‖ ≤ ‖y‖`. -/
def bigCoset (x : ℚ_[2]) (q : Aff2 ⧸ K0.toSubgroup) : Prop :=
  Quotient.liftOn' q (fun g : Aff2 => (2 : ℝ) ^ (-g.n) < ‖x‖ ∧ ‖x‖ ≤ ‖g.x‖) (by
    intro a b hab
    rw [QuotientGroup.leftRel_apply, leftRel_K0_iff] at hab
    obtain ⟨han, hba⟩ := hab
    apply propext
    rw [← han]
    constructor
    · rintro ⟨hk, ha⟩
      refine ⟨hk, ?_⟩
      have hlt : ‖b.x - a.x‖ < ‖a.x‖ := hba.trans_lt (hk.trans_le ha)
      have hbx : ‖b.x‖ = ‖a.x‖ := by
        have : b.x = a.x + (b.x - a.x) := by ring
        rw [this]
        exact norm_add_eq_of_lt hlt
      rw [hbx]
      exact ha
    · rintro ⟨hk, hb⟩
      refine ⟨hk, ?_⟩
      have hab' : ‖a.x - b.x‖ ≤ (2 : ℝ) ^ (-a.n) := by
        rw [norm_sub_rev]
        exact hba
      have hlt : ‖a.x - b.x‖ < ‖b.x‖ := hab'.trans_lt (hk.trans_le hb)
      have hax : ‖a.x‖ = ‖b.x‖ := by
        have : a.x = b.x + (a.x - b.x) := by ring
        rw [this]
        exact norm_add_eq_of_lt hlt
      rw [hax]
      exact hb)

lemma convTerm_support_finite (f g : HeckeAlgebra Aff2 K0) (z : Aff2) :
    (Function.support (convTerm f g z)).Finite := by
  have : DiscreteTopology (Aff2 ⧸ K0.toSubgroup) := QuotientGroup.discreteTopology K0.isOpen'
  refine ((f.compact_support.image continuous_quotient_mk').finite_of_discrete).subset ?_
  intro q hq
  refine Quotient.inductionOn' q (fun y hy => ?_) hq
  simp only [Function.mem_support] at hy
  have hfy : f.toFun y ≠ 0 := fun h0 => hy (by change f.toFun y * g.toFun (y⁻¹ * z) = 0; simp [h0])
  exact ⟨y, subset_tsupport f.toFun hfy, rfl⟩

lemma inAN_mul (N : ℕ) (hN : 1 ≤ N) {f g : HeckeAlgebra Aff2 K0}
    (hf : inAN N f) (hg : inAN N g) : inAN N (f * g) := by
  classical
  intro x h m hh
  by_cases hx0 : x = 0
  · subst hx0
    simp only [norm_zero, mul_zero, norm_le_zero_iff] at hh
    subst hh
    simp
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hpow_lt : (2 : ℝ) ^ (-(N : ℤ)) < 1 := by
    rw [zpow_neg]
    have hgt : (1 : ℝ) < (2 : ℝ) ^ (N : ℤ) := by
      calc
        (1 : ℝ) = (2 : ℝ) ^ (0 : ℤ) := by simp
        _ < (2 : ℝ) ^ (N : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by omega)
    exact inv_lt_one_of_one_lt₀ hgt
  have hhlt : ‖h‖ < ‖x‖ := hh.trans_lt (by nlinarith)
  change convFun f g ⟨x + h, m⟩ = convFun f g ⟨x, m⟩
  dsimp [convFun]
  have hsplit : ∀ (z : Aff2),
      (∑ᶠ q : Aff2 ⧸ K0.toSubgroup, convTerm f g z q) =
        (∑ᶠ q : Aff2 ⧸ K0.toSubgroup, if bigCoset x q then convTerm f g z q else 0) +
        (∑ᶠ q : Aff2 ⧸ K0.toSubgroup, if ¬ bigCoset x q then convTerm f g z q else 0) := by
    intro z
    have hfin := convTerm_support_finite f g z
    have hfin1 : (Function.support fun q => if bigCoset x q then convTerm f g z q else 0).Finite :=
      hfin.subset (fun q hq => by
        simp only [Function.mem_support] at hq ⊢
        split_ifs at hq
        · exact hq
        · exact False.elim (hq rfl))
    have hfin2 : (Function.support fun q => if ¬ bigCoset x q then convTerm f g z q else 0).Finite :=
      hfin.subset (fun q hq => by
        simp only [Function.mem_support] at hq ⊢
        by_cases hb : bigCoset x q
        · simp [hb] at hq
        · simpa [hb] using hq)
    rw [← finsum_add_distrib hfin1 hfin2]
    refine finsum_congr fun q => ?_
    by_cases hb : bigCoset x q <;> simp [hb]
  rw [hsplit ⟨x + h, m⟩, hsplit ⟨x, m⟩]
  congr 1
  · -- Part 1: bigCoset x q, shift by ⟨h, 0⟩
    have heq : (∑ᶠ q : Aff2 ⧸ K0.toSubgroup,
        if bigCoset x ((MulAction.toPerm (⟨h, 0⟩ : Aff2)) q) then
          convTerm f g ⟨x + h, m⟩ ((MulAction.toPerm (⟨h, 0⟩ : Aff2)) q) else 0) =
        ∑ᶠ q : Aff2 ⧸ K0.toSubgroup,
          if bigCoset x q then convTerm f g ⟨x + h, m⟩ q else 0 :=
      finsum_comp (g := fun q => if bigCoset x q then convTerm f g ⟨x + h, m⟩ q else 0)
        (MulAction.toPerm (⟨h, 0⟩ : Aff2)) (MulAction.toPerm (⟨h, 0⟩ : Aff2)).bijective
    rw [← heq]
    refine finsum_congr fun q => ?_
    refine Quotient.inductionOn' q fun y => ?_
    change (if bigCoset x (QuotientGroup.mk (⟨h, 0⟩ * y)) then
        convTerm f g ⟨x + h, m⟩ (QuotientGroup.mk (⟨h, 0⟩ * y)) else 0) =
      if bigCoset x (QuotientGroup.mk y) then convTerm f g ⟨x, m⟩ (QuotientGroup.mk y) else 0
    have hhy : (⟨h, 0⟩ : Aff2) * y = ⟨y.x + h, y.n⟩ := by
      apply Aff2.ext
      · change h + (2 : ℚ_[2]) ^ (0 : ℤ) * y.x = y.x + h
        simp [add_comm]
      · exact zero_add y.n
    have hbig_iff : bigCoset x (QuotientGroup.mk (⟨h, 0⟩ * y)) ↔ bigCoset x (QuotientGroup.mk y) := by
      rw [hhy]
      change ((2 : ℝ) ^ (-y.n) < ‖x‖ ∧ ‖x‖ ≤ ‖y.x + h‖) ↔ ((2 : ℝ) ^ (-y.n) < ‖x‖ ∧ ‖x‖ ≤ ‖y.x‖)
      constructor
      · rintro ⟨hk, hxyh⟩
        refine ⟨hk, ?_⟩
        have hlt' : ‖-h‖ < ‖y.x + h‖ := by
          rw [norm_neg]
          exact hhlt.trans_le hxyh
        have hyx : ‖y.x‖ = ‖y.x + h‖ := by
          calc
            ‖y.x‖ = ‖(y.x + h) + (-h)‖ := by congr 1; ring
            _ = ‖y.x + h‖ := norm_add_eq_of_lt hlt'
        rw [hyx]
        exact hxyh
      · rintro ⟨hk, hxy⟩
        refine ⟨hk, ?_⟩
        have hyh : ‖y.x + h‖ = ‖y.x‖ := norm_add_eq_of_lt (hhlt.trans_le hxy)
        rw [hyh]
        exact hxy
    by_cases hb : bigCoset x (QuotientGroup.mk y)
    · rw [if_pos (hbig_iff.mpr hb), if_pos hb]
      dsimp [convTerm]
      have hxy : ‖x‖ ≤ ‖y.x‖ := hb.2
      have hhy_norm : ‖h‖ ≤ (2 : ℝ) ^ (-(N : ℤ)) * ‖y.x‖ :=
        hh.trans (mul_le_mul_of_nonneg_left hxy (by positivity))
      have hfeq : f.toFun (⟨h, 0⟩ * y) = f.toFun y := by
        rw [hhy]
        exact hf y.x h y.n hhy_norm
      have hxh_mul : (⟨x + h, m⟩ : Aff2) = ⟨h, 0⟩ * ⟨x, m⟩ := by
        apply Aff2.ext
        · change x + h = h + (2 : ℚ_[2]) ^ (0 : ℤ) * x
          simp [add_comm]
        · exact (zero_add m).symm
      have hgeq : (⟨h, 0⟩ * y)⁻¹ * ⟨x + h, m⟩ = y⁻¹ * ⟨x, m⟩ := by
        rw [hxh_mul]
        group
      rw [hfeq, hgeq]
    · rw [if_neg (mt hbig_iff.mp hb), if_neg hb]
  · -- Part 2: ¬ bigCoset x q, term-by-term equality
    refine finsum_congr fun q => ?_
    refine Quotient.inductionOn' q fun y => ?_
    by_cases hb : ¬ bigCoset x (QuotientGroup.mk y)
    · rw [if_pos hb, if_pos hb]
      dsimp [convTerm]
      congr 1
      have h1 : y⁻¹ * ⟨x, m⟩ = ⟨(2 : ℚ_[2]) ^ (-y.n) * (x - y.x), m - y.n⟩ := by
        apply Aff2.ext
        · change -((2 : ℚ_[2]) ^ (-y.n) * y.x) + (2 : ℚ_[2]) ^ (-y.n) * x =
            (2 : ℚ_[2]) ^ (-y.n) * (x - y.x)
          ring
        · change -y.n + m = m - y.n
          omega
      have h2 : y⁻¹ * ⟨x + h, m⟩ =
          ⟨(2 : ℚ_[2]) ^ (-y.n) * (x - y.x) + (2 : ℚ_[2]) ^ (-y.n) * h, m - y.n⟩ := by
        apply Aff2.ext
        · change -((2 : ℚ_[2]) ^ (-y.n) * y.x) + (2 : ℚ_[2]) ^ (-y.n) * (x + h) =
            (2 : ℚ_[2]) ^ (-y.n) * (x - y.x) + (2 : ℚ_[2]) ^ (-y.n) * h
          ring
        · change -y.n + m = m - y.n
          omega
      rw [h1, h2]
      change ¬ ((2 : ℝ) ^ (-y.n) < ‖x‖ ∧ ‖x‖ ≤ ‖y.x‖) at hb
      by_cases hkn : (2 : ℝ) ^ (-y.n) < ‖x‖
      · have hyx : ‖y.x‖ < ‖x‖ := lt_of_not_ge fun hge => hb ⟨hkn, hge⟩
        have hxy_norm : ‖x - y.x‖ = ‖x‖ := norm_sub_eq_of_lt hyx
        apply hg
        rw [norm_mul, norm_mul, norm_two_zpow, neg_neg, hxy_norm]
        calc
          (2 : ℝ) ^ y.n * ‖h‖ ≤ (2 : ℝ) ^ y.n * ((2 : ℝ) ^ (-(N : ℤ)) * ‖x‖) := by gcongr
          _ = (2 : ℝ) ^ (-(N : ℤ)) * ((2 : ℝ) ^ y.n * ‖x‖) := by ring
      · push Not at hkn
        have hkh : ‖(2 : ℚ_[2]) ^ (-y.n) * h‖ ≤ 1 := by
          rw [norm_mul, norm_two_zpow, neg_neg]
          calc
            (2 : ℝ) ^ y.n * ‖h‖ ≤ (2 : ℝ) ^ y.n * ‖x‖ := by gcongr
            _ ≤ (2 : ℝ) ^ y.n * (2 : ℝ) ^ (-y.n) := by gcongr
            _ = 1 := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
        have hmem : (⟨(2 : ℚ_[2]) ^ (-y.n) * h, 0⟩ : Aff2) ∈ K0.toSubgroup := ⟨hkh, rfl⟩
        have hmul : (⟨(2 : ℚ_[2]) ^ (-y.n) * h, 0⟩ : Aff2) *
            ⟨(2 : ℚ_[2]) ^ (-y.n) * (x - y.x), m - y.n⟩ =
            ⟨(2 : ℚ_[2]) ^ (-y.n) * (x - y.x) + (2 : ℚ_[2]) ^ (-y.n) * h, m - y.n⟩ := by
          apply Aff2.ext
          · change (2 : ℚ_[2]) ^ (-y.n) * h +
                (2 : ℚ_[2]) ^ (0 : ℤ) * ((2 : ℚ_[2]) ^ (-y.n) * (x - y.x)) =
              (2 : ℚ_[2]) ^ (-y.n) * (x - y.x) + (2 : ℚ_[2]) ^ (-y.n) * h
            simp [add_comm]
          · exact zero_add _
        rw [← hmul, g.left_inv _ hmem]
    · rw [if_neg hb, if_neg hb]

/-- The proper subalgebra `A_N ⊆ H_{K0}` for `N ≥ 1`. -/
def subalgebraAN (N : ℕ) (hN : 1 ≤ N) : Subalgebra ℂ (HeckeAlgebra Aff2 K0) where
  carrier := {f | inAN N f}
  mul_mem' := fun {f g} hf hg => inAN_mul N hN hf hg
  add_mem' := fun {f g} hf hg x h m hh => by
    change f.toFun ⟨x + h, m⟩ + g.toFun ⟨x + h, m⟩ = f.toFun ⟨x, m⟩ + g.toFun ⟨x, m⟩
    rw [hf x h m hh, hg x h m hh]
  algebraMap_mem' c := by
    refine inAN_of_support_bounded N hN (algebraMap ℂ (HeckeAlgebra Aff2 K0) c) fun g hg => ?_
    change c * Set.indicator (K0.toSubgroup : Set Aff2) (fun _ => (1 : ℂ)) g ≠ 0 at hg
    have hgK : g ∈ K0.toSubgroup := by
      by_contra hnot
      exact hg (by simp [Set.indicator, hnot])
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (N : ℤ) := by
      calc
        (1 : ℝ) = (2 : ℝ) ^ (0 : ℤ) := by simp
        _ ≤ (2 : ℝ) ^ (N : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact hgK.1.trans h1

/-- For each `N ≥ 1`, the indicator of `(2^(-(N+1)) + ℤ_[2]) × {0}` lies in `H_{K0} \ A_N`. -/
lemma not_inAN_witness (N : ℕ) (_hN : 1 ≤ N) :
    ∃ f : HeckeAlgebra Aff2 K0, ¬ inAN N f := by
  let a : ℚ_[2] := (2 : ℚ_[2]) ^ (-(N + 1 : ℤ))
  let S : Set Aff2 := {g : Aff2 | ‖g.x - a‖ ≤ 1 ∧ g.n = 0}
  have hS_eq : S = toProdHomeo ⁻¹' (Metric.closedBall a 1 ×ˢ {(0 : ℤ)}) := by
    ext g
    simp [S, toProdHomeo, toProd, Metric.mem_closedBall, dist_eq_norm]
  let f : HeckeAlgebra Aff2 K0 :=
    { toFun := Set.indicator S (fun _ => 1)
      left_inv := fun k hk g => by
        have hiff : k * g ∈ S ↔ g ∈ S := by
          rcases hk with ⟨hkx, hkn⟩
          change (‖(k.x + (2 : ℚ_[2]) ^ k.n * g.x) - a‖ ≤ 1 ∧ k.n + g.n = 0) ↔
            (‖g.x - a‖ ≤ 1 ∧ g.n = 0)
          rw [hkn, zpow_zero, one_mul, zero_add]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨?_, h2⟩
            have : g.x - a = (k.x + g.x - a) + (-k.x) := by ring
            rw [this]
            exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 (by simpa using hkx))
          · rintro ⟨h1, h2⟩
            refine ⟨?_, h2⟩
            have : k.x + g.x - a = k.x + (g.x - a) := by ring
            rw [this]
            exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hkx h1)
        by_cases hg : g ∈ S <;> simp [Set.indicator, hg, hiff]
      right_inv := fun g k hk => by
        have hiff : g * k ∈ S ↔ g ∈ S := by
          rcases hk with ⟨hkx, hkn⟩
          change (‖(g.x + (2 : ℚ_[2]) ^ g.n * k.x) - a‖ ≤ 1 ∧ g.n + k.n = 0) ↔
            (‖g.x - a‖ ≤ 1 ∧ g.n = 0)
          rw [hkn, add_zero]
          constructor
          · rintro ⟨h1, h2⟩
            rw [h2, zpow_zero, one_mul] at h1
            refine ⟨?_, h2⟩
            have : g.x - a = (g.x + k.x - a) + (-k.x) := by ring
            rw [this]
            exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 (by simpa using hkx))
          · rintro ⟨h1, h2⟩
            rw [h2, zpow_zero, one_mul]
            refine ⟨?_, rfl⟩
            have : g.x + k.x - a = (g.x - a) + k.x := by ring
            rw [this]
            exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 hkx)
        by_cases hg : g ∈ S <;> simp [Set.indicator, hg, hiff]
      compact_support := by
        rw [HasCompactSupport, tsupport]
        have hsupp : Function.support (Set.indicator S (fun _ => (1 : ℂ))) = S := by
          ext g
          by_cases hg : g ∈ S <;> simp [hg]
        have hclosed : IsClosed S := by
          rw [hS_eq]
          exact (Metric.isClosed_closedBall.prod isClosed_singleton).preimage toProdHomeo.continuous
        rw [hsupp, hclosed.closure_eq, hS_eq]
        exact toProdHomeo.isCompact_preimage.mpr
          ((isCompact_closedBall a 1).prod isCompact_singleton) }
  refine ⟨f, fun hf => ?_⟩
  let h : ℚ_[2] := (2 : ℚ_[2]) ^ (-1 : ℤ)
  have hnorm : ‖h‖ ≤ (2 : ℝ) ^ (-(N : ℤ)) * ‖a‖ := by
    dsimp [h, a]
    rw [norm_two_zpow, norm_two_zpow]
    have heq : (2 : ℝ) ^ (-(N : ℤ)) * (2 : ℝ) ^ (-(-(N + 1 : ℤ))) = (2 : ℝ) ^ (-(-1 : ℤ)) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1
      omega
    exact le_of_eq heq.symm
  have hval := hf a h 0 hnorm
  have h1 : f.toFun ⟨a, 0⟩ = 1 := by
    change Set.indicator S (fun _ => (1 : ℂ)) ⟨a, 0⟩ = 1
    have hmem : (⟨a, 0⟩ : Aff2) ∈ S := ⟨by simp, rfl⟩
    simp [Set.indicator, hmem]
  have h2 : f.toFun ⟨a + h, 0⟩ = 0 := by
    change Set.indicator S (fun _ => (1 : ℂ)) ⟨a + h, 0⟩ = 0
    have hnot : (⟨a + h, 0⟩ : Aff2) ∉ S := by
      rintro ⟨hdist, _⟩
      have hnormh : ‖a + h - a‖ = 2 := by
        rw [add_sub_cancel_left]
        dsimp [h]
        rw [norm_two_zpow]
        norm_num
      linarith
    simp [Set.indicator, hnot]
  rw [h1, h2] at hval
  exact zero_ne_one hval

end

end OMA.P_mo_504793

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504793.main) := by
  classical
  intro hmain
  have hft : Algebra.FiniteType ℂ (OMA.S_mo_504793.HeckeAlgebra OMA.P_mo_504793.Aff2
      OMA.P_mo_504793.K0) :=
    hmain OMA.P_mo_504793.Aff2 OMA.P_mo_504793.K0 OMA.P_mo_504793.compactly_generated_Aff2
  obtain ⟨S, hS⟩ := hft.out
  choose N_of hN_ge hN_mem using OMA.P_mo_504793.exists_inAN
  let N : ℕ := max 1 (S.sup N_of)
  have hN1 : 1 ≤ N := le_max_left 1 _
  have hle : Algebra.adjoin ℂ (S : Set (OMA.S_mo_504793.HeckeAlgebra OMA.P_mo_504793.Aff2
      OMA.P_mo_504793.K0)) ≤ OMA.P_mo_504793.subalgebraAN N hN1 := by
    rw [Algebra.adjoin_le_iff]
    intro f hf
    have hle_N : N_of f ≤ N := (Finset.le_sup hf).trans (le_max_right 1 _)
    exact OMA.P_mo_504793.inAN_mono hle_N (hN_mem f)
  rw [hS] at hle
  obtain ⟨w, hw⟩ := OMA.P_mo_504793.not_inAN_witness N hN1
  exact hw (hle (Algebra.mem_top : w ∈ (⊤ : Subalgebra ℂ _)))
