import OMAStatements.S_mo_279257

noncomputable section

open Matrix Set Filter
open scoped BigOperators Topology

namespace CommuteTransport

theorem hasCoupling {V : Type*} [Fintype V] (p q : V → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y)
    (hp₁ : ∑ x, p x = 1) (hq₁ : ∑ y, q y = 1) :
    ∃ γ, Coupled p q γ := by
  refine ⟨fun x y => p x * q y, fun x y => mul_nonneg (hp x) (hq y), ?_, ?_⟩
  · intro x
    simp [← Finset.mul_sum, hq₁]
  · intro y
    simp [← Finset.sum_mul, hp₁]

theorem compactCouplings {V : Type*} [Fintype V] (p q : V → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp₁ : ∑ x, p x = 1) :
    IsCompact {γ | Coupled p q γ} := by
  classical
  have bounds : {γ | Coupled p q γ} ⊆
      Set.Icc (fun _ _ => (0 : ℝ)) (fun _ _ => (1 : ℝ)) := by
    intro γ h
    change Coupled p q γ at h
    refine ⟨h.1, ?_⟩
    intro x y
    have m : γ x y ≤ ∑ j, γ x j :=
      Finset.single_le_sum (f := γ x) (fun j _ => h.1 x j) (Finset.mem_univ y)
    have n : p x ≤ ∑ j, p j :=
      Finset.single_le_sum (f := p) (fun j _ => hp j) (Finset.mem_univ x)
    rw [h.2.1] at m
    rw [hp₁] at n
    exact m.trans n
  have nonnegative : IsClosed {γ : V → V → ℝ | ∀ x y, 0 ≤ γ x y} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le continuous_const (by fun_prop)
  have rows : IsClosed {γ : V → V → ℝ | ∀ x, ∑ y, γ x y = p x} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq (by fun_prop) continuous_const
  have columns : IsClosed {γ : V → V → ℝ | ∀ y, ∑ x, γ x y = q y} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun y => isClosed_eq (by fun_prop) continuous_const
  exact IsCompact.of_isClosed_subset isCompact_Icc (nonnegative.inter (rows.inter columns)) bounds

theorem exists_min_cost {V : Type*} [Fintype V] (p q : V → ℝ) (c : V → V → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y)
    (hp₁ : ∑ x, p x = 1) (hq₁ : ∑ y, q y = 1) :
    ∃ γ, Coupled p q γ ∧ ∀ μ, Coupled p q μ → cost c γ ≤ cost c μ := by
  have nonempty : ({γ | Coupled p q γ} : Set (V → V → ℝ)).Nonempty :=
    hasCoupling p q hp hq hp₁ hq₁
  have cont : Continuous (cost c) := by unfold cost; fun_prop
  obtain ⟨γ, hγ, hmin⟩ := (compactCouplings p q hp hp₁).exists_isMinOn nonempty cont.continuousOn
  exact ⟨γ, hγ, fun _ hm => hmin hm⟩

end CommuteTransport

namespace CommuteTransport

theorem uncross_one_cut {V : Type*} [DecidableEq V] {A B : Finset V} {a b d e : V}
    (ha : a ∈ A) (hb : b ∉ A) (hd : d ∉ A) (he : e ∈ A)
    (relation : A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) :
    crossing B a e + crossing B d b ≤ crossing B a b + crossing B d e := by
  rcases relation with includes | inside | disjoint
  · have ha' := includes ha
    have he' := includes he
    by_cases hb' : b ∈ B <;> by_cases hd' : d ∈ B <;>
      norm_num [crossing, ha', he', hb', hd']
  · have hb' : b ∉ B := fun h => hb (inside h)
    have hd' : d ∉ B := fun h => hd (inside h)
    by_cases ha' : a ∈ B <;> by_cases he' : e ∈ B <;>
      norm_num [crossing, ha', he', hb', hd']
  · have ha' : a ∉ B := Finset.disjoint_left.mp disjoint ha
    have he' : e ∉ B := Finset.disjoint_left.mp disjoint he
    by_cases hb' : b ∈ B <;> by_cases hd' : d ∈ B <;>
      norm_num [crossing, ha', he', hb', hd']

theorem uncross_metric_strict {V : Type*} [DecidableEq V]
    {family : Finset (Finset V)} {w : Finset V → ℝ}
    (laminar : Laminar family) (positive : ∀ A ∈ family, 0 < w A)
    {A : Finset V} (hA : A ∈ family) {a b d e : V}
    (ha : a ∈ A) (hb : b ∉ A) (hd : d ∉ A) (he : e ∈ A) :
    cutMetric family w a e + cutMetric family w d b <
      cutMetric family w a b + cutMetric family w d e := by
  unfold cutMetric
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_lt_sum
  · intro B hB
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (uncross_one_cut ha hb hd he (laminar A hA B hB))
      (positive B hB).le
  · refine ⟨A, hA, ?_⟩
    simp [crossing, ha, hb, hd, he]
    linarith [positive A hA]

def spike {V : Type*} [DecidableEq V] (a b x y : V) : ℝ :=
  if x = a then if y = b then 1 else 0 else 0

def shifted {V : Type*} [DecidableEq V] (γ : V → V → ℝ) (δ : ℝ)
    (a b d e : V) (x y : V) : ℝ :=
  γ x y + δ * (spike a e x y + spike d b x y - spike a b x y - spike d e x y)

theorem spike_rows {V : Type*} [Fintype V] [DecidableEq V] (a b x : V) :
    (∑ y, spike a b x y) = if x = a then 1 else 0 := by
  by_cases hx : x = a <;> simp [spike, hx]

theorem spike_columns {V : Type*} [Fintype V] [DecidableEq V] (a b y : V) :
    (∑ x, spike a b x y) = if y = b then 1 else 0 := by
  by_cases hy : y = b <;> simp [spike, hy]

theorem shifted_coupled {V : Type*} [Fintype V] [DecidableEq V]
    {γ : V → V → ℝ} {p q : V → ℝ} (h : Coupled p q γ)
    {a b d e : V} (had : a ≠ d) (hbe : b ≠ e) {δ : ℝ}
    (nonneg : 0 ≤ δ) (small₁ : δ ≤ γ a b) (small₂ : δ ≤ γ d e) :
    Coupled p q (shifted γ δ a b d e) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    have entries := h.1 x y
    have hda : d ≠ a := Ne.symm had
    have heb : e ≠ b := Ne.symm hbe
    by_cases ha : x = a <;> by_cases hd : x = d <;>
      by_cases hb : y = b <;> by_cases he : y = e <;>
      simp_all [shifted, spike] <;> linarith
  · intro x
    simp only [shifted, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, spike_rows, h.2.1]
    ring
  · intro y
    simp only [shifted, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, spike_columns, h.2.2]
    ring

theorem spike_cost {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ) (a b : V) :
    (∑ x, ∑ y, spike a b x y * c x y) = c a b := by
  simp [spike, ite_mul, Finset.sum_ite_eq']

theorem shifted_cost {V : Type*} [Fintype V] [DecidableEq V] (c γ : V → V → ℝ)
    (δ : ℝ) (a b d e : V) :
    cost c (shifted γ δ a b d e) =
      cost c γ + δ * (c a e + c d b - c a b - c d e) := by
  unfold cost shifted
  simp only [add_mul, Finset.sum_add_distrib]
  congr 1
  calc
    _ = ∑ x, ∑ y, δ * (spike a e x y * c x y + spike d b x y * c x y -
        spike a b x y * c x y - spike d e x y * c x y) := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = _ := by
      simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, spike_cost]

theorem cannot_cross_both {V : Type*} [Fintype V] [DecidableEq V]
    {family : Finset (Finset V)} {w : Finset V → ℝ}
    (laminar : Laminar family) (positive : ∀ A ∈ family, 0 < w A)
    {p q : V → ℝ} {γ : V → V → ℝ} (coupled : Coupled p q γ)
    (optimal : ∀ μ, Coupled p q μ → cost (cutMetric family w) γ ≤ cost (cutMetric family w) μ)
    {A : Finset V} (hA : A ∈ family) {a b d e : V}
    (ha : a ∈ A) (hb : b ∉ A) (hd : d ∉ A) (he : e ∈ A)
    (first : 0 < γ a b) (second : 0 < γ d e) : False := by
  let δ := min (γ a b) (γ d e)
  have δpos : 0 < δ := lt_min first second
  have hdif : a ≠ d := fun eq => hd (eq ▸ ha)
  have bdif : b ≠ e := fun eq => hb (eq.symm ▸ he)
  have corrected := shifted_coupled coupled hdif bdif δpos.le
    (min_le_left (γ a b) (γ d e)) (min_le_right (γ a b) (γ d e))
  have against := optimal _ corrected
  rw [shifted_cost] at against
  have strict := uncross_metric_strict laminar positive hA ha hb hd he
  have shrink := mul_neg_of_pos_of_neg δpos (show
      cutMetric family w a e + cutMetric family w d b -
        cutMetric family w a b - cutMetric family w d e < 0 by linarith)
  linarith


end CommuteTransport

namespace CommuteTransport

theorem cutMass_eq {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset V) (p : V → ℝ) :
    cutMass A p = ∑ x ∈ A, p x := by
  have whole : (Finset.univ.filter fun x => x ∈ A) = A := by ext; simp
  unfold cutMass memberWeight
  rw [← whole, Finset.sum_filter]
  simp [mul_ite]

theorem signed_balance {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset V) {p q : V → ℝ} {γ : V → V → ℝ} (h : Coupled p q γ) :
    cost (fun x y => memberWeight A x - memberWeight A y) γ = cutMass A p - cutMass A q := by
  have gatherFirst :
      (∑ x, ∑ y, γ x y * memberWeight A x) = cutMass A p := by
    simp only [cutMass, ← Finset.sum_mul, h.2.1]
  have gatherSecond :
      (∑ x, ∑ y, γ x y * memberWeight A y) = cutMass A q := by
    rw [Finset.sum_comm]
    simp only [cutMass, ← Finset.sum_mul, h.2.2]
  simp only [cost, mul_sub, Finset.sum_sub_distrib, gatherFirst, gatherSecond]

theorem crossing_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset V) {p q : V → ℝ} {γ : V → V → ℝ} (h : Coupled p q γ) :
    0 ≤ cost (crossing A) γ := by
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro y _
  exact mul_nonneg (h.1 x y) (by unfold crossing; split <;> split <;> norm_num)

theorem crossing_eq_abs_of_order {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset V) {p q : V → ℝ} {γ : V → V → ℝ} (h : Coupled p q γ)
    (noBoth : ∀ a b d e, a ∈ A → b ∉ A → d ∉ A → e ∈ A → 0 < γ a b → 0 < γ d e → False) :
    cost (crossing A) γ = |cutMass A p - cutMass A q| := by
  by_cases existsOut : ∃ a b, a ∈ A ∧ b ∉ A ∧ 0 < γ a b
  · obtain ⟨a, b, ha, hb, hab⟩ := existsOut
    have noIn (d e : V) (hd : d ∉ A) (he : e ∈ A) : γ d e = 0 :=
      le_antisymm (le_of_not_gt (fun hde => noBoth a b d e ha hb hd he hab hde)) (h.1 d e)
    have directed : cost (crossing A) γ = cost (fun x y => memberWeight A x - memberWeight A y) γ := by
      unfold cost
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
      · simp [crossing, memberWeight, hx, hy]
      · simp [crossing, memberWeight, hx, hy]
      · simp [noIn x y hx hy]
      · simp [crossing, memberWeight, hx, hy]
    rw [signed_balance A h] at directed
    have nonnegative := crossing_nonneg A h
    rw [directed] at nonnegative
    rw [directed, abs_of_nonneg nonnegative]
  · have noOut (a b : V) (ha : a ∈ A) (hb : b ∉ A) : γ a b = 0 :=
      le_antisymm (le_of_not_gt (fun hab => existsOut ⟨a, b, ha, hb, hab⟩)) (h.1 a b)
    have toward : cost (crossing A) γ =
        cost (fun x y => -(memberWeight A x - memberWeight A y)) γ := by
      unfold cost
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
      · simp [crossing, memberWeight, hx, hy]
      · simp [noOut x y hx hy]
      · simp [crossing, memberWeight, hx, hy]
      · simp [crossing, memberWeight, hx, hy]
    have negated : cost (fun x y => -(memberWeight A x - memberWeight A y)) γ =
        -cost (fun x y => memberWeight A x - memberWeight A y) γ := by
      simp only [cost, mul_neg, Finset.sum_neg_distrib]
    rw [negated, signed_balance A h] at toward
    have nonpositive := crossing_nonneg A h
    rw [toward] at nonpositive
    rw [toward, abs_of_nonpos (by linarith)]

theorem cost_cuts {V : Type*} [Fintype V] [DecidableEq V]
    (family : Finset (Finset V)) (w : Finset V → ℝ) (γ : V → V → ℝ) :
    cost (cutMetric family w) γ = ∑ A ∈ family, w A * cost (crossing A) γ := by
  unfold cost cutMetric
  simp_rw [Finset.mul_sum, mul_left_comm]
  calc
    _ = ∑ x : V, ∑ A ∈ family, ∑ y : V, w A * (γ x y * crossing A x y) := by
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- All optimal couplings for a positive sum of laminar cut metrics have an
explicit total cost. Tree edges give precisely such a family of cuts. -/
theorem laminar_transport {V : Type*} [Fintype V] [DecidableEq V]
    (family : Finset (Finset V)) (w : Finset V → ℝ) (lam : Laminar family)
    (hw : ∀ A ∈ family, 0 < w A) (p q : V → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y)
    (hp₁ : ∑ x, p x = 1) (hq₁ : ∑ y, q y = 1) :
    ∃ γ, Coupled p q γ ∧
      cost (cutMetric family w) γ = ∑ A ∈ family, w A * |(∑ x ∈ A, p x) - (∑ x ∈ A, q x)| ∧
      ∀ μ, Coupled p q μ → cost (cutMetric family w) γ ≤ cost (cutMetric family w) μ := by
  obtain ⟨γ, hγ, optimal⟩ := exists_min_cost p q (cutMetric family w) hp hq hp₁ hq₁
  refine ⟨γ, hγ, ?_, optimal⟩
  rw [cost_cuts]
  apply Finset.sum_congr rfl
  intro A hA
  have directed := crossing_eq_abs_of_order A hγ (fun _ _ _ _ ha hb hd he hab hde =>
    cannot_cross_both lam hw hγ optimal hA ha hb hd he hab hde)
  rw [directed, cutMass_eq, cutMass_eq]


end CommuteTransport

namespace CommuteTransport

theorem direction_mul (z : ℝ) : direction z * z = |z| := by
  by_cases hz : 0 ≤ z
  · simp [direction, hz, abs_of_nonneg hz]
  · simp [direction, hz, abs_of_nonpos (le_of_not_ge hz)]

theorem directional_crossing {V : Type*} [DecidableEq V] (A : Finset V) (x y : V) (z : ℝ) :
    direction z * (memberWeight A x - memberWeight A y) ≤ crossing A x y := by
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> by_cases hz : 0 ≤ z <;>
    norm_num [direction, memberWeight, crossing, hx, hy, hz]

/-- The cut imbalance gives an explicit Kantorovich dual certificate. This
feasible potential does not require laminarity. -/
theorem cutPotential_feasible {V : Type*} [Fintype V] [DecidableEq V]
    (family : Finset (Finset V)) (w : Finset V → ℝ) (hw : ∀ A ∈ family, 0 ≤ w A)
    (p q : V → ℝ) (x y : V) :
    cutPotential family w p q x - cutPotential family w p q y ≤ cutMetric family w x y := by
  unfold cutPotential cutMetric
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro A hA
  rw [← mul_sub, mul_assoc]
  exact mul_le_mul_of_nonneg_left (directional_crossing A x y (cutMass A p - cutMass A q)) (hw A hA)

theorem cutPotential_value {V : Type*} [Fintype V] [DecidableEq V]
    (family : Finset (Finset V)) (w : Finset V → ℝ) (p q : V → ℝ) :
    (∑ x, (p x-q x) * cutPotential family w p q x) =
      ∑ A ∈ family, w A * |(∑ x ∈ A, p x) - (∑ x ∈ A, q x)| := by
  unfold cutPotential
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A _
  have diff : (∑ x, (p x-q x) * memberWeight A x) = cutMass A p - cutMass A q := by
    simp only [cutMass, sub_mul, Finset.sum_sub_distrib]
  calc
    _ = (w A * direction (cutMass A p - cutMass A q)) *
        (∑ x, (p x-q x) * memberWeight A x) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
    _ = _ := by
      rw [diff, mul_assoc, direction_mul, cutMass_eq, cutMass_eq]


end CommuteTransport

namespace OMA.MarkovFundamental

variable {State : Type*} [Fintype State] [DecidableEq State]

omit [DecidableEq State] in
private theorem constant_average (P : Matrix State State ℝ)
    (hrow : ∀ i, ∑ j, P i j = 1) (c : ℝ) :
    P *ᵥ (fun _ => c) = fun _ => c := by
  funext i
  change (∑ k, P i k * c) = c
  rw [← Finset.sum_mul, hrow i, one_mul]

omit [DecidableEq State] in
private theorem max_propagates (P : Matrix State State ℝ)
    (hnonneg : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1)
    (v : State → ℝ) (m : ℝ) (hbound : ∀ i, v i ≤ m)
    (hharmonic : ∀ i, v i = m → (P *ᵥ v) i = v i)
    {i j : State} (hpath : Relation.ReflTransGen (fun x y => 0 < P x y) i j)
    (hmax : v i = m) : v j = m := by
  induction hpath with
  | refl => exact hmax
  | @tail k l _ hkl ih =>
    have hterm (a : State) : 0 ≤ P k a * (m - v a) :=
      mul_nonneg (hnonneg k a) (sub_nonneg.mpr (hbound a))
    have hsum : (∑ a, P k a * (m - v a)) = 0 := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hrow k, one_mul]
      change m - (P *ᵥ v) k = 0
      rw [hharmonic k ih, ih, sub_self]
    have hz : P k l * (m - v l) = 0 := by
      refine le_antisymm ?_ (hterm l)
      rw [← hsum]
      exact Finset.single_le_sum (fun a _ => hterm a) (Finset.mem_univ l)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hkl.ne')).symm

omit [DecidableEq State] in
private theorem harmonic_constant [Nonempty State] (P : Matrix State State ℝ)
    (hnonneg : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1) (hir : Irreducible P)
    (v : State → ℝ) (hv : P *ᵥ v = v) : ∃ c, v = fun _ => c := by
  obtain ⟨i, _, hi⟩ := (Finset.univ : Finset State).exists_max_image v Finset.univ_nonempty
  refine ⟨v i, funext fun j => ?_⟩
  exact max_propagates P hnonneg hrow v (v i) (fun k => hi k (Finset.mem_univ k))
    (fun k _ => congrFun hv k) (hir i j) rfl

omit [DecidableEq State] in
private theorem harmonic_boundary_le (P : Matrix State State ℝ)
    (hnonneg : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1) (hir : Irreducible P)
    (j : State) (v : State → ℝ) (hvj : v j = 0)
    (hv : ∀ i, i ≠ j → (P *ᵥ v) i = v i) (i : State) : v i ≤ 0 := by
  have huniv : (Finset.univ : Finset State).Nonempty := ⟨j, Finset.mem_univ j⟩
  obtain ⟨k, _, hk⟩ := (Finset.univ : Finset State).exists_max_image v huniv
  have hbound (l : State) : v l ≤ v k := hk l (Finset.mem_univ l)
  by_contra! h
  have hpos : 0 < v k := h.trans_le (hbound i)
  have hmax (l : State) (hl : v l = v k) : (P *ᵥ v) l = v l := by
    refine hv l fun hlj => ?_
    rw [hlj, hvj] at hl
    exact hpos.ne' hl.symm
  have hz := max_propagates P hnonneg hrow v (v k) hbound hmax (hir k j) rfl
  rw [hvj] at hz
  exact hpos.ne' hz.symm

omit [DecidableEq State] in
theorem hitting_unique (P : Matrix State State ℝ)
    (hnonneg : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1) (hir : Irreducible P)
    (j : State) (v w : State → ℝ) (hv : IsHittingTime P j v) (hw : IsHittingTime P j w) :
    v = w := by
  let d := v - w
  have hdj : d j = 0 := by change v j - w j = 0; rw [hv.1, hw.1, sub_self]
  have hd (i : State) (hij : i ≠ j) : (P *ᵥ d) i = d i := by
    change (P *ᵥ (v - w)) i = v i - w i
    rw [Matrix.mulVec_sub, Pi.sub_apply]
    linarith only [hv.2 i hij, hw.2 i hij]
  have hnj : (-d) j = 0 := by simp [hdj]
  have hn (i : State) (hij : i ≠ j) : (P *ᵥ (-d)) i = (-d) i := by
    simp only [Matrix.mulVec_neg, Pi.neg_apply, hd i hij]
  funext i
  have hupper := harmonic_boundary_le P hnonneg hrow hir j d hdj hd i
  have hlower := harmonic_boundary_le P hnonneg hrow hir j (-d) hnj hn i
  change v i - w i ≤ 0 at hupper
  change -(v i - w i) ≤ 0 at hlower
  linarith only [hupper, hlower]

private theorem stationary_kernel (P : Matrix State State ℝ) (π : State → ℝ)
    (hπsum : ∑ i, π i = 1) (hπstat : π ᵥ* P = π) :
    π ᵥ* kernel P π = π := by
  have hrows : π ᵥ* stationaryRows π = π := by
    funext j
    change (∑ i, π i * π j) = π j
    rw [← Finset.sum_mul, hπsum, one_mul]
  rw [kernel, Matrix.vecMul_add, Matrix.vecMul_sub, Matrix.vecMul_one, hπstat, hrows,
    sub_self, zero_add]

private theorem kernel_apply (P : Matrix State State ℝ) (π v : State → ℝ) :
    kernel P π *ᵥ v = v - P *ᵥ v + fun _ => π ⬝ᵥ v := by
  rw [kernel, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
  rfl

theorem kernel_isUnit [Nonempty State] (P : Matrix State State ℝ) (π : State → ℝ)
    (hnonneg : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1) (hir : Irreducible P)
    (hπsum : ∑ i, π i = 1) (hπstat : π ᵥ* P = π) :
    IsUnit (kernel P π) := by
  have hleft := stationary_kernel P π hπsum hπstat
  have htrivial (v : State → ℝ) (hv : kernel P π *ᵥ v = 0) : v = 0 := by
    have hmean : π ⬝ᵥ v = 0 := by
      rw [← hleft, ← Matrix.dotProduct_mulVec, hv, dotProduct_zero]
    have hharmonic : P *ᵥ v = v := by
      rw [kernel_apply, hmean] at hv
      change v - P *ᵥ v + (0 : State → ℝ) = 0 at hv
      have hsub : v - P *ᵥ v = 0 := by simpa only [add_zero] using hv
      exact (sub_eq_zero.mp hsub).symm
    obtain ⟨c, hc⟩ := harmonic_constant P hnonneg hrow hir v hharmonic
    have hcz : c = 0 := by
      rw [hc] at hmean
      change (∑ i, π i * c) = 0 at hmean
      rwa [← Finset.sum_mul, hπsum, one_mul] at hmean
    rw [hc, hcz]
    rfl
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w h
  apply sub_eq_zero.mp (htrivial (v - w) ?_)
  rwa [Matrix.mulVec_sub, sub_eq_zero]

theorem hitting_formula [Nonempty State] (P : Matrix State State ℝ) (π : State → ℝ)
    (hnonneg : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1) (hir : Irreducible P)
    (hπsum : ∑ i, π i = 1) (hπstat : π ᵥ* P = π) (hπpos : ∀ j, 0 < π j)
    (j : State) : IsHittingTime P j (fun i => hitting P π i j) := by
  let Z := fundamental P π
  let col : State → ℝ := fun i => Z i j
  let delta : State → ℝ := fun i => (1 : Matrix State State ℝ) i j
  have hinvert := kernel_isUnit P π hnonneg hrow hir hπsum hπstat
  have hinv : kernel P π * Z = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hinvert)
  have hcol : kernel P π *ᵥ col = delta := by
    funext i
    exact congrFun (congrFun hinv i) j
  have hleft := stationary_kernel P π hπsum hπstat
  have hmean : π ⬝ᵥ col = π j := by
    calc
      π ⬝ᵥ col = (π ᵥ* kernel P π) ⬝ᵥ col := by rw [hleft]
      _ = π ⬝ᵥ (kernel P π *ᵥ col) := (Matrix.dotProduct_mulVec π (kernel P π) col).symm
      _ = (π ᵥ* (1 : Matrix State State ℝ)) j := by rw [hcol]; rfl
      _ = π j := by rw [Matrix.vecMul_one]
  refine ⟨by simp [hitting], ?_⟩
  intro i hij
  have hcol_i := congrFun hcol i
  rw [kernel_apply, hmean] at hcol_i
  have hsolve : col i - (P *ᵥ col) i + π j = 0 := by
    change col i - (P *ᵥ col) i + π j = (1 : Matrix State State ℝ) i j at hcol_i
    simpa [Matrix.one_apply, hij] using hcol_i
  let base : State → ℝ := fun _ => Z j j
  have hdef : (fun i => hitting P π i j) = (π j)⁻¹ • (base - col) := by
    funext k
    change (Z j j - Z k j) / π j = (π j)⁻¹ * (Z j j - Z k j)
    rw [div_eq_mul_inv, mul_comm]
  have hbase : P *ᵥ base = base := constant_average P hrow _
  change (fun k => hitting P π k j) i = 1 + (P *ᵥ (fun k => hitting P π k j)) i
  rw [hdef, Matrix.mulVec_smul, Matrix.mulVec_sub, hbase]
  change (π j)⁻¹ * (base i - col i) = 1 + (π j)⁻¹ * (base i - (P *ᵥ col) i)
  field_simp [(hπpos j).ne']
  linarith only [hsolve]

end OMA.MarkovFundamental

namespace OMA.MarkovFundamental

variable {State : Type*} [Fintype State] [DecidableEq State]

omit [DecidableEq State] in
private theorem average_mono (P : Matrix State State ℝ) (hnonneg : ∀ i j, 0 ≤ P i j)
    {v w : State → ℝ} (hvw : v ≤ w) (i : State) : (P *ᵥ v) i ≤ (P *ᵥ w) i := by
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hvw k) (hnonneg i k)

omit [DecidableEq State] in
theorem hitting_nonnegative (P : Matrix State State ℝ)
    (hnonneg : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1)
    (j : State) (v : State → ℝ) (hv : IsHittingTime P j v) (i : State) : 0 ≤ v i := by
  have huniv : (Finset.univ : Finset State).Nonempty := ⟨j, Finset.mem_univ j⟩
  obtain ⟨k, _, hk⟩ := (Finset.univ : Finset State).exists_min_image v huniv
  by_contra! h
  have hnegative : v k < 0 := (hk i (Finset.mem_univ i)).trans_lt h
  have hkj : k ≠ j := by
    intro heq
    rw [heq, hv.1] at hnegative
    exact (lt_irrefl 0) hnegative
  have havg : v k ≤ (P *ᵥ v) k := by
    calc
      v k = ∑ l, P k l * v k := by rw [← Finset.sum_mul, hrow k, one_mul]
      _ ≤ (P *ᵥ v) k := Finset.sum_le_sum fun l hl =>
        mul_le_mul_of_nonneg_left (hk l hl) (hnonneg k l)
  linarith only [hv.2 k hkj, havg]

@[simp] theorem truncated_target (P : Matrix State State ℝ) (j : State) (n : ℕ) :
    truncated P j n j = 0 := by
  cases n <;> simp [truncated]

private theorem truncated_mono (P : Matrix State State ℝ) (hnonneg : ∀ i j, 0 ≤ P i j)
    (j : State) (i : State) : Monotone (fun n => truncated P j n i) := by
  have hstep (n : ℕ) : truncated P j n ≤ truncated P j (n + 1) := by
    induction n with
    | zero =>
      intro k
      by_cases hkj : k = j <;> simp [truncated, hkj]
    | succ n ih =>
      intro k
      by_cases hkj : k = j
      · simp [hkj]
      · simp only [truncated, if_neg hkj, add_le_add_iff_left]
        exact average_mono P hnonneg ih k
  exact monotone_nat_of_le_succ fun n => hstep n i

private theorem truncated_le (P : Matrix State State ℝ)
    (hnonneg : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1)
    (j : State) (v : State → ℝ) (hv : IsHittingTime P j v) (n : ℕ) :
    truncated P j n ≤ v := by
  induction n with
  | zero => exact hitting_nonnegative P hnonneg hrow j v hv
  | succ n ih =>
    intro k
    by_cases hkj : k = j
    · subst k
      rw [truncated_target, hv.1]
    · simp only [truncated, if_neg hkj]
      rw [hv.2 k hkj]
      exact add_le_add_right (average_mono P hnonneg ih k) 1

theorem truncated_tendsto_of_equations (P : Matrix State State ℝ)
    (hnonneg : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1) (hir : Irreducible P)
    (j : State) (v : State → ℝ) (hv : IsHittingTime P j v) (i : State) :
    Tendsto (fun n => truncated P j n i) atTop (𝓝 (v i)) := by
  let limit : State → ℝ := fun k => ⨆ n, truncated P j n k
  have hlim (k : State) : Tendsto (fun n => truncated P j n k) atTop (𝓝 (limit k)) := by
    apply tendsto_atTop_ciSup (truncated_mono P hnonneg j k)
    exact ⟨v k, fun _ ⟨n, hn⟩ => hn ▸ truncated_le P hnonneg hrow j v hv n k⟩
  have htarget : limit j = 0 := by
    have hzero : Tendsto (fun n => truncated P j n j) atTop (𝓝 0) := by
      simpa only [truncated_target] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    exact tendsto_nhds_unique (hlim j) hzero
  have hrec (k : State) (hkj : k ≠ j) : limit k = 1 + (P *ᵥ limit) k := by
    have hleft : Tendsto (fun n => truncated P j (n + 1) k) atTop (𝓝 (limit k)) :=
      (hlim k).comp (tendsto_add_atTop_nat 1)
    have havg : Tendsto (fun n => (P *ᵥ truncated P j n) k) atTop (𝓝 ((P *ᵥ limit) k)) := by
      exact tendsto_finsetSum Finset.univ fun l _ => (hlim l).const_mul (P k l)
    have hright : Tendsto (fun n => 1 + (P *ᵥ truncated P j n) k) atTop
        (𝓝 (1 + (P *ᵥ limit) k)) := tendsto_const_nhds.add havg
    exact tendsto_nhds_unique hleft (by simpa only [truncated, if_neg hkj] using hright)
  rw [← hitting_unique P hnonneg hrow hir j limit v ⟨htarget, hrec⟩ hv]
  exact hlim i

theorem truncated_tendsto_fundamental [Nonempty State] (P : Matrix State State ℝ) (π : State → ℝ)
    (hnonneg : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1) (hir : Irreducible P)
    (hπsum : ∑ i, π i = 1) (hπstat : π ᵥ* P = π) (hπpos : ∀ j, 0 < π j)
    (i j : State) : Tendsto (fun n => truncated P j n i) atTop (𝓝 (hitting P π i j)) :=
  truncated_tendsto_of_equations P hnonneg hrow hir j _
    (hitting_formula P π hnonneg hrow hir hπsum hπstat hπpos j) i

end OMA.MarkovFundamental

namespace ConductanceCommute

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem divergence_eq (c : V → V → ℝ) (h : V → ℝ) (i : V) :
    divergence c h i = mass c i * h i - ∑ j, c i j * h j := by
  simp only [divergence, flux, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, mass]

omit [DecidableEq V] in
theorem firstStep_iff_hittingPoisson (c : V → V → ℝ) (t : V) (h : V → ℝ)
    (hrows : ∀ i, i ≠ t → mass c i ≠ 0) : FirstStep c t h ↔ HittingPoisson c t h := by
  have hmul (i : V) (hi : i ≠ t) :
      mass c i * (∑ j, transition c i j * h j) = ∑ j, c i j * h j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold transition
    field_simp [hrows i hi]
  unfold FirstStep HittingPoisson
  constructor
  · rintro ⟨ht, hstep⟩
    refine ⟨ht, fun i hi => ?_⟩
    rw [divergence_eq]
    have he := congrArg (mass c i * ·) (hstep i hi)
    rw [mul_add, mul_one, hmul i hi] at he
    linarith
  · rintro ⟨ht, hpoisson⟩
    refine ⟨ht, fun i hi => ?_⟩
    apply mul_left_cancel₀ (hrows i hi)
    rw [mul_add, mul_one, hmul i hi]
    have he := hpoisson i hi
    rw [divergence_eq] at he
    linarith

omit [Fintype V] [DecidableEq V] in
theorem flux_antisymmetric (c : V → V → ℝ) (hc : ∀ i j, c i j = c j i)
    (h : V → ℝ) (i j : V) : flux c h i j = -flux c h j i := by
  unfold flux
  rw [hc i j]
  ring

theorem cut_flux (c : V → V → ℝ) (hc : ∀ i j, c i j = c j i) (h : V → ℝ)
    (S : Finset V) : (∑ i ∈ S, divergence c h i) = ∑ i ∈ S, ∑ j ∈ Sᶜ, flux c h i j := by
  have hcancel : (∑ i ∈ S, ∑ j ∈ S, flux c h i j) = 0 := by
    have hflip : (∑ i ∈ S, ∑ j ∈ S, flux c h i j) = -(∑ i ∈ S, ∑ j ∈ S, flux c h i j) := by
      calc
        (∑ i ∈ S, ∑ j ∈ S, flux c h i j) = ∑ j ∈ S, ∑ i ∈ S, flux c h i j := Finset.sum_comm
        _ = -(∑ i ∈ S, ∑ j ∈ S, flux c h i j) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ => flux_antisymmetric c hc h i j
    linarith
  have hsplit (i : V) : divergence c h i =
      (∑ j ∈ Sᶜ, flux c h i j) + ∑ j ∈ S, flux c h i j := by
    simpa only [divergence, Finset.compl_eq_univ_sdiff] using
      (Finset.sum_sdiff (f := flux c h i) (Finset.subset_univ S)).symm
  simp only [hsplit, Finset.sum_add_distrib, hcancel, add_zero]

theorem cut_flip (c : V → V → ℝ) (hc : ∀ i j, c i j = c j i)
    {S : Finset V} {a b : V} (hcut : BridgeCut c S a b) : BridgeCut c Sᶜ b a := by
  obtain ⟨ha, hb, hab, hz⟩ := hcut
  refine ⟨by simpa using hb, by simpa using ha, by rwa [hc b a], ?_⟩
  intro i hi j hj hp
  rw [hc i j]
  exact hz j (by simpa using hj) i (by simpa using hi) hp.symm

theorem bridge_equation (c : V → V → ℝ) (hc : ∀ i j, c i j = c j i)
    {S : Finset V} {a b t : V} (hcut : BridgeCut c S a b) (ht : t ∉ S) (h : V → ℝ)
    (hh : HittingPoisson c t h) : h a - h b = (∑ i ∈ S, mass c i) / c a b := by
  obtain ⟨ha, hb, hcpos, hz⟩ := hcut
  have hcollapse : (∑ i ∈ S, ∑ j ∈ Sᶜ, flux c h i j) = flux c h a b := by
    rw [Finset.sum_eq_single_of_mem a ha, Finset.sum_eq_single_of_mem b (by simpa using hb)]
    · intro j hj hne
      simp [flux, hz a ha j (by simpa using hj) (Or.inr hne)]
    · intro i hi hne
      refine Finset.sum_eq_zero fun j hj => ?_
      simp [flux, hz i hi j (by simpa using hj) (Or.inl hne)]
  have hsum : (∑ i ∈ S, divergence c h i) = ∑ i ∈ S, mass c i := by
    refine Finset.sum_congr rfl fun i hi => hh.2 i ?_
    rintro rfl
    exact ht hi
  rw [cut_flux c hc h S, hcollapse] at hsum
  apply (eq_div_iff hcpos.ne').2
  rwa [mul_comm]

theorem bridge_commute_difference (c : V → V → ℝ) (hc : ∀ i j, c i j = c j i)
    {S : Finset V} {a b x y : V} (hcut : BridgeCut c S a b) (hx : x ∈ S) (hy : y ∉ S)
    (toX toY : V → ℝ) (hX : HittingPoisson c x toX) (hY : HittingPoisson c y toY) :
    (toY a - toY b) + (toX b - toX a) = (∑ i, mass c i) / c a b := by
  rw [bridge_equation c hc hcut hy toY hY,
    bridge_equation c hc (cut_flip c hc hcut) (by simpa using hx) toX hX, hc b a, ← add_div,
    add_comm (∑ i ∈ S, mass c i)]
  congr 1
  simpa only [Finset.compl_eq_univ_sdiff] using
    (Finset.sum_sdiff (f := mass c) (Finset.subset_univ S))

theorem telescope (f : ℕ → ℝ) (n : ℕ) : (∑ k ∈ Finset.range n, (f k - f (k + 1))) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

theorem bridge_path_commute (c : V → V → ℝ) (hc : ∀ i j, c i j = c j i)
    (n : ℕ) (path : ℕ → V) (side : ℕ → Finset V)
    (hcut : ∀ k < n, BridgeCut c (side k) (path k) (path (k + 1)) ∧ path 0 ∈ side k ∧ path n ∉ side k)
    (toX toY : V → ℝ) (hX : HittingPoisson c (path 0) toX) (hY : HittingPoisson c (path n) toY) :
    toY (path 0) + toX (path n) =
      (∑ i, mass c i) * ∑ k ∈ Finset.range n, (c (path k) (path (k + 1)))⁻¹ := by
  have hdecomp : (∑ k ∈ Finset.range n,
      ((toY (path k) - toY (path (k + 1))) + (toX (path (k + 1)) - toX (path k)))) =
      (∑ i, mass c i) * ∑ k ∈ Finset.range n, (c (path k) (path (k + 1)))⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hb, hx, hy⟩ := hcut k (Finset.mem_range.mp hk)
    rw [bridge_commute_difference c hc hb hx hy toX toY hX hY, div_eq_mul_inv]
  rw [Finset.sum_add_distrib] at hdecomp
  have hleft := telescope (toY ∘ path) n
  have hright := telescope ((-toX) ∘ path) n
  simp only [Function.comp_apply, Pi.neg_apply, neg_sub_neg] at hleft hright
  rwa [hleft, hright, hX.1, hY.1, sub_zero, sub_zero] at hdecomp

end

end ConductanceCommute

namespace ConductanceCommute
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

open SimpleGraph

/-- Vertices reachable from `a` after deleting the undirected edge `{a,b}`. -/
def bridgeSide (G : SimpleGraph V) (a b : V) : Finset V := by
  classical
  exact Finset.univ.filter fun z => (G.deleteEdges {s(a, b)}).Reachable a z

omit [DecidableEq V] in
@[simp] theorem mem_bridgeSide (G : SimpleGraph V) (a b z : V) :
    z ∈ bridgeSide G a b ↔ (G.deleteEdges {s(a, b)}).Reachable a z := by
  classical
  simp [bridgeSide]

omit [DecidableEq V] in
theorem graph_bridge_cut (G : SimpleGraph V) (c : V → V → ℝ)
    (hc : ∀ i j, 0 ≤ c i j) (hsupp : ∀ i j, i ≠ j → (0 < c i j ↔ G.Adj i j))
    {a b : V} (hab : G.Adj a b) (hb : G.IsBridge s(a,b)) : BridgeCut c (bridgeSide G a b) a b := by
  refine ⟨(mem_bridgeSide _ _ _ _).2 .rfl, fun h =>
    (SimpleGraph.isBridge_iff.mp hb) ((mem_bridgeSide _ _ _ _).1 h),
    (hsupp a b hab.ne).2 hab, ?_⟩
  intro i hi j hj hne
  by_contra hnonzero
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  have hadj : G.Adj i j := (hsupp i j hij).1 (lt_of_le_of_ne (hc i j) (Ne.symm hnonzero))
  have he : s(i,j) ≠ s(a,b) := by
    intro he
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne.elim (fun h => h rfl) (fun h => h rfl)
    · exact (SimpleGraph.isBridge_iff.mp hb) ((mem_bridgeSide _ _ _ _).1 hi)
  have hreach := (mem_bridgeSide _ _ _ _).1 hi
  have hstep : (G.deleteEdges {s(a,b)}).Adj i j :=
    SimpleGraph.deleteEdges_adj.mpr ⟨hadj, by simpa using he⟩
  exact hj ((mem_bridgeSide _ _ _ _).2 (hreach.trans hstep.reachable))

omit [DecidableEq V] in
/-- The endpoints of a simple path are separated by the component cut of each of its bridges. -/
theorem path_bridge_separates {G : SimpleGraph V} {x y : V} (p : G.Walk x y)
    (hp : p.IsPath) (k : ℕ) (hk : k < p.length)
    (hb : G.IsBridge s(p.getVert k, p.getVert (k + 1))) :
    x ∈ bridgeSide G (p.getVert k) (p.getVert (k + 1)) ∧
      y ∉ bridgeSide G (p.getVert k) (p.getVert (k + 1)) := by
  let e := s(p.getVert k, p.getVert (k + 1))
  have hk' : k < p.edges.length := by simpa using hk
  have he : p.edges[k] = e := p.getElem_edges hk'
  have hnodup : p.edges.Nodup := hp.isTrail.edges_nodup
  have hpref : e ∉ (p.take k).edges := by
    rw [p.edges_take]
    intro h
    obtain ⟨j, hj, hEq⟩ := List.mem_iff_getElem.mp h
    have hjk : j < k := lt_of_lt_of_le hj (by simp)
    have hj' : j < p.edges.length := hjk.trans hk'
    have hEq' : p.edges[j] = e := by simpa only [List.getElem_take] using hEq
    have hjEq := (hnodup.getElem_inj_iff (hi := hj') (hj := hk')).mp (hEq'.trans he.symm)
    omega
  have hsuff : e ∉ (p.drop (k + 1)).edges := by
    rw [p.edges_drop]
    intro h
    obtain ⟨j, hj, hEq⟩ := List.mem_iff_getElem.mp h
    have hj' : k + 1 + j < p.edges.length := by
      simp only [List.length_drop] at hj
      omega
    have hEq' : p.edges[k + 1 + j] = e := by simpa only [List.getElem_drop] using hEq
    have hjEq := (hnodup.getElem_inj_iff (hi := hj') (hj := hk')).mp (hEq'.trans he.symm)
    omega
  have hprefix : (G.deleteEdges {e}).Reachable x (p.getVert k) :=
    SimpleGraph.reachable_deleteEdges_iff_exists_walk.mpr ⟨p.take k, hpref⟩
  have hsuffix : (G.deleteEdges {e}).Reachable (p.getVert (k+1)) y :=
    SimpleGraph.reachable_deleteEdges_iff_exists_walk.mpr ⟨p.drop (k+1), hsuff⟩
  refine ⟨(mem_bridgeSide _ _ _ _).2 hprefix.symm, ?_⟩
  intro hy
  apply SimpleGraph.isBridge_iff.mp hb
  exact ((mem_bridgeSide _ _ _ _).1 hy).trans hsuffix.symm

/-- The commute cost for a simple path in a conductance tree, calculated by edge reciprocals. -/
theorem tree_commute (G : SimpleGraph V) (hG : G.IsAcyclic) (c : V → V → ℝ)
    (hc : ∀ i j, 0 ≤ c i j) (hsym : ∀ i j, c i j = c j i)
    (hsupp : ∀ i j, i ≠ j → (0 < c i j ↔ G.Adj i j))
    {x y : V} (p : G.Walk x y) (hp : p.IsPath) (toX toY : V → ℝ)
    (hX : HittingPoisson c x toX) (hY : HittingPoisson c y toY) :
    toY x + toX y = (∑ i, mass c i) * ∑ k ∈ Finset.range p.length,
      (c (p.getVert k) (p.getVert (k + 1)))⁻¹ := by
  have hcut (k : ℕ) (hk : k < p.length) :
      BridgeCut c (bridgeSide G (p.getVert k) (p.getVert (k + 1)))
        (p.getVert k) (p.getVert (k + 1)) ∧
      p.getVert 0 ∈ bridgeSide G (p.getVert k) (p.getVert (k + 1)) ∧
      p.getVert p.length ∉ bridgeSide G (p.getVert k) (p.getVert (k + 1)) := by
    have hadj := p.adj_getVert_succ hk
    have hb := isAcyclic_iff_forall_adj_isBridge.mp hG hadj
    obtain ⟨hleft, hright⟩ := path_bridge_separates p hp k hk hb
    exact ⟨graph_bridge_cut G c hc hsupp hadj hb, by simpa using hleft, by simpa using hright⟩
  simpa using bridge_path_commute c hsym p.length p.getVert
    (fun k => bridgeSide G (p.getVert k) (p.getVert (k + 1))) hcut toX toY
    (by simpa using hX) (by simpa using hY)

end

end ConductanceCommute

namespace ConductanceCommute

noncomputable section

variable {V : Type*} [Fintype V] [Nonempty V]

theorem totalMass_pos (c : V → V → ℝ) (hMass : ∀ i, 0 < mass c i) : 0 < totalMass c := by
  unfold totalMass
  exact Finset.sum_pos (fun i _ => hMass i) Finset.univ_nonempty

theorem normalized_weights (c : V → V → ℝ) (hMass : ∀ i, 0 < mass c i) :
    ∑ i, invariantWeights c i = 1 := by
  unfold invariantWeights
  rw [← Finset.sum_div]
  exact div_self (totalMass_pos c hMass).ne'

omit [Nonempty V] in
theorem walk_rows (c : V → V → ℝ) (hMass : ∀ i, 0 < mass c i) (i : V) :
    ∑ j, walkMatrix c i j = 1 := by
  simp only [walkMatrix, transition, Matrix.of_apply, ← Finset.sum_div]
  exact div_self (hMass i).ne'

theorem walk_stationary (c : V → V → ℝ) (symm : ∀ i j, c i j = c j i)
    (hMass : ∀ i, 0 < mass c i) :
    invariantWeights c ᵥ* walkMatrix c = invariantWeights c := by
  funext j
  calc
    _ = ∑ i, (mass c i / totalMass c) * (c i j / mass c i) := rfl
    _ = ∑ i, c j i / totalMass c := by
      apply Finset.sum_congr rfl
      intro i _
      rw [symm i j]
      field_simp [(hMass i).ne', (totalMass_pos c hMass).ne']
    _ = _ := by rw [← Finset.sum_div]; rfl

theorem hitting_solves_conductance [DecidableEq V] (c : V → V → ℝ)
    (hn : ∀ i j, 0 ≤ c i j) (symm : ∀ i j, c i j = c j i)
    (hMass : ∀ i, 0 < mass c i) (hir : OMA.MarkovFundamental.Irreducible (walkMatrix c))
    (target : V) :
    HittingPoisson c target (fun i => OMA.MarkovFundamental.hitting (walkMatrix c) (invariantWeights c) i target) := by
  have hn' (i j : V) : 0 ≤ walkMatrix c i j := div_nonneg (hn i j) (hMass i).le
  have hπ (j : V) : 0 < invariantWeights c j := div_pos (hMass j) (totalMass_pos c hMass)
  have fv := OMA.MarkovFundamental.hitting_formula (walkMatrix c) (invariantWeights c)
    hn' (walk_rows c hMass) hir (normalized_weights c hMass) (walk_stationary c symm hMass) hπ target
  exact (firstStep_iff_hittingPoisson c target _ (fun i _ => (hMass i).ne')).1 fv

theorem computed_bridge_commute [DecidableEq V] (c : V → V → ℝ)
    (hn : ∀ i j, 0 ≤ c i j) (symm : ∀ i j, c i j = c j i)
    (hMass : ∀ i, 0 < mass c i) (hir : OMA.MarkovFundamental.Irreducible (walkMatrix c))
    (n : ℕ) (path : ℕ → V) (side : ℕ → Finset V)
    (hcut : ∀ k < n, BridgeCut c (side k) (path k) (path (k+1)) ∧ path 0 ∈ side k ∧ path n ∉ side k) :
    let time := OMA.MarkovFundamental.hitting (walkMatrix c) (invariantWeights c)
    time (path 0) (path n) + time (path n) (path 0) =
      totalMass c * ∑ k ∈ Finset.range n, (c (path k) (path (k+1)))⁻¹ := by
  dsimp only
  have hp := hitting_solves_conductance c hn symm hMass hir
  exact bridge_path_commute c symm n path side hcut _ _ (hp (path 0)) (hp (path n))

theorem fundamental_tree_commute [DecidableEq V] (G : SimpleGraph V)
    (tree : G.IsTree) (c : V → V → ℝ)
    (hn : ∀ i j, 0 ≤ c i j) (symm : ∀ i j, c i j = c j i)
    (hMass : ∀ i, 0 < mass c i) (support : ∀ i j, i ≠ j → (0 < c i j ↔ G.Adj i j))
    {x y : V} (p : G.Walk x y) (hp : p.IsPath) :
    let time := OMA.MarkovFundamental.hitting (walkMatrix c) (invariantWeights c)
    time x y + time y x = totalMass c * ∑ k ∈ Finset.range p.length,
      (c (p.getVert k) (p.getVert (k+1)))⁻¹ := by
  have hir : OMA.MarkovFundamental.Irreducible (walkMatrix c) := by
    intro i j
    obtain ⟨w⟩ := tree.connected i j
    induction w with
    | nil => exact .refl
    | cons ha _ ih =>
        exact .head (div_pos ((support _ _ ha.ne).2 ha) (hMass _)) ih
  exact tree_commute G tree.isAcyclic c hn symm support p hp _ _
    (hitting_solves_conductance c hn symm hMass hir x)
    (hitting_solves_conductance c hn symm hMass hir y)


end

end ConductanceCommute

open SimpleGraph

namespace ConductanceCommute

noncomputable section

variable {V : Type*} [Fintype V]

omit [Fintype V] in
theorem deleted_edge_reach_either (G : SimpleGraph V) (hG : G.Connected) (a b z : V) :
    (G.deleteEdges {s(a, b)}).Reachable a z ∨ (G.deleteEdges {s(a, b)}).Reachable b z := by
  let H := G.deleteEdges {s(a, b)}
  have walk (i j : V) (p : G.Walk i j) (hi : H.Reachable a i ∨ H.Reachable b i) :
      H.Reachable a j ∨ H.Reachable b j := by
    induction p with
    | nil => exact hi
    | @cons i k j hadj _ ih =>
      apply ih
      by_cases he : s(i, k) = s(a, b)
      · rcases Sym2.eq_iff.mp he with ⟨_, hkb⟩ | ⟨_, hka⟩
        · exact .inr (hkb.symm ▸ SimpleGraph.Reachable.rfl)
        · exact .inl (hka.symm ▸ SimpleGraph.Reachable.rfl)
      · have hk : H.Adj i k := SimpleGraph.deleteEdges_adj.mpr ⟨hadj, by simpa using he⟩
        exact hi.imp (fun h => h.trans hk.reachable) (fun h => h.trans hk.reachable)
  obtain ⟨p⟩ := hG a z
  exact walk a z p (.inl .rfl)

variable [DecidableEq V]

theorem bridgeSide_compl (G : SimpleGraph V) (hG : G.Connected) {a b : V}
    (hb : G.IsBridge s(a, b)) : (bridgeSide G a b)ᶜ = bridgeSide G b a := by
  classical
  ext z
  simp only [Finset.mem_compl, mem_bridgeSide]
  rw [Sym2.eq_swap (a := b) (b := a)]
  constructor
  · intro ha
    exact (deleted_edge_reach_either G hG a b z).resolve_left ha
  · intro hr ha
    exact (SimpleGraph.isBridge_iff.mp hb) (ha.trans hr.symm)

omit [DecidableEq V] in
/-- A walk crossing the cut made by deleting an edge uses that deleted edge. -/
theorem edge_mem_of_crossing {G : SimpleGraph V} {a b x y : V}
    (hx : x ∈ bridgeSide G a b) (hy : y ∉ bridgeSide G a b) (p : G.Walk x y) : s(a, b) ∈ p.edges := by
  by_contra hf
  have hreach := SimpleGraph.reachable_deleteEdges_iff_exists_walk.mpr ⟨p, hf⟩
  exact hy ((mem_bridgeSide _ _ _ _).2 (((mem_bridgeSide _ _ _ _).1 hx).trans hreach))

/-- If a connected side of one cut contains both sides of a second cut,
then it contains both endpoints of the second cut's deleted edge. -/
theorem endpoints_mem_side_of_crossing {G : SimpleGraph V} {a b c d x y : V}
    (hx : x ∈ bridgeSide G a b) (hy : y ∈ bridgeSide G a b)
    (hxc : x ∈ bridgeSide G c d) (hyc : y ∉ bridgeSide G c d) :
    c ∈ bridgeSide G a b ∧ d ∈ bridgeSide G a b := by
  have hrx := (mem_bridgeSide _ _ _ _).1 hx
  have hry := (mem_bridgeSide _ _ _ _).1 hy
  obtain ⟨p⟩ := hrx.symm.trans hry
  let q : G.Walk x y := p.map (.ofLE (deleteEdges_le _))
  have hf : s(c, d) ∈ p.edges := by
    have hf' := edge_mem_of_crossing hxc hyc q
    simpa only [q, Walk.edges_map, List.mem_map, Hom.ofLE_apply, Sym2.map_id', id,
      exists_eq_right] using hf'
  have hpc := (p.takeUntil c (p.fst_mem_support_of_mem_edges hf)).reachable
  have hpd := (p.takeUntil d (p.snd_mem_support_of_mem_edges hf)).reachable
  exact ⟨(mem_bridgeSide _ _ _ _).2 (hrx.trans hpc),
    (mem_bridgeSide _ _ _ _).2 (hrx.trans hpd)⟩

/-- The sides away from a common root of any two bridges are nested or disjoint. -/
theorem rooted_bridgeSides_laminar (G : SimpleGraph V) (hG : G.Connected) {r a b c d : V}
    (heb : G.IsBridge s(a, b))
    (hrS : r ∉ bridgeSide G a b) (hrT : r ∉ bridgeSide G c d) :
    bridgeSide G a b ⊆ bridgeSide G c d ∨ bridgeSide G c d ⊆ bridgeSide G a b ∨
      Disjoint (bridgeSide G a b) (bridgeSide G c d) := by
  classical
  let S := bridgeSide G a b
  let T := bridgeSide G c d
  by_cases hST : S ⊆ T
  · exact Or.inl hST
  by_cases hTS : T ⊆ S
  · exact Or.inr (Or.inl hTS)
  by_cases hD : Disjoint S T
  · exact Or.inr (Or.inr hD)
  obtain ⟨z, hzS, hzT⟩ := Finset.not_disjoint_iff.mp hD
  have exST : ∃ x ∈ S, x ∉ T := by
    by_contra! h
    exact hST h
  have exTS : ∃ y ∈ T, y ∉ S := by
    by_contra! h
    exact hTS h
  obtain ⟨x, hxS, hxT⟩ := exST
  obtain ⟨y, hyT, hyS⟩ := exTS
  have hcS : c ∈ S := (endpoints_mem_side_of_crossing hzS hxS hzT hxT).1
  have he : Sᶜ = bridgeSide G b a := bridgeSide_compl G hG heb
  have hyS' : y ∈ bridgeSide G b a := he ▸ (Finset.mem_compl.mpr hyS)
  have hrS' : r ∈ bridgeSide G b a := he ▸ (Finset.mem_compl.mpr hrS)
  have hcS' : c ∈ bridgeSide G b a := (endpoints_mem_side_of_crossing hyS' hrS' hyT hrT).1
  exact False.elim ((Finset.mem_compl.mp (he.symm ▸ hcS')) hcS)

omit [DecidableEq V] in
@[simp] theorem mem_rootedSide (G : SimpleGraph V) (r z : V) (e : Sym2 V) :
    z ∈ rootedSide G r e ↔ ¬ (G.deleteEdges {e}).Reachable r z := by
  classical
  simp [rootedSide]

theorem rootedSide_orientation (G : SimpleGraph V) (hG : G.Connected) (r : V) {a b : V}
    (hb : G.IsBridge s(a, b)) :
    rootedSide G r s(a, b) = bridgeSide G a b ∨ rootedSide G r s(a, b) = bridgeSide G b a := by
  classical
  let H := G.deleteEdges {s(a, b)}
  obtain har | hbr := deleted_edge_reach_either G hG a b r
  · right
    rw [← bridgeSide_compl G hG hb]
    ext z
    simp only [mem_rootedSide, Finset.mem_compl, mem_bridgeSide]
    apply not_congr
    exact ⟨fun h => har.trans h, fun h => har.symm.trans h⟩
  · left
    have hb' : G.IsBridge s(b, a) := Sym2.eq_swap ▸ hb
    rw [← bridgeSide_compl G hG hb']
    ext z
    simp only [mem_rootedSide, Finset.mem_compl, mem_bridgeSide]
    rw [Sym2.eq_swap (a := b) (b := a)]
    apply not_congr
    exact ⟨fun h => hbr.trans h, fun h => hbr.symm.trans h⟩

theorem rootedSide_laminar (G : SimpleGraph V) (hG : G.Connected) (r : V)
    (e f : Sym2 V) (he : G.IsBridge e) (hf : G.IsBridge f) :
    rootedSide G r e ⊆ rootedSide G r f ∨ rootedSide G r f ⊆ rootedSide G r e ∨
      Disjoint (rootedSide G r e) (rootedSide G r f) := by
  obtain ⟨a, b⟩ := e
  obtain ⟨c, d⟩ := f
  have hrE : r ∉ rootedSide G r s(a, b) := fun h => (mem_rootedSide _ _ _ _).1 h .rfl
  have hrF : r ∉ rootedSide G r s(c, d) := fun h => (mem_rootedSide _ _ _ _).1 h .rfl
  obtain hE | hE := rootedSide_orientation G hG r he
  · obtain hF | hF := rootedSide_orientation G hG r hf
    · simp only [hE, hF] at hrE hrF ⊢
      exact rooted_bridgeSides_laminar G hG he hrE hrF
    · simp only [hE, hF] at hrE hrF ⊢
      exact rooted_bridgeSides_laminar G hG he hrE hrF
  · have he' : G.IsBridge s(b, a) := Sym2.eq_swap ▸ he
    obtain hF | hF := rootedSide_orientation G hG r hf
    · simp only [hE, hF] at hrE hrF ⊢
      exact rooted_bridgeSides_laminar G hG he' hrE hrF
    · simp only [hE, hF] at hrE hrF ⊢
      exact rooted_bridgeSides_laminar G hG he' hrE hrF

omit [DecidableEq V] in
theorem bridge_avoided_iff_reachable {G : SimpleGraph V} {a b x y : V}
    (hb : G.IsBridge s(a, b)) (p : G.Walk x y) (hp : p.IsPath) :
    s(a, b) ∉ p.edges ↔ (G.deleteEdges {s(a, b)}).Reachable x y := by
  refine ⟨fun h => SimpleGraph.reachable_deleteEdges_iff_exists_walk.mpr ⟨p, h⟩, ?_⟩
  intro hReach hmem
  obtain ⟨k, hk, he⟩ := (p.mk_mem_edges_iff_exists).1 hmem
  have hb' : G.IsBridge s(p.getVert k, p.getVert (k + 1)) := by simpa only [he] using hb
  have hReach' :
      (G.deleteEdges {s(p.getVert k, p.getVert (k + 1))}).Reachable x y := by
    simpa only [he] using hReach
  obtain ⟨hx, hy⟩ := path_bridge_separates p hp k hk hb'
  exact hy ((mem_bridgeSide _ _ _ _).2 (((mem_bridgeSide _ _ _ _).1 hx).trans hReach'))

/-- A bridge lies on a simple path exactly when the endpoints have different
membership in the root-oriented component cut. -/
theorem edge_mem_iff_rootedSide_crossing (G : SimpleGraph V) (hG : G.Connected)
    (r : V) (e : Sym2 V) (he : G.IsBridge e) {x y : V} (p : G.Walk x y) (hp : p.IsPath) :
    e ∈ p.edges ↔
      (x ∈ rootedSide G r e ∧ y ∉ rootedSide G r e) ∨
      (x ∉ rootedSide G r e ∧ y ∈ rootedSide G r e) := by
  classical
  obtain ⟨a, b⟩ := e
  let H := G.deleteEdges {s(a, b)}
  have hxy : H.Reachable x y ↔ (H.Reachable r x ↔ H.Reachable r y) := by
    constructor
    · intro h
      exact ⟨fun h' => h'.trans h, fun h' => h'.trans h.symm⟩
    · intro hxyeq
      by_cases hx : H.Reachable r x
      · exact hx.symm.trans (hxyeq.mp hx)
      · have hy : ¬ H.Reachable r y := hx ∘ hxyeq.mpr
        obtain hr | hr := deleted_edge_reach_either G hG a b r
        · have hax : ¬ H.Reachable a x := fun h => hx (hr.symm.trans h)
          have hay : ¬ H.Reachable a y := fun h => hy (hr.symm.trans h)
          exact ((deleted_edge_reach_either G hG a b x).resolve_left hax).symm.trans
            ((deleted_edge_reach_either G hG a b y).resolve_left hay)
        · have hbx : ¬ H.Reachable b x := fun h => hx (hr.symm.trans h)
          have hby : ¬ H.Reachable b y := fun h => hy (hr.symm.trans h)
          exact ((deleted_edge_reach_either G hG a b x).resolve_right hbx).symm.trans
            ((deleted_edge_reach_either G hG a b y).resolve_right hby)
  have hp' : s(a, b) ∉ p.edges ↔ H.Reachable x y := bridge_avoided_iff_reachable he p hp
  simp only [mem_rootedSide]
  change s(a, b) ∈ p.edges ↔
    (¬ H.Reachable r x ∧ ¬ ¬ H.Reachable r y) ∨
    (¬ ¬ H.Reachable r x ∧ ¬ H.Reachable r y)
  tauto

omit [Fintype V] [DecidableEq V] in
@[simp] theorem edgeResistance_pair (c : V → V → ℝ) (hsym : ∀ i j, c i j = c j i) (a b : V) :
    edgeResistance c hsym s(a, b) = (c a b)⁻¹ := Sym2.lift_mk _ _ _

omit [DecidableEq V] in
@[simp] theorem mem_graphEdges (G : SimpleGraph V) (e : Sym2 V) : e ∈ graphEdges G ↔ e ∈ G.edgeSet := by
  classical
  simp [graphEdges]

def crosses (S : Finset V) (x y : V) : Prop := (x ∈ S ∧ y ∉ S) ∨ (x ∉ S ∧ y ∈ S)

def separatingEdges (G : SimpleGraph V) (r x y : V) : Finset (Sym2 V) := by
  classical
  exact (graphEdges G).filter (fun e => crosses (rootedSide G r e) x y)

/-- Represent the commute cost as a nonnegative weighted sum of rooted cuts. -/
theorem tree_commute_cut_expansion (G : SimpleGraph V) (hG : G.IsTree) (r : V)
    (c : V → V → ℝ) (hc : ∀ i j, 0 ≤ c i j) (hsym : ∀ i j, c i j = c j i)
    (hrows : ∀ i, 0 < mass c i) (hsupp : ∀ i j, i ≠ j → (0 < c i j ↔ G.Adj i j))
    {x y : V} (p : G.Walk x y) (hp : p.IsPath) :
    commuteCost c x y =
      (∑ i, mass c i) * ∑ e ∈ separatingEdges G r x y,
        edgeResistance c hsym e := by
  classical
  let : Nonempty V := ⟨r⟩
  unfold commuteCost
  rw [fundamental_tree_commute G hG c hc hsym hrows hsupp p hp]
  congr 1
  have edgeSetEq : p.edges.toFinset = separatingEdges G r x y := by
    ext e
    simp only [List.mem_toFinset, separatingEdges, Finset.mem_filter, mem_graphEdges]
    constructor
    · intro he
      have hg := p.edges_subset_edgeSet he
      have hb := isAcyclic_iff_forall_isBridge.mp hG.isAcyclic hg
      exact ⟨hg, (edge_mem_iff_rootedSide_crossing G hG.connected r e hb p hp).1 he⟩
    · rintro ⟨hg, hcross⟩
      have hb := isAcyclic_iff_forall_isBridge.mp hG.isAcyclic hg
      exact (edge_mem_iff_rootedSide_crossing G hG.connected r e hb p hp).2 hcross
  rw [← edgeSetEq]
  have hEdge (k : ℕ) (hk : k ∈ Finset.range p.length) : k < p.edges.length := by
    simpa using Finset.mem_range.mp hk
  have hNodup : p.edges.Nodup := hp.isTrail.edges_nodup
  apply Finset.sum_bij (fun k hk => p.edges[k]'(hEdge k hk))
  · intro k hk
    exact List.mem_toFinset.mpr (List.getElem_mem (hEdge k hk))
  · intro k hk l hl heq
    exact (hNodup.getElem_inj_iff (hi := hEdge k hk) (hj := hEdge l hl)).1 heq
  · intro e he
    obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp he)
    exact ⟨k, Finset.mem_range.mpr (by simpa using hk), heq⟩
  · intro k hk
    rw [p.getElem_edges (hEdge k hk), edgeResistance_pair]

omit [DecidableEq V] in
theorem cutWeight_nonneg (c : V → V → ℝ) (hc : ∀ i j, 0 ≤ c i j)
    (hsym : ∀ i j, c i j = c j i) (e : Sym2 V) : 0 ≤ cutWeight c hsym e := by
  have ht : 0 ≤ ∑ i, mass c i := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => hc i j
  obtain ⟨a, b⟩ := e
  have hr : 0 ≤ edgeResistance c hsym s(a, b) := by
    rw [edgeResistance_pair]
    exact inv_nonneg.mpr (hc a b)
  exact mul_nonneg ht hr

/-- One contribution to the commute distance from a cut that may separate the vertices. -/
def pairCutCost (S : Finset V) (w : ℝ) (x y : V) : ℝ := by
  classical
  exact if crosses S x y then w else 0

theorem tree_graphEdges_laminar (G : SimpleGraph V) (hG : G.IsTree) (r : V)
    {e f : Sym2 V} (he : e ∈ graphEdges G) (hf : f ∈ graphEdges G) :
    rootedSide G r e ⊆ rootedSide G r f ∨ rootedSide G r f ⊆ rootedSide G r e ∨
      Disjoint (rootedSide G r e) (rootedSide G r f) := by
  have hBridge := isAcyclic_iff_forall_isBridge.mp hG.isAcyclic
  exact rootedSide_laminar G hG.connected r e f
    (hBridge ((mem_graphEdges G e).1 he)) (hBridge ((mem_graphEdges G f).1 hf))

/-- The commute cost is the weighted cut metric of the laminar rooted edge cuts. -/
theorem tree_commute_laminar_metric (G : SimpleGraph V) (hG : G.IsTree) (r : V)
    (c : V → V → ℝ) (hc : ∀ i j, 0 ≤ c i j) (hsym : ∀ i j, c i j = c j i)
    (hrows : ∀ i, 0 < mass c i) (hsupp : ∀ i j, i ≠ j → (0 < c i j ↔ G.Adj i j))
    (x y : V) :
    commuteCost c x y =
      ∑ e ∈ graphEdges G, pairCutCost (rootedSide G r e) (cutWeight c hsym e) x y := by
  classical
  obtain ⟨p, hp⟩ := hG.connected.exists_isPath x y
  rw [tree_commute_cut_expansion G hG r c hc hsym hrows hsupp p hp, Finset.mul_sum]
  unfold separatingEdges
  rw [Finset.sum_filter]
  rfl

end

end ConductanceCommute

open SimpleGraph

namespace ConductanceCommute

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem treeCutFamily_laminar (G : SimpleGraph V) (hG : G.IsTree) (r : V) :
    CommuteTransport.Laminar (treeCutFamily G r) := by
  intro A hA B hB
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hB
  exact tree_graphEdges_laminar G hG r he hf

omit [DecidableEq V] in
theorem cutWeight_pos (G : SimpleGraph V) (r : V) (c : V → V → ℝ)
    (hsym : ∀ i j, c i j = c j i) (hrows : ∀ i, 0 < mass c i)
    (hsupp : ∀ i j, i ≠ j → (0 < c i j ↔ G.Adj i j)) {e : Sym2 V}
    (he : e ∈ graphEdges G) : 0 < cutWeight c hsym e := by
  have htotal : 0 < ∑ i, mass c i :=
    Finset.sum_pos (fun i _ => hrows i) ⟨r, Finset.mem_univ r⟩
  obtain ⟨a, b⟩ := e
  have hab : G.Adj a b := G.mem_edgeSet.mp ((mem_graphEdges G _).1 he)
  have hres : 0 < edgeResistance c hsym s(a, b) := by
    rw [edgeResistance_pair]
    exact inv_pos.mpr ((hsupp a b hab.ne).2 hab)
  exact mul_pos htotal hres

theorem treeFamilyWeight_pos (G : SimpleGraph V) (r : V) (c : V → V → ℝ)
    (hsym : ∀ i j, c i j = c j i) (hrows : ∀ i, 0 < mass c i)
    (hsupp : ∀ i j, i ≠ j → (0 < c i j ↔ G.Adj i j))
    (A : Finset V) (hA : A ∈ treeCutFamily G r) : 0 < treeFamilyWeight G r c hsym A := by
  obtain ⟨e, he, heA⟩ := Finset.mem_image.mp hA
  unfold treeFamilyWeight
  apply Finset.sum_pos'
  · intro f hf
    split
    · exact (cutWeight_pos G r c hsym hrows hsupp hf).le
    · exact le_rfl
  · exact ⟨e, he, by simpa only [heA, ↓reduceIte] using cutWeight_pos G r c hsym hrows hsupp he⟩

theorem grouped_cut_sum (G : SimpleGraph V) (r : V) (c : V → V → ℝ)
    (hsym : ∀ i j, c i j = c j i) (f : Finset V → ℝ) :
    (∑ A ∈ treeCutFamily G r, treeFamilyWeight G r c hsym A * f A) =
      ∑ e ∈ graphEdges G, cutWeight c hsym e * f (rootedSide G r e) := by
  unfold treeFamilyWeight
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  have hA : rootedSide G r e ∈ treeCutFamily G r := Finset.mem_image_of_mem _ he
  rw [Finset.sum_eq_single_of_mem (rootedSide G r e) hA]
  · simp
  · intro B _ hB
    simp [Ne.symm hB]

omit [Fintype V] in
theorem pairCutCost_eq (S : Finset V) (w : ℝ) (x y : V) :
    pairCutCost S w x y = w * CommuteTransport.crossing S x y := by
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;>
    simp [pairCutCost, crosses, CommuteTransport.crossing, hx, hy]

theorem commuteCost_eq_cutMetric (G : SimpleGraph V) (hG : G.IsTree) (r : V) (c : V → V → ℝ)
    (hc : ∀ i j, 0 ≤ c i j) (hsym : ∀ i j, c i j = c j i) (hrows : ∀ i, 0 < mass c i)
    (hsupp : ∀ i j, i ≠ j → (0 < c i j ↔ G.Adj i j)) :
    commuteCost c = CommuteTransport.cutMetric (treeCutFamily G r) (treeFamilyWeight G r c hsym) := by
  funext x y
  rw [tree_commute_laminar_metric G hG r c hc hsym hrows hsupp x y]
  unfold CommuteTransport.cutMetric
  rw [grouped_cut_sum]
  exact Finset.sum_congr rfl fun e _ => pairCutCost_eq (rootedSide G r e) (cutWeight c hsym e) x y

/-- An optimal coupling attains the edge-imbalance value for mean-hitting commute cost. -/
theorem tree_commute_optimal_transport (G : SimpleGraph V) (hG : G.IsTree) (r : V) (c : V → V → ℝ)
    (hc : ∀ i j, 0 ≤ c i j) (hsym : ∀ i j, c i j = c j i) (hrows : ∀ i, 0 < mass c i)
    (hsupp : ∀ i j, i ≠ j → (0 < c i j ↔ G.Adj i j)) (p q : V → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y)
    (hp₁ : ∑ x, p x = 1) (hq₁ : ∑ y, q y = 1) :
    ∃ γ, CommuteTransport.Coupled p q γ ∧
      CommuteTransport.cost (commuteCost c) γ = treeOTValue G r c hsym p q ∧
      ∀ μ, CommuteTransport.Coupled p q μ →
        CommuteTransport.cost (commuteCost c) γ ≤ CommuteTransport.cost (commuteCost c) μ := by
  rw [commuteCost_eq_cutMetric G hG r c hc hsym hrows hsupp]
  obtain ⟨γ, hg, hv, hmin⟩ := CommuteTransport.laminar_transport (treeCutFamily G r)
    (treeFamilyWeight G r c hsym) (treeCutFamily_laminar G hG r)
    (treeFamilyWeight_pos G r c hsym hrows hsupp) p q hp hq hp₁ hq₁
  rw [grouped_cut_sum] at hv
  exact ⟨γ, hg, hv, hmin⟩

/-- The signed sum of rooted cut imbalances is a feasible and optimal dual potential. -/
theorem tree_commute_dual_certificate (G : SimpleGraph V) (hG : G.IsTree) (r : V) (c : V → V → ℝ)
    (hc : ∀ i j, 0 ≤ c i j) (hsym : ∀ i j, c i j = c j i) (hrows : ∀ i, 0 < mass c i)
    (hsupp : ∀ i j, i ≠ j → (0 < c i j ↔ G.Adj i j)) (p q : V → ℝ) :
    let φ := CommuteTransport.cutPotential (treeCutFamily G r) (treeFamilyWeight G r c hsym) p q
    (∀ x y, φ x - φ y ≤ commuteCost c x y) ∧
      (∑ x, (p x - q x) * φ x) = treeOTValue G r c hsym p q := by
  dsimp only
  rw [commuteCost_eq_cutMetric G hG r c hc hsym hrows hsupp]
  refine ⟨CommuteTransport.cutPotential_feasible _ _ (fun A hA =>
    (treeFamilyWeight_pos G r c hsym hrows hsupp A hA).le) p q, ?_⟩
  rw [CommuteTransport.cutPotential_value, grouped_cut_sum]
  rfl

end

end ConductanceCommute

open CommuteTransport OMA.MarkovFundamental ConductanceCommute OMA.S_mo_279257 in
theorem OMA.solution : type_of% @OMA.S_mo_279257.main := by
  refine ⟨?_, ?_, ?_, @laminar_transport, ?_, @tree_commute_optimal_transport,
    @tree_commute_dual_certificate⟩
  · intro V _ _ _ P π data
    refine ⟨kernel_isUnit P π data.nonnegative data.rows data.irreducible data.normalized data.stationary, ?_, ?_⟩
    · intro j
      have fv := hitting_formula P π data.nonnegative data.rows data.irreducible
        data.normalized data.stationary data.positive j
      exact ⟨fv, fun v hv => hitting_unique P data.nonnegative data.rows data.irreducible j v _ hv fv⟩
    · exact truncated_tendsto_fundamental P π data.nonnegative data.rows data.irreducible
        data.normalized data.stationary data.positive
  · intro V _ _ _ c hn hc hm hir n path side hcut
    exact computed_bridge_commute c hn hc hm hir n path side hcut
  · intro V _ _ _ G tree c hn hc hm support x y p hp
    exact fundamental_tree_commute G tree c hn hc hm support p hp
  · intro V _ _ family w hw p q
    exact ⟨cutPotential_feasible family w hw p q, cutPotential_value family w p q⟩
