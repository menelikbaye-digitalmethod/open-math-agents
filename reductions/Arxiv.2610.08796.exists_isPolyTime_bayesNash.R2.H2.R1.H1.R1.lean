import OMAReductions.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R2_H2_R1

-- Reduction Arxiv.2610.08796.exists_isPolyTime_bayesNash.R2.H2.R1.H1.R1
-- Credit: @amtamasi
/-! Fixed-threshold coverage via a support pattern and two budget-free endpoints.
Kintali's exact-pattern construction fixes the allowed positive attacker pairs and the
statuses of targets. Fixing the threshold separates the pressure inequalities in the
attacker rows from the affine best-response inequalities in the coverage. For the latter,
the budget can be restored by rational interpolation between its coordinatewise extremal points. Monotonicity of utility
allows the individual coordinate extrema to be attained by different witnesses.
The endpoint problem has only box constraints and comparisons involving two coordinates.
See Kintali, A Polynomial-Time Algorithm for Exact Equilibria in Bayesian Simple
Security Games (24 November 2026), section 1; and @paynebrowning's reduction #3491. -/

namespace OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R2_H2_R1_H1_R1
open Arxiv.«2610.08796» ComplexityTheory BigOperators

/-- Select Boolean statuses and support from some promised equilibrium. No rational
coverage, threshold search, or numerical attack probabilities are returned. -/
def H1 : Prop :=
  ∃ M : GameInput × ℚ → (List Bool × List Bool) × List (List Bool), IsPolyTime M ∧
  ∀ g lam, g.Valid →
    let c (e : EquilibriumOutput) (j : Fin g.numTargets) := e.1[j.val]?.getD 0
    let p (e : EquilibriumOutput) (i : Fin g.numTypes) (j : Fin g.numTargets) :=
      ((e.2[i.val]?.getD [])[j.val]?).getD 0
    let u e (i : Fin g.numTypes) (j : Fin g.numTargets) :=
      (1-c e j)*(g.attackerPayoff i j).1+c e j*(g.attackerPayoff i j).2
    let w e (j : Fin g.numTargets) := (∑ i, g.prior i*p e i j)*((g.defenderPayoff j).2-(g.defenderPayoff j).1)
    let ok (e : EquilibriumOutput) := e.1.length = g.numTargets ∧ e.2.length = g.numTypes ∧
      (∑ j, c e j) = g.1 ∧ (∀ j, 0 ≤ c e j ∧ c e j ≤ 1) ∧
      (∀ i : Fin g.numTypes, (e.2[i.val]?.getD []).length = g.numTargets ∧ (∑ j, p e i j) = 1 ∧ ∀ j, 0 ≤ p e i j) ∧
      (∀ i j k, 0 < p e i j → u e i k ≤ u e i j) ∧
      (∀ j, 0 < c e j → lam ≤ w e j) ∧ (∀ j, c e j < 1 → w e j ≤ lam)
    let m := M (g,lam)
    let pos (j : Fin g.numTargets) := m.1.1[j.val]?.getD false
    let slack (j : Fin g.numTargets) := m.1.2[j.val]?.getD false
    let mark (i : Fin g.numTypes) (j : Fin g.numTargets) := ((m.2[i.val]?.getD [])[j.val]?).getD false
    (∃ e, ok e) → ∃ e, ok e ∧
      (∀ j, (pos j = false → c e j = 0) ∧ (slack j = false → c e j = 1) ∧
        (pos j = true → lam ≤ w e j) ∧ (slack j = true → w e j ≤ lam)) ∧
      (∀ i j, 0 < p e i j → mark i j = true) ∧ ∀ i j k, mark i j = true → u e i k ≤ u e i j


/-- Compute the two endpoints of one coordinate projection of a nonempty closed
ordinal cell. Each comparison has at most two variables. The endpoint algorithm
receives neither a threshold nor an attacker allocation and has no budget equation. -/
def H2 : Prop :=
  ∃ E : (GameInput × ((List Bool × List Bool) × List (List Bool))) × ℕ → ℚ × ℚ,
    IsPolyTime E ∧ ∀ g m, g.Valid →
    let u (x : Fin g.numTargets → ℚ) (i : Fin g.numTypes) (j : Fin g.numTargets) :=
      (1-x j)*(g.attackerPayoff i j).1+x j*(g.attackerPayoff i j).2
    let cell (x : Fin g.numTargets → ℚ) :=
      (∀ j, (0 ≤ x j ∧ x j ≤ 1) ∧ (m.1.1[j.val]?.getD false = false → x j = 0) ∧
        (m.1.2[j.val]?.getD false = false → x j = 1)) ∧
      ∀ (i : Fin g.numTypes) (j k : Fin g.numTargets),
        ((m.2[i.val]?.getD [])[j.val]?).getD false = true → u x i k ≤ u x i j
    (∃ x, cell x) → ∀ j : Fin g.numTargets,
      let w := E ((g,m),j.val)
      (∃ x, cell x ∧ x j = w.1) ∧ (∃ x, cell x ∧ x j = w.2) ∧
      ∀ x, cell x → w.1 ≤ x j ∧ x j ≤ w.2

/-- Finite-machine cost of composing a mask and endpoint routine with rational budget interpolation. -/
def H3 : Prop :=
  ∀ (M : GameInput × ℚ → (List Bool × List Bool) × List (List Bool))
    (E : (GameInput × ((List Bool × List Bool) × List (List Bool))) × ℕ → ℚ × ℚ),
    IsPolyTime M → IsPolyTime E → IsPolyTime (fun z : GameInput × ℚ =>
      let a (j : Fin z.1.numTargets) := (E ((z.1,M z),j.val)).1
      let b (j : Fin z.1.numTargets) := (E ((z.1,M z),j.val)).2
      let t := ((z.1.1:ℚ) - ∑ j, a j) / ((∑ j, b j) - ∑ j, a j)
      List.ofFn (fun j => (1-t)*a j + t*b j))

theorem budget_mix {n : ℕ} (a b : Fin n → ℚ) (r : ℚ)
    (ha : (∑ j, a j) ≤ r) (hb : r ≤ ∑ j, b j) :
    let t := (r - ∑ j, a j) / ((∑ j, b j) - ∑ j, a j)
    (0 ≤ t ∧ t ≤ 1) ∧ (∑ j, ((1-t)*a j + t*b j)) = r := by
  dsimp only
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  generalize (∑ j, a j) = A at *
  generalize (∑ j, b j) = B at *
  by_cases h : B = A
  · subst B
    simp [le_antisymm hb ha]
  · have pos : 0 < B-A := by grind
    constructor
    · exact ⟨div_nonneg (by linarith) pos.le,(div_le_one pos).mpr (by linarith)⟩
    · field_simp
      nlinarith

private theorem blend_le {a b c d t : ℚ} (ht : 0 ≤ t ∧ t ≤ 1)
    (h₁ : a ≤ b) (h₂ : c ≤ d) : (1-t)*a+t*c ≤ (1-t)*b+t*d :=
  add_le_add (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht.2)) (mul_le_mul_of_nonneg_left h₂ ht.1)

private theorem blend_pay (t a b u v : ℚ) :
    (1-((1-t)*a+t*b))*u + ((1-t)*a+t*b)*v =
    (1-t)*((1-a)*u+a*v) + t*((1-b)*u+b*v) := by ring

theorem main : H1 → H2 → H3 → OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R2_H2_R1.H1 := by
  rintro ⟨M,hM,hpat⟩ ⟨E,hE,hext⟩ hcost
  refine ⟨_,hcost M E hM hE,?_⟩
  intro g lam hg promise
  obtain ⟨e,hprof,flags,support,optimal⟩ := hpat g lam hg promise
  obtain ⟨_,hp,hbudget,hbox,hrows,_,_,_⟩ := hprof
  let m := M (g,lam)
  let cv (j : Fin g.numTargets) := e.1[j.val]?.getD 0
  let a (j : Fin g.numTargets) := (E ((g,m),j.val)).1
  let b (j : Fin g.numTargets) := (E ((g,m),j.val)).2
  let t := ((g.1:ℚ) - ∑ j, a j) / ((∑ j, b j) - ∑ j, a j)
  let x (j : Fin g.numTargets) := (1-t)*a j + t*b j
  let cell (v : Fin g.numTargets → ℚ) :=
    (∀ j, (0 ≤ v j ∧ v j ≤ 1) ∧ (m.1.1[j.val]?.getD false = false → v j = 0) ∧
      (m.1.2[j.val]?.getD false = false → v j = 1)) ∧
    ∀ (i : Fin g.numTypes) (j k : Fin g.numTargets),
      ((m.2[i.val]?.getD [])[j.val]?).getD false = true →
      (1-v k)*(g.attackerPayoff i k).1+v k*(g.attackerPayoff i k).2 ≤
      (1-v j)*(g.attackerPayoff i j).1+v j*(g.attackerPayoff i j).2
  have hc : cell cv := by
    constructor
    · intro j
      exact ⟨hbox j,(flags j).1,(flags j).2.1⟩
    · exact optimal
  have ext := hext g m hg ⟨cv,hc⟩
  have mono (i : Fin g.numTypes) (j : Fin g.numTargets) {l r : ℚ} (h : l ≤ r) :
      (1-r)*(g.attackerPayoff i j).1+r*(g.attackerPayoff i j).2 ≤
      (1-l)*(g.attackerPayoff i j).1+l*(g.attackerPayoff i j).2 := by
    have slope := (hg.2.2.2.2 i).2.2 j
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr slope)]
  have ca : cell a := by
    constructor
    · intro j
      obtain ⟨v,hv,hit⟩ := (ext j).1
      change v j = a j at hit
      rw [← hit]
      exact hv.1 j
    · intro i j k marked
      obtain ⟨v,hv,hit⟩ := (ext k).1
      change v k = a k at hit
      rw [← hit]
      exact (hv.2 i j k marked).trans (mono i j ((ext j).2.2 v hv).1)
  have cb : cell b := by
    constructor
    · intro j
      obtain ⟨v,hv,hit⟩ := (ext j).2.1
      change v j = b j at hit
      rw [← hit]
      exact hv.1 j
    · intro i j k marked
      obtain ⟨v,hv,hit⟩ := (ext j).2.1
      change v j = b j at hit
      rw [← hit]
      exact (mono i k ((ext k).2.2 v hv).2).trans (hv.2 i j k marked)
  have lower : (∑ j, a j) ≤ ∑ j, cv j := Finset.sum_le_sum fun j _ => ((ext j).2.2 cv hc).1
  have upper : (∑ j, cv j) ≤ ∑ j, b j := Finset.sum_le_sum fun j _ => ((ext j).2.2 cv hc).2
  change (∑ j, cv j) = (g.1:ℚ) at hbudget
  rw [hbudget] at lower upper
  obtain ⟨ht,hsum⟩ := budget_mix a b (g.1:ℚ) lower upper
  have hx : cell x := by
    constructor
    · intro j
      obtain ⟨haj,az,ao⟩ := ca.1 j
      obtain ⟨hbj,bz,bo⟩ := cb.1 j
      refine ⟨⟨?_,?_⟩,?_,?_⟩
      · simpa only [x,mul_zero,add_zero] using blend_le ht haj.1 hbj.1
      · simpa only [x,mul_one,sub_add_cancel] using blend_le ht haj.2 hbj.2
      · intro h
        change (1-t)*a j+t*b j = 0
        have ha : a j = 0 := az h
        have hb : b j = 0 := bz h
        simp [ha,hb]
      · intro h
        have ha : a j = 1 := ao h
        have hb : b j = 1 := bo h
        simp [x,ha,hb]
    · intro i j k h
      dsimp only [x]
      rw [blend_pay,blend_pay]
      exact blend_le ht (ca.2 i j k h) (cb.2 i j k h)
  refine ⟨e.2,?_⟩
  change (List.ofFn x).length = _ ∧ _
  simp only [List.length_ofFn,List.getElem?_eq_getElem,Fin.isLt,
    List.getElem_ofFn,Option.getD_some,true_and]
  refine ⟨hp,hsum,fun j => (hx.1 j).1,hrows,?_,?_,?_⟩
  · intro i j k h
    exact hx.2 i j k (support i j h)
  · intro j hj
    apply (flags j).2.2.1
    cases h : m.1.1[j.val]?.getD false with
    | false => exact False.elim ((ne_of_gt hj) ((hx.1 j).2.1 h))
    | true => exact h
  · intro j hj
    apply (flags j).2.2.2
    cases h : m.1.2[j.val]?.getD false with
    | false => exact False.elim ((ne_of_lt hj) ((hx.1 j).2.2 h))
    | true => exact h

end OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R2_H2_R1_H1_R1
