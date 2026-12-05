import OMAStatements.S_arxiv_2510_04604

open scoped BigOperators

namespace OMA.S_arxiv_2510_04604

theorem centered_bound {a c r : ℝ} (h : |a - c| ≤ r) (x : ℝ) :
    c * x - r * |x| ≤ a * x ∧ a * x ≤ c * x + r * |x| := by
  have hb : |(a - c) * x| ≤ r * |x| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg x)
  constructor
  · linarith [(abs_le.mp hb).1]
  · linarith [(abs_le.mp hb).2]

theorem sign_abs {n : ℕ} {s : Fin n → Bool} {x : Fin n → ℝ}
    (h : inOrthant s x) (j : Fin n) : sign (s j) * x j = |x j| := by
  have hj := h j
  cases hs : s j <;> simp [sign, hs] at hj ⊢
  · exact (abs_of_nonpos hj).symm
  · exact (abs_of_nonneg hj).symm

theorem sign_radius (r : ℝ) (hr : 0 ≤ r) (s : Bool) : |r * sign s| = r := by
  cases s <;> simp [sign, abs_of_nonneg hr]

noncomputable def favorable {m n : ℕ} (p : IntervalData m n)
    (s : Fin n → Bool) : Scenario p where
  A := fun i j => p.Ac i j - p.Ar i j * sign (s j)
  b := p.bHi
  c := fun j => p.cC j + p.cR j * sign (s j)
  D := p.dHi
  hA := by
    intro i j
    rw [show p.Ac i j - p.Ar i j * sign (s j) - p.Ac i j =
      -(p.Ar i j * sign (s j)) by ring, abs_neg, sign_radius _ (p.hAr i j)]
  hb i := ⟨p.hb i, le_rfl⟩
  hc := by
    intro j
    rw [add_sub_cancel_left, sign_radius _ (p.hcR j)]
  hD i j := ⟨p.hd i j, le_rfl⟩

theorem in_own_orthant {n : ℕ} (x : Fin n → ℝ) :
    inOrthant (fun j => decide (0 ≤ x j)) x := by
  intro j
  by_cases hx : 0 ≤ x j
  · simpa [sign, hx] using hx
  · simpa [sign, hx] using le_of_lt (lt_of_not_ge hx)

theorem favorable_eq {m n : ℕ} (p : IntervalData m n) (s : Fin n → Bool)
    (x : Fin n → ℝ) (hx : inOrthant s x) :
    (scenarioFeasible (favorable p s) x ↔ optimistic p x) ∧
      score (favorable p s).c x = optimisticScore p x := by
  have hsign j := sign_abs hx j
  have row i : ∑ j, ((p.Ac i j - p.Ar i j * sign (s j)) * x j - p.dHi i j * |x j|) =
      ∑ j, (p.Ac i j * x j - (p.Ar i j + p.dHi i j) * |x j|) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [← hsign j]
    ring
  constructor
  · simp [scenarioFeasible, favorable, optimistic, row]
  · unfold score optimisticScore
    apply Finset.sum_congr rfl
    intro j _
    change (p.cC j + p.cR j * sign (s j)) * x j = _
    rw [← hsign j]
    ring

theorem orthant_eq {m n : ℕ} (p : IntervalData m n) (s : Fin n → Bool)
    (x : Fin n → ℝ) (hx : inOrthant s x) :
    (optimisticLP p s x ↔ optimistic p x) ∧ optimisticLPScore p s x = optimisticScore p x := by
  have hsign j := sign_abs hx j
  have row i : ∑ j, (p.Ac i j - (p.Ar i j + p.dHi i j) * sign (s j)) * x j =
      ∑ j, (p.Ac i j * x j - (p.Ar i j + p.dHi i j) * |x j|) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [← hsign j]
    ring
  constructor
  · simp [optimisticLP, optimistic, hx, row]
  · unfold optimisticLPScore optimisticScore
    apply Finset.sum_congr rfl
    intro j _
    rw [← hsign j]
    ring

theorem adverse_eq {m n : ℕ} (p : IntervalData m n) (s : Fin n → Bool)
    (a : Scenario p) (hb : a.b = p.bLo) (hd : a.D = p.dLo)
    (hA : ∀ i j, a.A i j = p.Ac i j + p.Ar i j * sign (s j))
    (hc : ∀ j, a.c j = p.cC j - p.cR j * sign (s j))
    (x : Fin n → ℝ) (hx : inOrthant s x) :
    (scenarioFeasible a x ↔ robust p x) ∧ score a.c x = robustScore p x := by
  have hsign j := sign_abs hx j
  have row i : ∑ j, (a.A i j * x j - a.D i j * |x j|) =
      ∑ j, (p.Ac i j * x j + (p.Ar i j - p.dLo i j) * |x j|) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hA, hd, ← hsign j]
    ring
  constructor
  · simp [scenarioFeasible, robust, hb, row]
  · unfold score robustScore
    apply Finset.sum_congr rfl
    intro j _
    rw [hc, ← hsign j]
    ring

theorem le_optimal {n : ℕ} {f : (Fin n → ℝ) → Prop} {g : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hx : f x) : (g x : EReal) ≤ optimalValue f g :=
  le_iSup (fun y : {y // f y} => (g y.val : EReal)) ⟨x, hx⟩

theorem optimistic_bounds {m n : ℕ} (p : IntervalData m n) (a : Scenario p)
    (x : Fin n → ℝ) (hx : scenarioFeasible a x) :
    optimistic p x ∧ score a.c x ≤ optimisticScore p x := by
  constructor
  · intro i
    have h := hx i
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) (h.trans (a.hb i).2)
    have hA := (centered_bound (a.hA i j) (x j)).1
    have hD := mul_le_mul_of_nonneg_right (a.hD i j).2 (abs_nonneg (x j))
    linarith
  · exact Finset.sum_le_sum fun j _ => (centered_bound (a.hc j) (x j)).2

theorem robust_bounds {m n : ℕ} (p : IntervalData m n) (a : Scenario p)
    (x : Fin n → ℝ) (hx : robust p x) :
    scenarioFeasible a x ∧ robustScore p x ≤ score a.c x := by
  constructor
  · intro i
    have h := hx i
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) (h.trans (a.hb i).1)
    have hA := (centered_bound (a.hA i j) (x j)).2
    have hD := mul_le_mul_of_nonneg_right (a.hD i j).1 (abs_nonneg (x j))
    linarith
  · exact Finset.sum_le_sum fun j _ => (centered_bound (a.hc j) (x j)).1

end OMA.S_arxiv_2510_04604

open OMA.S_arxiv_2510_04604

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_04604.main := by
  intro m n p
  have hbest : best p = optimalValue (optimistic p) (optimisticScore p) := by
    apply le_antisymm
    · apply iSup_le
      intro a
      apply iSup_le
      intro x
      have ⟨hx, hv⟩ := optimistic_bounds p a x.val x.property
      exact (EReal.coe_le_coe_iff.mpr hv).trans (le_optimal hx)
    · apply iSup_le
      intro x
      let s := fun j => decide (0 ≤ x.val j)
      have ⟨hx, hv⟩ := favorable_eq p s x.val (in_own_orthant x.val)
      rw [← hv]
      exact (le_optimal (hx.mpr x.property)).trans
        (le_iSup (fun a : Scenario p => scenarioValue a) (favorable p s))
  have hlower : optimalValue (robust p) (robustScore p) ≤ worst p := by
    apply le_iInf
    intro a
    apply iSup_le
    intro x
    have ⟨hx, hv⟩ := robust_bounds p a x.val x.property
    exact (EReal.coe_le_coe_iff.mpr hv).trans (le_optimal hx)
  refine ⟨hbest, ?_, hlower, ?_⟩
  · rw [hbest]
    apply le_antisymm
    · apply iSup_le
      intro x
      let s := fun j => decide (0 ≤ x.val j)
      have hs : inOrthant s x.val := in_own_orthant x.val
      have ⟨hx, hv⟩ := orthant_eq p s x.val hs
      rw [← hv]
      exact (le_optimal (hx.mpr x.property)).trans
        (le_iSup (fun t : Fin n → Bool => optimalValue (optimisticLP p t) (optimisticLPScore p t)) s)
    · apply iSup_le
      intro s
      apply iSup_le
      intro x
      have ⟨hx, hv⟩ := orthant_eq p s x.val x.property.1
      rw [hv]
      exact le_optimal (hx.mp x.property)
  · rintro s a hb hd hA hc _ ⟨y, hy, hf, hval⟩
    apply le_antisymm _ hlower
    have ⟨hy', hv⟩ := adverse_eq p s a hb hd hA hc y hy
    calc
      worst p ≤ scenarioValue a := iInf_le _ a
      _ = (robustScore p y : EReal) := by rw [hval, hv]
      _ ≤ _ := le_optimal (hy'.mp hf)
