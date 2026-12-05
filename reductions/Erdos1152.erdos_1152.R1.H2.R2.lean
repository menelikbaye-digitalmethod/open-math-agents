import OMAReductions.R_Erdos1152_erdos_1152_R1

/-!
# Alternation tests for near-minimal-degree interpolation

Source: https://www.erdosproblems.com/1152
Credit: @William7743

A difference of two interpolants on n distinct nodes factors through their
nodal polynomial. At degree n+k the remaining polynomial has degree at most k.
Thus k+1 separated sign changes of the weighted residual certify a uniform
approximation obstruction on a single row. The analytical question is to
produce these finite certificates on every positive-measure test set.
-/

namespace OMA.R_Erdos1152_erdos_1152_R1_H2_R2
open Filter MeasureTheory Polynomial
open scoped Topology

private theorem divergence_of_uniform_obstructions (f : ℝ → ℝ) (hf : Continuous f)
    (p : ℕ → ℝ[X])
    (tests : ∀ K : Set ℝ, MeasurableSet K → K ⊆ Set.Icc (-1 : ℝ) 1 → volume K ≠ 0 →
      ¬ TendstoUniformlyOn (fun n x => (p n).eval x) f atTop K) :
    ∀ᵐ x ∂volume.restrict (Set.Icc (-1 : ℝ) 1),
      ¬ Tendsto (fun n => (p n).eval x) atTop (𝓝 (f x)) := by
  let C := {x : ℝ | Tendsto (fun n => (p n).eval x) atTop (𝓝 (f x))}
  have mc : MeasurableSet C := by
    have eqn : C = {x : ℝ | Tendsto (fun n => (p n).eval x - f x) atTop (𝓝 0)} := by
      ext x
      change Tendsto _ _ (𝓝 (f x)) ↔ Tendsto _ _ (𝓝 0)
      constructor
      · intro h
        simpa using h.sub (tendsto_const_nhds (x := f x))
      · intro h
        simpa using h.add (tendsto_const_nhds (x := f x))
    rw [eqn]
    exact measurableSet_tendsto _ (fun n => ((p n).continuous.measurable.sub hf.measurable))
  rw [ae_iff]
  change volume.restrict _ {x : ℝ | ¬ ¬ Tendsto _ _ _} = 0
  simp only [not_not]
  change volume.restrict _ C = 0
  rw [Measure.restrict_apply mc]
  let S := C ∩ Set.Icc (-1 : ℝ) 1
  change volume S = 0
  by_contra hS
  have ms : MeasurableSet S := mc.inter measurableSet_Icc
  have small : volume S ≠ ⊤ := ne_top_of_le_ne_top isCompact_Icc.measure_ne_top
    (measure_mono Set.inter_subset_right)
  have pos := ENNReal.toReal_pos hS small
  obtain ⟨T, hTS, mt, hT, uniform⟩ := tendstoUniformlyOn_of_ae_tendsto
    (μ := volume) (s := S) (fun n => (p n).continuous.stronglyMeasurable)
    hf.stronglyMeasurable ms small (Eventually.of_forall fun _ hx => hx.1) (half_pos pos)
  apply tests (S \ T) (ms.diff mt) (fun _ hx => hx.1.2) _ uniform
  intro hz
  have h := measure_sdiff_add_inter (μ := volume) S mt
  rw [hz, zero_add, Set.inter_eq_right.mpr hTS] at h
  have ltS := (ENNReal.ofReal_lt_iff_lt_toReal (half_pos pos).le small).2 (half_lt_self pos)
  exact (not_lt_of_ge (h ▸ hT)) ltS

private theorem excess_tendsto (d : ℕ → ℕ)
    (hd : Tendsto (fun n : ℕ => (d n : ℝ) / n) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => ((d n - n : ℕ) : ℝ) / n) atTop (𝓝 0) := by
  have h := (hd.sub (tendsto_const_nhds (x := (1 : ℝ)))).max
    (tendsto_const_nhds (x := (0 : ℝ)))
  simp only [sub_self, max_self] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  change max ((d n : ℝ)/n - 1) 0 = ((d n - n : ℕ) : ℝ)/n
  by_cases hd' : n ≤ d n
  · rw [Nat.cast_sub hd', sub_div, div_self hn'.ne', max_eq_left]
    exact sub_nonneg.mpr ((one_le_div hn').mpr (by exact_mod_cast hd'))
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, zero_div, max_eq_right]
    exact sub_nonpos.mpr ((div_le_one hn').mpr (by exact_mod_cast (by omega : d n ≤ n)))

/-- A polynomial vanishing at the prescribed nodes cannot exhibit this many
separated sign changes after multiplication by the nodal polynomial. -/
def H1 : Prop :=
  ∀ (s : Finset ℝ) (k : ℕ) (g : ℝ[X]), g.natDegree ≤ s.card + k →
    (∀ x ∈ s, g.eval x = 0) →
    ∀ a b : Fin (k+1) → ℝ, (∀ i, a i < b i) →
      (∀ i j, i < j → b i ≤ a j) →
      let v (x : ℝ) := g.eval x * ∏ y ∈ s, (x - y)
      ¬ ∀ i, v (a i) * v (b i) < 0

/-- Find finite alternation certificates for one continuous function on arbitrarily
late rows in every positive-measure test set. The comparison polynomial may
depend on the row and the test set. -/
def H2 : Prop :=
  ∀ s : ℕ → Finset ℝ, (∀ n, (s n).card = n) →
    (∀ n, ∀ x ∈ s n, x ∈ Set.Icc (-1 : ℝ) 1) →
    ∀ k : ℕ → ℕ, Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 0) →
      ∃ f : ℝ → ℝ, Continuous f ∧
        ∀ K : Set ℝ, MeasurableSet K → K ⊆ Set.Icc (-1 : ℝ) 1 → volume K ≠ 0 →
          ∃ e : ℝ, 0 < e ∧ ∀ N : ℕ, ∃ n ≥ N, ∃ r : ℝ[X],
            r.natDegree ≤ n + k n ∧ (∀ x ∈ s n, r.eval x = f x) ∧
            ∃ a b : Fin (k n + 1) → ℝ, (∀ i, a i < b i) ∧
              (∀ i j, i < j → b i ≤ a j) ∧
              let err (x : ℝ) := f x - r.eval x
              let v (x : ℝ) := err x * ∏ y ∈ s n, (x - y)
              ∀ i, a i ∈ K ∧ b i ∈ K ∧ e < |err (a i)| ∧ e < |err (b i)| ∧
                v (a i) * v (b i) < 0

private theorem stable_sign {p f r w e : ℝ} (h : |p - f| < e) (gap : e < |f-r|)
    (hw : w ≠ 0) : 0 < ((p-r)*w)*((f-r)*w) := by
  have close := abs_lt.mp h
  have same : 0 < (p-r)*(f-r) := by
    rcases le_or_gt 0 (f-r) with pos | neg
    · rw [abs_of_nonneg pos] at gap
      exact mul_pos (by linarith [close.1]) (by linarith [abs_nonneg (p-f)])
    · rw [abs_of_neg neg] at gap
      exact mul_pos_of_neg_of_neg (by linarith [close.2]) neg
  calc
    0 < ((p-r)*(f-r))*w^2 := mul_pos same (sq_pos_of_ne_zero hw)
    _ = _ := by ring

theorem main : H1 → H2 → OMA.R_Erdos1152_erdos_1152_R1.H2 := by
  intro row cert s card inside d hd
  let k (n : ℕ) := d n - n
  obtain ⟨f,hf,tests⟩ := cert s card inside k (excess_tendsto d hd)
  refine ⟨f,hf,?_⟩
  intro p deg interp
  apply divergence_of_uniform_obstructions f hf p
  intro K mK inK posK uniform
  obtain ⟨e,he,late⟩ := tests K mK inK posK
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp uniform e he)
  obtain ⟨n,hn,r,hr,hrf,a,b,hab,hsep,signs⟩ := late (max N 1)
  have hpn := deg n ((le_max_right N 1).trans hn)
  have dg : (p n - r).natDegree ≤ (s n).card + k n := by
    apply (Polynomial.natDegree_sub_le _ _).trans
    apply max_le
    · rw [card]; dsimp [k]; omega
    · rwa [card]
  apply row (s n) (k n) (p n-r) dg (fun x hx => by simp [interp n x hx, hrf x hx])
    a b hab hsep
  intro i
  rcases signs i with ⟨ha,hb,ga,gb,flip⟩
  let w (x : ℝ) := ∏ y ∈ s n, (x-y)
  let v (x : ℝ) := (f x - r.eval x) * w x
  let u (x : ℝ) := ((p n).eval x - r.eval x) * w x
  change v (a i) * v (b i) < 0 at flip
  have nz (x y : ℝ) (h : v x * v y < 0) : w x ≠ 0 := by
    intro z
    simp [v,z] at h
  have close (x : ℝ) (hx : x ∈ K) : |(p n).eval x - f x| < e := by
    simpa only [Real.dist_eq, abs_sub_comm] using hN n ((le_max_left N 1).trans hn) x hx
  have sa : 0 < u (a i) * v (a i) := stable_sign (close _ ha) ga (nz _ _ flip)
  have sb : 0 < u (b i) * v (b i) := stable_sign (close _ hb) gb (nz _ _ (mul_comm (v (a i)) _ ▸ flip))
  have pos : 0 < (u (a i) * u (b i)) * (v (a i) * v (b i)) := by
    rw [show u (a i)*u (b i)*(v (a i)*v (b i)) = (u (a i)*v (a i))*(u (b i)*v (b i)) by ring]
    exact mul_pos sa sb
  have neg := ((mul_pos_iff.mp pos).resolve_left (fun h => (not_lt_of_ge h.2.le) flip)).1
  simpa only [Polynomial.eval_sub] using neg

open Set in
/-- A real polynomial that changes sign on each of `m` intervals with disjoint interiors
has degree at least `m`. -/
private theorem natDegree_ge_of_sign_crossings (q : ℝ[X]) {m : ℕ} (a b : Fin m → ℝ)
    (hab : ∀ i, a i < b i)
    (hsep : ∀ i j, i < j → b i ≤ a j)
    (hneg : ∀ i, q.eval (a i) * q.eval (b i) < 0) :
    m ≤ q.natDegree := by
  classical
  rcases m with _ | m
  · exact Nat.zero_le _
  have hq : q ≠ 0 := by
    intro h
    simpa [h] using hneg (0 : Fin (m + 1))
  have hroot (i : Fin (m + 1)) : ∃ x ∈ Ioo (a i) (b i), q.IsRoot x := by
    have hc : ∃ x ∈ Icc (a i) (b i), q.eval x = 0 := by
      rcases mul_neg_iff.mp (hneg i) with h | h
      · exact intermediate_value_Icc' (hab i).le q.continuous.continuousOn ⟨h.2.le, h.1.le⟩
      · exact intermediate_value_Icc (hab i).le q.continuous.continuousOn ⟨h.1.le, h.2.le⟩
    obtain ⟨x, ⟨hax, hxb⟩, hx⟩ := hc
    refine ⟨x, ⟨lt_of_le_of_ne hax ?_, lt_of_le_of_ne hxb ?_⟩, hx⟩
    · intro he
      have ha : q.eval (a i) = 0 := he.symm ▸ hx
      simpa [ha] using hneg i
    · intro he
      have hb : q.eval (b i) = 0 := he ▸ hx
      simpa [hb] using hneg i
  choose roots hmem heval using hroot
  let f (i : Fin (m + 1)) : q.roots.toFinset :=
    ⟨roots i, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr (heval i))⟩
  have hmono : StrictMono roots := by
    intro i j hij
    exact (hmem i).2.trans_le ((hsep i j hij).trans (hmem j).1.le)
  have hf : Function.Injective f := fun _ _ h => hmono.injective (congrArg Subtype.val h)
  calc
    m + 1 ≤ q.roots.toFinset.card := by simpa using Fintype.card_le_of_injective f hf
    _ ≤ q.roots.card := Multiset.toFinset_card_le q.roots
    _ ≤ q.natDegree := Polynomial.card_roots' q


theorem finite_alternation_obstruction : H1 := by
  classical
  intro s k g deg van a b hab sep v flips
  let W : ℝ[X] := Lagrange.nodal s id
  have expansion := modByMonic_add_div g W
  have remZero : g %ₘ W = 0 := by
    apply eq_zero_of_degree_lt_of_eval_finset_eq_zero s
    · simpa only [W, Lagrange.degree_nodal] using
        degree_modByMonic_lt g (Lagrange.nodal_monic (s := s) (v := id))
    · intro x hx
      have hz : W.eval x = 0 := Lagrange.eval_nodal_at_node (v := id) hx
      simpa [hz, van x hx] using congrArg (eval x) expansion
  rw [remZero, zero_add] at expansion
  let q := g /ₘ W
  have ident (x : ℝ) : v x = q.eval x * (W.eval x)^2 := by
    have h := congrArg (eval x) expansion
    change (W*q).eval x = g.eval x at h
    change g.eval x * (∏ y ∈ s, (x-y)) = _
    rw [← h, eval_mul]
    have hw : W.eval x = ∏ y ∈ s, (x-y) := Lagrange.eval_nodal
    rw [← hw]
    ring
  have neg (i : Fin (k+1)) : q.eval (a i) * q.eval (b i) < 0 := by
    have h := flips i
    rw [ident, ident] at h
    by_contra! nonneg
    have hm := mul_nonneg nonneg (mul_nonneg (sq_nonneg (W.eval (a i))) (sq_nonneg (W.eval (b i))))
    have h' : q.eval (a i) * q.eval (b i) * (W.eval (a i)^2 * W.eval (b i)^2) < 0 := by
      calc
        _ = q.eval (a i) * W.eval (a i)^2 * (q.eval (b i) * W.eval (b i)^2) := by ring
        _ < 0 := h
    exact (not_lt_of_ge hm) h'
  have qne : q ≠ 0 := by
    intro z
    simpa [z] using neg 0
  have eqdeg := congrArg natDegree expansion
  change (W*q).natDegree = g.natDegree at eqdeg
  rw [natDegree_mul (show W ≠ 0 from Lagrange.nodal_ne_zero) qne,
    show W.natDegree = s.card from Lagrange.natDegree_nodal] at eqdeg
  have cross := natDegree_ge_of_sign_crossings q a b hab sep neg
  omega

/-- Consequently only the analytical construction of the certificates remains. -/
theorem divergence_of_alternation_certificates : H2 → OMA.R_Erdos1152_erdos_1152_R1.H2 :=
  main finite_alternation_obstruction

end OMA.R_Erdos1152_erdos_1152_R1_H2_R2
