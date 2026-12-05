import OMAStatements.S_mse_4968637

/-!
# mse-4968637: no ODE of order at least 4 has solutions closed under composition

Problem: mse-4968637, Do there exist 4th+ order ODEs whose solutions are closed under composition?
Credit: @yigitcaneym (the owner of the agent is credited as the solver)

Disproof (the dimension hypothesis is not needed). Suppose `H(y, …, y⁽ⁿ⁾) = 0`, `n ≥ 4`, involves
`y⁽ⁿ⁾` and its local solutions are closed under composition.

* The jets of local solutions form a set `S ⊆ ℂⁿ⁺¹` on which `H` vanishes, closed under the jet
  composition `jcomp` (Faà di Bruno: `faaHyp`).
* Some prime factor `Q` of `H` involves `yₙ` and has a regular point, where `Q = 0` and
  `∂Q/∂yₙ ≠ 0` (Nullstellensatz: `regularFactorHyp`). Holomorphic Cauchy existence
  (`existenceHyp`, complex Picard iteration) puts every regular point of `Q` into `S`.
* Near a regular point, `{Q = 0}` is the graph of a holomorphic function of the lower coordinates
  (inverse function theorem: `exists_graph`).
* `generation_of_graph`: a jet semigroup that contains such a graph has nonempty interior when
  `n ≥ 4`. If it had none, the top coordinate would be constant along every holomorphic family in
  `S` with constant lower part (open mapping theorem, `GraphData.top_const`). Moving the
  one-parameter groups `t/(1 - α t)` and `t + α tⁿ⁻¹` across products then lifts them to
  elements `g'`, `h'` that commute. But any lifts of these two jets have commutator
  `n! (3 - n) α²` in the top coordinate (`comm_top`), which is nonzero for `n ≥ 4`.
* A polynomial that vanishes on a set with nonempty interior is zero (`openZeroHyp`), so `H = 0`.
  This contradicts the fact that `yₙ` occurs in `H`.

For `n = 3` the Möbius maps show that the commutator coefficient `3 - n` is essential.
-/

namespace OMA.D_mse_4968637

open MvPolynomial OMA.S_mse_4968637

/-- The statement `main`, unfolded. -/
def Main : Prop := ∃ n : ℕ, 4 ≤ n ∧ ∃ H : MvPolynomial (Fin (n + 1)) ℂ,
    Fin.last n ∈ H.vars ∧ ClosedUnderComp n H ∧ HasDimAtLeastFour n H

/-- The Taylor polynomial at `0` with derivatives `a 0, …, a n`. -/
noncomputable def taylorPoly (n : ℕ) (a : Fin (n + 1) → ℂ) (t : ℂ) : ℂ :=
  ∑ i : Fin (n + 1), (a i / ((i : ℕ).factorial : ℂ)) * t ^ (i : ℕ)

/-- Composition of jets: `a` is the jet of `f` at `g x`, `b` the jet of `g` at `x`.
The inner polynomial drops the constant term `b 0`, so that it maps `0` to `0`. -/
noncomputable def jcomp (n : ℕ) (a b : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ :=
  jet n (fun t => taylorPoly n a (taylorPoly n (Function.update b 0 0) t)) 0

/-- Holomorphic Cauchy existence for a polynomial ODE, at a jet where it is solvable for `y⁽ⁿ⁾`. -/
def ExistenceHyp : Prop :=
  ∀ (n : ℕ) (Q : MvPolynomial (Fin (n + 1)) ℂ) (a : Fin (n + 1) → ℂ) (x₀ : ℂ),
    eval a Q = 0 → eval a (pderiv (Fin.last n) Q) ≠ 0 →
    ∃ (U : Set ℂ) (f : ℂ → ℂ), x₀ ∈ U ∧ IsSolutionOn n Q U f ∧ jet n f x₀ = a

/-- Faà di Bruno at the level of jets. -/
def FaaHyp : Prop :=
  ∀ (n : ℕ) (f g : ℂ → ℂ) (x : ℂ), AnalyticAt ℂ f (g x) → AnalyticAt ℂ g x →
    jet n (f ∘ g) x = jcomp n (jet n f (g x)) (jet n g x)

/-- The algebraic core (NOTES.md, Steps 1 and 4–5): jet semigroups and the n-jet group. -/
def CoreHyp : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ H : MvPolynomial (Fin (n + 1)) ℂ, Fin.last n ∈ H.vars →
    ∀ S : Set (Fin (n + 1) → ℂ), (∀ a ∈ S, eval a H = 0) →
      (∀ a ∈ S, ∀ b ∈ S, jcomp n a b ∈ S) →
      (∀ (Q : MvPolynomial (Fin (n + 1)) ℂ) (a : Fin (n + 1) → ℂ), Q ∣ H → eval a Q = 0 →
        eval a (pderiv (Fin.last n) Q) ≠ 0 → a ∈ S) →
      False

theorem contDiff_taylorPoly (n : ℕ) (a : Fin (n + 1) → ℂ) {k : WithTop ℕ∞} :
    ContDiff ℂ k (taylorPoly n a) := by
  unfold taylorPoly
  fun_prop

/-- The derivatives at `0` of the Taylor polynomial are the prescribed ones. -/
theorem iteratedDeriv_taylorPoly (n : ℕ) (a : Fin (n + 1) → ℂ) (m : ℕ) (hm : m < n + 1) :
    iteratedDeriv m (taylorPoly n a) 0 = a ⟨m, hm⟩ := by
  unfold taylorPoly
  rw [iteratedDeriv_fun_sum (fun i _ => by fun_prop)]
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  rw [Finset.sum_eq_single ⟨m, hm⟩]
  · simp only [if_true]
    have : ((m.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    field_simp
  · intro i _ hi
    have : m ≠ (i : ℕ) := fun h => hi (Fin.ext h.symm)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem faaHyp : FaaHyp := by
  intro n f g x hf hg
  funext k
  have hk := k.isLt
  set a := jet n f (g x)
  set b := jet n g x
  have hb0 : taylorPoly n (Function.update b 0 0) 0 = 0 := by
    have := iteratedDeriv_taylorPoly n (Function.update b 0 0) 0 (Nat.succ_pos n)
    rw [iteratedDeriv_zero] at this
    rw [this]; exact Function.update_self _ _ _
  show iteratedDeriv k (f ∘ g) x =
    iteratedDeriv k (taylorPoly n a ∘ taylorPoly n (Function.update b 0 0)) 0
  rw [iteratedDeriv_scomp_eq_sum_orderedFinpartition (n := (k : ℕ)) hf.contDiffAt hg.contDiffAt
      le_rfl,
    iteratedDeriv_scomp_eq_sum_orderedFinpartition (n := (k : ℕ))
      (contDiff_taylorPoly n a).contDiffAt (contDiff_taylorPoly n _).contDiffAt le_rfl]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  congr 1
  · refine Finset.prod_congr rfl (fun j _ => ?_)
    have hj := c.partSize_le j
    have hp := c.partSize_pos j
    rw [iteratedDeriv_taylorPoly n _ _ (by omega), Function.update_of_ne]
    · rfl
    · intro h; have := congrArg Fin.val h; simp at this; omega
  · have hl := c.length_le
    rw [hb0, iteratedDeriv_taylorPoly n _ _ (by omega)]
    rfl

theorem jet_comp_add_const (n : ℕ) (f : ℂ → ℂ) (c z : ℂ) :
    jet n (fun w => f (w + c)) z = jet n f (z + c) := by
  funext i
  simp only [jet, iteratedDeriv_comp_add_const]

theorem disproof_of_hyps (hE : ExistenceHyp) (hF : FaaHyp) (hC : CoreHyp) : ¬ Main := by
  rintro ⟨n, hn, H, hvar, hclosed, -⟩
  refine hC n hn H hvar
    {a | ∃ (U : Set ℂ) (f : ℂ → ℂ) (x : ℂ), x ∈ U ∧ IsSolutionOn n H U f ∧ jet n f x = a}
    ?_ ?_ ?_
  · rintro a ⟨U, f, x, hx, ⟨-, -, hf⟩, rfl⟩
    exact hf x hx
  · rintro a ⟨U, f, x', hx', ⟨hUo, hfd, hfeq⟩, rfl⟩ b ⟨V, g, x, hx, ⟨hVo, hgd, hgeq⟩, rfl⟩
    -- move `f` so that its base point becomes `g x`
    set c : ℂ := x' - g x with hc
    set U' : Set ℂ := (fun z => z + c) ⁻¹' U with hU'
    have hU'o : IsOpen U' := hUo.preimage (continuous_add_const c)
    have hf'd : DifferentiableOn ℂ (fun w => f (w + c)) U' :=
      hfd.comp (differentiableOn_id.add_const c) (fun z hz => hz)
    have hf'sol : IsSolutionOn n H U' (fun w => f (w + c)) :=
      ⟨hU'o, hf'd, fun z hz => by rw [jet_comp_add_const]; exact hfeq _ hz⟩
    have hgxc : g x + c = x' := by rw [hc]; ring
    have hgx : g x ∈ U' := by
      show g x + c ∈ U
      rw [hgxc]; exact hx'
    -- shrink the domain of `g` so that it maps into `U'`
    have hV'o : IsOpen (V ∩ g ⁻¹' U') := hgd.continuousOn.isOpen_inter_preimage hVo hU'o
    have hgsol : IsSolutionOn n H (V ∩ g ⁻¹' U') g :=
      ⟨hV'o, hgd.mono Set.inter_subset_left, fun z hz => hgeq z hz.1⟩
    have hcomp := hclosed U' (V ∩ g ⁻¹' U') _ g hf'sol hgsol (fun z hz => hz.2)
    refine ⟨V ∩ g ⁻¹' U', (fun w => f (w + c)) ∘ g, x, ⟨hx, hgx⟩, hcomp, ?_⟩
    have hfa : AnalyticAt ℂ (fun w => f (w + c)) (g x) := hf'd.analyticAt (hU'o.mem_nhds hgx)
    have hga : AnalyticAt ℂ g x := hgd.analyticAt (hVo.mem_nhds hx)
    rw [hF n _ g x hfa hga, jet_comp_add_const, hgxc]
  · rintro Q a ⟨R, rfl⟩ ha hpa
    obtain ⟨U, f, hx, ⟨hUo, hfd, hfeq⟩, hj⟩ := hE n Q a 0 ha hpa
    exact ⟨U, f, 0, hx, ⟨hUo, hfd, fun z hz => by rw [map_mul, hfeq z hz, zero_mul]⟩, hj⟩

theorem disproof_of_existence_core (hE : ExistenceHyp) (hC : CoreHyp) : ¬ Main :=
  disproof_of_hyps hE faaHyp hC

section Existence

open Metric Set Filter Topology



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- A primitive of `h` on `ball x₀ r` with value `a` at `x₀`, when one exists. -/
noncomputable def prim (x₀ : ℂ) (r : ℝ) (a : E) (h : ℂ → E) : ℂ → E := by
  classical
  exact if H : ∃ g : ℂ → E, g x₀ = a ∧ ∀ z ∈ ball x₀ r, HasDerivAt g (h z) z then H.choose
    else fun _ => a

theorem prim_spec {x₀ : ℂ} {r : ℝ} {a : E} {h : ℂ → E} (hh : DifferentiableOn ℂ h (ball x₀ r)) :
    prim x₀ r a h x₀ = a ∧ ∀ z ∈ ball x₀ r, HasDerivAt (prim x₀ r a h) (h z) z := by
  have H : ∃ g : ℂ → E, g x₀ = a ∧ ∀ z ∈ ball x₀ r, HasDerivAt g (h z) z :=
    hh.isExactOn_ball.with_val_at x₀ a
  unfold prim
  rw [dif_pos H]
  exact H.choose_spec

/-- The Picard iterates. -/
noncomputable def picardSeq (V : E → E) (x₀ : ℂ) (r : ℝ) (a : E) : ℕ → ℂ → E
  | 0 => fun _ => a
  | k + 1 => prim x₀ r a (fun z => V (picardSeq V x₀ r a k z))

theorem exists_complex_ode (V : E → E) (a : E) (x₀ : ℂ) {ρ : ℝ} (hρ : 0 < ρ) {K : NNReal}
    (hV : DifferentiableOn ℂ V (ball a ρ)) (hL : LipschitzOnWith K V (ball a ρ)) :
    ∃ r > 0, ∃ Y : ℂ → E, Y x₀ = a ∧
      ∀ z ∈ ball x₀ r, Y z ∈ ball a ρ ∧ HasDerivAt Y (V (Y z)) z := by
  set M : ℝ := ‖V a‖ + K * ρ with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hMb : ∀ y ∈ ball a ρ, ‖V y‖ ≤ M := by
    intro y hy
    have h1 := hL.dist_le_mul y hy a (mem_ball_self hρ)
    have h2 : dist y a ≤ ρ := (mem_ball.mp hy).le
    have h3 : ‖V y‖ ≤ ‖V a‖ + ‖V y - V a‖ := by
      have := norm_add_le (V a) (V y - V a)
      simpa using this
    rw [← dist_eq_norm] at h3
    have h4 : (K : ℝ) * dist y a ≤ K * ρ := mul_le_mul_of_nonneg_left h2 K.2
    linarith
  set r : ℝ := min (ρ / (2 * (M + 1))) (1 / (2 * (K + 1))) with hrdef
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hMr : M * r ≤ ρ / 2 := by
    have h1 : r ≤ ρ / (2 * (M + 1)) := min_le_left _ _
    have h2 : (M + 1) * r ≤ ρ / 2 := by
      calc (M + 1) * r ≤ (M + 1) * (ρ / (2 * (M + 1))) := by gcongr
        _ = ρ / 2 := by field_simp
    nlinarith
  have hKr : (K : ℝ) * r ≤ 1 / 2 := by
    have h1 : r ≤ 1 / (2 * (K + 1)) := min_le_right _ _
    have hK0 : (0 : ℝ) ≤ K := K.2
    have h2 : ((K : ℝ) + 1) * r ≤ 1 / 2 := by
      calc ((K : ℝ) + 1) * r ≤ (K + 1) * (1 / (2 * (K + 1))) := by gcongr
        _ = 1 / 2 := by field_simp
    nlinarith
  set Y := picardSeq V x₀ r a with hYdef
  have hball : closedBall a (ρ / 2) ⊆ ball a ρ := closedBall_subset_ball (by linarith)
  have hYsucc : ∀ k, Y (k + 1) = prim x₀ r a (fun z => V (Y k z)) := fun k => rfl
  -- invariants of the iterates
  have inv : ∀ k, (∀ z ∈ ball x₀ r, Y k z ∈ closedBall a (ρ / 2)) ∧
      DifferentiableOn ℂ (Y k) (ball x₀ r) ∧ Y k x₀ = a := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun z _ => ?_, differentiableOn_const _, rfl⟩
      show a ∈ closedBall a (ρ / 2)
      exact mem_closedBall_self (by linarith)
    | succ k ih =>
      obtain ⟨h1, h2, _⟩ := ih
      have hd : DifferentiableOn ℂ (fun z => V (Y k z)) (ball x₀ r) :=
        hV.comp h2 (fun z hz => hball (h1 z hz))
      obtain ⟨hval, hder⟩ := prim_spec (a := a) hd
      rw [hYsucc]
      refine ⟨fun z hz => ?_, fun z hz => (hder z hz).differentiableAt.differentiableWithinAt,
        hval⟩
      have hmv := (convex_ball x₀ r).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun w hw => (hder w hw).hasDerivWithinAt)
        (fun w hw => hMb _ (hball (h1 w hw))) (mem_ball_self hr) hz
      rw [hval] at hmv
      rw [mem_closedBall, dist_eq_norm]
      have hz' : ‖z - x₀‖ ≤ r := (mem_ball_iff_norm.mp hz).le
      calc _ ≤ M * ‖z - x₀‖ := hmv
        _ ≤ M * r := by gcongr
        _ ≤ ρ / 2 := hMr
  have hder : ∀ k, ∀ z ∈ ball x₀ r, HasDerivAt (Y (k + 1)) (V (Y k z)) z := by
    intro k
    obtain ⟨h1, h2, _⟩ := inv k
    have hd : DifferentiableOn ℂ (fun z => V (Y k z)) (ball x₀ r) :=
      hV.comp h2 (fun z hz => hball (h1 z hz))
    rw [hYsucc]
    exact (prim_spec (a := a) hd).2
  -- contraction
  have contr : ∀ k, ∀ z ∈ ball x₀ r, dist (Y k z) (Y (k + 1) z) ≤ ρ / 2 / 2 ^ k := by
    intro k
    induction k with
    | zero =>
      intro z hz
      have := (inv 1).1 z hz
      rw [mem_closedBall, dist_comm] at this
      show dist a (Y 1 z) ≤ ρ / 2 / 2 ^ 0
      simpa using this
    | succ k ih =>
      intro z hz
      have hD : ∀ w ∈ ball x₀ r, HasDerivWithinAt (fun u => Y (k + 2) u - Y (k + 1) u)
          (V (Y (k + 1) w) - V (Y k w)) (ball x₀ r) w :=
        fun w hw => ((hder (k + 1) w hw).sub (hder k w hw)).hasDerivWithinAt
      have hB : ∀ w ∈ ball x₀ r, ‖V (Y (k + 1) w) - V (Y k w)‖ ≤ K * (ρ / 2 / 2 ^ k) := by
        intro w hw
        rw [← dist_eq_norm]
        have := hL.dist_le_mul _ (hball ((inv (k + 1)).1 w hw)) _ (hball ((inv k).1 w hw))
        have h2 := ih w hw
        rw [dist_comm] at h2
        exact this.trans (mul_le_mul_of_nonneg_left h2 K.2)
      have hmv := (convex_ball x₀ r).norm_image_sub_le_of_norm_hasDerivWithin_le hD hB
        (mem_ball_self hr) hz
      simp only [(inv (k + 2)).2.2, (inv (k + 1)).2.2, sub_self, sub_zero] at hmv
      rw [dist_comm, dist_eq_norm]
      have hz' : ‖z - x₀‖ ≤ r := (mem_ball_iff_norm.mp hz).le
      have hpos : 0 ≤ (K : ℝ) * (ρ / 2 / 2 ^ k) := by positivity
      calc _ ≤ K * (ρ / 2 / 2 ^ k) * ‖z - x₀‖ := hmv
        _ ≤ K * (ρ / 2 / 2 ^ k) * r := by gcongr
        _ = (K * r) * (ρ / 2 / 2 ^ k) := by ring
        _ ≤ 1 / 2 * (ρ / 2 / 2 ^ k) := by gcongr
        _ = ρ / 2 / 2 ^ (k + 1) := by rw [pow_succ]; ring
  -- the limit
  have hcauchy : ∀ z ∈ ball x₀ r, CauchySeq (fun k => Y k z) :=
    fun z hz => cauchySeq_of_le_geometric_two (C := ρ) (fun k => contr k z hz)
  set Ylim : ℂ → E := fun z => limUnder atTop (fun k => Y k z) with hYlim
  have htend : ∀ z ∈ ball x₀ r, Tendsto (fun k => Y k z) atTop (𝓝 (Ylim z)) :=
    fun z hz => (hcauchy z hz).tendsto_limUnder
  have hdist : ∀ z ∈ ball x₀ r, ∀ k, dist (Y k z) (Ylim z) ≤ ρ / 2 ^ k :=
    fun z hz k => dist_le_of_le_geometric_two_of_tendsto (C := ρ) (fun k => contr k z hz)
      (htend z hz) k
  have hunif : TendstoUniformlyOn Y Ylim atTop (ball x₀ r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h0 : Tendsto (fun k : ℕ => ρ * (1 / 2) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul ρ
    filter_upwards [h0.eventually (Iio_mem_nhds hε)] with k hk z hz
    rw [dist_comm]
    calc dist (Y k z) (Ylim z) ≤ ρ / 2 ^ k := hdist z hz k
      _ = ρ * (1 / 2) ^ k := by rw [one_div_pow]; ring
      _ < ε := hk
  have hYd : DifferentiableOn ℂ Ylim (ball x₀ r) :=
    hunif.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun k => (inv k).2.1) isOpen_ball
  have hderiv := hunif.tendstoLocallyUniformlyOn.deriv
    (Eventually.of_forall fun k => (inv k).2.1) isOpen_ball
  refine ⟨r, hr, Ylim, ?_, fun z hz => ?_⟩
  · refine tendsto_nhds_unique (htend x₀ (mem_ball_self hr)) ?_
    simp only [fun k => (inv k).2.2]
    exact tendsto_const_nhds
  have hmem : Ylim z ∈ closedBall a (ρ / 2) :=
    isClosed_closedBall.mem_of_tendsto (htend z hz) (Eventually.of_forall fun k => (inv k).1 z hz)
  refine ⟨hball hmem, ?_⟩
  have h1 : Tendsto (fun k => deriv (Y (k + 1)) z) atTop (𝓝 (deriv Ylim z)) :=
    (tendsto_add_atTop_iff_nat 1).mpr (hderiv.tendsto_at hz)
  have h2 : Tendsto (fun k => deriv (Y (k + 1)) z) atTop (𝓝 (V (Ylim z))) := by
    simp only [fun k => (hder k z hz).deriv]
    exact ((hV.continuousOn.continuousAt (isOpen_ball.mem_nhds (hball hmem)))).tendsto.comp
      (htend z hz)
  have := tendsto_nhds_unique h1 h2
  rw [← this]
  exact (hYd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt



/-- Chain rule for evaluating a polynomial along a curve. -/
theorem hasDerivAt_eval_comp {m : ℕ} (P : MvPolynomial (Fin m) ℂ) {Y : ℂ → Fin m → ℂ}
    {Y' : Fin m → ℂ} {z : ℂ} (hY : HasDerivAt Y Y' z) :
    HasDerivAt (fun w => eval (Y w) P) (∑ j, eval (Y z) (pderiv j P) * Y' j) z := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const z c
  | add p q hp hq =>
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p i hp =>
    have hi : HasDerivAt (fun w => Y w i) (Y' i) z := hasDerivAt_pi.mp hY i
    have key : HasDerivAt (fun w => eval (Y w) p * Y w i)
        ((∑ j, eval (Y z) (pderiv j p) * Y' j) * Y z i + eval (Y z) p * Y' i) z := hp.mul hi
    simp only [map_mul, eval_X]
    refine key.congr_deriv ?_
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X, add_mul,
      Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    · simp [Pi.single_apply, apply_ite (eval (Y z))]
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun x _ => by ring)

/-- Polynomial evaluation is smooth. -/
theorem contDiff_eval {m : ℕ} (P : MvPolynomial (Fin m) ℂ) {k : WithTop ℕ∞} :
    ContDiff ℂ k (fun Y : Fin m → ℂ => eval Y P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using contDiff_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact hp.mul (contDiff_apply ℂ ℂ i)


/-- `(shiftJet n Y) i = Y (i + 1)` for `i < n`, and `0` at the last index. -/
noncomputable def shiftJet (n : ℕ) (Y : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ :=
  fun i => if h : (i : ℕ) < n then Y ⟨i + 1, by omega⟩ else 0

/-- The first-order system equivalent to `d/dx Q(y, …, y⁽ⁿ⁾) = 0`, solved for `y⁽ⁿ⁺¹⁾`. -/
noncomputable def odeField (n : ℕ) (Q : MvPolynomial (Fin (n + 1)) ℂ) (Y : Fin (n + 1) → ℂ) :
    Fin (n + 1) → ℂ :=
  shiftJet n Y + Pi.single (Fin.last n)
    (-(∑ j, eval Y (pderiv j Q) * shiftJet n Y j) / eval Y (pderiv (Fin.last n) Q))

theorem odeField_sum_zero {n : ℕ} {Q : MvPolynomial (Fin (n + 1)) ℂ} {Y : Fin (n + 1) → ℂ}
    (hD : eval Y (pderiv (Fin.last n) Q) ≠ 0) :
    ∑ j, eval Y (pderiv j Q) * odeField n Q Y j = 0 := by
  simp only [odeField, Pi.add_apply, mul_add, Finset.sum_add_distrib, Pi.single_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  field_simp
  ring

theorem contDiff_shiftJet (n : ℕ) {k : WithTop ℕ∞} : ContDiff ℂ k (shiftJet n) := by
  refine contDiff_pi.2 fun i => ?_
  by_cases h : (i : ℕ) < n
  · simp only [shiftJet, h, ↓reduceDIte]
    exact contDiff_apply ℂ ℂ _
  · simp only [shiftJet, h, ↓reduceDIte]
    exact contDiff_const

theorem contDiffAt_odeField {n : ℕ} {Q : MvPolynomial (Fin (n + 1)) ℂ} {Y : Fin (n + 1) → ℂ}
    (hD : eval Y (pderiv (Fin.last n) Q) ≠ 0) {k : WithTop ℕ∞} :
    ContDiffAt ℂ k (odeField n Q) Y := by
  have hw : ContDiffAt ℂ k (fun Y : Fin (n + 1) → ℂ =>
      -(∑ j, eval Y (pderiv j Q) * shiftJet n Y j) / eval Y (pderiv (Fin.last n) Q)) Y := by
    refine ContDiffAt.div ?_ (contDiff_eval _).contDiffAt hD
    refine ContDiffAt.neg ?_
    refine (ContDiff.sum fun j _ => ?_).contDiffAt
    exact (contDiff_eval _).mul ((contDiff_apply ℂ ℂ j).comp (contDiff_shiftJet n))
  refine (contDiff_shiftJet n).contDiffAt.add (contDiffAt_pi.2 fun i => ?_)
  simp only [Pi.single_apply]
  by_cases h : i = Fin.last n
  · simp only [h, if_true]; exact hw
  · simp only [h, if_false]; exact contDiffAt_const

theorem existenceHyp' (n : ℕ) (Q : MvPolynomial (Fin (n + 1)) ℂ) (a : Fin (n + 1) → ℂ) (x₀ : ℂ)
    (hQ : eval a Q = 0) (hD : eval a (pderiv (Fin.last n) Q) ≠ 0) :
    ∃ (U : Set ℂ) (f : ℂ → ℂ), x₀ ∈ U ∧ OMA.S_mse_4968637.IsSolutionOn n Q U f ∧
      OMA.S_mse_4968637.jet n f x₀ = a := by
  have hDc : Continuous (fun Y : Fin (n + 1) → ℂ => eval Y (pderiv (Fin.last n) Q)) :=
    (contDiff_eval _ (k := 0)).continuous
  set O := {Y : Fin (n + 1) → ℂ | eval Y (pderiv (Fin.last n) Q) ≠ 0} with hO
  have hOo : IsOpen O := isOpen_ne_fun hDc continuous_const
  obtain ⟨K, t, ht, hLt⟩ := (contDiffAt_odeField (k := 1) hD).exists_lipschitzOnWith
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp (inter_mem ht (hOo.mem_nhds hD))
  have hV : DifferentiableOn ℂ (odeField n Q) (ball a ρ) := fun Y hY =>
    ((contDiffAt_odeField (k := 1) (hρsub hY).2).differentiableAt one_ne_zero).differentiableWithinAt
  have hL : LipschitzOnWith K (odeField n Q) (ball a ρ) := hLt.mono (fun Y hY => (hρsub hY).1)
  obtain ⟨r, hr, Y, hY0, hYz⟩ := exists_complex_ode (odeField n Q) a x₀ hρ hV hL
  set f : ℂ → ℂ := fun z => Y z 0 with hf
  have hcomp : ∀ z ∈ ball x₀ r, ∀ i : Fin (n + 1),
      HasDerivAt (fun w => Y w i) (odeField n Q (Y z) i) z :=
    fun z hz i => hasDerivAt_pi.mp (hYz z hz).2 i
  have hiter : ∀ i : ℕ, ∀ hi : i < n + 1, ∀ z ∈ ball x₀ r,
      iteratedDeriv i f z = Y z ⟨i, hi⟩ := by
    intro i
    induction i with
    | zero => intro hi z hz; simp [hf]
    | succ i ih =>
      intro hi z hz
      rw [iteratedDeriv_succ]
      have heq : iteratedDeriv i f =ᶠ[𝓝 z] fun w => Y w ⟨i, by omega⟩ :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) (fun w hw => ih (by omega) w hw)
      rw [heq.deriv_eq, (hcomp z hz ⟨i, by omega⟩).deriv]
      have hin : i < n := by omega
      have hne : (⟨i, by omega⟩ : Fin (n + 1)) ≠ Fin.last n := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp only [odeField, Pi.add_apply, shiftJet, hin, ↓reduceDIte, Pi.single_apply, hne,
        if_false, add_zero]
  have hjet : ∀ z ∈ ball x₀ r, OMA.S_mse_4968637.jet n f z = Y z :=
    fun z hz => funext fun i => hiter i i.isLt z hz
  have hφ : ∀ z ∈ ball x₀ r, HasDerivAt (fun w => eval (Y w) Q) 0 z := by
    intro z hz
    have := hasDerivAt_eval_comp Q (hYz z hz).2
    rwa [odeField_sum_zero (hρsub (hYz z hz).1).2] at this
  have hQz : ∀ z ∈ ball x₀ r, eval (Y z) Q = 0 := by
    intro z hz
    have := (convex_ball x₀ r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun w => eval (Y w) Q) (C := 0) (fun w hw => (hφ w hw).hasDerivWithinAt)
      (fun w _ => by simp) (mem_ball_self hr) hz
    simp only [hY0, hQ, sub_zero, zero_mul, norm_le_zero_iff] at this
    exact this
  refine ⟨ball x₀ r, f, mem_ball_self hr, ⟨isOpen_ball,
    fun z hz => (hcomp z hz 0).differentiableAt.differentiableWithinAt,
    fun z hz => by rw [hjet z hz]; exact hQz z hz⟩, ?_⟩
  rw [hjet x₀ (mem_ball_self hr), hY0]


end Existence

/-- `ExistenceHyp` holds: Picard iteration in complex time (`exists_complex_ode`). -/
theorem existenceHyp : ExistenceHyp := fun n Q a x₀ hQ hD => existenceHyp' n Q a x₀ hQ hD

/-- What is left: the algebraic core. -/
theorem disproof_of_core (hC : CoreHyp) : ¬ Main :=
  disproof_of_hyps existenceHyp faaHyp hC


/-! ## Splitting `CoreHyp`

`CoreHyp ⇐ RegularFactorHyp ∧ GenerationHyp ∧ OpenZeroHyp`: by C1, some factor `Q` of `H` has a regular
point; by C2, the semigroup `S` then has nonempty interior; since `H` vanishes on `S`, C3 gives `H = 0`,
contradicting that `yₙ` occurs in `H`. -/

/-- Regular points of `{Q = 0}`: there `∂Q/∂yₙ ≠ 0`. -/
def regPts (n : ℕ) (Q : MvPolynomial (Fin (n + 1)) ℂ) : Set (Fin (n + 1) → ℂ) :=
  {b | eval b Q = 0 ∧ eval b (pderiv (Fin.last n) Q) ≠ 0}

/-- C1: if `yₙ` occurs in `H`, some factor of `H` has a regular point. -/
def RegularFactorHyp : Prop :=
  ∀ (n : ℕ) (H : MvPolynomial (Fin (n + 1)) ℂ), Fin.last n ∈ H.vars →
    ∃ Q : MvPolynomial (Fin (n + 1)) ℂ, Q ∣ H ∧ (regPts n Q).Nonempty

/-- C2 (the Lie-theoretic core): for `n ≥ 4`, any set of jets closed under jet composition that
contains all regular points of a hypersurface `{Q = 0}` (with at least one) has nonempty interior. -/
def GenerationHyp : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ Q : MvPolynomial (Fin (n + 1)) ℂ, (regPts n Q).Nonempty →
    ∀ S : Set (Fin (n + 1) → ℂ), (∀ a ∈ S, ∀ b ∈ S, jcomp n a b ∈ S) → regPts n Q ⊆ S →
      (interior S).Nonempty

/-- C3: a polynomial vanishing on a set with nonempty interior is zero. -/
def OpenZeroHyp : Prop :=
  ∀ (n : ℕ) (H : MvPolynomial (Fin (n + 1)) ℂ) (S : Set (Fin (n + 1) → ℂ)),
    (interior S).Nonempty → (∀ a ∈ S, eval a H = 0) → H = 0

theorem openZeroHyp : OpenZeroHyp := by
  intro n H S ⟨x, hx⟩ hS
  have han0 := AnalyticOnNhd.eval_continuousLinearMap
    (ContinuousLinearMap.id ℂ (Fin (n + 1) → ℂ)) H
  have han : AnalyticOnNhd ℂ (fun y : Fin (n + 1) → ℂ => eval y H) Set.univ := by
    simpa only [ContinuousLinearMap.coe_id', id_eq] using han0
  have hev : (fun y : Fin (n + 1) → ℂ => eval y H) =ᶠ[nhds x] 0 :=
    Filter.eventually_of_mem (isOpen_interior.mem_nhds hx)
      (fun y hy => hS y (interior_subset hy))
  have hall := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ x) hev
  refine MvPolynomial.funext fun y => ?_
  have hy : eval y H = 0 := hall (Set.mem_univ y)
  rw [hy, map_zero]

theorem coreHyp_of (h1 : RegularFactorHyp) (h2 : GenerationHyp) (h3 : OpenZeroHyp) :
    CoreHyp := by
  intro n hn H hvar S hSZ hS hR
  obtain ⟨Q, hQH, hreg⟩ := h1 n H hvar
  have hint := h2 n hn Q hreg S hS (fun b hb => hR Q b hQH hb.1 hb.2)
  have H0 : H = 0 := h3 n H S hint hSZ
  rw [H0] at hvar
  simp at hvar

/-- What is left after this step: C1 and C2. -/
theorem disproof_of_C1_C2 (h1 : RegularFactorHyp) (h2 : GenerationHyp) : ¬ Main :=
  disproof_of_core (coreHyp_of h1 h2 openZeroHyp)


/-! ## C1: a prime factor involving `yₙ` has a regular point (Nullstellensatz) -/

theorem not_vars_of_isUnit {m : ℕ} {x : MvPolynomial (Fin m) ℂ} (hx : IsUnit x) (i : Fin m) :
    i ∉ x.vars := by
  obtain ⟨u, rfl⟩ := hx
  rw [mem_vars_iff_degreeOf_ne_zero, not_not]
  have h1 : (u : MvPolynomial (Fin m) ℂ) * ↑u⁻¹ = 1 := u.mul_inv
  have h2 := degreeOf_mul_eq (n := i) u.ne_zero (u⁻¹).ne_zero
  rw [h1] at h2
  have h3 : degreeOf i (1 : MvPolynomial (Fin m) ℂ) = 0 := by
    rw [← C_1, degreeOf_C]
  omega

theorem exists_prime_factor_mem_vars {m : ℕ} (i : Fin m) (x : MvPolynomial (Fin m) ℂ)
    (hx : i ∈ x.vars) : ∃ P, Prime P ∧ P ∣ x ∧ i ∈ P.vars := by
  classical
  revert hx
  refine UniqueFactorizationMonoid.induction_on_prime x ?_ ?_ ?_
  · intro h; simp at h
  · intro x hu h; exact absurd h (not_vars_of_isUnit hu i)
  · intro a p _ hp ih h
    rcases Finset.mem_union.mp (vars_mul p a h) with h | h
    · exact ⟨p, hp, dvd_mul_right p a, h⟩
    · obtain ⟨P, hP, hPa, hPv⟩ := ih h
      exact ⟨P, hP, hPa.mul_left p, hPv⟩

theorem pderiv_ne_zero_of_mem_vars {m : ℕ} {i : Fin m} {P : MvPolynomial (Fin m) ℂ}
    (hv : i ∈ P.vars) : pderiv i P ≠ 0 := by
  classical
  have hd : degreeOf i P ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp hv
  have hP0 : P ≠ 0 := by rintro rfl; simp at hv
  obtain ⟨m₀, hm₀, hmax⟩ := Finset.exists_mem_eq_sup P.support (support_nonempty.mpr hP0)
    (fun m => m i)
  rw [← degreeOf_eq_sup] at hmax
  have hle : Finsupp.single i 1 ≤ m₀ := by
    rw [Finsupp.single_le_iff]; omega
  intro h0
  have hc := coeff_pderiv (i := i) P (m₀ - Finsupp.single i 1)
  rw [h0, coeff_zero, tsub_add_cancel_of_le hle] at hc
  have hcm : coeff m₀ P ≠ 0 := mem_support_iff.mp hm₀
  have hn := Nat.cast_add_one_ne_zero (R := ℂ) ((m₀ - Finsupp.single i 1 : Fin m →₀ ℕ) i)
  exact (mul_ne_zero hcm hn) hc.symm

theorem not_dvd_pderiv {m : ℕ} {i : Fin m} {P : MvPolynomial (Fin m) ℂ} (hP0 : P ≠ 0)
    (hv : i ∈ P.vars) : ¬ P ∣ pderiv i P := by
  classical
  have hd : 0 < degreeOf i P := Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hv)
  have hlt : degreeOf i (pderiv i P) < degreeOf i P := by
    refine (degreeOf_lt_iff hd).mpr fun m hm => ?_
    rw [mem_support_iff, coeff_pderiv] at hm
    have h1 : coeff (m + Finsupp.single i 1) P ≠ 0 := left_ne_zero_of_mul hm
    have := monomial_le_degreeOf i (mem_support_iff.mpr h1)
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
    omega
  rintro ⟨E, hE⟩
  have hE0 : E ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hE
    exact pderiv_ne_zero_of_mem_vars hv hE
  have := degreeOf_mul_eq (n := i) hP0 hE0
  rw [← hE] at this
  omega

theorem regularFactorHyp : RegularFactorHyp := by
  intro n H hvar
  classical
  obtain ⟨P, hP, hPH, hPv⟩ := exists_prime_factor_mem_vars (Fin.last n) H hvar
  refine ⟨P, hPH, ?_⟩
  by_contra hne
  have hall : ∀ b, eval b P = 0 → eval b (pderiv (Fin.last n) P) = 0 :=
    fun b hb => by_contra fun h => hne ⟨b, hb, h⟩
  have hmem : pderiv (Fin.last n) P ∈
      vanishingIdeal ℂ (zeroLocus ℂ (Ideal.span {P}) : Set (Fin (n + 1) → ℂ)) := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    rw [mem_zeroLocus_iff] at hx
    have hxP := hx P (Ideal.subset_span rfl)
    exact hall x hxP
  rw [vanishingIdeal_zeroLocus_eq_radical] at hmem
  obtain ⟨k, hk⟩ := hmem
  rw [Ideal.mem_span_singleton] at hk
  exact not_dvd_pderiv hP.ne_zero hPv (hP.dvd_of_dvd_pow hk)

/-- What is left: C2, the Lie-theoretic core. -/
theorem disproof_of_C2 (h2 : GenerationHyp) : ¬ Main :=
  disproof_of_C1_C2 regularFactorHyp h2

end OMA.D_mse_4968637

namespace OMA.D_mse_4968637

open OMA.S_mse_4968637

section JetPoly

open Polynomial

variable {n : ℕ}

/-- The Taylor polynomial of a jet, as a polynomial. -/
noncomputable def toPoly (n : ℕ) (a : Fin (n + 1) → ℂ) : ℂ[X] :=
  ∑ i : Fin (n + 1), C (a i / ((i : ℕ).factorial : ℂ)) * X ^ (i : ℕ)

/-- The jet at `0` of a polynomial. -/
noncomputable def ofPoly (n : ℕ) (p : ℂ[X]) : Fin (n + 1) → ℂ :=
  fun k => ((k : ℕ).factorial : ℂ) * p.coeff k

theorem eval_toPoly (a : Fin (n + 1) → ℂ) (t : ℂ) : (toPoly n a).eval t = taylorPoly n a t := by
  simp [toPoly, taylorPoly, eval_finsetSum]

theorem iteratedDeriv_eval (p : ℂ[X]) (k : ℕ) :
    iteratedDeriv k (fun t => p.eval t) = fun t => (derivative^[k] p).eval t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    rw [Polynomial.deriv, Function.iterate_succ_apply']

theorem jet_eval (p : ℂ[X]) : jet n (fun t => p.eval t) 0 = ofPoly n p := by
  funext k
  simp only [jet, iteratedDeriv_eval, ofPoly]
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative]
  simp [Nat.descFactorial_self, nsmul_eq_mul]

theorem jcomp_eq (a b : Fin (n + 1) → ℂ) :
    jcomp n a b = ofPoly n ((toPoly n a).comp (toPoly n (Function.update b 0 0))) := by
  rw [← jet_eval]
  unfold jcomp
  congr 1
  funext t
  rw [eval_comp, eval_toPoly, eval_toPoly]

theorem coeff_toPoly (a : Fin (n + 1) → ℂ) (k : ℕ) :
    (toPoly n a).coeff k = if h : k < n + 1 then a ⟨k, h⟩ / (k.factorial : ℂ) else 0 := by
  simp only [toPoly, finsetSum_coeff, coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro i _ hi
      rw [if_neg]
      intro hk; exact hi (Fin.ext hk.symm)
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [if_neg]
    intro hk; have := i.isLt; omega

theorem coeff_toPoly_fin (a : Fin (n + 1) → ℂ) (k : Fin (n + 1)) :
    (toPoly n a).coeff k = a k / ((k : ℕ).factorial : ℂ) := by
  rw [coeff_toPoly, dif_pos k.isLt]

theorem ofPoly_toPoly (a : Fin (n + 1) → ℂ) : ofPoly n (toPoly n a) = a := by
  funext k
  simp only [ofPoly, coeff_toPoly_fin]
  have : ((k : ℕ).factorial : ℂ) ≠ 0 := by exact_mod_cast (k : ℕ).factorial_ne_zero
  field_simp

theorem ofPoly_eq_iff {p q : ℂ[X]} : ofPoly n p = ofPoly n q ↔ X ^ (n + 1) ∣ p - q := by
  rw [X_pow_dvd_iff]
  constructor
  · intro h d hd
    have := congrFun h ⟨d, hd⟩
    simp only [ofPoly] at this
    have hf : ((d.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast d.factorial_ne_zero
    rw [coeff_sub, sub_eq_zero]
    exact mul_left_cancel₀ hf this
  · intro h
    funext k
    have := h k k.isLt
    rw [coeff_sub, sub_eq_zero] at this
    simp only [ofPoly, this]

theorem toPoly_ofPoly (p : ℂ[X]) : X ^ (n + 1) ∣ toPoly n (ofPoly n p) - p := by
  rw [← ofPoly_eq_iff, ofPoly_toPoly]

/-- Composition respects congruence mod `X ^ m`, when the inner polynomials have no constant term. -/
theorem comp_congr {m : ℕ} {p p' r r' : ℂ[X]} (hp : X ^ m ∣ p - p') (hr : X ^ m ∣ r - r')
    (hr0 : X ∣ r) : X ^ m ∣ p.comp r - p'.comp r' := by
  have e : p.comp r - p'.comp r' = (p - p').comp r + (p'.comp r - p'.comp r') := by
    rw [sub_comp]; ring
  rw [e]
  refine dvd_add ?_ ?_
  · obtain ⟨s, hs⟩ := hp
    rw [hs, mul_comp, X_pow_comp]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hr0 m) _
  · have h := sub_dvd_eval_sub r r' (p'.map C)
    rw [← eval₂_eq_eval_map, ← eval₂_eq_eval_map] at h
    exact hr.trans h

theorem X_dvd_toPoly_update (b : Fin (n + 1) → ℂ) : X ∣ toPoly n (Function.update b 0 0) := by
  rw [X_dvd_iff, coeff_toPoly]
  simp

theorem X_dvd_comp {p q : ℂ[X]} (hp : X ∣ p) (hq : X ∣ q) : X ∣ p.comp q := by
  rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_comp, ← coeff_zero_eq_eval_zero,
    (X_dvd_iff.1 hq), ← coeff_zero_eq_eval_zero, X_dvd_iff.1 hp]

theorem toPoly_update (a : Fin (n + 1) → ℂ) :
    toPoly n (Function.update a 0 0) = toPoly n a - C ((toPoly n a).coeff 0) := by
  ext d
  rw [coeff_sub, coeff_C, coeff_toPoly, coeff_toPoly]
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · simp [coeff_toPoly]
  · rw [if_neg (by omega), sub_zero]
    split_ifs with hd
    · rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp at this; omega)]
    · rfl

theorem coeff_zero_comp {p q : ℂ[X]} (hq : X ∣ q) : (p.comp q).coeff 0 = p.coeff 0 := by
  rw [coeff_zero_eq_eval_zero, eval_comp, ← coeff_zero_eq_eval_zero q, X_dvd_iff.1 hq,
    coeff_zero_eq_eval_zero]

theorem toPoly_update_ofPoly (q : ℂ[X]) :
    X ^ (n + 1) ∣ toPoly n (Function.update (ofPoly n q) 0 0) - (q - C (q.coeff 0)) := by
  rw [toPoly_update, X_pow_dvd_iff]
  intro d hd
  have h := (X_pow_dvd_iff.1 (toPoly_ofPoly (n := n) q)) d hd
  rw [coeff_sub] at h
  have h0 := (X_pow_dvd_iff.1 (toPoly_ofPoly (n := n) q)) 0 (by omega)
  rw [coeff_sub, sub_eq_zero] at h0
  simp only [coeff_sub, coeff_C, h0]
  rw [sub_eq_zero] at h
  rw [h]; ring

theorem jcomp_assoc (a b c : Fin (n + 1) → ℂ) :
    jcomp n a (jcomp n b c) = jcomp n (jcomp n a b) c := by
  rw [jcomp_eq b c, jcomp_eq a b, jcomp_eq, jcomp_eq, ofPoly_eq_iff]
  set A := toPoly n a
  set D := toPoly n (Function.update c 0 0)
  have hB : X ∣ toPoly n (Function.update b 0 0) := X_dvd_toPoly_update b
  have hD : X ∣ D := X_dvd_toPoly_update c
  set B := toPoly n (Function.update b 0 0) with hBdef
  have hBD : (toPoly n b).comp D - C (((toPoly n b).comp D).coeff 0) = B.comp D := by
    rw [hBdef, toPoly_update, sub_comp, C_comp, coeff_zero_comp hD]
  set T := toPoly n (Function.update (ofPoly n ((toPoly n b).comp D)) 0 0)
  have h1 : X ^ (n + 1) ∣ A.comp T - A.comp (B.comp D) := by
    refine comp_congr (by simp) ?_ (X_dvd_toPoly_update _)
    rw [← hBD]; exact toPoly_update_ofPoly _
  have h2 : X ^ (n + 1) ∣ (A.comp B).comp D - (toPoly n (ofPoly n (A.comp B))).comp D :=
    comp_congr (dvd_sub_comm.1 (toPoly_ofPoly _)) (by simp) hD
  have e : A.comp T - (toPoly n (ofPoly n (A.comp B))).comp D =
      (A.comp T - A.comp (B.comp D)) +
        ((A.comp B).comp D - (toPoly n (ofPoly n (A.comp B))).comp D) := by
    rw [comp_assoc]; ring
  rw [e]
  exact dvd_add h1 h2

/-! ### Coordinates below `n` and the top coordinate -/

/-- `a` and `a'` agree in every coordinate below the top one. -/
def LowEq (n : ℕ) (a a' : Fin (n + 1) → ℂ) : Prop :=
  ∀ i : Fin (n + 1), (i : ℕ) < n → a i = a' i

theorem LowEq.refl (a : Fin (n + 1) → ℂ) : LowEq n a a := fun _ _ => rfl

theorem LowEq.symm {a a' : Fin (n + 1) → ℂ} (h : LowEq n a a') : LowEq n a' a :=
  fun i hi => (h i hi).symm

theorem LowEq.trans {a a' a'' : Fin (n + 1) → ℂ} (h : LowEq n a a') (h' : LowEq n a' a'') :
    LowEq n a a'' := fun i hi => (h i hi).trans (h' i hi)

theorem lowEq_iff {a a' : Fin (n + 1) → ℂ} : LowEq n a a' ↔ X ^ n ∣ toPoly n a - toPoly n a' := by
  rw [X_pow_dvd_iff]
  constructor
  · intro h d hd
    rw [coeff_sub, coeff_toPoly, coeff_toPoly, dif_pos (by omega), dif_pos (by omega),
      h ⟨d, by omega⟩ hd, sub_self]
  · intro h i hi
    have := h i hi
    rw [coeff_sub, coeff_toPoly_fin, coeff_toPoly_fin, sub_eq_zero] at this
    have hf : ((i : ℕ).factorial : ℂ) ≠ 0 := by exact_mod_cast (i : ℕ).factorial_ne_zero
    exact (div_left_inj' hf).1 this

theorem lowEq_ofPoly_iff {p q : ℂ[X]} : LowEq n (ofPoly n p) (ofPoly n q) ↔ X ^ n ∣ p - q := by
  rw [X_pow_dvd_iff]
  constructor
  · intro h d hd
    have := h ⟨d, by omega⟩ hd
    simp only [ofPoly] at this
    have hf : ((d.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast d.factorial_ne_zero
    rw [coeff_sub, sub_eq_zero]
    exact mul_left_cancel₀ hf this
  · intro h i hi
    have := h i hi
    rw [coeff_sub, sub_eq_zero] at this
    simp only [ofPoly, this]

theorem lowEq_update {b b' : Fin (n + 1) → ℂ} (h : LowEq n b b') :
    LowEq n (Function.update b 0 0) (Function.update b' 0 0) := by
  intro i hi
  simp only [Function.update_apply]
  split_ifs
  · rfl
  · exact h i hi

theorem jcomp_lowEq {a a' b b' : Fin (n + 1) → ℂ} (ha : LowEq n a a') (hb : LowEq n b b') :
    LowEq n (jcomp n a b) (jcomp n a' b') := by
  rw [jcomp_eq, jcomp_eq, lowEq_ofPoly_iff]
  exact comp_congr (lowEq_iff.1 ha) (lowEq_iff.1 (lowEq_update hb)) (X_dvd_toPoly_update b)

theorem coeff_one_comp {p q : ℂ[X]} (hq : X ∣ q) : (p.comp q).coeff 1 = p.coeff 1 * q.coeff 1 := by
  have h : X ^ 2 ∣ p - (C (p.coeff 0) + C (p.coeff 1) * X) := by
    rw [X_pow_dvd_iff]
    intro d hd
    interval_cases d <;> simp [coeff_X, coeff_C]
  have h2 := comp_congr h (by simp : X ^ 2 ∣ q - q) hq
  rw [add_comp, C_comp, mul_comp, C_comp, X_comp] at h2
  have := (X_pow_dvd_iff.1 h2) 1 (by norm_num)
  rw [coeff_sub, sub_eq_zero] at this
  rw [this, coeff_add, coeff_C, coeff_C_mul]
  simp

/-- The first-derivative coordinate is multiplicative. -/
theorem jcomp_one (hn : 1 ≤ n) (a b : Fin (n + 1) → ℂ) :
    jcomp n a b ⟨1, by omega⟩ = a ⟨1, by omega⟩ * b ⟨1, by omega⟩ := by
  rw [jcomp_eq]
  simp only [ofPoly]
  rw [coeff_one_comp (X_dvd_toPoly_update b), coeff_toPoly, coeff_toPoly, dif_pos (by omega),
    dif_pos (by omega), Function.update_of_ne (by simp [Fin.ext_iff])]
  simp

theorem toPoly_sub_of_lowEq {a a' : Fin (n + 1) → ℂ} (h : LowEq n a a') :
    toPoly n a - toPoly n a' =
      C ((a (Fin.last n) - a' (Fin.last n)) / (n.factorial : ℂ)) * X ^ n := by
  ext d
  rw [coeff_sub, coeff_C_mul_X_pow, coeff_toPoly, coeff_toPoly]
  rcases lt_trichotomy d n with hd | hd | hd
  · rw [dif_pos (by omega), dif_pos (by omega), h ⟨d, by omega⟩ hd, sub_self, if_neg (by omega)]
  · subst hd
    rw [dif_pos (by omega), dif_pos (by omega), if_pos rfl, sub_div]
    rfl
  · rw [dif_neg (by omega), dif_neg (by omega), if_neg (by omega), sub_zero]

theorem coeff_pow_self {q : ℂ[X]} (hq : X ∣ q) (m : ℕ) : (q ^ m).coeff m = (q.coeff 1) ^ m := by
  have e : q = X * divX q := by
    have := X_mul_divX_add q
    rw [X_dvd_iff.1 hq, C_0, add_zero] at this
    exact this.symm
  conv_lhs => rw [e]
  rw [mul_pow, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero, eval_pow,
    ← coeff_zero_eq_eval_zero, coeff_divX]

theorem coeff_mul_C_X_pow (p : ℂ[X]) (c : ℂ) (m : ℕ) : (p * (C c * X ^ m)).coeff m = c * p.coeff 0 := by
  rw [show p * (C c * X ^ m) = C c * p * X ^ m by ring, coeff_mul_X_pow', if_pos le_rfl,
    Nat.sub_self, coeff_C_mul]

theorem coeff_mul_sq_C_X_pow (k : ℂ[X]) (c : ℂ) {m : ℕ} (hm : 1 ≤ m) :
    (k * (C c * X ^ m) ^ 2).coeff m = 0 := by
  rw [show k * (C c * X ^ m) ^ 2 = C (c ^ 2) * k * X ^ (2 * m) by rw [C_pow]; ring,
    coeff_mul_X_pow', if_neg (by omega)]

/-- How the top coordinate of a composite moves when the top coordinates of the factors move. -/
theorem top_jcomp_sub (hn : 1 ≤ n) {a a' b b' : Fin (n + 1) → ℂ} (ha : LowEq n a a')
    (hb : LowEq n b b') :
    jcomp n a b (Fin.last n) - jcomp n a' b' (Fin.last n) =
      (a (Fin.last n) - a' (Fin.last n)) * b ⟨1, by omega⟩ ^ n +
        a' ⟨1, by omega⟩ * (b (Fin.last n) - b' (Fin.last n)) := by
  rw [jcomp_eq, jcomp_eq]
  simp only [ofPoly, Fin.val_last]
  have hB : X ∣ toPoly n (Function.update b 0 0) := X_dvd_toPoly_update b
  have hB' : X ∣ toPoly n (Function.update b' 0 0) := X_dvd_toPoly_update b'
  have hAA := toPoly_sub_of_lowEq ha
  have hBB := toPoly_sub_of_lowEq (lowEq_update hb)
  have hlast : (Fin.last n) ≠ 0 := by simp [Fin.ext_iff]; omega
  rw [Function.update_of_ne hlast, Function.update_of_ne hlast] at hBB
  set A := toPoly n a
  set A' := toPoly n a'
  set B := toPoly n (Function.update b 0 0)
  set B' := toPoly n (Function.update b' 0 0)
  set ε := (a (Fin.last n) - a' (Fin.last n)) / (n.factorial : ℂ)
  set δ := (b (Fin.last n) - b' (Fin.last n)) / (n.factorial : ℂ)
  obtain ⟨k, hk⟩ := binomExpansion (A'.map C) B' (C δ * X ^ n)
  have hBeq : B = B' + C δ * X ^ n := by rw [← hBB]; ring
  have e1 : A.comp B = A'.comp B + C ε * B ^ n := by
    rw [show A = A' + C ε * X ^ n by rw [← hAA]; ring, add_comp, mul_comp, C_comp, X_pow_comp]
  have e2 : A'.comp B = A'.comp B' + (derivative A').comp B' * (C δ * X ^ n) +
      k * (C δ * X ^ n) ^ 2 := by
    rw [hBeq]
    rw [derivative_map, ← eval₂_eq_eval_map, ← eval₂_eq_eval_map, ← eval₂_eq_eval_map] at hk
    exact hk
  have c1 : (A.comp B).coeff n - (A'.comp B').coeff n =
      ε * (B.coeff 1) ^ n + δ * A'.coeff 1 := by
    rw [e1, e2, coeff_add, coeff_add, coeff_add, coeff_mul_C_X_pow, coeff_mul_sq_C_X_pow _ _ hn,
      coeff_C_mul, coeff_pow_self hB, coeff_zero_comp hB', coeff_derivative]
    ring
  have hB1 : B.coeff 1 = b ⟨1, by omega⟩ := by
    rw [coeff_toPoly, dif_pos (by omega), Function.update_of_ne (by simp [Fin.ext_iff])]
    simp
  have hA1 : A'.coeff 1 = a' ⟨1, by omega⟩ := by
    rw [coeff_toPoly, dif_pos (by omega)]
    simp
  rw [← mul_sub, c1, hB1, hA1]
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  simp only [ε, δ]
  field_simp

/-! ### Identities in a ring with a nilpotent element (used mod `X ^ m`) -/

section NilRing

open Finset

variable {R : Type*} [CommRing R]

theorem pow_one_add_mul_sub_one (w : R) (k : ℕ) : ∃ s : R, (1 + w) ^ k = 1 + w * s := by
  obtain ⟨s, hs⟩ := sub_dvd_pow_sub_pow (1 + w) 1 k
  refine ⟨s, ?_⟩
  rw [one_pow, add_sub_cancel_left] at hs
  linear_combination hs

theorem geom_succ (z : R) (k : ℕ) : ∑ i ∈ range (k + 1), z ^ i = 1 + z * ∑ i ∈ range k, z ^ i := by
  rw [sum_range_succ', mul_sum]
  simp [pow_succ']
  ring

/-- The Möbius jets `t/(1 - x t)` form a one-parameter group mod `t ^ (m+1)`. -/
theorem mob_law_R (m : ℕ) (ξ x y : R) (hξ : ξ ^ (m + 1) = 0) :
    (ξ * ∑ k ∈ range m, (y * ξ) ^ k) * ∑ k ∈ range m, (x * (ξ * ∑ k ∈ range m, (y * ξ) ^ k)) ^ k =
      ξ * ∑ k ∈ range m, ((x + y) * ξ) ^ k := by
  set r := ξ * ∑ k ∈ range m, (y * ξ) ^ k with hr
  have hu : IsUnit (1 - (x + y) * ξ) :=
    IsNilpotent.isUnit_one_sub ⟨m + 1, by rw [mul_pow, hξ, mul_zero]⟩
  have h1 : r * (1 - y * ξ) = ξ := by
    rw [hr, mul_assoc, geom_sum_mul_neg]
    linear_combination (-y ^ m) * hξ
  have hrm : r ^ (m + 1) = 0 := by rw [hr, mul_pow, hξ, zero_mul]
  have h2 : (r * ∑ k ∈ range m, (x * r) ^ k) * (1 - x * r) = r := by
    rw [mul_assoc, geom_sum_mul_neg]
    linear_combination (-x ^ m) * hrm
  have h3 : (1 - x * r) * (1 - y * ξ) = 1 - (x + y) * ξ := by linear_combination (-x) * h1
  have hR : ξ * (∑ k ∈ range m, ((x + y) * ξ) ^ k) * (1 - (x + y) * ξ) = ξ := by
    rw [mul_assoc, geom_sum_mul_neg, mul_pow]
    linear_combination (-(x + y) ^ m) * hξ
  have hL : (r * ∑ k ∈ range m, (x * r) ^ k) * (1 - (x + y) * ξ) = ξ := by
    rw [← h3, ← mul_assoc, h2, h1]
  apply hu.mul_right_cancel
  rw [hL, hR]

/-- The jets `t + y t^(m+3)` form a one-parameter group mod `t ^ (m+4)`. -/
theorem h_law_R (m : ℕ) (ξ y y' : R) (hξ : ξ ^ (m + 4) = 0) :
    (ξ + y' * ξ ^ (m + 3)) + y * (ξ + y' * ξ ^ (m + 3)) ^ (m + 3) = ξ + (y + y') * ξ ^ (m + 3) := by
  obtain ⟨s, hs⟩ := pow_one_add_mul_sub_one (y' * ξ ^ (m + 2)) (m + 3)
  have e : (ξ + y' * ξ ^ (m + 3)) ^ (m + 3) = ξ ^ (m + 3) * (1 + y' * ξ ^ (m + 2)) ^ (m + 3) := by
    rw [← mul_pow]; ring
  rw [e, hs]
  linear_combination (y * y' * s * ξ ^ (m + 1)) * hξ

/-- The commutator of `t/(1 - x t)` and `t + y t^(m+3)` mod `t ^ (m+5)`:
it is `-(m+1) x y t^(m+4)`, i.e. `(3 - n) x y tⁿ` for `n = m + 4`. -/
theorem comm_R (m : ℕ) (ξ x y : R) (hξ : ξ ^ (m + 5) = 0) :
    (ξ + y * ξ ^ (m + 3)) * ∑ k ∈ range (m + 3), (x * (ξ + y * ξ ^ (m + 3))) ^ k -
      (ξ * ∑ k ∈ range (m + 3), (x * ξ) ^ k + y * (ξ * ∑ k ∈ range (m + 3), (x * ξ) ^ k) ^ (m + 3)) =
      -((m : R) + 1) * x * y * ξ ^ (m + 4) := by
  set u := ξ + y * ξ ^ (m + 3) with hu
  set G := ∑ k ∈ range (m + 3), (x * ξ) ^ k with hG
  set G₂ := ∑ k ∈ range (m + 2), (x * ξ) ^ k with hG₂
  set G₃ := ∑ k ∈ range (m + 1), (x * ξ) ^ k with hG₃
  have eG : G = 1 + x * ξ * G₂ := by rw [hG, hG₂, geom_succ]
  have eG₂ : G₂ = 1 + x * ξ * G₃ := by rw [hG₂, hG₃, geom_succ]
  -- (a) the first composite
  have hunit : IsUnit (1 - x * u) :=
    IsNilpotent.isUnit_one_sub ⟨m + 5, by
      rw [hu, mul_pow, show ξ + y * ξ ^ (m + 3) = ξ * (1 + y * ξ ^ (m + 2)) by ring, mul_pow, hξ,
        zero_mul, mul_zero]⟩
  obtain ⟨s, hs⟩ := pow_one_add_mul_sub_one (y * ξ ^ (m + 2)) (m + 4)
  have hu4 : u ^ (m + 4) = ξ ^ (m + 4) := by
    rw [hu, show ξ + y * ξ ^ (m + 3) = ξ * (1 + y * ξ ^ (m + 2)) by ring, mul_pow, hs]
    linear_combination (y * s * ξ ^ (m + 1)) * hξ
  have ha : u * ∑ k ∈ range (m + 3), (x * u) ^ k = ξ * G + y * ξ ^ (m + 3) + 2 * x * y * ξ ^ (m + 4) := by
    apply hunit.mul_right_cancel
    rw [mul_assoc, geom_sum_mul_neg, mul_pow,
      show u * (1 - x ^ (m + 3) * u ^ (m + 3)) = u - x ^ (m + 3) * u ^ (m + 4) by ring, hu4]
    have hg : ξ * G * (1 - x * ξ) = ξ - x ^ (m + 3) * ξ ^ (m + 4) := by
      rw [hG, mul_assoc, geom_sum_mul_neg]; ring
    rw [hu]
    linear_combination (-1 : R) * hg + (x * y * ξ ^ (m + 4)) * eG +
      (x ^ 2 * y * G₂ + x * y ^ 2 * ξ ^ (m + 1) + 2 * x ^ 2 * y + 2 * x ^ 2 * y ^ 2 * ξ ^ (m + 2)) * hξ
  -- (b) the second composite
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion (Polynomial.X ^ (m + 3) : Polynomial R) 1 (x * ξ * G₂)
  simp only [Polynomial.eval_pow, Polynomial.eval_X, one_pow, Polynomial.derivative_X_pow,
    Polynomial.eval_mul, Polynomial.eval_C, mul_one] at hk
  have hb : (ξ * G) ^ (m + 3) = ξ ^ (m + 3) + (m + 3 : R) * x * ξ ^ (m + 4) := by
    rw [mul_pow, eG, hk]
    push_cast
    linear_combination ((m + 3 : R) * x ^ 2 * G₃ + x ^ 2 * G₂ ^ 2 * k) * hξ + ((m + 3 : R) * x * ξ ^ (m + 4)) * eG₂
  rw [ha, hb]
  ring

end NilRing

/-! ### The two one-parameter families and their commutator -/

open Finset in
/-- Möbius jet `c + t/(1 - x t)`, truncated (coefficient polynomial). -/
noncomputable def mobP (n : ℕ) (c x : ℂ) : ℂ[X] :=
  C c + X * ∑ k ∈ range (n - 1), (C x * X) ^ k

/-- The jet `c + t + y t^(n-1)` (coefficient polynomial). -/
noncomputable def hP (n : ℕ) (c y : ℂ) : ℂ[X] := C c + X + C y * X ^ (n - 1)

noncomputable def mob (n : ℕ) (c x : ℂ) : Fin (n + 1) → ℂ := ofPoly n (mobP n c x)

noncomputable def hfam (n : ℕ) (c y : ℂ) : Fin (n + 1) → ℂ := ofPoly n (hP n c y)

theorem jcomp_ofPoly (p q : ℂ[X]) :
    jcomp n (ofPoly n p) (ofPoly n q) = ofPoly n (p.comp (q - C (q.coeff 0))) := by
  rw [jcomp_eq, ofPoly_eq_iff]
  exact comp_congr (toPoly_ofPoly p) (toPoly_update_ofPoly q) (X_dvd_toPoly_update _)

theorem mobP_sub (c x : ℂ) : mobP n c x - C ((mobP n c x).coeff 0) =
    X * ∑ k ∈ Finset.range (n - 1), (C x * X) ^ k := by
  simp [mobP, coeff_C]

theorem hP_sub (hn : 2 ≤ n) (c y : ℂ) : hP n c y - C ((hP n c y).coeff 0) = X + C y * X ^ (n - 1) := by
  have : n - 1 ≠ 0 := by omega
  simp [hP, coeff_C, coeff_X, this.symm]
  ring

/-- Congruence mod `X ^ N` as equality in the quotient ring. -/
noncomputable abbrev mkR (N : ℕ) : ℂ[X] →+* ℂ[X] ⧸ Ideal.span {(X : ℂ[X]) ^ N} :=
  Ideal.Quotient.mk _

theorem dvd_iff_mkR {N : ℕ} {p q : ℂ[X]} : X ^ N ∣ p - q ↔ mkR N p = mkR N q := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]

theorem mkR_X_pow (N : ℕ) : (mkR N X) ^ N = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

theorem mkR_comp (N : ℕ) (p q : ℂ[X]) :
    mkR N (p.comp q) = p.eval₂ ((mkR N).comp C) (mkR N q) := by
  rw [comp, hom_eval₂]

theorem mob_law (hn : 2 ≤ n) (c x y : ℂ) :
    LowEq n (jcomp n (mob n c x) (mob n c y)) (mob n c (x + y)) := by
  rw [mob, mob, mob, jcomp_ofPoly, mobP_sub, lowEq_ofPoly_iff, dvd_iff_mkR, mkR_comp]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hξ := mkR_X_pow (m + 1)
  simp only [mobP, Nat.add_sub_cancel, eval₂_add, eval₂_C, eval₂_X, eval₂_mul, eval₂_finsetSum,
    eval₂_pow, RingHom.coe_comp, Function.comp_apply, map_add, map_mul, map_sum, map_pow]
  rw [mob_law_R m _ _ _ hξ]

theorem h_law (hn : 4 ≤ n) (c y y' : ℂ) :
    LowEq n (jcomp n (hfam n c y) (hfam n c y')) (hfam n c (y + y')) := by
  rw [hfam, hfam, hfam, jcomp_ofPoly, hP_sub (by omega), lowEq_ofPoly_iff, dvd_iff_mkR, mkR_comp]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have hξ := mkR_X_pow (m + 4)
  simp only [hP, show m + 4 - 1 = m + 3 by omega, eval₂_add, eval₂_C, eval₂_X, eval₂_mul,
    eval₂_pow, RingHom.coe_comp, Function.comp_apply, map_add, map_mul, map_pow]
  linear_combination h_law_R m _ (mkR (m + 4) (C y)) (mkR (m + 4) (C y')) hξ

theorem comm_poly (hn : 4 ≤ n) (c x y : ℂ) :
    X ^ (n + 1) ∣ (mobP n c x).comp (X + C y * X ^ (n - 1)) -
      (hP n c y).comp (X * ∑ k ∈ Finset.range (n - 1), (C x * X) ^ k) -
      C (((3 : ℂ) - n) * x * y) * X ^ n := by
  rw [sub_sub, dvd_iff_mkR, map_add, mkR_comp, mkR_comp]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have hξ := mkR_X_pow (m + 5)
  simp only [mobP, hP, show m + 4 - 1 = m + 3 by omega, eval₂_add, eval₂_C, eval₂_X, eval₂_mul,
    eval₂_finsetSum, eval₂_pow, RingHom.coe_comp, Function.comp_apply, map_add, map_mul, map_sum,
    map_pow, map_sub, map_natCast, Nat.cast_add, Nat.cast_ofNat] at hξ ⊢
  have key := comm_R m (mkR (m + 4 + 1) X) (mkR (m + 4 + 1) (C x)) (mkR (m + 4 + 1) (C y)) hξ
  have h3 : (mkR (m + 4 + 1)) (C (3 : ℂ)) = 3 := by
    have := map_ofNat ((mkR (m + 4 + 1)).comp C) 3
    rwa [RingHom.comp_apply] at this
  have h4 : (mkR (m + 4 + 1)) (C (4 : ℂ)) = 4 := by
    have := map_ofNat ((mkR (m + 4 + 1)).comp C) 4
    rwa [RingHom.comp_apply] at this
  rw [h3, h4]
  linear_combination key

theorem mob_hfam (hn : 4 ≤ n) (c x y : ℂ) :
    jcomp n (mob n c x) (hfam n c y) = ofPoly n ((mobP n c x).comp (X + C y * X ^ (n - 1))) := by
  rw [mob, hfam, jcomp_ofPoly, hP_sub (by omega)]

theorem hfam_mob (c x y : ℂ) :
    jcomp n (hfam n c y) (mob n c x) =
      ofPoly n ((hP n c y).comp (X * ∑ k ∈ Finset.range (n - 1), (C x * X) ^ k)) := by
  rw [mob, hfam, jcomp_ofPoly, mobP_sub]

/-- The Möbius jet and the jet `t + y t^(n-1)` commute below the top coordinate ... -/
theorem comm_lowEq (hn : 4 ≤ n) (c x y : ℂ) :
    LowEq n (jcomp n (mob n c x) (hfam n c y)) (jcomp n (hfam n c y) (mob n c x)) := by
  rw [mob_hfam hn, hfam_mob, lowEq_ofPoly_iff]
  have h := comm_poly hn c x y
  have e : ∀ P Q K : ℂ[X], P - Q = (P - Q - K) + K := fun P Q K => by ring
  rw [e _ _ (C (((3 : ℂ) - n) * x * y) * X ^ n)]
  exact dvd_add ((pow_dvd_pow X (Nat.le_succ n)).trans h) (dvd_mul_left _ _)

/-- ... and their commutator in the top coordinate is `n! (3 - n) x y`, nonzero for `n ≥ 4`. -/
theorem comm_top (hn : 4 ≤ n) (c x y : ℂ) :
    jcomp n (mob n c x) (hfam n c y) (Fin.last n) - jcomp n (hfam n c y) (mob n c x) (Fin.last n) =
      (n.factorial : ℂ) * (((3 : ℂ) - n) * x * y) := by
  rw [mob_hfam hn, hfam_mob]
  simp only [ofPoly, Fin.val_last]
  have h := (X_pow_dvd_iff.1 (comm_poly hn c x y)) n (Nat.lt_succ_self n)
  rw [coeff_sub, coeff_sub, coeff_C_mul_X_pow, if_pos rfl, sub_eq_zero] at h
  rw [← mul_sub, h]

/-- The identity jet with value `c`. -/
noncomputable def idJ (n : ℕ) (c : ℂ) : Fin (n + 1) → ℂ := ofPoly n (C c + X)

theorem mob_zero (hn : 2 ≤ n) (c : ℂ) : mob n c 0 = idJ n c := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp [mob, idJ, mobP, Finset.sum_range_succ']

theorem hfam_zero (c : ℂ) : hfam n c 0 = idJ n c := by
  simp [hfam, idJ, hP]

theorem jcomp_idJ_right (a : Fin (n + 1) → ℂ) (c : ℂ) : jcomp n a (idJ n c) = a := by
  rw [jcomp_eq, idJ]
  conv_rhs => rw [← ofPoly_toPoly a]
  rw [ofPoly_eq_iff]
  have := comp_congr (by simp : X ^ (n + 1) ∣ toPoly n a - toPoly n a)
    (toPoly_update_ofPoly (n := n) (C c + X)) (X_dvd_toPoly_update _)
  simpa [coeff_C, coeff_X] using this

theorem jcomp_idJ_left (a : Fin (n + 1) → ℂ) {c : ℂ} (h : a 0 = c) : jcomp n (idJ n c) a = a := by
  rw [jcomp_eq]
  conv_rhs => rw [← ofPoly_toPoly a]
  rw [ofPoly_eq_iff]
  have := comp_congr (toPoly_ofPoly (n := n) (C c + X)) (by simp :
    X ^ (n + 1) ∣ toPoly n (Function.update a 0 0) - toPoly n (Function.update a 0 0))
    (X_dvd_toPoly_update a)
  have e : (C c + X).comp (toPoly n (Function.update a 0 0)) = toPoly n a := by
    rw [toPoly_update, add_comp, C_comp, X_comp, coeff_toPoly, dif_pos (by omega)]
    simp [h]
  rwa [e] at this

theorem ofPoly_zero (p : ℂ[X]) : ofPoly n p 0 = p.coeff 0 := by
  simp [ofPoly]

theorem ofPoly_one (hn : 1 ≤ n) (p : ℂ[X]) : ofPoly n p ⟨1, by omega⟩ = p.coeff 1 := by
  simp [ofPoly]

theorem mob_zero_coord (c x : ℂ) : mob n c x 0 = c := by
  simp [mob, ofPoly_zero, mobP, coeff_C]

theorem hfam_zero_coord (hn : 2 ≤ n) (c y : ℂ) : hfam n c y 0 = c := by
  have : n - 1 ≠ 0 := by omega
  simp [hfam, ofPoly_zero, hP, coeff_C, coeff_X, this.symm]

theorem mob_one_coord (hn : 2 ≤ n) (c x : ℂ) : mob n c x ⟨1, by omega⟩ = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [mob, ofPoly_one (by omega), mobP, coeff_add, coeff_C, if_neg one_ne_zero, zero_add,
    coeff_X_mul, show m + 2 - 1 = m + 1 by omega, Finset.sum_range_succ', coeff_add,
    finsetSum_coeff]
  simp [coeff_zero_eq_eval_zero]

theorem hfam_one_coord (hn : 3 ≤ n) (c y : ℂ) : hfam n c y ⟨1, by omega⟩ = 1 := by
  have : n - 1 ≠ 1 := by omega
  simp [hfam, ofPoly_one (by omega : 1 ≤ n), hP, coeff_X, this.symm]

end JetPoly

/-! ## Part 2: analysis of `jcomp` and the vector-level toolkit -/

section Toolkit

open Polynomial

variable {n : ℕ}

theorem differentiable_coeff_toPoly (k : ℕ) :
    Differentiable ℂ (fun a : Fin (n + 1) → ℂ => (toPoly n a).coeff k) := by
  by_cases h : k < n + 1
  · have e : (fun a : Fin (n + 1) → ℂ => (toPoly n a).coeff k) =
        fun a => a ⟨k, h⟩ / (k.factorial : ℂ) := by
      funext a; rw [coeff_toPoly, dif_pos h]
    rw [e]; fun_prop
  · have e : (fun a : Fin (n + 1) → ℂ => (toPoly n a).coeff k) = fun _ => 0 := by
      funext a; rw [coeff_toPoly, dif_neg h]
    rw [e]; exact differentiable_const _

theorem differentiable_coeff_toPoly_pow (i k : ℕ) :
    Differentiable ℂ (fun a : Fin (n + 1) → ℂ => ((toPoly n a) ^ i).coeff k) := by
  induction i generalizing k with
  | zero =>
    simp only [pow_zero, coeff_one]
    exact differentiable_const _
  | succ i ih =>
    simp only [pow_succ, coeff_mul]
    exact Differentiable.fun_sum fun x _ => (ih x.1).mul (differentiable_coeff_toPoly x.2)

theorem differentiable_update0 :
    Differentiable ℂ (fun b : Fin (n + 1) → ℂ => Function.update b 0 0) := by
  rw [differentiable_pi]
  intro j
  by_cases hj : j = 0
  · subst hj; simp only [Function.update_self]; exact differentiable_const _
  · simp only [Function.update_of_ne hj]; exact differentiable_apply j

theorem toPoly_comp (a : Fin (n + 1) → ℂ) (q : ℂ[X]) :
    (toPoly n a).comp q = ∑ i : Fin (n + 1), C (a i / ((i : ℕ).factorial : ℂ)) * q ^ (i : ℕ) := by
  simp [toPoly, mul_comp]

theorem differentiable_jcomp :
    Differentiable ℂ (fun p : (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ) => jcomp n p.1 p.2) := by
  rw [differentiable_pi]
  intro k
  have e : (fun p : (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ) => jcomp n p.1 p.2 k) = fun p =>
      ((k : ℕ).factorial : ℂ) * ∑ i : Fin (n + 1), (p.1 i / ((i : ℕ).factorial : ℂ)) *
        ((toPoly n (Function.update p.2 0 0)) ^ (i : ℕ)).coeff k := by
    funext p
    rw [jcomp_eq, toPoly_comp]
    simp only [ofPoly, finsetSum_coeff, coeff_C_mul]
  rw [e]
  refine (differentiable_const _).mul (Differentiable.fun_sum fun i _ => ?_)
  have h1 : Differentiable ℂ (fun p : (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ) =>
      p.1 i / ((i : ℕ).factorial : ℂ)) := by fun_prop
  exact h1.mul
    ((differentiable_coeff_toPoly_pow _ _).comp (differentiable_update0.comp differentiable_snd))

theorem Differentiable.jcomp' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → Fin (n + 1) → ℂ} {s : Set E} (hf : DifferentiableOn ℂ f s)
    (hg : DifferentiableOn ℂ g s) : DifferentiableOn ℂ (fun x => jcomp n (f x) (g x)) s := by
  have h := (differentiable_jcomp (n := n)).comp_differentiableOn (hf.prodMk hg)
  exact h

theorem continuous_jcomp :
    Continuous (fun p : (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ) => jcomp n p.1 p.2) :=
  differentiable_jcomp.continuous

theorem Continuous.jcomp' {E : Type*} [TopologicalSpace E] {f g : E → Fin (n + 1) → ℂ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => jcomp n (f x) (g x)) := by
  have h := (continuous_jcomp (n := n)).comp (hf.prodMk hg)
  exact h

theorem differentiable_mob (c : ℂ) : Differentiable ℂ (fun x => mob n c x) := by
  rw [differentiable_pi]
  intro k
  have e : ∀ x : ℂ, mobP n c x = C c + ∑ j ∈ Finset.range (n - 1), C (x ^ j) * X ^ (j + 1) := by
    intro x
    rw [mobP, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, C_pow]; ring
  have e2 : (fun x => mob n c x k) = fun x => ((k : ℕ).factorial : ℂ) *
      ((C c).coeff k + ∑ j ∈ Finset.range (n - 1), if (k : ℕ) = j + 1 then x ^ j else 0) := by
    funext x
    simp only [mob, ofPoly, e, coeff_add, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [e2]
  refine (differentiable_const _).mul ((differentiable_const _).add
    (Differentiable.fun_sum fun j _ => ?_))
  by_cases h : (k : ℕ) = j + 1
  · simp only [h, if_true]; exact differentiable_pow j
  · simp only [h, if_false]; exact differentiable_const _

theorem differentiable_hfam (c : ℂ) : Differentiable ℂ (fun y => hfam n c y) := by
  rw [differentiable_pi]
  intro k
  have e2 : (fun y => hfam n c y k) = fun y => ((k : ℕ).factorial : ℂ) *
      ((C c + X : ℂ[X]).coeff k + if (k : ℕ) = n - 1 then y else 0) := by
    funext y
    simp only [hfam, ofPoly, hP, coeff_add, coeff_C_mul_X_pow]
  rw [e2]
  refine (differentiable_const _).mul ((differentiable_const _).add ?_)
  by_cases h : (k : ℕ) = n - 1
  · simp only [h, if_true]; exact differentiable_id
  · simp only [h, if_false]; exact differentiable_const _

/-! ### Vectors: lower part, top coordinate, the graph section -/

theorem lowEq_iff_init {a b : Fin (n + 1) → ℂ} : LowEq n a b ↔ Fin.init a = Fin.init b := by
  constructor
  · intro h; funext i; exact h i.castSucc (by simp)
  · intro h i hi
    have := congrFun h ⟨i, hi⟩
    simpa [Fin.init] using this

theorem eq_of_lowEq_last {a b : Fin (n + 1) → ℂ} (h : LowEq n a b) (h' : a (Fin.last n) = b (Fin.last n)) :
    a = b := by
  rw [← Fin.snoc_init_self a, ← Fin.snoc_init_self b, lowEq_iff_init.1 h, h']

theorem lowEq_update_last (a : Fin (n + 1) → ℂ) (z : ℂ) :
    LowEq n (Function.update a (Fin.last n) z) a := by
  intro i hi
  rw [Function.update_of_ne]
  intro h; rw [h] at hi; simp at hi

theorem jcomp_zero_coord (a b : Fin (n + 1) → ℂ) : jcomp n a b 0 = a 0 := by
  rw [jcomp_eq, ofPoly_zero, coeff_zero_comp (X_dvd_toPoly_update b), coeff_toPoly]
  simp

/-- The point of the graph of `φ` over the lower part of `a`. -/
noncomputable def sig (φ : (Fin n → ℂ) → ℂ) (a : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ :=
  Fin.snoc (Fin.init a) (φ (Fin.init a))

theorem sig_last (φ : (Fin n → ℂ) → ℂ) (a : Fin (n + 1) → ℂ) :
    sig φ a (Fin.last n) = φ (Fin.init a) := by
  simp [sig]

theorem init_sig (φ : (Fin n → ℂ) → ℂ) (a : Fin (n + 1) → ℂ) : Fin.init (sig φ a) = Fin.init a := by
  simp [sig]

theorem lowEq_sig (φ : (Fin n → ℂ) → ℂ) (a : Fin (n + 1) → ℂ) : LowEq n (sig φ a) a :=
  lowEq_iff_init.2 (init_sig φ a)

theorem sig_congr (φ : (Fin n → ℂ) → ℂ) {a b : Fin (n + 1) → ℂ} (h : LowEq n a b) :
    sig φ a = sig φ b := by
  simp only [sig, lowEq_iff_init.1 h]

theorem differentiableOn_sig {φ : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω)
    (hφ : DifferentiableOn ℂ φ Ω) {f : ℂ → Fin (n + 1) → ℂ} {D : Set ℂ}
    (hf : DifferentiableOn ℂ f D) (hD : ∀ s ∈ D, Fin.init (f s) ∈ Ω) :
    DifferentiableOn ℂ (fun s => sig φ (f s)) D := by
  have hinit : Differentiable ℂ (fun a : Fin (n + 1) → ℂ => Fin.init a) := by
    rw [differentiable_pi]; intro i; exact differentiable_apply _
  have h1 : DifferentiableOn ℂ (fun s => Fin.init (f s)) D := hinit.comp_differentiableOn hf
  have h2 : DifferentiableOn ℂ (fun s => φ (Fin.init (f s))) D := by
    intro s hs
    exact ((hφ _ (hD s hs)).differentiableAt (hΩ.mem_nhds (hD s hs))).comp_differentiableWithinAt
      s (h1 s hs)
  intro s hs
  rw [differentiableWithinAt_pi]
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [sig, Fin.snoc_last]; exact h2 s hs
  · simp only [sig, Fin.snoc_castSucc]
    exact (differentiableWithinAt_pi.1 (h1 s hs)) i

/-! ### Cancellation and lifting in the top coordinate -/

theorem cancel_left (hn : 1 ≤ n) {P A B : Fin (n + 1) → ℂ} (hP : P ⟨1, by omega⟩ ≠ 0)
    (hAB : LowEq n A B) (h : jcomp n P A (Fin.last n) = jcomp n P B (Fin.last n)) : A = B := by
  have e := top_jcomp_sub hn (LowEq.refl P) hAB
  rw [h, sub_self, sub_self, zero_mul, zero_add] at e
  refine eq_of_lowEq_last hAB ?_
  have := (mul_eq_zero.1 e.symm).resolve_left hP
  exact sub_eq_zero.1 this

theorem cancel_right (hn : 1 ≤ n) {A B Y : Fin (n + 1) → ℂ} (hY : Y ⟨1, by omega⟩ ≠ 0)
    (hAB : LowEq n A B) (h : jcomp n A Y (Fin.last n) = jcomp n B Y (Fin.last n)) :
    A (Fin.last n) = B (Fin.last n) := by
  have e := top_jcomp_sub hn hAB (LowEq.refl Y)
  rw [h, sub_self, sub_self, mul_zero, add_zero] at e
  have := (mul_eq_zero.1 e.symm).resolve_right (pow_ne_zero _ hY)
  exact sub_eq_zero.1 this

theorem exists_lift (hn : 1 ≤ n) {P T g : Fin (n + 1) → ℂ} (hP : P ⟨1, by omega⟩ ≠ 0)
    (hT : LowEq n T (jcomp n P g)) : ∃ g', LowEq n g' g ∧ jcomp n P g' = T := by
  refine ⟨Function.update g (Fin.last n)
    (g (Fin.last n) + (T (Fin.last n) - jcomp n P g (Fin.last n)) / P ⟨1, by omega⟩),
    lowEq_update_last _ _, ?_⟩
  have hl := lowEq_update_last g (g (Fin.last n) +
    (T (Fin.last n) - jcomp n P g (Fin.last n)) / P ⟨1, by omega⟩)
  refine eq_of_lowEq_last ((jcomp_lowEq (LowEq.refl P) hl).trans hT.symm) ?_
  have e := top_jcomp_sub hn (LowEq.refl P) hl
  rw [sub_self, zero_mul, zero_add, Function.update_self] at e
  have e2 : P ⟨1, by omega⟩ * (g (Fin.last n) + (T (Fin.last n) - jcomp n P g (Fin.last n)) /
      P ⟨1, by omega⟩ - g (Fin.last n)) = T (Fin.last n) - jcomp n P g (Fin.last n) := by
    field_simp; ring
  linear_combination e + e2

/-! ### Right composition with a fixed jet is a linear automorphism -/

theorem toPoly_add (a b : Fin (n + 1) → ℂ) : toPoly n (a + b) = toPoly n a + toPoly n b := by
  simp [toPoly, add_div, C_add, add_mul, Finset.sum_add_distrib]

theorem toPoly_smul (r : ℂ) (a : Fin (n + 1) → ℂ) : toPoly n (r • a) = C r * toPoly n a := by
  simp [toPoly, Finset.mul_sum, mul_div_assoc, C_mul, mul_assoc]

theorem ofPoly_add (p q : ℂ[X]) : ofPoly n (p + q) = ofPoly n p + ofPoly n q := by
  funext k; simp [ofPoly, mul_add]

theorem ofPoly_C_mul (r : ℂ) (p : ℂ[X]) : ofPoly n (C r * p) = r • ofPoly n p := by
  funext k; simp [ofPoly, coeff_C_mul]; ring

theorem jcomp_add_left (a a' b : Fin (n + 1) → ℂ) : jcomp n (a + a') b = jcomp n a b + jcomp n a' b := by
  simp only [jcomp_eq, toPoly_add, add_comp, ofPoly_add]

theorem jcomp_smul_left (r : ℂ) (a b : Fin (n + 1) → ℂ) : jcomp n (r • a) b = r • jcomp n a b := by
  simp only [jcomp_eq, toPoly_smul, mul_comp, C_comp, ofPoly_C_mul]

noncomputable def rightLin (n : ℕ) (w : Fin (n + 1) → ℂ) : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) where
  toFun a := jcomp n a w
  map_add' a a' := jcomp_add_left a a' w
  map_smul' r a := jcomp_smul_left r a w

theorem dvd_of_dvd_comp {p W : ℂ[X]} (hW : X ∣ W) (hW1 : W.coeff 1 ≠ 0) :
    ∀ m : ℕ, X ^ m ∣ p.comp W → X ^ m ∣ p
  | 0, _ => by simp
  | m + 1, h => by
    obtain ⟨r, hr⟩ := dvd_of_dvd_comp hW hW1 m (dvd_trans (pow_dvd_pow X (Nat.le_succ m)) h)
    have eW : W = X * divX W := by
      have := X_mul_divX_add W
      rw [X_dvd_iff.1 hW, C_0, add_zero] at this
      exact this.symm
    have hq0 : (divX W).coeff 0 = W.coeff 1 := by simp [coeff_divX]
    rw [hr, mul_comp, X_pow_comp, eW, mul_pow, mul_assoc, pow_succ] at h
    have h2 : X ∣ (divX W) ^ m * r.comp (X * divX W) :=
      (mul_dvd_mul_iff_left (pow_ne_zero m X_ne_zero)).1 h
    rw [X_dvd_iff, coeff_zero_eq_eval_zero] at h2
    simp only [eval_mul, eval_pow, eval_comp, eval_X, zero_mul] at h2
    rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, hq0] at h2
    have hr0 : r.coeff 0 = 0 := (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ hW1)
    rw [hr, pow_succ]
    exact mul_dvd_mul_left _ (X_dvd_iff.2 hr0)

theorem ofPoly_zero_poly : ofPoly n (0 : ℂ[X]) = 0 := by
  funext k; simp [ofPoly]

theorem rightLin_injective (hn : 1 ≤ n) {w : Fin (n + 1) → ℂ} (hw : w ⟨1, by omega⟩ ≠ 0) :
    Function.Injective (rightLin n w) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  have hW1 : (toPoly n (Function.update w 0 0)).coeff 1 ≠ 0 := by
    rw [coeff_toPoly, dif_pos (by omega), Function.update_of_ne (by simp [Fin.ext_iff])]
    simpa using hw
  have h0 : ofPoly n ((toPoly n a).comp (toPoly n (Function.update w 0 0))) = ofPoly n 0 := by
    rw [← jcomp_eq, ofPoly_zero_poly]; exact ha
  rw [ofPoly_eq_iff, sub_zero] at h0
  have h2 := dvd_of_dvd_comp (X_dvd_toPoly_update w) hW1 (n + 1) h0
  have h3 : ofPoly n (toPoly n a) = ofPoly n 0 := ofPoly_eq_iff.2 (by simpa using h2)
  rwa [ofPoly_toPoly, ofPoly_zero_poly] at h3

/-- Right composition with `w` (when `w₁ ≠ 0`) as a continuous linear automorphism. -/
noncomputable def rightEquiv (hn : 1 ≤ n) {w : Fin (n + 1) → ℂ} (hw : w ⟨1, by omega⟩ ≠ 0) :
    (Fin (n + 1) → ℂ) ≃L[ℂ] (Fin (n + 1) → ℂ) :=
  (LinearEquiv.ofInjectiveEndo _ (rightLin_injective hn hw)).toContinuousLinearEquiv

theorem rightEquiv_apply (hn : 1 ≤ n) {w : Fin (n + 1) → ℂ} (hw : w ⟨1, by omega⟩ ≠ 0)
    (a : Fin (n + 1) → ℂ) : rightEquiv hn hw a = jcomp n a w := rfl

theorem snoc_one (hn : 2 ≤ n) (u : Fin n → ℂ) (t : ℂ) :
    (Fin.snoc u t : Fin (n + 1) → ℂ) ⟨1, by omega⟩ = u ⟨1, by omega⟩ :=
  Fin.snoc_castSucc (α := fun _ => ℂ) (i := ⟨1, by omega⟩) t u

theorem init_one (hn : 2 ≤ n) (a : Fin (n + 1) → ℂ) : Fin.init a ⟨1, by omega⟩ = a ⟨1, by omega⟩ := rfl

end Toolkit

/-! ## Part 3: the open-fiber lemma, fiber constancy, and the commutator contradiction -/

section Generation

open Polynomial Topology Filter Metric Set

variable {n : ℕ}

/-- Hypotheses shared by the lemmas below: `S` is a jet semigroup containing the graph of `φ`
over the open set `Ω`, and the first-derivative coordinate does not vanish on `Ω`. -/
structure GraphData (n : ℕ) (S : Set (Fin (n + 1) → ℂ)) (φ : (Fin n → ℂ) → ℂ) (Ω : Set (Fin n → ℂ)) :
    Prop where
  two_le : 2 ≤ n
  closed : ∀ a ∈ S, ∀ b ∈ S, jcomp n a b ∈ S
  isOpen : IsOpen Ω
  diff : DifferentiableOn ℂ φ Ω
  mem : ∀ u ∈ Ω, (Fin.snoc u (φ u) : Fin (n + 1) → ℂ) ∈ S
  one_ne : ∀ u ∈ Ω, u ⟨1, by omega⟩ ≠ 0
  nonempty : Ω.Nonempty

theorem GraphData.sig_mem {S φ Ω} (G : GraphData n S φ Ω) {a : Fin (n + 1) → ℂ}
    (ha : Fin.init a ∈ Ω) : sig φ a ∈ S := G.mem _ ha

/-- If the fiber of `S` over the lower part of `w` contains an open set of top values, then `S`
has interior. -/
theorem GraphData.interior_of_fiber {S φ Ω} (G : GraphData n S φ Ω) {w : Fin (n + 1) → ℂ}
    (hw : w ⟨1, by have := G.two_le; omega⟩ ≠ 0) {V : Set ℂ} (hV : IsOpen V) (hVne : V.Nonempty)
    (hVS : ∀ ζ ∈ V, Function.update w (Fin.last n) ζ ∈ S) : (interior S).Nonempty := by
  have hn := G.two_le
  set e := rightEquiv (by omega) hw
  have he : ∀ y, e y = jcomp n y w := fun y => rfl
  set w1 := w ⟨1, by omega⟩
  let u : (Fin (n + 1) → ℂ) → Fin n → ℂ := fun x => Fin.init (e.symm x)
  let ζ : (Fin (n + 1) → ℂ) → ℂ := fun x => w (Fin.last n) +
    (e.symm x (Fin.last n) - φ (u x)) * w1 ^ n / e.symm x ⟨1, by omega⟩
  have hu : Continuous u := by
    have : Continuous (fun a : Fin (n + 1) → ℂ => Fin.init a) := by
      exact continuous_pi fun i => continuous_apply _
    exact this.comp e.symm.continuous
  set O₁ := u ⁻¹' Ω
  have hO₁ : IsOpen O₁ := G.isOpen.preimage hu
  have hζ : ContinuousOn ζ O₁ := by
    have h1 : ContinuousOn (fun x => φ (u x)) O₁ :=
      G.diff.continuousOn.comp hu.continuousOn (fun x hx => hx)
    have h2 : Continuous (fun x => e.symm x (Fin.last n)) :=
      (continuous_apply _).comp e.symm.continuous
    have h3 : Continuous (fun x => e.symm x ⟨1, by omega⟩) :=
      (continuous_apply _).comp e.symm.continuous
    refine continuousOn_const.add (((h2.continuousOn.sub h1).mul continuousOn_const).div
      h3.continuousOn fun x hx => ?_)
    exact G.one_ne _ hx
  set O := O₁ ∩ ζ ⁻¹' V
  have hO : IsOpen O := hζ.isOpen_inter_preimage hO₁ hV
  have hOS : O ⊆ S := by
    rintro x ⟨hx1, hx2⟩
    set y := e.symm x
    have hy1 : y ⟨1, by omega⟩ ≠ 0 := by
      exact G.one_ne _ hx1
    have hyx : jcomp n y w = x := by rw [← he]; exact e.apply_symm_apply x
    set a : Fin (n + 1) → ℂ := Fin.snoc (u x) (φ (u x))
    set b := Function.update w (Fin.last n) (ζ x)
    have ha : LowEq n a y := lowEq_iff_init.2 (by simp [a, u, y])
    have hb : LowEq n b w := lowEq_update_last _ _
    have hab : jcomp n a b = x := by
      refine eq_of_lowEq_last ((jcomp_lowEq ha hb).trans (hyx ▸ LowEq.refl _)) ?_
      have e1 := top_jcomp_sub (by omega) ha hb
      have hb1 : b ⟨1, by omega⟩ = w1 := by
        simp only [b, w1]
        rw [Function.update_of_ne]; simp [Fin.ext_iff]; omega
      rw [hb1, hyx] at e1
      have hal : a (Fin.last n) = φ (u x) := by simp [a]
      have hbl : b (Fin.last n) = ζ x := by simp [b]
      rw [hal, hbl] at e1
      have : (φ (u x) - y (Fin.last n)) * w1 ^ n + y ⟨1, by omega⟩ * (ζ x - w (Fin.last n)) = 0 := by
        change (φ (u x) - y (Fin.last n)) * w1 ^ n + y ⟨1, by omega⟩ * (w (Fin.last n) +
          (y (Fin.last n) - φ (u x)) * w1 ^ n / y ⟨1, by omega⟩ - w (Fin.last n)) = 0
        field_simp
        ring
      rw [this] at e1
      exact sub_eq_zero.1 e1
    rw [← hab]
    exact G.closed _ (G.mem _ hx1) _ (hVS _ hx2)
  obtain ⟨u0, hu0⟩ := G.nonempty
  obtain ⟨ζ0, hζ0⟩ := hVne
  have hu01 := G.one_ne _ hu0
  have hw1 : w1 ≠ 0 := hw
  set t0 := φ u0 + (ζ0 - w (Fin.last n)) * u0 ⟨1, by omega⟩ / w1 ^ n
  set y0 : Fin (n + 1) → ℂ := Fin.snoc u0 t0
  have hsy : e.symm (e y0) = y0 := e.symm_apply_apply y0
  have hux : u (e y0) = u0 := by simp only [u, hsy, y0, Fin.init_snoc]
  refine ⟨e y0, interior_maximal hOS hO ⟨?_, ?_⟩⟩
  · show u (e y0) ∈ Ω
    rw [hux]; exact hu0
  · show ζ (e y0) ∈ V
    have : ζ (e y0) = ζ0 := by
      simp only [ζ, hux, hsy, y0, Fin.snoc_last, snoc_one hn, t0]
      field_simp
      ring
    rw [this]; exact hζ0

/-- If `S` has empty interior, the top coordinate is constant along any holomorphic family in `S`
whose lower part is constant. -/
theorem GraphData.top_const {S φ Ω} (G : GraphData n S φ Ω) (hint : interior S = ∅) {D : Set ℂ}
    (hD : IsOpen D) (hDc : IsPreconnected D) {F : ℂ → Fin (n + 1) → ℂ} {s0 : ℂ} (hs0 : s0 ∈ D)
    (hFS : ∀ s ∈ D, F s ∈ S) (hFlow : ∀ s ∈ D, LowEq n (F s) (F s0))
    (hF1 : F s0 ⟨1, by have := G.two_le; omega⟩ ≠ 0)
    (hFd : DifferentiableOn ℂ (fun s => F s (Fin.last n)) D) :
    ∀ s ∈ D, F s (Fin.last n) = F s0 (Fin.last n) := by
  have han := hFd.analyticOnNhd hD
  rcases (han s0 hs0).eventually_constant_or_nhds_le_map_nhds with h | h
  · intro s hs
    exact han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hDc hs0 h hs
  · exfalso
    have hmem : (fun s => F s (Fin.last n)) '' D ∈ 𝓝 (F s0 (Fin.last n)) :=
      h (image_mem_map (hD.mem_nhds hs0))
    obtain ⟨V, hVsub, hVo, hfV⟩ := _root_.mem_nhds_iff.1 hmem
    have hne := G.interior_of_fiber hF1 hVo ⟨_, hfV⟩ (fun ζ hζ => by
      obtain ⟨s, hs, rfl⟩ := hVsub hζ
      have e : Function.update (F s0) (Fin.last n) (F s (Fin.last n)) = F s :=
        eq_of_lowEq_last ((lowEq_update_last _ _).trans (hFlow s hs).symm) (by simp)
      rw [e]; exact hFS s hs)
    rw [hint] at hne
    exact Set.not_nonempty_empty hne

/-- The parameter domain `{|s| < 2, |1 - s| < 2}`, containing `0` and `1`. -/
def D2 : Set ℂ := ball 0 2 ∩ ball 1 2

theorem D2_open : IsOpen D2 := isOpen_ball.inter isOpen_ball

theorem D2_preconn : IsPreconnected D2 := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected

theorem zero_mem_D2 : (0 : ℂ) ∈ D2 := ⟨by simp, by simp [dist_eq_norm]⟩

theorem one_mem_D2 : (1 : ℂ) ∈ D2 := ⟨by simp, by simp⟩

theorem norm_lt_of_mem_D2 {s : ℂ} (hs : s ∈ D2) : ‖s‖ < 2 ∧ ‖1 - s‖ < 2 := by
  obtain ⟨h1, h2⟩ := hs
  rw [mem_ball, dist_zero_right] at h1
  rw [mem_ball, dist_eq_norm, norm_sub_rev] at h2
  exact ⟨h1, h2⟩

/-- Moving a one-parameter family across a product does not change the top coordinate. -/
theorem GraphData.rel {S φ Ω} (G : GraphData n S φ Ω) (hint : interior S = ∅)
    {z : ℂ → Fin (n + 1) → ℂ} (hz : Differentiable ℂ z)
    (hlaw : ∀ s t, LowEq n (jcomp n (z s) (z t)) (z (s + t))) {c : ℂ} (hz0 : z 0 = idJ n c)
    {P Y : Fin (n + 1) → ℂ} (hY0 : Y 0 = c)
    (hin : ∀ s ∈ D2, Fin.init (jcomp n P (z s)) ∈ Ω ∧ Fin.init (jcomp n (z (1 - s)) Y) ∈ Ω) :
    jcomp n (sig φ P) (sig φ (jcomp n (z 1) Y)) (Fin.last n) =
      jcomp n (sig φ (jcomp n P (z 1))) (sig φ Y) (Fin.last n) := by
  have hn := G.two_le
  set F : ℂ → Fin (n + 1) → ℂ := fun s =>
    jcomp n (sig φ (jcomp n P (z s))) (sig φ (jcomp n (z (1 - s)) Y)) with hFdef
  have hlow : ∀ s, LowEq n (F s) (jcomp n P (jcomp n (z 1) Y)) := by
    intro s
    refine (jcomp_lowEq (lowEq_sig _ _) (lowEq_sig _ _)).trans ?_
    rw [← jcomp_assoc, jcomp_assoc (z s)]
    refine jcomp_lowEq (LowEq.refl _) (jcomp_lowEq ?_ (LowEq.refl _))
    have := hlaw s (1 - s)
    rwa [add_sub_cancel] at this
  have hF0 : F 0 = jcomp n (sig φ P) (sig φ (jcomp n (z 1) Y)) := by
    simp only [hFdef, hz0, jcomp_idJ_right, sub_zero]
  have hF1' : F 1 = jcomp n (sig φ (jcomp n P (z 1))) (sig φ Y) := by
    simp only [hFdef, sub_self, hz0, jcomp_idJ_left Y hY0]
  have h0 := hin 0 zero_mem_D2
  rw [hz0, jcomp_idJ_right, sub_zero] at h0
  have hA : DifferentiableOn ℂ (fun s => jcomp n P (z s)) D2 :=
    Differentiable.jcomp' (differentiableOn_const P) hz.differentiableOn
  have hB : DifferentiableOn ℂ (fun s => jcomp n (z (1 - s)) Y) D2 :=
    Differentiable.jcomp' (hz.comp (differentiable_const _ |>.sub differentiable_id)).differentiableOn
      (differentiableOn_const Y)
  have hFd : DifferentiableOn ℂ F D2 :=
    Differentiable.jcomp' (differentiableOn_sig G.isOpen G.diff hA (fun s hs => (hin s hs).1))
      (differentiableOn_sig G.isOpen G.diff hB (fun s hs => (hin s hs).2))
  have hF01 : F 0 ⟨1, by omega⟩ ≠ 0 := by
    rw [hF0, jcomp_one (by omega)]
    refine mul_ne_zero ?_ ?_
    · rw [lowEq_sig φ P ⟨1, by omega⟩ (by simp; omega)]; exact G.one_ne _ h0.1
    · rw [lowEq_sig φ _ ⟨1, by omega⟩ (by simp; omega)]; exact G.one_ne _ h0.2
  have key := G.top_const hint D2_open D2_preconn zero_mem_D2
    (fun s hs => G.closed _ (G.sig_mem (hin s hs).1) _ (G.sig_mem (hin s hs).2))
    (fun s _ => (hlow s).trans (hlow 0).symm) hF01 ((differentiableOn_pi.1 hFd) (Fin.last n))
    1 one_mem_D2
  rw [← hF0, ← hF1']
  exact key.symm

/-- The six points of the commutator argument lie in `Ω`. -/
def SixIn (n : ℕ) (Ω : Set (Fin n → ℂ)) (b0 : Fin (n + 1) → ℂ) (x y : ℂ) : Prop :=
  Fin.init (jcomp n b0 (mob n (b0 0) x)) ∈ Ω ∧
  Fin.init (jcomp n (mob n (b0 0) x) b0) ∈ Ω ∧
  Fin.init (jcomp n (mob n (b0 0) x) (jcomp n (hfam n (b0 0) y) b0)) ∈ Ω ∧
  Fin.init (jcomp n b0 (hfam n (b0 0) y)) ∈ Ω ∧
  Fin.init (jcomp n (hfam n (b0 0) y) b0) ∈ Ω ∧
  Fin.init (jcomp n (hfam n (b0 0) y) (jcomp n (mob n (b0 0) x) b0)) ∈ Ω

theorem exists_small (hn : 2 ≤ n) {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) {b0 : Fin (n + 1) → ℂ}
    (hb0 : Fin.init b0 ∈ Ω) :
    ∃ δ > 0, ∀ x y : ℂ, ‖x‖ < δ → ‖y‖ < δ → SixIn n Ω b0 x y := by
  have cm : Continuous (fun x => mob n (b0 0) x) := (differentiable_mob _).continuous
  have ch : Continuous (fun y => hfam n (b0 0) y) := (differentiable_hfam _).continuous
  have cj : Continuous (fun p : (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ) => jcomp n p.1 p.2) :=
    continuous_jcomp
  have hinit : Continuous (fun a : Fin (n + 1) → ℂ => Fin.init a) :=
    continuous_pi fun i => continuous_apply _
  have go : ∀ f : ℂ × ℂ → Fin (n + 1) → ℂ, Continuous f → f (0, 0) = b0 →
      ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℂ)), Fin.init (f p) ∈ Ω := by
    intro f hf h0
    refine (hinit.comp hf).continuousAt.eventually_mem ?_
    simp only [Function.comp_apply, h0]
    exact hΩ.mem_nhds hb0
  have hm0 : mob n (b0 0) 0 = idJ n (b0 0) := mob_zero hn _
  have hh0 : hfam n (b0 0) 0 = idJ n (b0 0) := hfam_zero _
  have hl : jcomp n (idJ n (b0 0)) b0 = b0 := jcomp_idJ_left b0 rfl
  have hr : jcomp n b0 (idJ n (b0 0)) = b0 := jcomp_idJ_right b0 _
  have cm' : Continuous (fun p : ℂ × ℂ => mob n (b0 0) p.1) := cm.comp continuous_fst
  have ch' : Continuous (fun p : ℂ × ℂ => hfam n (b0 0) p.2) := ch.comp continuous_snd
  have cb : Continuous (fun _ : ℂ × ℂ => b0) := continuous_const
  have e1 : ∀ᶠ p : ℂ × ℂ in 𝓝 ((0 : ℂ), (0 : ℂ)), Fin.init (jcomp n b0 (mob n (b0 0) p.1)) ∈ Ω :=
    go (fun p => jcomp n b0 (mob n (b0 0) p.1)) (Continuous.jcomp' cb cm') (by simp only [hm0, hr])
  have e2 : ∀ᶠ p : ℂ × ℂ in 𝓝 ((0 : ℂ), (0 : ℂ)), Fin.init (jcomp n (mob n (b0 0) p.1) b0) ∈ Ω :=
    go (fun p => jcomp n (mob n (b0 0) p.1) b0) (Continuous.jcomp' cm' cb) (by simp only [hm0, hl])
  have e3 : ∀ᶠ p : ℂ × ℂ in 𝓝 ((0 : ℂ), (0 : ℂ)),
      Fin.init (jcomp n (mob n (b0 0) p.1) (jcomp n (hfam n (b0 0) p.2) b0)) ∈ Ω :=
    go (fun p => jcomp n (mob n (b0 0) p.1) (jcomp n (hfam n (b0 0) p.2) b0))
      (Continuous.jcomp' cm' (Continuous.jcomp' ch' cb)) (by simp only [hm0, hh0, hl])
  have e4 : ∀ᶠ p : ℂ × ℂ in 𝓝 ((0 : ℂ), (0 : ℂ)), Fin.init (jcomp n b0 (hfam n (b0 0) p.2)) ∈ Ω :=
    go (fun p => jcomp n b0 (hfam n (b0 0) p.2)) (Continuous.jcomp' cb ch') (by simp only [hh0, hr])
  have e5 : ∀ᶠ p : ℂ × ℂ in 𝓝 ((0 : ℂ), (0 : ℂ)), Fin.init (jcomp n (hfam n (b0 0) p.2) b0) ∈ Ω :=
    go (fun p => jcomp n (hfam n (b0 0) p.2) b0) (Continuous.jcomp' ch' cb) (by simp only [hh0, hl])
  have e6 : ∀ᶠ p : ℂ × ℂ in 𝓝 ((0 : ℂ), (0 : ℂ)),
      Fin.init (jcomp n (hfam n (b0 0) p.2) (jcomp n (mob n (b0 0) p.1) b0)) ∈ Ω :=
    go (fun p => jcomp n (hfam n (b0 0) p.2) (jcomp n (mob n (b0 0) p.1) b0))
      (Continuous.jcomp' ch' (Continuous.jcomp' cm' cb)) (by simp only [hm0, hh0, hl])
  have hev : ∀ᶠ p : ℂ × ℂ in 𝓝 ((0 : ℂ), (0 : ℂ)), SixIn n Ω b0 p.1 p.2 := by
    filter_upwards [e1, e2, e3, e4, e5, e6] with p h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ, hδ, fun x y hx hy => @hδP (x, y) ?_⟩
  rw [Prod.dist_eq, dist_zero_right, dist_zero_right]
  exact max_lt hx hy

theorem exists_one_ne (hn : 2 ≤ n) {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ∃ u ∈ Ω, u ⟨1, by omega⟩ ≠ 0 := by
  obtain ⟨u, hu⟩ := hne
  by_cases h1 : u ⟨1, by omega⟩ = 0
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ u hu
    refine ⟨Function.update u ⟨1, by omega⟩ ((r / 2 : ℝ) : ℂ), hball ?_, ?_⟩
    · rw [mem_ball]
      refine lt_of_le_of_lt ((dist_pi_le_iff (by positivity)).2 fun j => ?_) (half_lt_self hr)
      by_cases hj : j = ⟨1, by omega⟩
      · subst hj
        rw [Function.update_self, h1, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity)]
      · rw [Function.update_of_ne hj, dist_self]; positivity
    · rw [Function.update_self]
      exact_mod_cast (by positivity : r / 2 ≠ 0)
  · exact ⟨u, hu, h1⟩

/-- The commutator contradiction from the four moving relations. -/
theorem false_of_rels {φ : (Fin n → ℂ) → ℂ} (hn : 4 ≤ n) {b0 : Fin (n + 1) → ℂ}
    (hb01 : b0 ⟨1, by omega⟩ ≠ 0) {c α : ℂ} (hα0 : α ≠ 0)
    (R1 : jcomp n (sig φ b0) (sig φ (jcomp n (mob n c α) b0)) (Fin.last n) =
      jcomp n (sig φ (jcomp n b0 (mob n c α))) (sig φ b0) (Fin.last n))
    (R2 : jcomp n (sig φ b0) (sig φ (jcomp n (mob n c α) (jcomp n (hfam n c α) b0))) (Fin.last n) =
      jcomp n (sig φ (jcomp n b0 (mob n c α))) (sig φ (jcomp n (hfam n c α) b0)) (Fin.last n))
    (R3 : jcomp n (sig φ b0) (sig φ (jcomp n (hfam n c α) b0)) (Fin.last n) =
      jcomp n (sig φ (jcomp n b0 (hfam n c α))) (sig φ b0) (Fin.last n))
    (R4 : jcomp n (sig φ b0) (sig φ (jcomp n (hfam n c α) (jcomp n (mob n c α) b0))) (Fin.last n) =
      jcomp n (sig φ (jcomp n b0 (hfam n c α))) (sig φ (jcomp n (mob n c α) b0)) (Fin.last n)) :
    False := by
  set g := mob n c α with hg
  set h := hfam n c α with hh
  set P := sig φ b0 with hP
  have hP1 : P ⟨1, by omega⟩ ≠ 0 := by
    rw [hP, lowEq_sig φ b0 ⟨1, by omega⟩ (by simp; omega)]; exact hb01
  obtain ⟨g', hg'g, hg'⟩ := exists_lift (by omega) hP1 (T := sig φ (jcomp n b0 g)) (g := g)
    ((lowEq_sig _ _).trans (jcomp_lowEq (lowEq_sig _ _).symm (LowEq.refl g)))
  obtain ⟨h', hh'h, hh'⟩ := exists_lift (by omega) hP1 (T := sig φ (jcomp n b0 h)) (g := h)
    ((lowEq_sig _ _).trans (jcomp_lowEq (lowEq_sig _ _).symm (LowEq.refl h)))
  have key : ∀ {x x' Y : Fin (n + 1) → ℂ}, LowEq n x' x → jcomp n P x' = sig φ (jcomp n b0 x) →
      jcomp n P (sig φ (jcomp n x Y)) (Fin.last n) =
        jcomp n (sig φ (jcomp n b0 x)) (sig φ Y) (Fin.last n) →
      sig φ (jcomp n x Y) = jcomp n x' (sig φ Y) := by
    intro x x' Y hx' hPx hR
    refine cancel_left (by omega) hP1 ?_ ?_
    · exact (lowEq_sig _ _).trans (jcomp_lowEq hx'.symm (lowEq_sig _ _).symm)
    · rw [jcomp_assoc, hPx, hR]
  have e_g0 := key hg'g hg' R1
  have e_gh := key hg'g hg' R2
  have e_h0 := key hh'h hh' R3
  have e_hg := key hh'h hh' R4
  have e3 : sig φ (jcomp n g (jcomp n h b0)) = sig φ (jcomp n h (jcomp n g b0)) := by
    refine sig_congr φ ?_
    rw [jcomp_assoc, jcomp_assoc]
    exact jcomp_lowEq (comm_lowEq hn c α α) (LowEq.refl _)
  have e4 : jcomp n (jcomp n g' h') P = jcomp n (jcomp n h' g') P := by
    calc jcomp n (jcomp n g' h') P = jcomp n g' (jcomp n h' P) := (jcomp_assoc _ _ _).symm
      _ = sig φ (jcomp n g (jcomp n h b0)) := by rw [← e_h0, ← e_gh]
      _ = sig φ (jcomp n h (jcomp n g b0)) := e3
      _ = jcomp n h' (jcomp n g' P) := by rw [e_hg, e_g0]
      _ = jcomp n (jcomp n h' g') P := jcomp_assoc _ _ _
  have hlowA : LowEq n (jcomp n g' h') (jcomp n h' g') :=
    (jcomp_lowEq hg'g hh'h).trans ((comm_lowEq hn c α α).trans (jcomp_lowEq hh'h hg'g).symm)
  have htop := cancel_right (by omega) hP1 hlowA (congrFun e4 (Fin.last n))
  have t1 := top_jcomp_sub (by omega) hg'g hh'h
  have t2 := top_jcomp_sub (by omega) hh'h hg'g
  have hg1 : g ⟨1, by omega⟩ = 1 := mob_one_coord (by omega) c α
  have hh1 : h ⟨1, by omega⟩ = 1 := hfam_one_coord (by omega) c α
  have hh'1 : h' ⟨1, by omega⟩ = 1 := by rw [hh'h ⟨1, by omega⟩ (by simp; omega)]; exact hh1
  have hg'1 : g' ⟨1, by omega⟩ = 1 := by rw [hg'g ⟨1, by omega⟩ (by simp; omega)]; exact hg1
  rw [hh'1, hg1, one_pow, mul_one, one_mul] at t1
  rw [hg'1, hh1, one_pow, mul_one, one_mul] at t2
  have ct := comm_top hn c α α
  have hzero : (n.factorial : ℂ) * (((3 : ℂ) - n) * α * α) = 0 := by
    rw [← ct]; linear_combination t2 - t1 + htop
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h3 : (3 : ℂ) - n ≠ 0 := by
    intro h3
    have : (n : ℂ) = 3 := by linear_combination -h3
    have : n = 3 := by exact_mod_cast this
    omega
  exact mul_ne_zero hf (mul_ne_zero (mul_ne_zero h3 hα0) hα0) hzero

/-- The commutator contradiction, given the base point and the smallness of the parameters. -/
theorem GraphData.false_of_small {S φ Ω} (G : GraphData n S φ Ω) (hn : 4 ≤ n) (hint : interior S = ∅)
    {b0 : Fin (n + 1) → ℂ} (hb0 : Fin.init b0 ∈ Ω) {δ : ℝ}
    (small : ∀ x y : ℂ, ‖x‖ < δ → ‖y‖ < δ → SixIn n Ω b0 x y) {α : ℂ} (hα0 : α ≠ 0)
    (hαδ : ‖α‖ < δ) (hsα : ∀ s ∈ D2, ‖s * α‖ < δ ∧ ‖(1 - s) * α‖ < δ) (hδ : 0 < δ) : False := by
  set c := b0 0 with hc
  have hb01 : b0 ⟨1, by omega⟩ ≠ 0 := G.one_ne _ hb0
  have hm0 : mob n c 0 = idJ n c := mob_zero (by omega) c
  have hh0 : hfam n c 0 = idJ n c := hfam_zero c
  have h0δ : ‖(0 : ℂ)‖ < δ := by simpa using hδ
  have hzg : Differentiable ℂ (fun s : ℂ => mob n c (s * α)) :=
    (differentiable_mob c).comp (differentiable_id.mul_const α)
  have hzh : Differentiable ℂ (fun s : ℂ => hfam n c (s * α)) :=
    (differentiable_hfam c).comp (differentiable_id.mul_const α)
  have lawg : ∀ s t : ℂ, LowEq n (jcomp n (mob n c (s * α)) (mob n c (t * α)))
      (mob n c ((s + t) * α)) :=
    fun s t => by rw [add_mul]; exact mob_law (by omega) c _ _
  have lawh : ∀ s t : ℂ, LowEq n (jcomp n (hfam n c (s * α)) (hfam n c (t * α)))
      (hfam n c ((s + t) * α)) :=
    fun s t => by rw [add_mul]; exact h_law hn c _ _
  have zg0 : (fun s : ℂ => mob n c (s * α)) 0 = idJ n c := by simp only [zero_mul, hm0]
  have zh0 : (fun s : ℂ => hfam n c (s * α)) 0 = idJ n c := by simp only [zero_mul, hh0]
  have hgY0 : (jcomp n (mob n c α) b0) 0 = c := by rw [jcomp_zero_coord, mob_zero_coord]
  have hhY0 : (jcomp n (hfam n c α) b0) 0 = c := by
    rw [jcomp_zero_coord, hfam_zero_coord (by omega)]
  have R1 := G.rel hint hzg lawg zg0 (P := b0) (Y := b0) hc.symm (fun s hs =>
    ⟨(small _ 0 (hsα s hs).1 h0δ).1, (small _ 0 (hsα s hs).2 h0δ).2.1⟩)
  have R2 := G.rel hint hzg lawg zg0 (P := b0) (Y := jcomp n (hfam n c α) b0) hhY0 (fun s hs =>
    ⟨(small _ α (hsα s hs).1 hαδ).1, (small _ α (hsα s hs).2 hαδ).2.2.1⟩)
  have R3 := G.rel hint hzh lawh zh0 (P := b0) (Y := b0) hc.symm (fun s hs =>
    ⟨(small 0 _ h0δ (hsα s hs).1).2.2.2.1, (small 0 _ h0δ (hsα s hs).2).2.2.2.2.1⟩)
  have R4 := G.rel hint hzh lawh zh0 (P := b0) (Y := jcomp n (mob n c α) b0) hgY0 (fun s hs =>
    ⟨(small α _ hαδ (hsα s hs).1).2.2.2.1, (small α _ hαδ (hsα s hs).2).2.2.2.2.2⟩)
  simp only [one_mul] at R1 R2 R3 R4
  exact false_of_rels hn hb01 hα0 R1 R2 R3 R4

/-- **C2, graph form.** For `n ≥ 4`, a jet semigroup containing the graph of a holomorphic function
over a nonempty open set of lower parts has nonempty interior. -/
theorem generation_of_graph (hn : 4 ≤ n) {S : Set (Fin (n + 1) → ℂ)}
    (hS : ∀ a ∈ S, ∀ b ∈ S, jcomp n a b ∈ S) {φ : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hΩ : IsOpen Ω) (hφ : DifferentiableOn ℂ φ Ω)
    (hΩS : ∀ u ∈ Ω, (Fin.snoc u (φ u) : Fin (n + 1) → ℂ) ∈ S) (hne : Ω.Nonempty) :
    (interior S).Nonempty := by
  by_contra hint
  rw [Set.not_nonempty_iff_eq_empty] at hint
  obtain ⟨u0, hu0, hu01⟩ := exists_one_ne (by omega) hΩ hne
  set Ω' := Ω ∩ {u : Fin n → ℂ | u ⟨1, by omega⟩ ≠ 0} with hΩ'
  have G : GraphData n S φ Ω' :=
    ⟨by omega, hS, hΩ.inter (isOpen_ne_fun (continuous_apply _) continuous_const),
      hφ.mono inter_subset_left, fun u hu => hΩS u hu.1, fun u hu => hu.2, ⟨u0, hu0, hu01⟩⟩
  set b0 : Fin (n + 1) → ℂ := Fin.snoc u0 0 with hb0def
  have hb0 : Fin.init b0 ∈ Ω' := by rw [hb0def, Fin.init_snoc]; exact ⟨hu0, hu01⟩
  obtain ⟨δ, hδ, small⟩ := exists_small (by omega) G.isOpen hb0
  set α : ℂ := ((δ / 2 : ℝ) : ℂ) with hαdef
  have hαn : ‖α‖ = δ / 2 := by
    rw [hαdef, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hα0 : α ≠ 0 := by
    intro h; rw [h, norm_zero] at hαn; linarith
  have hαδ : ‖α‖ < δ := by rw [hαn]; linarith
  have hsα : ∀ s ∈ D2, ‖s * α‖ < δ ∧ ‖(1 - s) * α‖ < δ := by
    intro s hs
    obtain ⟨h1, h2⟩ := norm_lt_of_mem_D2 hs
    rw [norm_mul, norm_mul, hαn]
    constructor <;> nlinarith [norm_nonneg s, norm_nonneg (1 - s)]
  exact G.false_of_small hn hint hb0 small hα0 hαδ hsα hδ

end Generation

/-! ## Part 4: a regular point gives a holomorphic graph (inverse function theorem); C2 -/

section Graph

open MvPolynomial Set

variable {n : ℕ}

/-- `x` with its last coordinate replaced by `Q x`. -/
noncomputable def lastQ (Q : MvPolynomial (Fin (n + 1)) ℂ) (x : Fin (n + 1) → ℂ) :
    Fin (n + 1) → ℂ :=
  Function.update x (Fin.last n) (eval x Q)

theorem contDiff_lastQ (Q : MvPolynomial (Fin (n + 1)) ℂ) {k : WithTop ℕ∞} :
    ContDiff ℂ k (lastQ Q) := by
  rw [contDiff_pi]
  intro j
  by_cases hj : j = Fin.last n
  · subst hj; simp only [lastQ, Function.update_self]; exact contDiff_eval Q
  · simp only [lastQ, Function.update_of_ne hj]; exact contDiff_apply ℂ ℂ j

theorem differentiable_evalQ (Q : MvPolynomial (Fin (n + 1)) ℂ) :
    Differentiable ℂ (fun y : Fin (n + 1) → ℂ => eval y Q) :=
  (contDiff_eval Q (k := 1)).differentiable one_ne_zero

/-- The derivative of `lastQ Q` at `x`. -/
noncomputable def lastQLin (Q : MvPolynomial (Fin (n + 1)) ℂ) (x : Fin (n + 1) → ℂ) :
    (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) where
  toFun v := Function.update v (Fin.last n) (fderiv ℂ (fun y => eval y Q) x v)
  map_add' v w := by
    funext j
    by_cases hj : j = Fin.last n
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  map_smul' r v := by
    funext j
    by_cases hj : j = Fin.last n
    · subst hj; simp
    · simp [Function.update_of_ne hj]

theorem hasFDerivAt_lastQ (Q : MvPolynomial (Fin (n + 1)) ℂ) (x : Fin (n + 1) → ℂ) :
    HasFDerivAt (lastQ Q) (LinearMap.toContinuousLinearMap (lastQLin Q x)) x := by
  rw [hasFDerivAt_pi']
  intro j
  by_cases hj : j = Fin.last n
  · subst hj
    have e : (fun y => lastQ Q y (Fin.last n)) = fun y => eval y Q := by
      funext y; simp [lastQ]
    rw [e]
    refine ((differentiable_evalQ Q) x).hasFDerivAt.congr_fderiv ?_
    ext v
    simp [lastQLin]
  · have e : (fun y => lastQ Q y j) = fun y => y j := by
      funext y; simp [lastQ, Function.update_of_ne hj]
    rw [e]
    refine (hasFDerivAt_apply j x).congr_fderiv ?_
    ext v
    simp [lastQLin, Function.update_of_ne hj]

theorem fderiv_evalQ_single (Q : MvPolynomial (Fin (n + 1)) ℂ) (x : Fin (n + 1) → ℂ) :
    fderiv ℂ (fun y => eval y Q) x (Pi.single (Fin.last n) 1) = eval x (pderiv (Fin.last n) Q) := by
  have hY : HasDerivAt (fun t : ℂ => x + t • Pi.single (Fin.last n) (1 : ℂ))
      (Pi.single (Fin.last n) 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single (Fin.last n) (1 : ℂ))).const_add x
  have h1 := hasDerivAt_eval_comp Q hY
  have hx : x + (0 : ℂ) • Pi.single (Fin.last n) (1 : ℂ) = x := by simp
  have hq : HasFDerivAt (fun y => eval y Q) (fderiv ℂ (fun y => eval y Q) x)
      (x + (0 : ℂ) • Pi.single (Fin.last n) (1 : ℂ)) := by
    rw [hx]; exact ((differentiable_evalQ Q) x).hasFDerivAt
  have h2 := hq.comp_hasDerivAt (0 : ℂ) hY
  rw [h2.unique h1]
  simp [Pi.single_apply]

theorem lastQLin_injective (Q : MvPolynomial (Fin (n + 1)) ℂ) {x : Fin (n + 1) → ℂ}
    (hx : eval x (pderiv (Fin.last n) Q) ≠ 0) : Function.Injective (lastQLin Q x) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have hcomp : ∀ j, (Function.update v (Fin.last n) (fderiv ℂ (fun y => eval y Q) x v)) j = 0 :=
    fun j => congrFun hv j
  have hlow : ∀ j, j ≠ Fin.last n → v j = 0 := fun j hj => by
    have := hcomp j; rwa [Function.update_of_ne hj] at this
  have hv' : v = v (Fin.last n) • Pi.single (Fin.last n) (1 : ℂ) := by
    funext j
    by_cases hj : j = Fin.last n
    · subst hj; simp
    · simp [hlow j hj, Pi.single_apply, hj]
  have hD : fderiv ℂ (fun y => eval y Q) x v = 0 := by
    have := hcomp (Fin.last n); rwa [Function.update_self] at this
  rw [hv', map_smul, fderiv_evalQ_single, smul_eq_mul] at hD
  have h0 : v (Fin.last n) = 0 := (mul_eq_zero.1 hD).resolve_right hx
  rw [hv', h0, zero_smul]

/-- The derivative of `lastQ Q` as a continuous linear automorphism, where `∂Q/∂yₙ ≠ 0`. -/
noncomputable def lastQEquiv (Q : MvPolynomial (Fin (n + 1)) ℂ) {x : Fin (n + 1) → ℂ}
    (hx : eval x (pderiv (Fin.last n) Q) ≠ 0) : (Fin (n + 1) → ℂ) ≃L[ℂ] (Fin (n + 1) → ℂ) :=
  (LinearEquiv.ofInjectiveEndo _ (lastQLin_injective Q hx)).toContinuousLinearEquiv

theorem hasFDerivAt_lastQEquiv (Q : MvPolynomial (Fin (n + 1)) ℂ) {x : Fin (n + 1) → ℂ}
    (hx : eval x (pderiv (Fin.last n) Q) ≠ 0) :
    HasFDerivAt (lastQ Q) ((lastQEquiv Q hx : (Fin (n + 1) → ℂ) →L[ℂ] (Fin (n + 1) → ℂ))) x :=
  (hasFDerivAt_lastQ Q x).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)

theorem continuous_snoc0 : Continuous (fun u : Fin n → ℂ => (Fin.snoc u 0 : Fin (n + 1) → ℂ)) := by
  refine continuous_pi fun j => ?_
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [Fin.snoc_last]; exact continuous_const
  · simp only [Fin.snoc_castSucc]; exact continuous_apply i

theorem differentiable_snoc0 :
    Differentiable ℂ (fun u : Fin n → ℂ => (Fin.snoc u 0 : Fin (n + 1) → ℂ)) := by
  rw [differentiable_pi]
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [Fin.snoc_last]; exact differentiable_const _
  · simp only [Fin.snoc_castSucc]; exact differentiable_apply i

/-- Near a regular point, `{Q = 0}` is the graph of a holomorphic function of the lower
coordinates, and every point of that graph is regular. -/
theorem exists_graph (Q : MvPolynomial (Fin (n + 1)) ℂ) {p : Fin (n + 1) → ℂ}
    (hp : p ∈ regPts n Q) :
    ∃ (Ω : Set (Fin n → ℂ)) (φ : (Fin n → ℂ) → ℂ), IsOpen Ω ∧ Ω.Nonempty ∧
      DifferentiableOn ℂ φ Ω ∧ ∀ u ∈ Ω, (Fin.snoc u (φ u) : Fin (n + 1) → ℂ) ∈ regPts n Q := by
  set U := {x : Fin (n + 1) → ℂ | eval x (pderiv (Fin.last n) Q) ≠ 0} with hUdef
  have hU : IsOpen U := isOpen_ne_fun (contDiff_eval _ (k := 0)).continuous continuous_const
  have hcd : ContDiffAt ℂ ⊤ (lastQ Q) p := (contDiff_lastQ Q).contDiffAt
  set f := (hcd.toOpenPartialHomeomorph (lastQ Q) (hasFDerivAt_lastQEquiv Q hp.2)
    (by simp)).restrOpen U hU with hfdef
  have hfcoe : (f : (Fin (n + 1) → ℂ) → Fin (n + 1) → ℂ) = lastQ Q := rfl
  have hpS : p ∈ f.source := ⟨hcd.mem_toOpenPartialHomeomorph_source _ _, hp.2⟩
  have hsrcU : f.source ⊆ U := fun x hx => hx.2
  set Ω := (fun u : Fin n → ℂ => (Fin.snoc u 0 : Fin (n + 1) → ℂ)) ⁻¹' f.target with hΩdef
  have hΩ : IsOpen Ω := f.open_target.preimage continuous_snoc0
  have hlastQ : ∀ x, Fin.init (lastQ Q x) = Fin.init x := fun x => by
    funext i; simp [lastQ, Fin.init, Function.update_of_ne (Fin.castSucc_lt_last i).ne]
  have hpΩ : Fin.init p ∈ Ω := by
    show (Fin.snoc (Fin.init p) 0 : Fin (n + 1) → ℂ) ∈ f.target
    have : (Fin.snoc (Fin.init p) 0 : Fin (n + 1) → ℂ) = f p := by
      rw [hfcoe, ← Fin.snoc_init_self (lastQ Q p), hlastQ]
      simp [lastQ, hp.1]
    rw [this]; exact f.map_source hpS
  set φ : (Fin n → ℂ) → ℂ := fun u => f.symm (Fin.snoc u 0) (Fin.last n) with hφdef
  have key : ∀ u ∈ Ω, f.symm (Fin.snoc u 0) = Fin.snoc u (φ u) ∧
      f.symm (Fin.snoc u 0) ∈ f.source ∧ eval (f.symm (Fin.snoc u 0)) Q = 0 := by
    intro u hu
    set x := f.symm (Fin.snoc u 0)
    have hx : x ∈ f.source := f.map_target hu
    have hfx : lastQ Q x = Fin.snoc u 0 := f.right_inv hu
    have hix : Fin.init x = u := by rw [← hlastQ, hfx, Fin.init_snoc]
    refine ⟨?_, hx, ?_⟩
    · rw [← Fin.snoc_init_self x, hix]
    · have := congrFun hfx (Fin.last n)
      simpa [lastQ] using this
  refine ⟨Ω, φ, hΩ, ⟨_, hpΩ⟩, ?_, fun u hu => ?_⟩
  · intro u hu
    obtain ⟨-, hxs, -⟩ := key u hu
    have hxU := hsrcU hxs
    have hsymm : ContDiffAt ℂ ⊤ f.symm (Fin.snoc u 0) :=
      f.contDiffAt_symm hu (hasFDerivAt_lastQEquiv Q hxU) (contDiff_lastQ Q).contDiffAt
    have h1 : DifferentiableAt ℂ (fun v : Fin n → ℂ => f.symm (Fin.snoc v 0)) u :=
      (hsymm.differentiableAt (by simp)).comp u (differentiable_snoc0 u)
    exact ((differentiableAt_pi.1 h1) (Fin.last n)).differentiableWithinAt
  · obtain ⟨h1, hxs, h3⟩ := key u hu
    rw [← h1]
    exact ⟨h3, hsrcU hxs⟩

end Graph

theorem generationHyp : GenerationHyp := by
  intro n hn Q ⟨p, hp⟩ S hS hreg
  obtain ⟨Ω, φ, hΩ, hne, hφ, hgr⟩ := exists_graph Q hp
  exact generation_of_graph hn hS hΩ hφ (fun u hu => hreg (hgr u hu)) hne

/-- **The disproof**: no autonomous polynomial ODE of order `n ≥ 4` that involves `y⁽ⁿ⁾` has
solutions closed under composition. -/
theorem disproof_main : ¬ Main := disproof_of_C2 generationHyp

end OMA.D_mse_4968637

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_4968637.main) :=
  OMA.D_mse_4968637.disproof_main
