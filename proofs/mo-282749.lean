import OMAStatements.S_mo_282749

namespace TwoTimescaleExample

open Filter Topology OMA.S_mo_282749

/-- A sufficient condition for convergence of the exact minimization step
in the first part of the source question. -/
lemma exact_minimization_of_contraction {n : ℕ} (F : Space n → Space n → ℝ)
    (m : Space n → Space n) (hmin : ∀ x y, F (m y) y ≤ F x y)
    {K : NNReal} (hc : ContractingWith K m) (y₀ : Space n) :
    ∃ θ, grad₁ F θ θ = 0 ∧ Tendsto (fun t : ℕ => m^[t] y₀) atTop (𝓝 θ) := by
  let θ := hc.fixedPoint m
  have hfix : m θ = θ := hc.fixedPoint_isFixedPt
  refine ⟨θ, ?_, hc.tendsto_iterate_fixedPoint y₀⟩
  ext i
  apply IsLocalMin.deriv_eq_zero
  apply Filter.Eventually.of_forall
  intro t
  simpa [hfix] using hmin (θ + Pi.single i t) θ

def phi (s : ℝ) : ℝ := s ^ 2 * ((s - 2) ^ 2 + 1)

def cost (x y : Space 1) : ℝ := phi (x 0 + y 0)

lemma phi_nonneg (s : ℝ) : 0 ≤ phi s := by unfold phi; positivity

lemma minimizer (x y : Space 1) : cost x y = 0 ↔ x = -y := by
  have hp : 0 < (x 0 + y 0 - 2) ^ 2 + 1 := by positivity
  constructor
  · intro h
    unfold cost phi at h
    have hz := (mul_eq_zero.mp h).resolve_right hp.ne'
    ext i
    fin_cases i
    change x 0 = -(y 0)
    nlinarith
  · rintro rfl
    simp [cost, phi]

lemma nonconvex : ¬ ConvexOn ℝ Set.univ (fun x : Space 1 => cost x 0) := by
  intro h
  have hm := h.2 (Set.mem_univ (fun _ : Fin 1 => (1/2 : ℝ)))
    (Set.mem_univ (fun _ : Fin 1 => (3/2 : ℝ)))
    (show (0 : ℝ) ≤ 1/2 by norm_num) (show (0 : ℝ) ≤ 1/2 by norm_num)
    (show (1/2 : ℝ) + 1/2 = 1 by norm_num)
  norm_num [cost, phi, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hm

lemma grad (x y : Space 1) : grad₁ cost x y 0 =
    2 * (x 0 + y 0) * (2 * (x 0 + y 0 - 3 / 2) ^ 2 + 1 / 2) := by
  simp (disch := fun_prop) [grad₁, cost, phi, Pi.add_apply,
    deriv_fun_mul, deriv_fun_pow, deriv_fun_add, deriv_fun_sub]
  ring

lemma grad_pos (x y : Space 1) (hs : 0 < x 0 + y 0) : 0 < grad₁ cost x y 0 := by
  rw [grad]
  exact mul_pos (by linarith) (by positivity)

def initial : Space 1 × Space 1 := (fun _ => 1, fun _ => 1)

lemma lower (α β : ℕ → ℝ) (ha : ∀ t, 0 < α t) (hb : ∀ t, 0 < β t)
    (hb1 : ∀ t, β t ≤ 1) (t : ℕ) :
    1 ≤ (iterate cost α β initial t).1 0 ∧ 1 ≤ (iterate cost α β initial t).2 0 := by
  induction t with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ t ih =>
    let x := (iterate cost α β initial t).1
    let y := (iterate cost α β initial t).2
    change 1 ≤ x 0 ∧ 1 ≤ y 0 at ih
    change 1 ≤ x 0 + α t * grad₁ cost x y 0 ∧ 1 ≤ (1-β t) * y 0 + β t * x 0
    obtain ⟨hx, hy⟩ := ih
    refine ⟨by linarith [mul_pos (ha t) (grad_pos x y (by linarith))], ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr (hb1 t)) (sub_nonneg.mpr hy),
               mul_nonneg (hb t).le (sub_nonneg.mpr hx)]

end TwoTimescaleExample

open Filter Topology OMA.S_mo_282749 TwoTimescaleExample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_282749.main) := by
  intro h
  let β : ℕ → ℝ := fun t => 1 / ((t : ℝ) + 1)
  have hb (t : ℕ) : 0 < β t := by dsimp [β]; positivity
  have hb1 (t : ℕ) : β t ≤ 1 := by
    dsimp [β]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) t]
  have nc₂ : ¬ ConvexOn ℝ Set.univ (cost 0) := by
    change ¬ ConvexOn ℝ Set.univ (fun y : Space 1 => phi ((0 : Space 1) 0 + y 0))
    simpa [cost] using nonconvex
  obtain ⟨θ, hθ, hlim⟩ := h 1 (by decide) cost (fun x y => phi_nonneg _)
    (fun hn => nonconvex (hn 0)) (fun hn => nc₂ (hn 0))
    (fun y => by unfold cost phi; fun_prop) (fun _ => 1) β (fun _ => zero_lt_one) hb
    (by simpa [β] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))) initial
  have lim : Tendsto (fun t => (iterate cost (fun _ => 1) β initial t).1 0)
      atTop (𝓝 (θ 0)) := (tendsto_pi_nhds.mp ((continuous_fst.tendsto (θ, θ)).comp hlim)) 0
  have ht : 1 ≤ θ 0 := ge_of_tendsto lim (Eventually.of_forall fun t =>
    (lower _ β (fun _ => zero_lt_one) hb hb1 t).1)
  have hg := congrFun hθ (0 : Fin 1)
  exact (grad_pos θ θ (by linarith)).ne' hg
