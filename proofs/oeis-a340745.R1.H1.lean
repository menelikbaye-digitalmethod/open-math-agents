import OMAReductions.R_oeis_a340745_R1

/-!
# Proof of `oeis-a340745.R1.H1`

We control the asymptotic constant and quadratic error along `inverseOrbit` by introducing the
monotone increasing sequence `g k = track k - x k / 2` and the monotone decreasing sequence
`h k = track k - x k / 2 + (x k)^2 / 3`, where `x k = inverseOrbit k`. Their step differences
reduce to two elementary one-variable inequalities proved via monotonicity from derivatives.
-/

open Filter Set OMA.S_oeis_a340745 OMA.R_oeis_a340745_R1
open scoped Topology

private noncomputable def phi (y : ℝ) : ℝ :=
  y / (1 + y) - Real.log (1 + y) + y ^ 2 / 2

private noncomputable def psi (y : ℝ) : ℝ :=
  phi y - 2 * y ^ 3 / 3 - y ^ 4 / 3

private lemma hasDerivAt_phi {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt phi (x ^ 2 * (2 + x) / (1 + x) ^ 2) x := by
  have h1x : 1 + x ≠ 0 := by linarith
  have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x :=
    ((hasDerivAt_const (c := (1 : ℝ)) (x := x)).fun_add (hasDerivAt_id' x)).congr_deriv (by ring)
  have hdiv : HasDerivAt (fun y : ℝ => y / (1 + y)) (1 / (1 + x) ^ 2) x :=
    ((hasDerivAt_id' x).fun_div h1 h1x).congr_deriv (by ring)
  have hlog : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x :=
    h1.log h1x
  exact ((hdiv.fun_sub hlog).fun_add ((hasDerivAt_pow 2 x).div_const (2 : ℝ))).congr_deriv <| by
    norm_num
    field_simp
    ring

private lemma hasDerivAt_psi {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt psi (-(x ^ 3 * (13 + 14 * x + 4 * x ^ 2) / (3 * (1 + x) ^ 2))) x := by
  have : 0 < 1 + x := by linarith
  let h3 := ((hasDerivAt_pow 3 x).const_mul (2 : ℝ)).div_const (3 : ℝ)
  let h4 := (hasDerivAt_pow 4 x).div_const (3 : ℝ)
  exact (((hasDerivAt_phi hx).fun_sub h3).fun_sub h4).congr_deriv <| by
    norm_num
    field_simp
    ring

private lemma phi_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ phi y := by
  have hmono : MonotoneOn phi (Ici (0 : ℝ)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
      (fun x hx => (hasDerivAt_phi hx).continuousAt.continuousWithinAt)
      (fun x hx => (hasDerivAt_phi (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => by have hx0 : 0 ≤ x := interior_subset hx; positivity)
  have h0 : (0 : ℝ) ∈ Ici (0 : ℝ) := by simp
  have hy' : y ∈ Ici (0 : ℝ) := by simpa using hy
  have hle : phi 0 ≤ phi y := hmono h0 hy' hy
  simpa [phi] using hle

private lemma psi_nonpos {y : ℝ} (hy : 0 ≤ y) : psi y ≤ 0 := by
  have hanti : AntitoneOn psi (Ici (0 : ℝ)) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0 : ℝ))
      (fun x hx => (hasDerivAt_psi hx).continuousAt.continuousWithinAt)
      (fun x hx => (hasDerivAt_psi (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => by
        have hx0 : 0 ≤ x := interior_subset hx
        exact neg_nonpos.mpr (by positivity))
  have h0 : (0 : ℝ) ∈ Ici (0 : ℝ) := by simp
  have hy' : y ∈ Ici (0 : ℝ) := by simpa using hy
  have hle : psi y ≤ psi 0 := hanti h0 hy' hy
  simpa [psi, phi] using hle

theorem OMA.solution : OMA.R_oeis_a340745_R1.H1 := by
  dsimp only [OMA.R_oeis_a340745_R1.H1]
  let x : ℕ → ℝ := inverseOrbit
  let track : ℕ → ℝ := fun k => (k : ℝ) - 1 / x k + Real.log (x k)
  let g : ℕ → ℝ := fun k => track k - x k / 2
  let h : ℕ → ℝ := fun k => g k + x k ^ 2 / 3
  have hg_step : ∀ k : ℕ, g (k + 1) - g k = phi (x (k + 1)) := by
    intro k
    have hy : 0 < x (k + 1) := orbit_pos (k + 1)
    have h1y : 0 < 1 + x (k + 1) := by linarith
    have hstep : x k = x (k + 1) * (1 + x (k + 1)) := by
      dsimp only [x]
      rw [← orbit_step k]
      ring
    have hlog : Real.log (x k) = Real.log (x (k + 1)) + Real.log (1 + x (k + 1)) := by
      rw [hstep, Real.log_mul hy.ne' h1y.ne']
    dsimp only [g, track, phi]
    rw [hlog, hstep]
    push_cast
    field_simp
    ring
  have hh_step : ∀ k : ℕ, h (k + 1) - h k = psi (x (k + 1)) := by
    intro k
    have hstep : x k = x (k + 1) + x (k + 1) ^ 2 := by
      dsimp only [x]
      exact (orbit_step k).symm
    have hdiff : h (k + 1) - h k =
        (g (k + 1) - g k) + (x (k + 1) ^ 2 - (x (k + 1) + x (k + 1) ^ 2) ^ 2) / 3 := by
      dsimp only [h]
      rw [hstep]
      ring
    rw [hdiff, hg_step k]
    dsimp only [psi]
    ring
  have hg_mono : Monotone g :=
    monotone_nat_of_le_succ fun k => by
      have h0 : 0 ≤ phi (x (k + 1)) := phi_nonneg (orbit_pos (k + 1)).le
      linarith [hg_step k]
  have hh_anti : Antitone h :=
    antitone_nat_of_succ_le fun k => by
      have h0 : psi (x (k + 1)) ≤ 0 := psi_nonpos (orbit_pos (k + 1)).le
      linarith [hh_step k]
  have hgh : ∀ k : ℕ, g k ≤ h k := fun k => by
    dsimp only [h]
    linarith [sq_nonneg (x k)]
  have hg_bdd : BddAbove (range g) := ⟨h 0, by
    rintro _ ⟨k, rfl⟩
    exact (hgh k).trans (hh_anti (Nat.zero_le k))⟩
  have hh_bdd : BddBelow (range h) := ⟨g 0, by
    rintro _ ⟨k, rfl⟩
    exact (hg_mono (Nat.zero_le k)).trans (hgh k)⟩
  let c : ℝ := ⨆ k, g k
  have hg_tend : Tendsto g atTop (𝓝 c) := tendsto_atTop_ciSup hg_mono hg_bdd
  have hx_tend : Tendsto x atTop (𝓝 0) := orbit_tends_to_zero
  have htrack_tend : Tendsto track atTop (𝓝 c) := by
    have h1 : Tendsto (fun k => g k + x k / 2) atTop (𝓝 (c + 0 / 2)) :=
      hg_tend.add (hx_tend.div_const 2)
    rw [zero_div, add_zero] at h1
    exact h1.congr fun k => by dsimp only [g]; ring
  have hh_tend_c : Tendsto h atTop (𝓝 c) := by
    have h1 : Tendsto (fun k => g k + x k ^ 2 / 3) atTop (𝓝 (c + 0 ^ 2 / 3)) :=
      hg_tend.add ((hx_tend.pow 2).div_const 3)
    simpa [h] using h1
  have hh_tend_inf : Tendsto h atTop (𝓝 (⨅ k, h k)) := tendsto_atTop_ciInf hh_anti hh_bdd
  have hinf_eq : (⨅ k, h k) = c := tendsto_nhds_unique hh_tend_inf hh_tend_c
  refine ⟨c, htrack_tend, fun k => ?_⟩
  have hupper : g k ≤ c := le_ciSup hg_bdd k
  have hlower : c ≤ h k := hinf_eq ▸ ciInf_le hh_bdd k
  dsimp only [g, h, track, x] at hupper hlower
  constructor <;> linarith
