import OMAStatements.S_mo_481027

/-!
The logarithmic increment has difference quotients between zero and one.
Thus subtracting the corresponding multiple of a unit vector gives a
nonexpansive Euclidean map. Averaging the client maps preserves this
property. Comparing the orbit to a point at distance proportional to the
square root of time on a separating ray bounds its norm. Its successive
increments have nonincreasing norm and lie in a common cone. Projecting
onto the separating ray controls each current scalar increment by the
average progress to date. The scalar equation then bounds each original
coordinate, also for the initial times when an increment may still be large.
-/

namespace OMA.LambertProof

open OMA.S_mo_481027
open Real

private noncomputable def h (s q : ℝ) := q + (exp q - 1) * exp (-s)

private theorem h_strict (s : ℝ) : StrictMono (h s) := by
  intro u v huv
  unfold h
  exact add_lt_add_of_lt_of_le huv (mul_le_mul_of_nonneg_right
    (sub_le_sub_right (exp_le_exp.mpr huv.le) _) (exp_pos _).le)

theorem step_spec {η : ℝ} (hη : 0 ≤ η) (s : ℝ) :
    logIncrement η s + (exp (logIncrement η s) - 1) * exp (-s) = η := by
  change h s (Function.invFun (h s) η) = η
  apply Function.invFun_eq
  have hc : Continuous (h s) := by unfold h; fun_prop
  have he : 0 ≤ exp η - 1 := by linarith [add_one_le_exp η]
  obtain ⟨u, _, hu⟩ := intermediate_value_Icc hη hc.continuousOn
    (show η ∈ Set.Icc (h s 0) (h s η) from ⟨by simpa [h] using hη,
      by unfold h; linarith [mul_nonneg he (exp_pos (-s)).le]⟩)
  exact ⟨u, hu⟩

theorem step_nonneg {η : ℝ} (hη : 0 ≤ η) (s : ℝ) : 0 ≤ logIncrement η s := by
  apply (h_strict s).le_iff_le.mp
  simpa [h, step_spec hη s] using hη

theorem step_le_exp {η : ℝ} (hη : 0 ≤ η) (s : ℝ) :
    logIncrement η s ≤ η * exp s := by
  have hq := step_nonneg hη s
  have eq := step_spec hη s
  have hi := add_one_le_exp (logIncrement η s)
  have hb : logIncrement η s * exp (-s) ≤ η := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (exp_pos (-s)).le]
  have ht := mul_le_mul_of_nonneg_right hb (exp_pos s).le
  simpa [mul_assoc, ← exp_add] using ht

theorem step_slopes {η s u : ℝ} (hη : 0 ≤ η) (hsu : s ≤ u) :
    logIncrement η s ≤ logIncrement η u ∧
    logIncrement η u - logIncrement η s ≤ u - s := by
  let q := logIncrement η s
  have hq : 0 ≤ q := step_nonneg hη s
  have eqs : h s q = η := step_spec hη s
  have equ : h u (logIncrement η u) = η := step_spec hη u
  have hneg : exp (-u) ≤ exp (-s) := exp_le_exp.mpr (neg_le_neg hsu)
  have hexp : 0 ≤ exp q - 1 := by linarith [add_one_le_exp q]
  constructor
  · apply (h_strict u).le_iff_le.mp
    change h u q ≤ h u (logIncrement η u)
    rw [equ]
    exact le_trans (show h u q ≤ h s q from by
      unfold h; linarith [mul_le_mul_of_nonneg_left hneg hexp]) eqs.le
  · suffices logIncrement η u ≤ q + (u - s) by dsimp [q] at this; linarith
    apply (h_strict u).le_iff_le.mp
    rw [equ, ← eqs]
    have eq : exp (q + (u-s)) * exp (-u) = exp q * exp (-s) := by
      rw [← exp_add, ← exp_add]
      congr 1
      ring
    unfold h
    nlinarith

theorem exp_le_of_step_small {η s : ℝ} (hη : 0 < η)
    (hsmall : logIncrement η s ≤ η / 2) :
    exp s ≤ (2 * exp η / η) * logIncrement η s := by
  let q := logIncrement η s
  have hq : 0 ≤ q := step_nonneg hη.le s
  have eq : q + (exp q - 1) * exp (-s) = η := step_spec hη.le s
  have hprod : (η - q) * exp s = exp q - 1 := by
    have aux : η - q = (exp q - 1) * exp (-s) := by linarith
    rw [aux, mul_assoc, ← exp_add]
    simp
  have hexp : exp q - 1 ≤ q * exp q := by
    have hx := mul_le_mul_of_nonneg_right (add_one_le_exp (-q)) (exp_pos q).le
    rw [← exp_add, neg_add_cancel, exp_zero] at hx
    linarith
  have hqη : q ≤ η := by dsimp [q]; linarith
  have he' := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hqη) hq
  have hh : η * exp s ≤ 2 * exp η * q := by
    have hs : 0 ≤ η / 2 - q := sub_nonneg.mpr hsmall
    nlinarith [mul_nonneg hs (exp_pos s).le]
  field_simp
  nlinarith

end OMA.LambertProof


namespace OMA.LambertProof

open OMA.S_mo_481027
open scoped RealInnerProductSpace BigOperators

noncomputable def coeff {d : ℕ} (c g : ℝ) (w z : Space d) :=
  logIncrement (c * g^2) (g * ⟪w, z⟫) / g

noncomputable def projStep {d : ℕ} (c g : ℝ) (w z : Space d) :=
  z - coeff c g w z • w

theorem coeff_slopes {d : ℕ} {c g : ℝ} (hc : 0 < c) (hg : 0 < g)
    (w z y : Space d) (hzy : ⟪w,z⟫ ≤ ⟪w,y⟫) :
    0 ≤ coeff c g w y - coeff c g w z ∧
    coeff c g w y - coeff c g w z ≤ ⟪w, y⟫ - ⟪w, z⟫ := by
  obtain ⟨hm, hl⟩ := step_slopes (η := c*g^2) (by positivity)
    (mul_le_mul_of_nonneg_left hzy hg.le)
  unfold coeff
  rw [← sub_div]
  exact ⟨div_nonneg (sub_nonneg.mpr hm) hg.le, (div_le_iff₀ hg).mpr (by linarith)⟩

theorem projStep_nonexpansive {d : ℕ} {c g : ℝ} (hc : 0 < c) (hg : 0 < g)
    (w : Space d) (hw : ‖w‖ = 1) (z y : Space d) :
    ‖projStep c g w z - projStep c g w y‖ ≤ ‖z - y‖ := by
  let k := coeff c g w z - coeff c g w y
  have eq : projStep c g w z - projStep c g w y = (z-y) - k • w := by
    dsimp [projStep, k]; rw [sub_smul]; abel
  have hprod : k^2 ≤ k * (⟪w,z⟫ - ⟪w,y⟫) := by
    rcases le_total ⟪w,y⟫ ⟪w,z⟫ with h | h
    · obtain ⟨hk, hle⟩ := coeff_slopes hc hg w y z h
      exact (sq k).symm ▸ (mul_le_mul_of_nonneg_left hle hk)
    · obtain ⟨hk, hle⟩ := coeff_slopes hc hg w z y h
      dsimp [k]
      nlinarith [mul_nonneg hk (sub_nonneg.mpr hle)]
  rw [eq]
  have hn := norm_sub_sq_real (z-y) (k • w)
  rw [real_inner_smul_right, real_inner_comm w (z-y), inner_sub_right, norm_smul,
    hw, mul_one, Real.norm_eq_abs, sq_abs] at hn
  nlinarith [sq_nonneg k, norm_nonneg (z-y), norm_nonneg ((z-y) - k • w)]

noncomputable def avg {M d : ℕ} (f : Fin M → Space d) : Space d :=
  (M : ℝ)⁻¹ • ∑ i, f i

theorem avg_const {M d : ℕ} (hM : 0 < M) (z : Space d) :
    avg (M := M) (fun _ => z) = z := by
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  simp [avg, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hMr]

theorem avg_sub {M d : ℕ} (f g : Fin M → Space d) :
    avg (fun i => f i - g i) = avg f - avg g := by
  simp [avg, Finset.sum_sub_distrib, smul_sub]

theorem avg_norm {M d : ℕ} (f : Fin M → Space d) :
    ‖avg f‖ ≤ (M : ℝ)⁻¹ * ∑ i, ‖f i‖ := by
  simp only [avg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (M:ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

noncomputable def shift {M d : ℕ} (c : ℝ) (g : Fin M → ℝ) (w : Fin M → Space d)
    (z : Space d) := avg (fun i => coeff c (g i) (w i) z • w i)

noncomputable def advance {M d : ℕ} (c : ℝ) (g : Fin M → ℝ) (w : Fin M → Space d)
    (z : Space d) := z - shift c g w z

theorem advance_nonexp {M d : ℕ} (hM : 0 < M) {c : ℝ} (hc : 0 < c)
    {g : Fin M → ℝ} (hg : ∀ i, 0 < g i) {w : Fin M → Space d}
    (hw : ∀ i, ‖w i‖ = 1) (z y : Space d) :
    ‖advance c g w z - advance c g w y‖ ≤ ‖z-y‖ := by
  have hav (x : Space d) : avg (fun i => projStep c (g i) (w i) x) = advance c g w x := by
    unfold projStep advance shift
    rw [avg_sub, avg_const hM]
  rw [← hav z, ← hav y, ← avg_sub]
  apply (avg_norm _).trans
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => projStep_nonexpansive hc (hg i) (w i) (hw i) z y)
  have hMr : (M:ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  simpa [hMr] using mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (M:ℝ)⁻¹)

theorem coeff_nonneg {d : ℕ} {c g : ℝ} (hc : 0 < c) (hg : 0 < g) (w z : Space d) :
    0 ≤ coeff c g w z :=
  div_nonneg (step_nonneg (by positivity) _) hg.le

theorem shift_norm {M d : ℕ} {c : ℝ} (hc : 0 < c)
    {g : Fin M → ℝ} (hg : ∀ i, 0 < g i) {w : Fin M → Space d}
    (hw : ∀ i, ‖w i‖ = 1) (z : Space d) :
    ‖shift c g w z‖ ≤ (M : ℝ)⁻¹ * ∑ i, coeff c (g i) (w i) z := by
  simpa [shift, norm_smul, Real.norm_eq_abs, hw, abs_of_nonneg (coeff_nonneg hc (hg _) _ _)]
    using avg_norm (fun i => coeff c (g i) (w i) z • w i)

theorem shift_margin {M d : ℕ} {c : ℝ} (hc : 0 < c)
    {g : Fin M → ℝ} (hg : ∀ i, 0 < g i) {w : Fin M → Space d}
    (v z : Space d) {δ : ℝ} (hδ : ∀ i, δ ≤ ⟪v,w i⟫) :
    δ * ((M : ℝ)⁻¹ * ∑ i, coeff c (g i) (w i) z) ≤ ⟪v,shift c g w z⟫ := by
  simp only [shift, avg, real_inner_smul_right, inner_sum]
  rw [mul_left_comm, Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => by
    simpa [mul_comm] using mul_le_mul_of_nonneg_right (hδ i)
      (coeff_nonneg hc (hg i) (w i) z)) (by positivity)

end OMA.LambertProof


namespace OMA.LambertProof

open OMA.S_mo_481027 Real
open scoped RealInnerProductSpace BigOperators

noncomputable def orbit {d : ℕ} (f : Space d → Space d) : ℕ → Space d
  | 0 => 0
  | t+1 => f (orbit f t)

theorem orbit_compare {d : ℕ} {f : Space d → Space d}
    (hf : ∀ z y, ‖f z - f y‖ ≤ ‖z-y‖) (y : Space d) (t : ℕ) :
    ‖orbit f t‖ ≤ 2*‖y‖ + t * ‖f y-y‖ := by
  have aux (n : ℕ) : ‖orbit f n - y‖ ≤ ‖y‖ + n * ‖f y-y‖ := by
    induction n with
    | zero => simp [orbit]
    | succ n ih =>
      change ‖f (orbit f n) - y‖ ≤ _
      have ht := dist_triangle (f (orbit f n)) (f y) y
      simp only [dist_eq_norm] at ht
      push_cast
      linarith [hf (orbit f n) y]
  have ht := dist_triangle (orbit f t) y 0
  simp only [dist_eq_norm, sub_zero] at ht
  linarith [aux t]

theorem radial_progress {d : ℕ} {f : Space d → Space d}
    (hf : ∀ z y, ‖f z - f y‖ ≤ ‖z-y‖) {v : Space d} {δ : ℝ} (hδ : 0 ≤ δ)
    (hcone : ∀ z, δ * ‖z - f z‖ ≤ ⟪v, z - f z⟫) (t : ℕ) :
    (t : ℝ) * (δ * ‖orbit f t - f (orbit f t)‖) ≤ ‖v‖ * ‖orbit f t‖ := by
  have acc (n : ℕ) :
      (n : ℝ) * (δ * ‖orbit f n - f (orbit f n)‖) ≤ - ⟪v, orbit f n⟫ := by
    induction n with
    | zero => simp [orbit]
    | succ n ih =>
      let z := orbit f n
      have hs := hf z (f z)
      have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hδ)
        (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
      have hd := hcone z
      rw [inner_sub_right] at hd
      change (n:ℝ) * (δ * ‖z - f z‖) ≤ - ⟪v,z⟫ at ih
      rw [Nat.cast_succ]
      change ((n:ℝ) + 1) * (δ * ‖f z - f (f z)‖) ≤ - ⟪v, f z⟫
      linarith [mul_le_mul_of_nonneg_left hs hδ]
  apply (acc t).trans
  simpa using real_inner_le_norm (-v) (orbit f t)

theorem orbit_coordinates {M d : ℕ} (c : ℝ) (g : Fin M → ℝ) (w : Fin M → Space d)
    (t : ℕ) (i : Fin M) :
    trajectory c g (fun k j => ⟪w k,w j⟫) t i =
      exp (g i * ⟪w i,orbit (advance c g w) t⟫) := by
  induction t generalizing i with
  | zero => simp [trajectory, orbit]
  | succ n ih =>
    simp only [trajectory, orbit, ih, Real.log_exp, advance, inner_sub_right, shift, avg,
      inner_sum, real_inner_smul_right, coeff, ← Real.exp_add]
    congr 1
    simp_rw [mul_comm (logIncrement _ _ / _)]
    ring

end OMA.LambertProof


namespace OMA.LambertProof

open OMA.S_mo_481027 Real Filter Topology
open scoped RealInnerProductSpace BigOperators

theorem cost_separator {M d : ℕ} (hM : 0 < M) {g a : Fin M → ℝ}
    (hg : ∀ i, 0 < g i ∧ g i ≤ 1) (ha : ∀ i, 0 ≤ a i) (w : Fin M → Space d)
    (hw : ∀ i, ‖w i‖ = 1) (hv : ∀ i, 0 < ⟪∑ j, a j • w j,w i⟫) :
    ∃ e : Space d, ‖e‖ ≤ separatorSize g (fun i j => ⟪w i,w j⟫) ∧
      (∀ i, 1 ≤ g i * ⟪w i,e⟫) ∧ (∀ i, 1 ≤ ⟪e,w i⟫) := by
  let admissible : Set ℝ := {s | ∃ u : Fin M → ℝ, (∀ j, 0 ≤ u j) ∧
    (∀ i, 1 ≤ g i * ∑ j, u j * ⟪w i,w j⟫) ∧ ∑ j, u j = s}
  let m := fun i => g i * ∑ j, a j * ⟪w i,w j⟫
  have hm (i) : 0 < m i := by
    apply mul_pos (hg i).1
    simpa [real_inner_comm (w i) (∑ j, a j • w j), inner_sum, real_inner_smul_right] using hv i
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ m ⟨⟨0,hM⟩, Finset.mem_univ _⟩
  let u := fun k => (m j)⁻¹ * a k
  have hu (i) : 1 ≤ g i * ∑ k, u k * ⟪w i,w k⟫ := by
    dsimp [u]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, mul_left_comm, ← div_eq_inv_mul]
    exact (one_le_div (hm j)).mpr (hj i (Finset.mem_univ _))
  have hn : admissible.Nonempty := ⟨_,u,fun k => mul_nonneg (inv_nonneg.mpr (hm j).le)
    (ha k),hu,rfl⟩
  obtain ⟨_, ⟨b,hb,hsep,rfl⟩,hbound⟩ := exists_lt_of_csInf_lt hn
    (show sInf admissible < 1 + sInf admissible by linarith)
  let e := ∑ k, b k • w k
  have he (i) : 1 ≤ g i * ⟪w i,e⟫ := by
    simpa [e,inner_sum,real_inner_smul_right] using hsep i
  refine ⟨e, ?_, he, fun i => ?_⟩
  · apply (norm_sum_le _ _).trans
    simpa [separatorSize, admissible, norm_smul,Real.norm_eq_abs,hw,abs_of_nonneg (hb _)] using hbound.le
  · have hp : 0 ≤ ⟪w i,e⟫ := by
      by_contra! hn
      linarith [mul_nonpos_of_nonneg_of_nonpos (hg i).1.le hn.le, he i]
    rw [real_inner_comm (w i) e]
    exact (he i).trans (by simpa using mul_le_mul_of_nonneg_right (hg i).2 hp)

theorem comparator_shift {M d : ℕ} (hM : 0 < M) {c : ℝ} (hc : 0 < c)
    {g : Fin M → ℝ} (hg : ∀ i, 0 < g i ∧ g i ≤ 1)
    {w : Fin M → Space d} (hw : ∀ i, ‖w i‖ = 1)
    (e : Space d) (he : ∀ i, 1 ≤ g i * ⟪w i,e⟫) (r : ℝ) (hr : 0 ≤ r) :
    ‖shift c g w ((-r) • e)‖ ≤ c * exp (-r) := by
  apply (shift_norm hc (fun i => (hg i).1) hw _).trans
  have coeff_bound (i) : coeff c (g i) (w i) ((-r) • e) ≤ c * exp (-r) := by
    have hs : g i * ⟪w i,(-r) • e⟫ ≤ -r := by
      rw [real_inner_smul_right]
      nlinarith [mul_nonneg hr (sub_nonneg.mpr (he i))]
    unfold coeff
    apply (div_le_iff₀ (hg i).1).mpr
    apply (step_le_exp (η := c * (g i)^2) (by positivity) _).trans
    have ht := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hs) (by positivity : 0 ≤ c*(g i)^2)
    apply ht.trans
    have hsq := mul_le_mul_of_nonneg_right (hg i).2 (hg i).1.le
    nlinarith [mul_nonneg (by nlinarith : 0 ≤ g i - (g i)^2) (mul_pos hc (exp_pos (-r))).le]
  have hMr : (M:ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => coeff_bound i)
  simpa [hMr, mul_assoc] using mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (M:ℝ)⁻¹)

theorem orbit_growth {M d : ℕ} (hM : 0 < M) {c : ℝ} (hc : 0 < c)
    {g : Fin M → ℝ} (hg : ∀ i, 0 < g i ∧ g i ≤ 1)
    {w : Fin M → Space d} (hw : ∀ i, ‖w i‖ = 1)
    (e : Space d) (he : ∀ i, 1 ≤ g i * ⟪w i,e⟫) (t : ℕ) :
    ‖orbit (advance c g w) t‖ ≤ (2 * ‖e‖ + c) * sqrt t := by
  let r := sqrt (t:ℝ)
  let y := (-r) • e
  have hr : 0 ≤ r := sqrt_nonneg _
  have hsq : r*r = (t:ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg t)
  have hy : ‖y‖ = r*‖e‖ := by simp [y, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
  have hy' : ‖advance c g w y - y‖ = ‖shift c g w y‖ := by
    unfold advance
    rw [sub_right_comm, sub_self, zero_sub, norm_neg]
  have hbound := orbit_compare (advance_nonexp hM hc (fun i => (hg i).1) hw) y t
  rw [hy, hy'] at hbound
  have hshift := comparator_shift hM hc hg hw e he r hr
  have hrem : r * exp (-r) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp r) (exp_pos (-r)).le
    rw [← exp_add, add_neg_cancel, exp_zero] at h
    nlinarith [exp_pos (-r)]
  have ht := mul_le_mul_of_nonneg_left hshift (Nat.cast_nonneg t : 0 ≤ (t:ℝ))
  change _ ≤ (2*‖e‖+c)*r
  nlinarith [mul_nonneg (mul_nonneg hc.le hr) (sub_nonneg.mpr hrem),
    show (t:ℝ)*exp (-r) = (r*r)*exp (-r) by rw [hsq]]

theorem small_increment {M d : ℕ} (hM : 0 < M) {c : ℝ} (hc : 0 < c)
    {g : Fin M → ℝ} (hg : ∀ i, 0 < g i ∧ g i ≤ 1) {w : Fin M → Space d}
    (hw : ∀ i, ‖w i‖ = 1) (e : Space d) (he : ∀ i, 1 ≤ ⟪e,w i⟫)
    (t : ℕ) (i : Fin M) :
    let z := orbit (advance c g w) t
    (t:ℝ) * logIncrement (c * (g i)^2) (g i * ⟪w i,z⟫) ≤
      M * ‖e‖^2 * ‖z‖ := by
  let f := advance c g w
  let z := orbit f t
  let k := fun j => coeff c (g j) (w j) z
  have hsum (x : Space d) := shift_margin hc (fun j => (hg j).1) e x he
  have heq (x : Space d) : x - f x = shift c g w x := by dsimp [f, advance]; abel
  have cone (x : Space d) : 1 * ‖x - f x‖ ≤ ⟪e,x - f x⟫ := by
    rw [heq, one_mul]
    exact (shift_norm hc (fun j => (hg j).1) hw x).trans (by simpa using hsum x)
  have hrad := radial_progress (advance_nonexp hM hc (fun j => (hg j).1) hw)
    zero_le_one cone t
  change (t:ℝ) * (1 * ‖z - f z‖) ≤ ‖e‖ * ‖z‖ at hrad
  rw [heq, one_mul] at hrad
  have hMr : 0 < (M:ℝ) := by exact_mod_cast hM
  have hweight : (∑ j, k j) / M ≤ ‖e‖ * ‖shift c g w z‖ := by
    apply le_trans _ (real_inner_le_norm e _)
    simpa [div_eq_inv_mul,k] using hsum z
  have hk : k i ≤ ∑ j, k j := Finset.single_le_sum
    (fun j _ => coeff_nonneg hc (hg j).1 (w j) z) (Finset.mem_univ i)
  have hq : logIncrement (c*(g i)^2) (g i * ⟪w i,z⟫) ≤ k i := by
    have hn := coeff_nonneg hc (hg i).1 (w i) z
    have eq : logIncrement (c*(g i)^2) (g i * ⟪w i,z⟫) = g i * k i := by
      dsimp [k,coeff]; field_simp [(hg i).1.ne']
    rw [eq]
    simpa [k] using mul_le_mul_of_nonneg_right (hg i).2 hn
  have hs := (div_le_iff₀ hMr).mp hweight
  have ht := mul_le_mul_of_nonneg_left (hq.trans (hk.trans hs)) (Nat.cast_nonneg t)
  have hh := mul_le_mul_of_nonneg_left hrad (mul_nonneg hMr.le (norm_nonneg e))
  dsimp only
  change _ ≤ (M:ℝ) * ‖e‖^2 * ‖z‖
  nlinarith

theorem coordinate_estimate {η L K s r : ℝ} (hη : 0 < η) (hL : 0 ≤ L)
    (hK : 0 ≤ K) (hr : 0 < r) (hs : s ≤ L*r)
    (hq : r * logIncrement η s ≤ K) :
    r * exp s ≤ 2 * exp η / η * K + (2*K/η) * exp (L * (2*K/η)) := by
  by_cases hh : logIncrement η s ≤ η/2
  · have h := exp_le_of_step_small hη hh
    have hm := mul_le_mul_of_nonneg_left h hr.le
    have hn := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2 * exp η / η)
    nlinarith [mul_nonneg (by positivity : 0 ≤ 2*K/η) (exp_pos (L*(2*K/η))).le]
  · have hrB : r ≤ 2*K/η := (le_div_iff₀ hη).mpr (by
      nlinarith [mul_nonneg hr.le (sub_nonneg.mpr (le_of_not_ge hh))])
    have hb := exp_le_exp.mpr (hs.trans (mul_le_mul_of_nonneg_left hrB hL))
    exact (mul_le_mul hrB hb (exp_pos _).le (by positivity)).trans
      (le_add_of_nonneg_left (by positivity))

theorem total_rate {M d : ℕ} (hM : 0 < M) {c : ℝ} (hc : 0 < c)
    {g a : Fin M → ℝ} (hg : ∀ i, 0 < g i ∧ g i ≤ 1) (ha : ∀ i, 0 ≤ a i)
    (w : Fin M → Space d) (hw : ∀ i, ‖w i‖ = 1)
    (hv : ∀ i, 0 < ⟪∑ j, a j • w j,w i⟫) (t : ℕ) (ht : 0 < t) :
    let G := fun i j => ⟪w i,w j⟫
    ∑ i, |trajectory c g G t i| ≤ prefactor c g G / sqrt t := by
  let G := fun i j => ⟪w i,w j⟫
  let R := separatorSize g G
  let L := 2*R+c
  let K := (M:ℝ)*R^2*L
  let z := orbit (advance c g w) t
  let r := sqrt (t:ℝ)
  obtain ⟨e,hR,he,hraw⟩ := cost_separator hM hg ha w hw hv
  change ‖e‖ ≤ R at hR
  have hR0 : 0 ≤ R := le_trans (norm_nonneg _) hR
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hr : 0 < r := sqrt_pos.mpr (by exact_mod_cast ht)
  have hsq : r*r = (t:ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg t)
  have hz : ‖z‖ ≤ L*r := (orbit_growth hM hc hg hw e he t).trans
    (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) hr.le)
  have hcoord (i : Fin M) :
      r * |trajectory c g G t i| ≤
        let η := c * (g i)^2
        let B := 2*K/η
        2*exp η / η * K + B * exp (L*B) := by
    let s := g i * ⟪w i,z⟫
    let η := c * (g i)^2
    have hs : s ≤ L*r := by
      apply le_trans _ hz
      have hu : ⟪w i,z⟫ ≤ ‖z‖ := by simpa [hw] using real_inner_le_norm (w i) z
      exact (mul_le_mul_of_nonneg_left hu (hg i).1.le).trans
        (by simpa using mul_le_mul_of_nonneg_right (hg i).2 (norm_nonneg z))
    have hq := small_increment hM hc hg hw e hraw t i
    change (t:ℝ)*logIncrement η s ≤ (M:ℝ)*‖e‖^2*‖z‖ at hq
    have hm : (M:ℝ)*‖e‖^2 ≤ (M:ℝ)*R^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hR 2) (Nat.cast_nonneg _)
    have hz' := mul_le_mul hm hz (norm_nonneg _) (by positivity)
    have hqr : r * logIncrement η s ≤ K := by
      apply le_of_mul_le_mul_left (a := r) _ hr
      calc
        r * (r * logIncrement η s) = (t:ℝ)*logIncrement η s := by rw [← mul_assoc,hsq]
        _ ≤ (M:ℝ)*R^2*(L*r) := hq.trans hz'
        _ = r*K := by dsimp [K]; ring
    rw [show trajectory c g G t i = exp s from orbit_coordinates c g w t i,
      abs_of_pos (exp_pos _)]
    exact coordinate_estimate (η := η) (mul_pos hc (sq_pos_of_pos (hg i).1)) hL hK hr hs hqr
  apply (le_div_iff₀ hr).mpr
  rw [mul_comm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hcoord i

end OMA.LambertProof

open OMA.S_mo_481027 OMA.LambertProof Real Filter Topology
open scoped RealInnerProductSpace BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_481027.main := by
  intro M d hM c hc g a w hg ha hw hv
  let G := fun i j => ⟪w i,w j⟫
  let C := prefactor c g G
  have hb := total_rate hM hc hg ha w hw hv
  refine ⟨fun i => ?_, hb⟩
  apply squeeze_zero' (g := fun t : ℕ => C / sqrt (t:ℝ))
  · exact Filter.Eventually.of_forall fun t => (orbit_coordinates c g w t i) ▸ (exp_pos _).le
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht
    have hle := Finset.single_le_sum (s := Finset.univ)
      (f := fun j => |trajectory c g G t j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    exact (le_abs_self _).trans (hle.trans (hb t ht))
  · exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
