import OMAStatements.S_mo_127976

open OMA.S_mo_127976 Set Filter Real
open scoped Topology

namespace CubeComparison

variable {n : ℕ}

private lemma cube_open : IsOpen (openCube n) :=
  isOpen_set_pi (Set.toFinite _) (fun _ _ => isOpen_Ioo)

private lemma cube_subset : openCube n ⊆ closedCube n := by
  intro x hx
  exact ⟨fun i => (hx i trivial).1.le, fun i => (hx i trivial).2.le⟩

private lemma second_nonpos {f : ℝ → ℝ} {t : ℝ} (hm : IsLocalMax f t)
    (hc : ContinuousAt f t) : deriv (deriv f) t ≤ 0 := by
  by_contra! hp
  have hl := isLocalMin_of_deriv_deriv_pos hp hm.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 t] (fun _ => f t) := by
    filter_upwards [hm, hl] with y hy hz using le_antisymm hy hz
  have hz := he.deriv.deriv_eq
  simp at hz
  linarith

private lemma slice_smooth {f : (Fin n → ℝ) → ℝ} {x} (hf : ContDiffAt ℝ 2 f x)
    (i : Fin n) : ContDiffAt ℝ 2 (fun t => f (Function.update x i t)) (x i) := by
  apply ContDiffAt.comp (x i) _ (contDiff_update (𝕜 := ℝ) 2 x i).contDiffAt
  simpa using hf

private lemma comparison {f g : (Fin n → ℝ) → ℝ}
    (fc : ContinuousOn f (closedCube n)) (gc : ContinuousOn g (closedCube n))
    (fs : ContDiffOn ℝ 2 f (openCube n)) (gs : ContDiffOn ℝ 2 g (openCube n))
    (hb : ∀ x ∈ closedCube n \ openCube n, f x ≤ g x)
    (hd : ∀ x ∈ openCube n, cubeLaplacian g x < cubeLaplacian f x) :
    ∀ x ∈ closedCube n, f x ≤ g x := by
  obtain ⟨a, ha, hm⟩ := isCompact_Icc.exists_isMaxOn
    (s := closedCube n) (nonempty_Icc.mpr zero_le_one) (fc.sub gc)
  have hbd : a ∉ openCube n := by
    intro hai
    have hn := cube_open.mem_nhds hai
    have hloc := hm.isLocalMax (mem_of_superset hn cube_subset)
    have hcoord (i : Fin n) :
        deriv (deriv (fun t => f (Function.update a i t))) (a i) -
        deriv (deriv (fun t => g (Function.update a i t))) (a i) ≤ 0 := by
      have hF := slice_smooth (fs.contDiffAt hn) i
      have hG := slice_smooth (gs.contDiffAt hn) i
      have hM : IsLocalMax (f - g) (Function.update a i (a i)) := by simpa using hloc
      have hS := second_nonpos (hM.comp_continuous
        (contDiff_update (𝕜 := ℝ) 2 a i).continuous.continuousAt) (hF.sub hG).continuousAt
      have he := iteratedDeriv_sub (n := 2) hF hG
      simp only [iteratedDeriv_succ, iteratedDeriv_zero] at he
      exact le_trans (le_of_eq he.symm) hS
    have hsum := Finset.sum_nonpos (s := Finset.univ) (fun i _ => hcoord i)
    rw [Finset.sum_sub_distrib] at hsum
    exact (not_lt_of_ge (sub_nonpos.mp hsum)) (hd a hai)
  intro x hx
  have h := hm hx
  have h' := hb a ⟨ha, hbd⟩
  change f x - g x ≤ f a - g a at h
  linarith

private noncomputable def mass (k : ℝ) (x : Fin n → ℝ) :=
  ∑ i, cosh (k * (x i - 1 / 2))

private lemma mass_ge (k : ℝ) (x : Fin n → ℝ) : (n : ℝ) ≤ mass k x := by
  simpa [mass] using Finset.sum_le_sum (s := Finset.univ)
    (fun (i : Fin n) _ => one_le_cosh (k * (x i - 1 / 2)))

private lemma mass_pos (hn : 0 < n) (k : ℝ) (x : Fin n → ℝ) : 0 < mass k x :=
  lt_of_lt_of_le (Nat.cast_pos.mpr hn) (mass_ge k x)

private noncomputable def barrier (k c b : ℝ) (x : Fin n → ℝ) :=
  c * (b - log (mass k x))

private lemma barrier_smooth (hn : 0 < n) (k c b : ℝ) :
    ContDiff ℝ 2 (barrier (n := n) k c b) := by
  have hs : ContDiff ℝ 2 (mass (n := n) k) := by unfold mass; fun_prop
  exact contDiff_const.mul (contDiff_const.sub (hs.log (fun x => (mass_pos hn k x).ne')))

private lemma affine_deriv (k t : ℝ) :
    HasDerivAt (fun s : ℝ => k * (s - 1 / 2)) k t := by
  simpa only [id_eq, mul_one] using
    (((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).const_mul k)

private lemma mass_slice (k : ℝ) (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun s => mass k (Function.update x i s))
      (sinh (k * (t - 1 / 2)) * k) t := by
  classical
  let d (j : Fin n) := if j = i then sinh (k * (t - 1 / 2)) * k else 0
  have h (j : Fin n) : HasDerivAt
      (fun s => cosh (k * (Function.update x i s j - 1 / 2))) (d j) t := by
    by_cases e : j = i
    · subst j
      simpa [d] using (affine_deriv k t).cosh
    · simpa [d, e, Function.update_of_ne e] using
        (hasDerivAt_const t (cosh (k * (x j - 1 / 2))))
  simpa [mass, d] using HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => h j)

set_option maxHeartbeats 800000 in
private lemma barrier_laplacian (hn : 0 < n) (k c b : ℝ) (x : Fin n → ℝ) :
    cubeLaplacian (barrier k c b) x =
      -(c * k ^ 2) * (1 - (∑ i, sinh (k * (x i - 1 / 2)) ^ 2) / mass k x ^ 2) := by
  have hm := (mass_pos hn k x).ne'
  have hcoord (i : Fin n) :
      deriv (deriv (fun t => barrier k c b (Function.update x i t))) (x i) =
      -(c * k ^ 2) * (cosh (k * (x i - 1 / 2)) / mass k x -
        sinh (k * (x i - 1 / 2)) ^ 2 / mass k x ^ 2) := by
    let m (t : ℝ) := mass k (Function.update x i t)
    let d (t : ℝ) := sinh (k * (t - 1 / 2)) * k
    have hfirst : deriv (fun t => barrier k c b (Function.update x i t)) =
        fun t => c * -(d t / m t) := by
      funext t
      exact ((((mass_slice k x i t).log (mass_pos hn k _).ne').const_sub b).const_mul c).deriv
    have hd : HasDerivAt d ((cosh (k * (x i - 1 / 2)) * k) * k) (x i) := by
      simpa [d] using ((affine_deriv k (x i)).sinh.mul_const k)
    have hq := ((hd.div (mass_slice k x i (x i)) (mass_pos hn k _).ne').neg.const_mul c).deriv
    rw [hfirst]
    change deriv (fun t => c * -(d t / m t)) (x i) = _
    refine hq.trans ?_
    simp only [d, Function.update_eq_self]
    field_simp
  rw [cubeLaplacian, Finset.sum_congr rfl (fun i _ => hcoord i),
    ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div]
  change -(c * k ^ 2) * (mass k x / mass k x - _) = _
  rw [div_self hm]

private lemma boundary_mass (hn : 0 < n) {x : Fin n → ℝ}
    (hx : x ∈ closedCube n \ openCube n) :
    log n + log (2 * n) ≤ log (mass (4 * log (2 * n)) x) := by
  obtain ⟨hc, ho⟩ := hx
  have he : ∃ i, x i = 0 ∨ x i = 1 := by
    by_contra! h
    exact ho (fun i _ => ⟨lt_of_le_of_ne (hc.1 i) (h i).1.symm,
      lt_of_le_of_ne (hc.2 i) (h i).2⟩)
  obtain ⟨i, hi⟩ := he
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let L := log (2 * n)
  have hL : exp L = 2 * n := exp_log (by positivity)
  have heq : cosh (4 * L * (x i - 1 / 2)) = cosh (2 * L) := by
    rcases hi with h | h
    · rw [h, show 4 * L * (0 - 1 / 2) = -(2 * L) by ring, cosh_neg]
    · rw [h, show 4 * L * (1 - 1 / 2) = 2 * L by ring]
  have hb : (n : ℝ) * (2 * n) ≤ cosh (2 * L) := by
    rw [cosh_eq, two_mul L, exp_add, hL]
    nlinarith [exp_pos (-(L + L))]
  have hs : cosh (4 * L * (x i - 1 / 2)) ≤ mass (4 * L) x :=
    Finset.single_le_sum (f := fun j => cosh (4 * L * (x j - 1 / 2)))
      (fun j _ => (cosh_pos _).le) (Finset.mem_univ i)
  rw [← log_mul hn'.ne' (by positivity)]
  exact log_le_log (by positivity) (hb.trans (heq ▸ hs))

private lemma bounds_on_cube (hn : 0 < n) {x : Fin n → ℝ} (hx : x ∈ closedCube n)
    (k : ℝ) (hk : 0 ≤ k) :
    log (mass k x) ≤ log n + k / 2 ∧
    (∑ i, sinh (k * (x i - 1 / 2)) ^ 2) ≤ (n : ℝ) * exp k / 4 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ha (i : Fin n) : |k * (x i - 1 / 2)| ≤ k / 2 := by
    have h1 : 0 ≤ x i := hx.1 i
    have h2 : x i ≤ 1 := hx.2 i
    rw [abs_mul, abs_of_nonneg hk]
    have h : |x i - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith [mul_le_mul_of_nonneg_left h hk]
  constructor
  · have h (i : Fin n) : cosh (k * (x i - 1 / 2)) ≤ exp (k / 2) := by
      obtain ⟨hl, hu⟩ := abs_le.mp (ha i)
      rw [cosh_eq]
      linarith [exp_le_exp.mpr hu, exp_le_exp.mpr (show -(k * (x i - 1 / 2)) ≤ k / 2 by linarith)]
    have hs : mass k x ≤ (n : ℝ) * exp (k / 2) := by
      simpa [mass] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
    simpa [log_mul hn'.ne' (exp_pos _).ne'] using log_le_log (mass_pos hn k x) hs
  · have h (i : Fin n) : sinh (k * (x i - 1 / 2)) ^ 2 ≤ exp k / 4 := by
      have he : |sinh (k * (x i - 1 / 2))| ≤ exp (k / 2) / 2 := by
        rw [abs_sinh, sinh_eq]
        linarith [exp_le_exp.mpr (ha i), exp_pos (-|k * (x i - 1 / 2)|)]
      have hs := mul_self_le_mul_self (abs_nonneg _) he
      have heq : exp k = exp (k / 2) * exp (k / 2) := by
        rw [← exp_add]; congr 1; ring
      rw [← sq, sq_abs] at hs
      rw [heq]
      nlinarith
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
    simpa [mul_div_assoc] using hs

end CubeComparison

open CubeComparison

theorem OMA.solution : type_of% @OMA.S_mo_127976.main := by
  intro n hn u hc hs hb hp
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  let L := log (2 * (n : ℝ))
  have hL : 0 < L := log_pos (by linarith)
  have heL : exp L = 2 * n := exp_log (by positivity)
  constructor
  · let k := 4 * L
    let c := 1 / (2 * k ^ 2)
    let b := log n + L
    have hk : 0 < k := by dsimp [k]; positivity
    have hc' : 0 < c := by dsimp [c]; positivity
    have hscale : c * k ^ 2 = 1 / 2 := by dsimp [c]; field_simp
    have hcomp := comparison (barrier_smooth hn k c b).continuous.continuousOn hc
      (barrier_smooth hn k c b).contDiffOn hs (by
        intro x hx
        rw [hb x hx]
        exact mul_nonpos_of_nonneg_of_nonpos hc'.le (sub_nonpos.mpr (boundary_mass hn hx)))
      (by
        intro x hx
        rw [barrier_laplacian hn, hscale]
        have hpos : 0 ≤ (∑ i, sinh (k * (x i - 1 / 2)) ^ 2) / mass k x ^ 2 := by positivity
        linarith [hp x hx])
    let z : Fin n → ℝ := fun _ => 1 / 2
    have hz : z ∈ closedCube n := ⟨fun i => by norm_num [z], fun i => by norm_num [z]⟩
    have hm : mass k z = n := by simp [mass, z]
    have hv := hcomp z hz
    change c * (log n + L - log (mass k z)) ≤ u z at hv
    rw [hm, add_sub_cancel_left] at hv
    calc
      1 / (32 * L) = c * L := by dsimp [c, k]; field_simp; ring
      _ ≤ u z := hv
  · let c := 3 / L ^ 2
    let b := log n + L / 2
    have hc' : 0 < c := by dsimp [c]; positivity
    have hscale : c * L ^ 2 = 3 := by dsimp [c]; field_simp
    have hcomp := comparison hc (barrier_smooth hn L c b).continuous.continuousOn
      hs (barrier_smooth hn L c b).contDiffOn (by
        intro x hx
        rw [hb x hx]
        exact mul_nonneg hc'.le (sub_nonneg.mpr (bounds_on_cube hn hx.1 L hL.le).1))
      (by
        intro x hx
        rw [barrier_laplacian hn, hscale]
        have h := (bounds_on_cube hn (cube_subset hx) L hL.le).2
        rw [heL] at h
        have hm := mass_ge L x
        have hsq := mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ n) hm
        have hr : (∑ i, sinh (L * (x i - 1 / 2)) ^ 2) / mass L x ^ 2 ≤ 1 / 2 := by
          apply (div_le_iff₀ (sq_pos_of_pos (mass_pos hn L x))).mpr
          nlinarith
        linarith [hp x hx])
    intro x hx
    have hm := log_le_log (Nat.cast_pos.mpr hn) (mass_ge L x)
    calc
      u x ≤ c * (b - log (mass L x)) := hcomp x hx
      _ ≤ c * (L / 2) := by apply mul_le_mul_of_nonneg_left _ hc'.le; dsimp [b]; linarith
      _ = 3 / (2 * L) := by dsimp [c]; field_simp
