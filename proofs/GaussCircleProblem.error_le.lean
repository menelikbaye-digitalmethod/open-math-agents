import FormalConjectures.Wikipedia.GaussCircleProblem
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
Gauss's unit-square tiling proof of `|N r - π * r ^ 2| ≤ 2 * √2 * π * r`.
-/

open Filter Real MeasureTheory Metric Set
open scoped EuclideanGeometry

theorem OMA.solution : type_of% @GaussCircleProblem.error_le := by
  classical
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  set δ : ℝ := √2 / 2
  have hδ0 : 0 ≤ δ := by positivity
  have hδsq : δ ^ 2 = 1 / 2 := by dsimp [δ]; rw [div_pow, sq_sqrt (by norm_num)]; norm_num
  have hvol (s : ℝ) (hs : 0 ≤ s) :
      volume (closedBall (0 : ℝ²) s) = ENNReal.ofReal (π * s ^ 2) := by
    rw [EuclideanSpace.volume_closedBall, Fintype.card_fin, Nat.cast_ofNat,
      show (2 : ℝ) / 2 + 1 = (1 : ℕ) + 1 by norm_num, Gamma_nat_eq_factorial,
      sq_sqrt pi_nonneg, ← ENNReal.ofReal_pow hs, ← ENNReal.ofReal_mul (by positivity)]
    simp [mul_comm]
  let pt (p : ℤ × ℤ) : ℝ² := !₂[(p.1 : ℝ), (p.2 : ℝ)]
  let box (p : ℤ × ℤ) : Set (Fin 2 → ℝ) :=
    univ.pi fun i => Ico ((pt p i) - 1 / 2) ((pt p i) + 1 / 2)
  let Q (p : ℤ × ℤ) : Set ℝ² := (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' box p
  have hQmeas (p : ℤ × ℤ) : MeasurableSet (Q p) :=
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage (PiLp.continuous_ofLp 2 _).measurable
  have hQvol (p : ℤ × ℤ) : volume (Q p) = 1 := by
    rw [← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage (hQmeas p).nullMeasurableSet]
    change volume (box p) = 1
    simp [box, volume_pi_pi]; norm_num
  have hQdist {p : ℤ × ℤ} {x : ℝ²} (hx : x ∈ Q p) : dist x (pt p) ≤ δ := by
    have h0 : x 0 ∈ Ico ((p.1 : ℝ) - 1 / 2) ((p.1 : ℝ) + 1 / 2) := by simpa [Q, box, pt] using hx 0 (mem_univ 0)
    have h1 : x 1 ∈ Ico ((p.2 : ℝ) - 1 / 2) ((p.2 : ℝ) + 1 / 2) := by simpa [Q, box, pt] using hx 1 (mem_univ 1)
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    refine (sqrt_le_sqrt ?_).trans_eq (sqrt_sq hδ0)
    simp only [Real.dist_eq, sq_abs, pt, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [h0.1, h0.2, h1.1, h1.2, hδsq]
  have hQdisj : Pairwise fun p q => Disjoint (Q p) (Q q) := fun p q hpq =>
    disjoint_left.mpr fun x hxp hxq => hpq <| by
      have h0p := hxp 0 (mem_univ 0); have h0q := hxq 0 (mem_univ 0)
      have h1p := hxp 1 (mem_univ 1); have h1q := hxq 1 (mem_univ 1)
      simp only [pt, mem_Ico, Matrix.cons_val_zero, Matrix.cons_val_one] at h0p h0q h1p h1q
      have a1 : p.1 < q.1 + 1 := by exact_mod_cast (by linarith : (p.1 : ℝ) < q.1 + 1)
      have a2 : q.1 < p.1 + 1 := by exact_mod_cast (by linarith : (q.1 : ℝ) < p.1 + 1)
      have b1 : p.2 < q.2 + 1 := by exact_mod_cast (by linarith : (p.2 : ℝ) < q.2 + 1)
      have b2 : q.2 < p.2 + 1 := by exact_mod_cast (by linarith : (q.2 : ℝ) < p.2 + 1)
      exact Prod.ext (by omega) (by omega)
  set S : Set (ℤ × ℤ) := {p | pt p ∈ closedBall (0 : ℝ²) r}
  have hSfin : S.Finite := by
    let M : ℤ := ⌊r⌋ + 1
    refine ((Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M).finite_toSet).subset fun ⟨a, b⟩ h => ?_
    simp only [S, mem_ofPred_eq, mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      pt, Real.norm_eq_abs, sq_abs] at h
    have hsq : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≤ r ^ 2 := by
      have := pow_le_pow_left₀ (sqrt_nonneg _) h 2
      rwa [sq_sqrt (by positivity)] at this
    have ha : |(a : ℝ)| ≤ r := by nlinarith [sq_abs (a : ℝ), sq_nonneg (b : ℝ), abs_nonneg (a : ℝ)]
    have hb : |(b : ℝ)| ≤ r := by nlinarith [sq_abs (b : ℝ), sq_nonneg (a : ℝ), abs_nonneg (b : ℝ)]
    have hlt : r < (M : ℝ) := by dsimp [M]; push_cast; exact Int.lt_floor_add_one r
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨by exact_mod_cast (by linarith [(abs_le.mp ha).1] : (-(M : ℝ)) ≤ a),
            by exact_mod_cast (by linarith [(abs_le.mp ha).2] : (a : ℝ) ≤ M)⟩,
           ⟨by exact_mod_cast (by linarith [(abs_le.mp hb).1] : (-(M : ℝ)) ≤ b),
            by exact_mod_cast (by linarith [(abs_le.mp hb).2] : (b : ℝ) ≤ M)⟩⟩
  let T : Finset (ℤ × ℤ) := hSfin.toFinset
  have hUvol : volume (⋃ p ∈ T, Q p) = (T.card : ENNReal) := by
    rw [measure_biUnion_finset (fun p _ q _ h => hQdisj h) (fun p _ => hQmeas p)]
    simp [hQvol]
  have hhi : (T.card : ENNReal) ≤ ENNReal.ofReal (π * (r + δ) ^ 2) := by
    rw [← hUvol, ← hvol (r + δ) (by linarith)]
    refine measure_mono (iUnion₂_subset fun p hp x hx => ?_)
    have hpS : dist (pt p) 0 ≤ r := by simpa [T, S] using hp
    exact mem_closedBall.mpr ((dist_triangle x (pt p) 0).trans (add_le_add (hQdist hx) hpS) |>.trans_eq (add_comm _ _))
  have hlo : ENNReal.ofReal (π * (r - δ) ^ 2) ≤ (T.card : ENNReal) := by
    rw [← hUvol, ← hvol (r - δ) (by nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)])]
    refine measure_mono fun x hx => ?_
    let p : ℤ × ℤ := (⌊x 0 + 1 / 2⌋, ⌊x 1 + 1 / 2⌋)
    have hxQ : x ∈ Q p := fun i _ => by
      fin_cases i
      · simp [pt, p]; constructor <;> linarith [Int.floor_le (x 0 + 1 / 2), Int.lt_floor_add_one (x 0 + 1 / 2)]
      · simp [pt, p]; constructor <;> linarith [Int.floor_le (x 1 + 1 / 2), Int.lt_floor_add_one (x 1 + 1 / 2)]
    have hpT : p ∈ T := by
      rw [hSfin.mem_toFinset]
      exact mem_closedBall.mpr ((dist_triangle (pt p) x 0).trans <|
        (add_le_add ((dist_comm ..).trans_le (hQdist hxQ)) (mem_closedBall.mp hx)).trans_eq (by ring))
    exact mem_biUnion hpT hxQ
  have hN : (GaussCircleProblem.N r : ℝ) = T.card := by
    have : GaussCircleProblem.N r = T.card := by
      change S.ncard = T.card
      rw [← hSfin.coe_toFinset, Set.ncard_coe_finset]
    exact_mod_cast this
  have hhiR : (T.card : ℝ) ≤ π * (r + δ) ^ 2 := by
    rw [← ENNReal.ofReal_natCast] at hhi
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hhi
  have hloR : π * (r - δ) ^ 2 ≤ (T.card : ℝ) := by
    rw [← ENNReal.ofReal_natCast] at hlo
    exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)).mp hlo
  show |(GaussCircleProblem.N r : ℝ) - π * r ^ 2| ≤ 2 * √2 * π * r
  rw [hN, abs_le]
  have hpi : 0 < π := pi_pos
  have hrt : 1 ≤ √2 := by nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sqrt_nonneg 2]
  have h1 : π * (r + δ) ^ 2 = π * r ^ 2 + √2 * π * r + π / 2 := by dsimp [δ]; nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have h2 : π * (r - δ) ^ 2 = π * r ^ 2 - √2 * π * r + π / 2 := by dsimp [δ]; nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have h3 : π ≤ √2 * π * r := by
    have : 1 ≤ √2 * r := by nlinarith
    nlinarith
  constructor <;> linarith
