import OMAStatements.S_oeis_a125607

-- Problem: Irrationality of the first-consecutive-quadratic-residue decimal (OEIS A125607).
-- Credit: @RGerhardt-Pressmind
/-!
For each prime `p ≥ 7`, the least beginning of a consecutive pair of positive
quadratic residues is a decimal digit. It equals one precisely when `χ₈ p = 1`.
An eventually periodic digit string would force bounded partial sums of a centered
real quadratic character on the primes, with an integral centering constant.

The proof compares the Euler products of the character and the principal character
modulo eight. Their quotient after removing the prime squares has a holomorphic
logarithm on `2/5 < re s`, given by an Abel integral and an absolutely convergent
remainder. The pole at one forces the centering constant to vanish. The resulting
identity would then give a pole at one half for the nonprincipal L-function.

For the related prime-character argument, see Lucia (2014),
https://mathoverflow.net/a/168465. The underlying decimal is https://oeis.org/A125607.
-/

namespace Rest125607

open OMA.S_oeis_a125607
open ZMod

private theorem residue_iff {p a : ℕ} [NeZero p] :
    IsQuadraticResidue p a ↔ IsSquare (a : ZMod p) := by
  rw [isSquare_iff_exists_sq]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨(r : ZMod p), by simpa using (ZMod.natCast_eq_natCast_iff a (r^2) p).mpr hr⟩
  · rintro ⟨r, hr⟩
    exact ⟨r.val, (ZMod.natCast_eq_natCast_iff a (r.val^2) p).mp (by simpa using hr)⟩

private theorem square_nonzero {p a : ℕ} (ha : 0 < a) (hap : a < p) : (a : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt ha hap

private theorem residue_pair {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) :
    ∃ a ≤ 9, IsConsecutiveResiduePair p a := by
  let _ : Fact p.Prime := ⟨hp⟩
  have sq (b : ℕ) : IsQuadraticResidue p (b^2) := ⟨b, Nat.ModEq.refl _⟩
  by_cases h2 : IsQuadraticResidue p 2
  · exact ⟨1, by decide, by exact ⟨by decide, by omega, by simpa using sq 1, h2⟩⟩
  have h11 : 11 ≤ p := by
    by_contra! h
    have hne : p ≠ 7 := fun h => h2 (h ▸ (show IsQuadraticResidue 7 2 from ⟨3, by decide⟩))
    have h8 : p ≠ 8 := fun h => (by decide : ¬ Nat.Prime 8) (h ▸ hp)
    have h9 : p ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ hp)
    have h10 : p ≠ 10 := fun h => (by decide : ¬ Nat.Prime 10) (h ▸ hp)
    omega
  by_cases h5 : IsQuadraticResidue p 5
  · exact ⟨4, by decide, by exact ⟨by decide, by omega, by simpa using sq 2, h5⟩⟩
  have h₂ : legendreSym p 2 = -1 := by
    apply (legendreSym.eq_neg_one_iff_not_one (p := p) (a := 2) (by
      exact_mod_cast square_nonzero (a := 2) (by decide) (by omega : 2 < p))).mpr
    exact fun h => h2 (residue_iff.mpr <| (legendreSym.eq_one_iff' (p := p)
      (square_nonzero (a := 2) (by decide) (by omega))).mp (by simpa using h))
  have h₅ : legendreSym p 5 = -1 := by
    apply (legendreSym.eq_neg_one_iff_not_one (p := p) (a := 5) (by
      exact_mod_cast square_nonzero (a := 5) (by decide) (by omega : 5 < p))).mpr
    exact fun h => h5 (residue_iff.mpr <| (legendreSym.eq_one_iff' (p := p)
      (square_nonzero (a := 5) (by decide) (by omega))).mp (by simpa using h))
  refine ⟨9, by decide, ?_⟩
  refine ⟨by decide, by omega, by simpa using sq 3, ?_⟩
  apply residue_iff.mpr
  apply (legendreSym.eq_one_iff' (p := p) (square_nonzero (a := 10) (by decide) (by omega))).mp
  change legendreSym p (2 * 5) = 1
  rw [legendreSym.mul, h₂, h₅]
  norm_num

theorem term_bounds (n : ℕ) : 1 ≤ term (n+3) ∧ term (n+3) ≤ 9 := by
  let p := Nat.nth Nat.Prime (n+3)
  have hp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have h7 : 7 ≤ p := by
    simpa [p] using (Nat.nth_monotone Nat.infinite_setOfPred_prime (show 3 ≤ n+3 by omega))
  obtain ⟨a, ha, h⟩ := residue_pair hp h7
  change 1 ≤ sInf {a | IsConsecutiveResiduePair p a} ∧ sInf {a | IsConsecutiveResiduePair p a} ≤ 9
  constructor
  · exact (Nat.sInf_mem (s := {a | IsConsecutiveResiduePair p a}) ⟨a, h⟩).1
  · exact (Nat.sInf_le h).trans ha

theorem term_eq_one_iff (n : ℕ) :
    term (n+3) = 1 ↔ ZMod.χ₈ (Nat.nth Nat.Prime (n+3)) = 1 := by
  let p := Nat.nth Nat.Prime (n+3)
  have hp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  let _ : Fact p.Prime := ⟨hp⟩
  have h7 : 7 ≤ p := by simpa [p] using (Nat.nth_monotone Nat.infinite_setOfPred_prime (show 3 ≤ n+3 by omega))
  obtain ⟨a, _, h⟩ := residue_pair hp h7
  have h₀ : (2 : ZMod p) ≠ 0 := by exact_mod_cast square_nonzero (a:=2) (by decide) (by omega : 2 < p)
  have hc : IsQuadraticResidue p 2 ↔ ZMod.χ₈ p = 1 := by
    rw [residue_iff, ← legendreSym.at_two (p := p) (by omega)]
    simpa using (legendreSym.eq_one_iff' (p := p) (a := 2) (by simpa using h₀)).symm
  change sInf {a | IsConsecutiveResiduePair p a} = 1 ↔ ZMod.χ₈ p = 1
  rw [← hc]
  constructor
  · intro eq
    have hh := Nat.sInf_mem (s := {a | IsConsecutiveResiduePair p a}) ⟨a, h⟩
    rw [eq] at hh
    exact hh.2.2.2
  · intro h2
    apply le_antisymm (Nat.sInf_le (show IsConsecutiveResiduePair p 1 from
      ⟨by decide, by omega, ⟨1, Nat.ModEq.refl _⟩, h2⟩))
    exact (term_bounds n).1

end Rest125607

namespace Rest125607

private noncomputable def decTail (d : ℕ → ℕ) (i : ℕ) : ℝ :=
  ∑' j : ℕ, ((d (i+j) : ℝ) / 10) * (1/10:ℝ)^j

private theorem geomSum : HasSum (fun j : ℕ => (9/10:ℝ) * (1/10:ℝ)^j) 1 := by
  have h := (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/10 by norm_num)
    (show (1/10:ℝ) < 1 by norm_num)).mul_left (9/10)
  norm_num at h
  exact h

private theorem decSummable (d : ℕ → ℕ) (hd : ∀ n, d n ≤ 9) (i : ℕ) :
    Summable fun j : ℕ => ((d (i+j) : ℝ) / 10) * (1/10:ℝ)^j := by
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ geomSum.summable
  intro j
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast hd _) (by norm_num)) (by positivity)

private theorem decTail_bounds {d : ℕ → ℕ} (h : ∀ i, 1 ≤ d i ∧ d i ≤ 9) (i : ℕ) :
    0 < decTail d i ∧ decTail d i ≤ 1 := by
  have hs := decSummable d (fun n => (h n).2) i
  constructor
  · apply lt_of_lt_of_le _ (hs.le_tsum 0 (fun _ _ => by positivity))
    simpa using (div_pos (by exact_mod_cast (h i).1 : (0:ℝ) < d i) (by norm_num : (0:ℝ) < 10))
  · apply le_trans _ geomSum.tsum_eq.le
    apply hs.tsum_le_tsum _ geomSum.summable
    intro j
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast (h (i+j)).2)
      (by norm_num)) (by positivity)

private theorem decTail_step {d : ℕ → ℕ} (hd : ∀ n, d n ≤ 9) (i : ℕ) :
    10 * decTail d i = d i + decTail d (i+1) := by
  rw [decTail, (decSummable d hd i).tsum_eq_zero_add]
  simp only [Nat.add_zero, pow_zero, mul_one, mul_add, mul_div_cancel₀ _ (by norm_num : (10:ℝ)≠0)]
  rw [← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro j
  rw [show i+(j+1)=i+1+j by omega, pow_succ]
  ring

private theorem decTail_same {d : ℕ → ℕ} (h : ∀ i, 1 ≤ d i ∧ d i ≤ 9) {i j : ℕ}
    (he : decTail d i = decTail d j) : d i = d j ∧ decTail d (i+1) = decTail d (j+1) := by
  have hi := decTail_bounds h (i+1)
  have hj := decTail_bounds h (j+1)
  have hi' := decTail_step (fun n => (h n).2) i
  have hj' := decTail_step (fun n => (h n).2) j
  have he' : d i = d j := by
    rcases lt_trichotomy (d i) (d j) with lt | eq | gt
    · have hb : (d i : ℝ) + 1 ≤ (d j : ℝ) := by exact_mod_cast lt
      linarith
    · exact eq
    · have hb : (d j : ℝ) + 1 ≤ (d i : ℝ) := by exact_mod_cast gt
      linarith
  refine ⟨he', ?_⟩
  rw [he'] at hi'
  linarith

theorem decimal_eventually_periodic {d : ℕ → ℕ} (h : ∀ i, 1 ≤ d i ∧ d i ≤ 9)
    (q : ℚ) (hq : (q : ℝ) = ∑' i : ℕ, (d i : ℝ) / 10^(i+1)) :
    ∃ i k : ℕ, 0 < k ∧ ∀ j, d (i+j+k) = d (i+j) := by
  classical
  have hq' : (q : ℝ) = decTail d 0 := by
    rw [hq, decTail]
    apply tsum_congr
    intro i
    simp only [Nat.zero_add, pow_succ, div_eq_mul_inv, mul_inv_rev, one_mul, inv_pow]
    ring
  have hdpos : (0:ℝ) < q.den := by exact_mod_cast q.pos
  have hz (i : ℕ) : ∃ z : ℤ, (z : ℝ) = q.den * decTail d i := by
    induction i with
    | zero =>
      refine ⟨q.num, ?_⟩
      rw [← hq', Rat.cast_def]
      field_simp
    | succ i hi =>
      obtain ⟨z, hz⟩ := hi
      refine ⟨10*z - q.den * d i, ?_⟩
      push_cast
      have hs := decTail_step (fun n => (h n).2) i
      rw [hz, ← sub_eq_iff_eq_add'.mpr hs]
      ring
  choose z hz using hz
  have hbound (i : ℕ) : z i ∈ Finset.Icc (0:ℤ) (q.den:ℤ) := by
    have ht := decTail_bounds h i
    have ha : 0 ≤ (z i : ℝ) := by rw [hz]; exact mul_nonneg hdpos.le ht.1.le
    have hb : (z i : ℝ) ≤ q.den := by rw [hz]; nlinarith
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩
  obtain ⟨i,j,neq,eq⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ =>
    (⟨z i,hbound i⟩ : {x // x ∈ Finset.Icc (0:ℤ) (q.den:ℤ)}))
  have same : z i = z j := congrArg Subtype.val eq
  wlog hlt : i < j generalizing i j
  · exact this j i neq.symm eq.symm same.symm (by omega)
  have ht : decTail d i = decTail d j := by
    have hr : (z i : ℝ) = (z j : ℝ) := by exact_mod_cast same
    rw [hz, hz] at hr
    exact mul_left_cancel₀ hdpos.ne' hr
  have hall (t : ℕ) : decTail d (i+t) = decTail d (j+t) := by
    induction t with
    | zero => simpa using ht
    | succ t h => exact (decTail_same ‹∀ i, 1 ≤ d i ∧ d i ≤ 9› h).2
  refine ⟨i,j-i,by omega,fun t => ?_⟩
  rw [show i+t+(j-i)=j+t by omega]
  exact (decTail_same h (hall t)).1.symm

end Rest125607

namespace Rest125607

open MeasureTheory Filter Asymptotics
open scoped Topology

private noncomputable def partialStep (f : ℕ → ℂ) : ℝ → ℂ :=
  (Set.Ioi 1).indicator (fun t : ℝ => ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, f n)

/-- Abel continuation of a Dirichlet series whose coefficients have bounded partial sums. -/
noncomputable def abelContinuation (f : ℕ → ℂ) (s : ℂ) : ℂ :=
  s * mellin (partialStep f) (-s)

theorem abelContinuation_differentiableAt {f : ℕ → ℂ} {C : ℝ}
    (hC : ∀ N, ‖∑ n ∈ Finset.Icc 1 N, f n‖ ≤ C) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (abelContinuation f) s := by
  have h0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have bound (t : ℝ) : ‖partialStep f t‖ ≤ C := by
    by_cases ht : t ∈ Set.Ioi (1 : ℝ)
    · simpa [partialStep, Set.indicator_of_mem ht] using hC ⌊t⌋₊
    · simpa [partialStep, Set.indicator_of_notMem ht] using h0
  have hm : Measurable (partialStep f) := by
    apply Measurable.indicator _ measurableSet_Ioi
    exact (measurable_of_countable (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, f n)).comp (by fun_prop)
  have hloc : LocallyIntegrableOn (partialStep f) (Set.Ioi 0) := by
    apply (locallyIntegrableOn_const (s := Set.Ioi 0) C).mono hm.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun t => (bound t).trans (Real.le_norm_self _))
  have htop : partialStep f =O[atTop] (fun t : ℝ => t ^ (-(0:ℝ))) := by
    apply IsBigO.of_bound C (Filter.Eventually.of_forall fun t => ?_)
    simpa using bound t
  have hbot : partialStep f =O[𝓝[>] (0:ℝ)] (fun t : ℝ => t ^ (-(-s.re-1))) := by
    apply IsBigO.of_bound 0
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht
    have ht' : t < 1 := ht
    simp [partialStep, Set.indicator_of_notMem (show t ∉ Set.Ioi (1:ℝ) from not_lt_of_ge ht'.le)]
  have H := mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := -s.re-1) (s := -s)
    hloc htop (by simpa) hbot (by simp)
  exact differentiableAt_id.mul (H.comp s differentiableAt_id.neg)

theorem abelContinuation_eq_LSeries {f : ℕ → ℂ} {s : ℂ}
    (hs : 0 < s.re) (hS : LSeriesSummable f s) {C : ℝ}
    (hC : ∀ N, ‖∑ n ∈ Finset.Icc 1 N, f n‖ ≤ C) :
    abelContinuation f s = LSeries f s := by
  have hO : (fun N => ∑ n ∈ Finset.Icc 1 N, f n) =O[atTop] (fun N : ℕ => (N : ℝ) ^ (0:ℝ)) := by
    apply IsBigO.of_bound C (Filter.Eventually.of_forall fun N => ?_)
    simpa using hC N
  rw [LSeries_eq_mul_integral f le_rfl hs hS hO, abelContinuation, mellin]
  congr 1
  have hi (t : ℝ) : (t : ℂ) ^ (-s-1) • partialStep f t =
      (Set.Ioi (1:ℝ)).indicator (fun t : ℝ => (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, f n) * (t : ℂ) ^ (-(s+1))) t := by
    by_cases ht : t ∈ Set.Ioi (1:ℝ)
    · simp [partialStep, Set.indicator_of_mem ht, sub_eq_add_neg, mul_comm, add_comm]
    · simp [partialStep, Set.indicator_of_notMem ht]
  simp_rw [hi]
  rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi]
  norm_num

end Rest125607

namespace Rest125607

open Complex

/-- The prime logarithms after removal of their linear and quadratic parts. -/
noncomputable def oddLog (z : ℂ) : ℂ := -2 * log (1-z) + log (1-z^2) - 2*z

private theorem logTaylor_three_neg (z : ℂ) : logTaylor 3 (-z) = -z - z^2/2 := by
  norm_num [logTaylor, Finset.sum_range_succ]
  ring

private theorem norm_oddLog {r : ℝ} (hr : r < 1) {z : ℂ} (h : ‖z‖ ≤ r) :
    ‖oddLog z‖ ≤ (3 * (1-r)⁻¹) * ‖z‖^3 := by
  let x := ‖z‖
  have hx : 0 ≤ x := norm_nonneg _
  have hx1 : x < 1 := h.trans_lt hr
  have hx2 : x^2 ≤ x := by nlinarith [mul_nonneg hx (sub_nonneg.mpr hx1.le)]
  have h3 : ‖log (1 - z) + z + z^2/2‖ ≤ x^3 * (1-x)⁻¹ / 3 := by
    have H := norm_log_sub_logTaylor_le 2 (z := -z) (by simpa using hx1)
    rw [show (2:ℕ)+1=3 by decide, logTaylor_three_neg, norm_neg] at H
    convert H using 2 <;> push_cast <;> ring
  have h4 : ‖log (1 - z^2) + z^2‖ ≤ (x^2)^2 * (1-x^2)⁻¹ / 2 := by
    have H := norm_log_one_add_sub_self_le (z := -(z^2)) (by rw [norm_neg, norm_pow]; exact hx2.trans_lt hx1)
    simpa only [norm_neg, norm_pow, sub_neg_eq_add, sub_eq_add_neg, neg_neg] using H
  have hb : (1-x)⁻¹ ≤ (1-r)⁻¹ := inv_anti₀ (by linarith) (by dsimp [x]; linarith)
  have hc : (1-x^2)⁻¹ ≤ (1-r)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  have h₃ := mul_le_mul_of_nonneg_left hb (pow_nonneg hx 3)
  have hx4 : (x^2)^2 ≤ x^3 := by nlinarith [mul_nonneg (pow_nonneg hx 3) (sub_nonneg.mpr hx1.le)]
  have h₄ := mul_le_mul hx4 hc (inv_nonneg.mpr (by linarith)) (pow_nonneg hx 3)
  have hprod : 0 ≤ x^3*(1-r)⁻¹ := mul_nonneg (pow_nonneg hx 3) (inv_nonneg.mpr (by linarith))
  calc
    ‖oddLog z‖ = ‖(-2:ℂ) * (log (1-z) + z + z^2/2) + (log (1-z^2) + z^2)‖ := by
      congr 1; unfold oddLog; ring
    _ ≤ ‖(-2:ℂ) * (log (1-z) + z + z^2/2)‖ + ‖log (1-z^2) + z^2‖ := norm_add_le ..
    _ ≤ (3 * (1-r)⁻¹) * x^3 := by rw [norm_mul]; norm_num; linarith

private theorem differentiableAt_oddLog {z : ℂ} (h : ‖z‖ < 1) : DifferentiableAt ℂ oddLog z := by
  have h₁ : 1-z ∈ slitPlane := by simpa [sub_eq_add_neg] using mem_slitPlane_of_norm_lt_one (z := -z) (by simpa using h)
  have h₂ : 1-z^2 ∈ slitPlane := by
    apply (show 1+ -(z^2) ∈ slitPlane → 1-z^2 ∈ slitPlane from id)
    apply mem_slitPlane_of_norm_lt_one
    rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) h (by decide)
  unfold oddLog
  fun_prop

noncomputable def eulerCorrection (a : Nat.Primes → ℂ) (s : ℂ) : ℂ :=
  ∑' p : Nat.Primes, oddLog (a p * (p : ℂ)^(-s))

private noncomputable def correctionMajorant (p : Nat.Primes) : ℝ :=
  (3 * (1 - (2:ℝ)^(-(2/5:ℝ)))⁻¹) * (p : ℝ)^(-(6/5:ℝ))

private theorem correctionMajorant_summable : Summable correctionMajorant := by
  apply Summable.mul_left
  exact ((Real.summable_nat_rpow.mpr (by norm_num : (-(6/5:ℝ)) < -1)).subtype Nat.Prime)

private theorem primeFactor_bound (a : Nat.Primes → ℂ) (ha : ∀ p, ‖a p‖ ≤ 1) (p : Nat.Primes)
    {s : ℂ} (hs : 2/5 < s.re) : ‖a p * (p : ℂ)^(-s)‖ ≤ (p : ℝ)^(-(2/5:ℝ)) := by
  rw [norm_mul, norm_natCast_cpow_of_pos p.prop.pos, neg_re]
  have hp : (1:ℝ) ≤ p := by exact_mod_cast p.prop.one_le
  exact (mul_le_of_le_one_left (Real.rpow_nonneg (by positivity) _) (ha p)).trans
    (Real.rpow_le_rpow_of_exponent_le hp (by linarith))

private theorem primeBase_bound (p : Nat.Primes) : (p : ℝ)^(-(2/5:ℝ)) ≤ (2:ℝ)^(-(2/5:ℝ)) :=
  Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast p.prop.two_le) (by norm_num)

private theorem primeCorrection_bound (a : Nat.Primes → ℂ) (ha : ∀ p, ‖a p‖ ≤ 1)
    (p : Nat.Primes) {s : ℂ} (hs : 2/5 < s.re) :
    ‖oddLog (a p * (p : ℂ)^(-s))‖ ≤ correctionMajorant p := by
  have h₁ := primeFactor_bound a ha p hs
  have h₂ := h₁.trans (primeBase_bound p)
  have hr : (2:ℝ)^(-(2/5:ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  refine (norm_oddLog hr h₂).trans ?_
  unfold correctionMajorant
  have he : ((p : ℝ)^(-(2/5:ℝ)))^3 = (p : ℝ)^(-(6/5:ℝ)) := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  rw [← he]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₁ 3) (by positivity)

theorem oddLog_prime_summable (a : Nat.Primes → ℂ) (ha : ∀ p, ‖a p‖ ≤ 1)
    {s : ℂ} (hs : 2/5 < s.re) : Summable (fun p : Nat.Primes => oddLog (a p * (p : ℂ)^(-s))) :=
  correctionMajorant_summable.of_norm_bounded (fun p => primeCorrection_bound a ha p hs)

theorem eulerCorrection_differentiableOn (a : Nat.Primes → ℂ) (ha : ∀ p, ‖a p‖ ≤ 1) :
    DifferentiableOn ℂ (eulerCorrection a) {s : ℂ | 2/5 < s.re} := by
  have hopen : IsOpen {s : ℂ | 2/5 < s.re} := isOpen_lt continuous_const continuous_re
  apply differentiableOn_tsum_of_summable_norm correctionMajorant_summable _ hopen
    (fun p s hs => primeCorrection_bound a ha p hs)
  intro p s hs
  have hr : (2:ℝ)^(-(2/5:ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hz := ((primeFactor_bound a ha p hs).trans (primeBase_bound p)).trans_lt hr
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  have hf : DifferentiableAt ℂ (fun w : ℂ => a p * (p : ℂ)^(-w)) s :=
    (differentiableAt_const (a p)).mul (differentiableAt_id.neg.const_cpow (Or.inl hp))
  exact ((differentiableAt_oddLog hz).comp s hf).differentiableWithinAt

end Rest125607

namespace Rest125607

open OMA.S_oeis_a125607

noncomputable def character : DirichletCharacter ℂ 8 := ZMod.χ₈.ringHomComp (Int.castRingHom ℂ)

noncomputable abbrev principal : DirichletCharacter ℂ 8 := 1

theorem character_apply (n : ℕ) : character n = (ZMod.χ₈ n : ℤ) := rfl

theorem character_sq (x : ZMod 8) : character x ^ 2 = principal x := by
  have ht := (ZMod.isQuadratic_χ₈.comp (Int.castRingHom ℂ)).sq_eq_one
  rw [← MulChar.pow_apply' character (by decide : 2 ≠ 0) x]
  exact congrArg (fun c : DirichletCharacter ℂ 8 => c x) ht

private theorem odd_prime_unit (p : ℕ) (hp : p.Prime) (hn : p ≠ 2) : IsUnit (p : ZMod 8) := by
  apply (ZMod.isUnit_iff_coprime p 8).2
  change p.Coprime (2^3)
  exact ((Nat.coprime_two_right).2 (hp.odd_of_ne_two hn)).pow_right _

theorem character_nonprincipal : character ≠ principal := by
  intro h
  have he := congrArg (fun c : DirichletCharacter ℂ 8 => c (3:ℕ)) h
  rw [character_apply, ZMod.χ₈_nat_eq_if_mod_eight, MulChar.one_apply (odd_prime_unit 3 (by decide) (by decide))] at he
  norm_num at he

noncomputable def primeCoeffs (k : ℕ) (b : ℤ) (n : ℕ) : ℂ :=
  if n.Prime then k * character n - b * principal n else 0

private theorem bounded_period_sums {i k : ℕ} (hk : 0 < k) (v : ℕ → ℂ)
    (hper : ∀ j, v (i+j+k) = v (i+j)) (hz : ∑ j ∈ Finset.range k, v (i+j) = 0) :
    ∃ C : ℝ, ∀ n, ‖∑ j ∈ Finset.range n, v j‖ ≤ C := by
  let P (n : ℕ) := ∑ j ∈ Finset.range n, v j
  have hstep (n : ℕ) : P (n+1) = P n + v n := Finset.sum_range_succ ..
  have he (j : ℕ) : P (i+j+k) = P (i+j) := by
    induction j with
    | zero => simp [P, Finset.sum_range_add, hz]
    | succ j ih =>
      rw [show i+(j+1)+k=(i+j+k)+1 by omega, show i+(j+1)=(i+j)+1 by omega,
        hstep, hstep, ih, hper]
  refine ⟨∑ j ∈ Finset.range (i+k), ‖P j‖, ?_⟩
  intro n
  change ‖P n‖ ≤ _
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < i+k
    · exact Finset.single_le_sum (fun j _ => norm_nonneg (P j)) (Finset.mem_range.mpr hn)
    · have hfix := he (n-i-k)
      rw [show i+(n-i-k)+k=n by omega, show i+(n-i-k)=n-k by omega] at hfix
      rw [hfix]
      exact ih (n-k) (by omega)

private theorem sum_prime_indices (v : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (if n.Prime then v n else 0) =
      ∑ j ∈ Finset.range (Nat.count Nat.Prime (N+1)), v (Nat.nth Nat.Prime j) := by
  induction N with
  | zero => simp [Nat.count_succ, Nat.not_prime_zero]
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N+1), ih, Nat.count_succ Nat.Prime (N+1)]
    by_cases h : (N+1).Prime
    · rw [if_pos h, if_pos h, Finset.sum_range_succ, Nat.nth_count h]
    · simp [h]

private theorem chi_sign (n : ℕ) :
    ZMod.χ₈ (Nat.nth Nat.Prime (n+3)) = 1 ∨ ZMod.χ₈ (Nat.nth Nat.Prime (n+3)) = -1 := by
  let p := Nat.nth Nat.Prime (n+3)
  have hp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have h7 : 7 ≤ p := by simpa [p] using (Nat.nth_monotone Nat.infinite_setOfPred_prime (show 3 ≤ n+3 by omega))
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega : p ≠ 2))
  change ZMod.χ₈ p = 1 ∨ ZMod.χ₈ p = -1
  rw [ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by omega : p%2 ≠ 0)]
  split <;> simp

/-- Rationality forces a bounded, integral centered prime race. -/
theorem rational_bounded_race (q : ℚ) (hq : (q:ℝ) = residueConstant) :
    ∃ (k : ℕ) (b : ℤ) (C : ℝ), 0 < k ∧ ∀ N, ‖∑ n ∈ Finset.Icc 1 N, primeCoeffs k b n‖ ≤ C := by
  obtain ⟨i,k,hk,hper⟩ := decimal_eventually_periodic term_bounds q hq
  let p := Nat.nth Nat.Prime
  let I := i+3
  have hchar (j : ℕ) : ZMod.χ₈ (p (I+j+k)) = ZMod.χ₈ (p (I+j)) := by
    have e : (ZMod.χ₈ (p (i+j+k+3)) = 1) ↔ ZMod.χ₈ (p (i+j+3)) = 1 := by
      rw [← term_eq_one_iff, ← term_eq_one_iff, hper]
    have ha := chi_sign (i+j+k)
    have hb := chi_sign (i+j)
    dsimp [I]
    rw [show i+3+j+k=i+j+k+3 by omega, show i+3+j=i+j+3 by omega]
    change ZMod.χ₈ (p (i+j+k+3)) = 1 ∨ ZMod.χ₈ (p (i+j+k+3)) = -1 at ha
    change ZMod.χ₈ (p (i+j+3)) = 1 ∨ ZMod.χ₈ (p (i+j+3)) = -1 at hb
    grind
  have htriv (j : ℕ) : principal (p (I+j)) = 1 := by
    have h7 : 7 ≤ p (I+j) := by
      simpa [p] using (Nat.nth_monotone Nat.infinite_setOfPred_prime (show 3 ≤ I+j by dsimp [I]; omega))
    exact MulChar.one_apply (odd_prime_unit (p (I+j))
      (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _) (by omega))
  let b : ℤ := ∑ j ∈ Finset.range k, ZMod.χ₈ (p (I+j))
  let v (n : ℕ) : ℂ := k * character n - b * principal n
  have hsum : ∑ j ∈ Finset.range k, v (p (I+j)) = 0 := by
    simp only [v, htriv, mul_one, character_apply, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp [b]
  obtain ⟨C,hC⟩ := bounded_period_sums (i := I) hk (fun j => v (p j)) (by
    intro j
    dsimp only [v]
    rw [character_apply, character_apply, hchar j, show I+j+k=I+(j+k) by omega, htriv, htriv]) hsum
  refine ⟨k,b,C,hk,fun N => ?_⟩
  change ‖∑ n ∈ Finset.Icc 1 N, (if n.Prime then v n else 0)‖ ≤ C
  rw [sum_prime_indices]
  exact hC _

end Rest125607

namespace Rest125607

open Complex DirichletCharacter

private noncomputable def primeTerm (c : DirichletCharacter ℂ 8) (s : ℂ) (p : Nat.Primes) : ℂ :=
  c p * (p : ℂ)^(-s)

private noncomputable def primeLog (c : DirichletCharacter ℂ 8) (s : ℂ) : ℂ :=
  ∑' p : Nat.Primes, -log (1 - primeTerm c s p)

private theorem primeTerm_norm (c : DirichletCharacter ℂ 8) (s : ℂ) (p : Nat.Primes) :
    ‖primeTerm c s p‖ ≤ (p : ℝ)^(-s.re) := by
  rw [primeTerm, norm_mul, norm_natCast_cpow_of_pos p.prop.pos, neg_re]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (by positivity) _) (c.norm_le_one _)

private theorem primeTerm_summable (c : DirichletCharacter ℂ 8) {s : ℂ} (hs : 1 < s.re) :
    Summable (primeTerm c s) := by
  have h := (Real.summable_nat_rpow.mpr (by linarith : -s.re < -1)).subtype Nat.Prime
  exact h.of_norm_bounded (primeTerm_norm c s)

private theorem primeLog_summable (c : DirichletCharacter ℂ 8) {s : ℂ} (hs : 1 < s.re) :
    Summable fun p : Nat.Primes => -log (1 - primeTerm c s p) := by
  apply ((primeTerm_summable c hs).norm.mul_left (3/2:ℝ)).of_norm_bounded
  intro p
  have hp : (2:ℝ) ≤ p := by exact_mod_cast p.prop.two_le
  have hsmall : ‖primeTerm c s p‖ ≤ 1/2 := by
    apply (primeTerm_norm c s p).trans
    have h₁ := Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ p) (by linarith : -s.re ≤ -1)
    exact h₁.trans (by rw [Real.rpow_neg_one]; simpa only [one_div] using inv_anti₀ (by norm_num : (0:ℝ) < 2) hp)
  simpa [sub_eq_add_neg] using norm_log_one_add_half_le_self (z := -primeTerm c s p) (by simpa using hsmall)

private theorem exp_primeLog (c : DirichletCharacter ℂ 8) {s : ℂ} (hs : 1 < s.re) :
    exp (primeLog c s) = LFunction c s := by
  rw [LFunction_eq_LSeries c hs]
  exact c.LSeries_eulerProduct_exp_log hs

private theorem primeLog_identity (c : DirichletCharacter ℂ 8)
    (hχ : ∀ x, c x ^ 2 = principal x) {s : ℂ} (hs : 1 < s.re) :
    2 * primeLog c s - primeLog principal (2*s) =
    2 * ∑' p : Nat.Primes, primeTerm c s p + eulerCorrection (fun p => c p) s := by
  have hs' : 1 < (2*s).re := by simp; linarith
  have hl := ((primeLog_summable c hs).hasSum.mul_left 2).sub (primeLog_summable principal hs').hasSum
  have hr := ((primeTerm_summable c hs).hasSum.mul_left 2).add (oddLog_prime_summable
    (fun p => c p) (fun p => c.norm_le_one _) (by linarith : (2/5:ℝ) < s.re)).hasSum
  apply HasSum.unique _ hr
  apply hl.congr_fun
  intro p
  have hsq : (primeTerm c s p)^2 = primeTerm principal (2*s) p := by
    simp only [primeTerm, mul_pow, hχ]
    rw [show -(2*s)=2*(-s) by ring, cpow_ofNat_mul]
  change 2 * primeTerm c s p + oddLog (primeTerm c s p) = 2 * (-log (1 - primeTerm c s p)) - (-log (1 - primeTerm principal (2*s) p))
  rw [← hsq]
  unfold oddLog primeTerm
  ring

private theorem principal_sq (x : ZMod 8) : principal x^2 = principal x := by
  rw [← MulChar.pow_apply' principal (by decide : 2 ≠ 0) x]
  simp [principal]

set_option maxHeartbeats 1000000 in
private theorem centered_lseries {k : ℕ} {b : ℤ} {s : ℂ} (hs : 1 < s.re) {C : ℝ}
    (hC : ∀ N, ‖∑ n ∈ Finset.Icc 1 N, primeCoeffs k b n‖ ≤ C) :
    abelContinuation (primeCoeffs k b) s = k * ∑' p : Nat.Primes, primeTerm character s p -
      b * ∑' p : Nat.Primes, primeTerm principal s p := by
  let v (n : ℕ) : ℂ := (k * character n - b * principal n) * (n : ℂ)^(-s)
  have hsum : HasSum (fun p : Nat.Primes => v p) (k * ∑' p : Nat.Primes, primeTerm character s p -
      b * ∑' p : Nat.Primes, primeTerm principal s p) := by
    apply (((primeTerm_summable character hs).hasSum.mul_left (k:ℂ)).sub
      ((primeTerm_summable principal hs).hasSum.mul_left (b:ℂ))).congr_fun
    intro p
    dsimp [v, primeTerm]
    ring
  have he (n : ℕ) : LSeries.term (primeCoeffs k b) s n = ({p : ℕ | p.Prime}.indicator v) n := by
    by_cases hp : n.Prime
    · simp only [LSeries.term_of_ne_zero hp.ne_zero, primeCoeffs, if_pos hp,
        Set.indicator_of_mem (show n ∈ {p : ℕ | p.Prime} from hp), v, cpow_neg, div_eq_mul_inv]
    · by_cases hn : n = 0
      · subst n; simp [Set.indicator_of_notMem (show 0 ∉ {p : ℕ | p.Prime} from hp)]
      · simp [LSeries.term_of_ne_zero hn, primeCoeffs, hp]
  have hseries : LSeriesSummable (primeCoeffs k b) s :=
    ((summable_subtype_iff_indicator (f := v) (s := {p : ℕ | p.Prime})).mp hsum.summable).congr (fun n => (he n).symm)
  rw [abelContinuation_eq_LSeries (by linarith) hseries hC, LSeries]
  simp_rw [he]
  rw [← tsum_subtype {p : ℕ | p.Prime} v]
  exact hsum.tsum_eq

noncomputable def continuedLog (k : ℕ) (b : ℤ) (s : ℂ) : ℂ :=
  2 * abelContinuation (primeCoeffs k b) s +
    k * eulerCorrection (fun p => character p) s - b * eulerCorrection (fun p => principal p) s

theorem continuedLog_differentiableOn {k : ℕ} {b : ℤ} {C : ℝ}
    (hC : ∀ N, ‖∑ n ∈ Finset.Icc 1 N, primeCoeffs k b n‖ ≤ C) :
    DifferentiableOn ℂ (continuedLog k b) {s : ℂ | 2/5 < s.re} := by
  have ha : DifferentiableOn ℂ (abelContinuation (primeCoeffs k b)) {s : ℂ | 2/5 < s.re} :=
    fun s hs => (abelContinuation_differentiableAt hC (lt_trans (by norm_num) hs)).differentiableWithinAt
  have hχ := eulerCorrection_differentiableOn (fun p => character p) (fun p => character.norm_le_one _)
  have hT := eulerCorrection_differentiableOn (fun p => principal p) (fun p => principal.norm_le_one _)
  exact (((differentiableOn_const (2:ℂ)).mul ha).add ((differentiableOn_const (k:ℂ)).mul hχ)).sub ((differentiableOn_const (b:ℂ)).mul hT)

theorem product_identity {k a b : ℕ} {C : ℝ} {s : ℂ} (hs : 1 < s.re)
    (hC : ∀ N, ‖∑ n ∈ Finset.Icc 1 N, primeCoeffs k ((a:ℤ)-b) n‖ ≤ C) :
    (LFunction character s)^(2*k) * (LFunction principal s)^(2*b) * (LFunction principal (2*s))^a =
    exp (continuedLog k ((a:ℤ)-b) s) * (LFunction principal s)^(2*a) * (LFunction principal (2*s))^(k+b) := by
  have hc := primeLog_identity character character_sq hs
  have ht := primeLog_identity principal principal_sq hs
  have hsum := centered_lseries hs hC
  have hlin : ((2*k : ℕ):ℂ)*primeLog character s + ((2*b:ℕ):ℂ)*primeLog principal s +
        a*primeLog principal (2*s) = continuedLog k ((a:ℤ)-b) s +
        ((2*a:ℕ):ℂ)*primeLog principal s + ((k+b:ℕ):ℂ)*primeLog principal (2*s) := by
    unfold continuedLog
    rw [hsum]
    push_cast
    linear_combination (k:ℂ)*hc - ((a:ℂ)-b)*ht
  have hy := congrArg exp hlin
  have hs' : 1 < (2*s).re := by simp; linarith
  simpa only [exp_add, exp_nat_mul, exp_primeLog character hs, exp_primeLog principal hs, exp_primeLog principal hs'] using hy

end Rest125607

namespace Rest125607

open Complex Filter DirichletCharacter
open scoped Topology

theorem pole_contradiction {α : Type*} {l : Filter α} [l.NeBot] {t f g h : α → ℂ}
    {A B H : ℂ} {n : ℕ} (hn : 0 < n) (ht : Tendsto t l (𝓝 0))
    (hf : Tendsto f l (𝓝 A)) (hg : Tendsto g l (𝓝 B)) (hB : B ≠ 0)
    (hh : Tendsto (fun x => t x * h x) l (𝓝 H)) (hH : H ≠ 0)
    (he : ∀ᶠ x in l, f x = g x * (h x)^n) : False := by
  have hleft : Tendsto (fun x => (t x)^n * f x) l (𝓝 0) := by
    simpa [zero_pow hn.ne'] using (ht.pow n).mul hf
  have hright := hg.mul (hh.pow n)
  have heq : (fun x => (t x)^n * f x) =ᶠ[l] fun x => g x * (t x * h x)^n := by
    filter_upwards [he] with x hx
    rw [hx, mul_pow]; ring
  exact (mul_ne_zero hB (pow_ne_zero _ hH)) (tendsto_nhds_unique_of_eventuallyEq hleft hright heq).symm

noncomputable def rightOne (x : ℝ) : ℂ := 1+x

theorem tendsto_rightZero : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] 0) (𝓝 0) := by
  simpa using (continuous_ofReal.continuousAt (x := (0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))

theorem tendsto_rightOne : Tendsto rightOne (𝓝[>] 0) (𝓝 1) := by
  unfold rightOne
  simpa only [add_zero] using (tendsto_const_nhds (x := (1:ℂ))).add tendsto_rightZero

theorem rightOne_re (x : ℝ) (hx : 0 < x) : 1 < (rightOne x).re := by simpa [rightOne] using hx

theorem rightOne_principal_pole : Tendsto (fun x : ℝ => (x:ℂ) * LFunction principal (rightOne x))
    (𝓝[>] 0) (𝓝 (1/2:ℂ)) := by
  have ht : Tendsto rightOne (𝓝[>] 0) (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_iff.mpr ⟨tendsto_rightOne, ?_⟩
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)] with x hx
    have hy := rightOne_re x hx
    exact fun he => by simp only [Set.mem_singleton_iff] at he; rw [he] at hy; simp at hy
  have h := (LFunctionTrivChar_residue_one (N := 8)).comp ht
  have hfac : (8:ℕ).primeFactors = {2} := by
    change (2^3:ℕ).primeFactors = {2}
    rw [Nat.primeFactors_pow 2 (by decide : (3:ℕ) ≠ 0), Nat.prime_two.primeFactors]
  have hv : (1:ℂ)-2⁻¹=1/2 := by norm_num
  simpa [Function.comp_def, rightOne, hfac, LFunctionTrivChar, principal, hv] using h

end Rest125607

namespace Rest125607

open Complex Filter DirichletCharacter OMA.S_oeis_a125607
open scoped Topology

private theorem continuedLog_diff {k : ℕ} {b : ℤ} {C : ℝ} {s : ℂ}
    (hC : ∀ N, ‖∑ n ∈ Finset.Icc 1 N, primeCoeffs k b n‖ ≤ C) (hs : 2/5 < s.re) :
    DifferentiableAt ℂ (continuedLog k b) s :=
  (continuedLog_differentiableOn hC).differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds hs)

private theorem centered_mean_zero {k : ℕ} {b : ℤ} {C : ℝ}
    (hC : ∀ N, ‖∑ n ∈ Finset.Icc 1 N, primeCoeffs k b n‖ ≤ C) : b = 0 := by
  have hχ : Tendsto (fun x => LFunction character (rightOne x)) (𝓝[>] 0) (𝓝 (LFunction character 1)) :=
    (differentiable_LFunction character_nonprincipal 1).continuousAt.tendsto.comp tendsto_rightOne
  have hχ₀ : LFunction character 1 ≠ 0 := LFunction_ne_zero_of_one_le_re character (.inl character_nonprincipal) (by simp)
  have hT : Tendsto (fun x => LFunction principal (2 * rightOne x)) (𝓝[>] 0) (𝓝 (LFunction principal 2)) := by
    apply (differentiableAt_LFunction principal (2:ℂ) (.inl (by norm_num))).continuousAt.tendsto.comp
    simpa only [mul_one] using (tendsto_const_nhds (x := (2:ℂ))).mul tendsto_rightOne
  have hT₀ : LFunction principal 2 ≠ 0 := LFunction_ne_zero_of_one_le_re principal (.inr (by norm_num)) (by norm_num)
  have hE : Tendsto (fun x => exp (continuedLog k b (rightOne x))) (𝓝[>] 0) (𝓝 (exp (continuedLog k b 1))) :=
    continuous_exp.continuousAt.tendsto.comp ((continuedLog_diff hC (show 2/5 < (1:ℂ).re by norm_num)).continuousAt.tendsto.comp tendsto_rightOne)
  cases b with
  | ofNat a =>
    by_cases ha : a = 0
    · simp [ha]
    exfalso
    have hC' : ∀ N, ‖∑ n ∈ Finset.Icc 1 N, primeCoeffs k ((a:ℤ)-(0:ℕ)) n‖ ≤ C := by simpa using hC
    apply pole_contradiction (n := 2*a) (by omega) tendsto_rightZero ((hχ.pow (2*k)).mul (hT.pow a))
      (hE.mul (hT.pow k)) (mul_ne_zero (exp_ne_zero _) (pow_ne_zero _ hT₀)) rightOne_principal_pole (by norm_num)
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi 0) (a := (0:ℝ))] with x hx
    simpa [mul_comm, mul_assoc, mul_left_comm] using product_identity (a := a) (b := 0) (rightOne_re x hx) hC'
  | negSucc a =>
    exfalso
    have hb : ((0:ℕ):ℤ) - (a+1:ℕ) = Int.negSucc a := by omega
    have hC' : ∀ N, ‖∑ n ∈ Finset.Icc 1 N, primeCoeffs k (((0:ℕ):ℤ)-(a+1:ℕ)) n‖ ≤ C := by rw [hb]; exact hC
    apply pole_contradiction (n := 2*(a+1)) (by omega) tendsto_rightZero (hE.mul (hT.pow (k+(a+1))))
      (hχ.pow (2*k)) (pow_ne_zero _ hχ₀) rightOne_principal_pole (by norm_num)
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi 0) (a := (0:ℝ))] with x hx
    have H := (product_identity (a := 0) (b := a+1) (rightOne_re x hx) hC').symm
    rw [hb] at H
    simpa [mul_comm, mul_assoc, mul_left_comm] using H

private theorem extended_product {k : ℕ} {C : ℝ}
    (hC : ∀ N, ‖∑ n ∈ Finset.Icc 1 N, primeCoeffs k 0 n‖ ≤ C) :
    Set.EqOn (fun z => (LFunction character z)^(2*k))
      (fun z => exp (continuedLog k 0 z) * (LFunction principal (2*z))^k) {s : ℂ | 1/2 < s.re} := by
  let U := {s : ℂ | 1/2 < s.re}
  have hopen : IsOpen U := isOpen_lt continuous_const continuous_re
  have hconn : IsPreconnected U := (convex_halfSpace_gt reCLM.toLinearMap.isLinear (1/2:ℝ)).isPreconnected
  have hleft : DifferentiableOn ℂ (fun z => (LFunction character z)^(2*k)) U :=
    (differentiable_LFunction character_nonprincipal).differentiableOn.pow _
  have hright : DifferentiableOn ℂ (fun z => exp (continuedLog k 0 z) * (LFunction principal (2*z))^k) U := by
    intro z hz
    have hz' : 1/2 < z.re := hz
    have h2 : 2*z ≠ 1 := by
      intro h
      have hh := congrArg Complex.re h
      simp at hh
      linarith
    have hh := (differentiableAt_LFunction principal (2*z) (.inl h2)).comp z
      ((differentiableAt_const (2:ℂ)).mul differentiableAt_id)
    exact (((continuedLog_diff hC (by linarith : 2/5 < z.re)).cexp).mul (hh.pow k)).differentiableWithinAt
  apply (hleft.analyticOnNhd hopen).eqOn_of_preconnected_of_eventuallyEq (hright.analyticOnNhd hopen) hconn (z₀ := (2:ℂ)) (by norm_num [U])
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds (show (2:ℂ) ∈ {s : ℂ | 1 < s.re} by norm_num)] with z hz
  have hC' : ∀ N, ‖∑ n ∈ Finset.Icc 1 N, primeCoeffs k (((0:ℕ):ℤ)-(0:ℕ)) n‖ ≤ C := by simpa using hC
  simpa using product_identity (a := 0) (b := 0) hz hC'

/-- The decimal constant from the first consecutive quadratic residues is irrational. -/
theorem irrational_residueConstant : Irrational residueConstant := by
  rintro ⟨q, hq⟩
  obtain ⟨k,b,C,hk,hC⟩ := rational_bounded_race q hq
  have hb := centered_mean_zero hC
  subst b
  let s (x : ℝ) := rightOne x / 2
  have hs : Tendsto s (𝓝[>] 0) (𝓝 (1/2:ℂ)) := tendsto_rightOne.div_const _
  have hχ := (differentiable_LFunction character_nonprincipal (1/2:ℂ)).continuousAt.tendsto.comp hs
  have hE := continuous_exp.continuousAt.tendsto.comp ((continuedLog_diff hC
    (show 2/5 < (1/2:ℂ).re by norm_num)).continuousAt.tendsto.comp hs)
  apply pole_contradiction hk tendsto_rightZero (hχ.pow (2*k)) hE (exp_ne_zero _) rightOne_principal_pole (by norm_num)
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi 0) (a := (0:ℝ))] with x hx
  have hx' : 0 < x := hx
  have H := extended_product hC (x := s x) (show 1/2 < (s x).re by dsimp [s, rightOne]; norm_num; linarith)
  have hdouble : 2 * s x = rightOne x := by dsimp [s]; ring
  change (LFunction character (s x))^(2*k) = exp (continuedLog k 0 (s x)) * (LFunction principal (rightOne x))^k
  simpa only [hdouble] using H

end Rest125607

theorem OMA.solution : type_of% @OMA.S_oeis_a125607.main :=
  Rest125607.irrational_residueConstant
