import OMAStatements.S_mo_262897

open OMA.S_mo_262897
open scoped BigOperators

noncomputable section

private abbrev Indices := Fin 2 → Fin 3
private abbrev TwoFactors := Factors (fun _ : Fin 2 => 3)

private def atPair (i j : Fin 3) : Indices := ![i, j]

private def order (i : Fin 3) : ℕ := ![0, 1, 3] i

private def curve : TwoFactors :=
  fun _ i => PowerSeries.monomial (order i) 1

private lemma curve_jet_general (n : ℕ) (x : Indices) :
    jet curve n x = if n = order (x 0) + order (x 1) then 1 else 0 := by
  simp [jet, curve, Fin.prod_univ_two, PowerSeries.monomial_mul_monomial,
    PowerSeries.coeff_monomial]

private lemma curve_jet (n : ℕ) (i j : Fin 3) :
    jet curve n (atPair i j) = if n = order i + order j then 1 else 0 :=
  by simpa [atPair] using curve_jet_general n (atPair i j)

private lemma curve_analytic : AnalyticAtOrigin curve := by
  refine ⟨fun a => ⟨0, ?_⟩, 1, zero_lt_one, ?_⟩
  · simp [curve, order]
  · intro a i z _
    refine summable_of_ne_finset_zero (s := {order i}) (fun n hn => ?_)
    have hne : n ≠ order i := by simpa using hn
    simp [curve, PowerSeries.coeff_monomial, hne]

private def readOff (i : Fin 6) : Indices :=
  ![atPair 0 0, atPair 0 1, atPair 1 1, atPair 0 2, atPair 1 2, atPair 2 2] i

private lemma order_readOff (i : Fin 6) :
    order (readOff i 0) + order (readOff i 1) = jumpOrders 5 6 i := by
  fin_cases i <;> decide

private lemma jump_injective : Function.Injective (jumpOrders 5 6) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  unfold jumpOrders at h
  split at h <;> split at h <;> omega

private lemma curve_independent :
    LinearIndependent ℂ (fun j : Fin 6 => jet curve (jumpOrders 5 6 j)) := by
  rw [Fintype.linearIndependent_iff]
  intro c h i
  have e := congrFun h (readOff i)
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, curve_jet_general,
    order_readOff, jump_injective.eq_iff, mul_ite] using e

private lemma in_jetSpan (g : TwoFactors) (k n : ℕ) (hn : n ≤ k) :
    jet g n ∈ jetSpan g (fun j : Fin (k + 1) => j.val) :=
  Submodule.subset_span ⟨⟨n, Nat.lt_succ_of_le hn⟩, rfl⟩

private lemma span_zero_at {r : ℕ} {g : TwoFactors} {orders : Fin r → ℕ}
    {v : Indices → ℂ} (hv : v ∈ jetSpan g orders) (x : Indices)
    (hz : ∀ j, jet g (orders j) x = 0) : v x = 0 := by
  change v ∈ Submodule.span ℂ (Set.range fun j : Fin r => jet g (orders j)) at hv
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hv
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hz] using (congrFun hc x).symm

private lemma expand_first_flag {v : Indices → ℂ}
    (h : v ∈ jetSpan curve (fun j : Fin 2 => j.val)) :
    ∃ c : Fin 2 → ℂ, ∀ x, v x = c 0 * jet curve 0 x + c 1 * jet curve 1 x := by
  change v ∈ Submodule.span ℂ (Set.range fun j : Fin 2 => jet curve j.val) at h
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
  refine ⟨c, fun x => ?_⟩
  simpa only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, Fin.val_zero,
    Fin.val_one] using (congrFun hc x).symm

private def entry (g : TwoFactors) (i j : Fin 3) : PowerSeries ℂ :=
  g 0 i * g 1 j

private lemma coeff_entry (g : TwoFactors) (n : ℕ) (i j : Fin 3) :
    PowerSeries.coeff n (entry g i j) = jet g n (atPair i j) := by
  simp [jet, entry, atPair, Fin.prod_univ_two]

private lemma minor (g : TwoFactors) (i j : Fin 3) :
    entry g 0 0 * entry g i j = entry g 0 j * entry g i 0 := by
  unfold entry
  ring

private lemma minor_zero (g : TwoFactors) :
    jet g 0 (atPair 0 0) * jet g 0 (atPair 1 1) =
      jet g 0 (atPair 0 1) * jet g 0 (atPair 1 0) := by
  have h := congrArg (PowerSeries.constantCoeff (R := ℂ)) (minor g 1 1)
  simpa only [map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_entry] using h

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_262897.main) := by
  intro h
  have gap : ∀ n, 5 ≤ n → n < 6 → jet curve n ∈
      jetSpan curve (fun j : Fin 5 => j.val) := by
    intro n hn hm
    have hn5 : n = 5 := by omega
    subst n
    have hz : jet curve 5 = 0 := by
      funext x
      rw [curve_jet_general]
      change (if 5 = order (x 0) + order (x 1) then (1 : ℂ) else 0) = 0
      generalize x 0 = i
      generalize x 1 = j
      fin_cases i <;> fin_cases j <;> norm_num [order]
    rw [hz]
    exact Submodule.zero_mem _
  obtain ⟨g, hg, hflags, hjump⟩ :=
    h 2 (fun _ => 3) curve 5 6 (by omega) (by omega) curve_analytic curve_independent gap
  have hfirst := hflags 1 (by omega) (by omega)
  have hconstant : jet g 0 ∈ jetSpan curve (fun j : Fin 2 => j.val) := by
    rw [← hfirst]
    exact in_jetSpan g 1 0 (by omega)
  obtain ⟨c, hc⟩ := expand_first_flag hconstant
  have h01 : jet g 0 (atPair 0 1) = c 1 := by simpa [curve_jet, order] using hc (atPair 0 1)
  have h10 : jet g 0 (atPair 1 0) = c 1 := by simpa [curve_jet, order] using hc (atPair 1 0)
  have h11 : jet g 0 (atPair 1 1) = 0 := by simpa [curve_jet, order] using hc (atPair 1 1)
  have hc1 : c 1 = 0 := by
    have e := minor_zero g
    rw [h11, mul_zero, h01, h10] at e
    exact (mul_eq_zero.mp e.symm).elim id id
  obtain ⟨i, hi⟩ := hg.1 0
  obtain ⟨j, hj⟩ := hg.1 1
  have hnonzero : jet g 0 (atPair i j) ≠ 0 := by
    rw [← coeff_entry, PowerSeries.coeff_zero_eq_constantCoeff_apply, entry, map_mul]
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using mul_ne_zero hi hj
  have hc0 : c 0 ≠ 0 := by
    intro e
    exact hnonzero (by simpa [e, hc1] using hc (atPair i j))
  have hunit : IsUnit (entry g 0 0) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    apply isUnit_iff_ne_zero.mpr
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_entry]
    simpa [hc1, curve_jet, order, hc (atPair 0 0)] using hc0

  -- Matching the second osculating space makes both off-diagonal entries vanish to order three.
  have hsecond := hflags 2 (by omega) (by omega)
  have hvanishes (i j : Fin 3) (hij : order i + order j = 3) :
      (PowerSeries.X : PowerSeries ℂ) ^ 3 ∣ entry g i j := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro n hn
    rw [coeff_entry]
    have hmem : jet g n ∈ jetSpan curve (fun j : Fin 3 => j.val) := by
      rw [← hsecond]
      exact in_jetSpan g 2 n (by omega)
    refine span_zero_at hmem (atPair i j) ?_
    intro a
    have ha := a.isLt
    change jet curve a.val (atPair i j) = 0
    rw [curve_jet, hij, if_neg (show a.val ≠ 3 by omega)]
  obtain ⟨a, ha⟩ := hvanishes 0 2 (by decide)
  obtain ⟨b, hb⟩ := hvanishes 2 0 (by decide)
  have hright : (PowerSeries.X : PowerSeries ℂ) ^ 6 ∣ entry g 0 2 * entry g 2 0 := by
    refine ⟨a * b, ?_⟩
    rw [ha, hb]
    rw [show (6 : ℕ) = 3 + 3 by decide, pow_add]
    ring
  obtain ⟨u, hu⟩ := hunit
  obtain ⟨v, hv⟩ := hright
  have hcorner : (PowerSeries.X : PowerSeries ℂ) ^ 6 ∣ entry g 2 2 := by
    refine ⟨↑(u⁻¹) * v, ?_⟩
    calc
      entry g 2 2 = ↑(u⁻¹) * (entry g 0 0 * entry g 2 2) := by
        rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
      _ = (PowerSeries.X : PowerSeries ℂ) ^ 6 * (↑(u⁻¹) * v) := by
        rw [minor g 2 2, hv]
        ring
  have hmem : jet curve 6 ∈ jetSpan g (fun j : Fin 6 => j.val) := by
    rw [hjump]
    exact Submodule.subset_span ⟨(5 : Fin 6), rfl⟩
  have hz := span_zero_at hmem (atPair 2 2) (fun a => by
    change jet g a.val (atPair 2 2) = 0
    rw [← coeff_entry]
    exact PowerSeries.X_pow_dvd_iff.mp hcorner a.val a.isLt)
  simp [curve_jet, order] at hz
