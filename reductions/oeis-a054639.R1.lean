import OMAStatements.S_oeis_a054639

-- Reduction oeis-a054639.R1 of A054639: Queneau numbers: numbers n such that the Queneau-Daniel permutation {1, 2, 3, ..., n} -> {n, 1, n-1, 2, n-2, 3, ...} is of order n
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a054639_R1

open Filter OMA.S_oeis_a054639
open scoped BigOperators Topology

private lemma tendstoOfScreens
    (f : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (c : ℕ → ℝ) (A : ℝ)
    (hg : ∀ B, Tendsto (g B) atTop (𝓝 (c B)))
    (hc : Tendsto c atTop (𝓝 A))
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ B₀ : ℕ, ∀ B ≥ B₀,
      ∀ᶠ N in atTop, |f N - g B N| ≤ ε) :
    Tendsto f atTop (𝓝 A) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hthird : 0 < ε / 3 := by positivity
  obtain ⟨B₀, hB₀⟩ := happrox (ε / 3) hthird
  obtain ⟨B, hBA, hB⟩ :=
    ((Metric.tendsto_nhds.mp hc (ε / 3) hthird).and (eventually_ge_atTop B₀)).exists
  filter_upwards [hB₀ B hB, Metric.tendsto_nhds.mp (hg B) (ε / 3) hthird] with N hfg hgc
  have hfg' : dist (f N) (g B N) ≤ ε / 3 := by simpa [Real.dist_eq] using hfg
  have h₁ := dist_triangle (f N) (g B N) A
  have h₂ := dist_triangle (g B N) (c B) A
  linarith

private lemma cutoffFactorLimit : ∃ D : ℝ, 0 < D ∧ Tendsto (fun B : ℕ =>
  (3 / 4 : ℝ) * ∏ q ∈ (Finset.range (B + 1)).filter (fun q => q.Prime ∧ 2 < q),
    (1 - 1 / ((q : ℝ) * ((q : ℝ) - 1)))) atTop (𝓝 D) := by
  let correction (n : ℕ) : ℝ := if n.Prime ∧ 2 < n then -(1 / ((n : ℝ) * ((n : ℝ) - 1))) else 0
  have hseries : Summable (fun n : ℕ => (2 : ℝ) / (n : ℝ) ^ 2) := by
    simpa only [mul_one_div] using
      ((Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)).mul_left (2 : ℝ)
  have hcorrection : Summable correction := by
    apply hseries.of_norm_bounded
    intro n
    change ‖(if n.Prime ∧ 2 < n then -(1 / ((n : ℝ) * ((n : ℝ) - 1))) else 0)‖ ≤ _
    split_ifs with hn
    · have htwo : (2 : ℝ) ≤ n := by exact_mod_cast hn.1.two_le
      have hpos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by
        exact mul_pos (by linarith) (by linarith)
      rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      apply (div_le_div_iff₀ hpos (by positivity)).2
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ n by positivity)
        (show (0 : ℝ) ≤ (n : ℝ) - 2 by linarith)]
    · simpa using (show (0 : ℝ) ≤ 2 / (n : ℝ) ^ 2 by positivity)
  let f (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) * ((n : ℝ) - 1))
  have hrewrite : (fun n : ℕ => 1 + correction n) =
      (fun n : ℕ => if n.Prime ∧ 2 < n then f n else 1) := by
    funext n
    by_cases hn : n.Prime ∧ 2 < n <;> simp [correction, f, hn, sub_eq_add_neg]
  have hmul : Multipliable (fun n : ℕ => if n.Prime ∧ 2 < n then f n else 1) :=
    hrewrite ▸ Real.multipliable_one_add_of_summable hcorrection
  have hpos (n : ℕ) : 0 < 1 + correction n := by
    unfold correction
    split_ifs with hn
    · have hthree : (3 : ℝ) ≤ n := by exact_mod_cast hn.2
      have hden : (1 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ (n : ℝ) - 3 by linarith)
          (show (0 : ℝ) ≤ (n : ℝ) - 1 by linarith)]
      have := (div_lt_iff₀ (show 0 < (n : ℝ) * ((n : ℝ) - 1) by linarith)).2
        (show (1 : ℝ) < 1 * ((n : ℝ) * ((n : ℝ) - 1)) by simpa using hden)
      linarith
    · norm_num
  let P : ℝ := ∏' n : ℕ, (1 + correction n)
  have hp_ne : P ≠ 0 :=
    tprod_one_add_ne_zero_of_summable (fun n => (hpos n).ne') hcorrection.norm
  have hp_nonneg : 0 ≤ P := by
    have ht := ((hrewrite.symm ▸ hmul : Multipliable (fun n => 1 + correction n))).hasProd.tendsto_prod_nat
    exact ge_of_tendsto ht (Eventually.of_forall fun n =>
      Finset.prod_nonneg fun i _ => (hpos i).le)
  have hlim : Tendsto (fun B : ℕ =>
  (3 / 4 : ℝ) * ∏ q ∈ (Finset.range (B + 1)).filter (fun q => q.Prime ∧ 2 < q),
    (1 - 1 / ((q : ℝ) * ((q : ℝ) - 1)))) atTop (𝓝 ((3 / 4 : ℝ) * P)) := by
    have ht := (hmul.hasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)).const_mul (3 / 4 : ℝ)
    have hrewriteProd : (∏' n : ℕ, if n.Prime ∧ 2 < n then f n else 1) = P := by
      rw [← hrewrite]
    rw [hrewriteProd] at ht
    simpa only [Function.comp_def, Finset.prod_filter, f] using ht
  exact ⟨(3 / 4 : ℝ) * P, mul_pos (by norm_num) (lt_of_le_of_ne hp_nonneg hp_ne.symm), hlim⟩

private lemma screenError (Pass : ℕ → Prop) (Obstruction : ℕ → ℕ → Prop)
    (B N : ℕ) :
    |(@Nat.count (fun p => Pass p ∧ ∀ q, ¬ Obstruction p q) (Classical.decPred _) N : ℝ) *
        Real.log N / N -
      (@Nat.count (fun p => Pass p ∧ ∀ q ≤ B, ¬ Obstruction p q) (Classical.decPred _) N : ℝ) *
        Real.log N / N| ≤
      (@Nat.count (fun p => Pass p ∧ ∃ q > B, Obstruction p q) (Classical.decPred _) N : ℝ) *
        Real.log N / N := by
  classical
  let : DecidablePred (fun p => Pass p ∧ ∀ q, ¬ Obstruction p q) := Classical.decPred _
  let : DecidablePred (fun p => Pass p ∧ ∀ q ≤ B, ¬ Obstruction p q) := Classical.decPred _
  let : DecidablePred (fun p => Pass p ∧ ∃ q > B, Obstruction p q) := Classical.decPred _
  let primes := (Finset.range N).filter (fun p => Pass p ∧ ∀ q, ¬ Obstruction p q)
  let screened := (Finset.range N).filter (fun p => Pass p ∧ ∀ q ≤ B, ¬ Obstruction p q)
  let tail := (Finset.range N).filter (fun p => Pass p ∧ ∃ q > B, Obstruction p q)
  have hsub : primes ⊆ screened := by
    intro p hp
    obtain ⟨hN, hp₈, hpq⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hN, hp₈, fun q _ => hpq q⟩
  have hcover : screened ⊆ primes ∪ tail := by
    intro p hp
    obtain ⟨hN, hp₈, hpq⟩ := Finset.mem_filter.mp hp
    by_cases h : ∀ q : ℕ, ¬ Obstruction p q
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hN, hp₈, h⟩)
    · push Not at h
      obtain ⟨q, hq⟩ := h
      have hB : B < q := lt_of_not_ge fun hle => hpq q hle hq
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hN, hp₈, q, hB, hq⟩)
  have hle : (primes.card : ℝ) ≤ screened.card := by
    exact_mod_cast Finset.card_le_card hsub
  have hdiff : (screened.card : ℝ) ≤ (primes.card : ℝ) + tail.card := by
    exact_mod_cast (Finset.card_le_card hcover).trans (Finset.card_union_le primes tail)
  simp only [Nat.count_eq_card_filter_range]
  change |(primes.card : ℝ) * Real.log N / N - (screened.card : ℝ) * Real.log N / N| ≤
    (tail.card : ℝ) * Real.log N / N
  have hlog := Real.log_natCast_nonneg N
  have hn : (0 : ℝ) ≤ N := by positivity
  rw [abs_of_nonpos (sub_nonpos.mpr
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hlog) hn)), neg_sub, ← sub_div, ← sub_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hlog) hn

private lemma nthAsymptoticOfCounting {P : ℕ → Prop} [DecidablePred P] {δ : ℝ} (hδ : 0 < δ)
    (hcount : Tendsto (fun n : ℕ => (Nat.count P n : ℝ) * Real.log (n : ℝ) / (n : ℝ))
      atTop (𝓝 δ)) :
    Tendsto (fun m : ℕ => (Nat.nth P m : ℝ) / ((m : ℝ) * Real.log (m : ℝ)))
      atTop (𝓝 δ⁻¹) := by
  have hlogDiv : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hinf : (Set.ofPred P).Infinite := by
    by_contra! h
    have hz' : Tendsto (fun n : ℕ => (h.toFinset.card : ℝ) * (Real.log (n : ℝ) / (n : ℝ)))
        atTop (𝓝 0) := by simpa using (hlogDiv.comp hcast).const_mul (h.toFinset.card : ℝ)
    have hz : Tendsto (fun n : ℕ => (Nat.count P n : ℝ) * Real.log (n : ℝ) / (n : ℝ))
        atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ hz'
      · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
        have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
        positivity
      · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
        have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
        have hle : (Nat.count P n : ℝ) ≤ (h.toFinset.card : ℝ) := by
          exact_mod_cast Nat.count_le_card h n
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right hle (by positivity)
    exact hδ.ne' (tendsto_nhds_unique hcount hz)
  let x (m : ℕ) : ℝ := Nat.nth P m
  let u (m : ℕ) : ℝ := (m : ℝ) * Real.log (x m) / x m
  have hnth : Tendsto (Nat.nth P) atTop atTop := (Nat.nth_strictMono hinf).tendsto_atTop
  have hx : Tendsto x atTop atTop := hcast.comp hnth
  have hlogx : Tendsto (fun m : ℕ => Real.log (x m)) atTop atTop :=
    Real.tendsto_log_atTop.comp hx
  have hu : Tendsto u atTop (𝓝 δ) := by
    simpa only [Function.comp_def, Nat.count_nth_of_infinite hinf, u, x] using hcount.comp hnth
  have h₁ := (hu.log hδ.ne').div_atTop hlogx
  have h₂ := hlogDiv.comp hlogx
  have hratio' : Tendsto (fun m : ℕ =>
      1 + Real.log (u m) / Real.log (x m) - Real.log (Real.log (x m)) / Real.log (x m))
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, add_zero, sub_zero] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add h₁).sub h₂
  have hratio : Tendsto (fun m : ℕ => Real.log (m : ℝ) / Real.log (x m)) atTop (𝓝 1) := by
    refine hratio'.congr' ?_
    filter_upwards [hcast.eventually_gt_atTop 0, hx.eventually_gt_atTop 0,
      hlogx.eventually_gt_atTop 0] with m hm hxm hmLog
    dsimp only [u]
    rw [Real.log_div (mul_pos hm hmLog).ne' hxm.ne', Real.log_mul hm.ne' hmLog.ne']
    field_simp [hmLog.ne']
    ring
  have hmul : Tendsto (fun m : ℕ => u m * (Real.log (m : ℝ) / Real.log (x m)))
      atTop (𝓝 δ) := by simpa using hu.mul hratio
  refine (hmul.inv₀ hδ.ne').congr' ?_
  filter_upwards [hx.eventually_gt_atTop 0, hlogx.eventually_gt_atTop 0] with m hxm hmLog
  change (u m * (Real.log (m : ℝ) / Real.log (x m)))⁻¹ = x m / ((m : ℝ) * Real.log (m : ℝ))
  rw [show u m * (Real.log (m : ℝ) / Real.log (x m)) = ((m : ℝ) * Real.log (m : ℝ)) / x m by
    dsimp only [u]
    field_simp [hxm.ne', hmLog.ne']]
  exact inv_div _ _

private lemma queneau_one_step_signed (n : ℕ) (i : Fin n) :
    (2 : ZMod (2 * n + 1)) * (((queneauStep n i).val + 1 : ℕ) : ZMod (2 * n + 1)) =
      ((i.val + 1 : ℕ) : ZMod (2 * n + 1)) ∨
    (2 : ZMod (2 * n + 1)) * (((queneauStep n i).val + 1 : ℕ) : ZMod (2 * n + 1)) =
      -((i.val + 1 : ℕ) : ZMod (2 * n + 1)) := by
  by_cases h : i.val % 2 = 0
  · right
    have hi := i.isLt
    have hnat : 2 * ((queneauStep n i).val + 1) + (i.val + 1) = 2 * n + 1 := by
      simp only [queneauStep, h, if_true]
      omega
    have hcast := congrArg (fun a : ℕ => (a : ZMod (2 * n + 1))) hnat
    change (((2 * ((queneauStep n i).val + 1) + (i.val + 1)) : ℕ) : ZMod (2 * n + 1)) =
      ((2 * n + 1 : ℕ) : ZMod (2 * n + 1)) at hcast
    rw [ZMod.natCast_self] at hcast
    exact eq_neg_of_add_eq_zero_left (by exact_mod_cast hcast)
  · left
    have hnat : 2 * ((queneauStep n i).val + 1) = i.val + 1 := by
      simp only [queneauStep, h, if_false]
      omega
    exact_mod_cast congrArg (fun a : ℕ => (a : ZMod (2 * n + 1))) hnat

private lemma queneau_iterate_signed (n k : ℕ) (i : Fin n) :
    (2 : ZMod (2 * n + 1)) ^ k *
      ((((queneauStep n)^[k] i).val + 1 : ℕ) : ZMod (2 * n + 1)) =
      ((i.val + 1 : ℕ) : ZMod (2 * n + 1)) ∨
    (2 : ZMod (2 * n + 1)) ^ k *
      ((((queneauStep n)^[k] i).val + 1 : ℕ) : ZMod (2 * n + 1)) =
      -((i.val + 1 : ℕ) : ZMod (2 * n + 1)) := by
  induction k with
  | zero => exact Or.inl (by simp)
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ, mul_assoc]
    rcases queneau_one_step_signed n ((queneauStep n)^[k] i) with ht | ht
    · rw [ht]
      exact ih
    · rw [ht, mul_neg]
      rcases ih with hi | hi
      · exact Or.inr (congrArg Neg.neg hi)
      · exact Or.inl (by rw [hi, neg_neg])

private lemma queneau_residue_unique {n : ℕ} (i j : Fin n)
    (h : ((i.val + 1 : ℕ) : ZMod (2 * n + 1)) = ((j.val + 1 : ℕ) : ZMod (2 * n + 1)) ∨
      ((i.val + 1 : ℕ) : ZMod (2 * n + 1)) = -((j.val + 1 : ℕ) : ZMod (2 * n + 1))) :
    i = j := by
  have hi := i.isLt
  have hj := j.isLt
  rcases h with h | h
  · apply Fin.ext
    have hv := congrArg ZMod.val h
    change (((i.val + 1 : ℕ) : ZMod (2 * n + 1))).val =
      (((j.val + 1 : ℕ) : ZMod (2 * n + 1))).val at hv
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    omega
  · have hz : ((i.val + 1 + (j.val + 1) : ℕ) : ZMod (2 * n + 1)) = 0 := by
      rw [Nat.cast_add, h, neg_add_cancel]
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
    have hle := Nat.le_of_dvd (by omega) hd
    omega

private lemma queneau_fixed_iff_signed_pow {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (∀ i : Fin n, (queneauStep n)^[k] i = i) ↔
      ((2 : ZMod (2 * n + 1)) ^ k = 1 ∨ (2 : ZMod (2 * n + 1)) ^ k = -1) := by
  constructor
  · intro h
    let i : Fin n := ⟨0, hn⟩
    have hi := queneau_iterate_signed n k i
    rw [h i] at hi
    simpa [i] using hi
  · intro h i
    apply queneau_residue_unique
    have hi := queneau_iterate_signed n k i
    rcases h with h | h
    · rwa [h, one_mul] at hi
    · rw [h, neg_one_mul] at hi
      rcases hi with hi | hi
      · exact Or.inr (by simpa using congrArg Neg.neg hi)
      · exact Or.inl (neg_inj.mp hi)

private lemma isQueneau_iff_signed_order (n : ℕ) :
    IsQueneau n ↔
      0 < n ∧ (∀ k : ℕ, 0 < k → k < n →
        ¬ ((2 : ZMod (2 * n + 1)) ^ k = 1 ∨ (2 : ZMod (2 * n + 1)) ^ k = -1)) ∧
      ((2 : ZMod (2 * n + 1)) ^ n = 1 ∨ (2 : ZMod (2 * n + 1)) ^ n = -1) := by
  constructor
  · rintro ⟨hn, hmin, hfix⟩
    refine ⟨hn, ?_, (queneau_fixed_iff_signed_pow hn n).mp hfix⟩
    intro k hk hkn hpow
    obtain ⟨i, hi⟩ := hmin k hk hkn
    exact hi ((queneau_fixed_iff_signed_pow hn k).mpr hpow i)
  · rintro ⟨hn, hmin, hpow⟩
    refine ⟨hn, ?_, (queneau_fixed_iff_signed_pow hn n).mpr hpow⟩
    intro k hk hkn
    by_contra! h
    exact hmin k hk hkn ((queneau_fixed_iff_signed_pow hn k).mp h)

private lemma prime_of_isQueneau {n : ℕ} (hq : IsQueneau n) : (2 * n + 1).Prime := by
  obtain ⟨hn, hmin, _⟩ := (isQueneau_iff_signed_order n).mp hq
  let i₀ : Fin n := ⟨0, hn⟩
  let f : Fin n → Fin n := fun k => (queneauStep n)^[k.val] i₀
  have hs (k : Fin n) :
      (2 : ZMod (2 * n + 1)) ^ k.val * (((f k).val + 1 : ℕ) : ZMod (2 * n + 1)) = 1 ∨
      (2 : ZMod (2 * n + 1)) ^ k.val * (((f k).val + 1 : ℕ) : ZMod (2 * n + 1)) = -1 := by
    simpa [f, i₀] using queneau_iterate_signed n k.val i₀
  have hinj_le (a b : Fin n) (hab : f a = f b) (hle : a.val ≤ b.val) : a = b := by
    apply Fin.ext
    by_contra hne
    have hdpos : 0 < b.val - a.val := by omega
    have hdlt : b.val - a.val < n := by have := b.isLt; omega
    apply hmin _ hdpos hdlt
    have hb := hs b
    rw [show b.val = b.val - a.val + a.val by omega, pow_add, mul_assoc, ← hab] at hb
    rcases hs a with ha | ha
    · simpa only [ha, mul_one] using hb
    · simp only [ha, mul_neg, mul_one] at hb
      rcases hb with hb | hb
      · exact Or.inr (by simpa using congrArg Neg.neg hb)
      · exact Or.inl (neg_inj.mp hb)
  have hinj : Function.Injective f := by
    intro a b hab
    rcases le_total a.val b.val with h | h
    · exact hinj_le a b hab h
    · exact (hinj_le b a hab.symm h).symm
  by_contra hp
  let p := (2 * n + 1).minFac
  have hpdvd : p ∣ 2 * n + 1 := Nat.minFac_dvd _
  have hp₂ : 2 ≤ p := (Nat.minFac_prime (by omega : 2 * n + 1 ≠ 1)).two_le
  have hpsq : p ^ 2 ≤ 2 * n + 1 := Nat.minFac_sq_le_self (by omega) hp
  have hp_le : p ≤ n := by
    have hmul : 2 * p ≤ p ^ 2 := by
      simpa only [pow_two] using Nat.mul_le_mul_right p hp₂
    omega
  let ip : Fin n := ⟨p - 1, by omega⟩
  obtain ⟨k, hk⟩ := Finite.surjective_of_injective hinj ip
  have huidx : ip.val + 1 = p := by
    dsimp [ip]
    omega
  have hh := hs k
  rw [hk, huidx] at hh
  have hu : IsUnit (p : ZMod (2 * n + 1)) := by
    apply isUnit_of_mul_isUnit_right (x := (2 : ZMod (2 * n + 1)) ^ k.val)
    rcases hh with hh | hh
    · rw [hh]
      exact isUnit_one
    · rw [hh]
      exact isUnit_neg_one
  have hcop := (ZMod.isUnit_iff_coprime p _).mp hu
  have hpp := hcop.coprime_dvd_right hpdvd
  have hp₁ : p = 1 := by simpa using hpp
  omega

private lemma count_eq_odd_count {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (hclass : ∀ n : ℕ, P n ↔ Q (2 * n + 1)) (heven : ∀ n, ¬ Q (2 * n)) (N : ℕ) :
    Nat.count P N = Nat.count Q (2 * N + 1) := by
  induction N with
  | zero =>
    rw [Nat.count_zero]
    symm
    apply Nat.count_iff_forall_not.mpr
    intro m hm
    have : m = 0 := by omega
    subst m
    simpa only [Nat.mul_zero] using heven 0
  | succ N ih =>
    rw [show 2 * (N + 1) + 1 = ((2 * N + 1) + 1) + 1 by omega, Nat.count_succ,
      Nat.count_succ, Nat.count_succ, ih, show 2 * N + 1 + 1 = 2 * (N + 1) by omega,
      if_neg (heven (N + 1))]
    simp [hclass]

private lemma transferDensity {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q] {D : ℝ}
    (hclass : ∀ n : ℕ, P n ↔ Q (2 * n + 1)) (heven : ∀ n, ¬ Q (2 * n))
    (hdensity : Tendsto (fun N : ℕ => (Nat.count Q N : ℝ) * Real.log N / N) atTop (𝓝 D)) :
    Tendsto (fun N : ℕ => (Nat.count P N : ℝ) * Real.log N / N) atTop (𝓝 (2 * D)) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hodd : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => show n ≤ 2 * n + 1 by omega) tendsto_id
  have hprime := hdensity.comp hodd
  let r (n : ℕ) : ℝ := (2 * (n : ℝ) + 1) / n
  have hr : Tendsto r atTop (𝓝 2) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hnat
    refine (by simpa using h.const_add (2 : ℝ) :
      Tendsto (fun n : ℕ => 2 + (1 : ℝ) / n) atTop (𝓝 2)).congr' ?_
    filter_upwards [hnat.eventually_gt_atTop (0 : ℝ)] with n hn
    dsimp [r]
    field_simp [ne_of_gt hn]
  have hlgn := Real.tendsto_log_atTop.comp hnat
  have hlogRatio : Tendsto (fun n : ℕ => Real.log (2 * (n : ℝ) + 1) / Real.log n)
      atTop (𝓝 1) := by
    have h := (hr.log (by norm_num : (2 : ℝ) ≠ 0)).div_atTop hlgn
    refine (by simpa using h.const_add (1 : ℝ) :
      Tendsto (fun n : ℕ => 1 + Real.log (r n) / Real.log n) atTop (𝓝 1)).congr' ?_
    filter_upwards [hnat.eventually_gt_atTop (1 : ℝ)] with n hn
    have hpos : 0 < (n : ℝ) := by linarith
    have hoddpos : 0 < 2 * (n : ℝ) + 1 := by positivity
    have hlogpos := Real.log_pos hn
    dsimp [r]
    rw [Real.log_div hoddpos.ne' hpos.ne']
    field_simp [hlogpos.ne']
    ring
  have halg := (hprime.mul hr).div hlogRatio (by norm_num : (1 : ℝ) ≠ 0)
  have halg' : Tendsto (fun n : ℕ =>
      ((Nat.count Q (2 * n + 1) : ℝ) * Real.log ((2 * n + 1 : ℕ) : ℝ) /
        ((2 * n + 1 : ℕ) : ℝ)) * r n / (Real.log (2 * (n : ℝ) + 1) / Real.log n))
      atTop (𝓝 (2 * D)) := by
    change Tendsto _ _ (𝓝 (D * 2 / 1)) at halg
    simpa only [div_one, mul_comm D 2, Pi.div_def, Function.comp_def] using halg
  refine halg'.congr' ?_
  filter_upwards [hnat.eventually_gt_atTop (1 : ℝ)] with n hn
  have hnpos : 0 < (n : ℝ) := by linarith
  have hodd : 1 < 2 * (n : ℝ) + 1 := by linarith
  have hoddpos : 0 < 2 * (n : ℝ) + 1 := by positivity
  have hnlog := Real.log_pos hn
  have hoddlog := Real.log_pos hodd
  simp only [count_eq_odd_count hclass heven n, Nat.cast_add, Nat.cast_mul,
    Nat.cast_one, Nat.cast_ofNat]
  dsimp only [r]
  field_simp [hnpos.ne', hoddpos.ne', hnlog.ne', hoddlog.ne']

/-- For a prime modulus `2*n+1`, characterize the least signed doubling
exponent through the test at 2 and the odd-prime obstructions. -/
private lemma finitePrimeTest :
  ∀ n : ℕ, (2 * n + 1).Prime →
    ((0 < n ∧ (∀ k : ℕ, 0 < k → k < n →
      ¬ ((2 : ZMod (2 * n + 1)) ^ k = 1 ∨ (2 : ZMod (2 * n + 1)) ^ k = -1)) ∧
      ((2 : ZMod (2 * n + 1)) ^ n = 1 ∨ (2 : ZMod (2 * n + 1)) ^ n = -1)) ↔
      (let p := 2 * n + 1
       (p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7) ∧
         ∀ q : ℕ, ¬ (q.Prime ∧ 2 < q ∧ q ∣ p - 1 ∧
           (2 : ZMod p) ^ ((p - 1) / q) = 1))) := by
  intro n hp
  let p := 2 * n + 1
  change p.Prime at hp
  change (0 < n ∧ (∀ k : ℕ, 0 < k → k < n →
      ¬ ((2 : ZMod p) ^ k = 1 ∨ (2 : ZMod p) ^ k = -1)) ∧
      ((2 : ZMod p) ^ n = 1 ∨ (2 : ZMod p) ^ n = -1)) ↔
    (p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7) ∧ ∀ q : ℕ,
      ¬ (q.Prime ∧ 2 < q ∧ q ∣ p - 1 ∧ (2 : ZMod p) ^ ((p - 1) / q) = 1)
  let : Fact p.Prime := ⟨hp⟩
  have hpeq : p = 2 * n + 1 := rfl
  have hn : 0 < n := by have := hp.two_le; omega
  have hpgt : 2 < p := by omega
  have hpdiv : p / 2 = n := by omega
  have hp_sub : p - 1 = 2 * n := by omega
  have hzero : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
    exact (not_le_of_gt hpgt) (Nat.le_of_dvd (by decide) hd)
  have hpow : (2 : ZMod p) ^ n = 1 ∨ (2 : ZMod p) ^ n = -1 := by
    simpa only [hpdiv] using ZMod.pow_div_two_eq_neg_one_or_one p hzero
  let r : ZMod p := (2 : ZMod p)^2
  have hpows (k : ℕ) : r^k = 1 ↔ ((2 : ZMod p) ^ k = 1 ∨ (2 : ZMod p) ^ k = -1) := by
    dsimp only [r]
    rw [← pow_mul, Nat.mul_comm 2 k, pow_mul, sq_eq_one_iff]
  have horder : (0 < n ∧ (∀ k : ℕ, 0 < k → k < n →
      ¬ ((2 : ZMod p) ^ k = 1 ∨ (2 : ZMod p) ^ k = -1)) ∧
      ((2 : ZMod p) ^ n = 1 ∨ (2 : ZMod p) ^ n = -1)) ↔ orderOf r = n := by
    rw [orderOf_eq_iff hn]
    constructor
    · rintro ⟨_, hmin, hpow⟩
      exact ⟨(hpows n).mpr hpow, fun k hkn hk h => hmin k hk hkn ((hpows k).mp h)⟩
    · rintro ⟨hpow, hmin⟩
      exact ⟨hn, fun k hk hkn h => hmin k hkn hk ((hpows k).mpr h), (hpows n).mp hpow⟩
  have horder_prime : orderOf r = n ↔ ∀ q : ℕ, q.Prime → q ∣ n → r^(n/q) ≠ 1 := by
    constructor
    · intro h q hq hdvd
      have hmin := (orderOf_eq_iff hn).mp h
      exact hmin.2 _ (Nat.div_lt_self hn hq.one_lt)
        (Nat.div_pos (Nat.le_of_dvd hn hdvd) hq.pos)
    · exact orderOf_eq_of_pow_and_pow_div_prime hn ((hpows n).mpr hpow)
  have hodd_dvd {q : ℕ} (hq : q.Prime) (hqtwo : 2 < q) : q ∣ p - 1 ↔ q ∣ n := by
    rw [hp_sub, hq.dvd_mul]
    exact or_iff_right fun h => (not_le_of_gt hqtwo) (Nat.le_of_dvd (by decide) h)
  have hodd_pow {q : ℕ} (hqd : q ∣ n) : r^(n/q) = 1 ↔ (2 : ZMod p)^((p-1)/q) = 1 := by
    dsimp only [r]
    rw [← pow_mul, hp_sub, Nat.mul_div_assoc _ hqd]
  have htwo_test (h2 : 2 ∣ n) : r^(n/2) = 1 ↔ p%8 = 1 := by
    dsimp only [r]
    rw [← pow_mul, Nat.mul_div_cancel' h2, ← hpdiv, ← ZMod.euler_criterion p hzero,
      ZMod.exists_sq_eq_two_iff hpgt.ne']
    have h2mod := Nat.mod_eq_zero_of_dvd h2
    omega
  have hmod_iff : (p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7) ↔ (2 ∣ n → r^(n/2) ≠ 1) := by
    constructor
    · intro hmod h2 heq
      have h1 := (htwo_test h2).mp heq
      omega
    · intro htest
      have hp1 : p % 8 ≠ 1 := by
        intro h1
        have h2 : 2 ∣ n := by
          rw [Nat.dvd_iff_mod_eq_zero]
          omega
        exact htest h2 ((htwo_test h2).mpr h1)
      omega
  rw [horder, horder_prime, hmod_iff]
  constructor
  · intro h
    refine ⟨h 2 Nat.prime_two, ?_⟩
    rintro q ⟨hq, hq2, hdvd, hqp⟩
    have hqd := (hodd_dvd hq hq2).mp hdvd
    exact h q hq hqd ((hodd_pow hqd).mpr hqp)
  · rintro ⟨h2, hodd⟩ q hq hdvd
    by_cases h : q = 2
    · subst q
      exact h2 hdvd
    · have hqgt : 2 < q := lt_of_le_of_ne hq.two_le (Ne.symm h)
      intro heq
      exact hodd q ⟨hq, hqgt, (hodd_dvd hq hqgt).mpr hdvd, (hodd_pow hdvd).mp heq⟩

/-- For a fixed finite cutoff, use Chebotarev and inclusion-exclusion for the odd
radical fields together with the three admissible Frobenius classes modulo 8. -/
def H1 : Prop :=
  ∀ B : ℕ, Tendsto (fun N : ℕ =>
    (@Nat.count (fun p : ℕ =>
      (p.Prime ∧ (p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7)) ∧
      ∀ q ≤ B, ¬ (q.Prime ∧ 2 < q ∧ q ∣ p - 1 ∧
        (2 : ZMod p) ^ ((p - 1) / q) = 1)) (Classical.decPred _) N : ℝ) *
      Real.log (N : ℝ) / N)
    atTop (𝓝 ((3 / 4 : ℝ) * ∏ q ∈ (Finset.range (B + 1)).filter (fun q => q.Prime ∧ 2 < q),
      (1 - 1 / ((q : ℝ) * ((q : ℝ) - 1)))))

/-- Primes with an odd obstruction beyond the finite cutoff have uniformly
small count after normalization by `N / log N`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B₀ : ℕ, ∀ B ≥ B₀, ∀ᶠ N : ℕ in atTop,
    (@Nat.count (fun p : ℕ =>
      (p.Prime ∧ (p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7)) ∧
      ∃ q > B, q.Prime ∧ 2 < q ∧ q ∣ p - 1 ∧
        (2 : ZMod p) ^ ((p - 1) / q) = 1) (Classical.decPred _) N : ℝ) *
      Real.log (N : ℝ) / N ≤ ε

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a054639.main := by
  intro hfinite htail
  classical
  let Pass (p : ℕ) := p.Prime ∧ (p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7)
  let Bad (p q : ℕ) := q.Prime ∧ 2 < q ∧ q ∣ p - 1 ∧
    (2 : ZMod p) ^ ((p - 1) / q) = 1
  let Q (p : ℕ) := Pass p ∧ ∀ q : ℕ, ¬ Bad p q
  let : DecidablePred Q := Classical.decPred Q
  obtain ⟨D, hD, hDlim⟩ := cutoffFactorLimit
  have hdensity : Tendsto (fun N : ℕ => (Nat.count Q N : ℝ) * Real.log N / N)
      atTop (𝓝 D) := by
    refine tendstoOfScreens _ _ _ _ hfinite hDlim ?_
    intro ε hε
    obtain ⟨B₀, hB₀⟩ := htail ε hε
    exact ⟨B₀, fun B hB => (hB₀ B hB).mono fun N hN => (screenError Pass Bad B N).trans hN⟩
  have hclass' (n : ℕ) : IsQueneau n ↔ Q (2 * n + 1) := by
    constructor
    · intro hn
      have hp := prime_of_isQueneau hn
      obtain ⟨h8, hall⟩ := (finitePrimeTest n hp).mp ((isQueneau_iff_signed_order n).mp hn)
      exact ⟨⟨hp, h8⟩, hall⟩
    · rintro ⟨⟨hp, h8⟩, hall⟩
      exact (isQueneau_iff_signed_order n).mpr ((finitePrimeTest n hp).mpr ⟨h8, hall⟩)
  have heven (n : ℕ) : ¬ Q (2 * n) := by
    intro h
    have hmod := h.1.2
    omega
  have hδ : 0 < 2 * D := by positivity
  refine ⟨(2 * D)⁻¹, inv_pos.mpr hδ, ?_⟩
  exact nthAsymptoticOfCounting hδ (transferDensity hclass' heven hdensity)

end OMA.R_oeis_a054639_R1
