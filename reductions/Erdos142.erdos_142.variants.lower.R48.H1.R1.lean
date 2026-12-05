import OMAReductions.R_Erdos142_erdos_142_variants_lower_R48

/-!
Averaging a single translate gives a greedy cover of a shifted interval.
Coloring by the covering translate turns a monochromatic progression into
one in the original set. The shift-coloring and extremizer arguments are
adapted from the R1.H2.R2 reduction of the lower variant.

The coloring hypothesis follows from the fixed-length quasipolynomial
van der Waerden bound in Quasipolynomial Bounds for Arithmetic Progressions,
section 1.4, since the number of colors is polynomial in the logarithm of N.
-/

-- Credit: @bennybuoy
namespace OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R1

open Asymptotics Erdos142 Filter Real
open scoped Topology

/-- Fixed-length van der Waerden bound at a polylogarithmic number of colors. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ᶠ N : ℕ in atTop,
    ∀ c : ℕ → Fin ((⌈Real.log (N : ℝ)⌉₊ + 1) ^ 4), ∃ a d : ℕ, 0 < d ∧
      ∀ i < k, a + i * d ∈ Finset.Icc 1 N ∧ c (a + i * d) = c a

/-- One greedy covering step. Averaging over the shifts from zero to 2N-1
counts each point of U exactly S.card times among the translated copies. -/
def H2 : Prop :=
  ∀ (N : ℕ) (S U : Finset ℕ), 0 < N → S ⊆ Finset.Icc 1 N → U ⊆ Finset.Icc 1 N →
    ∃ t : ℕ, ((U.filter fun x => x + N ∉ S.image (fun b => t + b)).card : ℝ) ≤
      (U.card : ℝ) * (1 - (S.card : ℝ) / (2 * N))

/-- After q shifts the number of uncovered points is exponentially small in q. -/
lemma iterate_shifts (hstep : H2) {N : ℕ} {S : Finset ℕ}
    (hN : 0 < N) (hS : S ⊆ Finset.Icc 1 N) (q : ℕ)
    (U : Finset ℕ) (hU : U ⊆ Finset.Icc 1 N) :
    ∃ (shifts : Fin q → ℕ) (R : Finset ℕ),
      (R.card : ℝ) ≤ U.card * Real.exp (-(q : ℝ) * (S.card / (2 * (N : ℝ)))) ∧
      ∀ x ∈ U, x ∉ R → ∃ i : Fin q, ∃ b ∈ S, x + N = shifts i + b := by
  classical
  let δ : ℝ := S.card / (2 * (N : ℝ))
  change ∃ (shifts : Fin q → ℕ) (R : Finset ℕ), (R.card : ℝ) ≤ U.card * exp (-↑q * δ) ∧ _
  induction q generalizing U with
  | zero =>
    exact ⟨Fin.elim0, U, by simp, fun x hx hn => (hn hx).elim⟩
  | succ q ih =>
    obtain ⟨t, ht⟩ := hstep N S U hN hS hU
    let V := U.filter fun x => x + N ∉ S.image (fun b => t + b)
    have hV : (V.card : ℝ) ≤ U.card * exp (-δ) := by
      exact ht.trans (mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp (-δ)] : 1 - δ ≤ exp (-δ)) (Nat.cast_nonneg _))
    obtain ⟨shifts, R, hR, hcover⟩ := ih V ((Finset.filter_subset _ _).trans hU)
    refine ⟨Fin.cons t shifts, R, ?_, ?_⟩
    · calc
        _ ≤ (U.card * exp (-δ)) * exp (-↑q * δ) :=
          hR.trans (mul_le_mul_of_nonneg_right hV (exp_pos _).le)
        _ = _ := by rw [mul_assoc, ← Real.exp_add]; push_cast; ring_nf
    · intro x hx hnot
      by_cases hv : x ∈ V
      · obtain ⟨i, b, hb, he⟩ := hcover x hv hnot
        exact ⟨i.succ, b, hb, by simpa using he⟩
      · have hm : x + N ∈ S.image (fun b => t + b) := by
          by_contra hn
          exact hv (Finset.mem_filter.mpr ⟨hx, hn⟩)
        obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hm
        exact ⟨0, b, hb, by simpa using he.symm⟩

lemma cover_of_threshold (hstep : H2) (N q : ℕ) (S : Finset ℕ)
    (hN : 0 < N) (hS : S ⊆ Finset.Icc 1 N)
    (hmass : 2 * (N : ℝ) * log N < (q : ℝ) * S.card) :
    ∃ shifts : Fin q → ℕ, ∀ x ∈ Finset.Icc 1 N,
      ∃ i : Fin q, ∃ b ∈ S, x + N = shifts i + b := by
  obtain ⟨shifts, R, hR, hcover⟩ := iterate_shifts hstep hN hS q (Finset.Icc 1 N) (fun _ hx => hx)
  have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlog : log N < (q : ℝ) * (S.card / (2 * (N : ℝ))) := by
    rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]
    linarith
  have hsmall : (R.card : ℝ) < 1 := calc
    _ ≤ (N : ℝ) * exp (-(q : ℝ) * (S.card / (2 * (N : ℝ)))) := by
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hR
    _ < (N : ℝ) * exp (-log N) := by
      apply mul_lt_mul_of_pos_left _ hp
      exact Real.exp_lt_exp.mpr (by linarith)
    _ = 1 := by rw [Real.exp_neg, Real.exp_log hp]; exact mul_inv_cancel₀ hp.ne'
  have hcard : R.card < 1 := by exact_mod_cast hsmall
  have hzero : R = ∅ := Finset.card_eq_zero.mp (by omega)
  exact ⟨shifts, fun x hx => hcover x hx (by simp [hzero])⟩

lemma contains_progression {k b d : ℕ} {S : Finset ℕ} (hk : 3 ≤ k) (hd : 0 < d)
    (hmem : ∀ i < k, b + i * d ∈ S) : ¬ (S : Set ℕ).IsAPOfLengthFree k := by
  intro hfree
  let f : ℕ → ℕ := fun i ↦ b + i * d
  have hf : Function.Injective f := by
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  let P := (Finset.range k).image f
  have hcard : P.card = k := by
    simp [P, Finset.card_image_of_injective _ hf]
  have hsub : (P : Set ℕ) ⊆ (S : Set ℕ) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hmem i (Finset.mem_range.mp hi)
  have hap : (P : Set ℕ).IsAPOfLength k := by
    refine ⟨b, d, ?_, ?_⟩
    · simpa using congrArg (fun n : ℕ ↦ (n : ℕ∞)) hcard
    · ext x
      simp [P, f]
  have hkle : (k : ℕ∞) ≤ 1 := hfree _ hsub hap
  have hkle' : k ≤ 1 := by exact_mod_cast hkle
  omega

lemma shift_coloring {N q k : ℕ} {S : Finset ℕ} (hq : 0 < q) (hk : 3 ≤ k)
    (hmono : ∀ c : ℕ → Fin q, ∃ a d : ℕ, 0 < d ∧
      ∀ i < k, a + i * d ∈ Finset.Icc 1 N ∧ c (a + i * d) = c a)
    (shifts : Fin q → ℕ)
    (hcover : ∀ x ∈ Finset.Icc 1 N, ∃ t : Fin q, ∃ b ∈ S, x + N = shifts t + b) :
    ¬ (S : Set ℕ).IsAPOfLengthFree k := by
  classical
  let color (x : ℕ) : Fin q :=
    if hx : x ∈ Finset.Icc 1 N then (hcover x hx).choose else ⟨0, hq⟩
  have color_witness (x : ℕ) (hx : x ∈ Finset.Icc 1 N) :
      ∃ b ∈ S, x + N = shifts (color x) + b := by
    simpa only [color, dif_pos hx] using (hcover x hx).choose_spec
  obtain ⟨a, d, hd, hmono⟩ := hmono color
  have ha : a ∈ Finset.Icc 1 N := by simpa using (hmono 0 (by omega)).1
  obtain ⟨b, _, hbase⟩ := color_witness a ha
  refine contains_progression (b := b) hk hd ?_
  intro i hi
  obtain ⟨x, hx, hshift⟩ := color_witness (a + i * d) (hmono i hi).1
  rw [(hmono i hi).2] at hshift
  have hterm : b + i * d = x := by omega
  simpa only [hterm] using hx

lemma covering_threshold {N : ℕ} {S : Finset ℕ} (hN : 0 < N)
    (hlog : 2 < log (N : ℝ))
    (hlarge : (N : ℝ) / log (N : ℝ) ^ 2 < S.card) :
    2 * (N : ℝ) * log (N : ℝ) <
      (((⌈log (N : ℝ)⌉₊ + 1) ^ 4 : ℕ) : ℝ) * S.card := by
  let L := log (N : ℝ)
  change 2 < L at hlog
  change (N : ℝ) / L ^ 2 < S.card at hlarge
  change 2 * (N : ℝ) * L < (((⌈L⌉₊ + 1) ^ 4 : ℕ) : ℝ) * S.card
  have hLpos : 0 < L := by linarith
  have hNs : 0 < (N : ℝ) := by exact_mod_cast hN
  have hLbound : L ≤ ((⌈L⌉₊ + 1 : ℕ) : ℝ) := by
    have hceil : L ≤ (⌈L⌉₊ : ℝ) := Nat.le_ceil L
    push_cast
    linarith
  have hpow : L ^ 4 ≤ (((⌈L⌉₊ + 1) ^ 4 : ℕ) : ℝ) := by
    exact_mod_cast pow_le_pow_left₀ hLpos.le hLbound 4
  have hquad : 2 * L < L ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hlog) hLpos]
  have hmass : (N : ℝ) < (S.card : ℝ) * L ^ 2 :=
    (div_lt_iff₀ (sq_pos_of_pos hLpos)).1 hlarge
  calc
    2 * (N : ℝ) * L = (2 * L) * N := by ring
    _ < L ^ 2 * N := mul_lt_mul_of_pos_right hquad hNs
    _ < L ^ 2 * ((S.card : ℝ) * L ^ 2) := mul_lt_mul_of_pos_left hmass (sq_pos_of_pos hLpos)
    _ = L ^ 4 * (S.card : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)

lemma eventual_card_bound (hcolor : H1) (hcover : H2) {k : ℕ} (hk : 3 ≤ k) :
    ∀ᶠ N : ℕ in atTop, (r k N : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ 2 := by
  have hLog : Tendsto (fun N : ℕ ↦ log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hcolor k hk, hLog.eventually (eventually_gt_atTop (2 : ℝ)),
    eventually_gt_atTop (0 : ℕ)] with N hmono hlog hN
  let sizes : Set ℕ := {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N)
    (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have hbound : BddAbove sizes := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, _, rfl⟩
    exact (Finset.card_mono hS).trans_eq (Nat.card_Icc 1 N)
  have hnonempty : sizes.Nonempty := by
    refine ⟨0, ∅, by simp, ?_, by simp⟩
    intro A hA hAP
    have hEmpty : A = ∅ := Set.subset_empty_iff.mp (by simpa using hA)
    have hpos : 0 < (k : ℕ∞) := by exact_mod_cast (show 0 < k by omega)
    exact (Set.not_isAPOfLength_empty hpos (hEmpty ▸ hAP)).elim
  obtain ⟨S, hS, hfree, hcard⟩ := Nat.sSup_mem hnonempty hbound
  change S.card = r k N at hcard
  rw [← hcard]
  by_contra! hlarge
  let q := (⌈log (N : ℝ)⌉₊ + 1) ^ 4
  have hq : 0 < q := by positivity
  obtain ⟨shifts, hshifts⟩ := cover_of_threshold hcover N q S hN hS (covering_threshold hN hlog hlarge)
  exact shift_coloring hq hk hmono shifts hshifts hfree

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R48.H1 := by
  intro hcolor hstep k hk
  refine ⟨1, zero_lt_one, Asymptotics.IsBigO.of_bound 1 ?_⟩
  filter_upwards [eventual_card_bound hcolor hstep hk] with N hN
  simpa only [Real.norm_eq_abs, Nat.abs_cast, one_mul, show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two]
    using hN.trans (le_abs_self _)

end OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R1
