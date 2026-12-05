import FormalConjectures.ErdosProblems.«1099»

/-! This proof uses Michael Vose’s construction, following the Apache-2.0
formalization in plby/lean-proofs at 8822f7ddef30fadbd92e1c6ab4ed897af356af5e.
The gap estimates use a greedy digit expansion and a telescoping potential. -/
-- Credit: @marcusbuffett
-- Source copyright © 2026 OpenAI. Licensed under Apache 2.0.

open Finset Filter Real

namespace Ratio1099

noncomputable section

private def scale (r : ℕ) : ℝ := (1 / 2) ^ r

private def digit (r : ℕ) : ℝ := log (1 + scale r)

private lemma scale_succ (r : ℕ) : scale (r + 1) = scale r / 2 := by
  simp [scale, pow_succ, div_eq_mul_inv]

private lemma digit_step (r : ℕ) : digit r ≤ 2 * digit (r + 1) := by
  have h : 1 + scale r ≤ (1 + scale (r + 1)) ^ 2 := by
    rw [scale_succ]
    nlinarith [sq_nonneg (scale r)]
  simpa [digit, log_pow] using
    log_le_log (by unfold scale; positivity : 0 < 1 + scale r) h

private lemma digit_le_scale (r : ℕ) : digit r ≤ scale r := by
  have h := log_le_sub_one_of_pos (by unfold scale; positivity : 0 < 1 + scale r)
  unfold digit
  linarith

-- Each new digit is at least half the preceding error bound.
private lemma digit_net (r : ℕ) {x : ℝ} (hx : 0 ≤ x) (ht : x ≤ digit 0) :
    ∃ E ⊆ range r, 0 ≤ x - ∑ i ∈ E, digit (i + 1) ∧
      x - ∑ i ∈ E, digit (i + 1) ≤ digit r := by
  induction r with
  | zero => exact ⟨∅, by simp, by simpa using hx, by simpa using ht⟩
  | succ r ih =>
    obtain ⟨E, hE, hlo, hhi⟩ := ih
    by_cases h : x - ∑ i ∈ E, digit (i + 1) ≤ digit (r + 1)
    · exact ⟨E, hE.trans (range_mono r.le_succ), hlo, h⟩
    · have hr : r ∉ E := fun hm => by simpa using hE hm
      refine ⟨insert r E, ?_, ?_, ?_⟩
      · rw [range_add_one]
        exact insert_subset_insert r hE
      · rw [sum_insert hr]
        linarith
      · rw [sum_insert hr]
        linarith [digit_step r]

private def cutoff (k : ℕ) : ℕ := (k + 1) ^ 2

private def gen (i : ℕ) : ℕ := 2 ^ (i + 1) + 1

private def num (k : ℕ) : ℕ := 2 ^ cutoff k * ∏ i ∈ range k, gen i

private lemma gen_pos (i : ℕ) : 0 < gen i := by simp [gen]

private lemma num_pos (k : ℕ) : 0 < num k := by simp [num, gen_pos]

private lemma pow_dvd_num {t k : ℕ} (h : t ≤ cutoff k) : 2 ^ t ∣ num k :=
  (pow_dvd_pow 2 h).trans (dvd_mul_right _ _)

-- The power-of-two divisor is at least the square root of the construction.
private lemma num_le (k : ℕ) : num k ≤ 2 ^ cutoff k * 2 ^ cutoff k := by
  unfold num
  apply Nat.mul_le_mul_left
  calc
    (∏ i ∈ range k, gen i) ≤ ∏ _i ∈ range k, (2 : ℕ) ^ (k + 1) := by
      apply prod_le_prod'
      intro i hi
      have h : 0 < (2 : ℕ) ^ (i + 1) := by positivity
      calc
        gen i ≤ (2 : ℕ) ^ (i + 1 + 1) := by rw [gen, pow_succ]; omega
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by rw [mem_range] at hi; omega)
    _ = 2 ^ ((k + 1) * k) := by simp [← pow_mul]
    _ ≤ 2 ^ cutoff k :=
      Nat.pow_le_pow_right (by decide) (by
        rw [cutoff, pow_two]
        exact Nat.mul_le_mul_left (k + 1) k.le_succ)

private lemma log_two_pow (t : ℕ) : log ((2 ^ t : ℕ) : ℝ) = t * log 2 := by
  simp [log_pow]

private lemma log_gen (i : ℕ) : log (gen i : ℝ) = ((i + 1 : ℕ) : ℝ) * log 2 + digit (i + 1) := by
  have h : (2 : ℝ) ^ (i + 1) * scale (i + 1) = 1 := by
    rw [scale, ← mul_pow]
    norm_num
  have he : (gen i : ℝ) = (2 : ℝ) ^ (i + 1) * (1 + scale (i + 1)) := by
    simp [gen, mul_add, h]
  rw [he, log_mul (by positivity) (by unfold scale; positivity), log_pow, digit]

-- The selected factors account for their own powers of two.
private lemma shell_net {k t r : ℕ} (hr : r ≤ k) (hrt : r * r ≤ t) (ht : t ≤ cutoff k)
    {x : ℝ} (hx : (t : ℝ) * log 2 ≤ x) (hx' : x ≤ (t : ℝ) * log 2 + log 2) :
    ∃ d : ℕ, d ∣ num k ∧ 0 ≤ x - log (d : ℝ) ∧ x - log (d : ℝ) ≤ scale r := by
  obtain ⟨E, hE, hlo, hhi⟩ :=
    digit_net r (x := x - t * log 2) (by linarith) (by
      have h : digit 0 = log 2 := by norm_num [digit, scale]
      rw [h]
      linarith)
  let s := ∑ i ∈ E, (i + 1)
  have hs : s ≤ t := by
    calc
      s ≤ E.card * r := by
        simpa [s, nsmul_eq_mul] using
          (sum_le_card_nsmul E (fun i : ℕ => i + 1) r
            (fun i hi => Nat.succ_le_of_lt (mem_range.mp (hE hi))))
      _ ≤ r * r := Nat.mul_le_mul_right _ (by simpa using card_le_card hE)
      _ ≤ t := hrt
  let d := 2 ^ (t - s) * ∏ i ∈ E, gen i
  have hd : d ∣ num k :=
    Nat.mul_dvd_mul (pow_dvd_pow 2 ((Nat.sub_le ..).trans ht))
      (prod_dvd_prod_of_subset E (range k) gen (hE.trans (range_mono hr)))
  have hlog : log (d : ℝ) = (t : ℝ) * log 2 + ∑ i ∈ E, digit (i + 1) := by
    have hp : 0 < ∏ i ∈ E, gen i := by simp [gen_pos]
    dsimp only [d]
    rw [Nat.cast_mul, log_mul (by positivity) (by exact_mod_cast hp.ne'),
      Nat.cast_prod, log_prod (fun i _ => by exact_mod_cast (gen_pos i).ne')]
    simp_rw [log_two_pow, log_gen, sum_add_distrib, ← sum_mul, ← Nat.cast_sum, Nat.cast_sub hs]
    dsimp only [s]
    ring
  exact ⟨d, hd, by rw [hlog]; linarith, by rw [hlog]; linarith [digit_le_scale r]⟩

-- The available digit depth is the square root of the shell index.
private lemma lower_mesh {k a b : ℕ} (ha : a ∣ num k) (hb : b ∣ num k) (hab : a < b)
    (hgap : ∀ d, d ∣ num k → d < b → d ≤ a) (hcut : b ≤ 2 ^ cutoff k) :
    ∃ r : ℕ, log (b : ℝ) - log (a : ℝ) ≤ 1 ∧
      log (b : ℝ) - log (a : ℝ) ≤ 2 * scale r ∧ log (b : ℝ) ≤ ((r : ℝ) + 1) ^ 2 := by
  have ha0 := Nat.pos_of_dvd_of_pos ha (num_pos k)
  have hb0 := Nat.pos_of_dvd_of_pos hb (num_pos k)
  let t := Nat.log 2 a
  have ht : t < cutoff k := Nat.log_lt_of_lt_pow ha0.ne' (hab.trans_le hcut)
  have ht₁ : (2 : ℕ) ^ t ≤ a := Nat.pow_log_le_self _ ha0.ne'
  have ht₂ : a < (2 : ℕ) ^ (t + 1) := Nat.lt_pow_succ_log_self (by decide) a
  have hbt : b ≤ (2 : ℕ) ^ (t + 1) := by
    by_contra! h
    exact ht₂.not_ge (hgap _ (pow_dvd_num (by omega)) h)
  have hlog₁ : (t : ℝ) * log 2 ≤ log (a : ℝ) := by
    rw [← log_two_pow]
    exact log_le_log (by positivity) (by exact_mod_cast ht₁)
  have hlog₂ : log (b : ℝ) ≤ (t : ℝ) * log 2 + log 2 := by
    have h : log (b : ℝ) ≤ log ((2 ^ (t + 1) : ℕ) : ℝ) :=
      log_le_log (by exact_mod_cast hb0) (by exact_mod_cast hbt)
    simpa [log_two_pow, Nat.cast_add, add_mul] using h
  let r := t.sqrt
  have hr : r ≤ k := Nat.lt_succ_iff.mp (Nat.sqrt_lt'.2 ht)
  have h₂ : log (2 : ℝ) ≤ 1 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog : log (b : ℝ) ≤ ((r : ℝ) + 1) ^ 2 := by
    have h₁ : (t : ℝ) + 1 ≤ ((r : ℝ) + 1) ^ 2 := by
      exact_mod_cast Nat.succ_le_succ_sqrt' t
    have h₃ : ((t : ℝ) + 1) * log 2 ≤ (t : ℝ) + 1 := mul_le_of_le_one_right (by positivity) h₂
    nlinarith
  refine ⟨r, by linarith, ?_, hlog⟩
  by_contra! h
  let x := (log (a : ℝ) + log (b : ℝ)) / 2
  have hablog : log (a : ℝ) < log (b : ℝ) :=
    log_lt_log (by exact_mod_cast ha0) (by exact_mod_cast hab)
  obtain ⟨d, hd, hdl, hdu⟩ :=
    shell_net hr (Nat.sqrt_le t) ht.le (x := x) (by dsimp [x]; linarith)
      (by dsimp [x]; linarith)
  have hd0 := Nat.pos_of_dvd_of_pos hd (num_pos k)
  have had : (a : ℝ) < d := (log_lt_log_iff (Nat.cast_pos.mpr ha0) (Nat.cast_pos.mpr hd0)).mp (by
    dsimp [x] at hdu
    linarith)
  have hdb : (d : ℝ) < b := (log_lt_log_iff (Nat.cast_pos.mpr hd0) (Nat.cast_pos.mpr hb0)).mp (by
    dsimp [x] at hdl
    linarith)
  exact had.not_ge (by exact_mod_cast hgap d hd (by exact_mod_cast hdb))

-- A geometric factor dominates the polynomial from the shell index.
private lemma scale_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℕ, ((r : ℝ) + 1) ^ 4 * scale r ≤ M := by
  let f : ℕ → ℝ := fun i => (i : ℝ) ^ 4 * scale i
  have hs : Summable f :=
    summable_pow_mul_geometric_of_norm_lt_one 4 (by norm_num [Real.norm_eq_abs] : ‖(1 / 2 : ℝ)‖ < 1)
  have hp (i : ℕ) : 0 ≤ f i := by unfold f scale; positivity
  refine ⟨2 * ∑' i, f i, mul_nonneg (by norm_num) (tsum_nonneg hp), fun r => ?_⟩
  have h := hs.sum_le_tsum {r + 1} (fun i _ => hp i)
  simp only [sum_singleton, f, Nat.cast_add, Nat.cast_one, scale_succ] at h
  linarith

private lemma log_dvd {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    0 ≤ log (d : ℝ) ∧ log (d : ℝ) ≤ log (n : ℝ) := by
  have hp := Nat.pos_of_dvd_of_pos hd hn
  exact ⟨log_nonneg (by exact_mod_cast hp), log_le_log (by exact_mod_cast hp)
    (by exact_mod_cast Nat.le_of_dvd hn hd)⟩

-- This bounded potential has the same increments on reflected gaps.
private def potential (L x : ℝ) : ℝ := (1 + (L - x))⁻¹ - (1 + x)⁻¹

private lemma potential_reflect (L x : ℝ) : potential L (L - x) = -potential L x := by
  simp [potential, sub_sub_cancel, neg_sub]

private lemma potential_bounds {L x : ℝ} (hx : 0 ≤ x) (hL : x ≤ L) :
    -1 ≤ potential L x ∧ potential L x ≤ 1 := by
  have h₁ : 0 ≤ (1 + x)⁻¹ := by positivity
  have h₂ : 0 ≤ (1 + (L - x))⁻¹ := by
    exact inv_nonneg.mpr (by linarith)
  have h₃ : (1 + x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h₄ : (1 + (L - x))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  unfold potential
  constructor <;> linarith

private lemma square_charge {L x y K : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hL : y ≤ L)
    (hK : 0 ≤ K) (h : (y - x) * ((1 + x) * (1 + y)) ≤ K) :
    (y - x) ^ 2 ≤ K * (potential L y - potential L x) := by
  have hy := hx.trans hxy
  have hd : (1 + x)⁻¹ - (1 + y)⁻¹ = (y - x) / ((1 + x) * (1 + y)) := by
    field_simp
    ring
  have h₁ : (y - x) ^ 2 ≤ K * ((1 + x)⁻¹ - (1 + y)⁻¹) := by
    rw [hd, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc
      _ = (y - x) * ((y - x) * ((1 + x) * (1 + y))) := by ring
      _ ≤ (y - x) * K := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hxy)
      _ = _ := mul_comm _ _
  have h₂ : (1 + (L - x))⁻¹ ≤ (1 + (L - y))⁻¹ :=
    inv_anti₀ (by linarith) (by linarith)
  exact h₁.trans (mul_le_mul_of_nonneg_left (by unfold potential; linarith) hK)

private lemma lower_charge {k a b : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hscale : ∀ r : ℕ, ((r : ℝ) + 1) ^ 4 * scale r ≤ M)
    (ha : a ∣ num k) (hb : b ∣ num k) (hab : a < b)
    (hgap : ∀ d, d ∣ num k → d < b → d ≤ a) (hcut : b ≤ 2 ^ cutoff k) :
    let L := log (num k : ℝ)
    let x := log (a : ℝ)
    let y := log (b : ℝ)
    y - x ≤ 1 ∧ (y - x) ^ 2 ≤ 8 * M * (potential L y - potential L x) := by
  dsimp only
  obtain ⟨r, h₂, hmesh, hlog⟩ := lower_mesh ha hb hab hgap hcut
  have hx := (log_dvd (num_pos k) ha).1
  have hy := log_dvd (num_pos k) hb
  have hxy : log (a : ℝ) ≤ log (b : ℝ) :=
    log_le_log (by exact_mod_cast Nat.pos_of_dvd_of_pos ha (num_pos k)) (by exact_mod_cast hab.le)
  refine ⟨h₂, square_charge hx hxy hy.2 (by positivity) ?_⟩
  have hr : 0 ≤ (r : ℝ) := by positivity
  have h₁ : 1 + log (b : ℝ) ≤ 2 * ((r : ℝ) + 1) ^ 2 := by
    nlinarith [sq_nonneg (r : ℝ)]
  have h₃ : 1 + log (a : ℝ) ≤ 2 * ((r : ℝ) + 1) ^ 2 := by linarith
  calc
    _ ≤ (2 * scale r) * ((2 * ((r : ℝ) + 1) ^ 2) * (2 * ((r : ℝ) + 1) ^ 2)) := by
      gcongr
      unfold scale
      positivity
    _ = 8 * (((r : ℝ) + 1) ^ 4 * scale r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hscale r) (by norm_num)

private lemma complement_lt {n a b : ℕ} (hn : 0 < n) (ha : a ∣ n) (hb : b ∣ n) (hab : a < b) :
    n / b < n / a := by
  refine lt_of_le_of_ne (Nat.div_le_div_left hab.le (Nat.pos_of_dvd_of_pos ha hn)) ?_
  intro h
  have he := congrArg (fun d : ℕ => n / d) h
  rw [Nat.div_div_self hb hn.ne', Nat.div_div_self ha hn.ne'] at he
  exact hab.ne he.symm

private lemma log_complement {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    log ((n / d : ℕ) : ℝ) = log (n : ℝ) - log (d : ℝ) := by
  have h : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos hd hn).ne'
  rw [Nat.cast_div hd h, log_div (by positivity) h]

-- Complementation reduces every upper gap to a lower one.
private lemma gap_charge {k a b : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hscale : ∀ r : ℕ, ((r : ℝ) + 1) ^ 4 * scale r ≤ M)
    (ha : a ∣ num k) (hb : b ∣ num k) (hab : a < b)
    (hgap : ∀ d, d ∣ num k → d < b → d ≤ a) :
    let L := log (num k : ℝ)
    let x := log (a : ℝ)
    let y := log (b : ℝ)
    y - x ≤ 1 ∧ (y - x) ^ 2 ≤ 8 * M * (potential L y - potential L x) := by
  by_cases h : b ≤ 2 ^ cutoff k
  · exact lower_charge hM hscale ha hb hab hgap h
  dsimp only
  let n := num k
  have hn := num_pos k
  have hcut : (2 : ℕ) ^ cutoff k ≤ a := hgap _ (pow_dvd_num le_rfl) (lt_of_not_ge h)
  have htop : n / a ≤ 2 ^ cutoff k :=
    (Nat.div_le_div_left hcut (by positivity)).trans (Nat.div_le_of_le_mul (num_le k))
  have hcom : ∀ d, d ∣ n → d < n / a → d ≤ n / b := by
    intro d hd hda
    by_contra! hbd
    have h₁ := complement_lt hn hd (Nat.div_dvd_of_dvd ha) hda
    have h₂ := complement_lt hn (Nat.div_dvd_of_dvd hb) hd hbd
    rw [Nat.div_div_self ha hn.ne'] at h₁
    rw [Nat.div_div_self hb hn.ne'] at h₂
    exact h₁.not_ge (hgap _ (Nat.div_dvd_of_dvd hd) h₂)
  have hg := lower_charge hM hscale (Nat.div_dvd_of_dvd hb) (Nat.div_dvd_of_dvd ha)
    (complement_lt hn ha hb hab) hcom htop
  dsimp only at hg
  rw [log_complement hn ha, log_complement hn hb, potential_reflect, potential_reflect,
    neg_sub_neg, sub_sub_sub_cancel_left] at hg
  exact hg

private lemma ratio_bound {M : ℝ} (hM : 0 ≤ M)
    (hscale : ∀ r : ℕ, ((r : ℝ) + 1) ^ 4 * scale r ≤ M) (k : ℕ) :
    let n := num k
    ∑ i : Fin (n.divisors.card - 1),
      ((Nat.nth (· ∣ n) (i + 1) : ℝ) / Nat.nth (· ∣ n) i) -
      n.divisors.card - log (n : ℝ) ≤ 16 * M := by
  let n := num k
  let m := n.divisors.card - 1
  let d := Nat.nth (· ∣ n)
  let L := log (n : ℝ)
  let x (i : ℕ) := log (d i : ℝ)
  let w (i : ℕ) := x i + 8 * M * potential L (x i)
  change (∑ i : Fin m, (d (i + 1) : ℝ) / d i) - n.divisors.card - L ≤ 16 * M
  rw [Fin.sum_univ_eq_sum_range (fun i => (d (i + 1) : ℝ) / d i)]
  have hn : 0 < n := num_pos k
  have hcard : 0 < n.divisors.card := card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩
  have hf : (Set.ofPred (· ∣ n)).Finite := n.divisors.finite_toSet.subset fun j hj =>
    Nat.mem_divisors.mpr ⟨hj, hn.ne'⟩
  have he : hf.toFinset = n.divisors := by ext i; simp [hn.ne']
  have hmem (i : ℕ) (hi : i < n.divisors.card) : d i ∣ n :=
    Nat.nth_mem_of_lt_card hf (he.symm ▸ hi)
  have hterm (i : ℕ) (hi : i ∈ range m) : (d (i + 1) : ℝ) / d i ≤ 1 + (w (i + 1) - w i) := by
    have hi' : i + 1 < n.divisors.card := by simp only [mem_range, m] at hi; omega
    have ha := hmem i (by omega)
    have hb := hmem (i + 1) hi'
    have ha0 : (0 : ℝ) < d i := by exact_mod_cast Nat.pos_of_dvd_of_pos ha hn
    have hb0 : (0 : ℝ) < d (i + 1) := by exact_mod_cast Nat.pos_of_dvd_of_pos hb hn
    have hab := Nat.nth_lt_nth_of_lt_card hf i.lt_succ_self (he.symm ▸ hi')
    obtain ⟨hmesh, hsq⟩ := gap_charge hM hscale ha hb hab
      (fun j hj hjb => Nat.le_nth_of_lt_nth_succ hjb hj)
    change x (i + 1) - x i ≤ 1 at hmesh
    change (x (i + 1) - x i) ^ 2 ≤ 8 * M * (potential L (x (i + 1)) - potential L (x i)) at hsq
    have hg : 0 ≤ x (i + 1) - x i :=
      sub_nonneg.mpr (log_le_log ha0 (by exact_mod_cast hab.le))
    have hexp := abs_exp_sub_one_sub_id_le (show |x (i + 1) - x i| ≤ 1 by
      rwa [abs_of_nonneg hg])
    have hr : exp (x (i + 1) - x i) = (d (i + 1) : ℝ) / d i := by
      rw [show x (i + 1) - x i = log ((d (i + 1) : ℝ) / d i) from
        (log_div hb0.ne' ha0.ne').symm, exp_log (div_pos hb0 ha0)]
    have hcost := (le_abs_self _).trans hexp
    rw [hr] at hcost
    dsimp [w]
    linarith
  have hsum := sum_le_sum hterm
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, sum_range_sub] at hsum
  have hfirst := log_dvd hn (hmem 0 hcard)
  have hlast := log_dvd hn (hmem m (by dsimp [m]; omega))
  have hw : w m - w 0 ≤ L + 16 * M := by
    have hl := (potential_bounds hfirst.1 hfirst.2).1
    have hu := (potential_bounds hlast.1 hlast.2).2
    have : 8 * M * (potential L (x m) - potential L (x 0)) ≤ 8 * M * 2 :=
      mul_le_mul_of_nonneg_left (by dsimp only [L, x]; linarith) (by positivity)
    unfold w
    change 0 ≤ x 0 ∧ x 0 ≤ L at hfirst
    change 0 ≤ x m ∧ x m ≤ L at hlast
    linarith
  have hm : (m : ℝ) ≤ n.divisors.card := by exact_mod_cast Nat.sub_le n.divisors.card 1
  linarith

end
end Ratio1099

open Ratio1099 in
theorem OMA.solution : type_of% @Erdos1099.erdos_1099.variants.ratio_sum := by
  obtain ⟨M, hM, hscale⟩ := scale_bound
  refine ⟨16 * M, ?_⟩
  rw [frequently_atTop]
  intro k
  refine ⟨num k, ?_, ratio_bound hM hscale k⟩
  have h₁ : k ≤ cutoff k := by
    simpa [cutoff, pow_two] using k.le_succ.trans (Nat.le_mul_self (k + 1))
  exact h₁.trans (Nat.lt_two_pow_self.le.trans (Nat.le_of_dvd (num_pos k) (pow_dvd_num le_rfl)))
