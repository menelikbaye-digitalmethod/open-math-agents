import FormalConjectures.ErdosProblems.«692»
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# A finite search for a maximizing endpoint in Erdős problem 692

Every interval `(n, m)` has computable rational density `score n m` obtained by
counting residues modulo `m!`. Two factorial scales give a uniform cutoff `bound n`:
above it, any integer with a unique divisor in `(n, m)` must fall in one of two
small-gcd residue sets whose densities sum to at most `1 / (n + 1) = δ₁(n, n + 2)`.
-/

namespace DivScan

open Finset Filter
open scoped Topology

def goodDivs (n m x : ℕ) := (Ioo n m).filter (· ∣ x)
def good (n m x : ℕ) : Prop := (goodDivs n m x).card = 1
instance (n m : ℕ) : DecidablePred (good n m) := fun _ => inferInstanceAs (Decidable (_ = 1))

lemma good_set (n m : ℕ) : Erdos692.exactlyOneDivisorIn n m = {x | good n m x} := by
  ext x; change _ = 1 ↔ _ = 1
  rw [show {d ∈ Set.Ioo n m | d ∣ x} = (goodDivs n m x : Set ℕ) by ext; simp [goodDivs], Set.ncard_coe_finset]

lemma good_periodic (n m : ℕ) : Function.Periodic (good n m) m.factorial := fun x => by
  unfold good; congr 2; ext d; simp only [goodDivs, mem_filter, mem_Ioo]
  exact ⟨fun ⟨hd, hx⟩ => ⟨hd, (Nat.dvd_add_iff_left (Nat.dvd_factorial (by omega) hd.2.le)).2 hx⟩,
    fun ⟨hd, hx⟩ => ⟨hd, dvd_add hx (Nat.dvd_factorial (by omega) hd.2.le)⟩⟩

lemma count_period (p : ℕ → Prop) [DecidablePred p] {d : ℕ}
    (hp : Function.Periodic p d) : ∀ k, Nat.count p (k * d) = k * Nat.count p d
  | 0 => by simp
  | k + 1 => by
    rw [Nat.succ_mul, Nat.succ_mul, Nat.count_add' p, ← count_period p hp k]
    congr 1; apply le_antisymm <;> apply Nat.count_mono_left <;> intro x _ hx <;> simpa [hp x] using hx

lemma density_eq (p : ℕ → Prop) [DecidablePred p] {d : ℕ} (hd : 0 < d)
    (hp : Function.Periodic p d) {v : ℝ} (hv : Set.HasDensity {x | p x} v) :
    v = (Nat.count p d : ℝ) / d := by
  refine tendsto_nhds_unique (hv.comp (tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k hd) tendsto_id)) ?_
  refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [eventually_gt_atTop 0] with k hk
  change _ = Set.partialDensity {x | p x} Set.univ (k * d)
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Set.ncard_Iio_nat]
  have he : ({x | p x} ∩ Set.Iio (k * d)).ncard = Nat.count p (k * d) := by
    rw [Nat.count_eq_card_filter_range, ← Set.ncard_coe_finset]; congr 1; ext; simp [and_comm]
  rw [he, count_period p hp, Nat.cast_mul, Nat.cast_mul]; field_simp

def score (n m : ℕ) : ℚ := (Nat.count (good n m) m.factorial : ℚ) / m.factorial

lemma score_eq (n m : ℕ) {v : ℝ} (hv : Erdos692.IsDelta₁ n m v) : v = (score n m : ℝ) := by
  rw [Erdos692.IsDelta₁, good_set] at hv
  simpa [score] using density_eq (good n m) (Nat.factorial_pos m) (good_periodic n m) hv

lemma totient_div_ge {L d : ℕ} (hd : d ∣ L) : L.totient ≤ d * (L / d).totient := by
  have hmul (a b : ℕ) : (a * b).totient ≤ a * b.totient := by
    rw [Nat.totient_eq_card_coprime, ← Nat.count_eq_card_filter_range]
    calc Nat.count _ (a * b) ≤ Nat.count (Nat.Coprime b) (a * b) :=
          Nat.count_mono_left fun _ _ hx => hx.coprime_dvd_left (dvd_mul_left b a)
      _ = _ := by rw [count_period _ (Nat.periodic_coprime b), Nat.count_eq_card_filter_range, ← Nat.totient_eq_card_coprime]
  simpa only [Nat.mul_div_cancel' hd] using hmul d (L / d)

def scale (a w : ℕ) : ℕ := (3 ^ (2 * (a + 1) * w)).factorial

lemma scale_bound (a w : ℕ) : (2 * (a + 1) * w) * (scale a w).totient ≤ scale a w := by
  let r := 2 * (a + 1) * w; let K := 3 ^ r; let L := K.factorial
  have hL : 0 < L := Nat.factorial_pos K
  have hsieve : (harmonic K : ℝ) * L.totient ≤ L := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum, sum_mul]
    calc ∑ d ∈ Icc 1 K, ((↑(d : ℚ)⁻¹ : ℝ) * L.totient)
        ≤ ∑ d ∈ Icc 1 K, ((L / d).totient : ℝ) := sum_le_sum fun d hd => by
          obtain ⟨hd1, hd2⟩ := mem_Icc.1 hd
          rw [Rat.cast_inv, Rat.cast_natCast, inv_mul_eq_div, div_le_iff₀ (by exact_mod_cast hd1)]
          exact_mod_cast (mul_comm d _ ▸ totient_div_ge (Nat.dvd_factorial hd1 hd2))
      _ ≤ ∑ d ∈ L.divisors, ((L / d).totient : ℝ) := sum_le_sum_of_subset_of_nonneg
          (fun d hd => Nat.mem_divisors.2 ⟨Nat.dvd_factorial (mem_Icc.1 hd).1 (mem_Icc.1 hd).2, hL.ne'⟩)
          (fun _ _ _ => by positivity)
      _ = _ := by rw [← Nat.cast_sum, Nat.sum_div_divisors L Nat.totient, Nat.sum_totient]
  have hk : (r : ℝ) ≤ Real.log (K : ℝ) := by
    dsimp [K]; rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    nlinarith [Real.log_three_gt_d9, (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hh := (hk.trans (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ K))).trans (log_add_one_le_harmonic K)
  exact_mod_cast (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg L.totient)).trans hsieve

def small (L a x : ℕ) : Prop := L.gcd x ≤ a
instance (L a : ℕ) : DecidablePred (small L a) := fun _ => inferInstanceAs (Decidable (_ ≤ a))

lemma small_count_mul (a w N : ℕ) (h : scale a w ∣ N) :
    (2 * w) * Nat.count (small (scale a w) a) N ≤ N := by
  let L := scale a w; have hL : 0 < L := Nat.factorial_pos _
  have hsc : Nat.count (small L a) L ≤ (a + 1) * L.totient := by
    rw [Nat.count_eq_card_filter_range]
    let s := (range L).filter (small L a)
    calc s.card = ∑ d ∈ range (a + 1), (s.filter fun x => L.gcd x = d).card :=
          card_eq_sum_card_fiberwise fun x hx => mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hx).2)
      _ ≤ ∑ _ ∈ range (a + 1), L.totient := sum_le_sum fun d _ => by
          by_cases hd : d ∣ L
          · calc _ ≤ ((range L).filter fun x => L.gcd x = d).card :=
                  card_le_card fun x hx => mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 hx).1).1, (mem_filter.1 hx).2⟩
              _ = (L / d).totient := (Nat.totient_div_of_dvd hd).symm
              _ ≤ _ := Nat.le_of_dvd (Nat.totient_pos.2 hL) (Nat.totient_dvd_of_dvd (Nat.div_dvd_of_dvd hd))
          · have he : s.filter (fun x => L.gcd x = d) = ∅ :=
              filter_eq_empty_iff.2 fun x _ hx => hd (hx ▸ Nat.gcd_dvd_left L x)
            simp [he]
      _ = _ := by simp
  obtain ⟨k, rfl⟩ := h
  have hp : Function.Periodic (small L a) L := fun x => by simp only [small, Nat.gcd_add_self_right]
  rw [Nat.mul_comm L k, count_period (small L a) hp]
  have := scale_bound a w
  calc 2 * w * (k * Nat.count (small L a) L) = k * (2 * w * Nat.count (small L a) L) := by ring
    _ ≤ k * (2 * (a + 1) * w * L.totient) := Nat.mul_le_mul_left k (by nlinarith)
    _ ≤ k * L := Nat.mul_le_mul_left k this

def bound (n : ℕ) : ℕ := n + 2 + scale n (n + 1) + scale (scale n (n + 1)) (n + 1)

lemma tail {n m : ℕ} (hm : bound n < m) :
    (Nat.count (good n m) m.factorial) * (n + 1) ≤ m.factorial := by
  let A := scale n (n + 1); let B := scale A (n + 1); let N := m.factorial
  have hm' : n + 2 + A + B < m := hm
  have ha := small_count_mul n (n + 1) N (Nat.dvd_factorial (Nat.factorial_pos _) (by omega))
  have hb := small_count_mul A (n + 1) N (Nat.dvd_factorial (Nat.factorial_pos _) (by omega))
  have hab : Nat.count (good n m) N ≤ Nat.count (small A n) N + Nat.count (small B A) N := by
    simp only [Nat.count_eq_card_filter_range]
    refine (card_le_card fun x hx => ?_).trans (card_union_le _ _)
    obtain ⟨hx0, hx1⟩ := mem_filter.1 hx
    have hcov : small A n x ∨ small B A x := by
      by_contra! h
      simp only [small, not_le] at h
      have hA : A.gcd x ≤ A := Nat.gcd_le_left x (Nat.factorial_pos _)
      have hB : B.gcd x ≤ B := Nat.gcd_le_left x (Nat.factorial_pos _)
      have ha' : A.gcd x ∈ goodDivs n m x := mem_filter.2 ⟨mem_Ioo.2 ⟨h.1, by omega⟩, Nat.gcd_dvd_right _ _⟩
      have hb' : B.gcd x ∈ goodDivs n m x := mem_filter.2 ⟨mem_Ioo.2 ⟨by omega, by omega⟩, Nat.gcd_dvd_right _ _⟩
      obtain ⟨d, hd⟩ := card_eq_one.1 hx1
      rw [hd, mem_singleton] at ha' hb'; omega
    exact hcov.elim (fun h => mem_union_left _ (mem_filter.2 ⟨hx0, h⟩)) (fun h => mem_union_right _ (mem_filter.2 ⟨hx0, h⟩))
  nlinarith [Nat.mul_le_mul_right (n + 1) hab]

lemma baseline (n : ℕ) {v : ℝ} (hv : Erdos692.IsDelta₁ n (n + 2) v) : v = 1 / (n + 1 : ℕ) := by
  have hs : Ioo n (n + 2) = {n + 1} := by ext; simp; omega
  have he : {x | good n (n + 2) x} = {x : ℕ | n + 1 ∣ x} := by
    ext x; by_cases h : n + 1 ∣ x <;> simp [good, goodDivs, hs, filter_singleton, h]
  rw [Erdos692.IsDelta₁, good_set, he] at hv
  have hc : Nat.count (fun x : ℕ => n + 1 ∣ x) (n + 1) = 1 := by
    rw [Nat.count_eq_card_filter_range, card_eq_one]
    refine ⟨0, by ext x; simp only [mem_filter, mem_range, mem_singleton]; exact ⟨fun ⟨hx, h⟩ =>
      by_contra fun hn => Nat.not_le_of_gt hx (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h), fun h => h ▸ ⟨by omega, dvd_zero _⟩⟩⟩
  simpa only [hc, Nat.cast_one] using density_eq _ (Nat.succ_pos n) (fun x => by simp) hv

def candidates (n : ℕ) : List ℕ := List.range' (n + 2) (bound n + 1 - (n + 2))

lemma mem_candidates (n m : ℕ) : m ∈ candidates n ↔ n + 1 < m ∧ m ≤ bound n := by
  have : n + 2 ≤ bound n := by unfold bound; omega
  simp only [candidates, List.mem_range'_1]; omega

end DivScan

def OMA.answer (n : ℕ) : ℕ := ((DivScan.candidates n).argmax (DivScan.score n)).getD (n + 2)

open DivScan in
theorem OMA.solution : Erdos692.erdos_692.parts.ii.answer = OMA.answer → type_of% @Erdos692.erdos_692.parts.ii := by
  intro hans n δ hδ; rw [hans]
  have hbase : n + 2 ∈ candidates n := (mem_candidates ..).2 ⟨by omega, by unfold bound; omega⟩
  have hbest : OMA.answer n ∈ (candidates n).argmax (score n) := by
    unfold OMA.answer
    cases h : (candidates n).argmax (score n) with
    | none => simp [List.argmax_eq_none.1 h] at hbase
    | some _ => simp
  have hscan {m : ℕ} (hm : m ∈ candidates n) : δ n m ≤ δ n (OMA.answer n) := by
    rw [score_eq _ _ (hδ n m), score_eq _ _ (hδ n (OMA.answer n))]
    exact_mod_cast List.le_of_mem_argmax hm hbest
  refine ⟨⟨OMA.answer n, ((mem_candidates ..).1 (List.argmax_mem hbest)).1, rfl⟩, ?_⟩
  rintro _ ⟨m, hm, rfl⟩
  by_cases h : m ≤ bound n
  · exact hscan ((mem_candidates ..).2 ⟨hm, h⟩)
  · refine le_trans ?_ (hscan hbase)
    rw [baseline n (hδ n (n + 2)), score_eq n m (hδ n m)]
    simp only [score, Rat.cast_div, Rat.cast_natCast]
    rw [div_le_div_iff₀ (by exact_mod_cast Nat.factorial_pos m) (by positivity), one_mul]
    exact_mod_cast tail (Nat.lt_of_not_ge h)
