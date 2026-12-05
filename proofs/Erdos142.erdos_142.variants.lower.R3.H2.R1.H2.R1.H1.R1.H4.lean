import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1
import Mathlib

open Real

-- Step Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R1.H1.R1.H4: hypothesis H4 of reduction Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R1.H1.R1
-- Credit: @futurum-dev

/-! Tower bookkeeping. With j = floor(t log p), t = 1 / (4 log E), one has E^j <= p^(1/4). The doubling sequence
satisfies (kappa H)^(2^i) <= kappa G_i and G_i <= H^(2^i); the tower satisfies
log(2 + x_i) + log 2 <= E^i (log(2 + x_0) + log 2). Hence log U <= 2 (C + 2) p^(1/4) log(2 + p), which is at most
p^(7/8) <= p^beta once p^(1/8) >= 32 (C + 2), and G_j^2 <= exp(2 p^(1/4) log H) <= exp p once p^(1/8) >= 2 log H. -/

namespace OMA142Tower

lemma G_facts (H κ : ℝ) (hH : 1 < H) (h0 : 0 < κ) (h1 : κ < 1) (hk : 1 ≤ κ ^ 2 * H) (G : ℕ → ℝ)
    (hG0 : G 0 = H) (hGs : ∀ i, G (i + 1) = κ * G i ^ 2) :
    ∀ i, 1 < G i ∧ 1 ≤ κ ^ 2 * G i ∧ (κ * H) ^ (2 ^ i) ≤ κ * G i ∧ G i ≤ H ^ (2 ^ i) := by
  intro i
  induction i with
  | zero => rw [hG0]; exact ⟨hH, hk, by simp, by simp⟩
  | succ i ih =>
    obtain ⟨a1, a2, a3, a4⟩ := ih
    have hG : 0 < G i := by linarith
    have hκG : 1 ≤ κ * G i := by nlinarith [mul_pos h0 hG, mul_nonneg (mul_pos h0 hG).le (by linarith : (0:ℝ) ≤ 1 - κ)]
    have e1 : κ * G i ^ 2 = (κ * G i) * G i := by ring
    rw [hGs i]
    refine ⟨by rw [e1]; nlinarith, ?_, ?_, ?_⟩
    · have : κ ^ 2 * (κ * G i ^ 2) = (κ ^ 2 * G i) * (κ * G i) := by ring
      rw [this]; exact one_le_mul_of_one_le_of_one_le a2 hκG
    · have h2 : (κ * H) ^ (2 ^ (i + 1)) = ((κ * H) ^ (2 ^ i)) ^ 2 := by rw [pow_succ, pow_mul]
      have h3 : κ * (κ * G i ^ 2) = (κ * G i) ^ 2 := by ring
      rw [h2, h3]
      exact pow_le_pow_left₀ (by positivity) a3 2
    · have h2 : H ^ (2 ^ (i + 1)) = (H ^ (2 ^ i)) ^ 2 := by rw [pow_succ, pow_mul]
      rw [h2]
      have := pow_le_pow_left₀ hG.le a4 2
      nlinarith [sq_nonneg (G i)]

lemma x_facts (p : ℝ) (hp : 0 ≤ p) (C E : ℕ) (hC : 1 ≤ C) (hE : 2 ≤ E) (x : ℕ → ℝ)
    (h0 : x 0 = (2 + p) ^ C) (hs : ∀ i, x (i + 1) = (2 + x i) ^ E) :
    ∀ i, p ≤ x i ∧ log (2 + x i) + log 2 ≤ (E : ℝ) ^ i * (log (2 + x 0) + log 2) := by
  intro i
  induction i with
  | zero =>
    refine ⟨?_, by simp⟩
    rw [h0]
    have : 2 + p ≤ (2 + p) ^ C := le_self_pow₀ (by linarith) (by omega)
    linarith
  | succ i ih =>
    obtain ⟨a1, a2⟩ := ih
    have hpow : 2 + x i ≤ (2 + x i) ^ E := le_self_pow₀ (by linarith) (by omega)
    have hl2 : 0 < log 2 := log_pos (by norm_num)
    have hEr : (2 : ℝ) ≤ E := by exact_mod_cast hE
    rw [hs i]
    refine ⟨by linarith, ?_⟩
    have hl : log (2 + (2 + x i) ^ E) ≤ log 2 + E * log (2 + x i) := by
      calc log (2 + (2 + x i) ^ E) ≤ log (2 * (2 + x i) ^ E) :=
            log_le_log (by linarith) (by linarith)
        _ = log 2 + E * log (2 + x i) := by
            rw [log_mul (by norm_num) (ne_of_gt (by linarith)), log_pow]
    have h3 := mul_le_mul_of_nonneg_right a2 (by linarith : (0 : ℝ) ≤ E)
    have h4 : 2 * log 2 ≤ E * log 2 := by nlinarith
    have h5 : (E : ℝ) ^ (i + 1) * (log (2 + x 0) + log 2)
        = (E : ℝ) ^ i * (log (2 + x 0) + log 2) * E := by ring
    rw [h5]
    nlinarith

end OMA142Tower

set_option maxHeartbeats 2000000 in
open OMA142Tower in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1.H4 := by
  intro b C E H κ hb hC hE hH hκ0 hκ1 hκH t β
  have hE2 : (2 : ℝ) ≤ E := by exact_mod_cast hE
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hlE : log 2 ≤ log E := log_le_log (by norm_num) hE2
  have hlEpos : 0 < log E := by linarith
  have ht : t = 1 / (4 * log E) := rfl
  have hβ : β = 1 - t * log 2 / 2 := rfl
  have htpos : 0 < t := by rw [ht]; positivity
  have ht2 : t * log 2 ≤ 1 / 4 := by
    rw [ht, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
  have htE : t * log E = 1 / 4 := by rw [ht]; field_simp
  have hβ78 : (7 / 8 : ℝ) ≤ β := by rw [hβ]; linarith
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hlb : 0 ≤ log b := log_nonneg hb1
  have hlH : 0 < log H := log_pos hH
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = max (2 * log H) (32 * ((C : ℝ) + 2)) := ⟨_, rfl⟩
  have hM1 : 2 * log H ≤ M := by rw [hMdef]; exact le_max_left _ _
  have hM2 : 32 * ((C : ℝ) + 2) ≤ M := by rw [hMdef]; exact le_max_right _ _
  refine ⟨1 + t * log b + C, 2 * ((C : ℝ) + 2), max 2 (M ^ 8), by positivity, by positivity,
    le_max_left _ _, ?_⟩
  intro p hp j
  have hp2 : 2 < p := lt_of_le_of_lt (le_max_left _ _) hp
  have hpM : M ^ 8 < p := lt_of_le_of_lt (le_max_right _ _) hp
  have hp0 : 0 < p := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = p ^ (1 / 8 : ℝ) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact rpow_pos_of_pos hp0 _
  have hr8 : r ^ 8 = p := by
    rw [hr, ← rpow_natCast, ← rpow_mul hp0.le]; norm_num
  have hrM : M ≤ r := by
    by_contra h
    rw [not_le] at h
    have := pow_lt_pow_left₀ h hr0.le (by norm_num : (8 : ℕ) ≠ 0)
    linarith
  have hr1 : 1 ≤ r := by linarith
  have hp14 : p ^ (1 / 4 : ℝ) = r ^ 2 := by
    rw [hr, ← rpow_natCast, ← rpow_mul hp0.le]; norm_num
  have hlogp : log p = 8 * log r := by rw [hr, log_rpow hp0]; ring
  have hlogr : log r ≤ r := by have := log_le_sub_one_of_pos hr0; linarith
  have hlogp0 : 0 ≤ log p := log_nonneg (by linarith)
  have hjle : (j : ℝ) ≤ t * log p := Nat.floor_le (mul_nonneg htpos.le hlogp0)
  clear_value j t β
  have hpow : ∀ a : ℝ, 1 ≤ a → a ^ j ≤ exp (t * log p * log a) := by
    intro a ha
    have : a ^ j = exp (j * log a) := by
      rw [exp_nat_mul, exp_log (by linarith)]
    rw [this]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hjle (log_nonneg ha))
  have hEj : (E : ℝ) ^ j ≤ r ^ 2 := by
    refine (hpow E (by linarith)).trans ?_
    rw [← hp14, rpow_def_of_pos hp0]
    have : t * log p * log E = log p * (1 / 4) := by rw [← htE]; ring
    rw [this]
  have h2j : (((2 ^ j : ℕ)) : ℝ) ≤ r ^ 2 := by
    push_cast
    exact (pow_le_pow_left₀ (by norm_num) hE2 j).trans hEj
  have hl2p : 0 < log (2 + p) := log_pos (by linarith)
  obtain ⟨x, hx0, hxs⟩ : ∃ x : ℕ → ℝ, x 0 = (2 + p) ^ C ∧ ∀ i, x (i + 1) = (2 + x i) ^ E :=
    ⟨fun i => Nat.rec (motive := fun _ => ℝ) ((2 + p) ^ C) (fun _ y => (2 + y) ^ E) i, rfl, fun _ => rfl⟩
  obtain ⟨G, hG0, hGs⟩ : ∃ G : ℕ → ℝ, G 0 = H ∧ ∀ i, G (i + 1) = κ * G i ^ 2 :=
    ⟨fun i => Nat.rec (motive := fun _ => ℝ) H (fun _ y => κ * y ^ 2) i, rfl, fun _ => rfl⟩
  have hGf := G_facts H κ hH hκ0 hκ1 hκH G hG0 hGs
  have hxf := x_facts p hp0.le C E hC hE x hx0 hxs
  refine ⟨x, G, hx0, hG0, fun i => ⟨hxs i, hGs i⟩, fun i => ⟨(hxf i).1, (hGf i).1, (hGf i).2.1⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨g1, -, -, g4⟩ := hGf j
    have hHp : H ^ (2 ^ j) = exp (((2 ^ j : ℕ) : ℝ) * log H) := by
      rw [exp_nat_mul, exp_log (by linarith)]
    have h1 : G j ≤ exp (r ^ 2 * log H) := by
      rw [hHp] at g4
      exact g4.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h2j hlH.le))
    have h5 : 1 ≤ r ^ 5 := one_le_pow₀ hr1
    have hA : 2 * (r ^ 2 * log H) ≤ p := by
      have e8 : r ^ 8 = r ^ 2 * r * r ^ 5 := by ring
      rw [← hr8, e8]
      nlinarith [mul_le_mul_of_nonneg_left (hM1.trans hrM) (sq_nonneg r),
        mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ r ^ 2 * r)]
    have h2 : G j ^ 2 ≤ exp p := by
      calc G j ^ 2 ≤ (exp (r ^ 2 * log H)) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
        _ = exp (2 * (r ^ 2 * log H)) := by rw [← exp_nat_mul]; norm_num
        _ ≤ exp p := Real.exp_le_exp.2 hA
    rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos p)]
    exact h2
  · obtain ⟨g1, -, g3, -⟩ := hGf j
    nlinarith
  · intro d hd
    have hpC : (0 : ℝ) ≤ (2 + p) ^ C := pow_nonneg (by linarith) _
    have hd' : (d : ℝ) ≤ (b : ℝ) ^ j * (2 + p) ^ C := by
      have h1 : (d : ℝ) ≤ ((b ^ j * ⌊(2 + p) ^ C⌋₊ : ℕ) : ℝ) := by exact_mod_cast hd
      push_cast at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (Nat.floor_le hpC) (by positivity))
    have hlpp : log p ≤ log (2 + p) := log_le_log hp0 (by linarith)
    have hbj' : (b : ℝ) ^ j ≤ exp (t * log b * log (2 + p)) :=
      (hpow b hb1).trans (Real.exp_le_exp.2
        ((mul_right_comm _ _ _).le.trans (mul_le_mul_of_nonneg_left hlpp (mul_nonneg htpos.le hlb))))
    have hC' : (2 + p) ^ C = exp (C * log (2 + p)) := by
      rw [exp_nat_mul, exp_log (by linarith)]
    have h1 : (1 : ℝ) ≤ (b : ℝ) ^ j * (2 + p) ^ C :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb1) (one_le_pow₀ (by linarith))
    have e1 : exp (log (2 + p)) = 2 + p := exp_log (by linarith)
    have hexp : exp ((1 + t * log b + C) * log (2 + p))
        = (2 + p) * exp (t * log b * log (2 + p)) * (2 + p) ^ C := by
      calc exp ((1 + t * log b + C) * log (2 + p))
          = exp (log (2 + p) + t * log b * log (2 + p) + C * log (2 + p)) := by
            congr 1; ring
        _ = exp (log (2 + p)) * exp (t * log b * log (2 + p))
            * exp (C * log (2 + p)) := by rw [exp_add, exp_add]
        _ = (2 + p) * exp (t * log b * log (2 + p)) * (2 + p) ^ C := by rw [e1, ← hC']
    rw [log_le_iff_le_exp (by positivity), hexp]
    have h6 := mul_le_mul_of_nonneg_right hbj' hpC
    have h7 := mul_nonneg hp0.le (mul_nonneg (exp_pos (t * log b * log (2 + p))).le hpC)
    have e7 : (2 + p) * exp (t * log b * log (2 + p)) * (2 + p) ^ C
        = 2 * (exp (t * log b * log (2 + p)) * (2 + p) ^ C)
          + p * (exp (t * log b * log (2 + p)) * (2 + p) ^ C) := by ring
    rw [e7]
    linarith
  · intro U
    obtain ⟨x1, x2⟩ := hxf j
    have hU : U = (2 + x j) ^ 2 := rfl
    have hxj : 2 ≤ 2 + x j := by linarith
    clear_value U
    have hL0 : log (2 + x 0) ≤ log 2 + C * log (2 + p) := by
      rw [hx0]
      have h1 : (2 : ℝ) ≤ (2 + p) ^ C := le_trans (by linarith) (le_self_pow₀ (by linarith) (by omega))
      calc log (2 + (2 + p) ^ C) ≤ log (2 * (2 + p) ^ C) :=
            log_le_log (by linarith) (by linarith)
        _ = log 2 + C * log (2 + p) := by
            rw [log_mul (by norm_num) (ne_of_gt (by linarith)), log_pow]
    have hl22 : log 2 ≤ log (2 + p) := log_le_log (by norm_num) (by linarith)
    have hx00 : 0 ≤ log (2 + x 0) := log_nonneg (by linarith [(hxf 0).1])
    have h3 : log (2 + x j) ≤ r ^ 2 * (((C : ℝ) + 2) * log (2 + p)) := by
      calc log (2 + x j) ≤ (E : ℝ) ^ j * (log (2 + x 0) + log 2) := by linarith
        _ ≤ r ^ 2 * (((C : ℝ) + 2) * log (2 + p)) :=
            mul_le_mul hEj (by linarith) (by linarith) (by positivity)
    have hlogU : log U ≤ 2 * ((C : ℝ) + 2) * p ^ (1 / 4 : ℝ) * log (2 + p) := by
      rw [hU, log_pow, hp14]
      push_cast
      nlinarith
    have hfin : 2 * ((C : ℝ) + 2) * p ^ (1 / 4 : ℝ) * log (2 + p) ≤ p ^ β := by
      have h78 : r ^ 7 = p ^ (7 / 8 : ℝ) := by
        rw [hr, ← rpow_natCast, ← rpow_mul hp0.le]; norm_num
      have h1 : r ^ 7 ≤ p ^ β := by
        rw [h78]; exact rpow_le_rpow_of_exponent_le (by linarith) hβ78
      have hlog : log (2 + p) ≤ 16 * r := by
        have : log (2 + p) ≤ log (p ^ 2) := log_le_log (by linarith) (by nlinarith)
        rw [log_pow, hlogp] at this
        push_cast at this
        linarith
      rw [hp14]
      refine le_trans ?_ h1
      have h4 : r ^ 4 ≤ r ^ 7 := pow_le_pow_right₀ hr1 (by norm_num)
      have ha : 2 * ((C : ℝ) + 2) * r ^ 2 * log (2 + p) ≤ 2 * ((C : ℝ) + 2) * r ^ 2 * (16 * r) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      have hb' : 32 * ((C : ℝ) + 2) * r ^ 3 ≤ r * r ^ 3 :=
        mul_le_mul_of_nonneg_right (hM2.trans hrM) (by positivity)
      nlinarith
    have hUpos : 0 < U := by rw [hU]; exact pow_pos (by linarith) 2
    refine ⟨by rw [hU]; nlinarith, hlogU, ?_⟩
    intro N hN hNN
    have hlN : 0 < log N := log_pos (by exact_mod_cast hN)
    have h1 : exp (p ^ β + log 2) ≤ log N := (le_log_iff_exp_le hlN).1 hNN
    have h2 : U ≤ exp (p ^ β) :=
      calc U = exp (log U) := (exp_log hUpos).symm
        _ ≤ exp (p ^ β) := Real.exp_le_exp.2 (hlogU.trans hfin)
    have h3' : exp (p ^ β) ≤ exp (p ^ β + log 2) := Real.exp_le_exp.2 (by linarith)
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    exact (le_log_iff_exp_le hNpos).1 (by linarith)
