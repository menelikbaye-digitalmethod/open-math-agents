import OMAStatements.S_oeis_a276436

-- Problem: oeis-a276436
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a276436.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A276436

open Polynomial Filter OMA.S_oeis_a276436

lemma coeff_X_nonneg (n : ℕ) : 0 ≤ (X : ℤ[X]).coeff n := by
  simp only [coeff_X]
  split <;> norm_num

lemma coeff_pow_nonneg (p : ℤ[X]) (hp : ∀ n, 0 ≤ p.coeff n) (k n : ℕ) :
    0 ≤ (p ^ k).coeff n := by
  induction k generalizing n with
  | zero =>
    simp only [pow_zero, coeff_one]
    split <;> norm_num
  | succ k ih =>
    rw [pow_succ, coeff_mul]
    exact Finset.sum_nonneg (fun ij _ => mul_nonneg (ih ij.1) (hp ij.2))

lemma step_nonneg (N i n : ℕ) : 0 ≤ (step N i).coeff n := by
  induction i generalizing n with
  | zero => exact coeff_pow_nonneg X coeff_X_nonneg N n
  | succ i ih =>
    apply coeff_pow_nonneg
    intro k
    rw [coeff_add]
    exact add_nonneg (coeff_X_nonneg k) (ih k)

noncomputable def value (r : ℝ) (N i : ℕ) := (step N i).eval₂ (Int.castRingHom ℝ) r

lemma value_zero (r : ℝ) (N : ℕ) : value r N 0 = r ^ N := by
  simp [value, step]

lemma value_succ (r : ℝ) (N i : ℕ) :
    value r N (i+1) = (r + value r N i) ^ (N-1-i) := by
  simp [value, step, eval₂_pow, eval₂_add]

lemma value_nonneg {r : ℝ} (hr : 0 ≤ r) (N i : ℕ) : 0 ≤ value r N i := by
  induction i with
  | zero => rw [value_zero]; positivity
  | succ i ih => rw [value_succ]; positivity

lemma term_le_value {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    (a n : ℝ) * r ^ n ≤ value r (n+1) n := by
  classical
  let p := step (n+1) n
  have hp (k : ℕ) : 0 ≤ (p.coeff k : ℝ) := by exact_mod_cast step_nonneg (n+1) n k
  change ((f (n+1)).coeff n : ℝ) * r ^ n ≤ p.eval₂ (Int.castRingHom ℝ) r
  simp only [f, Nat.add_sub_cancel] at *
  change (p.coeff n : ℝ) * r ^ n ≤ p.eval₂ (Int.castRingHom ℝ) r
  rw [eval₂_eq_sum, Polynomial.sum]
  by_cases hn : n ∈ p.support
  · exact Finset.single_le_sum (f := fun k => (p.coeff k : ℝ) * r ^ k)
      (fun k _ => mul_nonneg (hp k) (pow_nonneg hr _)) hn
  · have hz : p.coeff n = 0 := by simpa using hn
    simp only [hz, Int.cast_zero, zero_mul]
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (hp k) (pow_nonneg hr _))

lemma deep_bound {r δ : ℝ} {J : ℕ} (hr : 0 ≤ r) (hd : 0 ≤ δ)
    (hJ : ∀ j ≥ J, (r+δ)^j ≤ δ) (N i : ℕ) (hi : i ≤ N) (hj : J ≤ N-i) :
    value r N i ≤ δ := by
  induction i with
  | zero =>
    rw [value_zero]
    exact (pow_le_pow_left₀ hr (by linarith : r ≤ r+δ) N).trans (hJ N (by omega))
  | succ i ih =>
    rw [value_succ]
    apply le_trans _ (hJ (N-1-i) (by omega))
    exact pow_le_pow_left₀ (add_nonneg hr (value_nonneg hr N i))
      (add_le_add le_rfl (ih (by omega) (by omega))) _

lemma weighted_bound (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    ∃ B : ℝ, ∀ n, (a n : ℝ) * r ^ n ≤ B := by
  let δ := (1-r)/2
  have hd : 0 < δ := by dsimp [δ]; linarith
  have hs : r + δ < 1 := by dsimp [δ]; linarith
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (r := r+δ) (by positivity) hs
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (ht.eventually_lt_const hd)
  have hdeep := deep_bound hr.le hd.le (fun j hj => (hJ j hj).le)
  have layers (k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ N i : ℕ, i ≤ N → J ≤ N-i+k →
      value r N i ≤ B := by
    induction k with
    | zero =>
      exact ⟨δ, hd.le, fun N i hi hj => hdeep N i hi (by omega)⟩
    | succ k ih =>
      obtain ⟨B, hB, hprev⟩ := ih
      refine ⟨max 1 (max δ ((1+B)^J)), le_trans zero_le_one (le_max_left ..), ?_⟩
      intro N i hi hj
      cases i with
      | zero =>
        rw [value_zero]
        exact (pow_le_one₀ hr.le hr1.le).trans (le_max_left ..)
      | succ i =>
        by_cases h : J ≤ N-(i+1)
        · exact (hdeep N _ hi h).trans ((le_max_left ..).trans (le_max_right ..))
        · rw [value_succ]
          apply le_trans _ ((le_max_right ..).trans (le_max_right ..))
          calc
            _ ≤ (1+B)^(N-1-i) := pow_le_pow_left₀ (add_nonneg hr.le (value_nonneg hr.le N i))
                (add_le_add hr1.le (hprev N i (by omega) (by omega))) _
            _ ≤ (1+B)^J := pow_le_pow_right₀ (by linarith) (by omega)
  obtain ⟨B, _, hB⟩ := layers J
  exact ⟨B, fun n => (term_le_value hr.le n).trans (hB (n+1) n (by omega) (by omega))⟩

theorem noRatio (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n)
    (hb : ∀ r : ℝ, 0 < r → r < 1 → ∃ B : ℝ, ∀ n, u n * r ^ n ≤ B)
    (c : ℝ) (hc : 1 < c)
    (ht : Tendsto (fun n => u (n + 1) / u n) atTop (nhds c)) : False := by
  let d : ℝ := (1 + c) / 2
  have hd : 1 < d := by dsimp [d]; linarith
  have hdc : d < c := by dsimp [d]; linarith
  let r : ℝ := 2 / (1 + d)
  have hden : 0 < 1 + d := by linarith
  have hr : 0 < r := div_pos (by norm_num) hden
  have hr1 : r < 1 := (div_lt_iff₀ hden).2 (by linarith)
  have hq : 1 < d * r := by
    dsimp [r]
    rw [← mul_div_assoc]
    exact (lt_div_iff₀ hden).2 (by linarith)
  obtain ⟨B, hB⟩ := hb r hr hr1
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 ht).1 d hdc)
  have hp (n : ℕ) (hn : N ≤ n) : 0 < u n := by
    by_contra! hz
    have he := le_antisymm hz (hu n)
    have hbad : d < u (n+1) / u n := hN n hn
    rw [he, div_zero] at hbad
    linarith
  let v (n : ℕ) : ℝ := u n * r ^ n
  have hvstep (n : ℕ) (hn : N ≤ n) : d * r * v n ≤ v (n+1) := by
    have h := (lt_div_iff₀ (hp n hn)).1 (hN n hn)
    dsimp [v]
    rw [pow_succ]
    calc
      d * r * (u n * r ^ n) = (d * u n) * (r ^ n * r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h.le (by positivity)
  have hvN : 0 < v N := mul_pos (hp N le_rfl) (pow_pos hr N)
  let g : ℝ := (d * r - 1) * v N
  have hg : 0 < g := mul_pos (sub_pos.2 hq) hvN
  have hlin (k : ℕ) : v N + (k : ℝ) * g ≤ v (N+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hbase : v N ≤ v (N+k) :=
        (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hg.le)).trans ih
      have hm := mul_le_mul_of_nonneg_left hbase (sub_nonneg.2 hq.le)
      calc
        v N + (k.succ : ℝ) * g = v N + (k : ℝ) * g + g := by rw [Nat.cast_succ]; ring
        _ ≤ v (N+k) + g := add_le_add ih le_rfl
        _ ≤ v (N+k) + (d*r-1) * v (N+k) := add_le_add le_rfl hm
        _ = d * r * v (N+k) := by ring
        _ ≤ _ := hvstep (N+k) (by omega)
  obtain ⟨k, hk⟩ := exists_nat_gt ((B - v N) / g)
  have hbig := (div_lt_iff₀ hg).1 hk
  have hsmall := (hlin k).trans (hB (N+k))
  linarith

end A276436

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a276436.main) := by
  rintro ⟨_, _, c, hc, _, ht⟩
  apply A276436.noRatio (fun n => (OMA.S_oeis_a276436.a n : ℝ)) _ A276436.weighted_bound c hc ht
  intro n
  change 0 ≤ (((OMA.S_oeis_a276436.f (n+1)).coeff n : ℤ) : ℝ)
  exact_mod_cast A276436.step_nonneg (n+1) ((n+1)-1) n

