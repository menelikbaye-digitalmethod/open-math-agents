import FormalConjectures.ErdosProblems.«252»

-- Problem: Erdős Problem 252 — k eq zero
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/252.lean:57 (declaration Erdos252.erdos_252.variants.k_eq_zero)
-- Credit: @philipsaint (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Nat ArithmeticFunction

lemma OMA.cd (n : ℕ) : n.divisors.card ≤ n / 2 + 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hs : n.properDivisors ⊆ Finset.Icc 1 (n / 2) := fun d hd => by
    obtain ⟨k, hk, he⟩ := (Nat.mem_properDivisors_iff_exists hn).1 hd
    exact Finset.mem_Icc.2 ⟨Nat.pos_of_mem_properDivisors hd, (Nat.le_div_iff_mul_le (by decide)).2 (he ▸ Nat.mul_le_mul_left d hk)⟩
  rw [← Nat.cons_self_properDivisors hn, Finset.card_cons]
  exact Nat.add_le_add_right (by simpa using Finset.card_le_card hs) 1

theorem OMA.solution : type_of% @Erdos252.erdos_252.variants.k_eq_zero := by
  unfold Erdos252.erdos_252_sum
  set f : ℕ → ℝ := fun n => (sigma 0 n : ℝ) / (n ! : ℝ) with hf
  have hf0 n : 0 ≤ f n := by simp only [f]; positivity
  have hsum : Summable f := .of_nonneg_of_le hf0 (fun n => by
    simp only [f, sigma_zero_apply]
    gcongr
    exact_mod_cast (card_divisors_le_self n).trans n.lt_two_pow_self.le) (Real.summable_pow_div_factorial 2)
  rintro ⟨r, hr⟩
  obtain ⟨N, hN⟩ : ∃ N, r.den + 5 ≤ N := ⟨_, le_rfl⟩
  have := r.pos
  have hsplit := hsum.sum_add_tsum_nat_add (N + 1)
  set R := ∑' i, f (i + (N + 1)) with hR_def
  obtain ⟨c, hc⟩ := Nat.dvd_factorial r.pos (show r.den ≤ N by omega)
  have hz1 : (N ! : ℝ) * r = c * r.num := by
    rw [hc, Rat.cast_def]
    push_cast
    field_simp
  obtain ⟨z, hz⟩ : ∃ z : ℕ, (N ! : ℝ) * ∑ i ∈ Finset.range (N + 1), f i = z := by
    refine ⟨∑ i ∈ Finset.range (N + 1), sigma 0 i * (N ! / i !), ?_⟩
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [Nat.cast_div (Nat.factorial_dvd_factorial (by omega)) (by positivity)]
    simp only [f]
    have : (i ! : ℝ) ≠ 0 := by positivity
    field_simp
  have hR : (N ! : ℝ) * R = ((c * r.num - z : ℤ) : ℝ) := by
    push_cast
    rw [← hz1, ← hz, hr, ← hsplit]
    ring
  have hsumR : Summable (fun i => f (i + (N + 1))) := (summable_nat_add_iff (N + 1)).2 hsum
  have hR0 : R = f (N + 1) + ∑' i, f (i + 1 + (N + 1)) := by
    rw [hR_def, hsumR.tsum_eq_zero_add]
    simp
  have hpos : 0 < f (N + 1) := by
    simp only [f, sigma_zero_apply]
    exact div_pos (by exact_mod_cast Finset.card_pos.2 (Nat.nonempty_divisors.2 (by omega))) (by positivity)
  have hrest0 : 0 ≤ ∑' i, f (i + 1 + (N + 1)) := tsum_nonneg fun i => hf0 _
  have hRpos : 0 < (N ! : ℝ) * R := mul_pos (by positivity) (by linarith)
  have h1 : (N ! : ℝ) * f (N + 1) ≤ 2 / 3 := by
    simp only [f, sigma_zero_apply, Nat.factorial_succ]
    push_cast
    have hc' : ((N + 1).divisors.card : ℝ) ≤ ((N : ℝ) + 1) / 2 + 1 := by
      have h' : (((N + 1) / 2 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) / 2 := Nat.cast_div_le
      have : ((N + 1).divisors.card : ℝ) ≤ (((N + 1) / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast OMA.cd (N + 1)
      push_cast at h'
      linarith
    have e : (N ! : ℝ) * (((N + 1).divisors.card : ℝ) / (((N : ℝ) + 1) * N !)) =
        ((N + 1).divisors.card : ℝ) / ((N : ℝ) + 1) := by field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have : (6 : ℝ) ≤ N := by exact_mod_cast (by omega : 6 ≤ N)
    nlinarith
  have hb (i : ℕ) : (N ! : ℝ) * f (i + 1 + (N + 1)) ≤ (1 / 6) * (1 / 6) ^ i := by
    simp only [f, sigma_zero_apply]
    rw [show i + 1 + (N + 1) = (N + (i + 1)) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
    have hc : (((N + (i + 1)) + 1).divisors.card : ℝ) ≤ ((N + (i + 1)) + 1 : ℕ) := by
      exact_mod_cast card_divisors_le_self _
    have hineq : (N ! : ℝ) * ((N : ℝ) + 1) ^ (i + 1) ≤ ((N + (i + 1)) ! : ℝ) := by
      exact_mod_cast Nat.factorial_mul_pow_le_factorial
    have hF : (0 : ℝ) < ((N + (i + 1)) ! : ℝ) := by positivity
    have h6 : (6 : ℝ) ^ (i + 1) ≤ ((N : ℝ) + 1) ^ (i + 1) :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (by omega : 6 ≤ N + 1)) _
    have hq : (((N + (i + 1)) + 1).divisors.card : ℝ) / (((N + (i + 1)) + 1 : ℕ) * ((N + (i + 1)) ! : ℝ)) ≤ 1 / ((N + (i + 1)) ! : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hF]
      nlinarith [mul_le_mul_of_nonneg_right hc hF.le]
    refine (mul_le_mul_of_nonneg_left hq (by positivity)).trans ?_
    rw [mul_one_div, div_le_iff₀ hF, ← _root_.pow_succ', one_div_pow, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h6 (Nat.cast_nonneg (α := ℝ) N !)]
  have hs1 : Summable (fun i => (N ! : ℝ) * f (i + 1 + (N + 1))) :=
    ((summable_nat_add_iff 1).2 hsumR).mul_left _
  have h2 : (N ! : ℝ) * ∑' i, f (i + 1 + (N + 1)) ≤ 1 / 5 := by
    rw [← tsum_mul_left]
    refine (hs1.tsum_le_tsum hb ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 6))).trans ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hRlt : (N ! : ℝ) * R < 1 := by
    rw [hR0, mul_add]
    linarith
  rw [hR] at hRpos hRlt
  have a1 : (0 : ℤ) < c * r.num - z := by exact_mod_cast hRpos
  have a2 : (c * r.num - z : ℤ) < 1 := by exact_mod_cast hRlt
  omega
