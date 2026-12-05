import OMAStatements.S_oeis_a007917

/-!
Reduction R2 for A007917: `a n = ⌊log (∑_{k=2}^{n} exp(φ k + 1))⌋`.

Cases proved outright in this file:
* prime input `n` (the term of `n` itself is `exp n`, and the prefix is under `2 exp n`);
* short prime gap, `(2 * (n - a n) + 1) ^ 2 ≤ a n`: every composite tail term has
  `φ k + 1 ≤ p - (n - p)`, so the tail is under `exp (p - 1)` and the total is under
  `exp (p + 1)`.  Numerically this covers 99.99% of all `n` (116 exceptions up to 2*10^6).

The remaining (long-gap) inputs are split by whether the tail `(a n, n]` contains a
square `q ^ 2` of a prime `q`:

* `H1` (tail contains a prime square) is the genuinely hard part: at `n = q ^ 2`
  it forces a prime in `(q ^ 2 - q, q ^ 2]`, i.e. (half of) Oppermann's conjecture.
* `H2` (no prime square in the tail) is the analytic part: every tail term is a
  composite with a totient deficit of at least `2 * sqrt k`, so the tail is far
  below its budget.

At prime input the identity is proved below from the reciprocity `a n = n`, the
prefix bound `∑_{k ≤ n} exp(φ k + 1) ≤ 2 exp n` and `2 < exp 1`.
-/

namespace OMA.R_oeis_a007917_R2

open Finset

open OMA.S_oeis_a007917

lemma previousPrime_mem (n : ℕ) (hn : 2 ≤ n) : (a n).Prime ∧ a n ≤ n := by
  let S : Set ℕ := {p | p.Prime ∧ p ≤ n}
  have nonempty : S.Nonempty := ⟨2, Nat.prime_two, hn⟩
  have bounded : BddAbove S := ⟨n, fun _ h => h.2⟩
  exact Nat.sSup_mem nonempty bounded

lemma le_previousPrime_of_prime {p n : ℕ} (hp : p.Prime) (hpn : p ≤ n) :
    p ≤ a n :=
  le_csSup (show BddAbove {q : ℕ | q.Prime ∧ q ≤ n} from
    ⟨n, fun _ h => h.2⟩) ⟨hp, hpn⟩

lemma exp_previousPrime_le_sum (n : ℕ) (hn : 2 ≤ n) :
    Real.exp (a n : ℝ) ≤ ∑ k ∈ Icc 2 n, Real.exp ((k.totient : ℝ) + 1) := by
  obtain ⟨hp, hpn⟩ := previousPrime_mem n hn
  have hmem : a n ∈ Icc 2 n := mem_Icc.mpr ⟨hp.two_le, hpn⟩
  have hp1 : 1 ≤ a n := le_trans (by decide : 1 ≤ (2 : ℕ)) hp.two_le
  have htot : ((a n).totient : ℝ) + 1 = (a n : ℝ) := by
    rw [Nat.totient_prime hp, Nat.cast_sub hp1, Nat.cast_one, sub_add_cancel]
  rw [← htot]
  exact single_le_sum (fun k _ => (Real.exp_pos ((k.totient : ℝ) + 1)).le) hmem

theorem floor_lower (n : ℕ) (hn : 2 ≤ n) :
    (a n : ℤ) ≤ ⌊Real.log (∑ k ∈ Icc 2 n, Real.exp ((k.totient : ℝ) + 1))⌋ := by
  have h := exp_previousPrime_le_sum n hn
  have hpos := (Real.exp_pos _).trans_le h
  apply Int.le_floor.mpr
  rw [Int.cast_natCast]
  exact (Real.le_log_iff_exp_le hpos).mpr h

theorem floor_eq_iff_upper (n : ℕ) (hn : 2 ≤ n) :
    (a n : ℤ) = ⌊Real.log (∑ k ∈ Icc 2 n, Real.exp ((k.totient : ℝ) + 1))⌋ ↔
      (∑ k ∈ Icc 2 n, Real.exp ((k.totient : ℝ) + 1)) < Real.exp ((a n : ℝ) + 1) := by
  have hpos := (Real.exp_pos _).trans_le (exp_previousPrime_le_sum n hn)
  have hlo := floor_lower n hn
  constructor
  · intro heq
    apply (Real.log_lt_iff_lt_exp hpos).mp
    have hb := Int.lt_floor_add_one
      (Real.log (∑ k ∈ Icc 2 n, Real.exp ((k.totient : ℝ) + 1)))
    simpa only [← heq, Int.cast_natCast] using hb
  · intro hupper
    apply le_antisymm hlo
    apply Int.floor_le_iff.mpr
    simpa only [Int.cast_natCast] using (Real.log_lt_iff_lt_exp hpos).mpr hupper

private lemma sum_exp_le_two_mul_exp (n : ℕ) :
    (∑ k ∈ range (n + 1), Real.exp (k : ℝ)) ≤ 2 * Real.exp (n : ℝ) := by
  have he : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [sum_range_succ, Nat.cast_succ, Real.exp_add]
      have hmul := mul_le_mul_of_nonneg_left he.le (Real.exp_pos (n : ℝ)).le
      linarith

private lemma totient_prefix_le (n : ℕ) :
    (∑ k ∈ Icc 2 n, Real.exp ((k.totient : ℝ) + 1)) ≤ 2 * Real.exp (n : ℝ) := by
  calc
    (∑ k ∈ Icc 2 n, Real.exp ((k.totient : ℝ) + 1))
        ≤ ∑ k ∈ Icc 2 n, Real.exp (k : ℝ) := by
          apply sum_le_sum
          intro k hk
          apply Real.exp_le_exp.mpr
          have hk2 := (mem_Icc.mp hk).1
          have hφ := Nat.totient_lt k (by omega)
          exact_mod_cast (show k.totient + 1 ≤ k by omega)
    _ ≤ ∑ k ∈ range (n + 1), Real.exp (k : ℝ) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro k hk
            exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hk).2)
          · intro k _ _
            exact (Real.exp_pos (k : ℝ)).le
    _ ≤ 2 * Real.exp (n : ℝ) := sum_exp_le_two_mul_exp n

theorem floor_eq_at_prime (n : ℕ) (hn : n.Prime) :
    (a n : ℤ) = ⌊Real.log (∑ k ∈ Icc 2 n, Real.exp ((k.totient : ℝ) + 1))⌋ := by
  have ha : a n = n :=
    le_antisymm (previousPrime_mem n hn.two_le).2 (le_previousPrime_of_prime hn le_rfl)
  apply (floor_eq_iff_upper n hn.two_le).mpr
  rw [ha, Real.exp_add]
  refine (totient_prefix_le n).trans_lt ?_
  rw [mul_comm 2]
  exact mul_lt_mul_of_pos_left
    (lt_trans (by norm_num) Real.exp_one_gt_d9) (Real.exp_pos _)


private lemma totient_mul_prime_add_le {r m : ℕ} (hr : r.Prime) (hm : 0 < m) :
    (r * m).totient + m ≤ r * m := by
  have h := Nat.totient_eq_mul_prod_factors (r * m)
  have hmem : r ∈ (r * m).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hr, dvd_mul_right _ _, (Nat.mul_pos hr.pos hm).ne'⟩
  rw [← prod_erase_mul _ _ hmem] at h
  let b := ∏ q ∈ (r * m).primeFactors.erase r, (1 - (q : ℚ)⁻¹)
  have hb : b ≤ 1 := by
    apply prod_le_one
    · intro q hq
      have hpos := Nat.pos_of_mem_primeFactors (mem_of_mem_erase hq)
      have hq1 : (1 : ℚ) ≤ q := by exact_mod_cast hpos
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hq1)
    · intro q _
      exact sub_le_self _ (by positivity)
  have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne_zero
  have hr1 : (1 : ℚ) ≤ r := by exact_mod_cast hr.one_lt.le
  have hfac : 0 ≤ (1 - (r : ℚ)⁻¹) := sub_nonneg.mpr (inv_le_one_of_one_le₀ hr1)
  have hc : ((r * m).totient : ℚ) ≤ (r : ℚ) * m - m := by
    calc
      _ = ((r : ℚ) * m * (1 - (r : ℚ)⁻¹)) * b := by
        rw [h]
        change (↑(r * m : ℕ) : ℚ) * (b * (1 - (r : ℚ)⁻¹)) = _
        push_cast
        ring
      _ ≤ (r : ℚ) * m * (1 - (r : ℚ)⁻¹) := by
        simpa using mul_le_mul_of_nonneg_left hb
          (mul_nonneg (by positivity : (0 : ℚ) ≤ (r : ℚ) * m) hfac)
      _ = _ := by field_simp [hr0]
  have hout : ((r * m).totient : ℚ) + m ≤ (r : ℚ) * m := by linarith
  exact_mod_cast hout

private lemma bounded_tail_lt_budget (s : ℝ) {t : ℝ} (ht : t ≤ Real.exp (s - 1)) :
    2 * Real.exp s + t < Real.exp (s + 1) := by
  have h : (5 / 2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hshift : Real.exp s = Real.exp (s - 1) * Real.exp 1 := by
    rw [← Real.exp_add, sub_add_cancel]
  have hhalf : Real.exp (s - 1) ≤ (1 / 2) * Real.exp s := by
    rw [hshift]
    nlinarith [mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ Real.exp 1 by linarith)
      (Real.exp_pos (s - 1)).le]
  have hmul := mul_lt_mul_of_pos_left h (Real.exp_pos s)
  rw [Real.exp_add]
  linarith

private theorem floor_eq_of_tail_totient_bound (n : ℕ) (hn : 2 ≤ n)
    (hφ : ∀ k ∈ Ioc (a n) n, k.totient + 1 + (n - a n) ≤ a n) :
    (a n : ℤ) = ⌊Real.log (∑ k ∈ Icc 2 n, Real.exp ((k.totient : ℝ) + 1))⌋ := by
  let p := a n
  obtain ⟨hp, hpn⟩ : p.Prime ∧ p ≤ n := previousPrime_mem n hn
  apply (floor_eq_iff_upper n hn).mpr
  change _ < Real.exp ((p : ℝ) + 1)
  have hs : Icc 2 n = Icc 2 p ∪ Ioc p n := by
    ext k
    simp only [mem_Icc, mem_union, mem_Ioc]
    have := hp.two_le
    omega
  have hd : Disjoint (Icc 2 p) (Ioc p n) := by
    rw [disjoint_left]
    intro k hk₁ hk₂
    exact (mem_Ioc.mp hk₂).1.not_ge (mem_Icc.mp hk₁).2
  rw [hs, sum_union hd]
  have ht : (∑ k ∈ Ioc p n, Real.exp ((k.totient : ℝ) + 1)) ≤ Real.exp ((p : ℝ) - 1) := by
    let d : ℝ := ↑(n - p)
    calc
      _ ≤ ∑ _k ∈ Ioc p n, Real.exp ((p : ℝ) - d) := by
          apply sum_le_sum
          intro k hk
          apply Real.exp_le_exp.mpr
          have hc : (k.totient : ℝ) + 1 + d ≤ (p : ℝ) := by
            dsimp [d]
            exact_mod_cast hφ k hk
          linarith
      _ = d * Real.exp ((p : ℝ) - d) := by simp [d, nsmul_eq_mul]
      _ ≤ Real.exp (d - 1) * Real.exp ((p : ℝ) - d) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          linarith [Real.add_one_le_exp (d - 1)]
      _ = Real.exp ((p : ℝ) - 1) := by
        rw [← Real.exp_add]
        congr 1
        ring
  exact (add_le_add (totient_prefix_le p) (le_refl _)).trans_lt (bounded_tail_lt_budget p ht)

private theorem floor_eq_of_short_gap (n : ℕ) (hn : 2 ≤ n)
    (hgap : (2 * (n - a n) + 1) ^ 2 ≤ a n) :
    (a n : ℤ) = ⌊Real.log (∑ k ∈ Icc 2 n, Real.exp ((k.totient : ℝ) + 1))⌋ := by
  apply floor_eq_of_tail_totient_bound n hn
  intro k hk
  obtain ⟨hpk, hkn⟩ := mem_Ioc.mp hk
  obtain ⟨hp, hpn⟩ := previousPrime_mem n hn
  have hcomp : ¬ k.Prime := fun h => hpk.not_ge (le_previousPrime_of_prime h hkn)
  have hk1 : 1 < k := lt_trans hp.one_lt hpk
  have hmin := Nat.minFac_le_div (by omega : 0 < k) hcomp
  have hmul : k.minFac * (k / k.minFac) = k := by
    rw [mul_comm]
    exact Nat.div_mul_cancel (Nat.minFac_dvd k)
  have hq : 2 * (n - a n) + 1 ≤ k / k.minFac := by
    by_contra! hlt
    have hsq := Nat.pow_lt_pow_left hlt (by decide : (2 : ℕ) ≠ 0)
    have hlarge : k ≤ (k / k.minFac) ^ 2 := by
      calc
        k = k.minFac * (k / k.minFac) := hmul.symm
        _ ≤ (k / k.minFac) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hmin
    omega
  have hφ := totient_mul_prime_add_le (Nat.minFac_prime (by omega : k ≠ 1))
    (show 0 < k / k.minFac by omega)
  rw [hmul] at hφ
  omega

/-- A long prime gap (the short-gap case is proved below) whose composite tail contains
the square of a prime.  At `n = q ^ 2` this forces a prime in `(q ^ 2 - q, q ^ 2]`, i.e.
half of Oppermann's conjecture. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ¬ ((2 * (n - a n) + 1) ^ 2 ≤ a n) →
    (∃ q : ℕ, q.Prime ∧ a n < q ^ 2 ∧ q ^ 2 ≤ n) →
    (a n : ℤ) = ⌊Real.log (∑ k ∈ Icc 2 n, Real.exp ((k.totient : ℝ) + 1))⌋

/-- A long prime gap whose composite tail contains no square of a prime.  Here every tail
term is a non-square composite, whose totient deficit is at least `2 * sqrt k`, so the
tail is far below its budget. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ¬ ((2 * (n - a n) + 1) ^ 2 ≤ a n) →
    ¬ (∃ q : ℕ, q.Prime ∧ a n < q ^ 2 ∧ q ^ 2 ≤ n) →
    (a n : ℤ) = ⌊Real.log (∑ k ∈ Icc 2 n, Real.exp ((k.totient : ℝ) + 1))⌋

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a007917.main := by
  intro h1 h2 n hn
  by_cases hg : (2 * (n - a n) + 1) ^ 2 ≤ a n
  · exact floor_eq_of_short_gap n hn hg
  · by_cases hs : ∃ q : ℕ, q.Prime ∧ a n < q ^ 2 ∧ q ^ 2 ≤ n
    · exact h1 n hn hg hs
    · exact h2 n hn hg hs

end OMA.R_oeis_a007917_R2
