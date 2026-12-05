import OMAReductions.R_Erdos208_erdos_208_parts_i_R1

-- Reduction Erdos208.erdos_208.parts.i.R1.H2.R2 of step Erdos208.erdos_208.parts.i.R1.H2
-- Credit: @shunendo181-boop

/-!
# Erdős 208 (i), squarefree gaps: the exponents `k ≤ 3` proved, the rest split at `k = 5`

`H2` of `Erdos208.erdos_208.parts.i.R1` asks, for every `k ≥ 1`, that every large `x` has a
squarefree `y > x` with `(y - x) ^ k ≤ x`, i.e. squarefree numbers have gaps at most `x ^ (1/k)`.

* `k ≤ 2` is proved here (`k_le_two`). For `x ≥ 4000` put `L = ⌊√x⌋` and `D = ⌊√(x + L)⌋`.
  If no `y ∈ (x, x + L]` were squarefree, each such `y` would be divisible by `p²` for a prime
  `p ≤ D`, and an interval of length `L` has at most `L / p² + 1` multiples of `p²`. Hence
  `L ≤ L (1/4 + 1/9 + ∑_{d ≥ 5} 1/d²) + π(D) ≤ L (1/4 + 1/9 + 1/4) + D/3 + 3`, using the telescoping
  bound `∑_{d ≥ 5} 1/d² ≤ 1/4` and `π(D) ≤ D/3 + 3` (Mathlib's `primeCounting'_add_le` with
  modulus 6). Since `D ≤ L + 1`, this gives `L ≤ 60`, contradicting `L ≥ 61`.
* `k = 3` is proved here (`exists_squarefree_cbrt`): a squarefree number in `(x, x + L]` with
  `L = ⌊x^{1/3}⌋`. Primes `p ≤ 2L` hit at most `L (1/4 + 1/9 + 1/4) + π(2L)` numbers, and
  `π(2L) ≤ L / 10` for large `L` by Mathlib's `π(x) ≤ log 4 · x / log √x + √x`. If every prime
  `p` with `p² ∣ n` exceeds `2L`, write `n = m p²`: then `4m ≤ L + 8`, and `n ↦ m` is injective
  (`m p² < m q²` forces `m (q² - p²) ≥ q + p > 4L`), so there are at most `L / 4 + 3` such `n`.
  In total `L ≤ 0.97 L + 3`, false for `L ≥ 100`.
* `H1` (`k = 4`, gaps `x^{1/4}`): known (Filaseta–Trifonov 1992 give `x^{1/5} log x`), but the
  argument above fails there, since the cofactors `m` are no longer few.
* `H2` (`k ≥ 5`): open: it carries the full strength of the problem (gaps `≪ x^ε` for every `ε > 0`).
-/

open Finset

namespace OMA.R_Erdos208_erdos_208_parts_i_R1_H2_R2

/-- Exponent `k = 4` (Filaseta–Trifonov). -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ x : ℕ, N ≤ x → ∃ y : ℕ, x < y ∧ Squarefree y ∧ (y - x) ^ 4 ≤ x

/-- Exponents `k ≥ 5` (open). -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
    ∃ y : ℕ, x < y ∧ Squarefree y ∧ (y - x) ^ k ≤ x

lemma card_mult_le (x L m : ℕ) (hm : 0 < m) :
    #{n ∈ Ioc x (x + L) | m ∣ n} ≤ L / m + 1 := by
  have h1 : #{n ∈ Ioc x (x + L) | m ∣ n} = (x + L) / m - x / m := by
    have hsplit : Ioc 0 (x + L) = Ioc 0 x ∪ Ioc x (x + L) :=
      (Ioc_union_Ioc_eq_Ioc (Nat.zero_le x) (Nat.le_add_right x L)).symm
    have hdisj : Disjoint (Ioc 0 x) (Ioc x (x + L)) := by
      rw [Finset.disjoint_left]; intro a ha hb
      simp only [Finset.mem_Ioc] at ha hb; omega
    have := Nat.Ioc_filter_dvd_card_eq_div (x + L) m
    rw [hsplit, filter_union, card_union_of_disjoint (disjoint_filter_filter hdisj),
      Nat.Ioc_filter_dvd_card_eq_div] at this
    omega
  rw [h1]
  have a1 := Nat.div_add_mod (x + L) m
  have a2 := Nat.div_add_mod x m
  have a3 := Nat.div_add_mod L m
  have b1 := Nat.mod_lt (x + L) hm
  have b2 := Nat.mod_lt x hm
  have b3 := Nat.mod_lt L hm
  have key : (x + L) / m < x / m + L / m + 2 := by
    have c1 := Nat.div_mul_le_self (x + L) m
    have hlt : (x + L) / m * m < (x / m + L / m + 2) * m := by
      have e : (x / m + L / m + 2) * m = m * (x / m) + m * (L / m) + 2 * m := by ring
      rw [e]; omega
    exact Nat.lt_of_mul_lt_mul_right hlt
  clear a1 a2 a3 b1 b2 b3 h1
  generalize (x + L) / m = A at key ⊢
  generalize x / m = B at key ⊢
  generalize L / m = C at key ⊢
  omega

/-- `∑_{d=5}^{n+4} 1/d² ≤ 1/4 - 1/(n+4)` -/
lemma tele (n : ℕ) :
    ∑ d ∈ Ico 5 (n + 5), (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / 4 - 1 / ((n : ℝ) + 4) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n + 1 + 5 = (n + 5) + 1 by ring, Finset.sum_Ico_succ_top (by omega)]
    have h : (1 : ℝ) / ((n + 5 : ℕ) : ℝ) ^ 2 ≤ 1 / ((n : ℝ) + 4) - 1 / (((n + 1 : ℕ) : ℝ) + 4) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast at h ⊢
    linarith

lemma sum_inv_sq_le (D : ℕ) : ∑ d ∈ Icc 5 D, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / 4 := by
  have hsub : Icc 5 D ⊆ Ico 5 (D + 5) := by
    intro d hd; simp only [Finset.mem_Icc, Finset.mem_Ico] at hd ⊢; omega
  calc ∑ d ∈ Icc 5 D, (1 : ℝ) / (d : ℝ) ^ 2 ≤ ∑ d ∈ Ico 5 (D + 5), (1 : ℝ) / (d : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 1 / 4 - 1 / ((D : ℝ) + 4) := tele D
    _ ≤ 1 / 4 := by have : (0 : ℝ) < 1 / ((D : ℝ) + 4) := by positivity
                    linarith

/-- number of primes `≤ D` is at most `D / 3 + 3` (for `D ≥ 6`) -/
lemma card_primes_le (D : ℕ) (hD : 6 ≤ D) :
    (#{p ∈ range (D + 1) | p.Prime} : ℝ) ≤ (D : ℝ) / 3 + 3 := by
  have h1 : #{p ∈ range (D + 1) | p.Prime} = Nat.primeCounting' (D + 1) := by
    rw [Nat.primeCounting', Nat.count_eq_card_filter_range]
  have h2 := Nat.primeCounting'_add_le (a := 6) (k := 7) (by norm_num) (by norm_num) (D - 6)
  have h3 : Nat.primeCounting' 7 = 3 := by decide
  have h4 : Nat.totient 6 = 2 := by decide
  rw [show 7 + (D - 6) = D + 1 by omega, h3, h4] at h2
  rw [h1]
  have h5 : ((D - 6) / 6 : ℕ) * 6 ≤ D - 6 := Nat.div_mul_le_self _ _
  have h6 : (Nat.primeCounting' (D + 1) : ℝ) ≤ 3 + 2 * (((D - 6) / 6 : ℕ) + 1 : ℝ) := by
    exact_mod_cast h2
  have h7 : (((D - 6) / 6 : ℕ) : ℝ) * 6 ≤ (D : ℝ) - 6 := by
    have : (((D - 6) / 6 : ℕ) * 6 : ℕ) ≤ D - 6 := h5
    have h8 : ((D - 6 : ℕ) : ℝ) = (D : ℝ) - 6 := by push_cast [Nat.cast_sub hD]; ring
    rw [← h8]; exact_mod_cast this
  linarith

/-- The squarefree gap `√x`: for `x ≥ 4000` there is a squarefree `y ∈ (x, x + √x]`. -/
theorem exists_squarefree_sqrt (x : ℕ) (hx : 4000 ≤ x) :
    ∃ y, x < y ∧ y ≤ x + Nat.sqrt x ∧ Squarefree y := by
  set L := Nat.sqrt x with hL
  set D := Nat.sqrt (x + L) with hDdef
  have hL61 : 61 ≤ L := by
    rw [hL]; exact Nat.le_sqrt'.mpr (by omega)
  have hxL : x < (L + 1) ^ 2 := by rw [hL]; exact Nat.lt_succ_sqrt' x
  have hDL : D ≤ L + 1 := by
    rw [hDdef]
    have : x + L < (L + 2) ^ 2 := by nlinarith
    have := Nat.sqrt_lt'.mpr this
    omega
  have hD6 : 6 ≤ D := by
    rw [hDdef]; exact Nat.le_sqrt'.mpr (by nlinarith)
  by_contra hno
  push Not at hno
  -- every element of the interval is divisible by `p²` for a prime `p ≤ D`
  set S := {p ∈ range (D + 1) | p.Prime} with hS
  have hcover : Ioc x (x + L) ⊆ S.biUnion (fun p => {n ∈ Ioc x (x + L) | p ^ 2 ∣ n}) := by
    intro n hn
    have hn' := Finset.mem_Ioc.mp hn
    have hns : ¬ Squarefree n := hno n hn'.1 hn'.2
    rw [Nat.squarefree_iff_prime_squarefree] at hns
    push Not at hns
    obtain ⟨p, hp, hpn⟩ := hns
    have hpp : p.Prime := hp
    have hple : p * p ≤ n := Nat.le_of_dvd (by omega) hpn
    rw [Finset.mem_biUnion]
    refine ⟨p, ?_, ?_⟩
    · rw [hS, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, hpp⟩
      have : p ≤ D := by rw [hDdef]; exact Nat.le_sqrt.mpr (by omega)
      omega
    · rw [Finset.mem_filter]; exact ⟨hn, by rw [pow_two]; exact hpn⟩
  have hcardL : #(Ioc x (x + L)) = L := by simp
  have hle1 : L ≤ ∑ p ∈ S, (L / p ^ 2 + 1) := by
    calc L = #(Ioc x (x + L)) := hcardL.symm
      _ ≤ #(S.biUnion (fun p => {n ∈ Ioc x (x + L) | p ^ 2 ∣ n})) := card_le_card hcover
      _ ≤ ∑ p ∈ S, #{n ∈ Ioc x (x + L) | p ^ 2 ∣ n} := card_biUnion_le
      _ ≤ ∑ p ∈ S, (L / p ^ 2 + 1) := by
          apply Finset.sum_le_sum; intro p hp
          have hpp : p.Prime := (Finset.mem_filter.mp hp).2
          exact card_mult_le x L (p ^ 2) (by have := hpp.pos; positivity)
  -- real bound
  have hle2 : (L : ℝ) ≤ ∑ p ∈ S, ((L : ℝ) / (p : ℝ) ^ 2) + (#S : ℝ) := by
    have : (L : ℝ) ≤ ((∑ p ∈ S, (L / p ^ 2 + 1) : ℕ) : ℝ) := by exact_mod_cast hle1
    rw [Nat.cast_sum] at this
    calc (L : ℝ) ≤ ∑ p ∈ S, (((L / p ^ 2 + 1 : ℕ)) : ℝ) := this
      _ ≤ ∑ p ∈ S, ((L : ℝ) / (p : ℝ) ^ 2 + 1) := by
          apply Finset.sum_le_sum; intro p hp
          push_cast
          have := Nat.cast_div_le (α := ℝ) (m := L) (n := p ^ 2)
          push_cast at this
          linarith
      _ = ∑ p ∈ S, ((L : ℝ) / (p : ℝ) ^ 2) + (#S : ℝ) := by
          rw [Finset.sum_add_distrib]; simp
  have hsub : S ⊆ {2, 3} ∪ Icc 5 D := by
    intro p hp
    rw [hS, Finset.mem_filter, Finset.mem_range] at hp
    have h2 := hp.2.two_le
    have h4 : p ≠ 4 := by rintro rfl; exact absurd hp.2 (by decide)
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
    omega
  have hsum : ∑ p ∈ S, ((L : ℝ) / (p : ℝ) ^ 2) ≤ (L : ℝ) / 4 + (L : ℝ) / 9 + (L : ℝ) / 4 := by
    calc ∑ p ∈ S, ((L : ℝ) / (p : ℝ) ^ 2)
        ≤ ∑ p ∈ ({2, 3} ∪ Icc 5 D : Finset ℕ), ((L : ℝ) / (p : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∑ p ∈ ({2, 3} : Finset ℕ), ((L : ℝ) / (p : ℝ) ^ 2) +
            ∑ p ∈ Icc 5 D, ((L : ℝ) / (p : ℝ) ^ 2) := by
            apply Finset.sum_union; rw [Finset.disjoint_left]; intro a ha hb
            simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at ha hb; omega
      _ ≤ (L : ℝ) / 4 + (L : ℝ) / 9 + (L : ℝ) / 4 := by
          have e1 : ∑ p ∈ ({2, 3} : Finset ℕ), ((L : ℝ) / (p : ℝ) ^ 2) = (L : ℝ) / 4 + (L : ℝ) / 9 := by
            rw [Finset.sum_pair (by norm_num)]; norm_num
          have e2 : ∑ p ∈ Icc 5 D, ((L : ℝ) / (p : ℝ) ^ 2) ≤ (L : ℝ) / 4 := by
            have := sum_inv_sq_le D
            have hL0 : (0 : ℝ) ≤ L := by positivity
            calc ∑ p ∈ Icc 5 D, ((L : ℝ) / (p : ℝ) ^ 2) = (L : ℝ) * ∑ p ∈ Icc 5 D, (1 : ℝ) / (p : ℝ) ^ 2 := by
                  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
              _ ≤ (L : ℝ) * (1 / 4) := mul_le_mul_of_nonneg_left this hL0
              _ = (L : ℝ) / 4 := by ring
          linarith
  have hS3 := card_primes_le D hD6
  have hDLr : (D : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast hDL
  have hL61r : (61 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL61
  linarith




lemma nat_sum_cast (L : ℕ) (S : Finset ℕ) :
    ((∑ p ∈ S, (L / p ^ 2 + 1) : ℕ) : ℝ) ≤ ∑ p ∈ S, ((L : ℝ) / (p : ℝ) ^ 2) + (#S : ℝ) := by
  rw [Nat.cast_sum]
  calc ∑ p ∈ S, (((L / p ^ 2 + 1 : ℕ)) : ℝ) ≤ ∑ p ∈ S, ((L : ℝ) / (p : ℝ) ^ 2 + 1) := by
        apply Finset.sum_le_sum; intro p _
        push_cast
        have := Nat.cast_div_le (α := ℝ) (m := L) (n := p ^ 2)
        push_cast at this
        linarith
    _ = ∑ p ∈ S, ((L : ℝ) / (p : ℝ) ^ 2) + (#S : ℝ) := by
        rw [Finset.sum_add_distrib]; simp

lemma small_sum (L D : ℕ) :
    ∑ p ∈ {p ∈ range (D + 1) | p.Prime}, ((L : ℝ) / (p : ℝ) ^ 2) ≤
      (L : ℝ) / 4 + (L : ℝ) / 9 + (L : ℝ) / 4 := by
  have hsub : {p ∈ range (D + 1) | p.Prime} ⊆ {2, 3} ∪ Icc 5 D := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    have h2 := hp.2.two_le
    have h4 : p ≠ 4 := by rintro rfl; exact absurd hp.2 (by decide)
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
    omega
  calc ∑ p ∈ {p ∈ range (D + 1) | p.Prime}, ((L : ℝ) / (p : ℝ) ^ 2)
      ≤ ∑ p ∈ ({2, 3} ∪ Icc 5 D : Finset ℕ), ((L : ℝ) / (p : ℝ) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ p ∈ ({2, 3} : Finset ℕ), ((L : ℝ) / (p : ℝ) ^ 2) +
          ∑ p ∈ Icc 5 D, ((L : ℝ) / (p : ℝ) ^ 2) := by
          apply Finset.sum_union; rw [Finset.disjoint_left]; intro a ha hb
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at ha hb; omega
    _ ≤ (L : ℝ) / 4 + (L : ℝ) / 9 + (L : ℝ) / 4 := by
        have e1 : ∑ p ∈ ({2, 3} : Finset ℕ), ((L : ℝ) / (p : ℝ) ^ 2) = (L : ℝ) / 4 + (L : ℝ) / 9 := by
          rw [Finset.sum_pair (by norm_num)]; norm_num
        have e2 : ∑ p ∈ Icc 5 D, ((L : ℝ) / (p : ℝ) ^ 2) ≤ (L : ℝ) / 4 := by
          have := sum_inv_sq_le D
          have hL0' : (0 : ℝ) ≤ L := by positivity
          calc ∑ p ∈ Icc 5 D, ((L : ℝ) / (p : ℝ) ^ 2)
              = (L : ℝ) * ∑ p ∈ Icc 5 D, (1 : ℝ) / (p : ℝ) ^ 2 := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
            _ ≤ (L : ℝ) * (1 / 4) := mul_le_mul_of_nonneg_left this hL0'
            _ = (L : ℝ) / 4 := by ring
        linarith

/-- `π(2L) ≤ L / 10` for all large `L` (from Mathlib's `π(x) ≤ log 4 · x / log √x + √x`). -/
lemma pi_two_mul_le : ∀ᶠ L : ℕ in Filter.atTop, (Nat.primeCounting (2 * L) : ℝ) ≤ (L : ℝ) / 10 := by
  have ht : Filter.Tendsto (fun L : ℕ => Real.log (L : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 2000,
    ht.eventually (Filter.eventually_ge_atTop (80 * Real.log 4))] with L hL hlog
  have hLr : (2000 : ℝ) ≤ L := by exact_mod_cast hL
  have hx : (1 : ℝ) < ((2 * L : ℕ) : ℝ) := by push_cast; linarith
  have hpi := Chebyshev.pi_le_log4_mul_div hx
  rw [Nat.floor_natCast] at hpi
  push_cast at hpi
  have hL0 : (0 : ℝ) < L := by linarith
  have hlog4 : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  -- `log √(2L) ≥ 40 log 4`
  have hsq : Real.log (Real.sqrt (2 * (L : ℝ))) = Real.log (2 * (L : ℝ)) / 2 := by
    rw [Real.log_sqrt (by positivity)]
  have hl2 : Real.log (L : ℝ) ≤ Real.log (2 * (L : ℝ)) :=
    Real.log_le_log hL0 (by linarith)
  have hls : 40 * Real.log 4 ≤ Real.log (Real.sqrt (2 * (L : ℝ))) := by
    rw [hsq]; linarith
  have hlspos : 0 < Real.log (Real.sqrt (2 * (L : ℝ))) := by linarith
  have h1 : Real.log 4 * (2 * (L : ℝ)) / Real.log (Real.sqrt (2 * (L : ℝ))) ≤ (L : ℝ) / 20 := by
    rw [div_le_iff₀ hlspos]
    nlinarith
  -- `√(2L) ≤ L / 20`
  have h2 : Real.sqrt (2 * (L : ℝ)) ≤ (L : ℝ) / 20 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  linarith

set_option maxHeartbeats 1000000 in
/-- The squarefree gap `x ^ (1/3)`: every large `x` has a squarefree `y` with `(y - x) ^ 3 ≤ x`. -/
theorem exists_squarefree_cbrt : ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    ∃ y : ℕ, x < y ∧ Squarefree y ∧ (y - x) ^ 3 ≤ x := by
  obtain ⟨L0, hL0⟩ := Filter.eventually_atTop.mp pi_two_mul_le
  set M := max L0 100 with hM
  refine ⟨M ^ 3, fun x hx => ?_⟩
  classical
  set L := Nat.findGreatest (fun L => L ^ 3 ≤ x) x with hLdef
  have hL3 : L ^ 3 ≤ x := by
    rw [hLdef]; exact Nat.findGreatest_spec (P := fun L => L ^ 3 ≤ x) (Nat.zero_le x) (by simp)
  have hML : M ≤ L := by
    rw [hLdef]
    have hMx : M ≤ x := calc M = M ^ 1 := (pow_one M).symm
      _ ≤ M ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ x := hx
    exact Nat.le_findGreatest hMx hx
  have hxL : x < (L + 1) ^ 3 := by
    by_contra hc
    push Not at hc
    have hle : L + 1 ≤ x := by
      calc L + 1 ≤ (L + 1) ^ 3 := by
            calc L + 1 = (L + 1) ^ 1 := (pow_one _).symm
              _ ≤ (L + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
        _ ≤ x := hc
    have := Nat.findGreatest_is_greatest (P := fun L => L ^ 3 ≤ x) (Nat.lt_succ_self L) hle
    exact this hc
  have hL100 : 100 ≤ L := le_trans (le_max_right _ _) hML
  have hpiL : (Nat.primeCounting (2 * L) : ℝ) ≤ (L : ℝ) / 10 := hL0 L (le_trans (le_max_left _ _) hML)
  clear_value L
  -- a squarefree number in `(x, x + L]`
  suffices hex : ∃ y, x < y ∧ y ≤ x + L ∧ Squarefree y by
    obtain ⟨y, h1, h2, h3⟩ := hex
    refine ⟨y, h1, h3, ?_⟩
    calc (y - x) ^ 3 ≤ L ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ x := hL3
  by_contra hno
  push Not at hno
  set I := Ioc x (x + L) with hI
  set S := {p ∈ range (2 * L + 1) | p.Prime} with hS
  set B1 := S.biUnion (fun p => {n ∈ I | p ^ 2 ∣ n}) with hB1
  set B2 := {n ∈ I | ∀ p : ℕ, p.Prime → p * p ∣ n → 2 * L < p} with hB2
  have hcover : I ⊆ B1 ∪ B2 := by
    intro n hn
    by_cases h : ∀ p : ℕ, p.Prime → p * p ∣ n → 2 * L < p
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, h⟩)
    · push Not at h
      obtain ⟨p, hp, hpn, hpL⟩ := h
      refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, ?_, ?_⟩)
      · rw [hS, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hp⟩
      · rw [Finset.mem_filter]; exact ⟨hn, by rw [pow_two]; exact hpn⟩
  -- every element of `B2` is `m p²` with a prime `p > 2L`; `n ↦ m` is injective
  have hsq : ∀ n ∈ I, ∃ p : ℕ, p.Prime ∧ p * p ∣ n := by
    intro n hn
    have hn' := Finset.mem_Ioc.mp hn
    have hns : ¬ Squarefree n := hno n hn'.1 hn'.2
    rw [Nat.squarefree_iff_prime_squarefree] at hns
    push Not at hns
    exact hns
  let q : ℕ → ℕ := fun n => if h : ∃ p : ℕ, p.Prime ∧ p * p ∣ n then Classical.choose h else 1
  have hq : ∀ n ∈ I, (q n).Prime ∧ q n * q n ∣ n := by
    intro n hn
    have h := hsq n hn
    simp only [q, dif_pos h]
    exact Classical.choose_spec h
  let f : ℕ → ℕ := fun n => n / (q n * q n)
  have hfmul : ∀ n ∈ I, f n * (q n * q n) = n := fun n hn => Nat.div_mul_cancel (hq n hn).2
  have hB2card : #B2 ≤ (L + 8) / 4 + 1 := by
    have hmaps : ∀ n ∈ B2, f n ∈ range ((L + 8) / 4 + 1) := by
      intro n hn
      rw [hB2, Finset.mem_filter] at hn
      obtain ⟨hnI, hbig⟩ := hn
      have hp := hbig (q n) (hq n hnI).1 (hq n hnI).2
      have hm := hfmul n hnI
      have hnI' := Finset.mem_Ioc.mp hnI
      rw [Finset.mem_range]
      have : 4 * f n ≤ L + 8 := by
        by_contra hc
        push Not at hc
        have h1 : (2 * L + 1) * (2 * L + 1) ≤ q n * q n := Nat.mul_le_mul hp hp
        have h2 : f n * ((2 * L + 1) * (2 * L + 1)) ≤ n :=
          (Nat.mul_le_mul_left _ h1).trans hm.le
        nlinarith
      omega
    have hinj : Set.InjOn f B2 := by
      intro n1 hn1 n2 hn2 heq
      have hn1' := (Finset.mem_filter.mp hn1)
      have hn2' := (Finset.mem_filter.mp hn2)
      have hp1 := hn1'.2 (q n1) (hq n1 hn1'.1).1 (hq n1 hn1'.1).2
      have hp2 := hn2'.2 (q n2) (hq n2 hn2'.1).1 (hq n2 hn2'.1).2
      have hm1 := hfmul n1 hn1'.1
      have hm2 := hfmul n2 hn2'.1
      have hI1 := Finset.mem_Ioc.mp hn1'.1
      have hI2 := Finset.mem_Ioc.mp hn2'.1
      set m := f n1 with hmdef
      rw [← heq] at hm2
      have hm0 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · rw [h0] at hm1; omega
        · exact h0
      rcases lt_trichotomy (q n1) (q n2) with hlt | heqq | hgt
      · exfalso
        have : q n1 * q n1 + (q n1 + q n2) ≤ q n2 * q n2 := by nlinarith
        have : m * (q n1 * q n1) + m * (q n1 + q n2) ≤ m * (q n2 * q n2) := by nlinarith
        nlinarith
      · rw [← hm1, ← hm2, heqq]
      · exfalso
        have : q n2 * q n2 + (q n1 + q n2) ≤ q n1 * q n1 := by nlinarith
        have : m * (q n2 * q n2) + m * (q n1 + q n2) ≤ m * (q n1 * q n1) := by nlinarith
        nlinarith
    calc #B2 ≤ #(range ((L + 8) / 4 + 1)) := Finset.card_le_card_of_injOn f hmaps hinj
      _ = (L + 8) / 4 + 1 := Finset.card_range _
  have hB1card : #B1 ≤ ∑ p ∈ S, (L / p ^ 2 + 1) := by
    calc #B1 ≤ ∑ p ∈ S, #{n ∈ I | p ^ 2 ∣ n} := card_biUnion_le
      _ ≤ ∑ p ∈ S, (L / p ^ 2 + 1) := by
          apply Finset.sum_le_sum; intro p hp
          have hpp : p.Prime := (Finset.mem_filter.mp hp).2
          exact card_mult_le x L (p ^ 2) (by have := hpp.pos; positivity)
  have hcardI : #I = L := by rw [hI, Nat.card_Ioc]; omega
  have htot : L ≤ ∑ p ∈ S, (L / p ^ 2 + 1) + ((L + 8) / 4 + 1) := by
    calc L = #I := hcardI.symm
      _ ≤ #(B1 ∪ B2) := card_le_card hcover
      _ ≤ #B1 + #B2 := card_union_le _ _
      _ ≤ _ := Nat.add_le_add hB1card hB2card
  -- real estimate
  have hSn : #S = Nat.primeCounting (2 * L) := by
    rw [hS, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hSr : (#S : ℝ) = (Nat.primeCounting (2 * L) : ℝ) := by rw [hSn]
  have hsum1 := nat_sum_cast L S
  have hsum2 := small_sum L (2 * L)
  rw [← hS] at hsum2
  have hB2r : (((L + 8) / 4 + 1 : ℕ) : ℝ) ≤ (L : ℝ) / 4 + 3 := by
    have h := Nat.div_mul_le_self (L + 8) 4
    have : (((L + 8) / 4 : ℕ) : ℝ) * 4 ≤ (L : ℝ) + 8 := by exact_mod_cast h
    push_cast; linarith
  have htotr : (L : ℝ) ≤ ((∑ p ∈ S, (L / p ^ 2 + 1) : ℕ) : ℝ) + (((L + 8) / 4 + 1 : ℕ) : ℝ) := by
    exact_mod_cast htot
  have hL100r : (100 : ℝ) ≤ L := by exact_mod_cast hL100
  linarith

/-- The exponents `k ≤ 2`, from the gap `√x`. -/
theorem k_le_two : ∀ k : ℕ, 1 ≤ k → k ≤ 2 → ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
    ∃ y : ℕ, x < y ∧ Squarefree y ∧ (y - x) ^ k ≤ x := by
  intro k hk1 hk2
  refine ⟨4000, fun x hx => ?_⟩
  obtain ⟨y, hxy, hyL, hy⟩ := exists_squarefree_sqrt x hx
  refine ⟨y, hxy, hy, ?_⟩
  have h1 : 1 ≤ y - x := by omega
  have h2 : y - x ≤ Nat.sqrt x := by omega
  calc (y - x) ^ k ≤ (y - x) ^ 2 := Nat.pow_le_pow_right h1 hk2
    _ ≤ Nat.sqrt x ^ 2 := Nat.pow_le_pow_left h2 2
    _ ≤ x := Nat.sqrt_le' x


/-- Main: `k ≤ 3` is proved, `k = 4` is `H1`, `k ≥ 5` is `H2`. -/
theorem main : H1 → H2 → OMA.R_Erdos208_erdos_208_parts_i_R1.H2 := by
  intro h1 h2 k hk
  rcases (show k ≤ 2 ∨ k = 3 ∨ k = 4 ∨ 5 ≤ k by omega) with h | rfl | rfl | h5
  · exact k_le_two k hk h
  · exact exists_squarefree_cbrt
  · exact h1
  · exact h2 k h5

end OMA.R_Erdos208_erdos_208_parts_i_R1_H2_R2
