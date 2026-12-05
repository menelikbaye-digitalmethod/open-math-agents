import OMAStatements.S_oeis_a066352
import Mathlib

namespace W184A066352

open OMA.S_oeis_a066352

def S (n : ℕ) : ℕ := ((Finset.range (n + 1)).filter (fun p => p = 1 ∨ Nat.Prime p)).sup id

lemma step_eq (n : ℕ) : step n = n - S n := rfl

lemma S_le (n : ℕ) : S n ≤ n := by
  unfold S
  apply Finset.sup_le
  intro b hb
  simp only [Finset.mem_filter, Finset.mem_range] at hb
  simp only [id]
  omega

lemma S_ge (n r : ℕ) (hr : r ≤ n) (hp : r = 1 ∨ r.Prime) : r ≤ S n := by
  unfold S
  have : r ∈ (Finset.range (n + 1)).filter (fun p => p = 1 ∨ Nat.Prime p) := by
    simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hp⟩
  exact Finset.le_sup (f := id) this

lemma S_mem (n : ℕ) (hn : 1 ≤ n) : S n = 1 ∨ (S n).Prime := by
  have hne : ((Finset.range (n + 1)).filter (fun p => p = 1 ∨ Nat.Prime p)).Nonempty :=
    ⟨1, by simp; omega⟩
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup _ hne id
  simp only [Finset.mem_filter] at hi
  unfold S; rw [he]; exact hi.2

lemma step_lt (n : ℕ) (hn : 1 ≤ n) : step n < n := by
  rw [step_eq]
  have := S_ge n 1 hn (Or.inl rfl)
  omega

lemma step_le (n : ℕ) : step n ≤ n := by rw [step_eq]; omega

lemma step_small (m : ℕ) (hm : m ≤ 1) : step m = 0 := by
  rcases Nat.lt_or_ge m 1 with h | h
  · have : m = 0 := by omega
    subst this; have := step_le 0; omega
  · have := step_lt m h; omega

lemma iter_zero_aux (k : ℕ) : ∀ n, n ≤ k → step^[k] n = 0 := by
  induction k with
  | zero => intro n hn; simp only [Function.iterate_zero, id]; omega
  | succ k ih =>
    intro n hn
    rw [Function.iterate_succ_apply]
    apply ih
    rcases Nat.lt_or_ge n 1 with h | h
    · have : n = 0 := by omega
      subst this; have := step_le 0; omega
    · have := step_lt n h; omega

lemma tc_mem (n : ℕ) : step^[termCount n] n = 0 :=
  Nat.sInf_mem (s := {k : ℕ | (step^[k]) n = 0}) ⟨n, iter_zero_aux n n le_rfl⟩

lemma tc_le (n k : ℕ) (h : step^[k] n = 0) : termCount n ≤ k := Nat.sInf_le h

lemma tc_le_self (n : ℕ) : termCount n ≤ n := tc_le n n (iter_zero_aux n n le_rfl)

lemma tc_two (n : ℕ) : termCount n ≤ 2 + termCount (step (step n)) := by
  apply tc_le
  rw [add_comm, Function.iterate_add_apply]
  exact tc_mem (step (step n))

lemma tower_lt_succ (k : ℕ) : tower k < tower (k + 1) := by
  show tower k < 2 ^ tower k
  exact Nat.lt_two_pow_self

lemma tower_mono : Monotone tower :=
  monotone_nat_of_le_succ (fun k => (tower_lt_succ k).le)

lemma le_tower (k : ℕ) : k ≤ tower k := by
  induction k with
  | zero => simp [tower]
  | succ k ih => have := tower_lt_succ k; omega

lemma ls_spec (n : ℕ) : n ≤ tower (logStar n) :=
  Nat.sInf_mem (s := {k : ℕ | n ≤ tower k}) ⟨n, le_tower n⟩

lemma ls_le (n k : ℕ) (h : n ≤ tower k) : logStar n ≤ k := Nat.sInf_le h

lemma ls_min (n : ℕ) (h : 1 ≤ logStar n) : tower (logStar n - 1) < n := by
  by_contra h'
  have := ls_le n (logStar n - 1) (not_lt.mp h')
  omega

lemma ls_pos (n : ℕ) (h : 2 ≤ n) : 1 ≤ logStar n := by
  by_contra h'
  have h0 : logStar n = 0 := by omega
  have := ls_spec n
  rw [h0] at this
  simp [tower] at this
  omega

lemma step_bound (C : ℝ) (hC : ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p < q →
    (∀ r : ℕ, p < r → r < q → ¬ Nat.Prime r) →
    (q : ℝ) - (p : ℝ) ≤ C * (Real.log (p : ℝ)) ^ 2) (n : ℕ) (hn : 2 ≤ n) :
    0 < C ∧ (step n : ℝ) ≤ C * (Real.log n) ^ 2 := by
  set p := S n with hpdef
  have hp2 : 2 ≤ p := S_ge n 2 hn (Or.inr Nat.prime_two)
  have hpn : p ≤ n := S_le n
  have hpp : p.Prime := by
    rcases S_mem n (by omega) with h | h
    · omega
    · exact h
  have hex : ∃ q, n + 1 ≤ q ∧ q.Prime := Nat.exists_infinite_primes (n + 1)
  classical
  set q := Nat.find hex with hqdef
  have hq := Nat.find_spec hex
  have hgap : ∀ r : ℕ, p < r → r < q → ¬ Nat.Prime r := by
    intro r hr1 hr2 hr
    by_cases hrn : r ≤ n
    · have := S_ge n r hrn (Or.inr hr); omega
    · have := Nat.find_min' hex ⟨by omega, hr⟩
      omega
  have hcr := hC p q hpp hq.2 (by omega) hgap
  have hstep : (step n : ℝ) = (n:ℝ) - p := by
    rw [step_eq, Nat.cast_sub hpn]
  have hqn : (n:ℝ) + 1 ≤ q := by exact_mod_cast hq.1
  have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have hlogpn : Real.log p ≤ Real.log n :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < p)) (by exact_mod_cast hpn)
  have hCpos : 0 < C := by
    by_contra hc
    have : C * (Real.log p)^2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hc) (sq_nonneg _)
    have : (p:ℝ) ≤ n := by exact_mod_cast hpn
    linarith
  refine ⟨hCpos, ?_⟩
  rw [hstep]
  have : C * (Real.log p)^2 ≤ C * (Real.log n)^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogp hlogpn 2) hCpos.le
  linarith

lemma analytic (C : ℝ) (hC : 0 < C) : ∃ M : ℕ, 2 ≤ M ∧ ∀ x : ℝ, (M:ℝ) ≤ x →
    C * (Real.log (C * (Real.log x)^2))^2 ≤ Real.logb 2 x := by
  set D := |Real.log C| with hD
  set W := D + 81 * C + 1 with hW
  have hD0 : 0 ≤ D := abs_nonneg _
  have hW1 : 1 ≤ W := by linarith
  set U := W^4 with hU
  have hU1 : 1 ≤ U := one_le_pow₀ hW1
  refine ⟨⌈Real.exp U⌉₊ + 2, by omega, ?_⟩
  intro x hx
  have hx1 : Real.exp U ≤ x := by
    have := Nat.le_ceil (Real.exp U)
    push_cast at hx
    linarith
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos U) hx1
  set u := Real.log x with hu
  have huU : U ≤ u := by
    rw [hu, ← Real.log_exp U]
    exact Real.log_le_log (Real.exp_pos U) hx1
  have hu0 : 0 < u := by linarith
  set w := Real.sqrt (Real.sqrt u) with hw
  have hsu : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
  have hw4 : w^4 = u := by
    rw [hw, show (4:ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hsu, Real.sq_sqrt hu0.le]
  have hWw : W ≤ w := by
    rw [hw, Real.le_sqrt (by linarith) hsu, Real.le_sqrt (by positivity) hu0.le]
    rw [← pow_mul]; exact huU
  have hwpos : 0 < w := by linarith
  have hlogu : Real.log u ≤ 4 * w := by
    rw [← hw4, Real.log_pow]
    have := Real.log_le_sub_one_of_pos hwpos
    push_cast; linarith
  have hlogu0 : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have hsplit : Real.log (C * u^2) = Real.log C + 2 * Real.log u := by
    rw [Real.log_mul hC.ne' (by positivity), Real.log_pow]; push_cast; ring
  rw [hsplit]
  have habs : |Real.log C + 2 * Real.log u| ≤ 9 * w := by
    calc |Real.log C + 2 * Real.log u| ≤ |Real.log C| + |2 * Real.log u| := abs_add_le _ _
      _ = D + 2 * Real.log u := by rw [abs_of_nonneg (by linarith : 0 ≤ 2 * Real.log u)]
      _ ≤ 9 * w := by linarith
  have hsq : (Real.log C + 2 * Real.log u)^2 ≤ (9 * w)^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hw81 : 81 * C ≤ w^2 := by nlinarith
  have h1 : C * (Real.log C + 2 * Real.log u)^2 ≤ u := by
    calc C * (Real.log C + 2 * Real.log u)^2 ≤ C * (9 * w)^2 :=
          mul_le_mul_of_nonneg_left hsq hC.le
      _ = (81 * C) * w^2 := by ring
      _ ≤ w^2 * w^2 := mul_le_mul_of_nonneg_right hw81 (sq_nonneg w)
      _ = u := by rw [← hw4]; ring
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hl20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 : u ≤ Real.logb 2 x := by
    rw [Real.logb, ← hu, le_div_iff₀ hl20]
    nlinarith
  linarith

lemma ss_bound (C : ℝ) (hC0 : 0 < C)
    (hstepC : ∀ n : ℕ, 2 ≤ n → (step n : ℝ) ≤ C * (Real.log n) ^ 2)
    (M : ℕ) (hM : 2 ≤ M) (hMx : ∀ x : ℝ, (M:ℝ) ≤ x →
      C * (Real.log (C * (Real.log x)^2))^2 ≤ Real.logb 2 x)
    (n : ℕ) (hn : M ≤ n) : logStar (step (step n)) + 1 ≤ logStar n := by
  have hn2 : 2 ≤ n := by omega
  have hL := ls_pos n hn2
  set L := logStar n with hLdef
  have hT : n ≤ 2 ^ tower (L - 1) := by
    have := ls_spec n
    rw [← hLdef, show L = (L - 1) + 1 by omega] at this
    exact this
  have hlog : Real.logb 2 n ≤ tower (L - 1) := by
    have h1 : (n:ℝ) ≤ (2:ℝ) ^ tower (L - 1) := by exact_mod_cast hT
    have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (by exact_mod_cast (by omega : 0 < n)) h1
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h2
    exact h2
  have hss : (step (step n) : ℝ) ≤ Real.logb 2 n := by
    rcases Nat.lt_or_ge (step n) 2 with h | h
    · rw [step_small (step n) (by omega)]
      push_cast
      exact Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
    · have e1 := hstepC (step n) h
      have e2 := hstepC n hn2
      have hsn0 : (0:ℝ) < step n := by exact_mod_cast (by omega : 0 < step n)
      have hl0 : 0 ≤ Real.log (step n) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ step n))
      have hmono : Real.log (step n) ≤ Real.log (C * (Real.log n)^2) := Real.log_le_log hsn0 e2
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0 hmono 2) hC0.le
      have h3 := hMx n (by exact_mod_cast hn)
      linarith
  have hnat : step (step n) ≤ tower (L - 1) := by
    have : (step (step n) : ℝ) ≤ tower (L - 1) := le_trans hss hlog
    exact_mod_cast this
  have := ls_le _ _ hnat
  omega

lemma main_bound (M : ℕ) (hM : 2 ≤ M)
    (hss : ∀ n : ℕ, M ≤ n → logStar (step (step n)) + 1 ≤ logStar n) :
    ∀ n : ℕ, termCount n ≤ 2 * logStar n + M := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n M with h | h
    · have := tc_le_self n; omega
    · have h1 := tc_two n
      have hlt : step (step n) < n := by
        have := step_lt n (by omega)
        have := step_le (step n)
        omega
      have h2 := ih _ hlt
      have h3 := hss n h
      omega

end W184A066352

theorem OMA.solution : type_of% @OMA.S_oeis_a066352.main := by
  intro hcr
  obtain ⟨C, hC⟩ := hcr
  have hC0 : 0 < C := (W184A066352.step_bound C hC 2 le_rfl).1
  have hstepC : ∀ n : ℕ, 2 ≤ n →
      (OMA.S_oeis_a066352.step n : ℝ) ≤ C * (Real.log n) ^ 2 :=
    fun n hn => (W184A066352.step_bound C hC n hn).2
  obtain ⟨M, hM, hMx⟩ := W184A066352.analytic C hC0
  have hbound := W184A066352.main_bound M hM (W184A066352.ss_bound C hC0 hstepC M hM hMx)
  constructor
  · apply Asymptotics.IsBigO.of_bound ((2:ℝ) + M)
    rw [Filter.eventually_atTop]
    refine ⟨2, fun n hn => ?_⟩
    have h1 := hbound n
    have h2 := W184A066352.ls_pos n hn
    simp only [Real.norm_natCast]
    have h3 : (OMA.S_oeis_a066352.termCount n : ℝ) ≤ 2 * (OMA.S_oeis_a066352.logStar n) + M := by
      exact_mod_cast h1
    have h4 : (1:ℝ) ≤ OMA.S_oeis_a066352.logStar n := by exact_mod_cast h2
    nlinarith
  · refine ⟨M + 3, by omega, ?_⟩
    intro n hn hex
    have hmem : OMA.S_oeis_a066352.termCount (OMA.S_oeis_a066352.a n) = n :=
      Nat.sInf_mem (s := {m : ℕ | OMA.S_oeis_a066352.termCount m = n}) hex
    set m0 := OMA.S_oeis_a066352.a n with hm0
    have hb := hbound m0
    rw [hmem] at hb
    set L := OMA.S_oeis_a066352.logStar m0 with hL
    rcases Nat.lt_or_ge L 1 with hL0 | hL1
    · have hL0' : L = 0 := by omega
      have := W184A066352.ls_spec m0
      rw [← hL, hL0'] at this
      simp [OMA.S_oeis_a066352.tower] at this
      have := W184A066352.tc_le_self m0
      omega
    · have hlt := W184A066352.ls_min m0 hL1
      rw [← hL] at hlt
      have hdiv : n / (M + 3) ≤ L := by
        rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
        nlinarith
      have := W184A066352.tower_mono (show n / (M + 3) - 1 ≤ L - 1 by omega)
      omega
