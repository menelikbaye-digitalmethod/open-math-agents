import OMAStatements.S_oeis_a136612

-- Credit: @mkieffer1107.
-- The decomposition as two gaps is in OEIS A136612. The comparison of
-- the two logarithmic scales follows from Chebyshev's lower bound.
namespace OMA.R_oeis_a136612_R1
open Filter Real OMA.S_oeis_a136612

/-- The zero-based nth prime is eventually at most n², by an elementary Chebyshev bound. -/
theorem nth_prime_eventually_le_sq : ∀ᶠ n : ℕ in atTop, Nat.nth Nat.Prime n ≤ n^2 := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsmall : ∀ᶠ n : ℕ in atTop, ‖Real.log n‖ ≤ (Real.log 2/16)*‖(n:ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually
      (isLittleO_log_id_atTop.def (show 0 < Real.log 2/16 by positivity))
  filter_upwards [hsmall,eventually_ge_atTop 2] with n hs hn
  have hx : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hxp : (0:ℝ) < n := by linarith
  have hln := Real.log_nonneg (show (1:ℝ) ≤ n by linarith)
  simp only [Real.norm_eq_abs,abs_of_nonneg hln,abs_of_nonneg hxp.le] at hs
  have hsq : (1:ℝ) < (n:ℝ)^2 := by nlinarith
  have hlsq := Real.log_pos hsq
  have h4 : (n:ℝ)^2+1 ≤ (n:ℝ)^4 := by nlinarith [sq_nonneg ((n:ℝ)^2-2)]
  have hlog : Real.log ((n:ℝ)^2+1) ≤ 4*Real.log n := by
    have h := Real.log_le_log (show 0 < (n:ℝ)^2+1 by positivity) h4
    simpa only [Real.log_pow,Nat.cast_ofNat] using h
  have hmajor : (2*(n:ℝ)+4)*Real.log n < (n:ℝ)^2*Real.log 2 := calc
    _ ≤ (4*(n:ℝ)) * ((Real.log 2/16)*n) :=
      mul_le_mul (by linarith) hs hln (by positivity)
    _ < _ := by nlinarith [mul_pos (sq_pos_of_pos hxp) htwo]
  have hpi := Chebyshev.pi_ge (n^2)
  push_cast at hpi
  have hnpi : (n:ℝ) < (n^2).primeCounting := by
    refine lt_of_lt_of_le ?_ hpi
    apply (lt_div_iff₀ hlsq).mpr
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    nlinarith only [hmajor,hlog]
  by_contra! h
  have hh : (n^2).primeCounting ≤ n := by
    rw [Nat.primeCounting_eq_primeCounting'_succ]
    exact (Nat.monotone_primeCounting' (show n^2+1 ≤ Nat.nth Nat.Prime n by omega)).trans_eq
      (Nat.primeCounting'_nth_eq n)
  exact hnpi.not_ge (by exact_mod_cast hh)


private noncomputable def gap (n : ℕ) := Nat.nth Nat.Prime (n+1) - Nat.nth Nat.Prime n

/-- The two gaps in the OEIS definition start at n and n+2. -/
theorem sum_gaps (n : ℕ) : a n = gap n + gap (n+2) := by
  have mono : Monotone (Nat.nth Nat.Prime) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
  have h0 : Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime (n+1) := mono (by omega)
  have h2 : Nat.nth Nat.Prime (n+2) ≤ Nat.nth Nat.Prime (n+3) := mono (by omega)
  unfold a gap
  rw [show n+2+1 = n+3 by omega]
  omega

/-- The usual logarithmic-square upper bound on consecutive prime gaps. -/
def H1 : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in Filter.atTop,
  ((Nat.nth Nat.Prime (n+1) - Nat.nth Nat.Prime n : ℕ) : ℝ) ≤
    C*(Real.log (Nat.nth Nat.Prime n))^2

/-- A polynomial upper bound for the nth prime. -/
def H2 : Prop := ∀ᶠ n : ℕ in Filter.atTop, Nat.nth Nat.Prime n ≤ n^2

theorem polynomial_bound : H2 := nth_prime_eventually_le_sq

private theorem log_prime_bound {n : ℕ} (hp : Nat.nth Nat.Prime n ≤ n^2) :
    Real.log (Nat.nth Nat.Prime n) ≤ 2*Real.log n := by
  have hpos := (Nat.prime_nth_prime n).pos
  have cast : (Nat.nth Nat.Prime n : ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hp
  simpa only [Real.log_pow, Nat.cast_ofNat] using
    Real.log_le_log (by exact_mod_cast hpos) cast

private theorem log_shift {n : ℕ} (hn : 2 ≤ n) :
    Real.log (n+2 : ℕ) ≤ 2*Real.log n := by
  have h : n+2 ≤ n^2 := by nlinarith [Nat.mul_le_mul_left n hn]
  have cast : ((n+2 : ℕ) : ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast h
  simpa only [Real.log_pow, Nat.cast_ofNat] using
    Real.log_le_log (by positivity) cast

theorem cramer_of_sum (hs : type_of% @OMA.S_oeis_a136612.main) : H1 := by
  obtain ⟨C,hC,h⟩ := hs
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop 2] with n hs hn
  have hnp := Nat.add_two_le_nth_prime n
  have hnlt : (n:ℝ) ≤ Nat.nth Nat.Prime n := by exact_mod_cast (show n ≤ Nat.nth Nat.Prime n by omega)
  have hp := Real.log_le_log (show (0:ℝ) < n by exact_mod_cast (show 0 < n by omega)) hnlt
  have hln := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
  have hg : gap n ≤ a n := by rw [sum_gaps]; omega
  calc
    ((gap n : ℕ) : ℝ) ≤ (a n:ℝ) := by exact_mod_cast hg
    _ ≤ C*(Real.log n)^2 := hs
    _ ≤ C*(Real.log (Nat.nth Nat.Prime n))^2 := by gcongr

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a136612.main := by
  rintro ⟨C,hC,h⟩ growth
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 h
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.1 growth
  refine ⟨20*C,by positivity,Filter.eventually_atTop.2 ⟨max 2 (max N M),?_⟩⟩
  intro n hn
  have hn2 : 2 ≤ n := by omega
  have ha := log_prime_bound (hM n (by omega))
  have hb := log_prime_bound (n:=n+2) (hM (n+2) (by omega))
  have hz := log_shift hn2
  have hc : Real.log (Nat.nth Nat.Prime (n+2)) ≤ 4*Real.log n := by linarith
  have a0 := Real.log_nonneg (show (1:ℝ) ≤ Nat.nth Nat.Prime n by
    exact_mod_cast (Nat.prime_nth_prime n).one_lt.le)
  have a2 := Real.log_nonneg (show (1:ℝ) ≤ Nat.nth Nat.Prime (n+2) by
    exact_mod_cast (Nat.prime_nth_prime (n+2)).one_lt.le)
  have ha' : C*(Real.log (Nat.nth Nat.Prime n))^2 ≤ C*(2*Real.log n)^2 := by gcongr
  have hc' : C*(Real.log (Nat.nth Nat.Prime (n+2)))^2 ≤ C*(4*Real.log n)^2 := by gcongr
  have b0 := (hN n (by omega)).trans ha'
  have b2 := (hN (n+2) (by omega)).trans hc'
  rw [sum_gaps, Nat.cast_add]
  calc
    _ ≤ C*(2*Real.log n)^2 + C*(4*Real.log n)^2 := add_le_add b0 b2
    _ = _ := by ring

/-- Equivalence to the usual Cramér prime-gap conjecture. -/
theorem iff_cramer : (type_of% @OMA.S_oeis_a136612.main) ↔ H1 :=
  ⟨cramer_of_sum,fun h => main h polynomial_bound⟩

open scoped Asymptotics

/-- The Big-O formulation used by the formal statement of Cramér's conjecture. -/
theorem iff_cramer_bigO : (type_of% @OMA.S_oeis_a136612.main) ↔
    (fun n : ℕ => ((Nat.nth Nat.Prime (n+1) - Nat.nth Nat.Prime n : ℕ) : ℝ)) =O[atTop]
      (fun n : ℕ => (Real.log (Nat.nth Nat.Prime n))^2) := by
  rw [iff_cramer]
  constructor
  · rintro ⟨C, _, h⟩
    apply Asymptotics.isBigO_iff.mpr
    refine ⟨C, ?_⟩
    filter_upwards [h] with n hn
    simpa only [Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg (Nat.nth Nat.Prime (n+1)-Nat.nth Nat.Prime n) : (0:ℝ) ≤ _),
      abs_of_nonneg (sq_nonneg (Real.log (Nat.nth Nat.Prime n)))] using hn
  · intro h
    obtain ⟨C, hC, h⟩ := Asymptotics.isBigO_iff'.mp h
    refine ⟨C,hC.le,?_⟩
    filter_upwards [h] with n hn
    simpa only [Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg (Nat.nth Nat.Prime (n+1)-Nat.nth Nat.Prime n) : (0:ℝ) ≤ _),
      abs_of_nonneg (sq_nonneg (Real.log (Nat.nth Nat.Prime n)))] using hn

end OMA.R_oeis_a136612_R1
