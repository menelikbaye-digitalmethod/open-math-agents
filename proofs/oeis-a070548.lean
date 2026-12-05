import OMAStatements.S_oeis_a070548

-- Problem: A070548: a(n) = Cardinality{ k in range 1 <= k <= n such that Moebius(k) = 1 }.
-- Upstream: formal-conjectures statements/oeis-a070548.lean:0 (declaration OMA.S_oeis_a070548.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- The squarefree density reuses the proof of oeis-a070548.R1.H1.
-- The mean-zero argument reuses the proof of the first reduction step of Erdős 969
-- and its Apache-2.0 Wiener–Ikehara port from PrimeNumberTheoremAnd.
-- The zeta growth bound adapts the Euler–Maclaurin argument in the Erdős 1063 proof.
-- The RH bound adapts the Lindelof, Perron and Mertens modules cited below.

section

/-! The density of the squarefree numbers is 6 / pi^2.

For k >= 1 write k = b^2 a with a squarefree. Then d^2 | k exactly when d | b, so the sum of
mu(d) over d^2 | k is the sum of mu over the divisors of b, which is 1 if b = 1 (that is, if k is
squarefree) and 0 otherwise. Summing over k <= n and exchanging the sums, the number of squarefree
k <= n is the sum over d of mu(d) floor(n / d^2). Dividing by n, each term tends to mu(d) / d^2
and is at most 1 / d^2 in absolute value, so by dominated convergence for series (Tannery) the
proportion tends to the sum of mu(d) / d^2, which is 1 / zeta(2) = 6 / pi^2. The two sign classes
of the Möbius function together are exactly the squarefree numbers. -/

open Finset

namespace SqfreeDensity

/-- The Dirichlet series of the Möbius function at 2. -/
lemma tsum_moebius_div_sq :
    ∑' d : ℕ, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ) ^ 2 = 6 / Real.pi ^ 2 := by
  have hs : (1 : ℝ) < (2 : ℂ).re := by norm_num
  have h1 := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs, riemannZeta_two] at h1
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h2 : LSeries (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) 2 =
      6 / (Real.pi : ℂ) ^ 2 := by
    field_simp
    field_simp at h1
    linear_combination h1
  have h3 : LSeries (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) 2 =
      ((∑' d : ℕ, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    unfold LSeries
    congr 1
    funext n
    rw [LSeries.term_def]
    split_ifs with hn
    · simp [hn]
    · rw [Complex.cpow_ofNat]
      push_cast
      rfl
  rw [h3] at h2
  exact_mod_cast h2

/-- For squarefree `a`, `d ^ 2 ∣ b ^ 2 * a` exactly when `d ∣ b`. -/
lemma sq_dvd_iff {a b d : ℕ} (ha : Squarefree a) (hd : 0 < d) :
    d * d ∣ b * b * a ↔ d ∣ b := by
  constructor
  · intro h
    obtain ⟨d', b', hcop, hd', hb'⟩ := Nat.exists_coprime d b
    have hg : 0 < Nat.gcd d b := Nat.gcd_pos_of_pos_left _ hd
    have h1 : d' * d' * (Nat.gcd d b * Nat.gcd d b) ∣ b' * b' * a * (Nat.gcd d b * Nat.gcd d b) := by
      have e1 : d' * d' * (Nat.gcd d b * Nat.gcd d b) = d * d := by
        conv_rhs => rw [hd']
        ring
      have e2 : b' * b' * a * (Nat.gcd d b * Nat.gcd d b) = b * b * a := by
        conv_rhs => rw [hb']
        ring
      rw [e1, e2]
      exact h
    have h2 : d' * d' ∣ b' * b' * a := Nat.dvd_of_mul_dvd_mul_right (Nat.mul_pos hg hg) h1
    have hcop2 : Nat.Coprime (d' * d') (b' * b') := Nat.Coprime.mul_left (Nat.Coprime.mul_right hcop hcop) (Nat.Coprime.mul_right hcop hcop)
    have h3 : d' * d' ∣ a := hcop2.dvd_of_dvd_mul_left h2
    have h4 : d' = 1 := Nat.isUnit_iff.mp (ha d' h3)
    rw [hd', h4, one_mul]
    exact Nat.gcd_dvd_right d b
  · intro h
    exact Dvd.dvd.mul_right (Nat.mul_dvd_mul h h) a


/-- The indicator of the squarefree numbers as a Möbius sum over square divisors. -/
lemma sum_moebius_sq_dvd {k N : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    ∑ d ∈ (Finset.Icc 1 N).filter (fun d => d * d ∣ k), ArithmeticFunction.moebius d =
      if Squarefree k then 1 else 0 := by
  obtain ⟨a, b, hab, ha⟩ := Nat.sq_mul_squarefree k
  have hk' : k = b * b * a := by
    rw [← hab]
    ring
  have hb : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · rw [h] at hk'
      simp at hk'
      omega
    · exact h
  have hapos : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [h] at hk'
      simp at hk'
      omega
    · exact h
  have hbk : b ≤ k := by
    calc b ≤ b * b := Nat.le_mul_self b
      _ ≤ b * b * a := Nat.le_mul_of_pos_right _ hapos
      _ = k := hk'.symm
  have hset : (Finset.Icc 1 N).filter (fun d => d * d ∣ k) = b.divisors := by
    ext d
    rw [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd1, -⟩, hdk⟩
      rw [hk'] at hdk
      exact ⟨(sq_dvd_iff ha (by omega)).mp hdk, hb.ne'⟩
    · rintro ⟨hdb, -⟩
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdb hb
      have hdle : d ≤ b := Nat.le_of_dvd hb hdb
      refine ⟨⟨hd1, by omega⟩, ?_⟩
      rw [hk']
      exact (sq_dvd_iff ha (by omega)).mpr hdb
  rw [hset]
  have hsum : ∑ d ∈ b.divisors, ArithmeticFunction.moebius d = if b = 1 then 1 else 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℤ => f b)
      ArithmeticFunction.moebius_mul_coe_zeta
    simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
    exact h
  rw [hsum]
  have hiff : b = 1 ↔ Squarefree k := by
    constructor
    · intro h1
      rw [hk', h1]
      simpa using ha
    · intro hsq
      exact Nat.isUnit_iff.mp (hsq b ⟨a, hk'⟩)
  simp only [hiff]

/-- The number of squarefree integers up to `n` as a Möbius sum. -/
lemma card_squarefree (n : ℕ) :
    (((Finset.Icc 1 n).filter (fun k => Squarefree k)).card : ℤ) =
      ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.moebius d * ((n / (d * d) : ℕ) : ℤ) := by
  classical
  rw [Finset.card_filter]
  push_cast
  have h1 : ∀ k ∈ Finset.Icc 1 n, (if Squarefree k then (1 : ℤ) else 0) =
      ∑ d ∈ Finset.Icc 1 n, if d * d ∣ k then ArithmeticFunction.moebius d else 0 := by
    intro k hk
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    rw [← sum_moebius_sq_dvd hk1 hkn, Finset.sum_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hIcc : Finset.Icc 1 n = Finset.Ioc 0 n := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have h := Nat.Ioc_filter_dvd_card_eq_div n (d * d)
  rw [hIcc]
  exact_mod_cast h

/-- The two sign classes of the Möbius function together are the squarefree numbers. -/
lemma card_sign_add (n : ℕ) :
    ((Finset.Icc 1 n).filter (fun k => ArithmeticFunction.moebius k = 1)).card +
      ((Finset.Icc 1 n).filter (fun k => ArithmeticFunction.moebius k = -1)).card =
      ((Finset.Icc 1 n).filter (fun k => Squarefree k)).card := by
  classical
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext k
    simp only [Finset.mem_union, Finset.mem_filter]
    rw [← ArithmeticFunction.moebius_ne_zero_iff_squarefree,
      ArithmeticFunction.moebius_ne_zero_iff_eq_or]
    tauto
  · rw [Finset.disjoint_filter]
    intro k _ h1 h2
    rw [h1] at h2
    norm_num at h2


/-- Each summand of the Möbius formula converges. -/
lemma term_tendsto (d : ℕ) :
    Filter.Tendsto (fun n : ℕ =>
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((n / (d * d) : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop (nhds (((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ) ^ 2)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hm : 0 < d * d := Nat.mul_pos hd hd
    have hmR : (0 : ℝ) < ((d * d : ℕ) : ℝ) := by exact_mod_cast hm
    have hratio : Filter.Tendsto (fun n : ℕ => ((n / (d * d) : ℕ) : ℝ) / (n : ℝ)) Filter.atTop
        (nhds (1 / ((d * d : ℕ) : ℝ))) := by
      have hlow : Filter.Tendsto (fun n : ℕ => 1 / ((d * d : ℕ) : ℝ) - 1 / (n : ℝ)) Filter.atTop
          (nhds (1 / ((d * d : ℕ) : ℝ))) := by
        have h := (tendsto_const_nhds (x := 1 / ((d * d : ℕ) : ℝ))
          (f := (Filter.atTop : Filter ℕ))).sub tendsto_one_div_atTop_nhds_zero_nat
        simpa using h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hnR : (0 : ℝ) < n := by exact_mod_cast hn
        have hdm : (d * d) * (n / (d * d)) + n % (d * d) = n := Nat.div_add_mod n (d * d)
        have hmod : n % (d * d) < d * d := Nat.mod_lt n hm
        have hreal : (n : ℝ) < ((d * d : ℕ) : ℝ) * ((n / (d * d) : ℕ) : ℝ) + ((d * d : ℕ) : ℝ) := by
          have h' : n < (d * d) * (n / (d * d)) + d * d := by omega
          exact_mod_cast h'
        rw [div_sub_div _ _ hmR.ne' hnR.ne', div_le_div_iff₀ (mul_pos hmR hnR) hnR]
        have h1 : (n : ℝ) - ((d * d : ℕ) : ℝ) ≤ ((d * d : ℕ) : ℝ) * ((n / (d * d) : ℕ) : ℝ) := by
          linarith
        nlinarith [mul_le_mul_of_nonneg_right h1 hnR.le]
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hnR : (0 : ℝ) < n := by exact_mod_cast hn
        have hle : ((n / (d * d) : ℕ) : ℝ) ≤ (n : ℝ) / ((d * d : ℕ) : ℝ) := Nat.cast_div_le
        rw [div_le_div_iff₀ hnR hmR]
        have h1 := (le_div_iff₀ hmR).mp hle
        linarith
    have h := hratio.const_mul ((ArithmeticFunction.moebius d : ℤ) : ℝ)
    have hval : ((ArithmeticFunction.moebius d : ℤ) : ℝ) * (1 / ((d * d : ℕ) : ℝ)) =
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ) ^ 2 := by
      push_cast
      ring
    rw [← hval]
    exact h.congr (fun n => by ring)

/-- The summands are dominated by `1 / d ^ 2`. -/
lemma term_bound {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    ‖((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((n / (d * d) : ℕ) : ℝ) / (n : ℝ)‖ ≤
      1 / (d : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    have hmu : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤ 1 := by
      have h := ArithmeticFunction.abs_moebius_le_one (n := d)
      exact_mod_cast h
    have hle : ((n / (d * d) : ℕ) : ℝ) ≤ (n : ℝ) / ((d * d : ℕ) : ℝ) := Nat.cast_div_le
    have hfl0 : (0 : ℝ) ≤ ((n / (d * d) : ℕ) : ℝ) := Nat.cast_nonneg _
    have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hfl0, abs_of_pos hnR,
      div_le_div_iff₀ hnR hd2]
    push_cast at hle
    have h1 : ((n / (d * d) : ℕ) : ℝ) * (d : ℝ) ^ 2 ≤ n := by
      have h2 := (le_div_iff₀ (by positivity)).mp hle
      nlinarith
    have h3 : (0 : ℝ) ≤ ((n / (d * d) : ℕ) : ℝ) * (d : ℝ) ^ 2 := mul_nonneg hfl0 hd2.le
    nlinarith [mul_le_mul_of_nonneg_right hmu h3]

/-- The density of the squarefree numbers is `6 / π ^ 2`. -/
theorem squarefree_density :
    Filter.Tendsto (fun n : ℕ =>
        ((((Finset.Icc 1 n).filter (fun k => ArithmeticFunction.moebius k = 1)).card : ℝ) +
          (((Finset.Icc 1 n).filter (fun k => ArithmeticFunction.moebius k = -1)).card : ℝ)) / n)
      Filter.atTop (nhds (6 / Real.pi ^ 2)) := by
  have hT := tendsto_tsum_of_dominated_convergence
    (f := fun (n : ℕ) (d : ℕ) =>
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((n / (d * d) : ℕ) : ℝ) / (n : ℝ))
    (g := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ) ^ 2)
    (bound := fun d : ℕ => 1 / (d : ℝ) ^ 2) (𝓕 := Filter.atTop)
    (Real.summable_one_div_nat_pow.mpr (by norm_num)) term_tendsto
    (by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      exact term_bound hn)
  rw [tsum_moebius_div_sq] at hT
  refine hT.congr (fun n => ?_)
  have hfin : ∑' d : ℕ,
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((n / (d * d) : ℕ) : ℝ) / (n : ℝ) =
      ∑ d ∈ Finset.Icc 1 n,
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((n / (d * d) : ℕ) : ℝ) / (n : ℝ) := by
    apply tsum_eq_sum
    intro d hd
    rw [Finset.mem_Icc] at hd
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · simp
    · have hlt : n < d * d := by
        have h1 : n < d := by omega
        exact lt_of_lt_of_le h1 (Nat.le_mul_self d)
      rw [Nat.div_eq_of_lt hlt]
      simp
  rw [hfin, ← Finset.sum_div]
  congr 1
  have h1 := card_squarefree n
  have h2 := card_sign_add n
  have h3 : ((((Finset.Icc 1 n).filter (fun k => ArithmeticFunction.moebius k = 1)).card : ℝ) +
      (((Finset.Icc 1 n).filter (fun k => ArithmeticFunction.moebius k = -1)).card : ℝ)) =
      ((((Finset.Icc 1 n).filter (fun k => Squarefree k)).card : ℕ) : ℝ) := by
    exact_mod_cast h2
  rw [h3]
  have h4 : ((((Finset.Icc 1 n).filter (fun k => Squarefree k)).card : ℤ) : ℝ) =
      ((∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.moebius d * ((n / (d * d) : ℕ) : ℤ) : ℤ) : ℝ) := by
    rw [h1]
  push_cast at h4
  exact h4.symm

end SqfreeDensity


theorem OMA.OeisA070548.squarefree_density :
    Filter.Tendsto (fun n : ℕ =>
      ((OMA.S_oeis_a070548.countSign 1 n : ℝ) + OMA.S_oeis_a070548.countSign (-1) n) / n)
      Filter.atTop (nhds (6 / Real.pi ^ 2)) :=
  SqfreeDensity.squarefree_density

end

section

/-! Apply Wiener–Ikehara to the nonnegative coefficients 1 + μ(n).
The Tauberian theorem is the Apache-2.0 PrimeNumberTheoremAnd port
from the checked Erdős 819 proof. -/
-- ATTRIBUTION. The proof of θ(x) ~ x (sections PNTX_Base … PNTX_Conseq below, the weak prime number
-- theorem via the Wiener–Ikehara tauberian theorem) is ported from the PrimeNumberTheoremAnd project,
--   https://github.com/AlexKontorovich/PrimeNumberTheoremAnd , commit 55270df807,
-- by Alex Kontorovich, Terence Tao and the project's contributors, used under the Apache License 2.0.
-- Files used: Mathlib/Algebra/Notation/Support.lean, Mathlib/Analysis/Asymptotics/Asymptotics.lean,
-- Mathlib/Analysis/SpecialFunctions/Log/Basic.lean, Sobolev.lean, Fourier.lean, SmoothExistence.lean,
-- Wiener.lean (up to WeakPNT) and parts of Consequences.lean. Modifications: blueprint annotations,
-- attributes and option settings removed and the call sites adjusted; the proofs of second_fourier and
-- limiting_cor_aux rewritten; four unproved and unused lemmas of Wiener.lean deleted.
section PNTX_Base

namespace Function

variable {α : Type*} [Zero α]

end Function


open Filter Topology

namespace Asymptotics

variable {α : Type*} {β : Type*} {E : Type*} {F : Type*} {G : Type*} {E' : Type*}
  {F' : Type*} {G' : Type*} {E'' : Type*} {F'' : Type*} {G'' : Type*} {R : Type*}
  {R' : Type*} {𝕜 : Type*} {𝕜' : Type*}

variable [Norm E] [Norm F] [Norm G]

variable [SeminormedAddCommGroup E'] [SeminormedAddCommGroup F'] [SeminormedAddCommGroup G']
  [NormedAddCommGroup E''] [NormedAddCommGroup F''] [NormedAddCommGroup G''] [SeminormedRing R]
  [SeminormedRing R']


theorem _root_.Filter.Eventually.natCast {f : ℝ → Prop} (hf : ∀ᶠ x in atTop, f x) :
    ∀ᶠ n : ℕ in atTop, f n :=
  tendsto_natCast_atTop_atTop.eventually hf

theorem IsBigO.natCast {f g : ℝ → E} (h : f =O[atTop] g) :
    (fun n : ℕ => f n) =O[atTop] fun n : ℕ => g n :=
  h.comp_tendsto tendsto_natCast_atTop_atTop

end Asymptotics


open Filter Real

end PNTX_Base

-- Ported from PrimeNumberTheoremAnd: Sobolev.lean
section PNTX_Sobolev

open Real Complex MeasureTheory Filter Topology BoundedContinuousFunction SchwartzMap  BigOperators
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

structure CS (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  h1 : ContDiff ℝ n toFun
  h2 : HasCompactSupport toFun

theorem CS.ext {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : CS n E}
    (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; cases h; rfl

structure trunc extends (CS 2 ℝ) where
  h3 : (Set.Icc (-1) (1)).indicator 1 ≤ toFun
  h4 : toFun ≤ Set.indicator (Set.Ioo (-2) (2)) 1

structure W1 (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  smooth : ContDiff ℝ n toFun
  integrable : ∀ ⦃k⦄, k ≤ n → Integrable (iteratedDeriv k toFun)

abbrev W21 := W1 2 ℂ

section lemmas

noncomputable def funscale {E : Type*} (g : ℝ → E) (R x : ℝ) : E := g (R⁻¹ • x)

lemma contDiff_ofReal : ContDiff ℝ ∞ ofReal := by
  have key x : HasDerivAt ofReal 1 x := hasDerivAt_id x |>.ofReal_comp
  have key' : deriv ofReal = fun _ => 1 := by ext x ; exact (key x).deriv
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (key x).differentiableAt, ?_⟩
  simpa [key'] using contDiff_const

lemma tendsto_funscale {f : ℝ → E} (hf : ContinuousAt f 0) (x : ℝ) :
    Tendsto (fun R => funscale f R x) atTop (𝓝 (f 0)) :=
  hf.tendsto.comp (by simpa using tendsto_inv_atTop_zero.mul_const x)

end lemmas

namespace CS

variable {f : CS n E} {R x v : ℝ}

instance : CoeFun (CS n E) (fun _ => ℝ → E) where coe := CS.toFun

instance : Coe (CS n ℝ) (CS n ℂ) where coe f := ⟨fun x => f x,
  contDiff_ofReal.of_le (mod_cast le_top) |>.comp f.h1, f.h2.comp_left (g := ofReal) rfl⟩

def neg (f : CS n E) : CS n E where
  toFun := -f
  h1 := f.h1.neg
  h2 := by simpa [HasCompactSupport, tsupport] using f.h2

instance : Neg (CS n E) where neg := neg

@[simp] lemma neg_apply {x : ℝ} : (-f) x = - (f x) := rfl

def smul (R : ℝ) (f : CS n E) : CS n E := ⟨R • f, f.h1.const_smul R, f.h2.smul_left⟩

instance : HSMul ℝ (CS n E) (CS n E) where hSMul := smul

@[simp] lemma smul_apply : (R • f) x = R • f x := rfl

lemma continuous (f : CS n E) : Continuous f := f.h1.continuous

noncomputable def deriv (f : CS (n + 1) E) : CS n E where
  toFun := _root_.deriv f
  h1 := (contDiff_succ_iff_deriv.mp f.h1).2.2
  h2 := f.h2.deriv

lemma hasDerivAt (f : CS (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  (f.h1.differentiable (by simp)).differentiableAt.hasDerivAt

lemma deriv_smul {f : CS (n + 1) E} : (R • f).deriv = R • f.deriv := by
  refine CS.ext (funext fun x => ?_) ; exact (f.hasDerivAt x |>.const_smul R).deriv

noncomputable def scale (g : CS n E) (R : ℝ) : CS n E := by
  by_cases h : R = 0
  · exact ⟨0, contDiff_const, by simp [HasCompactSupport, tsupport]⟩
  · refine ⟨fun x => funscale g R x, ?_, ?_⟩
    · exact g.h1.comp (contDiff_const_smul R⁻¹)
    · exact g.h2.comp_smul (inv_ne_zero h)

lemma deriv_scale {f : CS (n + 1) E} : (f.scale R).deriv = R⁻¹ • f.deriv.scale R := by
  refine CS.ext (funext fun v => ?_) ; by_cases hR : R = 0
  · simp [hR, scale, deriv]
  · simp only [scale, hR, ↓reduceDIte, smul_apply]
    exact ((f.hasDerivAt (R⁻¹ • v)).scomp v
      (by simpa using! (hasDerivAt_id v).const_smul R⁻¹)).deriv

lemma deriv_scale' {f : CS (n + 1) E} :
    (f.scale R).deriv v = R⁻¹ • f.deriv (R⁻¹ • v) := by
  rw [deriv_scale, smul_apply]
  by_cases hR : R = 0 <;> simp [hR, scale, funscale]

lemma hasDerivAt_scale (f : CS (n + 1) E) (R x : ℝ) :
    HasDerivAt (f.scale R) (R⁻¹ • _root_.deriv f (R⁻¹ • x)) x := by
  convert hasDerivAt (f.scale R) x ; rw [deriv_scale'] ; rfl

lemma tendsto_scale (f : CS n E) (x : ℝ) : Tendsto (fun R => f.scale R x) atTop (𝓝 (f 0)) := by
  apply (tendsto_funscale f.continuous.continuousAt x).congr'
  filter_upwards [eventually_ne_atTop 0] with R hR ; simp [scale, hR]

lemma bounded : ∃ C, ∀ v, ‖f v‖ ≤ C := by
  obtain ⟨x, hx⟩ :=
    (continuous_norm.comp f.continuous).exists_forall_ge_of_hasCompactSupport f.h2.norm
  exact ⟨_, hx⟩

end CS

namespace trunc

instance : CoeFun trunc (fun _ => ℝ → ℝ) where coe f := f.toFun

instance : Coe trunc (CS 2 ℝ) where coe := trunc.toCS

lemma nonneg (g : trunc) (x : ℝ) : 0 ≤ g x := (Set.indicator_nonneg (by simp) x).trans (g.h3 x)

lemma le_one (g : trunc) (x : ℝ) : g x ≤ 1 :=
  (g.h4 x).trans <| Set.indicator_le_self' (by simp) x

lemma zero (g : trunc) : g =ᶠ[𝓝 0] 1 := by
  have : Set.Icc (-1) 1 ∈ 𝓝 (0 : ℝ) := by apply Icc_mem_nhds <;> linarith
  exact eventually_of_mem this (fun x hx => le_antisymm (g.le_one x) (by simpa [hx] using g.h3 x))

@[simp] lemma zero_at {g : trunc} : g 0 = 1 := g.zero.eq_of_nhds

end trunc

namespace W1

instance : CoeFun (W1 n E) (fun _ => ℝ → E) where coe := W1.toFun

lemma continuous (f : W1 n E) : Continuous f := f.smooth.continuous

lemma differentiable (f : W1 (n + 1) E) : Differentiable ℝ f :=
  f.smooth.differentiable (by simp)

lemma iteratedDeriv_sub {f g : ℝ → E} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    iteratedDeriv n (f - g) = iteratedDeriv n f - iteratedDeriv n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have hf' : ContDiff ℝ n (deriv f) := hf.iterate_deriv' n 1
    have hg' : ContDiff ℝ n (deriv g) := hg.iterate_deriv' n 1
    have hfg : deriv (f - g) = deriv f - deriv g := by
      ext x ; apply deriv_sub
      · exact (hf.differentiable (by simp)).differentiableAt
      · exact (hg.differentiable (by simp)).differentiableAt
    simp_rw [iteratedDeriv_succ', ← ih hf' hg', hfg]

noncomputable def deriv (f : W1 (n + 1) E) : W1 n E where
  toFun := _root_.deriv f
  smooth := contDiff_succ_iff_deriv.mp f.smooth |>.2.2
  integrable k hk := by
    simpa [iteratedDeriv_succ'] using f.integrable (Nat.succ_le_succ hk)

lemma hasDerivAt (f : W1 (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  f.differentiable.differentiableAt.hasDerivAt

def sub (f g : W1 n E) : W1 n E where
  toFun := f - g
  smooth := f.smooth.sub g.smooth
  integrable k hk := by
    have hf : ContDiff ℝ k f := f.smooth.of_le (by simp [hk])
    have hg : ContDiff ℝ k g := g.smooth.of_le (by simp [hk])
    simpa [iteratedDeriv_sub hf hg] using (f.integrable hk).sub (g.integrable hk)

instance : Sub (W1 n E) where sub := sub

lemma integrable_iteratedDeriv_Schwarz {f : 𝓢(ℝ, ℂ)} : Integrable (iteratedDeriv n f) := by
  induction n generalizing f with
  | zero => exact f.integrable
  | succ n ih => simpa [iteratedDeriv_succ'] using! ih (f := SchwartzMap.derivCLM ℝ ℂ f)

noncomputable def of_Schwartz (f : 𝓢(ℝ, ℂ)) : W1 n ℂ where
  toFun := f
  smooth := f.smooth n
  integrable _ _ := integrable_iteratedDeriv_Schwarz

end W1

namespace W21

variable {f : W21}

noncomputable def norm (f : ℝ → ℂ) : ℝ :=
    (∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * (∫ v, ‖deriv (deriv f) v‖)

lemma norm_nonneg {f : ℝ → ℂ} : 0 ≤ norm f :=
  add_nonneg (integral_nonneg (fun t => by simp))
    (mul_nonneg (by positivity) (integral_nonneg (fun t => by simp)))

noncomputable instance : Norm W21 where norm := norm ∘ W1.toFun

noncomputable instance : Coe 𝓢(ℝ, ℂ) W21 where coe := W1.of_Schwartz

def ofCS2 (f : CS 2 ℂ) : W21 := by
  refine ⟨f, f.h1, fun k hk => ?_⟩ ; match k with
  | 0 => exact f.h1.continuous.integrable_of_hasCompactSupport f.h2
  | 1 => simpa using (f.h1.continuous_deriv one_le_two).integrable_of_hasCompactSupport f.h2.deriv
  | 2 => simpa [iteratedDeriv_succ] using
    (f.h1.iterate_deriv' 0 2).continuous.integrable_of_hasCompactSupport f.h2.deriv.deriv

instance : Coe (CS 2 ℂ) W21 where coe := ofCS2

instance : HMul (CS 2 ℂ) W21 (CS 2 ℂ) where
  hMul g f := ⟨g * f, g.h1.mul f.smooth, g.h2.mul_right⟩

instance : HMul (CS 2 ℝ) W21 (CS 2 ℂ) where hMul g f := (g : CS 2 ℂ) * f

lemma hf (f : W21) : Integrable f := f.integrable zero_le_two

lemma hf' (f : W21) : Integrable (deriv f) := by
  simpa [iteratedDeriv_succ] using f.integrable one_le_two

lemma hf'' (f : W21) : Integrable (deriv (deriv f))  := by
  simpa [iteratedDeriv_succ] using f.integrable le_rfl

end W21

theorem W21_approximation (f : W21) (g : trunc) :
    Tendsto (fun R => ‖f - (g.scale R * f : W21)‖) atTop (𝓝 0) := by

  -- Definitions
  let f' := f.deriv
  let f'' := f'.deriv
  let g' := (g : CS 2 ℝ).deriv
  let g'' := g'.deriv
  let h R v := 1 - g.scale R v
  let h' R := - (g.scale R).deriv
  let h'' R := - (g.scale R).deriv.deriv

  -- Properties of h
  have ch {R} : Continuous (fun v => (h R v : ℂ)) :=
    continuous_ofReal.comp <| continuous_const.sub (CS.continuous _)
  have ch' {R} : Continuous (fun v => (h' R v : ℂ)) := continuous_ofReal.comp (CS.continuous _)
  have ch'' {R} : Continuous (fun v => (h'' R v : ℂ)) := continuous_ofReal.comp (CS.continuous _)
  have dh R v : HasDerivAt (h R) (h' R v) v := by
    convert! CS.hasDerivAt_scale (g : CS 2 ℝ) R v |>.const_sub 1 using 1
    simp [h', CS.deriv_scale', show g.deriv.toFun = deriv g.toFun from rfl]
  have dh' R v : HasDerivAt (h' R) (h'' R v) v := ((g.scale R).deriv.hasDerivAt v).neg
  have hh1 R v : |h R v| ≤ 1 := by
    by_cases hR : R = 0 <;>
      simp only [CS.scale, funscale, smul_eq_mul, hR, ↓reduceDIte, Pi.zero_apply, sub_zero,
        abs_one, le_refl, h]
    rw [abs_le] ; constructor <;>
    linarith [g.le_one (R⁻¹ * v), g.nonneg (R⁻¹ * v)]
  have vR v : Tendsto (fun R : ℝ => v * R⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul v

  -- Proof
  convert_to Tendsto (fun R => W21.norm (fun v => h R v * f v)) atTop (𝓝 0)
  · ext R ; change W21.norm _ = _ ; congr ; ext v ; simp [h, sub_mul] ; rfl
  rw [show (0 : ℝ) = 0 + ((4 * π ^ 2)⁻¹ : ℝ) * 0 by simp]
  refine Tendsto.add ?_ (Tendsto.const_mul _ ?_)

  · let F R v := ‖h R v * f v‖
    have eh v : ∀ᶠ R in atTop, h R v = 0 := by
      filter_upwards [(vR v).eventually g.zero, eventually_ne_atTop 0] with R hR hR'
      simp [h, hR, CS.scale, hR', funscale, mul_comm R⁻¹]
    have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R
      exact (ch.mul f.continuous).norm.aestronglyMeasurable
    have e2 : ∀ᶠ (n : ℝ) in atTop, ∀ᵐ (a : ℝ), ‖F n a‖ ≤ ‖f a‖ := by
      apply Eventually.of_forall ; intro R
      apply Eventually.of_forall ; intro v
      simpa [F] using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      apply tendsto_nhds_of_eventually_eq ; filter_upwards [eh v] with R hR ; simp [F, hR]
    simpa [F] using tendsto_integral_filter_of_dominated_convergence _ e1 e2 f.hf.norm e4

  · let F R v := ‖h'' R v * f v + 2 * h' R v * f' v + h R v * f'' v‖
    convert_to Tendsto (fun R ↦ ∫ (v : ℝ), F R v) atTop (𝓝 0)
    · have this R v :
        deriv (deriv (fun v => h R v * f v)) v =
          h'' R v * f v + 2 * h' R v * f' v + h R v * f'' v := by
        have df v : HasDerivAt f (f' v) v := f.hasDerivAt v
        have df' v : HasDerivAt f' (f'' v) v := f'.hasDerivAt v
        have l3 v : HasDerivAt (fun v => h R v * f v) (h' R v * f v + h R v * f' v) v :=
          (dh R v).ofReal_comp.mul (df v)
        have l5 : HasDerivAt (fun v => h' R v * f v) (h'' R v * f v + h' R v * f' v) v :=
          (dh' R v).ofReal_comp.mul (df v)
        have l7 : HasDerivAt (fun v => h R v * f' v) (h' R v * f' v + h R v * f'' v) v :=
          (dh R v).ofReal_comp.mul (df' v)
        have d1 : deriv (fun v => h R v * f v) = fun v => h' R v * f v + h R v * f' v :=
          funext (fun v => (l3 v).deriv)
        rw [d1] ; convert! (l5.add l7).deriv using 1 ; ring
      simp_rw [this, F]

    obtain ⟨c1, mg'⟩ := g'.bounded
    obtain ⟨c2, mg''⟩ := g''.bounded
    let bound v := c2 * ‖f v‖ + 2 * c1 * ‖f' v‖ + ‖f'' v‖
    have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R ; apply (Continuous.norm ?_).aestronglyMeasurable
      exact ((ch''.mul f.continuous).add ((continuous_const.mul ch').mul f.deriv.continuous)).add
        (ch.mul f.deriv.deriv.continuous)
    have e2 : ∀ᶠ R in atTop, ∀ᵐ (a : ℝ), ‖F R a‖ ≤ bound a := by
      have hc1 : ∀ᶠ R in atTop, ∀ v, |h' R v| ≤ c1 := by
        filter_upwards [eventually_ge_atTop 1] with R hR v
        have hR' : R ≠ 0 := by linarith
        have : 0 ≤ R := by linarith
        simp only [CS.deriv_scale, CS.neg_apply, CS.smul_apply, smul_eq_mul, abs_neg, abs_mul,
          abs_inv, abs_eq_self.mpr this, ge_iff_le, h']
        simp only [CS.scale, hR', ↓reduceDIte, funscale, smul_eq_mul]
        convert_to _ ≤ c1 * 1
        · simp
        · rw [mul_comm]
          apply mul_le_mul (mg' _)
            (inv_le_of_inv_le₀ (by linarith) (by simpa using hR)) (by positivity)
          exact (abs_nonneg _).trans (mg' 0)
      have hc2 : ∀ᶠ R in atTop, ∀ v, |h'' R v| ≤ c2 := by
        filter_upwards [eventually_ge_atTop 1] with R hR v
        have e1 : 0 ≤ R := by linarith
        have e2 : R⁻¹ ≤ 1 := inv_le_of_inv_le₀ (by linarith) (by simpa using hR)
        have e3 : R ≠ 0 := by linarith
        simp only [CS.deriv_scale, CS.deriv_smul, CS.neg_apply, CS.smul_apply, smul_eq_mul, abs_neg,
          abs_mul, abs_inv, abs_eq_self.mpr e1, ge_iff_le, h'']
        convert_to _ ≤ 1 * (1 * c2)
        · simp
        apply mul_le_mul e2 ?_ (by positivity) zero_le_one
        apply mul_le_mul e2 ?_ (by positivity) zero_le_one
        simp only [CS.scale, e3, ↓reduceDIte, funscale, smul_eq_mul] ; apply mg''
      filter_upwards [hc1, hc2] with R hc1 hc2
      apply Eventually.of_forall ; intro v ; specialize hc1 v ; specialize hc2 v
      simp only [F, bound, norm_norm]
      refine (norm_add_le _ _).trans ?_ ; apply add_le_add
      · refine (norm_add_le _ _).trans ?_ ; apply add_le_add <;> simp only [Complex.norm_mul,
        Complex.norm_ofNat, norm_real, norm_eq_abs] <;> gcongr
      · simpa using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e3 : Integrable bound volume :=
      (((f.hf.norm).const_mul _).add ((f.hf'.norm).const_mul _)).add f.hf''.norm
    have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      have evg' : g' =ᶠ[𝓝 0] 0 := by convert! ← g.zero.deriv ; exact deriv_const' _
      have evg'' : g'' =ᶠ[𝓝 0] 0 := by convert! ← evg'.deriv ; exact deriv_const' _
      refine tendsto_norm_zero.comp <| (ZeroAtFilter.add ?_ ?_).add ?_
      · have eh'' v : ∀ᶠ R in atTop, h'' R v = 0 := by
          filter_upwards [(vR v).eventually evg'', eventually_ne_atTop 0] with R hR hR'
          simp only [CS.deriv_scale, CS.deriv_smul, CS.neg_apply, CS.smul_apply, smul_eq_mul,
            neg_eq_zero, mul_eq_zero, inv_eq_zero, hR', false_or, h'']
          simp only [CS.scale, hR', ↓reduceDIte, funscale, smul_eq_mul, mul_comm R⁻¹]
          exact hR
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eh'' v] with R hR ; simp [hR]
      · have eh' v : ∀ᶠ R in atTop, h' R v = 0 := by
          filter_upwards [(vR v).eventually evg'] with R hR
          simp [g'] at hR
          simp [h', CS.deriv_scale', mul_comm R⁻¹, hR]
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eh' v] with R hR ; simp [hR]
      · simpa [h] using! ((g.tendsto_scale v).const_sub 1).ofReal.mul tendsto_const_nhds
    simpa [F] using tendsto_integral_filter_of_dominated_convergence bound e1 e2 e3 e4

end PNTX_Sobolev

-- Ported from PrimeNumberTheoremAnd: Fourier.lean
section PNTX_Fourier

open FourierTransform Real Complex MeasureTheory Filter Topology BoundedContinuousFunction
  SchwartzMap VectorFourier BigOperators

local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩

section lemmas

@[simp]
theorem nnnorm_eq_of_mem_circle (z : Circle) : ‖z.val‖₊ = 1 :=
  NNReal.coe_eq_one.mp (by simp [Circle.norm_coe])

@[simp]
theorem nnnorm_circle_smul (z : Circle) (s : ℂ) : ‖z • s‖₊ = ‖s‖₊ := by
  simp [show z • s = z.val * s from rfl]

noncomputable def e (u : ℝ) : ℝ →ᵇ ℂ where
  toFun v := 𝐞 (-v * u)
  map_bounded' :=
    ⟨2, fun x y => (dist_le_norm_add_norm _ _).trans (by simp [Circle.norm_coe, one_add_one_eq_two])⟩

@[simp] lemma e_apply (u : ℝ) (v : ℝ) : e u v = 𝐞 (-v * u) := rfl

@[simp] lemma F_neg {f : ℝ → ℂ} {u : ℝ} : 𝓕 (fun x => -f x) u = - 𝓕 f u := by
  simp [fourier_eq, integral_neg]

@[simp] lemma F_add {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    𝓕 (fun x => f x + g x) x = 𝓕 f x + 𝓕 g x := by
  have : Continuous fun p : ℝ × ℝ ↦ ((innerₗ ℝ) p.1) p.2 := continuous_inner
  have := fourierIntegral_add continuous_fourierChar this hf hg
  exact congr_fun this x

@[simp] lemma F_sub {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    𝓕 (fun x => f x - g x) x = 𝓕 f x - 𝓕 g x := by
  simpa [sub_eq_add_neg, Pi.neg_def] using F_add hf hg.neg x

@[simp] lemma F_mul {f : ℝ → ℂ} {c : ℂ} {u : ℝ} :
    𝓕 (fun x => c * f x) u = c * 𝓕 f u := by
  exact congr_fun (VectorFourier.fourierIntegral_const_smul 𝐞 _ _ f c) u

end lemmas

theorem fourierIntegral_self_add_deriv_deriv (f : W21) (u : ℝ) :
    (1 + u ^ 2) * 𝓕 (f : ℝ → ℂ) u =
      𝓕 (fun u : ℝ => (f u - (1 / (4 * π ^ 2)) * deriv^[2] f u : ℂ)) u := by
  have l1 : Integrable (fun x => (((π : ℂ) ^ 2)⁻¹ * 4⁻¹) * deriv (deriv f) x) := by
    apply Integrable.const_mul ; simpa [iteratedDeriv_succ] using f.integrable le_rfl
  have l4 : Differentiable ℝ f := f.differentiable
  have l5 : Differentiable ℝ (deriv f) := f.deriv.differentiable
  simp [f.hf, l1, add_mul, Real.fourier_deriv f.hf' l5 f.hf'', Real.fourier_deriv f.hf l4 f.hf']
  field_simp [pi_ne_zero] ; ring_nf ; simp

@[simp] lemma deriv_ofReal : deriv ofReal = fun _ => 1 := by
  ext x ; exact ((hasDerivAt_id x).ofReal_comp).deriv

end PNTX_Fourier

-- Ported from PrimeNumberTheoremAnd: SmoothExistence.lean
section PNTX_Smooth

open MeasureTheory Set Real
open scoped ContDiff

lemma smooth_urysohn_support_Ioo {a b c d : ℝ} (h1 : a < b) (h3 : c < d) :
    ∃ Ψ : ℝ → ℝ, (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
    Set.indicator (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ Set.indicator (Set.Ioo a d) 1 ∧
    (Function.support Ψ = Set.Ioo a d) := by
  have := exists_contMDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    (modelWithCornersSelf ℝ ℝ) (s := Set.Iic a ∪ Set.Ici d) (t := Set.Icc b c)
    (IsClosed.union isClosed_Iic isClosed_Ici) isClosed_Icc
    (by
      simp_rw [Set.disjoint_union_left, Set.disjoint_iff, Set.subset_def,
        Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
        and_imp, imp_false, not_le, Set.mem_Ici]
      constructor <;> intros <;> linarith)
  obtain ⟨Ψ, hΨSmooth, hΨrange, hΨ0, hΨ1⟩ := this
  simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_Icc] at *
  use Ψ
  simp only [range_subset_iff, mem_Icc] at hΨrange
  refine ⟨ContMDiff.contDiff hΨSmooth, ?_, ?_, ?_, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc a d) isCompact_Icc
    simp only [Function.support_subset_iff, ne_eq, mem_Icc, ← hΨ0, not_or]
    bound
  · apply Set.indicator_le'
    · intro x hx
      rw [hΨ1 x |>.mp, Pi.one_apply]
      simpa using hx
    · exact fun x _ ↦ (hΨrange x).1
  · intro x
    apply Set.le_indicator_apply
    · exact fun _ ↦ (hΨrange x).2
    · intro hx
      rw [← hΨ0 x |>.mp]
      simpa [-not_and, mem_Ioo, not_and_or, not_lt] using hx
  · ext x
    simp only [Function.mem_support, ne_eq, mem_Ioo, ← hΨ0, not_or, not_le]



end PNTX_Smooth

-- Ported from PrimeNumberTheoremAnd: Wiener.lean (up to and including theorem WeakPNT)
section PNTX_Wiener

-- note: the opening of ArithmeticFunction introduces a notation σ that seems
-- impossible to hide, and hence parameters that are traditionally called σ will
-- have to be called σ' instead in this file.

open Real BigOperators ArithmeticFunction MeasureTheory Filter Set FourierTransform LSeries
  Asymptotics SchwartzMap
open Complex hiding log
open scoped Topology
open scoped ContDiff
open scoped ComplexConjugate

variable {n : ℕ} {A a b c d u x y t σ' : ℝ} {ψ Ψ : ℝ → ℂ} {F G : ℂ → ℂ} {f : ℕ → ℂ} {𝕜 : Type}
  [RCLike 𝕜]



noncomputable
def nterm (f : ℕ → ℂ) (σ' : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else ‖f n‖ / n ^ σ'

lemma nterm_eq_norm_term {f : ℕ → ℂ} : nterm f σ' n = ‖term f σ' n‖ := by
  by_cases h : n = 0 <;> simp [nterm, term, h]

theorem norm_term_eq_nterm_re (s : ℂ) :
    ‖term f s n‖ = nterm f (s.re) n := by
  simp only [nterm, term, apply_ite (‖·‖), norm_zero, norm_div]
  apply ite_congr rfl (fun _ ↦ rfl)
  intro h
  congr
  refine norm_natCast_cpow_of_pos (by omega) s

lemma hf_coe1 (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hσ : 1 < σ') :
    ∑' i, (‖term f σ' i‖₊ : ENNReal) ≠ ⊤ := by
  simp_rw [ENNReal.tsum_coe_ne_top_iff_summable_coe, ← norm_toNNReal]
  norm_cast
  apply Summable.toNNReal
  convert hf σ' hσ with i
  simp [nterm_eq_norm_term]

instance instMeasurableSpace : MeasurableSpace Circle :=
  inferInstanceAs <| MeasurableSpace <| Subtype _
instance instBorelSpace : BorelSpace Circle :=
  inferInstanceAs <| BorelSpace <| Subtype (· ∈ Metric.sphere (0 : ℂ) 1)


lemma first_fourier_aux1 (hψ : AEMeasurable ψ) {x : ℝ} (n : ℕ) : AEMeasurable fun (u : ℝ) ↦
    (‖fourierChar (-(u * ((1 : ℝ) / ((2 : ℝ) * π) * (n / x).log))) • ψ u‖ₑ : ENNReal) := by
  fun_prop

lemma first_fourier_aux2a :
    (2 : ℂ) * π * -(y * (1 / (2 * π) * Real.log ((n) / x))) = -(y * ((n) / x).log) := by
  calc
    _ = -(y * (((2 : ℂ) * π) / (2 * π) * Real.log ((n) / x))) := by ring
    _ = _ := by rw [div_self (by norm_num), one_mul]

lemma first_fourier_aux2 (hx : 0 < x) (n : ℕ) :
    term f σ' n * 𝐞 (-(y * (1 / (2 * π) * Real.log (n / x)))) • ψ y =
    term f (σ' + y * I) n • (ψ y * x ^ (y * I)) := by
  by_cases hn : n = 0
  · simp [term, hn]
  simp only [term, hn, ↓reduceIte]
  calc
    _ = (f n * (cexp ((2 * π * -(y * (1 / (2 * π) * Real.log (n / x)))) * I) /
        ↑((n : ℝ) ^ σ'))) • ψ y := by
      rw [Circle.smul_def, fourierChar_apply, ofReal_cpow (by norm_num)]
      simp only [one_div, mul_inv_rev, mul_neg, ofReal_neg, ofReal_mul, ofReal_ofNat, ofReal_inv,
        neg_mul, smul_eq_mul, ofReal_natCast]
      ring
    _ = (f n * (x ^ (y * I) / n ^ (σ' + y * I))) • ψ y := by
      congr 2
      have l1 : 0 < (n : ℝ) := by simpa using Nat.pos_iff_ne_zero.mpr hn
      have l2 : (x : ℂ) ≠ 0 := by simp [hx.ne.symm]
      have l3 : (n : ℂ) ≠ 0 := by simp [hn]
      rw [Real.rpow_def_of_pos l1, Complex.cpow_def_of_ne_zero l2, Complex.cpow_def_of_ne_zero l3]
      push_cast
      simp_rw [← Complex.exp_sub]
      congr 1
      rw [first_fourier_aux2a, Real.log_div l1.ne.symm hx.ne.symm]
      push_cast
      rw [Complex.ofReal_log hx.le]
      ring
    _ = _ := by simp ; group

lemma first_fourier (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hsupp : Integrable ψ) (hx : 0 < x) (hσ : 1 < σ') :
    ∑' n : ℕ, term f σ' n * (𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))) =
    ∫ t : ℝ, LSeries f (σ' + t * I) * ψ t * x ^ (t * I) := by

  calc
    _ = ∑' n, term f σ' n * ∫ (v : ℝ), 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      simp only [Real.fourier_eq]
      simp only [one_div, mul_inv_rev, RCLike.inner_apply', conj_trivial]
    _ = ∑' n, ∫ (v : ℝ), term f σ' n * 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      simp [integral_const_mul]
    _ = ∫ (v : ℝ), ∑' n, term f σ' n * 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      refine (integral_tsum ?_ ?_).symm
      · refine fun _ ↦ AEMeasurable.aestronglyMeasurable ?_
        have := hsupp.aemeasurable
        fun_prop
      · simp only [enorm_mul]
        simp_rw [lintegral_const_mul'' _ (first_fourier_aux1 hsupp.aemeasurable _)]
        calc
          _ = (∑' (i : ℕ), ‖term f σ' i‖ₑ) * ∫⁻ (a : ℝ), ‖ψ a‖ₑ ∂volume := by
            simp [ENNReal.tsum_mul_right, enorm_eq_nnnorm]
          _ ≠ ⊤ := ENNReal.mul_ne_top (hf_coe1 hf hσ)
            (ne_top_of_lt hsupp.2)
    _ = _ := by
      congr 1; ext y
      simp_rw [mul_assoc (LSeries _ _), ← smul_eq_mul (a := (LSeries _ _)), LSeries]
      rw [← Summable.tsum_smul_const]
      · simp_rw [first_fourier_aux2 hx]
      · apply Summable.of_norm
        convert hf σ' hσ with n
        rw [norm_term_eq_nterm_re]
        simp



lemma second_fourier_integrable_aux1a (hσ : 1 < σ') :
    IntegrableOn (fun (x : ℝ) ↦ cexp (-((x : ℂ) * ((σ' : ℂ) - 1)))) (Ici (-Real.log x)) := by
  norm_cast
  suffices IntegrableOn (fun (x : ℝ) ↦ (rexp (-(x * (σ' - 1))))) (Ici (-x.log)) _ from this.ofReal
  simp_rw [fun (a x : ℝ) ↦ (by ring : -(x * a) = -a * x)]
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  apply exp_neg_integrableOn_Ioi
  linarith

lemma second_fourier_integrable_aux1 (hcont : Measurable ψ) (hsupp : Integrable ψ) (hσ : 1 < σ') :
    let ν : Measure (ℝ × ℝ) := (volume.restrict (Ici (-Real.log x))).prod volume
    Integrable (Function.uncurry fun (u : ℝ) (a : ℝ) ↦ ((rexp (-u * (σ' - 1))) : ℂ) •
    (𝐞 (Multiplicative.ofAdd (-(a * (u / (2 * π))))) : ℂ) • ψ a) ν := by
  intro ν
  constructor
  · apply Measurable.aestronglyMeasurable
    -- `Multiplicative.ofAdd x` is definitionally `x`; unfold it by `change` since `fun_prop`
    -- does not see through it.
    change Measurable (Function.uncurry fun (u : ℝ) (a : ℝ) ↦ ((rexp (-u * (σ' - 1))) : ℂ) •
      (𝐞 (-(a * (u / (2 * π)))) : ℂ) • ψ a)
    simp only [neg_mul, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_sub, ofReal_one, smul_eq_mul]
    fun_prop
  · let f1 : ℝ → ENNReal := fun a1 ↦ ‖cexp (-(↑a1 * (↑σ' - 1)))‖ₑ
    let f2 : ℝ → ENNReal := fun a2 ↦ ‖ψ a2‖ₑ
    suffices ∫⁻ (a : ℝ × ℝ), f1 a.1 * f2 a.2 ∂ν < ⊤ by
      simpa [hasFiniteIntegral_iff_enorm, enorm_eq_nnnorm, Function.uncurry]
    refine (lintegral_prod_mul ?_ ?_).trans_lt ?_ <;> try fun_prop
    exact ENNReal.mul_lt_top (second_fourier_integrable_aux1a hσ).2 hsupp.2

lemma second_fourier_integrable_aux2 (hσ : 1 < σ') :
    IntegrableOn (fun (u : ℝ) ↦ cexp ((1 - ↑σ' - ↑t * I) * ↑u)) (Ioi (-Real.log x)) := by
  refine (integrable_norm_iff (Measurable.aestronglyMeasurable <| by fun_prop)).mp ?_
  suffices IntegrableOn (fun a ↦ rexp (-(σ' - 1) * a)) (Ioi (-x.log)) _ by simpa [Complex.norm_exp]
  apply exp_neg_integrableOn_Ioi
  linarith

lemma second_fourier_aux (hx : 0 < x) :
    -(cexp (-((1 - ↑σ' - ↑t * I) * ↑(Real.log x))) / (1 - ↑σ' - ↑t * I)) =
    ↑(x ^ (σ' - 1)) * (↑σ' + ↑t * I - 1)⁻¹ * ↑x ^ (↑t * I) := by
  calc
    _ = cexp (↑(Real.log x) * ((↑σ' - 1) + ↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [← div_neg]; ring_nf
    _ = (x ^ ((↑σ' - 1) + ↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (ne_of_gt hx)), Complex.ofReal_log hx.le]
    _ = (x ^ ((σ' : ℂ) - 1)) * (x ^ (↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [Complex.cpow_add _ _ (ofReal_ne_zero.mpr (ne_of_gt hx))]
    _ = _ := by rw [ofReal_cpow hx.le]; push_cast; ring

lemma second_fourier (hcont : Measurable ψ) (hsupp : Integrable ψ)
    {x σ' : ℝ} (hx : 0 < x) (hσ : 1 < σ') :
    ∫ u in Ici (-log x), Real.exp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)) =
    (x^(σ' - 1) : ℝ) * ∫ t, (1 / (σ' + t * I - 1)) * ψ t * x^(t * I) ∂ volume := by

  conv in ↑(rexp _) * _ => { rw [Real.fourier_real_eq, ← smul_eq_mul, ← integral_smul] }
  rw [MeasureTheory.integral_integral_swap]
  swap
  · exact second_fourier_integrable_aux1 hcont hsupp hσ
  rw [← integral_const_mul]
  congr 1; ext t
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  rw [fun (a b d : ℂ) ↦ show a * (b * (ψ t) * d) = (a * b * d) * ψ t by ring]
  simp_rw [← mul_assoc]
  rw [integral_mul_const]
  congr 1
  push_cast
  simp_rw [← Complex.exp_add]
  have (u : ℝ) :
      -↑u * (↑σ' - 1) + 2 * ↑π * -(↑t * (↑u / (2 * ↑π))) * I = (1 - σ' - t * I) * u := calc
    _ = -↑u * (↑σ' - 1) + (2 * ↑π) / (2 * ↑π) * -(↑t * ↑u) * I := by ring
    _ = -↑u * (↑σ' - 1) + 1 * -(↑t * ↑u) * I := by rw [div_self (by norm_num)]
    _ = _ := by ring
  simp_rw [this]
  let c : ℂ := (1 - ↑σ' - ↑t * I)
  have : c ≠ 0 := by simp [Complex.ext_iff, c, sub_ne_zero.mpr hσ.ne]
  let f' (u : ℝ) := cexp (c * u)
  let f := fun (u : ℝ) ↦ (f' u) / c
  have hderiv : ∀ u ∈ Ici (-Real.log x), HasDerivAt f (f' u) u := by
    intro u _
    rw [show f' u = cexp (c * u) * (c * 1) / c by simp only [f']; field_simp]
    exact (hasDerivAt_id' u).ofReal_comp.const_mul c |>.cexp.div_const c
  have hf : Tendsto f atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    suffices Tendsto (fun (x : ℝ) ↦ ‖cexp (c * ↑x)‖ / ‖c‖) atTop (𝓝 (0 / ‖c‖)) by
      simpa [f, f'] using this
    apply Filter.Tendsto.div_const
    suffices Tendsto (· * (1 - σ')) atTop atBot by simpa [Complex.norm_exp, mul_comm (1 - σ'), c]
    exact Tendsto.atTop_mul_const_of_neg (by linarith) fun ⦃s⦄ h ↦ h
  rw [integral_Ici_eq_integral_Ioi,
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (second_fourier_integrable_aux2 hσ) hf]
  simpa [f, f'] using second_fourier_aux hx



lemma one_add_sq_pos (u : ℝ) : 0 < 1 + u ^ 2 := zero_lt_one.trans_le (by simpa using sq_nonneg u)

lemma decay_bounds_key (f : W21) (u : ℝ) : ‖𝓕 (f : ℝ → ℂ) u‖ ≤ ‖f‖ * (1 + u ^ 2)⁻¹ := by
  have l1 : 0 < 1 + u ^ 2 := one_add_sq_pos _
  have l2 : 1 + u ^ 2 = ‖(1 : ℂ) + u ^ 2‖ := by
    norm_cast ; simp only [Real.norm_eq_abs, abs_eq_self.2 l1.le]
  have l3 : ‖1 / ((4 : ℂ) * ↑π ^ 2)‖ ≤ (4 * π ^ 2)⁻¹ := by simp
  have key := fourierIntegral_self_add_deriv_deriv f u
  simp only [Function.iterate_succ _ 1, Function.iterate_one, Function.comp_apply] at key
  rw [F_sub f.hf (f.hf''.const_mul (1 / (4 * ↑π ^ 2)))] at key
  rw [← div_eq_mul_inv, le_div_iff₀ l1, mul_comm, l2, ← norm_mul, key, sub_eq_add_neg]
  apply norm_add_le _ _ |>.trans
  change _ ≤ W21.norm _
  rw [norm_neg, F_mul, norm_mul, W21.norm]
  gcongr <;> apply VectorFourier.norm_fourierIntegral_le_integral_norm

lemma decay_bounds_cor (ψ : W21) :
    ∃ C : ℝ, ∀ u, ‖𝓕 (ψ : ℝ → ℂ) u‖ ≤ C / (1 + u ^ 2) := by
  simpa only [div_eq_mul_inv] using ⟨_, decay_bounds_key ψ⟩

lemma continuous_FourierIntegral (ψ : W21) : Continuous (𝓕 (ψ : ℝ → ℂ)) :=
  VectorFourier.fourierIntegral_continuous continuous_fourierChar
    (by simp only [innerₗ_apply_apply, RCLike.inner_apply', conj_trivial, continuous_mul])
    ψ.hf

lemma W21.integrable_fourier (ψ : W21) (hc : c ≠ 0) :
    Integrable fun u ↦ 𝓕 (ψ : ℝ → ℂ) (u / c) := by
  have l1 (C) : Integrable (fun u ↦ C / (1 + (u / c) ^ 2)) volume := by
    simpa using! (integrable_inv_one_add_sq.comp_div hc).const_mul C
  have l2 : AEStronglyMeasurable (fun u ↦ 𝓕 (ψ : ℝ → ℂ) (u / c)) volume := by
    apply Continuous.aestronglyMeasurable ; have := continuous_FourierIntegral ψ ; fun_prop
  obtain ⟨C, h⟩ := decay_bounds_cor ψ
  apply @Integrable.mono' ℝ ℂ _ volume _ _ (fun u => C / (1 + (u / c) ^ 2)) (l1 C) l2 ?_
  apply Eventually.of_forall (fun x => h _)





lemma continuous_LSeries_aux (hf : Summable (nterm f σ')) :
    Continuous fun x : ℝ => LSeries f (σ' + x * I) := by

  have l1 i : Continuous fun x : ℝ ↦ term f (σ' + x * I) i := by
    by_cases h : i = 0
    · simpa [h] using continuous_const
    · simpa [h] using! continuous_const.div (continuous_const.cpow (by fun_prop) (by simp [h]))
        (fun x => by simp [h])
  have l2 n (x : ℝ) : ‖term f (σ' + x * I) n‖ = nterm f σ' n := by
    by_cases h : n = 0
    · simp [h, nterm]
    · simp [h, nterm, cpow_add _ _ (Nat.cast_ne_zero.mpr h),
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h)]
  exact continuous_tsum l1 hf (fun n x => le_of_eq (l2 n x))

-- Here compact support is used but perhaps it is not necessary
lemma limiting_fourier_aux (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (ψ : CS 2 ℂ) (hx : 1 ≤ x) (σ' : ℝ)
    (hσ' : 1 < σ') :
    ∑' n, term f σ' n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
    A * (x ^ (1 - σ') : ℝ) * ∫ u in Ici (- log x), rexp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ)
      (u / (2 * π)) = ∫ t : ℝ, G (σ' + t * I) * ψ t * x ^ (t * I) := by
  have hint : Integrable ψ := ψ.h1.continuous.integrable_of_hasCompactSupport ψ.h2
  have l3 : 0 < x := zero_lt_one.trans_le hx
  have l1 (σ') (hσ' : 1 < σ') := first_fourier hf hint l3 hσ'
  have l2 (σ') (hσ' : 1 < σ') := second_fourier ψ.h1.continuous.measurable hint l3 hσ'
  have l8 : Continuous fun t : ℝ ↦ (x : ℂ) ^ (t * I) :=
    continuous_const.cpow (continuous_ofReal.mul continuous_const) (by simp [l3])
  have l6 : Continuous fun t : ℝ ↦ LSeries f (↑σ' + ↑t * I) * ψ t * ↑x ^ (↑t * I) := by
    apply ((continuous_LSeries_aux (hf _ hσ')).mul ψ.h1.continuous).mul l8
  have l4 : Integrable fun t : ℝ ↦ LSeries f (↑σ' + ↑t * I) * ψ t * ↑x ^ (↑t * I) := by
    exact l6.integrable_of_hasCompactSupport ψ.h2.mul_left.mul_right
  have e2 (u : ℝ) : σ' + u * I - 1 ≠ 0 := by
    intro h ; have := congr_arg Complex.re h ; simp at this ; linarith
  have l7 : Continuous fun a ↦ A * ↑(x ^ (1 - σ')) * (↑(x ^ (σ' - 1)) *
      (1 / (σ' + a * I - 1) * ψ a * x ^ (a * I))) := by
    simp only [one_div, ← mul_assoc]
    refine ((continuous_const.mul <| Continuous.inv₀ ?_ e2).mul ψ.h1.continuous).mul l8
    fun_prop
  have l5 : Integrable fun a ↦ A * ↑(x ^ (1 - σ')) * (↑(x ^ (σ' - 1)) *
      (1 / (σ' + a * I - 1) * ψ a * x ^ (a * I))) := by
    apply l7.integrable_of_hasCompactSupport
    exact ψ.h2.mul_left.mul_right.mul_left.mul_left

  simp_rw [l1 σ' hσ', l2 σ' hσ', ← integral_const_mul, ← integral_sub l4 l5]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  have e1 : 1 < ((σ' : ℂ) + (u : ℂ) * I).re := by simp [hσ']
  simp_rw [hG' e1, sub_mul, ← mul_assoc]
  simp only [one_div, sub_right_inj, mul_eq_mul_right_iff, cpow_eq_zero_iff, ofReal_eq_zero, ne_eq,
    mul_eq_zero, I_ne_zero, or_false]
  left ; left
  field_simp [e2]
  norm_cast
  simp [mul_assoc, ← rpow_add l3]

section nabla

variable {α E : Type*} [OfNat α 1] [Add α] {u : α → ℂ}

def cumsum [AddCommMonoid E] (u : ℕ → E) (n : ℕ) : E := ∑ i ∈ Finset.range n, u i

def nabla [Sub E] (u : α → E) (n : α) : E := u (n + 1) - u n

/- `nnabla` is the backward difference `u n - u (n+1)`; kept alongside `nabla`
   for summation-by-parts identities that prefer that orientation. -/
def nnabla [Sub E] (u : α → E) (n : α) : E := u n - u (n + 1)

def shift (u : α → E) (n : α) : E := u (n + 1)

@[simp] lemma cumsum_zero [AddCommMonoid E] {u : ℕ → E} : cumsum u 0 = 0 := by simp [cumsum]

lemma cumsum_succ [AddCommMonoid E] {u : ℕ → E} (n : ℕ) :
    cumsum u (n + 1) = cumsum u n + u n := by
  simp [cumsum, Finset.sum_range_succ]

@[simp] lemma nabla_cumsum [AddCommGroup E] {u : ℕ → E} : nabla (cumsum u) = u := by
  ext n ; simp [nabla, cumsum, Finset.range_add_one]

lemma neg_cumsum [AddCommGroup E] {u : ℕ → E} : -(cumsum u) = cumsum (-u) :=
  funext (fun n => by simp [cumsum])

lemma cumsum_nonneg {u : ℕ → ℝ} (hu : 0 ≤ u) : 0 ≤ cumsum u :=
  fun _ => Finset.sum_nonneg (fun i _ => hu i)

lemma neg_nabla [Ring E] {u : α → E} : -(nabla u) = nnabla u := by ext n ; simp [nabla, nnabla]

@[simp] lemma nabla_mul [Ring E] {u : α → E} {c : E} : nabla (fun n => c * u n) = c • nabla u := by
  ext n ; simp [nabla, mul_sub]

@[simp] lemma nnabla_mul [Ring E] {u : α → E} {c : E} :
    nnabla (fun n => c * u n) = c • nnabla u := by
  ext n ; simp [nnabla, mul_sub]

end nabla

lemma Finset.sum_shift_front {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = u 0 + cumsum (shift u) n := by
  simp_rw [add_comm n, cumsum, sum_range_add, sum_range_one, add_comm 1] ; rfl

lemma Finset.sum_shift_back {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = cumsum u n + u n := by
  simp [cumsum, Finset.range_add_one, add_comm]

lemma summation_by_parts {E : Type*} [Ring E] {a A b : ℕ → E} (ha : a = nabla A) {n : ℕ} :
    cumsum (a * b) (n + 1) = A (n + 1) * b n - A 0 * b 0 -
    cumsum (shift A * fun i => (b (i + 1) - b i)) n := by
  have l1 : ∑ x ∈ Finset.range (n + 1), A (x + 1) * b x = ∑ x ∈ Finset.range n,
      A (x + 1) * b x + A (n + 1) * b n :=
    Finset.sum_shift_back
  have l2 : ∑ x ∈ Finset.range (n + 1), A x * b x = A 0 * b 0 + ∑ x ∈ Finset.range n,
      A (x + 1) * b (x + 1) :=
    Finset.sum_shift_front
  simp only [cumsum, ha, Pi.mul_apply, nabla, sub_mul, Finset.sum_sub_distrib, l1, l2, shift,
    mul_sub]
  abel

lemma summation_by_parts' {E : Type*} [Ring E] {a b : ℕ → E} {n : ℕ} :
    cumsum (a * b) (n + 1) = cumsum a (n + 1) * b n - cumsum (shift (cumsum a) * nabla b) n := by
  simpa using! summation_by_parts (a := a) (b := b) (A := cumsum a) (by simp)

lemma summation_by_parts'' {E : Type*} [Ring E] {a b : ℕ → E} :
    shift (cumsum (a * b)) = shift (cumsum a) * b - cumsum (shift (cumsum a) * nabla b) := by
  ext n ; apply summation_by_parts'

lemma summable_iff_bounded {u : ℕ → ℝ} (hu : 0 ≤ u) :
    Summable u ↔ BoundedAtFilter atTop (cumsum u) := by
  have l1 : (cumsum u =O[atTop] 1) ↔ _ := isBigO_one_nat_atTop_iff
  have l2 n : ‖cumsum u n‖ = cumsum u n := by simpa using cumsum_nonneg hu n
  simp only [BoundedAtFilter, l1, l2]
  constructor <;> intro ⟨C, h1⟩
  · exact ⟨C, fun n => sum_le_hasSum _ (fun i _ => hu i) h1⟩
  · exact summable_of_sum_range_le hu h1

lemma Filter.EventuallyEq.summable {u v : ℕ → ℝ} (h : u =ᶠ[atTop] v) (hu : Summable v) :
    Summable u :=
  summable_of_isBigO_nat hu h.isBigO

lemma summable_congr_ae {u v : ℕ → ℝ} (huv : u =ᶠ[atTop] v) : Summable u ↔ Summable v := by
  constructor <;> intro h <;> simp [huv.summable, huv.symm.summable, h]

lemma BoundedAtFilter.add_const {u : ℕ → ℝ} {c : ℝ} :
    BoundedAtFilter atTop (fun n => u n + c) ↔ BoundedAtFilter atTop u := by
  have : u = fun n => (u n + c) + (-c) := by ext n ; ring
  simp only [BoundedAtFilter]
  constructor <;> intro h
  on_goal 1 => rw [this]
  all_goals { exact h.add (const_boundedAtFilter _ _) }

lemma BoundedAtFilter.comp_add {u : ℕ → ℝ} {N : ℕ} :
    BoundedAtFilter atTop (fun n => u (n + N)) ↔ BoundedAtFilter atTop u := by
  simp only [BoundedAtFilter, isBigO_iff, norm_eq_abs, Pi.one_apply,
    eventually_atTop]
  constructor <;> intro ⟨C, n₀, h⟩ <;> use C
  · refine ⟨n₀ + N, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (m := N) (n := n) (by grind)
    exact h _ <| Nat.add_le_add_iff_right.mp hn
  · exact ⟨n₀, fun n hn => h _ (by grind)⟩

lemma summable_iff_bounded' {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, 0 ≤ u n) :
    Summable u ↔ BoundedAtFilter atTop (cumsum u) := by
  obtain ⟨N, hu⟩ := eventually_atTop.mp hu
  have e2 : cumsum (fun i ↦ u (i + N)) = fun n => cumsum u (n + N) - cumsum u N := by
    ext n ; simp_rw [cumsum, add_comm _ N, Finset.sum_range_add] ; ring
  rw [← summable_nat_add_iff N, summable_iff_bounded (fun n => hu _ <| Nat.le_add_left N n), e2]
  simp_rw [sub_eq_add_neg, BoundedAtFilter.add_const, BoundedAtFilter.comp_add]

lemma bounded_of_shift {u : ℕ → ℝ} (h : BoundedAtFilter atTop (shift u)) :
    BoundedAtFilter atTop u := by
  simp only [BoundedAtFilter, isBigO_iff, eventually_atTop] at h ⊢
  obtain ⟨C, N, hC⟩ := h
  refine ⟨C, N + 1, fun n hn => ?_⟩
  simp only [shift] at hC
  have r1 : n - 1 ≥ N := Nat.le_sub_one_of_lt hn
  have r2 : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  simpa [r2] using hC (n - 1) r1

lemma dirichlet_test' {a b : ℕ → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hAb : BoundedAtFilter atTop (shift (cumsum a) * b)) (hbb : ∀ᶠ n in atTop, b (n + 1) ≤ b n)
    (h : Summable (shift (cumsum a) * nnabla b)) : Summable (a * b) := by
  have l1 : ∀ᶠ n in atTop, 0 ≤ (shift (cumsum a) * nnabla b) n := by
    filter_upwards [hbb] with n hb
    exact mul_nonneg (by simpa [shift] using! Finset.sum_nonneg' ha) (sub_nonneg.mpr hb)
  rw [summable_iff_bounded (mul_nonneg ha hb)]
  rw [summable_iff_bounded' l1] at h
  apply bounded_of_shift
  simpa only [summation_by_parts'', sub_eq_add_neg, neg_cumsum, ← mul_neg, neg_nabla]
    using hAb.add h

lemma exists_antitone_of_eventually {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, u (n + 1) ≤ u n) :
    ∃ v : ℕ → ℝ, range v ⊆ range u ∧ Antitone v ∧ v =ᶠ[atTop] u := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hu
  let v (n : ℕ) := u (if n < N then N else n)
  refine ⟨v, ?_, ?_, ?_⟩
  · exact fun x ⟨n, hn⟩ => ⟨if n < N then N else n, hn⟩
  · refine antitone_nat_of_succ_le (fun n => ?_)
    by_cases h : n < N
    · by_cases h' : n + 1 < N <;> simp [v, h, h']
      have : n + 1 = N := by linarith
      simp [this]
    · have : ¬(n + 1 < N) := by linarith
      simp only [this, ↓reduceIte, h, ge_iff_le, v] ; apply hN ; linarith
  · have : ∀ᶠ n in atTop, ¬(n < N) := by simpa using ⟨N, fun b hb => by linarith⟩
    filter_upwards [this] with n hn ; simp [v, hn]

lemma summable_inv_mul_log_sq : Summable (fun n : ℕ => (n * (Real.log n) ^ 2)⁻¹) := by
  let u (n : ℕ) := (n * (Real.log n) ^ 2)⁻¹
  have l7 : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    tendsto_atTop.mp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) 1
  have l8 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  have l9 : ∀ᶠ n in atTop, u (n + 1) ≤ u n := by
    filter_upwards [l7, l8] with n l2 l8; dsimp [u]; gcongr <;> simp
  obtain ⟨v, l1, l2, l3⟩ := exists_antitone_of_eventually l9
  rw [summable_congr_ae l3.symm]
  have l4 (n : ℕ) : 0 ≤ v n := by obtain ⟨k, hk⟩ := l1 ⟨n, rfl⟩ ; rw [← hk] ; positivity
  apply (summable_condensed_iff_of_nonneg l4 (fun _ _ _ a ↦ l2 a)).mp
  suffices this : ∀ᶠ k : ℕ in atTop, 2 ^ k * v (2 ^ k) = ((k : ℝ) ^ 2)⁻¹ * ((Real.log 2) ^ 2)⁻¹ by
    exact (summable_congr_ae this).mpr <| (Real.summable_nat_pow_inv.mpr one_lt_two).mul_right _
  have l5 : ∀ᶠ k in atTop, v (2 ^ k) = u (2 ^ k) :=
    l3.comp_tendsto <| tendsto_pow_atTop_atTop_of_one_lt Nat.le.refl
  filter_upwards [l5, l8] with k l5 l8
  simp only [l5, mul_inv_rev, Nat.cast_pow, Nat.cast_ofNat, log_pow, u]
  field_simp

lemma tendsto_mul_add_atTop {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun x => a * x + b) atTop atTop :=
  tendsto_atTop_add_const_right _ b (tendsto_id.const_mul_atTop ha)

lemma isLittleO_const_of_tendsto_atTop {α : Type*} [Preorder α] (a : ℝ) {f : α → ℝ}
    (hf : Tendsto f atTop atTop) : (fun _ => a) =o[atTop] f := by
  simp [tendsto_norm_atTop_atTop.comp hf]

lemma isLittleO_mul_add_sq (a b : ℝ) : (fun x => a * x + b) =o[atTop] (fun x => x ^ 2) := by
  apply IsLittleO.add
  · apply IsLittleO.const_mul_left ; simpa using isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) one_lt_two
  · apply isLittleO_const_of_tendsto_atTop _ <| tendsto_pow_atTop (by linarith)

lemma log_mul_add_isBigO_log {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (fun x => Real.log (a * x + b)) =O[atTop] Real.log := by
  apply IsBigO.of_bound (2 : ℕ)
  have l2 : ∀ᶠ x : ℝ in atTop, 0 ≤ log x := tendsto_atTop.mp tendsto_log_atTop 0
  have l3 : ∀ᶠ x : ℝ in atTop, 0 ≤ log (a * x + b) :=
    tendsto_atTop.mp (tendsto_log_atTop.comp (tendsto_mul_add_atTop ha b)) 0
  have l5 : ∀ᶠ x : ℝ in atTop, 1 ≤ a * x + b := tendsto_atTop.mp (tendsto_mul_add_atTop ha b) 1
  have l1 : ∀ᶠ x : ℝ in atTop, a * x + b ≤ x ^ 2 := by
    filter_upwards [(isLittleO_mul_add_sq a b).eventuallyLE, l5] with x r2 l5
    simpa [abs_eq_self.mpr (zero_le_one.trans l5)] using r2
  filter_upwards [l1, l2, l3, l5] with x l1 l2 l3 l5
  simpa [abs_eq_self.mpr l2, abs_eq_self.mpr l3, Real.log_pow] using
    Real.log_le_log (by linarith) l1

lemma isBigO_log_mul_add {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Real.log =O[atTop] (fun x => Real.log (a * x + b)) := by
  convert! (log_mul_add_isBigO_log (b := -b / a) (inv_pos.mpr ha)).comp_tendsto
    (tendsto_mul_add_atTop (b := b) ha) using 1
  ext x
  simp only [Function.comp_apply]
  congr
  field_simp
  simp

lemma log_isbigo_log_div {d : ℝ} (hb : 0 < d) :
    (fun n ↦ Real.log n) =O[atTop] (fun n ↦ Real.log (n / d)) := by
  convert isBigO_log_mul_add (inv_pos.mpr hb) 0 using 1; simp only [add_zero]; field_simp

lemma Asymptotics.IsBigO.add_isLittleO_right {f g : ℝ → ℝ} (h : g =o[atTop] f) :
    f =O[atTop] (f + g) := by
  rw [isLittleO_iff] at h ; specialize h (c := 2⁻¹) (by norm_num)
  rw [isBigO_iff'']
  refine ⟨2⁻¹, by norm_num, ?_⟩
  filter_upwards [h] with x h
  simp only [norm_eq_abs, Pi.add_apply] at h ⊢
  calc _ = |f x| - 2⁻¹ * |f x| := by ring
       _ ≤ |f x| - |g x| := by linarith
       _ ≤ |(|f x| - |g x|)| := le_abs_self _
       _ ≤ _ := by rw [← sub_neg_eq_add, ← abs_neg (g x)] ; exact abs_abs_sub_abs_le (f x) (-g x)

lemma Asymptotics.IsBigO.sq {α : Type*} [Preorder α] {f g : α → ℝ} (h : f =O[atTop] g) :
    (fun n ↦ f n ^ 2) =O[atTop] (fun n => g n ^ 2) := by
  simpa [pow_two] using h.mul h

lemma log_sq_isbigo_mul {a b : ℝ} (hb : 0 < b) :
    (fun x ↦ Real.log x ^ 2) =O[atTop] (fun x ↦ a + Real.log (x / b) ^ 2) := by
  apply (log_isbigo_log_div hb).sq.trans ; simp_rw [add_comm a]
  refine IsBigO.add_isLittleO_right <| isLittleO_const_of_tendsto_atTop _ ?_
  exact (tendsto_pow_atTop two_ne_zero).comp <|
    tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb

theorem log_add_div_isBigO_log (a : ℝ) {b : ℝ} (hb : 0 < b) :
    (fun x ↦ Real.log ((x + a) / b)) =O[atTop] fun x ↦ Real.log x := by
  convert log_mul_add_isBigO_log (inv_pos.mpr hb) (a / b) using 3 ; ring

lemma log_add_one_sub_log_le {x : ℝ} (hx : 0 < x) : nabla Real.log x ≤ x⁻¹ := by
  have l1 : ContinuousOn Real.log (Icc x (x + 1)) := by
    apply continuousOn_log.mono ; intro t ⟨h1, _⟩ ; simp ; linarith
  have l2 t (ht : t ∈ Ioo x (x + 1)) : HasDerivAt Real.log t⁻¹ t :=
    Real.hasDerivAt_log (by linarith [ht.1])
  obtain ⟨t, ⟨ht1, _⟩, htx⟩ := exists_hasDerivAt_eq_slope Real.log (·⁻¹) (by linarith) l1 l2
  simp only [add_sub_cancel_left, div_one] at htx
  rw [nabla, ← htx, inv_le_inv₀ (by linarith) hx]
  exact ht1.le

lemma nabla_log_main : nabla Real.log =O[atTop] fun x ↦ 1 / x := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_gt_atTop 0] with x l1
  have l2 : log x ≤ log (x + 1) := log_le_log l1 (by linarith)
  simpa [nabla, abs_eq_self.mpr l1.le, abs_eq_self.mpr (sub_nonneg.mpr l2)] using
    log_add_one_sub_log_le l1

lemma nabla_log {b : ℝ} (hb : 0 < b) :
    nabla (fun x => Real.log (x / b)) =O[atTop] (fun x => 1 / x) := by
  refine EventuallyEq.trans_isBigO ?_ nabla_log_main
  filter_upwards [eventually_gt_atTop 0] with x l2
  rw [nabla, log_div (by linarith) (by linarith), log_div l2.ne.symm (by linarith), nabla] ; ring

lemma nnabla_mul_log_sq (a : ℝ) {b : ℝ} (hb : 0 < b) :
    nabla (fun x => x * (a + Real.log (x / b) ^ 2)) =O[atTop] (fun x => Real.log x ^ 2) := by

  have l1 : nabla (fun n => n * (a + Real.log (n / b) ^ 2)) = fun n =>
      a + Real.log ((n + 1) / b) ^ 2 +
        (n * (Real.log ((n + 1) / b) ^ 2 - Real.log (n / b) ^ 2)) := by
    ext n ; simp [nabla] ; ring
  have l2 := (isLittleO_const_of_tendsto_atTop a
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_log_atTop)).isBigO
  have l3 := (log_add_div_isBigO_log 1 hb).sq
  have l4 : (fun x => Real.log ((x + 1) / b) + Real.log (x / b)) =O[atTop] Real.log := by
    simpa using (log_add_div_isBigO_log _ hb).add (log_add_div_isBigO_log 0 hb)
  have e2 : (fun x : ℝ => x * (Real.log x * (1 / x))) =ᶠ[atTop] Real.log := by
    filter_upwards [eventually_ge_atTop 1] with x hx using by field_simp
  have l5 : (fun n ↦ n * (Real.log n * (1 / n))) =O[atTop] (fun n ↦ (Real.log n) ^ 2) :=
    e2.trans_isBigO
      (by simpa using! (isLittleO_mul_add_sq 1 0).isBigO.comp_tendsto Real.tendsto_log_atTop)

  simp_rw [l1, _root_.sq_sub_sq]
  exact ((l2.add l3).add (isBigO_refl (·) atTop |>.mul (l4.mul (nabla_log hb)) |>.trans l5))

lemma nnabla_bound_aux1 (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x => x * (a + Real.log (x / b) ^ 2)) atTop atTop :=
  tendsto_id.atTop_mul_atTop₀ <| tendsto_atTop_add_const_left _ _ <|
    (tendsto_pow_atTop two_ne_zero).comp <| tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb

lemma nnabla_bound_aux2 (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x in atTop, 0 < x * (a + Real.log (x / b) ^ 2) :=
  (nnabla_bound_aux1 a hb).eventually (eventually_gt_atTop 0)

lemma Real.log_eventually_gt_atTop (a : ℝ) :
    ∀ᶠ x in atTop, a < Real.log x :=
  Real.tendsto_log_atTop.eventually (eventually_gt_atTop a)

/-- Should this be a gcongr lemma? -/
theorem norm_lt_norm_of_nonneg (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    ‖x‖ ≤ ‖y‖ := by
  simp_rw [Real.norm_eq_abs]
  apply abs_le_abs hxy
  linarith

lemma nnabla_bound_aux {x : ℝ} (hx : 0 < x) :
    nnabla (fun n ↦ 1 / (n * ((2 * π) ^ 2 + Real.log (n / x) ^ 2))) =O[atTop]
    (fun n ↦ 1 / (Real.log n ^ 2 * n ^ 2)) := by

  let d n : ℝ := n * ((2 * π) ^ 2 + Real.log (n / x) ^ 2)
  change (fun x_1 ↦ nnabla (fun n ↦ 1 / d n) x_1) =O[atTop] _

  have l2 : ∀ᶠ n in atTop, 0 < d n := (nnabla_bound_aux2 ((2 * π) ^ 2) hx)
  have l3 : ∀ᶠ n in atTop, 0 < d (n + 1) :=
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id).eventually l2
  have l1 : ∀ᶠ n : ℝ in atTop,
      nnabla (fun n ↦ 1 / d n) n = (d (n + 1) - d n) * (d n)⁻¹ * (d (n + 1))⁻¹ := by
    filter_upwards [l2, l3] with n l2 l3
    rw [nnabla, one_div, one_div, inv_sub_inv l2.ne.symm l3.ne.symm, div_eq_mul_inv, mul_inv,
      mul_assoc]

  have l4 : (fun n => (d n)⁻¹) =O[atTop] (fun n => (n * (Real.log n) ^ 2)⁻¹) := by
    apply IsBigO.inv_rev
    · refine (isBigO_refl _ _).mul <| (log_sq_isbigo_mul hx)
    · filter_upwards [Real.log_eventually_gt_atTop 0, eventually_gt_atTop 0] with x hx hx'
      rw [← not_imp_not]
      intro _
      positivity
  have l5 : (fun n => (d (n + 1))⁻¹) =O[atTop] (fun n => (n * (Real.log n) ^ 2)⁻¹) := by
    refine IsBigO.trans ?_ l4
    rw [isBigO_iff]; use 1
    have e3 : ∀ᶠ n in atTop, d n ≤ d (n + 1) := by
      filter_upwards [eventually_ge_atTop x] with n hn
      have e2 : 1 ≤ n / x := (one_le_div hx).mpr hn
      have : 0 ≤ n := hx.le.trans hn
      simp only [d]
      gcongr <;> simp [Real.log_nonneg, *]
    filter_upwards [l2, l3, e3] with n e1 e2 e3
    simp_rw [one_mul]
    exact norm_lt_norm_of_nonneg _ _ (inv_nonneg.mpr e2.le) (inv_anti₀ e1 e3)

  have l6 : (fun n => d (n + 1) - d n) =O[atTop] (fun n => (Real.log n) ^ 2) := by
    simpa [d, nabla] using! (nnabla_mul_log_sq ((2 * π) ^ 2) hx)

  apply EventuallyEq.trans_isBigO l1

  apply ((l6.mul l4).mul l5).trans_eventuallyEq
  filter_upwards [eventually_ge_atTop 2, Real.log_eventually_gt_atTop 0] with n hn hn'
  field_simp

lemma nnabla_bound (C : ℝ) {x : ℝ} (hx : 0 < x) :
    nnabla (fun n => C / (1 + (Real.log (n / x) / (2 * π)) ^ 2) / n) =O[atTop]
    (fun n => (n ^ 2 * (Real.log n) ^ 2)⁻¹) := by
  field_simp
  simp only [div_eq_mul_inv, mul_inv, nnabla_mul, one_mul]
  apply IsBigO.const_mul_left
  simpa [div_eq_mul_inv, mul_pow, mul_comm] using nnabla_bound_aux hx

def chebyWith (C : ℝ) (f : ℕ → ℂ) : Prop := ∀ n, cumsum (‖f ·‖) n ≤ C * n

def cheby (f : ℕ → ℂ) : Prop := ∃ C, chebyWith C f

lemma cheby.bigO (h : cheby f) : cumsum (‖f ·‖) =O[atTop] ((↑) : ℕ → ℝ) := by
  have l1 : 0 ≤ cumsum (‖f ·‖) := cumsum_nonneg (fun _ => norm_nonneg _)
  obtain ⟨C, hC⟩ := h
  apply isBigO_of_le' (c := C) atTop
  intro n
  rw [Real.norm_eq_abs, abs_eq_self.mpr (l1 n)]
  simpa using hC n

lemma limiting_fourier_lim1_aux (hcheby : cheby f) (hx : 0 < x) (C : ℝ) (hC : 0 ≤ C) :
    Summable fun n ↦ ‖f n‖ / ↑n * (C / (1 + (1 / (2 * π) * Real.log (↑n / x)) ^ 2)) := by

  let a (n : ℕ) := (C / (1 + (Real.log (↑n / x) / (2 * π)) ^ 2) / ↑n)
  replace hcheby := hcheby.bigO

  have l1 : shift (cumsum (‖f ·‖)) =O[atTop] (fun n : ℕ => (↑(n + 1) : ℝ)) :=
    hcheby.comp_tendsto <| tendsto_add_atTop_nat 1
  have l2 : shift (cumsum (‖f ·‖)) =O[atTop] (fun n => (n : ℝ)) :=
    l1.trans
      (by simpa using (isBigO_refl _ _).add <| isBigO_iff.mpr ⟨1, by simpa using ⟨1, by tauto⟩⟩)
  have l5 : BoundedAtFilter atTop (fun n : ℕ => C / (1 + (Real.log (↑n / x) / (2 * π)) ^ 2)) := by
    simp only [BoundedAtFilter]
    field_simp
    apply isBigO_of_le' (c := C) ; intro n
    have : 0 ≤ 2 ^ 2 * π ^ 2 + Real.log (n / x) ^ 2 := by positivity
    simp only [norm_div, norm_mul, norm_eq_abs, abs_eq_self.mpr hC, norm_pow,
      abs_eq_self.mpr pi_nonneg, abs_eq_self.mpr this, Pi.one_apply, one_mem,
      CStarRing.norm_of_mem_unitary, mul_one, ge_iff_le, Nat.abs_ofNat]
    apply div_le_of_le_mul₀ this hC
    rw [mul_add, ← mul_assoc]
    apply le_add_of_le_of_nonneg le_rfl
    positivity
  have l3 : a =O[atTop] (fun n => 1 / (n : ℝ)) := by
    simpa [a] using! IsBigO.mul l5 (isBigO_refl (fun n : ℕ => 1 / (n : ℝ)) _)
  have l4 : nnabla a =O[atTop] (fun n : ℕ => (n ^ 2 * (Real.log n) ^ 2)⁻¹) := by
    convert (nnabla_bound C hx).natCast ; simp [nnabla, a]

  simp_rw [div_mul_eq_mul_div, mul_div_assoc, one_mul]
  apply dirichlet_test'
  · intro n ; exact norm_nonneg _
  · intro n ; positivity
  · apply (l2.mul l3).trans_eventuallyEq
    apply eventually_of_mem (Ici_mem_atTop 1)
    intro x (hx : 1 ≤ x)
    have : x ≠ 0 := Nat.one_le_iff_ne_zero.mp hx
    simp [this]
  · have : ∀ᶠ n : ℕ in atTop, x ≤ n := by simpa using eventually_ge_atTop ⌈x⌉₊
    filter_upwards [this] with n hn
    have e1 : 0 < (n : ℝ) := by linarith
    have e2 : 1 ≤ n / x := (one_le_div hx).mpr hn
    have e3 := Nat.le_succ n
    gcongr
    refine div_nonneg (Real.log_nonneg e2) (by norm_num [pi_nonneg])
  · apply summable_of_isBigO_nat summable_inv_mul_log_sq
    apply (l2.mul l4).trans_eventuallyEq
    apply eventually_of_mem (Ici_mem_atTop 2)
    intro x (hx : 2 ≤ x)
    have : (x : ℝ) ≠ 0 := by simp ; linarith
    have : Real.log x ≠ 0 := by
      have ll : 2 ≤ (x : ℝ) := by simp [hx]
      simp
      grind
    field_simp

theorem limiting_fourier_lim1 (hcheby : cheby f) (ψ : W21) (hx : 0 < x) :
    Tendsto (fun σ' : ℝ ↦
        ∑' n, term f σ' n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (n / x))) (𝓝[>] 1)
      (𝓝 (∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (n / x)))) := by

  obtain ⟨C, hC⟩ := decay_bounds_cor ψ
  have : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  refine tendsto_tsum_of_dominated_convergence
    (limiting_fourier_lim1_aux hcheby hx C this) (fun n => ?_) ?_
  · apply Tendsto.mul_const
    by_cases h : n = 0 <;> simp only [term, h, ↓reduceIte, CharP.cast_eq_zero, div_zero,
      tendsto_const_nhds_iff]
    refine tendsto_const_nhds.div ?_ (by simp [h])
    simpa using ((continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).const_cpow
  · rw [eventually_nhdsWithin_iff]
    apply Eventually.of_forall
    intro σ' (hσ' : 1 < σ') n
    rw [norm_mul, ← nterm_eq_norm_term]
    refine mul_le_mul ?_ (hC _) (norm_nonneg _) (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
    by_cases h : n = 0 <;> simp only [nterm, h, ↓reduceIte, CharP.cast_eq_zero, div_zero, le_refl]
    have : 1 ≤ (n : ℝ) := by simpa using! Nat.pos_iff_ne_zero.mpr h
    refine div_le_div₀ (norm_nonneg _) le_rfl (by simpa [Nat.pos_iff_ne_zero]) ?_
    simpa using Real.rpow_le_rpow_of_exponent_le this hσ'.le

theorem limiting_fourier_lim2_aux (x : ℝ) (C : ℝ) :
    Integrable (fun t ↦ max |x| 1 * (C / (1 + (t / (2 * π)) ^ 2)))
      (Measure.restrict volume (Ici (-Real.log x))) := by
  simp_rw [div_eq_mul_inv C]
  exact (((integrable_inv_one_add_sq.comp_div
    (by simp [pi_ne_zero])).const_mul _).const_mul _).restrict

theorem limiting_fourier_lim2 (A : ℝ) (ψ : W21) (hx : 1 ≤ x) :
    Tendsto (fun σ' ↦ A * ↑(x ^ (1 - σ')) *
        ∫ u in Ici (-Real.log x), rexp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)))
      (𝓝[>] 1) (𝓝 (A * ∫ u in Ici (-Real.log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)))) := by

  obtain ⟨C, hC⟩ := decay_bounds_cor ψ
  apply Tendsto.mul
  · suffices h : Tendsto (fun σ' : ℝ ↦ ofReal (x ^ (1 - σ'))) (𝓝[>] 1) (𝓝 1) by
      simpa using h.const_mul ↑A
    suffices h : Tendsto (fun σ' : ℝ ↦ x ^ (1 - σ')) (𝓝[>] 1) (𝓝 1) from
      (continuous_ofReal.tendsto 1).comp h
    have : Tendsto (fun σ' : ℝ ↦ σ') (𝓝 1) (𝓝 1) := fun _ a ↦ a
    have : Tendsto (fun σ' : ℝ ↦ 1 - σ') (𝓝[>] 1) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by simpa using this.const_sub 1)
    simpa using tendsto_const_nhds.rpow this (Or.inl (zero_lt_one.trans_le hx).ne.symm)
  · refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      (limiting_fourier_lim2_aux x C) ?_
    · apply Eventually.of_forall ; intro σ'
      apply Continuous.aestronglyMeasurable
      have := continuous_FourierIntegral ψ
      continuity
    · apply eventually_of_mem (U := Ioo 1 2)
      · apply Ioo_mem_nhdsGT_of_mem ; simp
      · intro σ' ⟨h1, h2⟩
        rw [ae_restrict_iff' measurableSet_Ici]
        apply Eventually.of_forall
        intro t (ht : - Real.log x ≤ t)
        rw [norm_mul]
        have hdom_nonneg : 0 ≤ max |x| 1 := by
          exact (abs_nonneg x).trans (le_max_left _ _)
        refine mul_le_mul ?_ (hC _) (norm_nonneg _) hdom_nonneg
        simp only [neg_mul, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_sub, ofReal_one, norm_exp,
          neg_re, mul_re, ofReal_re, sub_re, one_re, ofReal_im, sub_im, one_im, sub_self, mul_zero,
          sub_zero]
        have : -Real.log x * (σ' - 1) ≤ t * (σ' - 1) := mul_le_mul_of_nonneg_right ht (by linarith)
        have : -(t * (σ' - 1)) ≤ Real.log x * (σ' - 1) := by simpa using neg_le_neg this
        have := Real.exp_monotone this
        apply this.trans
        have l1 : σ' - 1 ≤ 1 := by linarith
        have : 0 ≤ Real.log x := Real.log_nonneg hx
        have := mul_le_mul_of_nonneg_left l1 this
        refine (Real.exp_monotone this).trans ?_
        have hxabs : |x| = x := abs_of_nonneg (zero_le_one.trans hx)
        calc
          Real.exp (Real.log x * 1) = |x| := by
            simpa [mul_one, hxabs] using (Real.exp_log (zero_lt_one.trans_le hx))
          _ ≤ max |x| 1 := le_max_left _ _
    · apply Eventually.of_forall
      intro x
      suffices h : Tendsto (fun n ↦ ((rexp (-x * (n - 1))) : ℂ)) (𝓝[>] 1) (𝓝 1) by
        simpa using h.mul_const _
      apply Tendsto.mono_left ?_ nhdsWithin_le_nhds
      suffices h : Continuous (fun n ↦ ((rexp (-x * (n - 1))) : ℂ)) by simpa using h.tendsto 1
      continuity

theorem limiting_fourier_lim3 (hG : ContinuousOn G {s | 1 ≤ s.re}) (ψ : CS 2 ℂ) (hx : 1 ≤ x) :
    Tendsto (fun σ' : ℝ ↦ ∫ t : ℝ, G (σ' + t * I) * ψ t * x ^ (t * I)) (𝓝[>] 1)
      (𝓝 (∫ t : ℝ, G (1 + t * I) * ψ t * x ^ (t * I))) := by

  by_cases hh : tsupport ψ = ∅
  · simp [tsupport_eq_empty_iff.mp hh]
  obtain ⟨a₀, ha₀⟩ := Set.nonempty_iff_ne_empty.mpr hh

  let S : Set ℂ := reProdIm (Icc 1 2) (tsupport ψ)
  have l1 : IsCompact S := by
    refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩
    · exact isClosed_Icc.reProdIm (isClosed_tsupport ψ)
    · exact (Metric.isBounded_Icc 1 2).reProdIm ψ.h2.isBounded
  have l2 : S ⊆ {s : ℂ | 1 ≤ s.re} := fun z hz => (mem_reProdIm.mp hz).1.1
  have l3 : ContinuousOn (‖G ·‖) S := (hG.mono l2).norm
  have l4 : S.Nonempty := ⟨1 + a₀ * I, by simp [S, mem_reProdIm, ha₀]⟩
  obtain ⟨z, -, hmax⟩ := l1.exists_isMaxOn l4 l3
  let MG := ‖G z‖
  let bound (a : ℝ) : ℝ := MG * ‖ψ a‖

  apply tendsto_integral_filter_of_dominated_convergence (bound := bound)
  · apply eventually_of_mem (U := Icc 1 2) (Icc_mem_nhdsGT_of_mem (by simp)) ; intro u hu
    apply Continuous.aestronglyMeasurable
    apply Continuous.mul
    · exact (hG.comp_continuous (by fun_prop) (by simp [hu.1])).mul ψ.h1.continuous
    · apply Continuous.const_cpow (by fun_prop) ; simp ; linarith
  · apply eventually_of_mem (U := Icc 1 2) (Icc_mem_nhdsGT_of_mem (by simp))
    intro u hu
    apply Eventually.of_forall ; intro v
    by_cases h : v ∈ tsupport ψ
    · have r1 : u + v * I ∈ S := by simp [S, mem_reProdIm, hu.1, hu.2, h]
      have r2 := isMaxOn_iff.mp hmax _ r1
      have r4 : (x : ℂ) ≠ 0 := by simp ; linarith
      have r5 : arg x = 0 := by simp [arg_eq_zero_iff] ; linarith
      have r3 : ‖(x : ℂ) ^ (v * I)‖ = 1 := by simp [norm_cpow_of_ne_zero r4, r5]
      simp_rw [norm_mul, r3, mul_one]
      exact mul_le_mul_of_nonneg_right r2 (norm_nonneg _)
    · have : v ∉ Function.support ψ := fun a ↦ h (subset_tsupport ψ a)
      simp at this ; simp [this, bound]

  · suffices h : Continuous bound by exact h.integrable_of_hasCompactSupport ψ.h2.norm.mul_left
    have := ψ.h1.continuous ; fun_prop
  · apply Eventually.of_forall ; intro t
    apply Tendsto.mul_const
    apply Tendsto.mul_const
    refine (hG (1 + t * I) (by simp)).tendsto.comp <| tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_ofReal.tendsto _).add tendsto_const_nhds).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall (fun x (hx : 1 < x) => by simp [hx.le])

lemma limiting_fourier (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (ψ : CS 2 ℂ) (hx : 1 ≤ x) :
    ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)) =
      ∫ (t : ℝ), (G (1 + t * I)) * (ψ t) * x ^ (t * I) := by

  have l1 := limiting_fourier_lim1 hcheby ψ (by linarith)
  have l2 := limiting_fourier_lim2 A ψ hx
  have l3 := limiting_fourier_lim3 hG ψ hx
  apply tendsto_nhds_unique_of_eventuallyEq (l1.sub l2) l3
  simpa [eventuallyEq_nhdsWithin_iff] using! Eventually.of_forall (limiting_fourier_aux hG' hf ψ hx)




lemma limiting_cor_aux {f : ℝ → ℂ} : Tendsto (fun x : ℝ ↦ ∫ t, f t * x ^ (t * I)) atTop (𝓝 0) := by

  have l1 : ∀ᶠ x : ℝ in atTop, ∀ t : ℝ, x ^ (t * I) = exp (log x * t * I) := by
    filter_upwards [eventually_ne_atTop 0, eventually_ge_atTop 0] with x hx hx' t
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx), ofReal_log hx'] ; ring_nf

  have l2 : ∀ᶠ x : ℝ in atTop, ∫ t, f t * x ^ (t * I) = ∫ t, f t * exp (log x * t * I) := by
    filter_upwards [l1] with x hx
    refine integral_congr_ae (Eventually.of_forall (fun x => by simp [hx]))

  simp_rw [tendsto_congr' l2]
  convert_to Tendsto (fun x => 𝓕 f (-Real.log x / (2 * π))) atTop (𝓝 0)
  · ext x
    rw [Real.fourier_real_eq_integral_exp_smul]
    congr 1; ext t
    rw [smul_eq_mul, mul_comm (f t)]
    congr 2
    push_cast
    field_simp
  refine (Real.zero_at_infty_fourier f).comp <| Tendsto.mono_right ?_ _root_.atBot_le_cocompact
  exact (tendsto_neg_atBot_iff.mpr tendsto_log_atTop).atBot_mul_const (inv_pos.mpr two_pi_pos)

lemma limiting_cor (ψ : CS 2 ℂ) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) := by

  apply limiting_cor_aux.congr'
  filter_upwards [eventually_ge_atTop 1] with x hx using
    limiting_fourier hcheby hG hG' hf ψ hx |>.symm





lemma smooth_urysohn (a b c d : ℝ) (h1 : a < b) (h3 : c < d) : ∃ Ψ : ℝ → ℝ,
    (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
      Set.indicator (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ Set.indicator (Set.Ioo a d) 1 := by

  obtain ⟨ψ, l1, l2, l3, l4, -⟩ := smooth_urysohn_support_Ioo h1 h3
  refine ⟨ψ, l1, l2, l3, l4⟩



noncomputable def exists_trunc : trunc := by
  choose ψ h1 h2 h3 h4 using smooth_urysohn (-2) (-1) (1) (2) (by linarith) (by linarith)
  exact ⟨⟨ψ, h1.of_le (by norm_cast), h2⟩, h3, h4⟩

noncomputable def pp (a x : ℝ) : ℝ := a ^ 2 * (x + 1) ^ 2 + (1 - a) * (1 + a)

lemma pp_pos {a : ℝ} (ha : a ∈ Ioo (-1) 1) (x : ℝ) : 0 < pp a x := by
  simp only [pp]
  have : 0 < 1 - a := by linarith [ha.2]
  have : 0 < 1 + a := by linarith [ha.1]
  positivity

noncomputable def hh (a t : ℝ) : ℝ := (t * (1 + (a * log t) ^ 2))⁻¹

noncomputable def hh' (a t : ℝ) : ℝ := - pp a (log t) * hh a t ^ 2

lemma hh_nonneg (a : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ hh a t := by dsimp only [hh] ; positivity

lemma hh_deriv (a : ℝ) {t : ℝ} (ht : t ≠ 0) : HasDerivAt (hh a) (hh' a t) t := by
  have e1 : t * (1 + (a * log t) ^ 2) ≠ 0 := mul_ne_zero ht (_root_.ne_of_lt (by positivity)).symm
  have l5 : HasDerivAt (fun t : ℝ => log t) t⁻¹ t := Real.hasDerivAt_log ht
  have l4 : HasDerivAt (fun t : ℝ => a * log t) (a * t⁻¹) t := l5.const_mul _
  have l3 : HasDerivAt (fun t : ℝ => (a * log t) ^ 2) (2 * a ^ 2 * t⁻¹ * log t) t := by
    convert! l4.pow 2 using 1 ; ring
  have l2 : HasDerivAt (fun t : ℝ => 1 + (a * log t) ^ 2) (2 * a ^ 2 * t⁻¹ * log t) t :=
    l3.const_add _
  have l1 : HasDerivAt (fun t : ℝ => t * (1 + (a * log t) ^ 2))
      (1 + 2 * a ^ 2 * log t + a ^ 2 * log t ^ 2) t := by
    convert! (hasDerivAt_id' t).mul l2 using 1; field_simp; ring
  convert! l1.inv e1 using 1; simp only [hh', pp, hh]; field_simp; ring

lemma hh_continuous (a : ℝ) : ContinuousOn (hh a) (Ioi 0) :=
  fun t (ht : 0 < t) => (hh_deriv a ht.ne.symm).continuousAt.continuousWithinAt

lemma hh'_nonpos {a x : ℝ} (ha : a ∈ Ioo (-1) 1) : hh' a x ≤ 0 := by
  have := pp_pos ha (log x)
  simp only [hh', neg_mul, Left.neg_nonpos_iff, ge_iff_le]
  positivity

lemma hh_antitone {a : ℝ} (ha : a ∈ Ioo (-1) 1) : AntitoneOn (hh a) (Ioi 0) := by
  have l1 x (hx : x ∈ interior (Ioi 0)) :
      HasDerivWithinAt (hh a) (hh' a x) (interior (Ioi 0)) x := by
    have : x ≠ 0 := by contrapose! hx ; simp [hx]
    exact (hh_deriv a this).hasDerivWithinAt
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _) (hh_continuous _) l1
    (fun x _ => hh'_nonpos ha)

noncomputable def gg (x i : ℝ) : ℝ := 1 / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹

lemma gg_of_hh {x : ℝ} (hx : x ≠ 0) (i : ℝ) : gg x i = x⁻¹ * hh (1 / (2 * π)) (i / x) := by
  simp only [gg, hh]
  field_simp

lemma gg_le_one (i : ℕ) : gg x i ≤ 1 := by
  by_cases hi : i = 0 <;> simp only [gg, hi, CharP.cast_eq_zero, div_zero, one_div, mul_inv_rev,
    zero_div, Real.log_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, inv_one, mul_one, zero_le_one]
  have l1 : 1 ≤ (i : ℝ) := by simp ; omega
  have l2 : 1 ≤ 1 + (π⁻¹ * 2⁻¹ * Real.log (↑i / x)) ^ 2 := by
    simp only [le_add_iff_nonneg_right] ; positivity
  rw [← mul_inv] ; apply inv_le_one_of_one_le₀ ; simpa using mul_le_mul l1 l2 zero_le_one (by simp)

lemma one_div_two_pi_mem_Ioo : 1 / (2 * π) ∈ Ioo (-1) 1 := by
  constructor
  · trans 0
    · linarith
    · positivity
  · rw [div_lt_iff₀ (by positivity)]
    convert_to! 1 * 1 < 2 * π
    · simp
    · simp
    apply mul_lt_mul one_lt_two ?_ zero_lt_one zero_le_two
    trans 2
    · exact one_le_two
    · exact two_le_pi

lemma cancel_aux {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i * g i ≤ g (n - 1) * (C * n) + (C * (↑(n - 1 - 1) + 1) * g 0
      - C * (↑(n - 1 - 1) + 1) * g (n - 1) -
    ((n - 1 - 1) • (C * g 0) - ∑ x ∈ Finset.range (n - 1 - 1), C * g (x + 1))) := by

  have l1 (n : ℕ) :
      (g n - g (n + 1)) * ∑ i ∈ Finset.range (n + 1), f i ≤ (g n - g (n + 1)) * (C * (n + 1)) := by
    apply mul_le_mul le_rfl (by simpa using! hf' (n + 1)) (Finset.sum_nonneg' hf) ?_
    simp only [sub_nonneg] ; apply hg' ; simp
  have l2 (x : ℕ) : C * (↑(x + 1) + 1) - C * (↑x + 1) = C := by simp ; ring
  have l3 (n : ℕ) : 0 ≤ cumsum f n := Finset.sum_nonneg' hf

  convert_to ∑ i ∈ Finset.range n, (g i) • (f i) ≤ _
  · simp [mul_comm]
  rw [Finset.sum_range_by_parts, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp_rw [← neg_smul, neg_sub, smul_eq_mul]
  apply _root_.add_le_add
  · exact mul_le_mul le_rfl (hf' n) (l3 n) (hg _)
  · apply Finset.sum_le_sum (fun n _ => l1 n) |>.trans
    convert_to! ∑ i ∈ Finset.range (n - 1), (C * (↑i + 1)) • (g i - g (i + 1)) ≤ _
    · congr ; ext i ; simp ; ring
    rw [Finset.sum_range_by_parts]
    simp_rw [Finset.sum_range_sub', l2, smul_sub, smul_eq_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range]
    apply le_of_eq ; ring_nf

lemma sum_range_succ (a : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, a (i + 1) = (∑ i ∈ Finset.range (n + 1), a i) - a 0 := by
  have := Finset.sum_range_sub a n
  rw [Finset.sum_sub_distrib, sub_eq_iff_eq_add] at this
  rw [Finset.sum_range_succ, this] ; ring

lemma cancel_aux' {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i * g i ≤
        C * n * g (n - 1)
      + C * cumsum g (n - 1 - 1 + 1)
      - C * (↑(n - 1 - 1) + 1) * g (n - 1)
      := by
  have := cancel_aux hf hg hf' hg' n
  simp only [nsmul_eq_mul, ← Finset.mul_sum, sum_range_succ] at this
  convert this using 1 ; unfold cumsum ; ring

lemma cancel_main' {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hf0 : f 0 = 0) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    cumsum (f * g) n ≤ C * cumsum g n := by
  match n with
  | 0 => simp [cumsum]
  | 1 => specialize hg 0 ; specialize hf' 1 ; simp only [cumsum, Finset.range_one,
    Finset.sum_singleton, hf0, Nat.cast_one, mul_one, Pi.zero_apply, Pi.mul_apply, zero_mul,
    ge_iff_le] at hf' hg ⊢ ; positivity
  | n + 2 => convert! cancel_aux' hf hg hf' hg' (n + 2) using 1 ; simp [cumsum_succ] ; ring

theorem sum_le_integral {x₀ : ℝ} {f : ℝ → ℝ} {n : ℕ} (hf : AntitoneOn f (Ioc x₀ (x₀ + n)))
    (hfi : IntegrableOn f (Icc x₀ (x₀ + n))) :
    (∑ i ∈ Finset.range n, f (x₀ + ↑(i + 1))) ≤ ∫ x in x₀..x₀ + n, f x := by

  cases n with simp only [Nat.cast_add, Nat.cast_one, CharP.cast_eq_zero, add_zero,
      lt_self_iff_false, not_false_eq_true,
    Ioc_eq_empty, Finset.range_zero, Nat.cast_add, Nat.cast_one, Finset.sum_empty,
    intervalIntegral.integral_same, le_refl] at hf ⊢
  | succ n =>
  have : Finset.range (n + 1) = {0} ∪ Finset.Ico 1 (n + 1) := by
    ext i ; by_cases hi : i = 0 <;> simp [hi] ; omega
  simp only [this, Finset.singleton_union, Finset.mem_Ico, nonpos_iff_eq_zero, one_ne_zero,
    lt_add_iff_pos_left, add_pos_iff, zero_lt_one, or_true, and_true, not_false_eq_true,
    Finset.sum_insert, CharP.cast_eq_zero, zero_add, ge_iff_le]

  have l4 : IntervalIntegrable f volume x₀ (x₀ + 1) := by
    apply IntegrableOn.intervalIntegrable
    simp only [le_add_iff_nonneg_right, zero_le_one, uIcc_of_le]
    apply hfi.mono_set
    apply Icc_subset_Icc le_rfl
    simp
  have l5 x (hx : x ∈ Ioc x₀ (x₀ + 1)) : (fun x ↦ f (x₀ + 1)) x ≤ f x := by
    rcases hx with ⟨hx1, hx2⟩
    refine hf ⟨hx1, by linarith⟩ ⟨by linarith, by linarith⟩ hx2
  have l6 : ∫ x in x₀..x₀ + 1, f (x₀ + 1) = f (x₀ + 1) := by simp

  have l1 : f (x₀ + 1) ≤ ∫ x in x₀..x₀ + 1, f x := by
    rw [← l6] ; apply intervalIntegral.integral_mono_ae_restrict (by linarith) (by simp) l4
    apply eventually_of_mem _ l5
    have : (Ioc x₀ (x₀ + 1))ᶜ ∩ Icc x₀ (x₀ + 1) = {x₀} := by simp [← sdiff_eq_compl_inter]
    rw [mem_ae_iff, Measure.restrict_apply measurableSet_Ioc.compl, this]
    simp

  have l2 : AntitoneOn (fun x ↦ f (x₀ + x)) (Icc 1 ↑(n + 1)) := by
    intro u ⟨hu1, _⟩ v ⟨_, hv2⟩ huv ; push_cast at hv2
    refine hf ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ <;> linarith

  have l3 := @AntitoneOn.sum_le_integral_Ico 1 (n + 1) (fun x => f (x₀ + x)) (by simp)
    (by simpa using l2)

  simp only [Nat.cast_add, Nat.cast_one, intervalIntegral.integral_comp_add_left] at l3
  convert! _root_.add_le_add l1 l3

  have := @intervalIntegral.integral_comp_mul_add ℝ _ _ 1 (n + 1) 1 f one_ne_zero x₀
  rw [intervalIntegral.integral_add_adjacent_intervals]
  · exact l4
  · apply IntegrableOn.intervalIntegrable
    simp only [add_le_add_iff_left, le_add_iff_nonneg_left, Nat.cast_nonneg, uIcc_of_le]
    apply hfi.mono_set
    apply Icc_subset_Icc
    · linarith
    · simp

lemma hh_integrable_aux (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (IntegrableOn (fun t ↦ a * hh b (t / c)) (Ici 0)) ∧
    (∫ (t : ℝ) in Ioi 0, a * hh b (t / c) = a * c / b * π) := by

  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  simp only [hh]

  let g (x : ℝ) := (a * c / b) * Real.arctan (b * log (x / c))
  let g₀ (x : ℝ) := if x = 0 then ((a * c / b) * (- (π / 2))) else g x
  let g' (x : ℝ) := a * (x / c * (1 + (b * Real.log (x / c)) ^ 2))⁻¹

  have l3 (x) (hx : 0 < x) : HasDerivAt Real.log x⁻¹ x := by apply Real.hasDerivAt_log (by linarith)
  have l4 (x) : HasDerivAt (fun t => t / c) (1 / c) x := (hasDerivAt_id x).div_const c
  have l2 (x) (hx : 0 < x) : HasDerivAt (fun t => log (t / c)) x⁻¹ x := by
    have := @HasDerivAt.comp _ _ _ _ _ _ (fun t => t / c) _ _ _  (l3 (x / c) (by positivity)) (l4 x)
    convert! this using 1 ; field_simp
  have l5 (x) (hx : 0 < x) := (l2 x hx).const_mul b
  have l1 (x) (hx : 0 < x) := (l5 x hx).arctan
  have l6 (x) (hx : 0 < x) : HasDerivAt g (g' x) x := by
    convert! (l1 x hx).const_mul (a * c / b) using 1
    simp only [g']
    field_simp
  have key (x) (hx : 0 < x) : HasDerivAt g₀ (g' x) x := by
    apply (l6 x hx).congr_of_eventuallyEq
    apply eventually_of_mem <| Ioi_mem_nhds hx
    intro y (hy : 0 < y)
    simp [g₀, hy.ne.symm]

  have k1 : Tendsto g₀ atTop (𝓝 ((a * c / b) * (π / 2))) := by
    have : g =ᶠ[atTop] g₀ := by
      apply eventually_of_mem (Ioi_mem_atTop 0)
      intro y (hy : 0 < y)
      simp [g₀, hy.ne.symm]
    apply Tendsto.congr' this
    apply Tendsto.const_mul
    apply (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    apply Tendsto.const_mul_atTop hb
    apply tendsto_log_atTop.comp
    apply Tendsto.atTop_div_const hc
    apply tendsto_id

  have k2 : Tendsto g₀ (𝓝[>] 0) (𝓝 (g₀ 0)) := by
    have : g =ᶠ[𝓝[>] 0] g₀ := by
      apply eventually_of_mem self_mem_nhdsWithin
      intro x (hx : 0 < x) ; simp [g₀, hx.ne.symm]
    simp only [g₀]
    apply Tendsto.congr' this
    apply Tendsto.const_mul
    apply (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
    apply Tendsto.const_mul_atBot hb
    apply tendsto_log_nhdsGT_zero.comp
    rw [Metric.tendsto_nhdsWithin_nhdsWithin]
    intro ε hε
    refine ⟨c * ε, by positivity, fun x hx1 hx2 => ⟨?_, ?_⟩⟩
    · simp only [mem_Ioi] at hx1 ⊢ ; positivity
    · simp only [dist_zero_right, norm_eq_abs, norm_div, abs_eq_self.mpr hc.le] at hx2 ⊢
      rwa [div_lt_iff₀ hc, mul_comm]

  have k3 : ContinuousWithinAt g₀ (Ici 0) 0 := by
    rw [Metric.continuousWithinAt_iff]
    rw [Metric.tendsto_nhdsWithin_nhds] at k2
    peel k2 with ε hε δ hδ x h
    intro (hx : 0 ≤ x)
    have := le_iff_lt_or_eq.mp hx
    cases this with
    | inl hx => exact h hx
    | inr hx => simp [g₀, hx.symm, hε]

  have k4 : ∀ x ∈ Ioi 0, 0 ≤ g' x := by
    intro x (hx : 0 < x) ; simp only [mul_inv_rev, inv_div, g'] ; positivity

  constructor
  · convert_to IntegrableOn g' _
    exact integrableOn_Ioi_deriv_of_nonneg k3 key k4 k1
  · have := integral_Ioi_of_hasDerivAt_of_nonneg k3 key k4 k1
    simp only [mul_inv_rev, inv_div, mul_neg, ↓reduceIte, sub_neg_eq_add, g', g₀] at this ⊢
    convert this using 1 ; field_simp ; ring

lemma hh_integrable (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IntegrableOn (fun t ↦ a * hh b (t / c)) (Ici 0) :=
  hh_integrable_aux ha hb hc |>.1

lemma hh_integral (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∫ (t : ℝ) in Ioi 0, a * hh b (t / c) = a * c / b * π :=
  hh_integrable_aux ha hb hc |>.2

lemma hh_integral' : ∫ t in Ioi 0, hh (1 / (2 * π)) t = 2 * π ^ 2 := by
  have := hh_integral (a := 1) (b := 1 / (2 * π)) (c := 1)
    (by positivity) (by positivity) (by positivity)
  convert this using 1 <;> simp ; ring

lemma bound_sum_log {C : ℝ} (hf0 : f 0 = 0) (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤
      C * (1 + ∫ t in Ioi 0, hh (1 / (2 * π)) t) := by

  let ggg (i : ℕ) : ℝ := if i = 0 then 1 else gg x i

  have l0 : x ≠ 0 := by linarith
  have l1 i : 0 ≤ ggg i := by by_cases hi : i = 0 <;> simp only [gg, one_div, mul_inv_rev, hi,
    ↓reduceIte, zero_le_one, ggg] ; positivity
  have l2 : Antitone ggg := by
    intro i j hij ; by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp only [hj, ↓reduceIte, hi,
      le_refl, ggg]
    · exact gg_le_one _
    · omega
    · simp only [gg_of_hh l0]
      gcongr
      apply hh_antitone one_div_two_pi_mem_Ioo
      · simp only [mem_Ioi] ; positivity
      · simp only [mem_Ioi] ; positivity
      · gcongr
  have l3 : 0 ≤ C := by simpa [cumsum, hf0] using hf 1

  have l4 : 0 ≤ ∫ (t : ℝ) in Ioi 0, hh (π⁻¹ * 2⁻¹) t :=
    setIntegral_nonneg measurableSet_Ioi (fun x hx => hh_nonneg _ (LT.lt.le hx))

  have l5 {n : ℕ} : AntitoneOn (fun t ↦ x⁻¹ * hh (1 / (2 * π)) (t / x)) (Ioc 0 n) := by
    intro u ⟨hu1, _⟩ v ⟨hv1, _⟩ huv
    simp only
    apply mul_le_mul le_rfl ?_ (hh_nonneg _ (by positivity)) (by positivity)
    apply hh_antitone one_div_two_pi_mem_Ioo (by simp only [mem_Ioi] ; positivity)
      (by simp only [mem_Ioi] ; positivity)
    apply (div_le_div_iff_of_pos_right (by positivity)).mpr huv

  have l6 {n : ℕ} : IntegrableOn (fun t ↦ x⁻¹ * hh (π⁻¹ * 2⁻¹) (t / x)) (Icc 0 n) volume := by
    apply IntegrableOn.mono_set
      (hh_integrable (by positivity) (by positivity) (by positivity)) Icc_subset_Ici_self

  apply Real.tsum_le_of_sum_range_le (fun n => by positivity) ; intro n
  convert_to! ∑ i ∈ Finset.range n, ‖f i‖ * ggg i ≤ _
  · congr ; ext i
    by_cases hi : i = 0
    · simp [hi, hf0]
    · simp only [gg, hi, ↓reduceIte, ggg]
      field_simp

  apply cancel_main' (fun _ => norm_nonneg _) (by simp [hf0]) l1 hf l2 n |>.trans
  gcongr ; simp only [cumsum, gg_of_hh l0, one_div, mul_inv_rev, ggg]

  by_cases hn : n = 0
  · simp only [hn, Finset.range_zero, Finset.sum_empty] ; positivity
  replace hn : 0 < n := by omega
  have : Finset.range n = {0} ∪ Finset.Ico 1 n := by
    ext i ; simp ; by_cases hi : i = 0 <;> simp [hi, hn] ; omega
  simp only [this, Finset.singleton_union, Finset.mem_Ico, nonpos_iff_eq_zero, one_ne_zero,
    false_and, not_false_eq_true, Finset.sum_insert, ↓reduceIte, add_le_add_iff_left, ge_iff_le]
  convert_to! ∑ x_1 ∈ Finset.Ico 1 n, x⁻¹ * hh (π⁻¹ * 2⁻¹) (↑x_1 / x) ≤ _
  · apply Finset.sum_congr rfl (fun i hi => ?_)
    simp at hi
    have : i ≠ 0 := by omega
    simp [this]
  simp_rw [Finset.sum_Ico_eq_sum_range, add_comm 1]
  have := @sum_le_integral 0 (fun t => x⁻¹ * hh (π⁻¹ * 2⁻¹) (t / x)) (n - 1)
    (by simpa using l5) (by simpa using l6)
  simp only [zero_add] at this
  apply this.trans
  rw [@intervalIntegral.integral_comp_div ℝ _ _ 0 ↑(n - 1) x (fun t => x⁻¹ * hh (π⁻¹ * 2⁻¹) (t)) l0]
  simp only [zero_div, intervalIntegral.integral_const_mul, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ l0, one_mul]
  have : (0 : ℝ) ≤ ↑(n - 1) / x := by positivity
  rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  simp only [this, ↓reduceIte, uIoc_of_le, smul_eq_mul, one_mul, ge_iff_le]
  apply integral_mono_measure
  · apply Measure.restrict_mono Ioc_subset_Ioi_self le_rfl
  · apply eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi)
    intro x (hx : 0 < x)
    apply hh_nonneg _ hx.le
  · have := (@hh_integrable 1 (1 / (2 * π)) 1 (by positivity) (by positivity) (by positivity))
    simpa using! this.mono_set Ioi_subset_Ici_self

lemma bound_sum_log0 {C : ℝ} (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤
      C * (1 + ∫ t in Ioi 0, hh (1 / (2 * π)) t) := by

  let f0 i := if i = 0 then 0 else f i
  have l1 : chebyWith C f0 := by
    intro n ; refine Finset.sum_le_sum (fun i _ => ?_) |>.trans (hf n)
    by_cases hi : i = 0 <;> simp [hi, f0]
  have l2 i : ‖f i‖ / i = ‖f0 i‖ / i := by by_cases hi : i = 0 <;> simp [hi, f0]
  simp_rw [l2] ; apply bound_sum_log rfl l1 hx

lemma bound_sum_log' {C : ℝ} (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤ C * (1 + 2 * π ^ 2) := by
  simpa only [hh_integral'] using bound_sum_log0 hf hx

variable (f x) in
lemma summable_fourier_aux (ψ : W21) (i : ℕ) :
    ‖f i / i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (i / x))‖ ≤
      W21.norm ψ * (‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹) := by
  convert! mul_le_mul_of_nonneg_left (decay_bounds_key ψ (1 / (2 * π) * log (i / x)))
    (norm_nonneg (f i / i)) using 1
  · simp
  · change _ = _ * (W21.norm ψ * _)
    simp only [W21.norm, mul_inv_rev, one_div, Complex.norm_div, RCLike.norm_natCast]
    ring

lemma summable_fourier (x : ℝ) (hx : 0 < x) (ψ : W21) (hcheby : cheby f) :
    Summable fun i ↦ ‖f i / ↑i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑i / x))‖ := by
  have l5 : Summable fun i ↦ ‖f i‖ / ↑i * ((1 + (1 / (2 * ↑π) * ↑(Real.log (↑i / x))) ^ 2)⁻¹) := by
    simpa using limiting_fourier_lim1_aux hcheby hx 1 (zero_le_one' ℝ)
  have l6 := summable_fourier_aux x f ψ
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) l6
    (by simpa using l5.const_smul (W21.norm ψ))

lemma bound_I1 (x : ℝ) (hx : 0 < x) (ψ : W21) (hcheby : cheby f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))‖ ≤
    W21.norm ψ • ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ := by

  have l5 : Summable fun i ↦ ‖f i‖ / ↑i * ((1 + (1 / (2 * ↑π) * ↑(Real.log (↑i / x))) ^ 2)⁻¹) := by
    simpa using limiting_fourier_lim1_aux hcheby hx 1 (zero_le_one' ℝ)
  have l6 := summable_fourier_aux x f ψ
  have l1 : Summable fun i ↦ ‖f i / ↑i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑i / x))‖ := by
    exact summable_fourier x hx ψ hcheby
  apply (norm_tsum_le_tsum_norm l1).trans
  simpa only [← Summable.tsum_const_smul _ l5] using!
    Summable.tsum_mono l1 (by simpa using l5.const_smul (W21.norm ψ)) l6

lemma bound_I1' {C : ℝ} (x : ℝ) (hx : 1 ≤ x) (ψ : W21) (hcheby : chebyWith C f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))‖ ≤
      W21.norm ψ * C * (1 + 2 * π ^ 2) := by

  apply bound_I1 x (by linarith) ψ ⟨_, hcheby⟩ |>.trans
  rw [smul_eq_mul, mul_assoc]
  apply mul_le_mul le_rfl (bound_sum_log' hcheby hx) ?_ W21.norm_nonneg
  apply tsum_nonneg (fun i => by positivity)

lemma bound_I2 (x : ℝ) (ψ : W21) :
    ‖∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))‖ ≤ W21.norm ψ * (2 * π ^ 2) := by

  have key a : ‖𝓕 (ψ : ℝ → ℂ) (a / (2 * π))‖ ≤ W21.norm ψ * (1 + (a / (2 * π)) ^ 2)⁻¹ :=
    decay_bounds_key ψ _
  have twopi : 0 ≤ 2 * π := by simp [pi_nonneg]
  have l3 : Integrable (fun a ↦ (1 + (a / (2 * π)) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_div (by norm_num [pi_ne_zero])
  have l2 : IntegrableOn (fun i ↦ W21.norm ψ * (1 + (i / (2 * π)) ^ 2)⁻¹) (Ici (-Real.log x)) := by
    exact (l3.const_mul _).integrableOn
  have l1 : IntegrableOn (fun i ↦ ‖𝓕 (ψ : ℝ → ℂ) (i / (2 * π))‖) (Ici (-Real.log x)) := by
    refine ((l3.const_mul (W21.norm ψ)).mono' ?_ ?_).integrableOn
    · apply Continuous.aestronglyMeasurable ; have := continuous_FourierIntegral ψ ; fun_prop
    · simp only [norm_norm, key] ; simp
  have l5 : 0 ≤ᵐ[volume] fun a ↦ (1 + (a / (2 * π)) ^ 2)⁻¹ := by
    apply Eventually.of_forall ; intro x ; positivity
  refine (norm_integral_le_integral_norm _).trans <| (setIntegral_mono l1 l2 key).trans ?_
  rw [integral_const_mul] ; gcongr
  · apply W21.norm_nonneg
  refine (setIntegral_le_integral l3 l5).trans ?_
  rw [Measure.integral_comp_div (fun x => (1 + x ^ 2)⁻¹) (2 * π)]
  simp [abs_eq_self.mpr twopi] ; ring_nf ; rfl

lemma bound_main {C : ℝ} (A : ℂ) (x : ℝ) (hx : 1 ≤ x) (ψ : W21)
    (hcheby : chebyWith C f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))‖ ≤
      W21.norm ψ * (C * (1 + 2 * π ^ 2) + ‖A‖ * (2 * π ^ 2)) := by

  have l1 := bound_I1' x hx ψ hcheby
  have l2 := mul_le_mul (le_refl ‖A‖) (bound_I2 x ψ) (by positivity) (by positivity)
  apply norm_sub_le _ _ |>.trans ; rw [norm_mul]
  convert _root_.add_le_add l1 l2 using 1 ; ring


lemma limiting_cor_W21 (ψ : W21) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) := by

  -- Shorter notation for clarity
  let S1 x (ψ : ℝ → ℂ) := ∑' (n : ℕ), f n / ↑n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑n / x))
  let S2 x (ψ : ℝ → ℂ) := ↑A * ∫ (u : ℝ) in Ici (-Real.log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))
  let S x ψ := S1 x ψ - S2 x ψ ; change Tendsto (fun x ↦ S x ψ) atTop (𝓝 0)

  -- Build the truncation
  obtain g := exists_trunc
  let Ψ R := g.scale R * ψ
  have key R : Tendsto (fun x ↦ S x (Ψ R)) atTop (𝓝 0) := limiting_cor (Ψ R) hf hcheby hG hG'

  -- Choose the truncation radius
  obtain ⟨C, hcheby⟩ := hcheby
  have hC : 0 ≤ C := by
    have : ‖f 0‖ ≤ C := by simpa [cumsum] using hcheby 1
    have : 0 ≤ ‖f 0‖ := by positivity
    linarith
  have key2 : Tendsto (fun R ↦ W21.norm (ψ - Ψ R)) atTop (𝓝 0) := W21_approximation ψ g
  simp_rw [Metric.tendsto_nhds] at key key2 ⊢ ; intro ε hε
  let M := C * (1 + 2 * π ^ 2) + ‖(A : ℂ)‖ * (2 * π ^ 2)
  obtain ⟨R, hRψ⟩ := (key2 ((ε / 2) / (1 + M)) (by positivity)).exists
  simp only [dist_zero_right, Real.norm_eq_abs, abs_eq_self.mpr W21.norm_nonneg] at hRψ key

  -- Apply the compact support case
  filter_upwards [eventually_ge_atTop 1, key R (ε / 2) (by positivity)] with x hx key

  -- Control the tail term
  have key3 : ‖S x (ψ - Ψ R)‖ < ε / 2 := by
    have : ‖S x _‖ ≤ _ * M := @bound_main f C A x hx (ψ - Ψ R) hcheby
    apply this.trans_lt
    apply (mul_le_mul (d := 1 + M) le_rfl (by simp) (by positivity) W21.norm_nonneg).trans_lt
    have : 0 < 1 + M := by positivity
    convert! (mul_lt_mul_iff_left₀ this).mpr hRψ using 1 ; field_simp

  -- Conclude the proof
  have S1_sub_1 x : 𝓕 (⇑ψ - ⇑(Ψ R)) x = 𝓕 (ψ : ℝ → ℂ) x - 𝓕 ⇑(Ψ R) x := by
    have l1 : AEStronglyMeasurable (fun x_1 : ℝ ↦ cexp (-(2 * ↑π * (↑x_1 * ↑x) * I))) volume := by
      refine (Continuous.mul ?_ continuous_const).neg.cexp.aestronglyMeasurable
      apply continuous_const.mul <| contDiff_ofReal.continuous.mul continuous_const
    simp only [Real.fourier_eq', neg_mul, RCLike.inner_apply', conj_trivial, ofReal_neg,
      ofReal_mul, ofReal_ofNat, Pi.sub_apply, smul_eq_mul, mul_sub]
    apply integral_sub
    · apply ψ.hf.bdd_mul (c := 1) l1 ; simp [Complex.norm_exp]
    · apply (Ψ R : W21) |>.hf |>.bdd_mul (c := 1) l1
      simp [Complex.norm_exp]

  have S1_sub : S1 x (ψ - Ψ R) = S1 x ψ - S1 x (Ψ R) := by
    simp only [one_div, mul_inv_rev, S1_sub_1, mul_sub, S1] ; apply Summable.tsum_sub
    · have := summable_fourier x (by positivity) ψ ⟨_, hcheby⟩
      rw [summable_norm_iff] at this
      simpa using this
    · have := summable_fourier x (by positivity) (Ψ R) ⟨_, hcheby⟩
      rw [summable_norm_iff] at this
      simpa using! this

  have S2_sub : S2 x (ψ - Ψ R) = S2 x ψ - S2 x (Ψ R) := by
    simp only [S1_sub_1, S2] ; rw [integral_sub]
    · ring
    · exact ψ.integrable_fourier (by positivity) |>.restrict
    · exact (Ψ R : W21).integrable_fourier (by positivity) |>.restrict

  have S_sub : S x (ψ - Ψ R) = S x ψ - S x (Ψ R) := by simp [S, S1_sub, S2_sub] ; ring
  simpa [S_sub, Ψ] using norm_add_le _ _ |>.trans_lt (_root_.add_lt_add key3 key)

lemma limiting_cor_schwartz (ψ : 𝓢(ℝ, ℂ)) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) :=
  limiting_cor_W21 ψ hf hcheby hG hG'





-- just the surjectivity is stated here, as this is all that is needed for the current
-- application, but perhaps one should state and prove bijectivity instead

lemma fourier_surjection_on_schwartz (f : 𝓢(ℝ, ℂ)) : ∃ g : 𝓢(ℝ, ℂ), 𝓕 g = f := by
  refine ⟨𝓕⁻ f, ?_⟩
  exact FourierTransform.fourier_fourierInv_eq f




noncomputable def toSchwartz (f : ℝ → ℂ) (h1 : ContDiff ℝ ∞ f)
    (h2 : HasCompactSupport f) : 𝓢(ℝ, ℂ) where
  toFun := f
  smooth' := h1
  decay' k n := by
    have l1 : Continuous (fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) := by
      have : ContDiff ℝ ∞ (iteratedFDeriv ℝ n f) := h1.iteratedFDeriv_right (mod_cast le_top)
      exact Continuous.mul (by continuity) this.continuous.norm
    have l2 : HasCompactSupport (fun x ↦ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) :=
      (h2.iteratedFDeriv _).norm.mul_left
    simpa using l1.bounded_above_of_compact_support l2

@[simp] lemma toSchwartz_apply (f : ℝ → ℂ) {h1 h2 x} : SchwartzMap.mk f h1 h2 x = f x := rfl

lemma comp_exp_support0 {Ψ : ℝ → ℂ} (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    ∀ᶠ x in 𝓝 0, Ψ x = 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (fun h => lt_irrefl 0 <| mem_Ioi.mp (hplus h))

lemma comp_exp_support1 {Ψ : ℝ → ℂ} (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    ∀ᶠ x in atBot, Ψ (exp x) = 0 :=
  Real.tendsto_exp_atBot <| comp_exp_support0 hplus

lemma comp_exp_support2 {Ψ : ℝ → ℂ} (hsupp : HasCompactSupport Ψ) :
    ∀ᶠ (x : ℝ) in atTop, (Ψ ∘ rexp) x = 0 := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop] at hsupp
  exact Real.tendsto_exp_atTop hsupp.2

theorem comp_exp_support {Ψ : ℝ → ℂ} (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) : HasCompactSupport (Ψ ∘ rexp) := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop]
  exact ⟨comp_exp_support1 hplus, comp_exp_support2 hsupp⟩

lemma wiener_ikehara_smooth_aux (l0 : Continuous Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) (x : ℝ) (hx : 0 < x) :
    ∫ (u : ℝ) in Ioi (-Real.log x), ↑(rexp u) * Ψ (rexp u) = ∫ (y : ℝ) in Ioi (1 / x), Ψ y := by

  have l1 : ContinuousOn rexp (Ici (-Real.log x)) := by fun_prop
  have l2 : Tendsto rexp atTop atTop := Real.tendsto_exp_atTop
  have l3 t (_ : t ∈ Ioi (-log x)) : HasDerivWithinAt rexp (rexp t) (Ioi t) t :=
    (Real.hasDerivAt_exp t).hasDerivWithinAt
  have l4 : ContinuousOn Ψ (rexp '' Ioi (-Real.log x)) := by fun_prop
  have l5 : IntegrableOn Ψ (rexp '' Ici (-Real.log x)) volume :=
    (l0.integrable_of_hasCompactSupport hsupp).integrableOn
  have l6 : IntegrableOn (fun x ↦ rexp x • (Ψ ∘ rexp) x) (Ici (-Real.log x)) volume := by
    refine (Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_).integrableOn
    change HasCompactSupport (rexp • (Ψ ∘ rexp))
    exact (comp_exp_support hsupp hplus).smul_left
  have := MeasureTheory.integral_deriv_smul_comp_Ioi l1 l2 l3 l4 l5 l6
  simpa [Real.exp_neg, Real.exp_log hx] using this

theorem wiener_ikehara_smooth_sub (h1 : Integrable Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    Tendsto (fun x ↦ (↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y) - ↑A * ∫ (y : ℝ) in Ioi 0, Ψ y)
      atTop (𝓝 0) := by

  obtain ⟨ε, hε, hh⟩ := Metric.eventually_nhds_iff.mp <| comp_exp_support0 hplus
  apply tendsto_nhds_of_eventually_eq ; filter_upwards [eventually_gt_atTop ε⁻¹] with x hxε

  have l1 : Integrable (indicator (Ioi x⁻¹) (fun x : ℝ => Ψ x)) := h1.indicator measurableSet_Ioi
  have l2 : Integrable (indicator (Ioi 0) (fun x : ℝ => Ψ x)) := h1.indicator measurableSet_Ioi

  simp_rw [← MeasureTheory.integral_indicator measurableSet_Ioi, ← mul_sub, ← integral_sub l1 l2]
  simp only [mul_eq_zero, ofReal_eq_zero]
  right
  apply MeasureTheory.integral_eq_zero_of_ae
  apply Eventually.of_forall
  intro t
  simp only [Pi.zero_apply]

  have hε' : 0 < ε⁻¹ := by positivity
  have hx : 0 < x := by linarith
  have hx' : 0 < x⁻¹ := by positivity
  have hεx : x⁻¹ < ε := (inv_lt_comm₀ hε hx).mp hxε

  have l3 : Ioi 0 = Ioc 0 x⁻¹ ∪ Ioi x⁻¹ := by
    ext t ; simp only [mem_Ioi, mem_union, mem_Ioc] ; constructor <;> intro h
    · simp [h, le_or_gt]
    · cases h with
      | inl h => exact h.1
      | inr h => exact hx'.trans h
  have l4 : Disjoint (Ioc 0 x⁻¹) (Ioi x⁻¹) := by simp
  have l5 := Set.indicator_union_of_disjoint l4 Ψ
  rw [l3, l5]
  simp only
  rw [add_comm, sub_add_cancel_left]
  by_cases ht : t ∈ Ioc 0 x⁻¹
  · simp only [ht, indicator_of_mem, neg_eq_zero]
    apply hh ; simp only [mem_Ioc, dist_zero_right, norm_eq_abs] at ht ⊢
    apply hεx.trans_le'
    rw [abs_le] ; constructor <;> linarith
  simp [ht]



lemma wiener_ikehara_smooth (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x - A * ∫ y in Set.Ioi 0, Ψ y)
      atTop (𝓝 0) := by

  let h (x : ℝ) : ℂ := rexp (2 * π * x) * Ψ (exp (2 * π * x))
  have h1 : ContDiff ℝ ∞ h := by
    have : ContDiff ℝ ∞ (fun x : ℝ => (rexp (2 * π * x))) := (contDiff_const.mul contDiff_id).exp
    exact (contDiff_ofReal.comp this).mul (hsmooth.comp this)
  have h2 : HasCompactSupport h := by
    have : 2 * π ≠ 0 := by simp [pi_ne_zero]
    simpa using! (comp_exp_support hsupp hplus).comp_smul this |>.mul_left
  obtain ⟨g, hg⟩ := fourier_surjection_on_schwartz (toSchwartz h h1 h2)

  have l1 {y} (hy : 0 < y) : y * Ψ y = 𝓕 g (1 / (2 * π) * Real.log y) := by
    simp only [one_div, mul_inv_rev, hg, toSchwartz, ofReal_exp, ofReal_mul, ofReal_ofNat,
      toSchwartz_apply, ofReal_inv, h]
    field_simp
    norm_cast
    rw [Real.exp_log hy]

  have key := limiting_cor_schwartz g hf hcheby hG hG'

  have l2 : ∀ᶠ x in atTop, ∑' (n : ℕ), f n / ↑n * 𝓕 g (1 / (2 * π) * Real.log (↑n / x)) =
      ∑' (n : ℕ), f n * Ψ (↑n / x) / x := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    congr ; ext n
    by_cases hn : n = 0
    · simp [hn, (comp_exp_support0 hplus).self_of_nhds]
    rw [← l1 (by positivity)]
    have : (n : ℂ) ≠ 0 := by simpa using hn
    have : (x : ℂ) ≠ 0 := by simpa using hx.ne.symm
    simp only [ofReal_div, ofReal_natCast]
    field_simp

  have l3 : ∀ᶠ x in atTop, ↑A * ∫ (u : ℝ) in Ici (-Real.log x), 𝓕 g (u / (2 * π)) =
      ↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    congr 1
    simp only [hg, toSchwartz, ofReal_exp, ofReal_mul, ofReal_ofNat, toSchwartz_apply,
      ofReal_div, h]
    norm_cast ; field_simp; norm_cast
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    exact wiener_ikehara_smooth_aux hsmooth.continuous hsupp hplus x hx

  have l4 : Tendsto (fun x => (↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y) - ↑A * ∫ (y : ℝ) in Ioi 0, Ψ y)
      atTop (𝓝 0) := by
    exact wiener_ikehara_smooth_sub (hsmooth.continuous.integrable_of_hasCompactSupport hsupp) hplus

  simpa [tsum_div_const] using (key.congr' <| EventuallyEq.sub l2 l3) |>.add l4



lemma wiener_ikehara_smooth' (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (nhds (A * ∫ y in Set.Ioi 0, Ψ y)) :=
  tendsto_sub_nhds_zero_iff.mp <| wiener_ikehara_smooth hf hcheby hG hG' hsmooth hsupp hplus

local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩

lemma wiener_ikehara_smooth_real {f : ℕ → ℝ} {Ψ : ℝ → ℝ}
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (nhds (A * ∫ y in Set.Ioi 0, Ψ y)) := by

  let Ψ' := ofReal ∘ Ψ
  have l1 : ContDiff ℝ ∞ Ψ' := contDiff_ofReal.comp hsmooth
  have l2 : HasCompactSupport Ψ' := hsupp.comp_left rfl
  have l3 : closure (Function.support Ψ') ⊆ Ioi 0 := by rwa [Function.support_comp_eq] ; simp
  have key := (continuous_re.tendsto _).comp
    (@wiener_ikehara_smooth' A Ψ G f hf hcheby hG hG' l1 l2 l3)
  simp at key ; norm_cast at key

lemma interval_approx_inf (ha : 0 < a) (hab : a < b) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      closure (Function.support ψ) ⊆ Set.Ioi 0 ∧
        ψ ≤ indicator (Ico a b) 1 ∧ b - a - ε ≤ ∫ y in Ioi 0, ψ y := by

  have l1 : Iio ((b - a) / 3) ∈ 𝓝[>] 0 := nhdsWithin_le_nhds <| Iio_mem_nhds <| by
    rw [← sub_pos] at hab
    positivity
  filter_upwards [self_mem_nhdsWithin, l1] with ε (hε : 0 < ε) (hε' : ε < (b - a) / 3)
  have l2 : a < a + ε / 2 := by simp [hε]
  have l3 : b - ε / 2 < b := by simp [hε]
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := smooth_urysohn_support_Ioo l2 l3
  refine ⟨ψ, h1, h2, ?_, ?_, ?_⟩
  · simp [h5, hab.ne, Icc_subset_Ioi_iff hab.le, ha]
  · exact h4.trans <| indicator_le_indicator_of_subset Ioo_subset_Ico_self (by simp)
  · have l4 : 0 ≤ b - a - ε := by linarith
    have l5 : Icc (a + ε / 2) (b - ε / 2) ⊆ Ioi 0 := by
      intro t ht
      simp only [mem_Icc, mem_Ioi] at ht ⊢
      exact ha.trans <| l2.trans_le <| ht.1
    have l6 : Icc (a + ε / 2) (b - ε / 2) ∩ Ioi 0 = Icc (a + ε / 2) (b - ε / 2) :=
      inter_eq_left.mpr l5
    have l7 : ∫ y in Ioi 0, indicator (Icc (a + ε / 2) (b - ε / 2)) 1 y = b - a - ε := by
      simp only [measurableSet_Icc, integral_indicator_one, measureReal_restrict_apply, l6,
        volume_real_Icc]
      convert max_eq_left l4 using 1 ; ring_nf
    have l8 : IntegrableOn ψ (Ioi 0) volume :=
      (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    rw [← l7] ; apply setIntegral_mono ?_ l8 h3
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Icc]
    apply IntegrableOn.mono ?_ subset_rfl Measure.restrict_le_self
    apply integrableOn_const <;>
    simp

lemma interval_approx_sup (ha : 0 < a) (hab : a < b) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      closure (Function.support ψ) ⊆ Set.Ioi 0 ∧
        indicator (Ico a b) 1 ≤ ψ ∧ ∫ y in Ioi 0, ψ y ≤ b - a + ε := by

  have l1 : Iio (a / 2) ∈ 𝓝[>] 0 := nhdsWithin_le_nhds <| Iio_mem_nhds (by linarith)
  filter_upwards [self_mem_nhdsWithin, l1] with ε (hε : 0 < ε) (hε' : ε < a / 2)
  have l2 : a - ε / 2 < a := by linarith
  have l3 : b < b + ε / 2 := by linarith
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := smooth_urysohn_support_Ioo l2 l3
  refine ⟨ψ, h1, h2, ?_, ?_, ?_⟩
  · have l4 : a - ε / 2 < b + ε / 2 := by linarith
    have l5 : ε / 2 < a := by linarith
    simp [h5, l4.ne, Icc_subset_Ioi_iff l4.le, l5]
  · apply le_trans ?_ h3
    apply indicator_le_indicator_of_subset Ico_subset_Icc_self (by simp)
  · have l4 : 0 ≤ b - a + ε := by linarith
    have l5 : Ioo (a - ε / 2) (b + ε / 2) ⊆ Ioi 0 := by intro t ht ; simp at ht ⊢ ; linarith
    have l6 : Ioo (a - ε / 2) (b + ε / 2) ∩ Ioi 0 = Ioo (a - ε / 2) (b + ε / 2) := inter_eq_left.mpr l5
    have l7 : ∫ y in Ioi 0, indicator (Ioo (a - ε / 2) (b + ε / 2)) 1 y = b - a + ε := by
      simp only [measurableSet_Ioo, integral_indicator_one, measureReal_restrict_apply, l6,
        volume_real_Ioo]
      convert max_eq_left l4 using 1 ; ring_nf
    have l8 : IntegrableOn ψ (Ioi 0) volume := (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    rw [← l7]
    refine setIntegral_mono l8 ?_ h4
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo]
    apply IntegrableOn.mono ?_ subset_rfl Measure.restrict_le_self
    apply integrableOn_const <;>
    simp

lemma WI_summable {f : ℕ → ℝ} {g : ℝ → ℝ} (hg : HasCompactSupport g) (hx : 0 < x) :
    Summable (fun n => f n * g (n / x)) := by
  obtain ⟨M, hM⟩ := hg.bddAbove.mono subset_closure
  apply summable_of_hasFiniteSupport
  unfold Function.HasFiniteSupport
  simp only [Function.support_mul] ; apply Finite.inter_of_right ; rw [finite_iff_bddAbove]
  exact ⟨Nat.ceil (M * x), fun i hi => by simpa using Nat.ceil_mono ((div_le_iff₀ hx).mp (hM hi))⟩

lemma WI_sum_le {f : ℕ → ℝ} {g₁ g₂ : ℝ → ℝ} (hf : 0 ≤ f) (hg : g₁ ≤ g₂) (hx : 0 < x)
    (hg₁ : HasCompactSupport g₁) (hg₂ : HasCompactSupport g₂) :
    (∑' n, f n * g₁ (n / x)) / x ≤ (∑' n, f n * g₂ (n / x)) / x := by
  apply div_le_div_of_nonneg_right ?_ hx.le
  exact Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (hg _) (hf _))
    (WI_summable hg₁ hx) (WI_summable hg₂ hx)

lemma WI_sum_Iab_le {f : ℕ → ℝ} (hpos : 0 ≤ f) {C : ℝ} (hcheby : chebyWith C f) (hb : 0 < b) (hxb : 2 / b < x) :
    (∑' n, f n * indicator (Ico a b) 1 (n / x)) / x ≤ C * 2 * b := by
  have hb' : 0 < 2 / b := by positivity
  have hx : 0 < x := by linarith
  have hxb' : 2 < x * b := (div_lt_iff₀ hb).mp hxb
  have l1 (i : ℕ) (hi : i ∉ Finset.range ⌈b * x⌉₊) : f i * indicator (Ico a b) 1 (i / x) = 0 := by
    simp_all [le_div_iff₀ hx]
  have l2 (i : ℕ) (_ : i ∈ Finset.range ⌈b * x⌉₊) : f i * indicator (Ico a b) 1 (i / x) ≤ |f i| := by
    rw [abs_eq_self.mpr (hpos _)]
    convert_to _ ≤ f i * 1
    · ring
    apply mul_le_mul_of_nonneg_left ?_ (hpos _)
    by_cases hi : (i / x) ∈ (Ico a b) <;> simp [hi]
  rw [tsum_eq_sum l1, div_le_iff₀ hx, mul_assoc, mul_assoc]
  apply Finset.sum_le_sum l2 |>.trans
  have := hcheby ⌈b * x⌉₊ ; simp only [norm_real, norm_eq_abs] at this ; apply this.trans
  have : 0 ≤ C := by have := hcheby 1 ; simp only [cumsum, Finset.range_one, norm_real,
    Finset.sum_singleton, Nat.cast_one, mul_one] at this ; exact (abs_nonneg _).trans this
  refine mul_le_mul_of_nonneg_left ?_ this
  apply (Nat.ceil_lt_add_one (by positivity)).le.trans
  linarith

lemma WI_sum_Iab_le' {f : ℕ → ℝ} (hpos : 0 ≤ f) {C : ℝ} (hcheby : chebyWith C f) (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, (∑' n, f n * indicator (Ico a b) 1 (n / x)) / x ≤ C * 2 * b := by
  filter_upwards [eventually_gt_atTop (2 / b)] with x hx using WI_sum_Iab_le hpos hcheby hb hx

lemma le_of_eventually_nhdsWithin {a b : ℝ} (h : ∀ᶠ c in 𝓝[>] b, a ≤ c) : a ≤ b := by
  apply le_of_forall_gt ; intro d hd
  have key : ∀ᶠ c in 𝓝[>] b, c < d := by
    apply eventually_of_mem (U := Iio d) ?_ (fun x hx => hx)
    rw [mem_nhdsWithin]
    refine ⟨Iio d, isOpen_Iio, hd, inter_subset_left⟩
  obtain ⟨x, h1, h2⟩ := (h.and key).exists
  linarith

lemma ge_of_eventually_nhdsWithin {a b : ℝ} (h : ∀ᶠ c in 𝓝[<] b, c ≤ a) : b ≤ a := by
  apply le_of_forall_lt ; intro d hd
  have key : ∀ᶠ c in 𝓝[<] b, c > d := by
    apply eventually_of_mem (U := Ioi d) ?_ (fun x hx => hx)
    rw [mem_nhdsWithin]
    refine ⟨Ioi d, isOpen_Ioi, hd, inter_subset_left⟩
  obtain ⟨x, h1, h2⟩ := (h.and key).exists
  linarith

lemma WI_tendsto_aux (a b : ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun c => c / A - (b - a)) (𝓝[>] (A * (b - a))) (𝓝[>] 0) := by
  rw [Metric.tendsto_nhdsWithin_nhdsWithin]
  intro ε hε
  refine ⟨A * ε, by positivity, ?_⟩
  intro x hx1 hx2
  constructor
  · simpa [lt_div_iff₀' hA]
  · simp only [Real.dist_eq, dist_zero_right, Real.norm_eq_abs] at hx2 ⊢
    have : |x / A - (b - a)| = |x - A * (b - a)| / A := by
      rw [← abs_eq_self.mpr hA.le, ← abs_div, abs_eq_self.mpr hA.le] ; congr ; field_simp
    rwa [this, div_lt_iff₀' hA]

lemma WI_tendsto_aux' (a b : ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun c => (b - a) - c / A) (𝓝[<] (A * (b - a))) (𝓝[>] 0) := by
  rw [Metric.tendsto_nhdsWithin_nhdsWithin]
  intro ε hε
  refine ⟨A * ε, by positivity, ?_⟩
  intro x hx1 hx2
  constructor
  · simpa [div_lt_iff₀' hA]
  · simp only [Real.dist_eq, dist_zero_right, norm_eq_abs] at hx2 ⊢
    have : |(b - a) - x / A| = |A * (b - a) - x| / A := by
      rw [← abs_eq_self.mpr hA.le, ← abs_div, abs_eq_self.mpr hA.le] ; congr ; field_simp
    rwa [this, div_lt_iff₀' hA, ← neg_sub, abs_neg]

theorem residue_nonneg {f : ℕ → ℝ} (hpos : 0 ≤ f)
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm (fun n ↦ ↑(f n)) σ')) (hcheby : cheby fun n ↦ ↑(f n))
    (hG : ContinuousOn G {s | 1 ≤ s.re}) (hG' : EqOn G (fun s ↦ LSeries (fun n ↦ ↑(f n)) s - ↑A / (s - 1)) {s | 1 < s.re}) : 0 ≤ A := by
  let S (g : ℝ → ℝ) (x : ℝ) := (∑' n, f n * g (n / x)) / x
  have hSnonneg {g : ℝ → ℝ} (hg : 0 ≤ g) : ∀ᶠ x : ℝ in atTop, 0 ≤ S g x := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    exact div_nonneg (tsum_nonneg (fun i => mul_nonneg (hpos _) (hg _))) hx
  obtain ⟨ε, ψ, h1, h2, h3, h4, -⟩ := (interval_approx_sup zero_lt_one one_lt_two).exists
  have key := @wiener_ikehara_smooth_real A G f ψ hf hcheby hG hG' h1 h2 h3
  have l2 : 0 ≤ ψ := by apply le_trans _ h4 ; apply indicator_nonneg ; simp
  have l1 : ∀ᶠ x in atTop, 0 ≤ S ψ x := hSnonneg l2
  have l3 : 0 ≤ A * ∫ (y : ℝ) in Ioi 0, ψ y := ge_of_tendsto key l1
  have l4 : 0 < ∫ (y : ℝ) in Ioi 0, ψ y := by
    have r1 : 0 ≤ᵐ[Measure.restrict volume (Ioi 0)] ψ := Eventually.of_forall l2
    have r2 : IntegrableOn (fun y ↦ ψ y) (Ioi 0) volume :=
      (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    have r3 : Ico 1 2 ⊆ Function.support ψ := by intro x hx ; have := h4 x ; simp [hx] at this ⊢ ; linarith
    have r4 : Ico 1 2 ⊆ Function.support ψ ∩ Ioi 0 := by
      simp only [subset_inter_iff, r3, true_and] ; apply Ico_subset_Icc_self.trans ; rw [Icc_subset_Ioi_iff] <;> linarith
    have r5 : 1 ≤ volume ((Function.support fun y ↦ ψ y) ∩ Ioi 0) := by convert! volume.mono r4 ; norm_num
    simpa [setIntegral_pos_iff_support_of_nonneg_ae r1 r2] using! zero_lt_one.trans_le r5
  have := div_nonneg l3 l4.le ; field_simp at this ; exact this



lemma WienerIkeharaInterval {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * (indicator (Ico a b) 1 (n / x))) / x) atTop (nhds (A * (b - a))) := by

  -- Take care of the trivial case `a = b`
  by_cases hab : a = b
  · simp [hab]
  replace hb : a < b := lt_of_le_of_ne hb hab ; clear hab

  -- Notation to make the proof more readable
  let S (g : ℝ → ℝ) (x : ℝ) :=  (∑' n, f n * g (n / x)) / x
  have hSnonneg {g : ℝ → ℝ} (hg : 0 ≤ g) : ∀ᶠ x : ℝ in atTop, 0 ≤ S g x := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    refine div_nonneg ?_ hx
    refine tsum_nonneg (fun i => mul_nonneg (hpos _) (hg _))
  have hA : 0 ≤ A := residue_nonneg hpos hf hcheby hG hG'

  -- A few facts about the indicator function of `Icc a b`
  let Iab : ℝ → ℝ := indicator (Ico a b) 1
  change Tendsto (S Iab) atTop (𝓝 (A * (b - a)))
  have hIab : HasCompactSupport Iab := by simpa [Iab, HasCompactSupport, tsupport, hb.ne] using isCompact_Icc
  have Iab_nonneg : ∀ᶠ x : ℝ in atTop, 0 ≤ S Iab x := hSnonneg (indicator_nonneg (by simp))
  have Iab2 : IsBoundedUnder (· ≤ ·) atTop (S Iab) := by
    obtain ⟨C, hC⟩ := hcheby ; exact ⟨C * 2 * b, WI_sum_Iab_le' hpos hC (by linarith)⟩
  have Iab3 : IsBoundedUnder (· ≥ ·) atTop (S Iab) := ⟨0, Iab_nonneg⟩
  have Iab0 : IsCoboundedUnder (· ≥ ·) atTop (S Iab) := Iab2.isCoboundedUnder_ge
  have Iab1 : IsCoboundedUnder (· ≤ ·) atTop (S Iab) := Iab3.isCoboundedUnder_le

  -- Bound from above by a smooth function
  have sup_le : limsup (S Iab) atTop ≤ A * (b - a) := by
    have l_sup : ∀ᶠ ε in 𝓝[>] 0, limsup (S Iab) atTop ≤ A * (b - a + ε) := by
      filter_upwards [interval_approx_sup ha hb] with ε ⟨ψ, h1, h2, h3, h4, h6⟩
      have l1 : Tendsto (S ψ) atTop _ := wiener_ikehara_smooth_real hf hcheby hG hG' h1 h2 h3
      have l6 : S Iab ≤ᶠ[atTop] S ψ := by
        filter_upwards [eventually_gt_atTop 0] with x hx using WI_sum_le hpos h4 hx hIab h2
      have l5 : IsBoundedUnder (· ≤ ·) atTop (S ψ) := l1.isBoundedUnder_le
      have l3 : limsup (S Iab) atTop ≤ limsup (S ψ) atTop := limsup_le_limsup l6 Iab1 l5
      apply l3.trans ; rw [l1.limsup_eq] ; gcongr
    obtain rfl | h := eq_or_ne A 0
    · simpa using l_sup
    apply le_of_eventually_nhdsWithin
    have key : 0 < A := lt_of_le_of_ne hA h.symm
    filter_upwards [WI_tendsto_aux a b key l_sup] with x hx
    simpa [mul_div_cancel₀ _ h] using hx

  -- Bound from below by a smooth function
  have le_inf : A * (b - a) ≤ liminf (S Iab) atTop := by
    have l_inf : ∀ᶠ ε in 𝓝[>] 0, A * (b - a - ε) ≤ liminf (S Iab) atTop := by
      filter_upwards [interval_approx_inf ha hb] with ε ⟨ψ, h1, h2, h3, h5, h6⟩
      have l1 : Tendsto (S ψ) atTop _ := wiener_ikehara_smooth_real hf hcheby hG hG' h1 h2 h3
      have l2 : S ψ ≤ᶠ[atTop] S Iab := by
        filter_upwards [eventually_gt_atTop 0] with x hx using WI_sum_le hpos h5 hx h2 hIab
      have l4 : IsBoundedUnder (· ≥ ·) atTop (S ψ) := l1.isBoundedUnder_ge
      have l3 : liminf (S ψ) atTop ≤ liminf (S Iab) atTop := liminf_le_liminf l2 l4 Iab0
      apply le_trans ?_ l3 ; rw [l1.liminf_eq] ; gcongr
    obtain rfl | h := eq_or_ne A 0
    · simpa using l_inf
    apply ge_of_eventually_nhdsWithin
    have key : 0 < A := lt_of_le_of_ne hA h.symm
    filter_upwards [WI_tendsto_aux' a b key l_inf] with x hx
    simpa [mul_div_cancel₀ _ h] using hx

  -- Combine the two bounds
  have : liminf (S Iab) atTop ≤ limsup (S Iab) atTop := liminf_le_limsup Iab2 Iab3
  refine tendsto_of_liminf_eq_limsup ?_ ?_ Iab2 Iab3 <;> linarith



lemma lt_ceil_mul_iff (hx : 0 < x) : n < ⌈b * x⌉₊ ↔ n / x < b := by
  rw [div_lt_iff₀ hx, Nat.lt_ceil]

lemma ceil_mul_le_iff (hx : 0 < x) : ⌈a * x⌉₊ ≤ n ↔ a ≤ n / x := by
  rw [le_div_iff₀ hx, Nat.ceil_le]

lemma mem_Ico_iff_div (hx : 0 < x) : n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊ ↔ n / x ∈ Ico a b := by
  rw [Finset.mem_Ico, mem_Ico, ceil_mul_le_iff hx, lt_ceil_mul_iff hx]

lemma tsum_indicator {f : ℕ → ℝ} (hx : 0 < x) :
    ∑' n, f n * (indicator (Ico a b) 1 (n / x)) = ∑ n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n := by
  have l1 : ∀ n ∉ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n * indicator (Ico a b) 1 (↑n / x) = 0 := by
    simp [mem_Ico_iff_div hx] ; tauto
  rw [tsum_eq_sum l1] ; apply Finset.sum_congr rfl ; simp only [mem_Ico_iff_div hx] ; intro n hn ; simp [hn]

lemma WienerIkeharaInterval_discrete {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n) / x) atTop (nhds (A * (b - a))) := by
  apply (WienerIkeharaInterval hpos hf hcheby hG hG' ha hb).congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [tsum_indicator hx]

lemma WienerIkeharaInterval_discrete' {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Ico ⌈a * N⌉₊ ⌈b * N⌉₊, f n) / N) atTop (nhds (A * (b - a))) :=
  WienerIkeharaInterval_discrete hpos hf hcheby hG hG' ha hb |>.comp tendsto_natCast_atTop_atTop

-- TODO with `Ico`



/-- A version of the *Wiener-Ikehara Tauberian Theorem*: If `f` is a nonnegative arithmetic
function whose L-series has a simple pole at `s = 1` with residue `A` and otherwise extends
continuously to the closed half-plane `re s ≥ 1`, then `∑ n < N, f n` is asymptotic to `A*N`. -/

lemma tendsto_mul_ceil_div :
    Tendsto (fun (p : ℝ × ℕ) => ⌈p.1 * p.2⌉₊ / (p.2 : ℝ)) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
  rw [Metric.tendsto_nhds] ; intro δ hδ
  have l1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo 0 (δ / 2) := inter_mem_nhdsWithin _ (Iio_mem_nhds (by positivity))
  have l2 : ∀ᶠ N : ℕ in atTop, 1 ≤ δ / 2 * N := by
    apply Tendsto.eventually_ge_atTop
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  filter_upwards [l1.prod_mk l2] with (ε, N) ⟨⟨hε, h1⟩, h2⟩ ; dsimp only at *
  have l3 : 0 < (N : ℝ) := by
    simp only [Nat.cast_pos, Nat.pos_iff_ne_zero] ; rintro rfl ; simp [zero_lt_one.not_ge] at h2
  have l5 : 0 ≤ ε * ↑N := by positivity
  have l6 : ε * N ≤ δ / 2 * N := mul_le_mul h1.le le_rfl (by positivity) (by positivity)
  simp only [dist_zero_right, norm_div, RCLike.norm_natCast, div_lt_iff₀ l3, gt_iff_lt]
  convert (Nat.ceil_lt_add_one l5).trans_le (add_le_add l6 h2) using 1 ; ring

noncomputable def S (f : ℕ → 𝕜) (ε : ℝ) (N : ℕ) : 𝕜 := (∑ n ∈ Finset.Ico ⌈ε * N⌉₊ N, f n) / N

lemma S_sub_S {f : ℕ → 𝕜} {ε : ℝ} {N : ℕ} (hε : ε ≤ 1) : S f 0 N - S f ε N = cumsum f ⌈ε * N⌉₊ / N := by
  have hceilN : ⌈ε * N⌉₊ ≤ N := by
    simp only [Nat.ceil_le]
    exact mul_le_of_le_one_left N.cast_nonneg hε
  have r1 : Finset.range N = Finset.range ⌈ε * N⌉₊ ∪ Finset.Ico ⌈ε * N⌉₊ N := by
    ext n
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have r2 : Disjoint (Finset.range ⌈ε * N⌉₊) (Finset.Ico ⌈ε * N⌉₊ N) := by
    rw [Finset.range_eq_Ico] ; apply Finset.Ico_disjoint_Ico_consecutive
  simp [S, r1, Finset.sum_union r2, cumsum, add_div]

lemma tendsto_S_S_zero {f : ℕ → ℝ} (hpos : 0 ≤ f) (hcheby : cheby f) :
    TendstoUniformlyOnFilter (S f) (S f 0) (𝓝[>] 0) atTop := by
  rw [Metric.tendstoUniformlyOnFilter_iff] ; intro δ hδ
  obtain ⟨C, hC⟩ := hcheby
  have l1 : ∀ᶠ (p : ℝ × ℕ) in 𝓝[>] 0 ×ˢ atTop, C * ⌈p.1 * p.2⌉₊ / p.2 < δ := by
    have r1 := tendsto_mul_ceil_div.const_mul C
    simp only [mul_div_assoc', mul_zero] at r1 ; exact r1 (Iio_mem_nhds hδ)
  have : Ioc 0 1 ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)
  filter_upwards [l1, Eventually.prod_inl this _] with (ε, N) h1 h2
  have l2 : ‖cumsum f ⌈ε * ↑N⌉₊ / ↑N‖ ≤ C * ⌈ε * N⌉₊ / N := by
    have r1 := hC ⌈ε * N⌉₊
    have r2 : 0 ≤ cumsum f ⌈ε * N⌉₊ := by apply cumsum_nonneg hpos
    simp only [norm_real, norm_of_nonneg (hpos _), norm_div,
      norm_of_nonneg r2, Real.norm_natCast] at r1 ⊢
    apply div_le_div_of_nonneg_right r1 (by positivity)
  simpa [← S_sub_S h2.2] using! l2.trans_lt h1

theorem WienerIkeharaTheorem' {f : ℕ → ℝ} (hpos : 0 ≤ f)
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun N => cumsum f N / N) atTop (𝓝 A) := by

  convert_to Tendsto (S f 0) atTop (𝓝 A) ; · ext N ; simp [S, cumsum]
  apply (tendsto_S_S_zero hpos hcheby).tendsto_of_eventually_tendsto
  · have L0 : Ioc 0 1 ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)
    apply eventually_of_mem L0
    · intro ε hε
      simpa using! WienerIkeharaInterval_discrete' hpos hf hcheby hG hG' hε.1 hε.2
  · have : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (this.const_sub 1).const_mul A

end PNTX_Wiener
open ArithmeticFunction Filter Real Finset Set
open scoped Moebius Topology

theorem OMA.OeisA070548.moebius_mean_zero :
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius i : ℝ)) / n)
      atTop (nhds 0) := by
  let f (n : ℕ) : ℝ := 1 + μ n
  let m (n : ℕ) : ℂ := μ n
  have hb (n : ℕ) : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := n))
  have hf0 : 0 ≤ f := fun n => by have := (abs_le.mp (hb n)).1; dsimp [f]; linarith
  have hf2 (n : ℕ) : f n ≤ 2 := by have := (abs_le.mp (hb n)).2; dsimp [f]; linarith
  have hfun : (fun n => (f n : ℂ)) = (1 : ℕ → ℂ) + m := by ext n; simp [f,m]
  have hs (s : ℂ) (hr : 1 < s.re) : LSeriesSummable m s := LSeriesSummable_moebius_iff.mpr hr
  have hsum (σ : ℝ) (hσ : 1 < σ) : Summable (nterm (fun n => (f n : ℂ)) σ) := by
    have h := ((LSeriesSummable_one_iff (s := (σ : ℂ))).mpr hσ).add (hs σ hσ)
    rw [hfun]
    exact h.norm.congr (fun n => (nterm_eq_norm_term (f := 1+m) (n := n) (σ' := σ)).symm)
  have hcheb : cheby (fun n => (f n : ℂ)) := by
    refine ⟨2, fun n => ?_⟩
    unfold cumsum
    calc
      _ ≤ ∑ i ∈ range n, (2 : ℝ) := by
        apply sum_le_sum; intro i hi; simpa [Real.norm_eq_abs, abs_of_nonneg (hf0 i)] using hf2 i
      _ = _ := by simp [mul_comm]
  let g (s : ℂ) := riemannZeta₀ s + (s-1)/riemannZeta₁ s
  have hnz (s : ℂ) (hs : 1 ≤ s.re) : riemannZeta₁ s ≠ 0 := by
    by_cases h : s = 1
    · simp [h]
    · intro he
      exact (riemannZeta_ne_zero_of_one_le_re hs) (by rw [riemannZeta_eq_inv_sub_mul h, he, mul_zero])
  have hcont : ContinuousOn g {s : ℂ | 1 ≤ s.re} :=
    differentiable_riemannZeta₀.continuous.continuousOn.add
      ((continuousOn_id.sub continuousOn_const).div differentiable_riemannZeta₁.continuous.continuousOn hnz)
  have heq : EqOn g (fun s => LSeries (fun n => (f n : ℂ)) s - (1 : ℝ)/(s-1)) {s : ℂ | 1 < s.re} := by
    intro s h
    change 1 < s.re at h
    have h1 : s ≠ 1 := by rintro rfl; norm_num at h
    have hm := LSeries_one_mul_Lseries_moebius h
    rw [LSeries_one_eq_riemannZeta h] at hm
    change riemannZeta s * LSeries m s = 1 at hm
    have hr : LSeries m s = (riemannZeta s)⁻¹ := eq_inv_of_mul_eq_one_left (by rwa [mul_comm])
    change g s = LSeries (fun n => (f n : ℂ)) s - (1:ℂ)/(s-1)
    rw [hfun, LSeries_add (LSeriesSummable_one_iff.mpr h) (hs s h), hr, LSeries_one_eq_riemannZeta h]
    dsimp [g]
    conv_rhs => enter [1,2]; rw [riemannZeta_eq_inv_sub_mul h1]
    rw [riemannZeta_eq_inv_sub_add h1]
    simp [div_eq_mul_inv, mul_comm]
    abel
  have ht := WienerIkeharaTheorem' (A := (1:ℝ)) hf0 hsum hcheb hcont heq
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hNear := (Metric.tendsto_nhds.mp ht) (ε/2) (by positivity)
  rw [eventually_atTop] at hNear ⊢
  obtain ⟨N,hN⟩ := hNear
  refine ⟨max 1 N, fun n hn => ?_⟩
  have hm := hN (n+1) (by omega)
  rw [Real.dist_eq] at hm
  have hp : 0 < ((n+1:ℕ):ℝ) := by positivity
  have hset : range (n+1) = insert 0 (Finset.Icc 1 n) := by ext x; simp; omega
  have hcs : cumsum f (n+1) = ((n+1:ℕ) : ℝ) + ∑ i ∈ Finset.Icc 1 n, (μ i : ℝ) := by
    simp only [cumsum, f, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
    rw [hset, sum_insert (by simp)]
    simp
  rw [hcs, add_div, div_self hp.ne', add_sub_cancel_left, abs_div, abs_of_pos hp] at hm
  have hbound := (div_lt_iff₀ hp).mp hm
  push_cast at hbound
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  change dist ((∑ i ∈ Finset.Icc 1 n, (μ i : ℝ)) / n) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hn0, div_lt_iff₀ hn0]
  nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hn1)]

end

section

-- Source https://raw.githubusercontent.com/senamakel/erdos-985/9538edb73dc72c8fdc04b4e0df076c8930ee2fba/Erdos985/Analytic/Perron/Kernel.lean

/-!
# The Cesàro–Perron kernel via Mellin inversion

The Mellin transform of `t ↦ max 0 (1 - t)` is `1 / (s (s + 1))` for `0 < re s`, and Mellin
inversion then evaluates `(1/2π) ∫ y^(c+ti) / ((c+ti)(c+ti+1)) dt = max 0 (1 - 1/y)`.
-/

open Complex MeasureTheory Set

namespace Erdos985.Analytic.PerronKernel

/-- The function whose Mellin transform is `1 / (s (s + 1))`. -/
noncomputable def cesaro (t : ℝ) : ℂ := ((max 0 (1 - t) : ℝ) : ℂ)
lemma continuous_cesaro : Continuous cesaro := by
  unfold cesaro; fun_prop
lemma cesaro_eq_on_Ioi {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    cesaro t = indicator (Ioc 0 1) (fun _ => 1 : ℝ → ℂ) t
      - indicator (Ioc 0 1) (fun t => (t : ℂ) ^ (1 : ℂ) : ℝ → ℂ) t := by
  simp only [mem_Ioi] at ht
  unfold cesaro
  by_cases h1 : t ≤ 1
  · have hm : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, h1⟩
    rw [indicator_of_mem hm, indicator_of_mem hm, cpow_one, max_eq_right (by linarith)]
    push_cast; ring
  · have hm : t ∉ Ioc (0 : ℝ) 1 := fun h => h1 h.2
    rw [indicator_of_notMem hm, indicator_of_notMem hm, max_eq_left (by linarith)]
    simp
lemma hasMellin_cesaro {s : ℂ} (hs : 0 < s.re) : HasMellin cesaro s (1 / (s * (s + 1))) := by
  have h1 := hasMellin_one_Ioc hs
  have h2 := hasMellin_cpow_Ioc (1 : ℂ) (s := s) (by simp; linarith)
  have h := hasMellin_sub h1.1 h2.1
  rw [h1.2, h2.2] at h
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hval : 1 / s - 1 / (s + 1) = 1 / (s * (s + 1)) := by field_simp; ring
  rw [hval] at h
  refine ⟨?_, ?_⟩
  · have := h.1
    unfold MellinConvergent at this ⊢
    refine this.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [cesaro_eq_on_Ioi ht]
  · rw [← h.2]
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    simp only [cesaro_eq_on_Ioi ht]
lemma denom_ne_zero (c : ℝ) (hc : 0 < c) (t : ℝ) :
    ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1) ≠ 0 := by
  have h0 : ((c : ℂ) + t * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h1 : ((c : ℂ) + t * I + 1) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  exact mul_ne_zero h0 h1
lemma norm_denom_ge (c : ℝ) (hc : 0 < c) (t : ℝ) :
    min (c ^ 2) 1 * (1 + t ^ 2) ≤ ‖((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)‖ := by
  have hs : ‖(c : ℂ) + t * I‖ ^ 2 = c ^ 2 + t ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have hs1 : ‖(c : ℂ) + t * I‖ ^ 2 ≤ ‖(c : ℂ) + t * I + 1‖ ^ 2 := by
    rw [hs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; nlinarith
  have hn1 : ‖(c : ℂ) + t * I‖ ≤ ‖(c : ℂ) + t * I + 1‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hs1
  rw [norm_mul]
  calc min (c ^ 2) 1 * (1 + t ^ 2) ≤ c ^ 2 + t ^ 2 := by
        rcases le_total (c ^ 2) 1 with h | h
        · rw [min_eq_left h]; nlinarith [sq_nonneg t]
        · rw [min_eq_right h]; linarith
    _ = ‖(c : ℂ) + t * I‖ * ‖(c : ℂ) + t * I‖ := by rw [← hs]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hn1 (norm_nonneg _)
lemma continuous_inv_denom (c : ℝ) (hc : 0 < c) :
    Continuous fun t : ℝ => 1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) :=
  by
  have h1 : Continuous fun t : ℝ => ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1) := by
    have h0 : Continuous fun t : ℝ => (c : ℂ) + t * I :=
      continuous_const.add (continuous_ofReal.mul continuous_const)
    exact h0.mul (h0.add continuous_const)
  exact Continuous.div (f := fun _ => (1:ℂ)) continuous_const h1 (denom_ne_zero c hc)
/-- The reciprocal of the denominator is integrable on the vertical line. -/
lemma integrable_inv_denom (c : ℝ) (hc : 0 < c) :
    Integrable fun t : ℝ => 1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := by
  have hm : 0 < min (c ^ 2) 1 := lt_min (by positivity) one_pos
  refine Integrable.mono' ((integrable_inv_one_add_sq).const_mul (min (c ^ 2) 1)⁻¹)
    (continuous_inv_denom c hc).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_div, norm_one]
  have h := norm_denom_ge c hc t
  have hpos : 0 < min (c ^ 2) 1 * (1 + t ^ 2) := by positivity
  calc 1 / ‖((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)‖ ≤ 1 / (min (c ^ 2) 1 * (1 + t ^ 2)) :=
        one_div_le_one_div_of_le hpos h
    _ = (min (c ^ 2) 1)⁻¹ * (1 + t ^ 2)⁻¹ := by rw [one_div, mul_inv]
theorem perron_cesaro_aux (y c : ℝ) (hy : 0 < y) (hc : 0 < c) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
      (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))
      = (max 0 (1 - 1 / y) : ℝ) := by
  have hmel : ∀ t : ℝ, mellin cesaro ((c : ℂ) + t * I)
      = 1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := fun t =>
    (hasMellin_cesaro (s := (c : ℂ) + t * I) (by simpa using hc)).2
  have hconv : MellinConvergent cesaro (c : ℂ) := (hasMellin_cesaro (by simpa using hc)).1
  have hvert : VerticalIntegrable (mellin cesaro) c := by
    unfold VerticalIntegrable
    simp_rw [hmel]
    exact integrable_inv_denom c hc
  have hinv := mellinInv_mellin_eq (E := ℂ) c cesaro (x := 1 / y) (by positivity) hconv hvert
    continuous_cesaro.continuousAt
  have hint : (∫ t : ℝ,
      (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)))
      = ∫ t : ℝ, (((1 / y : ℝ)) : ℂ) ^ (-((c : ℂ) + t * I)) • mellin cesaro ((c : ℂ) + t * I) := by
    congr 1
    funext t
    rw [hmel t, smul_eq_mul, ofReal_div, ofReal_one, one_div (y : ℂ),
      inv_cpow_ofReal_nonneg hy.le, cpow_neg, inv_inv]
    ring
  rw [hint]
  unfold mellinInv at hinv
  rw [Complex.real_smul] at hinv
  have h2 : ((1 / (2 * Real.pi) : ℝ) : ℂ) = 1 / (2 * (Real.pi : ℂ)) := by push_cast; ring
  rw [h2] at hinv
  exact hinv
end Erdos985.Analytic.PerronKernel

-- Source https://raw.githubusercontent.com/senamakel/erdos-985/9538edb73dc72c8fdc04b4e0df076c8930ee2fba/Erdos985/Analytic/Perron/Weighted.lean

/-!
# Perron's formula with the weight `(1 − n/N)`

`(1/2πi) ∫_{(c)} y^s / (s(s+1)) ds = max(0, 1 − 1/y)` for `y > 0`, `c > 0`, and the resulting
weighted Perron formula for an absolutely convergent Dirichlet series.
-/

open Complex MeasureTheory Set Filter

namespace Erdos985.Analytic.PerronKernel
theorem perron_kernel (y c : ℝ) (hy : 0 < y) (hc : 0 < c) :
    ∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))
      = 2 * Real.pi * (if 1 ≤ y then 1 - 1 / y else 0) := by
  have h := perron_cesaro_aux y c hy hc
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have := Real.pi_pos; exact mul_ne_zero two_ne_zero (ofReal_ne_zero.2 this.ne')
  have h' : (∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)))
      = 2 * Real.pi * ((max 0 (1 - 1 / y) : ℝ) : ℂ) := by
    rw [← h, ← mul_assoc, mul_one_div_cancel hpi, one_mul]
  rw [h']
  congr 1
  split_ifs with h1
  · rw [max_eq_right (by rw [sub_nonneg, div_le_one hy]; exact h1)]
  · rw [max_eq_left (by
      rw [sub_nonpos, le_div_iff₀ hy]; linarith)]
/-- The kernel `y^s / (s(s+1))` on the line `re s = c`. -/
noncomputable def K (c y t : ℝ) : ℂ :=
  (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))

lemma norm_K (c y t : ℝ) (hy : 0 < y) :
    ‖K c y t‖ = y ^ c * ‖1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))‖ := by
  unfold K
  rw [div_eq_mul_one_div, norm_mul, norm_cpow_eq_rpow_re_of_pos hy]
  simp
lemma integrable_K (c y : ℝ) (hc : 0 < c) (hy : 0 < y) : Integrable (K c y) := by
  have hcont : Continuous (K c y) := by
    unfold K
    have h0 : Continuous fun t : ℝ => (c : ℂ) + t * I :=
      continuous_const.add (continuous_ofReal.mul continuous_const)
    have h1 : Continuous fun t : ℝ => ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1) :=
      h0.mul (h0.add continuous_const)
    exact (h0.const_cpow (Or.inl (ofReal_ne_zero.2 hy.ne'))).div h1 (denom_ne_zero c hc)
  refine Integrable.mono' ((integrable_inv_denom c hc).norm.const_mul (y ^ c))
    hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [norm_K c y t hy]
lemma integral_norm_K (c y : ℝ) (hy : 0 < y) :
    ∫ t : ℝ, ‖K c y t‖ = y ^ c * ∫ t : ℝ, ‖1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))‖ := by
  simp_rw [norm_K c y _ hy]
  rw [integral_const_mul]
lemma term_mul_eq (a : ℕ → ℂ) (c t : ℝ) (N n : ℕ) (hN : 1 ≤ N) :
    LSeries.term a ((c : ℂ) + t * I) n * ((N : ℂ) ^ ((c : ℂ) + t * I)
        / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)))
      = if n = 0 then 0 else a n * K c ((N : ℝ) / n) t := by
  rw [LSeries.term_def]
  split_ifs with hn
  · simp
  · unfold K
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    have hnc : (n : ℂ) ^ ((c : ℂ) + t * I) ≠ 0 := by
      rw [cpow_ne_zero_iff]; left; exact_mod_cast hn
    rw [ofReal_div, div_eq_mul_inv ((N : ℝ) : ℂ), ← ofReal_inv, mul_cpow_ofReal_nonneg
      (by positivity) (by positivity), ofReal_inv, inv_cpow_ofReal_nonneg hn0.le, ofReal_natCast,
      ofReal_natCast]
    field_simp
theorem perron_weighted (a : ℕ → ℂ) (c : ℝ) (hc : 0 < c)
    (ha : Summable fun n : ℕ => ‖a n‖ / (n : ℝ) ^ c) (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Ioo 0 N, a n * (1 - (n : ℂ) / N)
      = (1 / (2 * Real.pi)) * ∫ t : ℝ, LSeries a ((c : ℂ) + t * I) * (N : ℂ) ^ ((c : ℂ) + t * I)
          / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := by
  set C := ∫ t : ℝ, ‖1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))‖ with hC
  have hC0 : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hpos : ∀ n : ℕ, n ≠ 0 → (0 : ℝ) < (N : ℝ) / n := fun n hn =>
    div_pos hN0 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))
  let G : ℕ → ℝ → ℂ := fun n t => if n = 0 then 0 else a n * K c ((N : ℝ) / n) t
  have hG_int : ∀ n, Integrable (G n) := by
    intro n
    by_cases hn : n = 0
    · simp only [G, hn, ↓reduceIte]; exact integrable_zero _ _ _
    · simp only [G, hn, ↓reduceIte]; exact (integrable_K c _ hc (hpos n hn)).const_mul _
  have hG_norm : ∀ n, ∫ t, ‖G n t‖ = if n = 0 then 0 else ‖a n‖ * (((N : ℝ) / n) ^ c * C) := by
    intro n
    by_cases hn : n = 0
    · simp [G, hn]
    · simp only [G, hn, ↓reduceIte, norm_mul]
      rw [integral_const_mul, integral_norm_K c _ (hpos n hn)]
  have hsum : Summable fun n => ∫ t, ‖G n t‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
      (fun n => ?_) (ha.mul_left ((N : ℝ) ^ c * C))
    rw [hG_norm]
    split_ifs with hn
    · have : 0 ≤ ‖a n‖ / (n : ℝ) ^ c := div_nonneg (norm_nonneg _) (by positivity)
      positivity
    · rw [Real.div_rpow hN0.le (Nat.cast_nonneg n)]
      apply le_of_eq
      ring
  have hfun : (fun t : ℝ => LSeries a ((c : ℂ) + t * I) * (N : ℂ) ^ ((c : ℂ) + t * I)
        / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))) = fun t => ∑' n, G n t := by
    funext t
    rw [mul_div_assoc, LSeries, ← tsum_mul_right]
    congr 1
    funext n
    exact term_mul_eq a c t N n hN
  have hGint : ∀ n, ∫ t, G n t = if n = 0 then 0 else
      a n * (2 * Real.pi * ((if 1 ≤ (N : ℝ) / n then 1 - 1 / ((N : ℝ) / n) else 0 : ℝ) : ℂ)) := by
    intro n
    by_cases hn : n = 0
    · simp [G, hn]
    · simp only [G, hn, ↓reduceIte]
      rw [integral_const_mul]
      unfold K
      rw [perron_kernel _ c (hpos n hn) hc]
  rw [hfun, ← integral_tsum_of_summable_integral_norm hG_int hsum]
  simp_rw [hGint]
  rw [tsum_eq_sum (s := Finset.Ioo 0 N), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Ioo] at hn
    have hn0 : n ≠ 0 := by omega
    have hle : 1 ≤ (N : ℝ) / n := by
      rw [one_le_div (Nat.cast_pos.2 (by omega))]; exact_mod_cast hn.2.le
    simp only [hn0, hle, ↓reduceIte]
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
    have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
    have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    push_cast
    field_simp
  · intro n hn
    rw [Finset.mem_Ioo] at hn
    by_cases hn0 : n = 0
    · simp [hn0]
    · simp only [hn0, ↓reduceIte]
      have hnN : N ≤ n := by omega
      rcases eq_or_lt_of_le hnN with h | h
      · subst h
        have hNc : ((N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn0
        simp [div_self (show (N : ℝ) ≠ 0 by exact_mod_cast hn0)]
      · have hlt : ¬ 1 ≤ (N : ℝ) / n := by
          rw [not_le, div_lt_one (Nat.cast_pos.2 (by omega))]; exact_mod_cast h
        simp [hlt]
end Erdos985.Analytic.PerronKernel

-- Source https://raw.githubusercontent.com/senamakel/erdos-985/9538edb73dc72c8fdc04b4e0df076c8930ee2fba/Erdos985/Analytic/Perron/Bounds.lean

/-!
# Pointwise and integral bounds for the rational Perron kernels on `Re s = c`
-/

open Complex MeasureTheory Set Filter Topology

namespace Erdos985.Analytic.PerronAux

lemma integrable_one_add_abs_rpow {r : ℝ} (hr : 1 < r) (v : ℝ) :
    Integrable fun t : ℝ => (1 + |t - v|) ^ (-r) := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := r) (by simpa using hr)
  simpa [Real.norm_eq_abs] using h.comp_sub_right v

end Erdos985.Analytic.PerronAux
section
open Filter Real
open scoped Nat Topology

namespace OMA.OeisA070548

private lemma zetaFractionalTailMeasurable : ∀ s : ℂ,
    MeasureTheory.AEStronglyMeasurable
      (fun t : ℝ => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) := by
  intro s
  have h1 : Measurable (fun t : ℝ => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (measurable_id.sub (measurable_from_top.comp Nat.floor_mono.measurable))
  have h2 : Measurable (fun t : ℝ => Complex.exp ((Real.log t : ℂ) * -(s + 1))) :=
    Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp Real.measurable_log).mul_const (-(s + 1)))
  have h_ae : (fun t : ℝ => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * Complex.exp ((Real.log t : ℂ) * -(s + 1)))
      =ᵐ[MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))]
      (fun t : ℝ => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht0)
    rw [Complex.cpow_def_of_ne_zero ht_ne, Complex.ofReal_log (le_of_lt ht0)]
  exact (h1.mul h2).aestronglyMeasurable.congr h_ae

private lemma zetaFractionalTailIntegrable : ∀ {s : ℂ}, 1 / 4 < s.re →
    MeasureTheory.IntegrableOn
      (fun t : ℝ => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      (Set.Ioi (1 : ℝ)) := by
  intro s hs
  have h_dom : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-5 / 4 : ℝ)) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : (-5 / 4 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)
  refine h_dom.mono' (zetaFractionalTailMeasurable s) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
  have ht1 : 1 < t := ht
  have ht0 : 0 < t := by linarith
  have h_floor_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (le_of_lt ht0)
  have h_lt_floor : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
  have h_norm1 : ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have h_norm2 : ‖(t : ℂ) ^ (-(s + 1))‖ ≤ t ^ (-5 / 4 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have h_re : (-(s + 1)).re ≤ -5 / 4 := by
      simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
      linarith
    exact Real.rpow_le_rpow_of_exponent_le (le_of_lt ht1) h_re
  calc ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖
    _ = ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)‖ * ‖(t : ℂ) ^ (-(s + 1))‖ := norm_mul _ _
    _ ≤ 1 * t ^ (-5 / 4 : ℝ) := mul_le_mul h_norm1 h_norm2 (norm_nonneg _) zero_le_one
    _ = t ^ (-5 / 4 : ℝ) := one_mul _

private lemma zetaEulerMaclaurinRight : ∀ {s : ℂ}, 1 < s.re →
    (s - 1) * riemannZeta s - s =
      -s * (s - 1) * ∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  intro s hs
  have h_bigO : (fun n : ℕ => ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards with n
    simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one,
      Real.rpow_one, one_mul, le_refl]
  have h_ls := LSeries_eq_mul_integral_of_nonneg (fun _ : ℕ => (1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1) hs h_bigO (fun _ => by norm_num)
  have h_lhs : LSeries (fun _ : ℕ => ((1 : ℝ) : ℂ)) s = riemannZeta s := by
    have h_f1 : (fun _ : ℕ => ((1 : ℝ) : ℂ)) = 1 := by
      ext n
      simp
    rw [h_f1, LSeries_one_eq_riemannZeta hs]
  rw [h_lhs] at h_ls
  have h_t_pow : ∀ t ∈ Set.Ioi (1 : ℝ),
      (t : ℂ) * (t : ℂ) ^ (-(s + 1)) = (t : ℂ) ^ (-s) := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [Set.mem_Ioi.mp ht])
    calc (t : ℂ) * (t : ℂ) ^ (-(s + 1))
      _ = (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (-(s + 1)) := by rw [Complex.cpow_one]
      _ = (t : ℂ) ^ ((1 : ℂ) + -(s + 1)) := (Complex.cpow_add _ _ ht0).symm
      _ = (t : ℂ) ^ (-s) := by congr 1; ring
  have h_neg_s_re : (-s).re < -1 := by
    rw [Complex.neg_re]
    linarith
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have : (s - 1).re = 0 := by rw [h, Complex.zero_re]
    rw [Complex.sub_re, Complex.one_re] at this
    linarith
  have h_int_t_val : ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) * (t : ℂ) ^ (-(s + 1)) = 1 / (s - 1) := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi h_t_pow]
    rw [integral_Ioi_cpow_of_lt h_neg_s_re (by norm_num : (0 : ℝ) < 1)]
    simp only [Complex.ofReal_one, Complex.one_cpow]
    have h_neg_eq : -s + 1 = -(s - 1) := by ring
    rw [h_neg_eq, neg_div_neg_eq]
  have h_int_t : MeasureTheory.IntegrableOn
      (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_cpow_of_lt h_neg_s_re (by norm_num : (0 : ℝ) < 1)).congr_fun
      (fun t ht => (h_t_pow t ht).symm) measurableSet_Ioi
  have h_int_frac : MeasureTheory.IntegrableOn
      (fun t : ℝ => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) :=
    zetaFractionalTailIntegrable (by linarith)
  have h_fun_eq :
      (fun t : ℝ => (∑ _k ∈ Finset.Icc 1 ⌊t⌋₊, ((1 : ℝ) : ℂ)) * (t : ℂ) ^ (-(s + 1))) =
      (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-(s + 1)) -
        ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
    ext t
    simp only [Complex.ofReal_one, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right,
      nsmul_eq_mul, mul_one, Complex.ofReal_sub, Complex.ofReal_natCast]
    ring
  rw [h_fun_eq, MeasureTheory.integral_sub h_int_t h_int_frac, h_int_t_val] at h_ls
  have h_inv : (s - 1) * (1 / (s - 1)) = 1 := mul_one_div_cancel hs1
  calc (s - 1) * riemannZeta s - s
    _ = (s - 1) * (s * (1 / (s - 1) -
        ∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))) - s := by
      rw [h_ls]
    _ = s * ((s - 1) * (1 / (s - 1))) - s -
        s * (s - 1) * ∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
      ring
    _ = -s * (s - 1) * ∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
      rw [h_inv]
      ring

private lemma zetaFractionalMellinDifferentiable :
    DifferentiableOn ℂ
      (fun s : ℂ => ∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      {s : ℂ | 1 / 4 < s.re} := by
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))
  let U : Set ℂ := {s : ℂ | 1 / 4 < s.re}
  let F : ℂ → ℝ → ℂ := fun s t => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))
  let F' : ℂ → ℝ → ℂ := fun s t =>
    ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * ((t : ℂ) ^ (-(s + 1)) * Complex.log (t : ℂ) * (-1))
  let bound : ℝ → ℝ := fun t => 8 * t ^ (-9 / 8 : ℝ)
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  intro s₀ hs₀
  have hU_nhds : U ∈ nhds s₀ := hU_open.mem_nhds hs₀
  have hF_meas : ∀ᶠ s in nhds s₀, MeasureTheory.AEStronglyMeasurable (F s) μ :=
    Filter.Eventually.of_forall zetaFractionalTailMeasurable
  have hF_int : MeasureTheory.Integrable (F s₀) μ := zetaFractionalTailIntegrable hs₀
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' s₀) μ := by
    have h_log : Measurable (fun t : ℝ => (Real.log t : ℂ) * (-1 : ℂ)) :=
      (Complex.continuous_ofReal.measurable.comp Real.measurable_log).mul_const (-1 : ℂ)
    have h_ae : (fun t : ℝ => F s₀ t * ((Real.log t : ℂ) * (-1 : ℂ))) =ᵐ[μ] F' s₀ := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
      dsimp [F, F']
      rw [Complex.ofReal_log (le_of_lt ht0)]
      ring
    exact ((zetaFractionalTailMeasurable s₀).mul h_log.aestronglyMeasurable).congr h_ae
  have h_bound : ∀ᵐ t ∂μ, ∀ s ∈ U, ‖F' s t‖ ≤ bound t := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht s hs
    have ht1 : 1 < t := ht
    have ht0 : 0 < t := by linarith
    have h_floor_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (le_of_lt ht0)
    have h_lt_floor : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
    have h_norm1 : ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    have h_norm2 : ‖(t : ℂ) ^ (-(s + 1))‖ ≤ t ^ (-5 / 4 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      have h_re : (-(s + 1)).re ≤ -5 / 4 := by
        have : 1 / 4 < s.re := hs
        simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
        linarith
      exact Real.rpow_le_rpow_of_exponent_le (le_of_lt ht1) h_re
    have h_log_nonneg : 0 ≤ Real.log t := Real.log_nonneg (le_of_lt ht1)
    have h_log_bound : Real.log t ≤ 8 * t ^ (1 / 8 : ℝ) := by
      have h_rpow_pos : 0 < t ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos ht0 (1 / 8)
      have h_log_rpow : Real.log (t ^ (1 / 8 : ℝ)) = (1 / 8 : ℝ) * Real.log t :=
        Real.log_rpow ht0 (1 / 8)
      have h_log_le : Real.log (t ^ (1 / 8 : ℝ)) ≤ t ^ (1 / 8 : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos h_rpow_pos
      linarith
    have h_norm3 : ‖Complex.log (t : ℂ)‖ ≤ 8 * t ^ (1 / 8 : ℝ) := by
      rw [← Complex.ofReal_log (le_of_lt ht0), Complex.norm_real, Real.norm_of_nonneg h_log_nonneg]
      exact h_log_bound
    have h_prod : ‖(t : ℂ) ^ (-(s + 1))‖ * ‖Complex.log (t : ℂ)‖ ≤
        t ^ (-5 / 4 : ℝ) * (8 * t ^ (1 / 8 : ℝ)) :=
      mul_le_mul h_norm2 h_norm3 (norm_nonneg _) (Real.rpow_nonneg (le_of_lt ht0) _)
    calc ‖F' s t‖
      _ = ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)‖ * (‖(t : ℂ) ^ (-(s + 1))‖ * ‖Complex.log (t : ℂ)‖ * ‖(-1 : ℂ)‖) := by
        dsimp [F']
        rw [norm_mul, norm_mul, norm_mul]
      _ = ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)‖ * (‖(t : ℂ) ^ (-(s + 1))‖ * ‖Complex.log (t : ℂ)‖) := by
        rw [norm_neg, norm_one, mul_one]
      _ ≤ 1 * (t ^ (-5 / 4 : ℝ) * (8 * t ^ (1 / 8 : ℝ))) :=
        mul_le_mul h_norm1 h_prod (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
      _ = 8 * (t ^ (-5 / 4 : ℝ) * t ^ (1 / 8 : ℝ)) := by ring
      _ = 8 * t ^ (-9 / 8 : ℝ) := by
        rw [← Real.rpow_add ht0]
        norm_num
  have h_bound_int : MeasureTheory.Integrable bound μ :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-9 / 8 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)).const_mul 8
  have h_deriv : ∀ᵐ t ∂μ, ∀ s ∈ U, HasDerivAt (fun w => F w t) (F' s t) s := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht s _hs
    have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht0)
    have hd1 : HasDerivAt (fun w : ℂ => -(w + 1)) (-1) s :=
      ((hasDerivAt_id s).add_const (1 : ℂ)).neg
    have hd2 : HasDerivAt (fun w : ℂ => (t : ℂ) ^ (-(w + 1)))
        ((t : ℂ) ^ (-(s + 1)) * Complex.log (t : ℂ) * (-1)) s :=
      hd1.const_cpow (Or.inl ht_ne)
    exact hd2.const_mul ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)
  have h_main := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hU_nhds hF_meas hF_int hF'_meas h_bound h_bound_int h_deriv).2
  exact h_main.differentiableAt.differentiableWithinAt

private lemma zetaPoleRemovedDifferentiable :
    Differentiable ℂ (fun s : ℂ => if s = 1 then (1 : ℂ) else (s - 1) * riemannZeta s) := by
  rw [← differentiableOn_univ]
  apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (c := 1) Filter.univ_mem).mp
  constructor
  · intro s hs
    have hs1 : s ≠ 1 := hs.2
    have h_diff : DifferentiableAt ℂ (fun w : ℂ => (w - 1) * riemannZeta w) s :=
      ((differentiableAt_id.sub (differentiableAt_const 1)).mul (differentiableAt_riemannZeta hs1))
    have h_eq : (fun w : ℂ => if w = 1 then (1 : ℂ) else (w - 1) * riemannZeta w) =ᶠ[nhds s]
        (fun w : ℂ => (w - 1) * riemannZeta w) := by
      filter_upwards [isOpen_ne.mem_nhds hs1] with w hw
      exact if_neg hw
    exact (h_eq.differentiableAt_iff.mpr h_diff).differentiableWithinAt
  · rw [← continuousWithinAt_compl_self]
    have h_tendsto : Tendsto (fun w : ℂ => (w - 1) * riemannZeta w) (nhdsWithin 1 {1}ᶜ) (nhds 1) :=
      riemannZeta_residue_one
    have h_eq : (fun w : ℂ => (w - 1) * riemannZeta w) =ᶠ[nhdsWithin 1 {1}ᶜ]
        (fun w : ℂ => if w = 1 then (1 : ℂ) else (w - 1) * riemannZeta w) := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (if_neg (Set.mem_compl_singleton_iff.mp hw)).symm
    have h1 : (if (1 : ℂ) = 1 then (1 : ℂ) else (1 - 1) * riemannZeta 1) = 1 := if_pos rfl
    rw [ContinuousWithinAt, h1]
    exact h_tendsto.congr' h_eq

private lemma zetaFractionalMellinBound : ∀ {s : ℂ}, 1 / 2 ≤ s.re →
    ‖∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤ 2 := by
  intro s hs
  let F : ℝ → ℂ := fun t => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))
  have h_norm_int : ‖∫ t in Set.Ioi (1 : ℝ), F t‖ ≤ ∫ t in Set.Ioi (1 : ℝ), ‖F t‖ :=
    MeasureTheory.norm_integral_le_integral_norm F
  have h_ae : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))),
      ‖F t‖ ≤ t ^ (-3 / 2 : ℝ) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := ht
    have ht0 : 0 < t := by linarith
    have h_floor_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (le_of_lt ht0)
    have h_lt_floor : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
    have h_frac_nonneg : 0 ≤ t - (⌊t⌋₊ : ℝ) := by linarith
    have h_frac_le : t - (⌊t⌋₊ : ℝ) ≤ 1 := by linarith
    have h_norm1 : ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg h_frac_nonneg]
      exact h_frac_le
    have h_norm2 : ‖(t : ℂ) ^ (-(s + 1))‖ ≤ t ^ (-3 / 2 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      have h_re : (-(s + 1)).re ≤ -3 / 2 := by
        simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
        linarith
      exact Real.rpow_le_rpow_of_exponent_le (le_of_lt ht1) h_re
    calc ‖F t‖
      _ = ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)‖ * ‖(t : ℂ) ^ (-(s + 1))‖ := norm_mul _ _
      _ ≤ 1 * t ^ (-3 / 2 : ℝ) := mul_le_mul h_norm1 h_norm2 (norm_nonneg _) zero_le_one
      _ = t ^ (-3 / 2 : ℝ) := one_mul _
  have h_int : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-3 / 2 : ℝ)) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)
  have h_mono : ∫ t in Set.Ioi (1 : ℝ), ‖F t‖ ≤ ∫ t in Set.Ioi (1 : ℝ), t ^ (-3 / 2 : ℝ) :=
    MeasureTheory.integral_mono_of_nonneg
      (Filter.Eventually.of_forall (fun t => norm_nonneg (F t))) h_int h_ae
  have h_eval : ∫ t in Set.Ioi (1 : ℝ), t ^ (-3 / 2 : ℝ) = 2 := by
    rw [integral_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)]
    norm_num
  linarith

theorem riemannZeta_norm_le_on_half_plane : ∀ {s : ℂ}, 1 / 2 ≤ s.re → s ≠ 1 →
      ‖riemannZeta s‖ ≤ 1 / ‖s - 1‖ + 2 * ‖s‖ + 1 :=
by
  intro s hs_re hs1
  let U : Set ℂ := {w : ℂ | 1 / 4 < w.re}
  let J : ℂ → ℂ := fun w => ∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))
  let h : ℂ → ℂ := fun w => if w = 1 then (1 : ℂ) else (w - 1) * riemannZeta w
  let L : ℂ → ℂ := fun w => h w - w
  let R : ℂ → ℂ := fun w => -w * (w - 1) * J w
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := convex_halfSpace_gt Complex.reCLM.isLinear (1 / 4)
  have hU_pre : IsPreconnected U := hU_conv.isPreconnected
  have hL_diff : Differentiable ℂ L := zetaPoleRemovedDifferentiable.sub differentiable_id
  have hL_an : AnalyticOnNhd ℂ L U := hL_diff.differentiableOn.analyticOnNhd hU_open
  have hR_diff : DifferentiableOn ℂ R U :=
    ((differentiableOn_id.neg.mul (differentiableOn_id.sub (differentiableOn_const 1))).mul
      zetaFractionalMellinDifferentiable)
  have hR_an : AnalyticOnNhd ℂ R U := hR_diff.analyticOnNhd hU_open
  have h2_mem : (2 : ℂ) ∈ U := by
    simp only [U, Set.mem_setOf_eq]
    norm_num
  have h_ev : L =ᶠ[nhds (2 : ℂ)] R := by
    have hV_open : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2_V : (2 : ℂ) ∈ {w : ℂ | 1 < w.re} := by
      simp only [Set.mem_setOf_eq]
      norm_num
    filter_upwards [hV_open.mem_nhds h2_V] with w hw
    have hw1 : w ≠ 1 := by
      intro h_eq
      rw [h_eq, Complex.one_re] at hw
      exact lt_irrefl 1 hw
    dsimp [L, R, h, J]
    rw [if_neg hw1]
    exact zetaEulerMaclaurinRight hw
  have h_eqOn : Set.EqOn L R U :=
    hL_an.eqOn_of_preconnected_of_eventuallyEq hR_an hU_pre h2_mem h_ev
  have hs_U : s ∈ U := by
    simp only [U, Set.mem_setOf_eq]
    linarith
  have h_LR : L s = R s := h_eqOn hs_U
  dsimp [L, R, h] at h_LR
  rw [if_neg hs1] at h_LR
  have hs_sub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have h_zeta_eq : riemannZeta s = 1 / (s - 1) - s * J s + 1 := by
    apply mul_left_cancel₀ hs_sub
    calc (s - 1) * riemannZeta s
      _ = -s * (s - 1) * J s + s := eq_add_of_sub_eq h_LR
      _ = (s - 1) * (1 / (s - 1) - s * J s + 1) := by
        linear_combination -mul_one_div_cancel hs_sub
  have hJ_bound : ‖J s‖ ≤ 2 := zetaFractionalMellinBound hs_re
  have h_tri1 : ‖1 / (s - 1) - s * J s + 1‖ ≤ ‖1 / (s - 1) - s * J s‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
  have h_tri2 : ‖1 / (s - 1) - s * J s‖ ≤ ‖1 / (s - 1)‖ + ‖s * J s‖ := norm_sub_le _ _
  rw [norm_div, norm_one, norm_mul] at h_tri2
  rw [norm_one] at h_tri1
  rw [h_zeta_eq]
  nlinarith [norm_nonneg s]

end OMA.OeisA070548
end

-- Source https://raw.githubusercontent.com/senamakel/lindelof-rh/9165bfeceeed8b3638ed4928e32e58d7d8c58b30/Lindelof/RH.lean

/-!
# Step 1: RH in usable forms

* `riemannZeta_ne_zero_of_RH`, `riemannZeta₁_ne_zero_of_RH`: no zeros right of the critical line.
* `xiZeta_zero_re_of_RH`: every zero of `ξ` lies on the critical line.
-/

namespace Lindelof

open Complex
/-- RH: `ζ` has no zeros with `Re s > 1/2` (other than the junk value at the pole). -/
theorem riemannZeta_ne_zero_of_RH (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re)
    (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  intro h
  have htriv : ¬∃ n : ℕ, s = -2 * (n + 1) := by
    rintro ⟨n, rfl⟩
    simp at hs
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have := hRH s h htriv hs1
  linarith
/-- RH: the entire function `ζ₁(s) = (s - 1) ζ(s)` has no zeros with `Re s > 1/2`. -/
theorem riemannZeta₁_ne_zero_of_RH (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) :
    riemannZeta₁ s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst hs1; simp [riemannZeta₁_one]
  · intro h
    apply riemannZeta_ne_zero_of_RH hRH hs hs1
    rw [riemannZeta_eq_inv_sub_mul hs1, h, mul_zero]
end Lindelof
-- Source https://raw.githubusercontent.com/senamakel/lindelof-rh/9165bfeceeed8b3638ed4928e32e58d7d8c58b30/Lindelof/LogZeta.lean

/-!
# Step 5: a logarithm of `ζ₁(s) / (s + 1)` on `Re s > 1/2`
`ζ₁(s) / (s + 1) = ζ(s) (s - 1)/(s + 1)` is holomorphic and, under RH, nonvanishing on the
half-plane; the half-plane is simply connected, so it has a holomorphic logarithm. Normalized
against the Euler product, that logarithm is bounded on `2 ≤ σ ≤ 5`. (Dividing by `s + 1`
removes the `log (s - 1)` growth, which would otherwise spoil the three-lines step.)
-/

namespace Lindelof

open Complex Set Filter Topology ArithmeticFunction
/-- The half-plane `Re s > 1/2`. -/
def halfPlane : Set ℂ := {s | 1 / 2 < s.re}

/-- The function whose logarithm we take: `ζ₁(s) / (s + 1)`. -/
noncomputable def zetaQ (s : ℂ) : ℂ := riemannZeta₁ s / (s + 1)
/-- Two distinct solutions of `exp z = 1` are at least `2π` apart. -/
lemma two_pi_le_norm_sub_of_exp_eq_one {z w : ℂ} (hz : exp z = 1) (hw : exp w = 1)
    (hne : z ≠ w) : 2 * Real.pi ≤ ‖z - w‖ := by
  have h : exp (z - w) = 1 := by rw [exp_sub, hz, hw, div_one]
  obtain ⟨n, hn⟩ := exp_eq_one_iff.mp h
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hne (sub_eq_zero.mp (by simpa using hn))
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
  rw [hn, norm_mul, norm_intCast, norm_mul, norm_mul, norm_I, mul_one, norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_ofNat]
  nlinarith [Real.pi_pos]
/-- The solution set of `exp z = 1` is discrete. -/
lemma isDiscrete_exp_eq_one : IsDiscrete {z : ℂ | exp z = 1} :=
  ⟨DiscreteTopology.of_forall_le_dist (r := 2 * Real.pi) (by positivity) fun a b hab => by
    show 2 * Real.pi ≤ dist a b
    rw [Subtype.dist_eq, dist_eq_norm]
    exact two_pi_le_norm_sub_of_exp_eq_one a.2 b.2 (Subtype.coe_injective.ne hab)⟩
/-- Two continuous logarithms of the same function on a preconnected set differ by a
constant. -/
lemma sub_eq_sub_of_exp_eq {U : Set ℂ} (hU : IsPreconnected U) {f g : ℂ → ℂ}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) (h : ∀ s ∈ U, exp (f s) = exp (g s))
    {x y : ℂ} (hx : x ∈ U) (hy : y ∈ U) : f x - g x = f y - g y :=
  hU.constant_of_mapsTo isDiscrete_exp_eq_one (hf.sub hg)
    (fun s hs => by simp [exp_sub, h s hs]) hx hy
/-- A continuous logarithm of a holomorphic function on an open set is holomorphic. -/
lemma differentiableOn_of_exp_eq {U : Set ℂ} (hU : IsOpen U) {g M : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g U) (hM : ContinuousOn M U) (h : ∀ s ∈ U, exp (M s) = g s) :
    DifferentiableOn ℂ M U := by
  intro s₀ hs₀
  have hg0 : g s₀ ≠ 0 := by rw [← h s₀ hs₀]; exact exp_ne_zero _
  have hgd : ∀ s ∈ U, DifferentiableAt ℂ g s := fun s hs => hg.differentiableAt (hU.mem_nhds hs)
  have hcont : ContinuousAt (fun s => g s / g s₀) s₀ := (hgd s₀ hs₀).continuousAt.div_const _
  have hball : Metric.ball (1 : ℂ) 1 ∈ 𝓝 (g s₀ / g s₀) := by
    rw [div_self hg0]; exact Metric.ball_mem_nhds _ one_pos
  have hev : ∀ᶠ s in 𝓝 s₀, s ∈ U ∧ g s / g s₀ ∈ Metric.ball (1 : ℂ) 1 :=
    (hU.eventually_mem hs₀).and (hcont.preimage_mem_nhds hball)
  obtain ⟨ε, hε, hB⟩ := Metric.eventually_nhds_iff_ball.mp hev
  have hslit : ∀ s ∈ Metric.ball s₀ ε, g s / g s₀ ∈ slitPlane := by
    intro s hs
    have h1 := (hB s hs).2
    rw [Metric.mem_ball, dist_eq_norm] at h1
    refine mem_slitPlane_iff.mpr (Or.inl ?_)
    have := (abs_re_le_norm (g s / g s₀ - 1)).trans_lt h1
    rw [sub_re, one_re] at this
    linarith [neg_abs_le ((g s / g s₀).re - 1)]
  set L : ℂ → ℂ := fun s => log (g s / g s₀) + M s₀ with hL
  have hLd : ∀ s ∈ Metric.ball s₀ ε, DifferentiableAt ℂ L s := fun s hs =>
    (((hgd s (hB s hs).1).div_const _).clog (hslit s hs)).add_const _
  have hLc : ContinuousOn L (Metric.ball s₀ ε) := fun s hs =>
    (hLd s hs).continuousAt.continuousWithinAt
  have hMc : ContinuousOn M (Metric.ball s₀ ε) :=
    hM.mono fun s hs => (hB s hs).1
  have hexp : ∀ s ∈ Metric.ball s₀ ε, exp (M s) = exp (L s) := by
    intro s hs
    rw [hL, exp_add, exp_log ((div_ne_zero_iff.mpr ⟨?_, hg0⟩)), h s (hB s hs).1, h s₀ hs₀,
      div_mul_cancel₀ _ hg0]
    rw [← h s (hB s hs).1]; exact exp_ne_zero _
  have hs₀B : s₀ ∈ Metric.ball s₀ ε := Metric.mem_ball_self hε
  have heq : ∀ s ∈ Metric.ball s₀ ε, M s = L s := by
    intro s hs
    have := sub_eq_sub_of_exp_eq (convex_ball s₀ ε).isPreconnected hMc hLc hexp hs hs₀B
    simp only [hL, div_self hg0, log_one, zero_add, sub_self] at this
    exact sub_eq_zero.mp this
  have hevEq : M =ᶠ[𝓝 s₀] L :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds s₀ hε) heq
  exact ((hLd s₀ hs₀B).congr_of_eventuallyEq hevEq).differentiableWithinAt
/-- The coefficients `Λ(n) / log n` of `log ζ`. -/
noncomputable def logZetaCoeff : ℕ → ℂ := fun n ↦ Λ n / Real.log n

lemma norm_logZetaCoeff_le (n : ℕ) : ‖logZetaCoeff n‖ ≤ 1 := by
  simp only [logZetaCoeff, norm_div, norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg vonMangoldt_nonneg, abs_of_nonneg (Real.log_natCast_nonneg n)]
  exact div_le_one_of_le₀ vonMangoldt_le_log (Real.log_natCast_nonneg n)
lemma LSeriesSummable_logZetaCoeff {s : ℂ} (hs : 1 < s.re) : LSeriesSummable logZetaCoeff s :=
  LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => norm_logZetaCoeff_le n) hs
lemma continuousOn_LSeries_logZetaCoeff :
    ContinuousOn (LSeries logZetaCoeff) {s | 1 < s.re} := by
  refine (LSeries_differentiableOn logZetaCoeff).continuousOn.mono fun s (hs : 1 < s.re) => ?_
  show LSeries.abscissaOfAbsConv logZetaCoeff < s.re
  refine lt_of_le_of_lt ?_ (EReal.coe_lt_coe_iff.mpr hs)
  exact LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
    LSeriesSummable_logZetaCoeff (by simpa using hy)
lemma norm_LSeries_logZetaCoeff_le {s : ℂ} (hs : 2 ≤ s.re) :
    ‖LSeries logZetaCoeff s‖ ≤ ∑' n, ‖LSeries.term logZetaCoeff 2 n‖ := by
  have h2 : Summable (LSeries.term logZetaCoeff 2) :=
    LSeriesSummable_logZetaCoeff (by norm_num)
  have hs' : Summable (LSeries.term logZetaCoeff s) :=
    LSeriesSummable_logZetaCoeff (by linarith)
  have hpoint (n : ℕ) : ‖LSeries.term logZetaCoeff s n‖ ≤ ‖LSeries.term logZetaCoeff 2 n‖ :=
    LSeries.norm_term_le_of_re_le_re logZetaCoeff (s := 2) (s' := s) (by simpa using hs) n
  have hsum := hs'.norm.tsum_le_tsum hpoint h2.norm
  unfold LSeries
  exact (norm_tsum_le_tsum_norm hs'.norm).trans hsum
/-- The logarithm of `(s - 1)/(s + 1)` used for normalization is bounded on `σ ≥ 2`. -/
lemma norm_log_sub_log_le {s : ℂ} (hs : 2 ≤ s.re) :
    ‖log (s - 1) - log (s + 1)‖ ≤ Real.log 3 + 2 * Real.pi := by
  refine (norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
  · rw [sub_re, log_re, log_re]
    set a := ‖s - 1‖
    set b := ‖s + 1‖
    have ha : 1 ≤ a := by
      have := re_le_norm (s - 1); rw [sub_re, one_re] at this; linarith
    have hb : 1 ≤ b := by
      have := re_le_norm (s + 1); rw [add_re, one_re] at this; linarith
    have hab : b ≤ a + 2 := by
      have := norm_add_le (s - 1) 2; rw [show s - 1 + 2 = s + 1 by ring] at this
      simpa using this
    have hba : a ≤ b + 2 := by
      have := norm_sub_le (s + 1) 2; rw [show s + 1 - 2 = s - 1 by ring] at this
      simpa using this
    have h1 : Real.log b ≤ Real.log 3 + Real.log a := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by positivity) (by linarith)
    have h2 : Real.log a ≤ Real.log 3 + Real.log b := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by positivity) (by linarith)
    rw [abs_le]; constructor <;> linarith
  · rw [sub_im, log_im, log_im]
    have := abs_arg_le_pi (s - 1)
    have := abs_arg_le_pi (s + 1)
    rw [abs_le] at *
    constructor <;> linarith
theorem exists_log_zetaQ (hRH : RiemannHypothesis) :
    ∃ M : ℂ → ℂ, DifferentiableOn ℂ M halfPlane ∧
      (∀ s ∈ halfPlane, exp (M s) = zetaQ s) ∧
      ∃ C : ℝ, ∀ s : ℂ, 2 ≤ s.re → s.re ≤ 5 → ‖M s‖ ≤ C := by
  have hne1 : ∀ s ∈ halfPlane, s + 1 ≠ 0 := by
    intro s (hs : 1 / 2 < s.re) h
    have := congrArg re h; simp at this; linarith
  have hzd : DifferentiableOn ℂ zetaQ halfPlane :=
    differentiable_riemannZeta₁.differentiableOn.div
      (differentiableOn_id.add_const 1) hne1
  have hz0 : ∀ s ∈ halfPlane, zetaQ s ≠ 0 := fun s hs =>
    div_ne_zero (riemannZeta₁_ne_zero_of_RH hRH hs) (hne1 s hs)
  have hopen : IsOpen halfPlane := isOpen_lt continuous_const continuous_re
  have hsc : IsSimplyConnected halfPlane := by
    have : ContractibleSpace halfPlane := (convex_halfSpace_re_gt (1 / 2 : ℝ)).contractibleSpace
      ⟨2, show (1 / 2 : ℝ) < (2 : ℂ).re by norm_num⟩
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨M₀, hM₀c, hM₀e⟩ := exists_continuousOn_eqOn_exp_comp hsc hopen hzd.continuousOn
    (by rintro ⟨s, hs, h0⟩; exact hz0 s hs h0)
  have hM₀e' : ∀ s ∈ halfPlane, exp (M₀ s) = zetaQ s := fun s hs => hM₀e hs
  -- the Euler-product logarithm on `σ > 1`
  set V : Set ℂ := {s | 1 < s.re} with hV
  let G : ℂ → ℂ := fun s => log (s - 1) - log (s + 1) + LSeries logZetaCoeff s
  have hVH : V ⊆ halfPlane := fun s (hs : 1 < s.re) =>
    show 1 / 2 < s.re by linarith
  have hGc : ContinuousOn G V := by
    refine ContinuousOn.add (ContinuousOn.sub ?_ ?_) continuousOn_LSeries_logZetaCoeff
    · exact (continuousOn_id.sub continuousOn_const).clog fun s (hs : 1 < s.re) =>
        mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
    · exact (continuousOn_id.add continuousOn_const).clog fun s (hs : 1 < s.re) =>
        mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
  have hGe : ∀ s ∈ V, exp (M₀ s) = exp (G s) := by
    intro s (hs : 1 < s.re)
    have hs1 : s ≠ 1 := by rintro rfl; simp at hs
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hs2 : s + 1 ≠ 0 := hne1 s (hVH hs)
    rw [hM₀e' s (hVH hs)]
    simp only [G, exp_add, exp_sub, exp_log hs1', exp_log hs2]
    rw [show LSeries logZetaCoeff s = LSeries (fun n : ℕ ↦ (Λ n / Real.log n : ℂ)) s from rfl,
      riemannZeta_eq_exp_LSeries hs, riemannZeta_eq_inv_sub_mul hs1, zetaQ]
    field_simp
  have h2V : (2 : ℂ) ∈ V := show (1 : ℝ) < (2 : ℂ).re by norm_num
  set c := M₀ 2 - G 2 with hc
  have hconst : ∀ s ∈ V, M₀ s - G s = c := fun s hs =>
    sub_eq_sub_of_exp_eq (convex_halfSpace_re_gt (1 : ℝ)).isPreconnected
      (hM₀c.mono hVH) hGc hGe hs h2V
  have hc1 : exp c = 1 := by
    rw [hc, exp_sub, hGe 2 h2V, div_self (exp_ne_zero _)]
  refine ⟨fun s => M₀ s - c, ?_, ?_, ?_⟩
  · exact (differentiableOn_of_exp_eq hopen hzd hM₀c hM₀e').sub_const c
  · intro s hs
    simp only [exp_sub, hc1, div_one, hM₀e' s hs]
  · refine ⟨Real.log 3 + 2 * Real.pi + ∑' n, ‖LSeries.term logZetaCoeff 2 n‖, ?_⟩
    intro s hs _
    have hsV : s ∈ V := show 1 < s.re by linarith
    have : M₀ s - c = G s := by rw [← hconst s hsV]; ring
    show ‖M₀ s - c‖ ≤ _
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add (norm_log_sub_log_le hs)
      (norm_LSeries_logZetaCoeff_le hs))
end Lindelof

-- Source https://raw.githubusercontent.com/senamakel/lindelof-rh/9165bfeceeed8b3638ed4928e32e58d7d8c58b30/Lindelof/BorelCaratheodory.lean

/-!
# Step 6: Borel–Carathéodory gives `‖M s‖ ≪_δ log (|t| + 2)` on `σ ≥ 1/2 + δ`

`Re M = log |zetaQ| ≤ C log (|t| + 2)` by `norm_zeta_le_poly`; apply
`Complex.borelCaratheodory` on discs centred at `5/2 + it` of radius `2 - δ/2`.
-/

namespace Lindelof

open Complex Metric
/-- `zetaQ` is continuous on `Re s > -1`. -/
theorem continuousOn_zetaQ : ContinuousOn zetaQ {s : ℂ | -1 < s.re} := by
  intro s hs
  apply ContinuousAt.continuousWithinAt
  apply (differentiable_riemannZeta₁.continuous.continuousAt).div (by fun_prop)
  intro h
  have := congrArg Complex.re h
  simp at this
  simp only [Set.mem_ofPred_eq] at hs
  linarith
/-- For `Re s ≥ 0` and `s ≠ 1`, `‖zetaQ s‖ ≤ ‖ζ s‖`. -/
theorem norm_zetaQ_le_norm_zeta {s : ℂ} (hs : 0 ≤ s.re) (hs1 : s ≠ 1) :
    ‖zetaQ s‖ ≤ ‖riemannZeta s‖ := by
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hadd : s + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h1 : riemannZeta₁ s = (s - 1) * riemannZeta s := by
    rw [riemannZeta_eq_inv_sub_mul hs1]; field_simp
  have hle : ‖s - 1‖ ≤ ‖s + 1‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp; nlinarith
  have hpos : 0 < ‖s + 1‖ := norm_pos_iff.mpr hadd
  rw [zetaQ, h1, norm_div, norm_mul, div_le_iff₀ hpos]
  calc ‖s - 1‖ * ‖riemannZeta s‖ ≤ ‖s + 1‖ * ‖riemannZeta s‖ := by gcongr
    _ = _ := by ring
/-- Under RH, `‖zetaQ s‖ ≤ K (|t| + 2)` on `1/2 ≤ σ ≤ 5`. -/
theorem norm_zetaQ_le :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 5 → ‖zetaQ s‖ ≤ K * (|s.im| + 2) := by
  have hC (s : ℂ) (hs : 1 / 2 ≤ s.re) (hs5 : s.re ≤ 5) (ht : 1 ≤ |s.im|) :
      ‖riemannZeta s‖ ≤ (14 : ℝ) * |s.im| := by
    have hs1 : s ≠ 1 := by rintro rfl; norm_num at ht
    have hnorm : ‖s‖ ≤ 5 + |s.im| := by
      have h := norm_le_abs_re_add_abs_im s
      rw [abs_of_nonneg (by linarith)] at h
      linarith
    have hden : 1 ≤ ‖s - 1‖ := by
      have h := abs_im_le_norm (s - 1)
      simp only [sub_im, one_im, sub_zero] at h
      exact ht.trans h
    have hinv := (div_le_one (by positivity : 0 < ‖s - 1‖)).2 hden
    linarith [OMA.OeisA070548.riemannZeta_norm_le_on_half_plane hs hs1]
  let C : ℝ := 14
  have hcpt : IsCompact (closedBall (3 : ℂ) (7 / 2)) := isCompact_closedBall _ _
  have hcont : ContinuousOn zetaQ (closedBall (3 : ℂ) (7 / 2)) := by
    refine continuousOn_zetaQ.mono fun z hz => ?_
    have h1 := abs_re_le_norm (z - 3)
    rw [mem_closedBall, dist_eq_norm] at hz
    simp only [sub_re, Set.mem_ofPred_eq] at h1 ⊢
    norm_num at h1
    have := (abs_le.mp (h1.trans hz)).1
    linarith
  obtain ⟨B, hB⟩ := hcpt.exists_bound_of_continuousOn hcont
  refine ⟨max 1 (max B C), le_max_left _ _, fun s hs1 hs5 => ?_⟩
  have hK : 0 ≤ max 1 (max B C) := le_trans zero_le_one (le_max_left _ _)
  have ht : 0 ≤ |s.im| := abs_nonneg _
  by_cases hsm : 1 ≤ |s.im|
  · have hne : s ≠ 1 := by rintro rfl; simp at hsm; linarith
    calc ‖zetaQ s‖ ≤ ‖riemannZeta s‖ := norm_zetaQ_le_norm_zeta (by linarith) hne
      _ ≤ C * |s.im| := hC s hs1 hs5 hsm
      _ ≤ max 1 (max B C) * |s.im| := by gcongr; exact le_trans (le_max_right _ _) (le_max_right _ _)
      _ ≤ _ := by nlinarith
  · push Not at hsm
    have hmem : s ∈ closedBall (3 : ℂ) (7 / 2) := by
      rw [mem_closedBall, dist_eq_norm]
      refine (norm_le_abs_re_add_abs_im _).trans ?_
      simp only [sub_re, sub_im]
      norm_num
      have : |s.re - 3| ≤ 5 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    calc ‖zetaQ s‖ ≤ B := hB s hmem
      _ ≤ max 1 (max B C) := le_trans (le_max_left _ _) (le_max_right _ _)
      _ ≤ _ := by nlinarith
/-- Under RH, `Re M ≤ log K + log (|t| + 2)` on `1/2 < σ ≤ 5`. -/
theorem re_le_of_exp_eq {M : ℂ → ℂ} {K : ℝ} (hK : 1 ≤ K)
    (hKb : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 5 → ‖zetaQ s‖ ≤ K * (|s.im| + 2))
    (hexp : ∀ s ∈ halfPlane, exp (M s) = zetaQ s) {s : ℂ} (hs : 1 / 2 < s.re) (hs5 : s.re ≤ 5) :
    (M s).re ≤ Real.log K + Real.log (|s.im| + 2) := by
  have h := hKb s hs.le hs5
  rw [← hexp s hs, Complex.norm_exp] at h
  rw [← Real.log_mul (by positivity) (by positivity)]
  rw [← Real.log_exp (M s).re]
  exact Real.log_le_log (Real.exp_pos _) h
theorem norm_log_zetaQ_le {M : ℂ → ℂ}
    (hM : DifferentiableOn ℂ M halfPlane) (hexp : ∀ s ∈ halfPlane, exp (M s) = zetaQ s)
    (hbd : ∃ C : ℝ, ∀ s : ℂ, 2 ≤ s.re → s.re ≤ 5 → ‖M s‖ ≤ C) :
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ s : ℂ, 1 / 2 + δ ≤ s.re → s.re ≤ 2 →
      ‖M s‖ ≤ C * Real.log (|s.im| + 2) := by
  intro δ hδ
  obtain ⟨K, hK1, hKb⟩ := norm_zetaQ_le
  obtain ⟨C₀, hC₀⟩ := hbd
  set d := min δ 1 with hd
  have hd0 : 0 < d := lt_min hδ one_pos
  have hd1 : d ≤ 1 := min_le_right _ _
  have hdδ : d ≤ δ := min_le_left _ _
  set C₁ := max C₀ 0
  have hC₁ : 0 ≤ C₁ := le_max_right _ _
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK1
  refine ⟨8 / d * (Real.log K / Real.log 2 + 2 + C₁ / Real.log 2), fun s hs hs2 => ?_⟩
  set t := s.im with ht
  set L := Real.log (|t| + 2) with hL
  have hL2 : Real.log 2 ≤ L := Real.log_le_log two_pos (by linarith [abs_nonneg t])
  have hL0 : 0 < L := hlog2.trans_le hL2
  set c : ℂ := (5 / 2 : ℝ) + t * I with hc
  have hcre : c.re = 5 / 2 := by simp [hc]
  have hcim : c.im = t := by simp [hc]
  set R : ℝ := 2 - d / 2 with hR
  set Mx : ℝ := Real.log K + Real.log (|t| + 4) with hMx
  have hlog4 : 0 < Real.log (|t| + 4) := Real.log_pos (by linarith [abs_nonneg t])
  have hMx0 : 0 < Mx := by positivity
  set f : ℂ → ℂ := fun z => M (c + z) with hf
  -- the disc `c + ball 0 R` lies in the strip `1/2 + d/2 < σ < 9/2`
  have hball : ∀ z ∈ ball (0 : ℂ) R, 1 / 2 < (c + z).re ∧ (c + z).re ≤ 5 ∧
      |(c + z).im| ≤ |t| + 2 := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    have h1 := abs_le.mp ((abs_re_le_norm z).trans hz.le)
    have h2 := (abs_im_le_norm z).trans hz.le
    simp only [add_re, add_im, hcre, hcim]
    refine ⟨by linarith, by linarith, ?_⟩
    calc |t + z.im| ≤ |t| + |z.im| := abs_add_le _ _
      _ ≤ |t| + 2 := by linarith
  have hfd : DifferentiableOn ℂ f (ball 0 R) := by
    intro z hz
    have hmem : c + z ∈ halfPlane := (hball z hz).1
    have : DifferentiableAt ℂ M (c + z) :=
      hM.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds hmem)
    exact (this.comp z (by fun_prop)).differentiableWithinAt
  have hfre : Set.MapsTo f (ball 0 R) {w | w.re ≤ Mx} := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := hball z hz
    have := re_le_of_exp_eq hK1 hKb hexp h1 h2
    simp only [Set.mem_ofPred_eq, hf, hMx]
    refine this.trans (add_le_add le_rfl (Real.log_le_log (by positivity) (by linarith)))
  -- the point
  set z₀ := s - c with hz₀
  have hz₀n : ‖z₀‖ ≤ 2 - d := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    simp only [hz₀, sub_re, sub_im, hcre, hcim, ht, sub_self, abs_zero, add_zero]
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hR0 : 0 < R := by rw [hR]; linarith
  have hz₀b : z₀ ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff]; linarith
  have hBC := Complex.borelCaratheodory hMx0 hfd hfre hR0 hz₀b
  have hfz : f z₀ = M s := by simp [hf, hz₀]
  have hf0 : ‖f 0‖ ≤ C₁ := by
    simp only [hf, add_zero]
    exact (hC₀ c (by rw [hcre]; norm_num) (by rw [hcre]; norm_num)).trans (le_max_left _ _)
  rw [hfz] at hBC
  set r := ‖z₀‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hRr : d / 2 ≤ R - r := by rw [hR]; linarith
  have hRr0 : 0 < R - r := by linarith
  have key : ‖M s‖ ≤ (2 * Mx * 2 + C₁ * 4) / (d / 2) := by
    refine hBC.trans ?_
    rw [← add_div]
    calc (2 * Mx * r + ‖f 0‖ * (R + r)) / (R - r) ≤ (2 * Mx * 2 + C₁ * 4) / (R - r) := by
          gcongr
          · linarith
          · linarith
      _ ≤ _ := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity) hRr
  -- convert to `log (|t| + 2)`
  have hlt4 : Real.log (|t| + 4) ≤ L + L := by
    rw [hL, ← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    nlinarith [abs_nonneg t]
  have hKL : Real.log K ≤ Real.log K / Real.log 2 * L := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left hL2 hlogK
  have hCL : C₁ ≤ C₁ / Real.log 2 * L := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left hL2 hC₁
  refine key.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have : 8 / d * (Real.log K / Real.log 2 + 2 + C₁ / Real.log 2) * L * (d / 2)
      = 4 * (Real.log K / Real.log 2 * L + 2 * L + C₁ / Real.log 2 * L) := by
    field_simp
    norm_num
  rw [this]
  linarith
end Lindelof

-- Source https://raw.githubusercontent.com/senamakel/lindelof-rh/9165bfeceeed8b3638ed4928e32e58d7d8c58b30/Lindelof/ThreeLines.lean

/-!
# Step 7: Hadamard three-lines with logarithmic growth

If `F` is holomorphic on the closed strip `a ≤ σ ≤ b`, `‖F‖ ≤ A log (|t| + 2)` on the strip and
`‖F‖ ≤ B` on the right edge, then `‖F(σ + it)‖ ≤ C log (|t| + 2)^{(b-σ)/(b-a)}`.

Proof: `Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'` applied to
`F(s) exp((s - i t₀)²)`, which is bounded on the strip and concentrated at height `t₀`.
-/

namespace Lindelof

open Complex
/-- `log (|t| + 2)` times a Gaussian centred at `t₀` is at most `5 log (|t₀| + 2)`. -/
lemma log_mul_exp_neg_sq_le (t t₀ : ℝ) :
    Real.log (|t| + 2) * Real.exp (-(t - t₀) ^ 2) ≤ 5 * Real.log (|t₀| + 2) := by
  set u := |t - t₀| with hu
  set L := Real.log (|t₀| + 2) with hL
  have hu0 : 0 ≤ u := abs_nonneg _
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith [abs_nonneg t₀])
  have hlog2 := Real.log_two_gt_d9
  have h1 : Real.log (|t| + 2) ≤ L + Real.log (u + 2) := by
    rw [hL, ← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    have : |t| ≤ |t₀| + u := by
      have := abs_sub_abs_le_abs_sub t t₀; linarith
    nlinarith [abs_nonneg t₀]
  have h2 : Real.log (u + 2) ≤ u + 1 := by
    have := Real.log_le_sub_one_of_pos (show 0 < u + 2 by positivity); linarith
  have h3 : Real.log (|t| + 2) ≤ L * (2 * u + 3) := by nlinarith
  have hsq : (t - t₀) ^ 2 = u ^ 2 := (sq_abs _).symm
  rw [hsq]
  have he : 1 + u ^ 2 ≤ Real.exp (u ^ 2) := by linarith [Real.add_one_le_exp (u ^ 2)]
  have hpos : 0 < Real.exp (-u ^ 2) := Real.exp_pos _
  have hmul : Real.exp (-u ^ 2) * Real.exp (u ^ 2) = 1 := by
    rw [← Real.exp_add]; simp
  have h4 : (2 * u + 3) * Real.exp (-u ^ 2) ≤ 5 := by
    have : 2 * u + 3 ≤ 5 * Real.exp (u ^ 2) := by nlinarith
    nlinarith
  have hL0 : 0 ≤ L := by linarith
  calc Real.log (|t| + 2) * Real.exp (-u ^ 2) ≤ L * (2 * u + 3) * Real.exp (-u ^ 2) :=
        mul_le_mul_of_nonneg_right h3 hpos.le
    _ = L * ((2 * u + 3) * Real.exp (-u ^ 2)) := by ring
    _ ≤ L * 5 := mul_le_mul_of_nonneg_left h4 hL0
    _ = 5 * L := by ring
lemma norm_exp_shift_sq (s : ℂ) (t₀ : ℝ) :
    ‖exp ((s - t₀ * I) ^ 2)‖ = Real.exp (s.re ^ 2 - (s.im - t₀) ^ 2) := by
  rw [Complex.norm_exp]; congr 1; simp [pow_two]
theorem norm_le_log_rpow_of_strip {F : ℂ → ℂ} {a b A B : ℝ} (hab : a < b)
    (hF : DifferentiableOn ℂ F {s : ℂ | a ≤ s.re ∧ s.re ≤ b})
    (hA : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖F s‖ ≤ A * Real.log (|s.im| + 2))
    (hB : ∀ s : ℂ, s.re = b → ‖F s‖ ≤ B) :
    ∃ C : ℝ, ∀ σ t : ℝ, a ≤ σ → σ ≤ b →
      ‖F (σ + t * I)‖ ≤ C * Real.log (|t| + 2) ^ ((b - σ) / (b - a)) := by
  set A' := max A 1
  set B' := max B 1
  set K := max (a ^ 2) (b ^ 2)
  have hA'1 : 1 ≤ A' := le_max_right _ _
  have hB'1 : 1 ≤ B' := le_max_right _ _
  have hK1 : 1 ≤ Real.exp K := Real.one_le_exp (le_max_of_le_left (sq_nonneg a))
  have hlogpos : ∀ x : ℝ, 0 < Real.log (|x| + 2) := fun x =>
    Real.log_pos (by linarith [abs_nonneg x])
  have hA' : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖F s‖ ≤ A' * Real.log (|s.im| + 2) := fun s h1 h2 =>
    (hA s h1 h2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hlogpos _).le)
  have hsqK : ∀ σ : ℝ, a ≤ σ → σ ≤ b → σ ^ 2 ≤ K := fun σ h1 h2 => by
    rcases le_total 0 σ with h | h
    · exact le_max_of_le_right (by nlinarith)
    · exact le_max_of_le_left (by nlinarith)
  refine ⟨5 * A' * Real.exp K * (B' * Real.exp K), fun σ t₀ hσa hσb => ?_⟩
  set G : ℂ → ℂ := fun s => F s * exp ((s - t₀ * I) ^ 2) with hG
  set L := Real.log (|t₀| + 2)
  have hL : 0 < L := hlogpos t₀
  have hGd : DifferentiableOn ℂ G {s : ℂ | a ≤ s.re ∧ s.re ≤ b} :=
    hF.mul (by fun_prop)
  -- bound on the whole closed strip
  have hGbd : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖G s‖ ≤ 5 * A' * Real.exp K * L := by
    intro s h1 h2
    simp only [hG, norm_mul, norm_exp_shift_sq]
    have hexp : Real.exp (s.re ^ 2 - (s.im - t₀) ^ 2) =
        Real.exp (s.re ^ 2) * Real.exp (-(s.im - t₀) ^ 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [hexp]
    have hk : Real.exp (s.re ^ 2) ≤ Real.exp K := Real.exp_le_exp.mpr (hsqK _ h1 h2)
    have hg := log_mul_exp_neg_sq_le s.im t₀
    calc ‖F s‖ * (Real.exp (s.re ^ 2) * Real.exp (-(s.im - t₀) ^ 2))
        ≤ A' * Real.log (|s.im| + 2) * (Real.exp K * Real.exp (-(s.im - t₀) ^ 2)) := by
          have hsA := hA' s h1 h2
          gcongr
          exact (norm_nonneg _).trans hsA
      _ = A' * Real.exp K * (Real.log (|s.im| + 2) * Real.exp (-(s.im - t₀) ^ 2)) := by ring
      _ ≤ A' * Real.exp K * (5 * L) := by gcongr
      _ = 5 * A' * Real.exp K * L := by ring
  have hright : ∀ s ∈ re ⁻¹' {b}, ‖G s‖ ≤ B' * Real.exp K := by
    intro s hs
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hs
    simp only [hG, norm_mul, norm_exp_shift_sq]
    have hk : Real.exp (s.re ^ 2 - (s.im - t₀) ^ 2) ≤ Real.exp K :=
      Real.exp_le_exp.mpr (by nlinarith [hsqK s.re (by linarith) (by linarith)])
    gcongr
    exact (hB s hs).trans (le_max_left _ _)
  have hstrip : ∀ s ∈ Complex.HadamardThreeLines.verticalClosedStrip a b,
      a ≤ s.re ∧ s.re ≤ b := fun s hs => hs
  have hdc : DiffContOnCl ℂ G (Complex.HadamardThreeLines.verticalStrip a b) := by
    apply DifferentiableOn.diffContOnCl
    refine hGd.mono (closure_minimal ?_ ?_)
    · intro s hs; exact ⟨hs.1.le, hs.2.le⟩
    · exact (isClosed_le continuous_const continuous_re).inter
        (isClosed_le continuous_re continuous_const)
  have hbdd : BddAbove ((norm ∘ G) '' Complex.HadamardThreeLines.verticalClosedStrip a b) := by
    refine ⟨5 * A' * Real.exp K * L, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hGbd s (hstrip s hs).1 (hstrip s hs).2
  set z : ℂ := σ + t₀ * I
  have hzre : z.re = σ := by simp [z]
  have hz : z ∈ Complex.HadamardThreeLines.verticalClosedStrip a b := by
    show z.re ∈ Set.Icc a b; rw [hzre]; exact ⟨hσa, hσb⟩
  have h3 := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' hab hz hdc hbdd
    (fun s hs => hGbd s (le_of_eq hs.symm) (by rw [show s.re = a from hs]; exact hab.le)) hright
  rw [hzre] at h3
  set θ := (σ - a) / (b - a)
  have hba : 0 < b - a := by linarith
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hba.le
  have hθ1 : θ ≤ 1 := (div_le_one hba).mpr (by linarith)
  have hexpo : 1 - θ = (b - σ) / (b - a) := by
    simp only [θ]; field_simp; ring
  -- `‖F z‖ ≤ ‖G z‖`
  have hFG : ‖F z‖ ≤ ‖G z‖ := by
    simp only [hG, norm_mul, norm_exp_shift_sq]
    have : z.im = t₀ := by simp [z]
    rw [this, sub_self]
    have : 1 ≤ Real.exp (z.re ^ 2 - 0 ^ 2) := Real.one_le_exp (by nlinarith)
    nlinarith [norm_nonneg (F z)]
  set P := 5 * A' * Real.exp K
  have hP1 : 1 ≤ P := by
    have : (1:ℝ) ≤ 5 * A' := by linarith
    simpa [P] using one_le_mul_of_one_le_of_one_le this hK1
  have hQ1 : 1 ≤ B' * Real.exp K := one_le_mul_of_one_le_of_one_le hB'1 hK1
  have hPpow : P ^ (1 - θ) ≤ P := by
    simpa using Real.rpow_le_rpow_of_exponent_le hP1 (show 1 - θ ≤ 1 by linarith)
  have hQpow : (B' * Real.exp K) ^ θ ≤ B' * Real.exp K := by
    simpa using Real.rpow_le_rpow_of_exponent_le hQ1 hθ1
  have hP0 : 0 ≤ P := by linarith
  rw [Real.mul_rpow hP0 hL.le] at h3
  rw [← hexpo]
  have hLp : 0 ≤ L ^ (1 - θ) := Real.rpow_nonneg hL.le _
  calc ‖F z‖ ≤ ‖G z‖ := hFG
    _ ≤ P ^ (1 - θ) * L ^ (1 - θ) * (B' * Real.exp K) ^ θ := h3
    _ ≤ P * L ^ (1 - θ) * (B' * Real.exp K) := by
        gcongr
    _ = P * (B' * Real.exp K) * L ^ (1 - θ) := by ring
end Lindelof

-- Source https://raw.githubusercontent.com/senamakel/mertens-rh/cbe542d652065099b289bb6599f32bc7d955f733/Mertens/Statement.lean

/-!
# Target statements (fixed once written; see the conjectures tracker, rule 3)

None of these statements has a formal-conjectures counterpart (checked against
google-deepmind/formal-conjectures `86a2f58`, 2026-11-24: no Mertens, Redheffer, Riesz or
Hardy–Littlewood entry), so they are fixed here.
* `mertens x = ∑_{n ≤ x} μ(n)`, the Mertens function.
* `MertensBound`: `M(x) = O(x^{1/2+ε})` for every `ε > 0` (Littlewood, C. R. Acad. Sci. Paris 154
  (1912) 263–266: this follows from RH; the converse also holds but is not in scope).
* `InvZetaBound`: `1/ζ(s) = O_{ε,δ}(|t|^ε)` uniformly on `Re s ≥ 1/2 + δ`, `|Im s| ≥ 1`
  (Titchmarsh, *The Theory of the Riemann Zeta-Function*, §14.2).
* `riesz`/`RieszBound`: the Riesz function `∑_{k ≥ 1} (-1)^{k+1} x^k / ((k-1)! ζ(2k))` is
  `O(x^{1/4+ε})` (M. Riesz, Acta Math. 40 (1916)).
* `hardyLittlewood`/`HardyLittlewoodBound`: `∑_n μ(n)/n · exp(-x/n²) = O(x^{-1/4+ε})`
  (Hardy–Littlewood, Acta Math. 41 (1916) 119–196).
* `redheffer`/`RedhefferBound`: Redheffer's matrix (`R_{ij} = 1` if `j = 1` or `i ∣ j`, else `0`),
  `det R_n = M(n)` (Redheffer 1977), hence `det R_n = O(n^{1/2+ε})`.
`RiemannHypothesis` is Mathlib's statement; it enters the main library only as a hypothesis.
-/

namespace Mertens

open Filter Asymptotics ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- The Mertens function `M(x) = ∑_{1 ≤ n ≤ x} μ(n)`. -/
noncomputable def mertens (x : ℝ) : ℤ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, μ n
/-- **Littlewood's bound**: `M(x) = O(x^{1/2+ε})` for every `ε > 0`. -/
def MertensBound : Prop :=
  ∀ ε : ℝ, 0 < ε → (fun x : ℝ => (mertens x : ℝ)) =O[atTop] fun x : ℝ => x ^ (1 / 2 + ε)

end Mertens

-- The following asymptotic estimate is from Lindelof/Main.lean in the Lindelof package.
namespace Lindelof

open Filter

theorem eventually_mul_log_rpow_le {α C c : ℝ} (hα : α < 1) (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop, C * Real.log (t + 2) ^ α ≤ c * Real.log (t + 2) := by
  have hlog : Tendsto (fun t : ℝ => Real.log (t + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 2 tendsto_id)
  have hdecay : Tendsto (fun x : ℝ => x ^ (-(1 - α))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  have hev : ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ |C| * x ^ (-(1 - α)) ≤ c := by
    refine (eventually_ge_atTop 1).and ?_
    have := (hdecay.const_mul |C|)
    simp only [mul_zero] at this
    exact (this.eventually (ge_mem_nhds hc))
  filter_upwards [hlog.eventually hev] with t ⟨h1, h2⟩
  set x := Real.log (t + 2)
  have hx0 : 0 < x := by linarith
  have hsplit : x ^ α = x ^ (-(1 - α)) * x := by
    rw [← Real.rpow_add_one hx0.ne']; ring_nf
  calc C * x ^ α ≤ |C| * x ^ α := by
        gcongr; exact le_abs_self C
    _ = (|C| * x ^ (-(1 - α))) * x := by rw [hsplit]; ring
    _ ≤ c * x := by gcongr
end Lindelof


-- Source https://raw.githubusercontent.com/senamakel/mertens-rh/cbe542d652065099b289bb6599f32bc7d955f733/Mertens/InvZeta.lean

/-!
# Step A: `1/ζ(s) ≪ |t|^ε` on `σ ≥ 1/2 + δ` under RH

lindelof-rh gives a holomorphic logarithm `M` of `zetaQ = ζ₁/(s+1)` on `σ > 1/2` with
`‖M(σ+it)‖ ≤ C log(|t|+2)^α`, `α < 1`, on `1/2 + δ ≤ σ ≤ 2` (Borel–Carathéodory, then
Hadamard three-lines). Then `1/ζ = (s-1)/((s+1) exp M)`, so `‖1/ζ‖ ≤ exp ‖M‖ ≤ C_ε (|t|+2)^ε`.
`invZ s = (s - 1)/ζ₁(s)` is the entire-on-`σ > 1/2` version of `1/ζ` (it is `0` at `s = 1`,
where Mathlib's `riemannZeta 1` is a junk value).
-/

namespace Mertens

open Complex Filter Lindelof
open scoped ArithmeticFunction.Moebius

/-- `(s - 1)/ζ₁(s)`, equal to `1/ζ(s)` for `s ≠ 1`. -/
noncomputable def invZ (s : ℂ) : ℂ := (s - 1) / riemannZeta₁ s
lemma invZ_eq {s : ℂ} (hs : s ≠ 1) : invZ s = (riemannZeta s)⁻¹ := by
  rw [riemannZeta_eq_inv_sub_mul hs, mul_inv, inv_inv]
  unfold invZ
  rw [div_eq_mul_inv]
theorem differentiableOn_invZ (hRH : RiemannHypothesis) :
    DifferentiableOn ℂ invZ halfPlane := by
  have h1 : DifferentiableOn ℂ (fun s : ℂ => s - 1) halfPlane := by fun_prop
  have h2 : DifferentiableOn ℂ riemannZeta₁ halfPlane :=
    differentiable_riemannZeta₁.differentiableOn
  exact h1.div h2 (fun s hs => riemannZeta₁_ne_zero_of_RH hRH hs)
lemma norm_sub_one_le_norm_add_one {s : ℂ} (hs : 0 ≤ s.re) : ‖s - 1‖ ≤ ‖s + 1‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [sub_re, one_re, sub_im, one_im, sub_zero, add_re, add_im, add_zero]
  nlinarith
/-- `C L^α ≤ η L + K` for all `t`, where `L = log(|t| + 2)` and `0 ≤ α < 1`. -/
lemma exists_log_rpow_le {α C η : ℝ} (hα : α < 1) (hα0 : 0 ≤ α) (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ,
      C * Real.log (|t| + 2) ^ α ≤ η * Real.log (|t| + 2) + K := by
  obtain ⟨T, hT⟩ := (eventually_mul_log_rpow_le (C := C) hα hη).exists_forall_of_atTop
  have hlogpos : ∀ x : ℝ, 0 < Real.log (|x| + 2) := fun x =>
    Real.log_pos (by linarith [abs_nonneg x])
  refine ⟨|C| * Real.log (|T| + 2) ^ α, by
    have := hlogpos T; positivity, fun t => ?_⟩
  have hK0 : 0 ≤ |C| * Real.log (|T| + 2) ^ α := by have := hlogpos T; positivity
  by_cases ht : T ≤ |t|
  · have := hT |t| ht
    linarith
  · push Not at ht
    have hL := hlogpos t
    have h1 : C * Real.log (|t| + 2) ^ α ≤ |C| * Real.log (|t| + 2) ^ α :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    have h2 : Real.log (|t| + 2) ^ α ≤ Real.log (|T| + 2) ^ α := by
      apply Real.rpow_le_rpow hL.le _ hα0
      apply Real.log_le_log (by positivity)
      linarith [le_abs_self T]
    have h3 : |C| * Real.log (|t| + 2) ^ α ≤ |C| * Real.log (|T| + 2) ^ α :=
      mul_le_mul_of_nonneg_left h2 (abs_nonneg C)
    nlinarith
lemma rpow_le_one_add_rpow {L β α : ℝ} (hL : 0 < L) (hβ0 : 0 ≤ β) (hβα : β ≤ α) :
    L ^ β ≤ 1 + L ^ α := by
  by_cases h : L ≤ 1
  · have := Real.rpow_le_one hL.le h hβ0
    have := Real.rpow_nonneg hL.le α
    linarith
  · push Not at h
    have := Real.rpow_le_rpow_of_exponent_le h.le hβα
    linarith
/-- **Step A**, strip version: under RH, for `0 < δ < 3/2` and `ε > 0`,
`‖invZ s‖ ≤ C (|t| + 2)^ε` on `1/2 + δ ≤ σ ≤ 2`, for all `t`. -/
theorem norm_invZ_le (hRH : RiemannHypothesis) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hδ' : δ < 3 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 + δ ≤ s.re → s.re ≤ 2 →
      ‖invZ s‖ ≤ C * (|s.im| + 2) ^ ε := by
  obtain ⟨M, hMd, hexp, C₀, hC₀⟩ := exists_log_zetaQ hRH
  obtain ⟨C₂, hC₂⟩ := norm_log_zetaQ_le hMd hexp ⟨C₀, hC₀⟩ (δ / 2) (by positivity)
  set a : ℝ := 1 / 2 + δ / 2 with ha
  have hab : a < 2 := by linarith
  have hsub : {s : ℂ | a ≤ s.re ∧ s.re ≤ 2} ⊆ halfPlane := fun s hs => by
    show 1 / 2 < s.re
    linarith [hs.1]
  obtain ⟨C₃, hC₃⟩ := norm_le_log_rpow_of_strip (B := C₀) hab (hMd.mono hsub)
    (fun s h1 h2 => hC₂ s h1 h2) (fun s h => hC₀ s (by linarith) (by linarith))
  set α : ℝ := (3 / 2 - δ) / (2 - a) with hα
  have h2a : 0 < 2 - a := by linarith
  have hα1 : α < 1 := by rw [hα, div_lt_one h2a]; linarith
  have hα0 : 0 ≤ α := div_nonneg (by linarith) h2a.le
  obtain ⟨K, hK0, hK⟩ := exists_log_rpow_le (C := |C₃|) hα1 hα0 hε
  refine ⟨Real.exp (|C₃| + K), Real.exp_pos _, fun s h1 h2 => ?_⟩
  have hs : (s.re : ℂ) + s.im * I = s := re_add_im s
  have hM := hC₃ s.re s.im (by linarith) h2
  rw [hs] at hM
  set L := Real.log (|s.im| + 2) with hLdef
  have hL0 : 0 < L := Real.log_pos (by linarith [abs_nonneg s.im])
  have hβ0 : 0 ≤ (2 - s.re) / (2 - a) := div_nonneg (by linarith) h2a.le
  have hβα : (2 - s.re) / (2 - a) ≤ α := div_le_div_of_nonneg_right (by linarith) h2a.le
  have hβ := rpow_le_one_add_rpow hL0 hβ0 hβα
  have hMb : ‖M s‖ ≤ |C₃| + ε * L + K := by
    have e1 : C₃ * L ^ ((2 - s.re) / (2 - a)) ≤ |C₃| * (1 + L ^ α) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C₃) (Real.rpow_nonneg hL0.le _)).trans
        (mul_le_mul_of_nonneg_left hβ (abs_nonneg _))
    have e2 := hK s.im
    rw [← hLdef] at e2
    nlinarith
  have hsH : s ∈ halfPlane := show 1 / 2 < s.re by linarith
  have hplus : s + 1 ≠ 0 := by
    intro h
    have := congrArg re h
    simp at this
    linarith
  have hζ : riemannZeta₁ s = (s + 1) * exp (M s) := by
    rw [hexp s hsH, zetaQ, mul_div_cancel₀ _ hplus]
  have hnorm : ‖invZ s‖ ≤ Real.exp ‖M s‖ := by
    rw [invZ, hζ, norm_div, norm_mul, Complex.norm_exp]
    have hp : 0 < ‖s + 1‖ := norm_pos_iff.mpr hplus
    have hle := norm_sub_one_le_norm_add_one (s := s) (by linarith)
    rw [div_le_iff₀ (by positivity)]
    have : Real.exp ‖M s‖ * Real.exp (M s).re ≥ 1 := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      have := neg_abs_le (M s).re
      have := abs_re_le_norm (M s)
      linarith
    nlinarith [norm_nonneg (s - 1)]
  calc ‖invZ s‖ ≤ Real.exp ‖M s‖ := hnorm
    _ ≤ Real.exp (|C₃| + K + ε * L) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (|C₃| + K) * (|s.im| + 2) ^ ε := by
      rw [Real.exp_add, Real.rpow_def_of_pos (by linarith [abs_nonneg s.im]), hLdef, mul_comm ε]
end Mertens

-- Source https://raw.githubusercontent.com/senamakel/mertens-rh/cbe542d652065099b289bb6599f32bc7d955f733/Mertens/Shift.lean

/-!
# Step B: moving a vertical line integral across a strip

If `f` is holomorphic on the closed strip `a ≤ σ ≤ b`, integrable on both edges, and tends to
`0` uniformly in `σ` as `|t| → ∞`, then `∫ f(a + it) dt = ∫ f(b + it) dt`.

Proof: Cauchy's theorem on the rectangle `[a, b] × [-T, T]`
(`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`); the horizontal sides are at most
`η (b - a)` and the vertical sides converge to the line integrals.
-/

namespace Mertens
open Complex MeasureTheory Filter Set Topology
open scoped Interval
theorem integral_vertical_eq_of_strip {f : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : DifferentiableOn ℂ f {s : ℂ | a ≤ s.re ∧ s.re ≤ b})
    (ha : Integrable fun t : ℝ => f (a + t * I))
    (hb : Integrable fun t : ℝ => f (b + t * I))
    (hdec : ∀ η : ℝ, 0 < η → ∀ᶠ T : ℝ in atTop, ∀ σ : ℝ, a ≤ σ → σ ≤ b →
      ‖f (σ + T * I)‖ ≤ η ∧ ‖f (σ + ((-T : ℝ) : ℂ) * I)‖ ≤ η) :
    ∫ t : ℝ, f (a + t * I) = ∫ t : ℝ, f (b + t * I) := by
  set A := ∫ t : ℝ, f (a + t * I)
  set B := ∫ t : ℝ, f (b + t * I)
  set VA : ℝ → ℂ := fun T => ∫ t in (-T)..T, f (a + t * I)
  set VB : ℝ → ℂ := fun T => ∫ t in (-T)..T, f (b + t * I)
  set H : ℝ → ℂ := fun T =>
    (∫ x : ℝ in a..b, f (x + ((-T : ℝ) : ℂ) * I)) - ∫ x : ℝ in a..b, f (x + T * I)
  have hlimA : Tendsto VA atTop (𝓝 A) :=
    intervalIntegral_tendsto_integral ha tendsto_neg_atTop_atBot tendsto_id
  have hlimB : Tendsto VB atTop (𝓝 B) :=
    intervalIntegral_tendsto_integral hb tendsto_neg_atTop_atBot tendsto_id
  have hrect : ∀ T : ℝ, H T + I • VB T - I • VA T = 0 := by
    intro T
    have hsub : [[((a : ℂ) + ((-T : ℝ) : ℂ) * I).re, ((b : ℂ) + (T : ℂ) * I).re]] ×ℂ
        [[((a : ℂ) + ((-T : ℝ) : ℂ) * I).im, ((b : ℂ) + (T : ℂ) * I).im]] ⊆
        {s : ℂ | a ≤ s.re ∧ s.re ≤ b} := by
      intro s hs
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero] at hs
      rw [mem_reProdIm, uIcc_of_le hab] at hs
      exact hs.1
    have h := integral_boundary_rect_eq_zero_of_differentiableOn f _ _ (hf.mono hsub)
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add] at h
    simpa [H, VA, VB] using h
  have hH : Tendsto H atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro e he
    set η := e / (2 * (b - a) + 2) with hη
    have hη0 : 0 < η := by rw [hη]; apply div_pos he; linarith
    filter_upwards [hdec η hη0] with T hT
    rw [dist_zero_right]
    have h1 : ‖∫ x : ℝ in a..b, f (x + ((-T : ℝ) : ℂ) * I)‖ ≤ η * |b - a| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
        rw [uIoc_of_le hab] at hx
        exact (hT x hx.1.le hx.2).2
    have h2 : ‖∫ x : ℝ in a..b, f (x + T * I)‖ ≤ η * |b - a| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
        rw [uIoc_of_le hab] at hx
        exact (hT x hx.1.le hx.2).1
    have habs : |b - a| = b - a := abs_of_nonneg (by linarith)
    calc ‖H T‖ ≤ η * |b - a| + η * |b - a| := (norm_sub_le _ _).trans (add_le_add h1 h2)
      _ = 2 * (b - a) * η := by rw [habs]; ring
      _ < e := by
        rw [hη, mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith
  have h1 : Tendsto (fun T => I • (VB T - VA T)) atTop (𝓝 (I • (B - A))) :=
    (hlimB.sub hlimA).const_smul I
  have h2 : (fun T => I • (VB T - VA T)) = fun T => -H T := by
    funext T
    have := hrect T
    rw [smul_sub]
    linear_combination this
  rw [h2] at h1
  have h3 := tendsto_nhds_unique h1 (by simpa using hH.neg)
  have : B - A = 0 := by
    rcases smul_eq_zero.mp h3 with h | h
    · exact absurd h I_ne_zero
    · exact h
  exact (sub_eq_zero.mp this).symm
end Mertens

-- Source https://raw.githubusercontent.com/senamakel/mertens-rh/cbe542d652065099b289bb6599f32bc7d955f733/Mertens/Perron.lean

/-!
# Step C: the Cesàro–Perron formula for `μ` on the line `σ₀ > 1/2`
erdos-985's `perron_weighted` gives, on the line `Re s = 2`,
`∑_{0<n<N} μ(n)(1 - n/N) = (1/2π) ∫ (1/ζ)(s) N^s / (s(s+1)) dt`. Under RH the integrand
`F_N(s) = invZ(s) N^s/(s(s+1))` is holomorphic on `σ > 1/2` and `O((1+|t|)^{-3/2})` uniformly on
`σ₀ ≤ σ ≤ 2` (Step A with `ε = 1/2`), so Step B moves the line to any `σ₀ ∈ (1/2, 2)`.
-/

namespace Mertens

open Complex MeasureTheory Filter Set Topology Lindelof
open scoped ArithmeticFunction.Moebius
/-- The Perron integrand `invZ(s) y^s / (s(s+1))`. -/
noncomputable def F (y : ℝ) (s : ℂ) : ℂ := invZ s * (y : ℂ) ^ s / (s * (s + 1))
lemma norm_ge_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    min s.re 1 * (1 + |s.im|) / 2 ≤ ‖s‖ := by
  have h1 : s.re ≤ ‖s‖ := le_trans (le_abs_self _) (abs_re_le_norm s)
  have h2 : |s.im| ≤ ‖s‖ := abs_im_le_norm s
  have hm1 : min s.re 1 ≤ 1 := min_le_right _ _
  have hm2 : min s.re 1 ≤ s.re := min_le_left _ _
  have hm0 : 0 < min s.re 1 := lt_min hs one_pos
  nlinarith [abs_nonneg s.im]
lemma norm_add_one_ge {s : ℂ} (hs : 0 ≤ s.re) : (1 + |s.im|) / 2 ≤ ‖s + 1‖ := by
  have h := norm_ge_of_re_pos (s := s + 1) (by simp; linarith)
  have : min (s + 1).re 1 = 1 := min_eq_right (by simp; linarith)
  rw [this, one_mul, add_im, one_im, add_zero] at h
  exact h

lemma ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : s ≠ 0 := by
  rintro rfl; simp at hs

lemma add_one_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : s + 1 ≠ 0 := by
  intro h
  have := congrArg re h
  simp at this
  linarith
/-- `1/‖s(s+1)‖ ≤ (4/m) (1 + |t|)^{-2}` for `Re s ≥ m`, `0 < m ≤ 1`. -/
lemma inv_norm_mul_le {s : ℂ} {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hs : m ≤ s.re) :
    1 / (‖s‖ * ‖s + 1‖) ≤ 4 / m * (1 + |s.im|) ^ (-2 : ℝ) := by
  have h1 := norm_ge_of_re_pos (s := s) (by linarith)
  have h2 := norm_add_one_ge (s := s) (by linarith)
  have hmm : m ≤ min s.re 1 := le_min hs hm1
  have hu : 0 < 1 + |s.im| := by positivity
  have hprod : m * (1 + |s.im|) ^ 2 / 4 ≤ ‖s‖ * ‖s + 1‖ := by
    have : m * (1 + |s.im|) / 2 ≤ ‖s‖ :=
      le_trans (by gcongr) h1
    calc m * (1 + |s.im|) ^ 2 / 4 = (m * (1 + |s.im|) / 2) * ((1 + |s.im|) / 2) := by ring
      _ ≤ ‖s‖ * ‖s + 1‖ := by
        apply mul_le_mul this h2 (by positivity) (norm_nonneg _)
  have hpos : 0 < m * (1 + |s.im|) ^ 2 / 4 := by positivity
  rw [Real.rpow_neg hu.le, Real.rpow_two]
  calc 1 / (‖s‖ * ‖s + 1‖) ≤ 1 / (m * (1 + |s.im|) ^ 2 / 4) :=
        one_div_le_one_div_of_le hpos hprod
    _ = 4 / m * ((1 + |s.im|) ^ 2)⁻¹ := by field_simp
/-- The strip `σ₀ ≤ σ ≤ 2` lies in `σ > 1/2`. -/
lemma strip_subset {σ₀ : ℝ} (h : 1 / 2 < σ₀) :
    {s : ℂ | σ₀ ≤ s.re ∧ s.re ≤ 2} ⊆ halfPlane := fun s hs =>
  show 1 / 2 < s.re by linarith [hs.1]
theorem differentiableOn_F (hRH : RiemannHypothesis) {y σ₀ : ℝ} (hy : 0 < y) (h : 1 / 2 < σ₀) :
    DifferentiableOn ℂ (F y) {s : ℂ | σ₀ ≤ s.re ∧ s.re ≤ 2} := by
  intro s hs
  have hre : 0 < s.re := by linarith [hs.1]
  have h1 : DifferentiableWithinAt ℂ invZ {s : ℂ | σ₀ ≤ s.re ∧ s.re ≤ 2} s :=
    ((differentiableOn_invZ hRH).mono (strip_subset h)) s hs
  have h2 : DifferentiableAt ℂ (fun s : ℂ => (y : ℂ) ^ s) s :=
    DifferentiableAt.const_cpow differentiableAt_id (Or.inl (ofReal_ne_zero.2 hy.ne'))
  have h3 : DifferentiableAt ℂ (fun s : ℂ => s * (s + 1)) s := by fun_prop
  have h4 : s * (s + 1) ≠ 0 := mul_ne_zero (ne_zero_of_re_pos hre) (add_one_ne_zero_of_re_pos hre)
  exact (h1.mul h2.differentiableWithinAt).div h3.differentiableWithinAt h4
/-- Uniform bound on the strip: `‖F_y(s)‖ ≤ K y^σ (1 + |t|)^{-3/2}`. -/
theorem norm_F_le (hRH : RiemannHypothesis) {σ₀ : ℝ} (h1 : 1 / 2 < σ₀) (h2 : σ₀ < 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (y : ℝ), 0 < y → ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ 2 →
      ‖F y s‖ ≤ K * y ^ s.re * (1 + |s.im|) ^ (-(3 / 2) : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := norm_invZ_le hRH (ε := 1 / 2) (δ := σ₀ - 1 / 2) (by norm_num)
    (by linarith) (by linarith)
  set m := min σ₀ 1 with hm
  have hm0 : 0 < m := lt_min (by linarith) one_pos
  have hm1 : m ≤ 1 := min_le_right _ _
  refine ⟨C * 2 * (4 / m), by positivity, fun y hy s hs1 hs2 => ?_⟩
  have hre : 0 < s.re := by linarith
  have hu : 0 < 1 + |s.im| := by positivity
  have hinv := hC s (by linarith) hs2
  have hpow : (|s.im| + 2) ^ (1 / 2 : ℝ) ≤ 2 * (1 + |s.im|) ^ (1 / 2 : ℝ) := by
    calc (|s.im| + 2) ^ (1 / 2 : ℝ) ≤ (2 * (1 + |s.im|)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg s.im]) (by norm_num)
      _ = 2 ^ (1 / 2 : ℝ) * (1 + |s.im|) ^ (1 / 2 : ℝ) := Real.mul_rpow (by norm_num) hu.le
      _ ≤ 2 * (1 + |s.im|) ^ (1 / 2 : ℝ) := by
          gcongr
          exact Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
  have hden := inv_norm_mul_le hm0 hm1 (show m ≤ s.re from (min_le_left _ _).trans hs1)
  have hF : ‖F y s‖ = ‖invZ s‖ * y ^ s.re * (1 / (‖s‖ * ‖s + 1‖)) := by
    rw [F, norm_div, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hy]
    ring
  rw [hF]
  have hcomb : (1 + |s.im|) ^ (1 / 2 : ℝ) * (1 + |s.im|) ^ (-2 : ℝ) =
      (1 + |s.im|) ^ (-(3 / 2) : ℝ) := by
    rw [← Real.rpow_add hu]; norm_num
  have hy' : 0 < y ^ s.re := Real.rpow_pos_of_pos hy _
  calc ‖invZ s‖ * y ^ s.re * (1 / (‖s‖ * ‖s + 1‖))
      ≤ (C * (2 * (1 + |s.im|) ^ (1 / 2 : ℝ))) * y ^ s.re *
          (4 / m * (1 + |s.im|) ^ (-2 : ℝ)) := by
        gcongr
        exact hinv.trans (by gcongr)
    _ = C * 2 * (4 / m) * y ^ s.re *
          ((1 + |s.im|) ^ (1 / 2 : ℝ) * (1 + |s.im|) ^ (-2 : ℝ)) := by ring
    _ = C * 2 * (4 / m) * y ^ s.re * (1 + |s.im|) ^ (-(3 / 2) : ℝ) := by rw [hcomb]
lemma continuous_line (c : ℝ) : Continuous fun t : ℝ => (c : ℂ) + t * I :=
  continuous_const.add (continuous_ofReal.mul continuous_const)

lemma line_re (c t : ℝ) : ((c : ℂ) + t * I).re = c := by simp
lemma line_im (c t : ℝ) : ((c : ℂ) + t * I).im = t := by simp
/-- A function continuous on the line and bounded by `K (1+|t|)^{-r}`, `r > 1`, is integrable. -/
lemma integrable_of_le_rpow {g : ℝ → ℂ} (hg : Continuous g) {K r : ℝ} (hr : 1 < r)
    (hb : ∀ t, ‖g t‖ ≤ K * (1 + |t|) ^ (-r)) : Integrable g := by
  have hi : Integrable fun t : ℝ => K * (1 + |t|) ^ (-r) := by
    have := (Erdos985.Analytic.PerronAux.integrable_one_add_abs_rpow hr 0).const_mul K
    simpa using this
  exact hi.mono' hg.aestronglyMeasurable (Eventually.of_forall hb)
theorem continuousOn_F (hRH : RiemannHypothesis) {y σ₀ : ℝ} (hy : 0 < y) (h : 1 / 2 < σ₀) :
    ContinuousOn (F y) {s : ℂ | σ₀ ≤ s.re ∧ s.re ≤ 2} :=
  (differentiableOn_F hRH hy h).continuousOn

theorem continuous_F_line (hRH : RiemannHypothesis) {y σ₀ c : ℝ} (hy : 0 < y) (h : 1 / 2 < σ₀)
    (hc1 : σ₀ ≤ c) (hc2 : c ≤ 2) : Continuous fun t : ℝ => F y ((c : ℂ) + t * I) :=
  (continuousOn_F hRH hy h).comp_continuous (continuous_line c) fun t => by
    simp only [mem_ofPred_eq, line_re]; exact ⟨hc1, hc2⟩
theorem integrable_F_line (hRH : RiemannHypothesis) {y σ₀ c : ℝ} (hy : 0 < y) (h : 1 / 2 < σ₀)
    (h2 : σ₀ < 2) (hc1 : σ₀ ≤ c) (hc2 : c ≤ 2) :
    Integrable fun t : ℝ => F y ((c : ℂ) + t * I) := by
  obtain ⟨K, -, hK⟩ := norm_F_le hRH h h2
  refine integrable_of_le_rpow (continuous_F_line hRH hy h hc1 hc2) (r := 3 / 2) (K := K * y ^ c)
    (by norm_num) fun t => ?_
  have := hK y hy ((c : ℂ) + t * I) (by rw [line_re]; exact hc1) (by rw [line_re]; exact hc2)
  rwa [line_re, line_im] at this
/-- **Step C, shift**: under RH the Perron integral on `Re s = 2` equals the one on `σ₀`. -/
theorem integral_F_shift (hRH : RiemannHypothesis) {y σ₀ : ℝ} (hy : 0 < y) (h1 : 1 / 2 < σ₀)
    (h2 : σ₀ < 2) :
    ∫ t : ℝ, F y ((σ₀ : ℂ) + t * I) = ∫ t : ℝ, F y ((2 : ℝ) + t * I) := by
  obtain ⟨K, hK0, hK⟩ := norm_F_le hRH h1 h2
  refine integral_vertical_eq_of_strip h2.le (differentiableOn_F hRH hy h1)
    (integrable_F_line hRH hy h1 h2 le_rfl h2.le)
    (integrable_F_line hRH hy h1 h2 h2.le le_rfl) ?_
  intro η hη
  set K' := K * max (y ^ σ₀) (y ^ (2 : ℝ)) with hK'
  have hK'0 : 0 < K' := by
    have : 0 < y ^ σ₀ := Real.rpow_pos_of_pos hy _
    positivity
  filter_upwards [eventually_ge_atTop (K' / η), eventually_ge_atTop (0 : ℝ)] with T hT hT0
  intro σ hσ1 hσ2
  have hyσ : y ^ σ ≤ max (y ^ σ₀) (y ^ (2 : ℝ)) := by
    rcases le_or_gt 1 y with hy1 | hy1
    · exact le_max_of_le_right (Real.rpow_le_rpow_of_exponent_le hy1 hσ2)
    · exact le_max_of_le_left (Real.rpow_le_rpow_of_exponent_ge hy hy1.le hσ1)
  have hbound : ∀ u : ℝ, |u| = T → ‖F y ((σ : ℂ) + u * I)‖ ≤ η := by
    intro u hu
    have := hK y hy ((σ : ℂ) + u * I) (by rw [line_re]; exact hσ1) (by rw [line_re]; exact hσ2)
    rw [line_re, line_im, hu] at this
    have hT1 : (1 + T) ^ (-(3 / 2) : ℝ) ≤ (1 + T) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hT2 : (1 + T) ^ (-1 : ℝ) = 1 / (1 + T) := by rw [Real.rpow_neg_one, one_div]
    have hT3 : K' * (1 / (1 + T)) ≤ η := by
      rw [mul_one_div, div_le_iff₀ (by linarith)]
      rw [div_le_iff₀ hη] at hT
      nlinarith
    calc ‖F y ((σ : ℂ) + u * I)‖ ≤ K * y ^ σ * (1 + T) ^ (-(3 / 2) : ℝ) := this
      _ ≤ K' * (1 + T) ^ (-1 : ℝ) := by
        rw [hK']
        apply mul_le_mul (mul_le_mul_of_nonneg_left hyσ hK0.le) hT1 (by positivity)
        positivity
      _ ≤ η := by rw [hT2]; exact hT3
  exact ⟨hbound T (abs_of_nonneg hT0), hbound (-T) (by rw [abs_neg, abs_of_nonneg hT0])⟩
lemma LSeries_moebius_eq_invZ {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (μ n : ℂ)) s = invZ s := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  rw [invZ_eq hs1]
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [← LSeries_one_eq_riemannZeta hs]
  exact LSeries_one_mul_Lseries_moebius hs
/-- **Step C**: the Cesàro–Perron formula for `μ` on the line `σ₀ ∈ (1/2, 2)`, under RH. -/
theorem cesaro_moebius_eq (hRH : RiemannHypothesis) {σ₀ : ℝ} (h1 : 1 / 2 < σ₀) (h2 : σ₀ < 2)
    (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Ioo 0 N, (μ n : ℂ) * (1 - (n : ℂ) / N)
      = (1 / (2 * Real.pi)) * ∫ t : ℝ, F N ((σ₀ : ℂ) + t * I) := by
  have hsum : Summable fun n : ℕ => ‖(μ n : ℂ)‖ / (n : ℝ) ^ (2 : ℝ) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (Real.summable_one_div_nat_rpow.2 (by norm_num : (1 : ℝ) < 2))
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hP := Erdos985.Analytic.PerronKernel.perron_weighted (fun n => (μ n : ℂ)) 2 (by norm_num)
    hsum N hN
  rw [hP, integral_F_shift hRH (by exact_mod_cast hN) h1 h2]
  congr 2
  funext t
  have hre : 1 < (((2 : ℝ) : ℂ) + t * I).re := by simp
  rw [LSeries_moebius_eq_invZ hre, F]
  push_cast
  ring
end Mertens

-- Source https://raw.githubusercontent.com/senamakel/mertens-rh/cbe542d652065099b289bb6599f32bc7d955f733/Mertens/Littlewood.lean

/-!
# Steps D–E: Littlewood's bound `M(x) = O(x^{1/2+ε})` under RH

Let `A(N) = ∑_{0<n<N} μ(n)(N - n)`. Then `M(N) = A(N+1) - A(N)` exactly (Step D), and by Step C

    M(N) = (1/2π) ∫ invZ(s) ((N+1)^{s+1} - N^{s+1}) / (s(s+1)) dt,   s = σ₀ + it.
Step E bounds the integrand pointwise. The difference `d = (N+1)^{s+1} - N^{s+1}` satisfies both
`‖d‖ ≤ 2 (N+1)^{σ+1}` and (mean value theorem) `‖d‖ ≤ ‖s+1‖ (N+1)^σ`, hence
`‖d‖ ≤ 2^θ (N+1)^{σ+θ} ‖s+1‖^{1-θ}` for `θ ∈ [0,1]`. With `‖invZ‖ ≪ (1+|t|)^ε` (Step A) the
integrand is `≪ (N+1)^{σ₀+θ} (1+|t|)^{ε-θ-1}`; `θ = 2ε` makes it integrable, and
`σ₀ = 1/2 + ε` gives `M(N) ≪ (N+1)^{1/2+3ε}`.
So no sharp-cutoff Perron formula is needed: the difference of two Cesàro means at consecutive
integers *is* the sharp sum, and the interpolation between the two bounds on `d` recovers the
convergence that the sharp kernel `y^s/s` lacks.
-/

namespace Mertens

open Complex MeasureTheory Filter Set Topology Asymptotics
open scoped ArithmeticFunction.Moebius

/-- `A(N) = ∑_{0<n<N} μ(n)(N - n) = ∑_{m<N} M(m)`. -/
noncomputable def cesA (N : ℕ) : ℂ := ∑ n ∈ Finset.Ioo 0 N, (μ n : ℂ) * ((N : ℂ) - n)
lemma cesA_eq_Icc (N : ℕ) : cesA N = ∑ n ∈ Finset.Icc 1 N, (μ n : ℂ) * ((N : ℂ) - n) := by
  unfold cesA
  apply Finset.sum_subset
  · intro n hn
    simp only [Finset.mem_Ioo, Finset.mem_Icc] at hn ⊢
    omega
  · intro n hn hn'
    simp only [Finset.mem_Ioo, Finset.mem_Icc, not_and, not_lt] at hn hn'
    have : n = N := by have := hn' (by omega); omega
    subst this
    simp
/-- **Step D**: `M(N) = A(N+1) - A(N)`. -/
theorem mertens_nat_eq (N : ℕ) : ((mertens N : ℤ) : ℂ) = cesA (N + 1) - cesA N := by
  have hI : Finset.Ioo 0 (N + 1) = Finset.Icc 1 N := by
    ext n; simp only [Finset.mem_Ioo, Finset.mem_Icc]; omega
  rw [cesA, hI, cesA_eq_Icc, ← Finset.sum_sub_distrib, mertens, Nat.floor_natCast]
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  ring
theorem cesA_eq (hRH : RiemannHypothesis) {σ₀ : ℝ} (h1 : 1 / 2 < σ₀) (h2 : σ₀ < 2)
    (N : ℕ) (hN : 1 ≤ N) :
    cesA N = (1 / (2 * Real.pi)) * ∫ t : ℝ, (N : ℂ) * F N ((σ₀ : ℂ) + t * I) := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have : cesA N = (N : ℂ) * ∑ n ∈ Finset.Ioo 0 N, (μ n : ℂ) * (1 - (n : ℂ) / N) := by
    rw [cesA, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    field_simp
  rw [this, cesaro_moebius_eq hRH h1 h2 N hN, integral_const_mul]
  ring
/-- `min`-interpolation: `z ≤ X`, `z ≤ Y` give `z ≤ X^θ Y^{1-θ}`. -/
lemma le_rpow_mul_rpow {z X Y θ : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hzX : z ≤ X) (hzY : z ≤ Y)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) : z ≤ X ^ θ * Y ^ (1 - θ) := by
  have hsplit : ∀ W : ℝ, 0 ≤ W → W = W ^ θ * W ^ (1 - θ) := fun W hW => by
    rw [← Real.rpow_add' hW (by norm_num), add_sub_cancel, Real.rpow_one]
  rcases le_total X Y with h | h
  · calc z ≤ X := hzX
      _ = X ^ θ * X ^ (1 - θ) := hsplit X hX
      _ ≤ X ^ θ * Y ^ (1 - θ) := by
        gcongr
  · calc z ≤ Y := hzY
      _ = Y ^ θ * Y ^ (1 - θ) := hsplit Y hY
      _ ≤ X ^ θ * Y ^ (1 - θ) := by gcongr
/-- `(N+1)·(N+1)^s - N·N^s`, bounded by the mean value theorem. -/
lemma norm_diff_le_mvt {s : ℂ} (hs : 0 ≤ s.re) (N : ℕ) (hN : 1 ≤ N) :
    ‖((N + 1 : ℕ) : ℂ) * ((N + 1 : ℕ) : ℂ) ^ s - (N : ℂ) * (N : ℂ) ^ s‖
      ≤ ‖s + 1‖ * ((N : ℝ) + 1) ^ s.re := by
  have hs1 : s + 1 ≠ 0 := by
    intro h; have := congrArg re h; simp at this; linarith
  set f : ℝ → ℂ := fun u => (u : ℂ) ^ (s + 1)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hf : ∀ u ∈ Icc (N : ℝ) (N + 1), HasDerivWithinAt f ((s + 1) * (u : ℂ) ^ s) (Icc (N : ℝ) (N + 1)) u := by
    intro u hu
    have hu0 : u ≠ 0 := by linarith [hu.1]
    have := hasDerivAt_ofReal_cpow_const hu0 hs1
    rw [add_sub_cancel_right] at this
    exact this.hasDerivWithinAt
  have hb : ∀ u ∈ Ico (N : ℝ) (N + 1), ‖(s + 1) * (u : ℂ) ^ s‖ ≤ ‖s + 1‖ * ((N : ℝ) + 1) ^ s.re := by
    intro u hu
    have hu0 : 0 < u := by linarith [hu.1]
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hu0]
    gcongr
    exact hu.2.le
  have := norm_image_sub_le_of_norm_deriv_le_segment' hf hb ((N : ℝ) + 1) ⟨by linarith, le_rfl⟩
  have hfeq : ∀ u : ℝ, 0 < u → f u = (u : ℂ) * (u : ℂ) ^ s := fun u hu => by
    simp only [f]
    rw [cpow_add _ _ (ofReal_ne_zero.2 hu.ne'), cpow_one, mul_comm]
  rw [hfeq _ (by linarith), hfeq _ hN0] at this
  push_cast at this ⊢
  linarith
lemma norm_diff_le_triv {s : ℂ} (hs : 0 ≤ s.re) (N : ℕ) :
    ‖((N + 1 : ℕ) : ℂ) * ((N + 1 : ℕ) : ℂ) ^ s - (N : ℂ) * (N : ℂ) ^ s‖
      ≤ 2 * ((N : ℝ) + 1) ^ (s.re + 1) := by
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h1 : ‖((N + 1 : ℕ) : ℂ) * ((N + 1 : ℕ) : ℂ) ^ s‖ = ((N : ℝ) + 1) ^ (s.re + 1) := by
    rw [norm_mul, show ((N + 1 : ℕ) : ℂ) = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      norm_cpow_eq_rpow_re_of_pos hN1, Complex.norm_real, Real.norm_of_nonneg hN1.le,
      Real.rpow_add hN1, Real.rpow_one, mul_comm]
  have h2 : ‖(N : ℂ) * (N : ℂ) ^ s‖ ≤ ((N : ℝ) + 1) ^ (s.re + 1) := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp
    · have hN0 : (0 : ℝ) < N := by exact_mod_cast h
      rw [norm_mul, show (N : ℂ) = ((N : ℝ) : ℂ) by push_cast; ring,
        norm_cpow_eq_rpow_re_of_pos hN0, Complex.norm_real, Real.norm_of_nonneg hN0.le]
      calc (N : ℝ) * (N : ℝ) ^ s.re = (N : ℝ) ^ (s.re + 1) := by
            rw [Real.rpow_add hN0, Real.rpow_one, mul_comm]
        _ ≤ ((N : ℝ) + 1) ^ (s.re + 1) :=
            Real.rpow_le_rpow hN0.le (by linarith) (by linarith)
  calc _ ≤ ‖((N + 1 : ℕ) : ℂ) * ((N + 1 : ℕ) : ℂ) ^ s‖ + ‖(N : ℂ) * (N : ℂ) ^ s‖ :=
        norm_sub_le _ _
    _ ≤ _ := by rw [h1]; linarith
/-- **Step E**, pointwise: the difference integrand is `≤ K (N+1)^{σ₀+θ} (1+|t|)^{ε-θ-1}`. -/
theorem norm_diff_F_le (hRH : RiemannHypothesis) {ε θ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {σ₀ : ℝ} (h1 : 1 / 2 < σ₀) (h2 : σ₀ < 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ), 1 ≤ N → ∀ t : ℝ,
      ‖((N + 1 : ℕ) : ℂ) * F (N + 1 : ℕ) ((σ₀ : ℂ) + t * I) - (N : ℂ) * F N ((σ₀ : ℂ) + t * I)‖
        ≤ K * ((N : ℝ) + 1) ^ (σ₀ + θ) * (1 + |t|) ^ (ε - θ - 1) := by
  obtain ⟨C, hC0, hC⟩ := norm_invZ_le hRH hε (δ := σ₀ - 1 / 2) (by linarith) (by linarith)
  set m := min σ₀ 1 with hm
  have hm0 : 0 < m := lt_min (by linarith) one_pos
  refine ⟨2 * C * 2 * 2 * (2 / m), by positivity, fun N hN t => ?_⟩
  set s : ℂ := (σ₀ : ℂ) + t * I with hsdef
  have hsre : s.re = σ₀ := by simp [hsdef]
  have hsim : s.im = t := by simp [hsdef]
  have hre0 : 0 < s.re := by linarith
  set u := 1 + |t| with hu
  have hu0 : 0 < u := by positivity
  set P : ℝ := (N : ℝ) + 1 with hP
  have hP0 : 0 < P := by positivity
  have ha : m * u / 2 ≤ ‖s‖ := by
    have := norm_ge_of_re_pos hre0
    rw [hsre, hsim] at this
    exact this
  have hb : u / 2 ≤ ‖s + 1‖ := by
    have := norm_add_one_ge hre0.le
    rwa [hsim] at this
  have ha0 : 0 < ‖s‖ := lt_of_lt_of_le (by positivity) ha
  have hb0 : 0 < ‖s + 1‖ := lt_of_lt_of_le (by positivity) hb
  -- the algebraic form of the difference
  set d : ℂ := ((N + 1 : ℕ) : ℂ) * ((N + 1 : ℕ) : ℂ) ^ s - (N : ℂ) * (N : ℂ) ^ s with hd
  have hD : ((N + 1 : ℕ) : ℂ) * F (N + 1 : ℕ) s - (N : ℂ) * F N s = invZ s * d / (s * (s + 1)) := by
    simp only [F, hd]
    push_cast
    ring
  rw [hD, norm_div, norm_mul, norm_mul]
  -- bounds on the pieces
  have hinv : ‖invZ s‖ ≤ 2 * C * u ^ ε := by
    have := hC s (by rw [hsre]; linarith) (by rw [hsre]; linarith)
    rw [hsim] at this
    refine this.trans ?_
    have : (|t| + 2) ^ ε ≤ 2 * u ^ ε := by
      calc (|t| + 2) ^ ε ≤ (2 * u) ^ ε := Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg t]) hε.le
        _ = 2 ^ ε * u ^ ε := Real.mul_rpow (by norm_num) hu0.le
        _ ≤ 2 * u ^ ε := by
          gcongr
          exact Real.rpow_le_self_of_one_le (by norm_num) hε1
    nlinarith
  have hdX := norm_diff_le_triv hre0.le N
  have hdY := norm_diff_le_mvt hre0.le N hN
  rw [hsre] at hdX hdY
  have hdI := le_rpow_mul_rpow (by positivity) (by positivity) hdX hdY hθ0 hθ1
  have hPexp : P ^ ((σ₀ + 1) * θ) * P ^ (σ₀ * (1 - θ)) = P ^ (σ₀ + θ) := by
    rw [← Real.rpow_add hP0]; ring_nf
  have h2θ : (2 : ℝ) ^ θ ≤ 2 := Real.rpow_le_self_of_one_le (by norm_num) hθ1
  have hdI' : ‖d‖ ≤ 2 * (P ^ (σ₀ + θ) * ‖s + 1‖ ^ (1 - θ)) := by
    calc ‖d‖ ≤ (2 * P ^ (σ₀ + 1)) ^ θ * (‖s + 1‖ * P ^ σ₀) ^ (1 - θ) := hdI
      _ = 2 ^ θ * (P ^ (σ₀ + θ) * ‖s + 1‖ ^ (1 - θ)) := by
        rw [Real.mul_rpow (by norm_num) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hP0.le, ← Real.rpow_mul hP0.le, ← hPexp]
        ring
      _ ≤ 2 * (P ^ (σ₀ + θ) * ‖s + 1‖ ^ (1 - θ)) := by gcongr
  have hbθ : ‖s + 1‖ ^ (1 - θ) / ‖s + 1‖ ≤ 2 * u ^ (-θ) := by
    have e1 : ‖s + 1‖ ^ (1 - θ) / ‖s + 1‖ = (‖s + 1‖ ^ θ)⁻¹ := by
      rw [Real.rpow_sub hb0, Real.rpow_one]
      have : 0 < ‖s + 1‖ ^ θ := Real.rpow_pos_of_pos hb0 θ
      field_simp
    have e2 : ((u / 2) ^ θ)⁻¹ = 2 ^ θ * u ^ (-θ) := by
      rw [Real.div_rpow hu0.le (by norm_num), Real.rpow_neg hu0.le]
      have : 0 < u ^ θ := Real.rpow_pos_of_pos hu0 θ
      have : 0 < (2 : ℝ) ^ θ := Real.rpow_pos_of_pos (by norm_num) θ
      field_simp
    rw [e1]
    calc (‖s + 1‖ ^ θ)⁻¹ ≤ ((u / 2) ^ θ)⁻¹ := by
          apply inv_anti₀ (Real.rpow_pos_of_pos (by positivity) θ)
          exact Real.rpow_le_rpow (by positivity) hb hθ0
      _ = 2 ^ θ * u ^ (-θ) := e2
      _ ≤ 2 * u ^ (-θ) := by gcongr
  have ha' : 1 / ‖s‖ ≤ 2 / m * u ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one]
    calc 1 / ‖s‖ ≤ 1 / (m * u / 2) := one_div_le_one_div_of_le (by positivity) ha
      _ = 2 / m * u⁻¹ := by field_simp
  have hinv0 : 0 ≤ 2 * C * u ^ ε := by positivity
  calc ‖invZ s‖ * ‖d‖ / (‖s‖ * ‖s + 1‖)
      = ‖invZ s‖ * ‖d‖ * (1 / ‖s‖) * (1 / ‖s + 1‖) := by field_simp
    _ ≤ (2 * C * u ^ ε) * (2 * (P ^ (σ₀ + θ) * ‖s + 1‖ ^ (1 - θ))) * (1 / ‖s‖) *
          (1 / ‖s + 1‖) := by gcongr
    _ = (2 * C * u ^ ε) * (2 * P ^ (σ₀ + θ)) * (1 / ‖s‖) *
          (‖s + 1‖ ^ (1 - θ) / ‖s + 1‖) := by ring
    _ ≤ (2 * C * u ^ ε) * (2 * P ^ (σ₀ + θ)) * (2 / m * u ^ (-1 : ℝ)) *
          (2 * u ^ (-θ)) := by gcongr
    _ = 2 * C * 2 * 2 * (2 / m) * P ^ (σ₀ + θ) * (u ^ ε * u ^ (-1 : ℝ) * u ^ (-θ)) := by ring
    _ = 2 * C * 2 * 2 * (2 / m) * P ^ (σ₀ + θ) * u ^ (ε - θ - 1) := by
        rw [show ε - θ - 1 = ε + (-1) + (-θ) by ring, Real.rpow_add hu0, Real.rpow_add hu0]
end Mertens

-- Source https://raw.githubusercontent.com/senamakel/mertens-rh/cbe542d652065099b289bb6599f32bc7d955f733/Mertens/Main.lean

/-!
# Step F: assembly of Littlewood's theorem `RH ⇒ M(x) = O(x^{1/2+ε})`
-/

namespace Mertens

open Complex MeasureTheory Filter Set Topology Asymptotics
/-- Under RH, for `0 < ε ≤ 1/4`: `|M(N)| ≤ K (N+1)^{1/2+3ε}` for all `N ≥ 1`. -/
theorem abs_mertens_nat_le (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 1 ≤ N →
      |(mertens N : ℝ)| ≤ K * ((N : ℝ) + 1) ^ (1 / 2 + 3 * ε) := by
  set σ₀ : ℝ := 1 / 2 + ε with hσ₀
  have h1 : 1 / 2 < σ₀ := by linarith
  have h2 : σ₀ < 2 := by linarith
  obtain ⟨K, hK0, hK⟩ := norm_diff_F_le hRH hε (by linarith) (θ := 2 * ε) (by linarith)
    (by linarith) h1 h2
  set J : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-(1 + ε)) with hJ
  have hint : Integrable fun t : ℝ => (1 + |t|) ^ (-(1 + ε)) := by
    simpa using Erdos985.Analytic.PerronAux.integrable_one_add_abs_rpow
      (show (1 : ℝ) < 1 + ε by linarith) 0
  have hJ0 : 0 ≤ J := integral_nonneg fun t => by positivity
  refine ⟨1 / (2 * Real.pi) * K * J + 1, by positivity, fun N hN => ?_⟩
  have hpos : ∀ M : ℕ, 1 ≤ M → (0 : ℝ) < M := fun M hM => by exact_mod_cast hM
  have e := mertens_nat_eq N
  have hi1 : Integrable fun t : ℝ =>
      ((N + 1 : ℕ) : ℂ) * F (N + 1 : ℕ) ((σ₀ : ℂ) + t * I) :=
    (integrable_F_line hRH (hpos _ (by omega)) h1 h2 le_rfl h2.le).const_mul _
  have hi2 : Integrable fun t : ℝ => (N : ℂ) * F N ((σ₀ : ℂ) + t * I) :=
    (integrable_F_line hRH (hpos _ hN) h1 h2 le_rfl h2.le).const_mul _
  rw [cesA_eq hRH h1 h2 (N + 1) (by omega), cesA_eq hRH h1 h2 N hN, ← mul_sub,
    ← integral_sub hi1 hi2] at e
  have hnorm : |(mertens N : ℝ)| = ‖((mertens N : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]
  set β : ℝ := 1 / 2 + 3 * ε
  have hβ : σ₀ + 2 * ε = β := by rw [hσ₀]; ring
  have hexp : ε - 2 * ε - 1 = -(1 + ε) := by ring
  have hbound : ‖∫ t : ℝ, (((N + 1 : ℕ) : ℂ) * F (N + 1 : ℕ) ((σ₀ : ℂ) + t * I) -
      (N : ℂ) * F N ((σ₀ : ℂ) + t * I))‖ ≤ K * ((N : ℝ) + 1) ^ β * J := by
    rw [hJ, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hint.const_mul _) (Eventually.of_forall fun t => ?_)
    have := hK N hN t
    rwa [hβ, hexp] at this
  have hpi : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hnorm, e, norm_mul, hpi]
  have hP : 0 ≤ ((N : ℝ) + 1) ^ β := by positivity
  calc 1 / (2 * Real.pi) * ‖∫ t : ℝ, (((N + 1 : ℕ) : ℂ) * F (N + 1 : ℕ) ((σ₀ : ℂ) + t * I) -
        (N : ℂ) * F N ((σ₀ : ℂ) + t * I))‖
      ≤ 1 / (2 * Real.pi) * (K * ((N : ℝ) + 1) ^ β * J) := by gcongr
    _ = (1 / (2 * Real.pi) * K * J) * ((N : ℝ) + 1) ^ β := by ring
    _ ≤ (1 / (2 * Real.pi) * K * J + 1) * ((N : ℝ) + 1) ^ β := by nlinarith
/-- **Littlewood (1912)**: under RH, `M(x) = O(x^{1/2+ε})` for every `ε > 0`. -/
theorem mertens_of_RH (hRH : RiemannHypothesis) : MertensBound := by
  intro ε' hε'
  set ε := min (ε' / 3) (1 / 4) with hεdef
  have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε3 : 3 * ε ≤ ε' := by have := min_le_left (ε' / 3) (1 / 4); linarith
  have hε4 : ε ≤ 1 / 4 := min_le_right _ _
  obtain ⟨K, hK0, hK⟩ := abs_mertens_nat_le hRH hε0 hε4
  refine IsBigO.of_bound (4 * K) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  set N := ⌊x⌋₊ with hNdef
  have hN : 1 ≤ N := Nat.one_le_floor_iff _ |>.mpr hx
  have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hm : mertens x = mertens (N : ℝ) := by
    rw [mertens, mertens, Nat.floor_natCast]
  set β : ℝ := 1 / 2 + 3 * ε with hβdef
  have hx0 : 0 < x := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx0 _), hm]
  have h1 := hK N hN
  have h2 : ((N : ℝ) + 1) ^ β ≤ (2 * x) ^ β :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  have h3 : (2 * x) ^ β = 2 ^ β * x ^ β := Real.mul_rpow (by norm_num) hx0.le
  have h4 : (2 : ℝ) ^ β ≤ 4 := by
    calc (2 : ℝ) ^ β ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [hβdef]; linarith)
      _ = 4 := by norm_num
  have h5 : x ^ β ≤ x ^ (1 / 2 + ε') := Real.rpow_le_rpow_of_exponent_le hx (by rw [hβdef]; linarith)
  have hxβ : 0 ≤ x ^ β := by positivity
  calc |(mertens (N : ℝ) : ℝ)| ≤ K * ((N : ℝ) + 1) ^ β := h1
    _ ≤ K * (2 ^ β * x ^ β) := by rw [← h3]; gcongr
    _ ≤ K * (4 * x ^ (1 / 2 + ε')) := by gcongr
    _ = 4 * K * x ^ (1 / 2 + ε') := by ring
end Mertens

end

section

open Asymptotics Filter Finset OMA.S_oeis_a070548

namespace OMA.OeisA070548

lemma sign_sub_eq_sum_moebius (n : ℕ) :
    (countSign 1 n : ℝ) - countSign (-1) n =
      ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ) := by
  classical
  unfold countSign
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rcases ArithmeticFunction.moebius_eq_or k with h | h | h <;> norm_num [h]

lemma positive_density_of_moebius_mean_zero
    (hSquarefree : Tendsto (fun n : ℕ => ((countSign 1 n : ℝ) + countSign (-1) n) / n)
      atTop (nhds (6 / Real.pi ^ 2)))
    (hMertens : Tendsto (fun n : ℕ =>
      (∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ)) / n) atTop (nhds 0)) :
    Tendsto (fun n : ℕ => (countSign 1 n : ℝ) / n) atTop (nhds (3 / Real.pi ^ 2)) := by
  convert (hSquarefree.add hMertens).div_const (2 : ℝ) using 1
  · funext n
    rw [← sign_sub_eq_sum_moebius]
    ring
  · congr 1
    ring

lemma strict_bound_of_moebius_bigO
    (hMertens : ∀ δ : ℝ, 0 < δ →
      (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ)) =O[atTop]
        (fun n : ℕ => (n : ℝ) ^ (1 / 2 + δ))) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      |(countSign 1 n : ℝ) - countSign (-1) n| < (n : ℝ) ^ (1 / 2 + ε) := by
  intro ε hε
  obtain ⟨C, hC⟩ := isBigO_iff.mp (hMertens (ε / 2) (by positivity))
  have hpow := (tendsto_rpow_atTop (y := ε / 2) (by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine eventually_atTop.mp ?_
  filter_upwards [hC, hpow.eventually_gt_atTop C, eventually_ge_atTop (1 : ℕ)] with n hCn hCn' hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hn0 _)] at hCn
  rw [sign_sub_eq_sum_moebius]
  calc
    |∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ)| ≤ C * (n : ℝ) ^ (1 / 2 + ε / 2) := hCn
    _ < (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (1 / 2 + ε / 2) :=
      mul_lt_mul_of_pos_right hCn' (Real.rpow_pos_of_pos hn0 _)
    _ = (n : ℝ) ^ (1 / 2 + ε) := by
      rw [← Real.rpow_add hn0]
      congr 1
      ring

end OMA.OeisA070548

end

open Asymptotics Filter Finset OMA.S_oeis_a070548

theorem OMA.solution : type_of% @OMA.S_oeis_a070548.main := by
  refine ⟨OMA.OeisA070548.squarefree_density, ?_, ?_⟩
  · intro hRH
    apply OMA.OeisA070548.strict_bound_of_moebius_bigO
    intro δ hδ
    have h := (Mertens.mertens_of_RH hRH δ hδ).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, Mertens.mertens, Nat.floor_natCast, Int.cast_sum] using h
  · exact OMA.OeisA070548.positive_density_of_moebius_mean_zero
      OMA.OeisA070548.squarefree_density OMA.OeisA070548.moebius_mean_zero
