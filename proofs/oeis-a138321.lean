import OMAStatements.S_oeis_a138321
import Mathlib

/-!
# Proof of `OMA.S_oeis_a138321.main`

We prove that if `mertens3 n → B3`, then `F n - H n → B3 - Real.eulerMascheroniConstant`,
where
- `F n = ∑ k ∈ (Finset.Icc 1 n).filter Squarefree, 1 / (Nat.totient k : ℝ)`,
- `H n = ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ)`,
- `mertens3 n = Real.log n - ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log p / p`.

Let `Psum := ∑' p : ℕ, if p.Prime then Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) else 0`.
The proof splits into two independent halves:
1. `F n - H n → Psum` via the cubefree multiplicative Dirichlet convolution `F = g * H`,
   with `∑' d, g d = 1` and `∑' d, g d * Real.log d = -Psum`.
2. `Tendsto mertens3 atTop (nhds B3) → B3 - γ = Psum` via Abel summation of
   `∑ (Λ n - 1) / n^(1 + σ)` as `σ → 0+` combined with the pole asymptotics of
   `riemannZeta` and `-deriv riemannZeta / riemannZeta` at `s = 1`.
-/

namespace OEISA138321

open Filter Topology Finset BigOperators Real
open OMA.S_oeis_a138321
open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt

/-- The prime series `∑_{p prime} log p / (p (p - 1))`. -/
private noncomputable def Psum : ℝ :=
  ∑' p : ℕ, if p.Prime then Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) else 0

/-! ### Section 1: Harmonic number bounds and asymptotics -/

private lemma H_eq_harmonic (n : ℕ) : H n = (harmonic n : ℝ) := by
  rw [H, harmonic, Rat.cast_sum]
  symm
  refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢
    omega
  · intro i _ j _ hij
    dsimp only at hij
    omega
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_Icc] at hk
    refine ⟨k - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩
  · intro i _
    simp [one_div]

private lemma H_zero : H 0 = 0 := by
  simp [H]

private lemma H_succ (n : ℕ) : H (n + 1) = H n + 1 / ((n + 1 : ℕ) : ℝ) := by
  rw [H_eq_harmonic, H_eq_harmonic, harmonic_succ]
  push_cast
  ring

private lemma H_mono : Monotone H := by
  intro m n hmn
  rw [H, H]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hmn)
    (fun k _ _ => by positivity)

private lemma log_add_one_le_H (m : ℕ) : Real.log ((m : ℝ) + 1) ≤ H m := by
  have h0 : Real.eulerMascheroniSeq 0 ≤ Real.eulerMascheroniSeq m :=
    Real.strictMono_eulerMascheroniSeq.monotone (Nat.zero_le m)
  rw [Real.eulerMascheroniSeq_zero, Real.eulerMascheroniSeq] at h0
  rw [H_eq_harmonic]
  linarith

private lemma H_le_one_add_log {n : ℕ} (hn : 1 ≤ n) : H n ≤ 1 + Real.log n := by
  have h1 : Real.eulerMascheroniSeq' n ≤ Real.eulerMascheroniSeq' 1 :=
    Real.strictAnti_eulerMascheroniSeq'.antitone hn
  rw [Real.eulerMascheroniSeq'_one, Real.eulerMascheroniSeq'] at h1
  have hn0 : n ≠ 0 := by omega
  simp only [hn0, ↓reduceIte] at h1
  rw [H_eq_harmonic]
  linarith

private lemma tendsto_H_sub_log :
    Tendsto (fun n : ℕ => H n - Real.log n) atTop (nhds Real.eulerMascheroniConstant) := by
  simpa only [H_eq_harmonic] using Real.tendsto_harmonic_sub_log

private lemma H_sub_H_div_le {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    H n - H (n / d) ≤ 1 + Real.log d := by
  have hn1 : 1 ≤ n := hd.trans hdn
  have hH_upper : H n ≤ 1 + Real.log n := H_le_one_add_log hn1
  have hH_lower : Real.log (((n / d : ℕ) : ℝ) + 1) ≤ H (n / d) := log_add_one_le_H (n / d)
  have hlt : (n : ℝ) < (d : ℝ) * (((n / d : ℕ) : ℝ) + 1) := by
    exact_mod_cast Nat.lt_mul_div_succ n (by omega : 0 < d)
  have hpos_m : (0 : ℝ) < ((n / d : ℕ) : ℝ) + 1 := by positivity
  have hpos_n : (0 : ℝ) < (n : ℝ) := by positivity
  have hdiv_le : (n : ℝ) / (((n / d : ℕ) : ℝ) + 1) ≤ (d : ℝ) :=
    (div_le_iff₀ hpos_m).mpr hlt.le
  have hlog : Real.log (n : ℝ) - Real.log (((n / d : ℕ) : ℝ) + 1) ≤ Real.log (d : ℝ) := by
    rw [← Real.log_div hpos_n.ne' hpos_m.ne']
    exact Real.log_le_log (div_pos hpos_n hpos_m) hdiv_le
  linarith

private lemma tendsto_H_div_sub_H {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun n : ℕ => H (n / d) - H n) atTop (nhds (-Real.log d)) := by
  have hdiv_top : Tendsto (fun n : ℕ => n / d) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b * d, fun n hn => ?_⟩
    exact (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr hn
  have h1 : Tendsto (fun n : ℕ => H (n / d) - Real.log (n / d : ℕ)) atTop
      (nhds Real.eulerMascheroniConstant) :=
    tendsto_H_sub_log.comp hdiv_top
  have h2 : Tendsto (fun n : ℕ => H n - Real.log n) atTop (nhds Real.eulerMascheroniConstant) :=
    tendsto_H_sub_log
  have hratio : Tendsto (fun n : ℕ => ((n / d : ℕ) : ℝ) / (n : ℝ)) atTop (nhds (1 / (d : ℝ))) := by
    have hd_pos : (0 : ℝ) < d := by positivity
    have hlow : Tendsto (fun n : ℕ => 1 / (d : ℝ) - 1 / (n : ℝ)) atTop (nhds (1 / (d : ℝ))) := by
      simpa using (tendsto_const_nhds (x := 1 / (d : ℝ))).sub
        (tendsto_one_div_atTop_nhds_zero_nat)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by positivity
      have hlt : (n : ℝ) < (d : ℝ) * (((n / d : ℕ) : ℝ) + 1) := by
        exact_mod_cast Nat.lt_mul_div_succ n (by omega : 0 < d)
      have h1' : (n : ℝ) / (d : ℝ) - 1 < ((n / d : ℕ) : ℝ) := by
        have := (div_lt_iff₀ hd_pos).mpr (by linarith : (n : ℝ) < (((n / d : ℕ) : ℝ) + 1) * (d : ℝ))
        linarith
      have h2' : ((n : ℝ) / (d : ℝ) - 1) / (n : ℝ) ≤ ((n / d : ℕ) : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right h1'.le hn_pos.le
      have h3' : ((n : ℝ) / (d : ℝ) - 1) / (n : ℝ) = 1 / (d : ℝ) - 1 / (n : ℝ) := by
        field_simp
      linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by positivity
      have hle : ((n / d : ℕ) : ℝ) * (d : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self n d
      have hle2 : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) := (le_div_iff₀ hd_pos).mpr hle
      have hle3 : ((n / d : ℕ) : ℝ) / (n : ℝ) ≤ ((n : ℝ) / (d : ℝ)) / (n : ℝ) :=
        div_le_div_of_nonneg_right hle2 hn_pos.le
      have h4 : ((n : ℝ) / (d : ℝ)) / (n : ℝ) = 1 / (d : ℝ) := by field_simp
      linarith
  have hlog : Tendsto (fun n : ℕ => Real.log ((n / d : ℕ) : ℝ) - Real.log (n : ℝ)) atTop
      (nhds (-Real.log d)) := by
    have hd_pos : (0 : ℝ) < d := by positivity
    have hcont : ContinuousAt Real.log (1 / (d : ℝ)) :=
      Real.continuousAt_log (by positivity)
    have hcomp := (hcont.tendsto.comp hratio)
    rw [one_div, Real.log_inv] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop d] with n hn
    have hnd_pos : (0 : ℝ) < ((n / d : ℕ) : ℝ) := by
      have : 1 ≤ n / d := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by omega)
      positivity
    have hn_pos : (0 : ℝ) < n := by
      have : 1 ≤ n := hd.trans hn
      positivity
    exact Real.log_div hnd_pos.ne' hn_pos.ne'
  have hcomb := (h1.sub h2).add hlog
  simp only [sub_self, zero_add] at hcomb
  exact hcomb.congr (fun n => by ring)

/-! ### Section 2: Radical, cubefree numbers, and the multiplicative function `g` -/

/-- The radical `rad d = ∏_{p ∣ d} p`. -/
private def rad (d : ℕ) : ℕ := ∏ p ∈ d.primeFactors, p

/-- `d` is positive and cubefree (`v_p(d) ≤ 2` for every prime `p`). -/
private def isCubefree (d : ℕ) : Prop :=
  d ≠ 0 ∧ ∀ p ∈ d.primeFactors, d.factorization p ≤ 2

private instance : DecidablePred isCubefree := fun d =>
  inferInstanceAs (Decidable (d ≠ 0 ∧ ∀ p ∈ d.primeFactors, d.factorization p ≤ 2))

private lemma isCubefree_iff (d : ℕ) :
    isCubefree d ↔ d ≠ 0 ∧ ∀ p, d.factorization p ≤ 2 := by
  constructor
  · rintro ⟨hd, h⟩
    refine ⟨hd, fun p => ?_⟩
    by_cases hp : p ∈ d.primeFactors
    · exact h p hp
    · have : d.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
      omega
  · rintro ⟨hd, h⟩
    exact ⟨hd, fun p _ => h p⟩

private lemma rad_pos (d : ℕ) : 0 < rad d :=
  Finset.prod_pos (fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos)

private lemma rad_ne_zero (d : ℕ) : rad d ≠ 0 := (rad_pos d).ne'

private lemma rad_factorization (d p : ℕ) :
    (rad d).factorization p = if p ∈ d.primeFactors then 1 else 0 := by
  unfold rad
  rw [Nat.factorization_prod (fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero)]
  simp only [Finsupp.finsetSum_apply]
  have hterm : ∀ q ∈ d.primeFactors, q.factorization p = if q = p then 1 else 0 := by
    intro q hq
    have hq_prime := Nat.prime_of_mem_primeFactors hq
    rw [hq_prime.factorization]
    simp [Finsupp.single_apply]
  rw [Finset.sum_congr rfl hterm]
  simp

private lemma rad_squarefree (d : ℕ) : Squarefree (rad d) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hsq
  have hle : (p * p).factorization p ≤ (rad d).factorization p :=
    (Nat.factorization_le_iff_dvd (mul_ne_zero hp.ne_zero hp.ne_zero) (rad_ne_zero d)).mpr hsq p
  rw [Nat.factorization_mul hp.ne_zero hp.ne_zero, Finsupp.add_apply,
    hp.factorization_self, rad_factorization] at hle
  split_ifs at hle <;> omega

private lemma rad_dvd {d : ℕ} (hd : d ≠ 0) : rad d ∣ d := by
  rw [← Nat.factorization_le_iff_dvd (rad_ne_zero d) hd]
  intro p
  rw [rad_factorization]
  split_ifs with hp
  · have hne : d.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    omega
  · exact Nat.zero_le _

private lemma rad_eq_self_of_squarefree {c : ℕ} (hc : Squarefree c) : rad c = c := by
  apply Nat.eq_of_factorization_eq (rad_ne_zero c) hc.ne_zero
  intro p
  rw [rad_factorization]
  split_ifs with hp
  · have hge : 1 ≤ c.factorization p := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp)
    have hle : c.factorization p ≤ 1 := hc.natFactorization_le_one p
    omega
  · exact (Finsupp.notMem_support_iff.mp hp).symm

private lemma rad_mul_of_coprime {m n : ℕ} (h : m.Coprime n) : rad (m * n) = rad m * rad n := by
  unfold rad
  rw [h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors]

private lemma div_rad_dvd {d : ℕ} (hd : isCubefree d) : d / rad d ∣ rad d := by
  have hd0 : d ≠ 0 := hd.1
  have hmul : rad d * (d / rad d) = d := Nat.mul_div_cancel' (rad_dvd hd0)
  have hb0 : d / rad d ≠ 0 := by
    intro h
    rw [h, mul_zero] at hmul
    exact hd0 hmul.symm
  rw [← Nat.factorization_le_iff_dvd hb0 (rad_ne_zero d)]
  intro p
  have hfac : (rad d).factorization p + (d / rad d).factorization p = d.factorization p := by
    rw [← Finsupp.add_apply, ← Nat.factorization_mul (rad_ne_zero d) hb0, hmul]
  have hle2 : d.factorization p ≤ 2 := (isCubefree_iff d).mp hd |>.2 p
  rw [rad_factorization] at hfac ⊢
  by_cases hp : p ∈ d.primeFactors
  · simp only [hp, ↓reduceIte] at hfac ⊢
    omega
  · simp only [hp, ↓reduceIte] at hfac ⊢
    have : d.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
    omega

private lemma isCubefree_mul_of_dvd {c b : ℕ} (hc : Squarefree c) (hb : b ∣ c) :
    isCubefree (c * b) := by
  have hc0 : c ≠ 0 := hc.ne_zero
  have hb0 : b ≠ 0 := ne_zero_of_dvd_ne_zero hc0 hb
  rw [isCubefree_iff]
  refine ⟨mul_ne_zero hc0 hb0, fun p => ?_⟩
  rw [Nat.factorization_mul hc0 hb0, Finsupp.add_apply]
  have h1 : c.factorization p ≤ 1 := hc.natFactorization_le_one p
  have h2 : b.factorization p ≤ c.factorization p :=
    (Nat.factorization_le_iff_dvd hb0 hc0).mpr hb p
  omega

private lemma rad_mul_of_dvd {c b : ℕ} (hc : Squarefree c) (hb : b ∣ c) :
    rad (c * b) = c := by
  have hc0 : c ≠ 0 := hc.ne_zero
  have hb0 : b ≠ 0 := ne_zero_of_dvd_ne_zero hc0 hb
  have hpf : (c * b).primeFactors = c.primeFactors := by
    rw [Nat.primeFactors_mul hc0 hb0, Finset.union_eq_left.mpr (Nat.primeFactors_mono hb hc0)]
  unfold rad
  rw [hpf]
  exact rad_eq_self_of_squarefree hc

private lemma mul_div_rad_of_dvd {c b : ℕ} (hc : Squarefree c) (hb : b ∣ c) :
    c * b / rad (c * b) = b := by
  rw [rad_mul_of_dvd hc hb, Nat.mul_div_cancel_left b (Nat.pos_of_ne_zero hc.ne_zero)]

/-- The cubefree multiplicative convolution kernel `g`. -/
private noncomputable def g (d : ℕ) : ℝ :=
  if isCubefree d then
    (μ (d / rad d) : ℝ) / ((rad d : ℝ) * (Nat.totient (rad d) : ℝ))
  else 0

private lemma g_zero : g 0 = 0 := by
  simp [g, isCubefree]

private lemma g_mul_of_dvd {c b : ℕ} (hc : Squarefree c) (hb : b ∣ c) :
    g (c * b) = (μ b : ℝ) / ((c : ℝ) * (Nat.totient c : ℝ)) := by
  rw [g, if_pos (isCubefree_mul_of_dvd hc hb), mul_div_rad_of_dvd hc hb, rad_mul_of_dvd hc hb]

private lemma g_one : g 1 = 1 := by
  have h := g_mul_of_dvd squarefree_one (dvd_refl 1)
  simpa using h

private lemma g_prime {p : ℕ} (hp : p.Prime) :
    g p = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have h := g_mul_of_dvd hp.squarefree (one_dvd p)
  rw [mul_one, ArithmeticFunction.moebius_apply_one, Int.cast_one, Nat.totient_prime hp,
    Nat.cast_sub hp.one_le, Nat.cast_one] at h
  exact h

private lemma g_prime_sq {p : ℕ} (hp : p.Prime) :
    g (p ^ 2) = -1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have h := g_mul_of_dvd hp.squarefree (dvd_refl p)
  rw [← sq, ArithmeticFunction.moebius_apply_prime hp, Int.cast_neg, Int.cast_one,
    Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one] at h
  exact h

private lemma g_prime_pow_ge_three {p k : ℕ} (hp : p.Prime) (hk : 3 ≤ k) :
    g (p ^ k) = 0 := by
  have hnot : ¬ isCubefree (p ^ k) := by
    rw [isCubefree_iff]
    rintro ⟨_, h⟩
    have := h p
    rw [hp.factorization_pow, Finsupp.single_eq_same] at this
    omega
  simp [g, hnot]

private lemma g_mul_of_coprime {m n : ℕ} (hmn : m.Coprime n) : g (m * n) = g m * g n := by
  by_cases hm : m = 0
  · subst hm; simp [g_zero]
  by_cases hn : n = 0
  · subst hn; simp [g_zero]
  have hcf_iff : isCubefree (m * n) ↔ isCubefree m ∧ isCubefree n := by
    simp only [isCubefree_iff]
    constructor
    · rintro ⟨_, h⟩
      refine ⟨⟨hm, fun p => ?_⟩, ⟨hn, fun p => ?_⟩⟩
      · have := h p; rw [Nat.factorization_mul hm hn, Finsupp.add_apply] at this; omega
      · have := h p; rw [Nat.factorization_mul hm hn, Finsupp.add_apply] at this; omega
    · rintro ⟨⟨_, hm'⟩, ⟨_, hn'⟩⟩
      refine ⟨mul_ne_zero hm hn, fun p => ?_⟩
      rw [Nat.factorization_mul hm hn, Finsupp.add_apply]
      by_cases hpm : p ∈ m.primeFactors
      · have hpn : p ∉ n.primeFactors := Finset.disjoint_left.mp hmn.disjoint_primeFactors hpm
        have : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hpn
        have := hm' p; omega
      · have : m.factorization p = 0 := Finsupp.notMem_support_iff.mp hpm
        have := hn' p; omega
  by_cases hcf : isCubefree (m * n)
  · obtain ⟨hcfm, hcfn⟩ := hcf_iff.mp hcf
    simp only [g, hcf, hcfm, hcfn, ↓reduceIte]
    have hrad : rad (m * n) = rad m * rad n := rad_mul_of_coprime hmn
    have hrad_cop : (rad m).Coprime (rad n) := hmn.coprime_dvd_left (rad_dvd hm) |>.coprime_dvd_right (rad_dvd hn)
    have htot : Nat.totient (rad (m * n)) = Nat.totient (rad m) * Nat.totient (rad n) := by
      rw [hrad, Nat.totient_mul hrad_cop]
    have hdiv : m * n / rad (m * n) = (m / rad m) * (n / rad n) := by
      rw [hrad]
      have h1 : rad m * (m / rad m) = m := Nat.mul_div_cancel' (rad_dvd hm)
      have h2 : rad n * (n / rad n) = n := Nat.mul_div_cancel' (rad_dvd hn)
      have h3 : (rad m * rad n) * ((m / rad m) * (n / rad n)) = m * n := by
        calc (rad m * rad n) * ((m / rad m) * (n / rad n))
            = (rad m * (m / rad m)) * (rad n * (n / rad n)) := by ring
          _ = m * n := by rw [h1, h2]
      rw [← h3, Nat.mul_div_cancel_left _ (Nat.mul_pos (rad_pos m) (rad_pos n))]
    have hdiv_cop : (m / rad m).Coprime (n / rad n) :=
      (hmn.coprime_dvd_left (Nat.div_dvd_of_dvd (rad_dvd hm))).coprime_dvd_right
        (Nat.div_dvd_of_dvd (rad_dvd hn))
    have hmu : μ (m * n / rad (m * n)) = μ (m / rad m) * μ (n / rad n) := by
      rw [hdiv]
      exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hdiv_cop
    rw [hmu, htot, hrad]
    push_cast
    ring
  · have hnot : ¬ (isCubefree m ∧ isCubefree n) := fun h => hcf (hcf_iff.mpr h)
    rw [not_and_or] at hnot
    rcases hnot with h1 | h1 <;> simp [g, hcf, h1]

/-! ### Section 3: Dirichlet convolution identity `F n = ∑ d ≤ n, g d * H (n / d)` -/

private noncomputable def gAF : ArithmeticFunction ℝ :=
  ⟨g, g_zero⟩

private noncomputable def invAF : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else 1 / (n : ℝ), by simp⟩

private noncomputable def fSqAF : ArithmeticFunction ℝ :=
  ⟨fun k => if Squarefree k then 1 / (Nat.totient k : ℝ) else 0, by simp [not_squarefree_zero]⟩

private lemma isMultiplicative_gAF : gAF.IsMultiplicative := by
  refine ⟨g_one, fun {m n} hmn => g_mul_of_coprime hmn⟩

private lemma isMultiplicative_invAF : invAF.IsMultiplicative := by
  refine ⟨by simp [invAF], fun {m n} _ => ?_⟩
  by_cases hm : m = 0
  · subst hm; simp [invAF]
  by_cases hn : n = 0
  · subst hn; simp [invAF]
  simp only [invAF, ArithmeticFunction.coe_mk, mul_eq_zero, hm, hn, or_self, ↓reduceIte]
  push_cast
  ring

private lemma isMultiplicative_fSqAF : fSqAF.IsMultiplicative := by
  refine ⟨by simp [fSqAF], fun {m n} hmn => ?_⟩
  simp only [fSqAF, ArithmeticFunction.coe_mk, Nat.squarefree_mul hmn]
  by_cases hm : Squarefree m <;> by_cases hn : Squarefree n
  · simp only [hm, hn, and_self, ↓reduceIte, Nat.totient_mul hmn]
    push_cast
    ring
  · simp [hm, hn]
  · simp [hm, hn]
  · simp [hm, hn]

private lemma gAF_mul_invAF : gAF * invAF = fSqAF := by
  rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers (gAF * invAF)
    (isMultiplicative_gAF.mul isMultiplicative_invAF) fSqAF isMultiplicative_fSqAF]
  intro p k hp
  let emb : ℕ ↪ ℕ × ℕ :=
    ⟨fun i => (p ^ i, p ^ (k - i)), fun i j h => by
      have h1 := congrArg (fun x => x.1.factorization p) h
      simpa [hp.factorization_pow] using h1⟩
  have hanti : (p ^ k).divisorsAntidiagonal = (Finset.range (k + 1)).map emb := by
    ext ⟨a, b⟩
    simp only [Nat.mem_divisorsAntidiagonal, Finset.mem_map, Finset.mem_range]
    constructor
    · rintro ⟨hab, _⟩
      obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp ⟨b, hab.symm⟩
      refine ⟨i, Nat.lt_succ_of_le hi, ?_⟩
      have hmul : p ^ i * b = p ^ i * p ^ (k - i) := by
        rw [hab, ← pow_add, Nat.add_sub_cancel' hi]
      have hb : p ^ (k - i) = b := (Nat.mul_left_cancel (pow_pos hp.pos i) hmul).symm
      exact Prod.ext rfl hb
    · rintro ⟨i, hi, hpair⟩
      have ha : p ^ i = a := congrArg Prod.fst hpair
      have hb : p ^ (k - i) = b := congrArg Prod.snd hpair
      subst ha; subst hb
      exact ⟨by rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt_succ hi)], pow_ne_zero k hp.ne_zero⟩
  rw [ArithmeticFunction.mul_apply, hanti, Finset.sum_map]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : 2 ≤ p := hp.two_le
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast this
    linarith
  have hterm : ∀ i ∈ Finset.range (k + 1),
      gAF (emb i).1 * invAF (emb i).2 = g (p ^ i) / ((p : ℝ) ^ (k - i)) := by
    intro i _
    change gAF (p ^ i) * invAF (p ^ (k - i)) = g (p ^ i) / ((p : ℝ) ^ (k - i))
    simp [gAF, invAF, hp.ne_zero, div_eq_mul_inv]
  rw [Finset.sum_congr rfl hterm]
  rcases k with _ | _ | _ | k'
  · -- k = 0
    simp [g_one, fSqAF]
  · -- k = 1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, pow_zero, pow_one, Nat.sub_self, g_one, g_prime hp, div_one]
    simp only [fSqAF, ArithmeticFunction.coe_mk, hp.squarefree, ↓reduceIte,
      Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
    field_simp
    ring
  · -- k = 2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, pow_zero, pow_one, Nat.sub_self, show 2 - 1 = 1 from rfl,
      g_one, g_prime hp, g_prime_sq hp, div_one]
    have hnsq : ¬ Squarefree (p ^ 2) := by
      intro h
      have := h.natFactorization_le_one p
      rw [hp.factorization_pow, Finsupp.single_eq_same] at this
      omega
    simp only [fSqAF, ArithmeticFunction.coe_mk, hnsq, ↓reduceIte]
    field_simp
    ring
  · -- k = k' + 3
    have hnsq : ¬ Squarefree (p ^ (k' + 3)) := by
      intro h
      have := h.natFactorization_le_one p
      rw [hp.factorization_pow, Finsupp.single_eq_same] at this
      omega
    simp only [fSqAF, ArithmeticFunction.coe_mk, hnsq, ↓reduceIte]
    have hsub : Finset.range 3 ⊆ Finset.range (k' + 3 + 1) := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, pow_one, g_one, g_prime hp, g_prime_sq hp]
      have he1 : k' + 3 - 0 = k' + 3 := by omega
      have he2 : k' + 3 - 1 = k' + 2 := by omega
      have he3 : k' + 3 - 2 = k' + 1 := by omega
      rw [he1, he2, he3]
      have hpow1 : (p : ℝ) ^ (k' + 3) = (p : ℝ) ^ (k' + 1) * (p : ℝ) ^ 2 := by ring
      have hpow2 : (p : ℝ) ^ (k' + 2) = (p : ℝ) ^ (k' + 1) * (p : ℝ) := by ring
      rw [hpow1, hpow2]
      have hpk_pos : (0 : ℝ) < (p : ℝ) ^ (k' + 1) := by positivity
      field_simp
      ring
    · intro i hi hi3
      simp only [Finset.mem_range] at hi hi3
      rw [g_prime_pow_ge_three hp (by omega), zero_div]

private lemma F_eq_sum_g_mul_H (n : ℕ) :
    F n = ∑ d ∈ Finset.Icc 1 n, g d * H (n / d) := by
  have hF : F n = ∑ k ∈ Finset.Icc 1 n, fSqAF k := by
    rw [F, Finset.sum_filter]
    rfl
  rw [hF, ← gAF_mul_invAF]
  have h1 : ∑ k ∈ Finset.Icc 1 n, (gAF * invAF) k =
      ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ k.divisors, g d * (1 / ((k / d : ℕ) : ℝ)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun d m => gAF d * invAF m)]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hk0 : k ≠ 0 := by omega
    have hdvd : d ∣ k := Nat.dvd_of_mem_divisors hd
    have hkd0 : k / d ≠ 0 := by
      intro h
      have hmul := Nat.mul_div_cancel' hdvd
      rw [h, mul_zero] at hmul
      exact hk0 hmul.symm
    simp [gAF, invAF, hkd0]
  rw [h1]
  -- Swap the order of summation: {(k, d) | 1 ≤ k ≤ n, d ∣ k} ↔ {(d, m) | 1 ≤ d ≤ n, 1 ≤ m ≤ n/d}
  have h2 : ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ k.divisors, g d * (1 / ((k / d : ℕ) : ℝ)) =
      ∑ d ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 (n / d), g d * (1 / (m : ℝ)) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij (fun x => ⟨x.2, x.1 / x.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨k, d⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hx ⊢
      obtain ⟨⟨hk1, hkn⟩, hdvd, hk0⟩ := hx
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hdn : d ≤ n := (Nat.le_of_dvd (by omega) hdvd).trans hkn
      have hkd1 : 1 ≤ k / d := by
        have hmul := Nat.mul_div_cancel' hdvd
        by_contra h
        push Not at h
        have h0 : k / d = 0 := Nat.lt_one_iff.mp h
        rw [h0, mul_zero] at hmul
        omega
      have hkdn : k / d ≤ n / d := Nat.div_le_div_right hkn
      exact ⟨⟨hd1, hdn⟩, ⟨hkd1, hkdn⟩⟩
    · rintro ⟨k1, d1⟩ hx1 ⟨k2, d2⟩ hx2 heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      obtain ⟨rfl, hdiv⟩ := heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors] at hx1 hx2
      have hk1 : d1 * (k1 / d1) = k1 := Nat.mul_div_cancel' hx1.2.1
      have hk2 : d1 * (k2 / d1) = k2 := Nat.mul_div_cancel' hx2.2.1
      have hk : k1 = k2 := by rw [← hk1, ← hk2, hdiv]
      subst hk
      rfl
    · rintro ⟨d, m⟩ hy
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at hy
      obtain ⟨⟨hd1, hdn⟩, ⟨hm1, hmn⟩⟩ := hy
      refine ⟨⟨d * m, d⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
        have hdm1 : 1 ≤ d * m := Nat.mul_pos hd1 hm1
        have hdmn : d * m ≤ n := by
          calc d * m ≤ d * (n / d) := Nat.mul_le_mul_left d hmn
            _ ≤ n := Nat.mul_div_le n d
        exact ⟨⟨hdm1, hdmn⟩, dvd_mul_right d m, by omega⟩
      · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
        exact Nat.mul_div_cancel_left m (by omega)
    · intro x _
      rfl
  rw [h2]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.mul_sum, H]

/-! ### Section 4: Absolute convergence of `∑' d, |g d| * (2 + Real.log d)` -/

private lemma totient_of_squarefree {c : ℕ} (hc : Squarefree c) :
    Nat.totient c = ∏ p ∈ c.primeFactors, (p - 1) := by
  have h1 : c = ∏ p ∈ c.primeFactors, p := (rad_eq_self_of_squarefree hc).symm
  have hprod : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      Nat.totient (∏ p ∈ s, p) = ∏ p ∈ s, (p - 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert p s hps ih =>
      intro hprime
      rw [Finset.prod_insert hps, Finset.prod_insert hps]
      have hp : p.Prime := hprime p (Finset.mem_insert_self p s)
      have hs : ∀ q ∈ s, q.Prime := fun q hq => hprime q (Finset.mem_insert_of_mem hq)
      have hcop : p.Coprime (∏ q ∈ s, q) := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        have hq' := hs q hq
        exact (hp.coprime_iff_not_dvd).mpr fun hdvd =>
          hps ((Nat.prime_dvd_prime_iff_eq hp hq').mp hdvd ▸ hq)
      rw [Nat.totient_mul hcop, Nat.totient_prime hp, ih hs]
  conv_lhs => rw [h1]
  exact hprod c.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)

private lemma divisors_card_of_squarefree {c : ℕ} (hc : Squarefree c) :
    c.divisors.card = 2 ^ c.primeFactors.card := by
  have h1 : c = ∏ p ∈ c.primeFactors, p := (rad_eq_self_of_squarefree hc).symm
  have hprod : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      (∏ p ∈ s, p).divisors.card = 2 ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert p s hps ih =>
      intro hprime
      rw [Finset.prod_insert hps, Finset.card_insert_of_notMem hps, pow_succ']
      have hp : p.Prime := hprime p (Finset.mem_insert_self p s)
      have hs : ∀ q ∈ s, q.Prime := fun q hq => hprime q (Finset.mem_insert_of_mem hq)
      have hcop : p.Coprime (∏ q ∈ s, q) := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        have hq' := hs q hq
        exact (hp.coprime_iff_not_dvd).mpr fun hdvd =>
          hps ((Nat.prime_dvd_prime_iff_eq hp hq').mp hdvd ▸ hq)
      rw [hcop.card_divisors_mul, ih hs, hp.divisors, Finset.card_pair hp.ne_one.symm]
  conv_lhs => rw [h1]
  exact hprod c.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)

private lemma two_pow_primeFactors_div_totient_le {c : ℕ} (hc : Squarefree c) :
    ((2 : ℝ) ^ c.primeFactors.card) / (Nat.totient c : ℝ) ≤
      (14 : ℝ) ^ 7 / Real.sqrt (c : ℝ) := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hc.ne_zero
  have htot_pos : (0 : ℝ) < (Nat.totient c : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hc.ne_zero)
  have hsqrt_pos : 0 < Real.sqrt (c : ℝ) := Real.sqrt_pos.mpr hc_pos
  rw [div_le_div_iff₀ htot_pos hsqrt_pos]
  -- Goal: 2^|pf| * √c ≤ 14^7 * φ(c), equivalently ∏_{p ∣ c} (2 * √p / (p - 1)) ≤ 14^7
  have hsqrt_c : Real.sqrt (c : ℝ) = ∏ p ∈ c.primeFactors, Real.sqrt (p : ℝ) := by
    have h1 : (c : ℝ) = ∏ p ∈ c.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod]
      exact_mod_cast (rad_eq_self_of_squarefree hc).symm
    rw [h1]
    exact Real.sqrt_prod c.primeFactors (fun p _ => Nat.cast_nonneg p)
  have htot_c : (Nat.totient c : ℝ) = ∏ p ∈ c.primeFactors, ((p : ℝ) - 1) := by
    rw [totient_of_squarefree hc, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
  have h2_c : (2 : ℝ) ^ c.primeFactors.card = ∏ _p ∈ c.primeFactors, (2 : ℝ) := by
    simp
  rw [h2_c, hsqrt_c, htot_c, ← Finset.prod_mul_distrib]
  have hratio : ∀ p ∈ c.primeFactors, 0 < ((p : ℝ) - 1) := by
    intro p hp
    have : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast this
    linarith
  have hprod_div : (∏ p ∈ c.primeFactors, (2 * Real.sqrt (p : ℝ))) /
      (∏ p ∈ c.primeFactors, ((p : ℝ) - 1)) =
      ∏ p ∈ c.primeFactors, (2 * Real.sqrt (p : ℝ) / ((p : ℝ) - 1)) := by
    rw [Finset.prod_div_distrib]
  suffices h : ∏ p ∈ c.primeFactors, (2 * Real.sqrt (p : ℝ) / ((p : ℝ) - 1)) ≤ (14 : ℝ) ^ 7 by
    rw [← hprod_div] at h
    have hden_pos : 0 < ∏ p ∈ c.primeFactors, ((p : ℝ) - 1) := Finset.prod_pos hratio
    exact (div_le_iff₀ hden_pos).mp h
  have hbound : ∀ p ∈ c.primeFactors,
      2 * Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ≤ if p < 7 then (14 : ℝ) else 1 := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hpm1 : 0 < (p : ℝ) - 1 := by linarith
    split_ifs with hlt
    · have hp7 : (p : ℝ) ≤ 7 := by exact_mod_cast hlt.le
      have hsq : Real.sqrt (p : ℝ) ≤ 7 := by
        calc Real.sqrt (p : ℝ) ≤ Real.sqrt (7 ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = 7 := Real.sqrt_sq (by norm_num)
      rw [div_le_iff₀ hpm1]
      nlinarith
    · push Not at hlt
      have hp7 : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hlt
      rw [div_le_one hpm1]
      have hsq : (2 * Real.sqrt (p : ℝ)) ^ 2 ≤ ((p : ℝ) - 1) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        nlinarith
      nlinarith [Real.sqrt_nonneg (p : ℝ)]
  calc ∏ p ∈ c.primeFactors, (2 * Real.sqrt (p : ℝ) / ((p : ℝ) - 1))
      ≤ ∏ p ∈ c.primeFactors, (if p < 7 then (14 : ℝ) else 1) := by
        refine Finset.prod_le_prod (fun p hp => ?_) hbound
        exact div_nonneg (by positivity) (hratio p hp).le
    _ = ∏ _p ∈ c.primeFactors.filter (· < 7), (14 : ℝ) := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    _ = (14 : ℝ) ^ (c.primeFactors.filter (· < 7)).card := by simp
    _ ≤ (14 : ℝ) ^ 7 := by
        have hsub : c.primeFactors.filter (· < 7) ⊆ Finset.range 7 := fun p hp =>
          Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
        have hcard : (c.primeFactors.filter (· < 7)).card ≤ 7 := by
          simpa using Finset.card_le_card hsub
        exact pow_le_pow_right₀ (by norm_num) hcard

private lemma two_add_two_log_le {c : ℕ} (hc : 1 ≤ c) :
    2 + 2 * Real.log (c : ℝ) ≤ 10 * (c : ℝ) ^ (1 / 4 : ℝ) := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hrpow_ge_one : (1 : ℝ) ≤ (c : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hc1 (by norm_num)
  have hlog_le : Real.log ((c : ℝ) ^ (1 / 4 : ℝ)) ≤ (c : ℝ) ^ (1 / 4 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hc_pos _)
  rw [Real.log_rpow hc_pos] at hlog_le
  linarith

private lemma summable_abs_g_mul_two_add_log :
    Summable (fun d : ℕ => |g d| * (2 + Real.log d)) := by
  let w : ℕ → ℝ := fun d => |g d| * (2 + Real.log d)
  have hw_nonneg : ∀ d : ℕ, 0 ≤ w d := by
    intro d
    by_cases hd : d = 0
    · simp [w, hd, g_zero]
    · have : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd)
      exact mul_nonneg (abs_nonneg _) (by linarith)
  have hsum_rpow : Summable (fun c : ℕ => (1 : ℝ) / (c : ℝ) ^ (5 / 4 : ℝ)) := by
    simpa [one_div] using Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 5 / 4)
  refine summable_of_sum_le (c := (10 * (14 : ℝ) ^ 7) * ∑' c : ℕ, (1 : ℝ) / (c : ℝ) ^ (5 / 4 : ℝ))
    hw_nonneg ?_
  intro s
  let N := s.sup id
  let A := (Finset.Icc 1 N).filter Squarefree
  let S := A.biUnion (fun c => c.divisors.image (fun b => c * b))
  have hs_sub : s.filter isCubefree ⊆ S := by
    intro d hd
    rw [Finset.mem_filter] at hd
    obtain ⟨hds, hcf⟩ := hd
    rw [Finset.mem_biUnion]
    refine ⟨rad d, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨rad_pos d, ?_⟩, rad_squarefree d⟩
      have hle_d : rad d ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hcf.1) (rad_dvd hcf.1)
      have hd_N : d ≤ N := Finset.le_sup (f := id) hds
      exact hle_d.trans hd_N
    · rw [Finset.mem_image]
      refine ⟨d / rad d, Nat.mem_divisors.mpr ⟨div_rad_dvd hcf, rad_ne_zero d⟩,
        Nat.mul_div_cancel' (rad_dvd hcf.1)⟩
  have hsplit : ∑ d ∈ s, w d = ∑ d ∈ s.filter isCubefree, w d := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun d _ hd => ?_
    simp only [Finset.mem_filter, not_and] at hd
    have hnot : ¬ isCubefree d := fun h => hd (by assumption) h
    simp [w, g, hnot]
  rw [hsplit]
  have hstep1 : ∑ d ∈ s.filter isCubefree, w d ≤ ∑ d ∈ S, w d :=
    Finset.sum_le_sum_of_subset_of_nonneg hs_sub (fun d _ _ => hw_nonneg d)
  have hstep2 : ∑ d ∈ S, w d ≤ ∑ c ∈ A, ∑ b ∈ c.divisors, w (c * b) := by
    have heq : ∑ d ∈ S, w d = ∑ c ∈ A, ∑ b ∈ c.divisors, w (c * b) := by
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun c hc => ?_
        rw [Finset.sum_image]
        intro b1 _ b2 _ hmul
        have hc0 : c ≠ 0 := (Finset.mem_filter.mp hc).2.ne_zero
        exact mul_left_cancel₀ hc0 hmul
      · intro c1 hc1 c2 hc2 hne
        show Disjoint _ _
        rw [Finset.disjoint_left]
        intro d hd1 hd2
        rw [Finset.mem_image] at hd1 hd2
        obtain ⟨b1, hb1, rfl⟩ := hd1
        obtain ⟨b2, hb2, hmul⟩ := hd2
        have hc1_sq : Squarefree c1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hc1)).2
        have hc2_sq : Squarefree c2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hc2)).2
        have hrad1 := rad_mul_of_dvd hc1_sq (Nat.dvd_of_mem_divisors hb1)
        have hrad2 := rad_mul_of_dvd hc2_sq (Nat.dvd_of_mem_divisors hb2)
        rw [hmul] at hrad2
        exact hne (hrad1.symm.trans hrad2)
    exact heq.le
  have hstep3 : ∀ c ∈ A, ∑ b ∈ c.divisors, w (c * b) ≤
      (10 * (14 : ℝ) ^ 7) * ((1 : ℝ) / (c : ℝ) ^ (5 / 4 : ℝ)) := by
    intro c hcA
    rw [Finset.mem_filter, Finset.mem_Icc] at hcA
    obtain ⟨⟨hc1, _⟩, hc_sq⟩ := hcA
    have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
    have htot_pos : (0 : ℝ) < (Nat.totient c : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hterm : ∀ b ∈ c.divisors, w (c * b) ≤
        (2 + 2 * Real.log (c : ℝ)) / ((c : ℝ) * (Nat.totient c : ℝ)) := by
      intro b hb
      have hbdvd : b ∣ c := Nat.dvd_of_mem_divisors hb
      have hb_pos : 0 < b := Nat.pos_of_dvd_of_pos hbdvd (by omega)
      have hb_le : b ≤ c := Nat.le_of_dvd (by omega) hbdvd
      have hgcb : |g (c * b)| = 1 / ((c : ℝ) * (Nat.totient c : ℝ)) := by
        rw [g_mul_of_dvd hc_sq hbdvd, abs_div, abs_of_pos (mul_pos hc_pos htot_pos)]
        have hmu : |(μ b : ℝ)| = 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree (hc_sq.squarefree_of_dvd hbdvd)
        rw [hmu]
      have hlogcb : Real.log ((c * b : ℕ) : ℝ) ≤ 2 * Real.log (c : ℝ) := by
        rw [Nat.cast_mul, Real.log_mul hc_pos.ne' (by positivity)]
        have : Real.log (b : ℝ) ≤ Real.log (c : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast hb_le)
        linarith
      simp only [w, hgcb]
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (by linarith) (mul_pos hc_pos htot_pos).le
    calc ∑ b ∈ c.divisors, w (c * b)
        ≤ ∑ _b ∈ c.divisors, (2 + 2 * Real.log (c : ℝ)) / ((c : ℝ) * (Nat.totient c : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (c.divisors.card : ℝ) * ((2 + 2 * Real.log (c : ℝ)) / ((c : ℝ) * (Nat.totient c : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((2 : ℝ) ^ c.primeFactors.card / (Nat.totient c : ℝ)) *
            ((2 + 2 * Real.log (c : ℝ)) / (c : ℝ)) := by
          rw [divisors_card_of_squarefree hc_sq, Nat.cast_pow, Nat.cast_ofNat]
          ring
      _ ≤ ((14 : ℝ) ^ 7 / Real.sqrt (c : ℝ)) * ((10 * (c : ℝ) ^ (1 / 4 : ℝ)) / (c : ℝ)) := by
          refine mul_le_mul (two_pow_primeFactors_div_totient_le hc_sq) ?_ ?_ (by positivity)
          · exact div_le_div_of_nonneg_right (two_add_two_log_le hc1) hc_pos.le
          · exact div_nonneg (by have := Real.log_nonneg (by exact_mod_cast hc1 : (1 : ℝ) ≤ c); linarith) hc_pos.le
      _ = (10 * (14 : ℝ) ^ 7) * ((1 : ℝ) / (c : ℝ) ^ (5 / 4 : ℝ)) := by
          rw [Real.sqrt_eq_rpow]
          have hpow : (c : ℝ) ^ (1 / 2 : ℝ) * (c : ℝ) = (c : ℝ) ^ (1 / 4 : ℝ) * (c : ℝ) ^ (5 / 4 : ℝ) := by
            calc (c : ℝ) ^ (1 / 2 : ℝ) * (c : ℝ)
                = (c : ℝ) ^ (1 / 2 : ℝ) * (c : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = (c : ℝ) ^ ((1 / 2 : ℝ) + 1) := (Real.rpow_add hc_pos _ _).symm
              _ = (c : ℝ) ^ ((1 / 4 : ℝ) + (5 / 4 : ℝ)) := by norm_num
              _ = (c : ℝ) ^ (1 / 4 : ℝ) * (c : ℝ) ^ (5 / 4 : ℝ) := Real.rpow_add hc_pos _ _
          have hr1 : (0 : ℝ) < (c : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hc_pos _
          have hr2 : (0 : ℝ) < (c : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hc_pos _
          have hr3 : (0 : ℝ) < (c : ℝ) ^ (5 / 4 : ℝ) := Real.rpow_pos_of_pos hc_pos _
          field_simp
          nlinarith
  calc ∑ d ∈ s.filter isCubefree, w d
      ≤ ∑ c ∈ A, ∑ b ∈ c.divisors, w (c * b) := hstep1.trans hstep2
    _ ≤ ∑ c ∈ A, (10 * (14 : ℝ) ^ 7) * ((1 : ℝ) / (c : ℝ) ^ (5 / 4 : ℝ)) :=
        Finset.sum_le_sum hstep3
    _ = (10 * (14 : ℝ) ^ 7) * ∑ c ∈ A, (1 : ℝ) / (c : ℝ) ^ (5 / 4 : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ (10 * (14 : ℝ) ^ 7) * ∑' c : ℕ, (1 : ℝ) / (c : ℝ) ^ (5 / 4 : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact hsum_rpow.sum_le_tsum A (fun c _ => by positivity)

private lemma summable_abs_g : Summable (fun d : ℕ => |g d|) := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun d => ?_) summable_abs_g_mul_two_add_log
  by_cases hd : d = 0
  · simp [hd, g_zero]
  · have hlog : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd)
    nlinarith [abs_nonneg (g d)]

private lemma summable_g : Summable g := summable_abs_g.of_abs

private lemma summable_abs_g_mul_log : Summable (fun d : ℕ => |g d * Real.log d|) := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun d => ?_) summable_abs_g_mul_two_add_log
  by_cases hd : d = 0
  · simp [hd, g_zero]
  · have hlog : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd)
    rw [abs_mul, abs_of_nonneg hlog]
    nlinarith [abs_nonneg (g d)]

private lemma summable_g_mul_log : Summable (fun d : ℕ => g d * Real.log d) :=
  summable_abs_g_mul_log.of_abs

/-! ### Section 5: Regrouping `g` by radical to evaluate `∑' d, g d = 1` and `∑' d, g d * log d = -Psum` -/

private lemma tsum_eq_sum_range_add_tail {f : ℕ → ℝ} (hf : Summable f) (M : ℕ) :
    ∑' d : ℕ, f d = (∑ d ∈ Finset.range M, f d) + ∑' d : ℕ, if M ≤ d then f d else 0 := by
  have h1 : Summable (fun d : ℕ => if d < M then f d else 0) :=
    summable_of_ne_finset_zero (s := Finset.range M) (fun d hd => by
      rw [Finset.mem_range] at hd; simp [hd])
  have h2 : Summable (fun d : ℕ => if M ≤ d then f d else 0) :=
    hf.indicator {d : ℕ | M ≤ d} |>.congr (fun d => by simp [Set.indicator_apply])
  have hadd : ∀ d : ℕ, f d = (if d < M then f d else 0) + (if M ≤ d then f d else 0) := by
    intro d
    by_cases h : d < M
    · have h' : ¬ M ≤ d := by omega
      simp [h, h']
    · have h' : M ≤ d := by omega
      simp [h, h']
  rw [tsum_congr hadd, h1.tsum_add h2]
  congr 1
  rw [tsum_eq_sum (s := Finset.range M) (fun d hd => by rw [Finset.mem_range] at hd; simp [hd])]
  exact Finset.sum_congr rfl (fun d hd => by rw [Finset.mem_range] at hd; simp [hd])

private lemma tendsto_grouped_sum_of_g (h : ℕ → ℝ) (hs : Summable (fun d : ℕ => |g d * h d|)) :
    Tendsto (fun N : ℕ => ∑ c ∈ (Finset.Icc 1 N).filter Squarefree,
      ∑ b ∈ c.divisors, g (c * b) * h (c * b)) atTop (nhds (∑' d : ℕ, g d * h d)) := by
  have hs_gh : Summable (fun d : ℕ => g d * h d) := hs.of_abs
  -- Define S N = {c * b | c ∈ A N, b ∣ c}
  let A : ℕ → Finset ℕ := fun N => (Finset.Icc 1 N).filter Squarefree
  let S : ℕ → Finset ℕ := fun N => (A N).biUnion (fun c => c.divisors.image (fun b => c * b))
  have hsum_eq : ∀ N : ℕ,
      ∑ c ∈ A N, ∑ b ∈ c.divisors, g (c * b) * h (c * b) = ∑ d ∈ S N, g d * h d := by
    intro N
    symm
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun c hc => ?_
      rw [Finset.sum_image]
      intro b1 _ b2 _ heq
      have hc0 : c ≠ 0 := (Finset.mem_filter.mp hc).2.ne_zero
      exact mul_left_cancel₀ hc0 heq
    · intro c1 hc1 c2 hc2 hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      rw [Finset.mem_image] at hd1 hd2
      obtain ⟨b1, hb1, rfl⟩ := hd1
      obtain ⟨b2, hb2, heq⟩ := hd2
      have hc1_sq : Squarefree c1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hc1)).2
      have hc2_sq : Squarefree c2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hc2)).2
      have hrad1 := rad_mul_of_dvd hc1_sq (Nat.dvd_of_mem_divisors hb1)
      have hrad2 := rad_mul_of_dvd hc2_sq (Nat.dvd_of_mem_divisors hb2)
      rw [heq] at hrad2
      exact hne (hrad1.symm.trans hrad2)
  change Tendsto (fun N : ℕ => ∑ c ∈ A N, ∑ b ∈ c.divisors, g (c * b) * h (c * b))
    atTop (nhds (∑' d : ℕ, g d * h d))
  simp_rw [hsum_eq]
  -- Show (∑ d ∈ S N, g d * h d) → ∑' d, g d * h d by bounding the complement by the tail d ≥ N + 1
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail : Tendsto (fun N : ℕ => ∑' d : ℕ, |g d * h d| - ∑ d ∈ Finset.range (N + 1), |g d * h d|)
      atTop (nhds 0) := by
    have := hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    simpa using (tendsto_const_nhds (x := ∑' d : ℕ, |g d * h d|)).sub this
  rw [Metric.tendsto_atTop] at htail
  obtain ⟨N0, hN0⟩ := htail ε hε
  refine ⟨N0, fun N hN => ?_⟩
  rw [Real.dist_eq]
  have hdiff : ∑ d ∈ S N, g d * h d - ∑' d : ℕ, g d * h d =
      -(∑' d : ℕ, if d ∉ S N then g d * h d else 0) := by
    have hsplit : ∑' d : ℕ, g d * h d =
        (∑ d ∈ S N, g d * h d) + ∑' d : ℕ, if d ∉ S N then g d * h d else 0 := by
      have h1 : Summable (fun d : ℕ => if d ∈ S N then g d * h d else 0) :=
        summable_of_ne_finset_zero (s := S N) (fun d hd => by simp [hd])
      have h2 : Summable (fun d : ℕ => if d ∉ S N then g d * h d else 0) :=
        hs_gh.indicator (S N : Set ℕ)ᶜ |>.congr (fun d => by simp [Set.indicator_apply])
      have hadd : ∀ d : ℕ, g d * h d =
          (if d ∈ S N then g d * h d else 0) + (if d ∉ S N then g d * h d else 0) := by
        intro d; by_cases hd : d ∈ S N <;> simp [hd]
      rw [tsum_congr hadd, h1.tsum_add h2]
      congr 1
      rw [tsum_eq_sum (s := S N) (fun d hd => by simp [hd])]
      exact Finset.sum_congr rfl (fun d hd => by simp [hd])
    linarith
  rw [hdiff, abs_neg]
  have h_not_mem_summable : Summable (fun d : ℕ => if d ∉ S N then |g d * h d| else 0) :=
    hs.indicator (S N : Set ℕ)ᶜ |>.congr (fun d => by simp [Set.indicator_apply])
  have h_gt_summable : Summable (fun d : ℕ => if N + 1 ≤ d then |g d * h d| else 0) :=
    hs.indicator {d : ℕ | N + 1 ≤ d} |>.congr (fun d => by simp [Set.indicator_apply])
  have hle1 : |∑' d : ℕ, if d ∉ S N then g d * h d else 0| ≤
      ∑' d : ℕ, if d ∉ S N then |g d * h d| else 0 := by
    have hnorm := norm_tsum_le_tsum_norm (f := fun d : ℕ => if d ∉ S N then g d * h d else 0)
    have heq_norm : (fun d : ℕ => ‖if d ∉ S N then g d * h d else 0‖) =
        (fun d : ℕ => if d ∉ S N then |g d * h d| else 0) := by
      ext d; split_ifs <;> simp [Real.norm_eq_abs]
    rw [heq_norm] at hnorm
    exact hnorm h_not_mem_summable
  have hle2 : ∑' d : ℕ, (if d ∉ S N then |g d * h d| else 0) ≤
      ∑' d : ℕ, (if N + 1 ≤ d then |g d * h d| else 0) := by
    refine h_not_mem_summable.tsum_le_tsum (fun d => ?_) h_gt_summable
    by_cases hgt : N + 1 ≤ d
    · simp only [hgt, ↓reduceIte]
      by_cases hd : d ∈ S N
      · simp [hd]; positivity
      · simp [hd]
    · simp only [hgt, ↓reduceIte]
      by_cases hcf : isCubefree d
      · have hdS : d ∈ S N := by
          rw [Finset.mem_biUnion]
          refine ⟨rad d, ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_Icc]
            refine ⟨⟨rad_pos d, ?_⟩, rad_squarefree d⟩
            have hle_d : rad d ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hcf.1) (rad_dvd hcf.1)
            omega
          · rw [Finset.mem_image]
            exact ⟨d / rad d, Nat.mem_divisors.mpr ⟨div_rad_dvd hcf, rad_ne_zero d⟩,
              Nat.mul_div_cancel' (rad_dvd hcf.1)⟩
        simp [hdS]
      · simp [g, hcf]
  have htail_eq : ∑' d : ℕ, (if N + 1 ≤ d then |g d * h d| else 0) =
      ∑' d : ℕ, |g d * h d| - ∑ d ∈ Finset.range (N + 1), |g d * h d| := by
    linarith [tsum_eq_sum_range_add_tail hs (N + 1)]
  have hlt := hN0 N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg] at hlt
  · linarith
  · rw [← htail_eq]
    exact tsum_nonneg (fun d => by split_ifs <;> positivity)

private lemma sum_moebius_divisors (c : ℕ) :
    (∑ b ∈ c.divisors, (μ b : ℝ)) = if c = 1 then 1 else 0 := by
  have h := congr_arg (fun f : ArithmeticFunction ℤ => (f c : ℝ))
    ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun d m => μ d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) m)] at h
  have h1 : ∀ d ∈ c.divisors, μ d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) (c / d) = μ d := by
    intro d hd
    have hc0 : c ≠ 0 := (Nat.mem_divisors.mp hd).2
    have hdvd : d ∣ c := (Nat.mem_divisors.mp hd).1
    have hcd0 : c / d ≠ 0 := by
      intro h0
      have hmul := Nat.mul_div_cancel' hdvd
      rw [h0, mul_zero] at hmul
      exact hc0 hmul.symm
    simp [ArithmeticFunction.zeta_apply, hcd0]
  rw [Finset.sum_congr rfl h1] at h
  simp only [Int.cast_sum] at h
  rw [h]
  simp [ArithmeticFunction.one_apply]

private lemma tsum_g : ∑' d : ℕ, g d = 1 := by
  have ht := tendsto_grouped_sum_of_g (fun _ => 1) (by simpa using summable_abs_g)
  simp only [mul_one] at ht
  have hconst : ∀ N : ℕ, 1 ≤ N →
      ∑ c ∈ (Finset.Icc 1 N).filter Squarefree, ∑ b ∈ c.divisors, g (c * b) = 1 := by
    intro N hN
    have hinner : ∀ c ∈ (Finset.Icc 1 N).filter Squarefree,
        ∑ b ∈ c.divisors, g (c * b) = if c = 1 then 1 else 0 := by
      intro c hc
      have hcsq : Squarefree c := (Finset.mem_filter.mp hc).2
      have hrewrite : ∑ b ∈ c.divisors, g (c * b) =
          (∑ b ∈ c.divisors, (μ b : ℝ)) / ((c : ℝ) * (Nat.totient c : ℝ)) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun b hb => g_mul_of_dvd hcsq (Nat.dvd_of_mem_divisors hb)
      rw [hrewrite, sum_moebius_divisors]
      split_ifs with hc1
      · subst hc1; simp
      · simp
    rw [Finset.sum_congr rfl hinner]
    have h1mem : 1 ∈ (Finset.Icc 1 N).filter Squarefree :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hN⟩, squarefree_one⟩
    simp [h1mem]
  have ht1 : Tendsto (fun N : ℕ => ∑ c ∈ (Finset.Icc 1 N).filter Squarefree,
      ∑ b ∈ c.divisors, g (c * b)) atTop (nhds 1) :=
    tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop 1] with N hN; exact (hconst N hN).symm)
  exact tendsto_nhds_unique ht ht1

private lemma summable_prime_term :
    Summable (fun p : ℕ => if p.Prime then Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) else 0) := by
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) summable_abs_g_mul_log
  · split_ifs with hp
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
    · exact le_rfl
  · split_ifs with hp
    · rw [g_prime hp]
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hpos : 0 ≤ Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) :=
        div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
      rw [one_div_mul_eq_div, abs_of_nonneg hpos]
    · exact abs_nonneg _

private lemma tsum_g_mul_log : ∑' d : ℕ, g d * Real.log d = -Psum := by
  have ht := tendsto_grouped_sum_of_g (fun d => Real.log d) summable_abs_g_mul_log
  have hinner : ∀ c : ℕ, Squarefree c →
      ∑ b ∈ c.divisors, g (c * b) * Real.log ((c * b : ℕ) : ℝ) =
        -(if c.Prime then Real.log c / ((c : ℝ) * ((c : ℝ) - 1)) else 0) := by
    intro c hcsq
    have hc0 : c ≠ 0 := hcsq.ne_zero
    have hrewrite : ∑ b ∈ c.divisors, g (c * b) * Real.log ((c * b : ℕ) : ℝ) =
        (Real.log (c : ℝ) * (∑ b ∈ c.divisors, (μ b : ℝ)) +
          ∑ b ∈ c.divisors, (μ b : ℝ) * Real.log (b : ℝ)) /
          ((c : ℝ) * (Nat.totient c : ℝ)) := by
      rw [add_div, Finset.mul_sum, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hbdvd : b ∣ c := Nat.dvd_of_mem_divisors hb
      have hb0 : b ≠ 0 := ne_zero_of_dvd_ne_zero hc0 hbdvd
      rw [g_mul_of_dvd hcsq hbdvd, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      ring
    rw [hrewrite, sum_moebius_divisors]
    have hfirst : Real.log (c : ℝ) * (if c = 1 then (1 : ℝ) else 0) = 0 := by
      split_ifs with hc1
      · subst hc1; simp
      · simp
    rw [hfirst, zero_add]
    have hsecond : ∑ b ∈ c.divisors, (μ b : ℝ) * Real.log (b : ℝ) = -Λ c := by
      simpa [ArithmeticFunction.log_apply] using ArithmeticFunction.sum_moebius_mul_log_eq (n := c)
    rw [hsecond]
    by_cases hp : c.Prime
    · simp only [hp, ↓reduceIte, ArithmeticFunction.vonMangoldt_apply_prime hp,
        Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
      ring
    · simp only [hp, ↓reduceIte, neg_zero]
      have hnp : ¬ IsPrimePow c := by
        intro hpp
        obtain ⟨q, k, hq, hk, rfl⟩ := hpp
        have hq' : q.Prime := Nat.prime_iff.mpr hq
        have hk1 : k ≤ 1 := by
          have := hcsq.natFactorization_le_one q
          rw [hq'.factorization_pow, Finsupp.single_eq_same] at this
          exact this
        have hk_eq : k = 1 := by omega
        subst hk_eq
        rw [pow_one] at hp
        exact hp hq'
      rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp]
      simp
  have hsum_eq : ∀ N : ℕ,
      ∑ c ∈ (Finset.Icc 1 N).filter Squarefree,
        ∑ b ∈ c.divisors, g (c * b) * Real.log ((c * b : ℕ) : ℝ) =
      -(∑ p ∈ Finset.range (N + 1),
        if p.Prime then Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) else 0) := by
    intro N
    rw [Finset.sum_congr rfl (fun c hc => hinner c (Finset.mem_filter.mp hc).2)]
    rw [Finset.sum_neg_distrib]
    congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_subset_zero_on_sdiff (s₁ := Finset.Icc 1 N) (s₂ := Finset.range (N + 1)) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_Icc] at hx
      rw [Finset.mem_range]; omega
    · intro x hx
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc] at hx
      have hx0 : x = 0 := by omega
      subst hx0; simp
    · intro x _
      by_cases hp : x.Prime
      · simp [hp, hp.squarefree]
      · simp [hp]
  simp_rw [hsum_eq] at ht
  have ht2 : Tendsto (fun N : ℕ => -(∑ p ∈ Finset.range (N + 1),
      if p.Prime then Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) else 0)) atTop (nhds (-Psum)) :=
    (summable_prime_term.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).neg
  exact tendsto_nhds_unique ht ht2

/-! ### Section 6: Half 1 — `F n - H n → Psum` -/

private lemma tendsto_F_sub_H :
    Tendsto (fun n : ℕ => F n - H n) atTop (nhds Psum) := by
  -- Main term: ∑ d ∈ Icc 1 n, g d * (H (n / d) - H n) → Psum
  let a : ℕ → ℕ → ℝ := fun n d => if 1 ≤ d ∧ d ≤ n then g d * (H (n / d) - H n) else 0
  have hmain : Tendsto (fun n : ℕ => ∑ d ∈ Finset.Icc 1 n, g d * (H (n / d) - H n))
      atTop (nhds Psum) := by
    have htsum_eq : ∀ n : ℕ, ∑ d ∈ Finset.Icc 1 n, g d * (H (n / d) - H n) = ∑' d : ℕ, a n d := by
      intro n
      rw [tsum_eq_sum (s := Finset.Icc 1 n)]
      · exact Finset.sum_congr rfl fun d hd => by
          rw [Finset.mem_Icc] at hd; simp [a, hd]
      · intro d hd
        rw [Finset.mem_Icc] at hd; simp [a, hd]
    simp_rw [htsum_eq]
    have hlim : Psum = ∑' d : ℕ, g d * (-Real.log d) := by
      simp_rw [mul_neg, tsum_neg, tsum_g_mul_log, neg_neg]
    rw [hlim]
    refine tendsto_tsum_of_dominated_convergence summable_abs_g_mul_two_add_log ?_ ?_
    · intro d
      by_cases hd : d = 0
      · subst hd
        simp [a, g_zero]
      · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
        have h1 := (tendsto_H_div_sub_H hd1).const_mul (g d)
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop d] with n hdn
        simp [a, hd1, hdn]
    · filter_upwards with n d
      rw [Real.norm_eq_abs]
      simp only [a]
      split_ifs with h
      · rw [abs_mul]
        have hH_le : H (n / d) ≤ H n := H_mono (Nat.div_le_self n d)
        have habs : |H (n / d) - H n| = H n - H (n / d) := by
          rw [abs_of_nonpos (by linarith)]; ring
        rw [habs]
        have hbd : H n - H (n / d) ≤ 2 + Real.log d :=
          (H_sub_H_div_le h.1 h.2).trans (by linarith)
        exact mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
      · rw [abs_zero]
        by_cases hd0 : d = 0
        · simp [hd0, g_zero]
        · have hlog : 0 ≤ Real.log (d : ℝ) :=
            Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd0)
          exact mul_nonneg (abs_nonneg _) (by linarith)
  -- Tail term: H n * (1 - ∑ d ∈ Icc 1 n, g d) → 0
  have htail : Tendsto (fun n : ℕ => H n * (1 - ∑ d ∈ Finset.Icc 1 n, g d)) atTop (nhds 0) := by
    have hw_tail : Tendsto (fun n : ℕ => ∑' d : ℕ, |g d| * (2 + Real.log d) -
        ∑ d ∈ Finset.range (n + 1), |g d| * (2 + Real.log d)) atTop (nhds 0) := by
      have := summable_abs_g_mul_two_add_log.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      simpa using (tendsto_const_nhds (x := ∑' d : ℕ, |g d| * (2 + Real.log d))).sub this
    refine squeeze_zero_norm' ?_ hw_tail
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_eq_abs, abs_mul]
    have hH_nonneg : 0 ≤ H n := by
      rw [H]; exact Finset.sum_nonneg (fun k _ => by positivity)
    rw [abs_of_nonneg hH_nonneg]
    have h1_sub : 1 - ∑ d ∈ Finset.Icc 1 n, g d = ∑' d : ℕ, if n + 1 ≤ d then g d else 0 := by
      have hts := tsum_eq_sum_range_add_tail summable_g (n + 1)
      rw [tsum_g] at hts
      have hfin : ∑ d ∈ Finset.Icc 1 n, g d = ∑ d ∈ Finset.range (n + 1), g d := by
        refine Finset.sum_subset_zero_on_sdiff (s₁ := Finset.Icc 1 n) (s₂ := Finset.range (n + 1)) ?_ ?_ (fun _ _ => rfl)
        · intro x hx; rw [Finset.mem_Icc] at hx; rw [Finset.mem_range]; omega
        · intro x hx
          rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc] at hx
          have : x = 0 := by omega
          subst this; exact g_zero
      linarith
    rw [h1_sub]
    have hgt_abs : Summable (fun d : ℕ => if n + 1 ≤ d then |g d| else 0) :=
      summable_abs_g.indicator {d : ℕ | n + 1 ≤ d} |>.congr (fun d => by simp [Set.indicator_apply])
    have hgt_w : Summable (fun d : ℕ => if n + 1 ≤ d then |g d| * (2 + Real.log d) else 0) :=
      summable_abs_g_mul_two_add_log.indicator {d : ℕ | n + 1 ≤ d} |>.congr (fun d => by simp [Set.indicator_apply])
    have hnorm_le : |∑' d : ℕ, if n + 1 ≤ d then g d else 0| ≤
        ∑' d : ℕ, if n + 1 ≤ d then |g d| else 0 := by
      have hnorm := norm_tsum_le_tsum_norm (f := fun d : ℕ => if n + 1 ≤ d then g d else 0)
      have heq : (fun d : ℕ => ‖if n + 1 ≤ d then g d else 0‖) =
          (fun d : ℕ => if n + 1 ≤ d then |g d| else 0) := by
        ext d; split_ifs <;> simp [Real.norm_eq_abs]
      rw [heq] at hnorm
      exact hnorm hgt_abs
    have hH_le : H n ≤ 1 + Real.log n := H_le_one_add_log hn
    have hstep : H n * |∑' d : ℕ, if n + 1 ≤ d then g d else 0| ≤
        ∑' d : ℕ, if n + 1 ≤ d then |g d| * (2 + Real.log d) else 0 := by
      calc H n * |∑' d : ℕ, if n + 1 ≤ d then g d else 0|
          ≤ (1 + Real.log n) * ∑' d : ℕ, (if n + 1 ≤ d then |g d| else 0) := by
            refine mul_le_mul hH_le hnorm_le (abs_nonneg _) ?_
            have := Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)
            linarith
        _ = ∑' d : ℕ, (1 + Real.log n) * (if n + 1 ≤ d then |g d| else 0) := (tsum_mul_left).symm
        _ ≤ ∑' d : ℕ, (if n + 1 ≤ d then |g d| * (2 + Real.log d) else 0) := by
            refine (hgt_abs.mul_left (1 + Real.log n)).tsum_le_tsum (fun d => ?_) hgt_w
            split_ifs with hlt
            · have hlog : Real.log (n : ℝ) ≤ Real.log (d : ℝ) :=
                Real.log_le_log (by positivity) (by exact_mod_cast (by omega : n ≤ d))
              nlinarith [abs_nonneg (g d)]
            · simp
    have htail_w_eq : ∑' d : ℕ, (if n + 1 ≤ d then |g d| * (2 + Real.log d) else 0) =
        ∑' d : ℕ, |g d| * (2 + Real.log d) -
          ∑ d ∈ Finset.range (n + 1), |g d| * (2 + Real.log d) := by
      linarith [tsum_eq_sum_range_add_tail summable_abs_g_mul_two_add_log (n + 1)]
    linarith
  have hcomb := hmain.sub htail
  rw [sub_zero] at hcomb
  refine hcomb.congr fun n => ?_
  rw [F_eq_sum_g_mul_H]
  have : ∑ d ∈ Finset.Icc 1 n, g d * (H (n / d) - H n) =
      (∑ d ∈ Finset.Icc 1 n, g d * H (n / d)) - H n * ∑ d ∈ Finset.Icc 1 n, g d := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  linarith

/-! ### Section 7: Half 2 — Identifying `B3 - γ = Psum` via `Λ` and `riemannZeta` -/

/-- `S n = ∑_{k=1}^n Λ(k) / k`. -/
private noncomputable def S (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, Λ k / (k : ℝ)

private lemma S_zero : S 0 = 0 := by simp [S]

private lemma S_succ (n : ℕ) : S (n + 1) = S n + Λ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  unfold S
  rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
  rw [Finset.sum_insert (by simp)]
  ring

/-- The non-prime contribution `if ¬ k.Prime then Λ k / k else 0` sums to `Psum`. -/
private lemma hasSum_nonPrime_vonMangoldt :
    HasSum (fun k : ℕ => if ¬ k.Prime then Λ k / (k : ℝ) else 0) Psum := by
  let f : ℕ → ℝ := fun k => if ¬ k.Prime then Λ k / (k : ℝ) else 0
  let P := {p : ℕ // p.Prime}
  let φ : P × ℕ → ℕ := fun pm => pm.1.1 ^ (pm.2 + 2)
  have hφ_inj : Function.Injective φ := by
    rintro ⟨⟨p1, hp1⟩, m1⟩ ⟨⟨p2, hp2⟩, m2⟩ heq
    simp only [φ] at heq
    have hp_eq : p1 = p2 := by
      have hd1 : p1 ∣ p2 ^ (m2 + 2) := by
        rw [← heq]
        exact dvd_pow_self p1 (by omega)
      exact (Nat.prime_dvd_prime_iff_eq hp1 hp2).mp (hp1.dvd_of_dvd_pow hd1)
    subst hp_eq
    have hm_eq : m1 + 2 = m2 + 2 := Nat.pow_right_injective hp1.two_le heq
    have : m1 = m2 := by omega
    subst this
    rfl
  have hgeom : ∀ p : P, HasSum (fun m : ℕ => Real.log p.1 / ((p.1 : ℝ) ^ (m + 2)))
      (Real.log p.1 / ((p.1 : ℝ) * ((p.1 : ℝ) - 1))) := by
    intro ⟨p, hp⟩
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hlt1 : |(1 / (p : ℝ))| < 1 := by
      rw [abs_of_pos (by positivity), div_lt_one (by positivity)]
      linarith
    have hgs := hasSum_geometric_of_abs_lt_one hlt1
    have hmul := hgs.mul_left (Real.log (p : ℝ) / ((p : ℝ) ^ 2))
    have hval : Real.log (p : ℝ) / (p : ℝ) ^ 2 * (1 - 1 / (p : ℝ))⁻¹ =
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    rw [hval] at hmul
    refine hmul.congr_fun fun m => ?_
    rw [one_div, inv_pow, div_eq_mul_inv, div_eq_mul_inv, pow_add, mul_inv]
    ring
  have hP_hasSum : HasSum (fun p : P => Real.log p.1 / ((p.1 : ℝ) * ((p.1 : ℝ) - 1))) Psum := by
    have h1 := summable_prime_term.hasSum
    rw [← Psum] at h1
    have hsub := (hasSum_subtype_iff_of_support_subset (s := {p : ℕ | p.Prime})
      (f := fun p : ℕ => if p.Prime then Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) else 0)
      (fun p hp => by
        simp only [Function.mem_support, ne_eq] at hp
        by_contra h
        have hnp : ¬ p.Prime := h
        exact hp (if_neg hnp))).mpr h1
    exact hsub.congr_fun (fun p => by
      have hp : Nat.Prime p.1 := p.2
      simp [hp])
  have hprod_hasSum : HasSum (fun pm : P × ℕ => Real.log pm.1.1 / ((pm.1.1 : ℝ) ^ (pm.2 + 2))) Psum := by
    have hnonneg : ∀ pm : P × ℕ, 0 ≤ Real.log pm.1.1 / ((pm.1.1 : ℝ) ^ (pm.2 + 2)) := by
      intro ⟨⟨p, hp⟩, m⟩
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      exact div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
    have hsumm : Summable (fun pm : P × ℕ => Real.log pm.1.1 / ((pm.1.1 : ℝ) ^ (pm.2 + 2))) := by
      rw [summable_prod_of_nonneg hnonneg]
      refine ⟨fun p => (hgeom p).summable, ?_⟩
      simpa only [(hgeom _).tsum_eq] using hP_hasSum.summable
    have hts : ∑' pm : P × ℕ, Real.log pm.1.1 / ((pm.1.1 : ℝ) ^ (pm.2 + 2)) = Psum := by
      rw [hsumm.tsum_prod]
      simp_rw [(hgeom _).tsum_eq]
      exact hP_hasSum.tsum_eq
    exact hts ▸ hsumm.hasSum
  have hcomp : HasSum (f ∘ φ) Psum := by
    refine hprod_hasSum.congr_fun fun ⟨⟨p, hp⟩, m⟩ => ?_
    simp only [Function.comp_apply, f, φ]
    have hnp : ¬ (p ^ (m + 2)).Prime := by
      intro hprime
      have hle := hprime.squarefree.natFactorization_le_one p
      rw [hp.factorization_pow, Finsupp.single_eq_same] at hle
      omega
    rw [if_pos hnp, ArithmeticFunction.vonMangoldt_apply_pow (by omega : m + 2 ≠ 0),
      ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_pow]
  refine (hφ_inj.hasSum_iff ?_).mp hcomp
  intro k hk
  change (if ¬ k.Prime then Λ k / (k : ℝ) else 0) = 0
  by_cases hpk : k.Prime
  · simp [hpk]
  · simp only [hpk, not_false_eq_true, ↓reduceIte]
    by_cases hpp : IsPrimePow k
    · exfalso
      obtain ⟨p, e, hp, he, rfl⟩ := hpp
      have hp' : p.Prime := Nat.prime_iff.mpr hp
      have he2 : 2 ≤ e := by
        by_contra hlt
        have he1 : e = 1 := by omega
        subst he1
        rw [pow_one] at hpk
        exact hpk hp'
      exact hk ⟨⟨⟨p, hp'⟩, e - 2⟩, by simp [φ, show e - 2 + 2 = e by omega]⟩
    · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp, zero_div]

private lemma tendsto_S_sub_H (B3 : ℝ) (hB3 : Tendsto mertens3 atTop (nhds B3)) :
    Tendsto (fun n : ℕ => S n - H n) atTop (nhds (Psum - B3 - Real.eulerMascheroniConstant)) := by
  have hnonPrime : Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n,
      if ¬ k.Prime then Λ k / (k : ℝ) else 0) atTop (nhds Psum) := by
    have h := hasSum_nonPrime_vonMangoldt.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    refine h.congr fun n => ?_
    symm
    refine Finset.sum_subset_zero_on_sdiff (s₁ := Finset.Icc 1 n) (s₂ := Finset.range (n + 1)) ?_ ?_ (fun _ _ => rfl)
    · intro x hx; rw [Finset.mem_Icc] at hx; rw [Finset.mem_range]; omega
    · intro x hx
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc] at hx
      have : x = 0 := by omega
      subst this; simp
  have hS_split : ∀ n : ℕ, S n - Real.log n =
      (∑ k ∈ Finset.Icc 1 n, if ¬ k.Prime then Λ k / (k : ℝ) else 0) - mertens3 n := by
    intro n
    rw [S, mertens3]
    have hsplit : ∑ k ∈ Finset.Icc 1 n, Λ k / (k : ℝ) =
        (∑ k ∈ (Finset.Icc 1 n).filter Nat.Prime, Λ k / (k : ℝ)) +
        (∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ k.Prime), Λ k / (k : ℝ)) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hprime : ∑ k ∈ (Finset.Icc 1 n).filter Nat.Prime, Λ k / (k : ℝ) =
        ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log p / p :=
      Finset.sum_congr rfl fun p hp => by
        rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
    have hnotprime : ∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ k.Prime), Λ k / (k : ℝ) =
        ∑ k ∈ Finset.Icc 1 n, if ¬ k.Prime then Λ k / (k : ℝ) else 0 :=
      Finset.sum_filter _ _
    rw [hsplit, hprime, hnotprime]
    ring
  have hS_log : Tendsto (fun n : ℕ => S n - Real.log n) atTop (nhds (Psum - B3)) :=
    (hnonPrime.sub hB3).congr (fun n => (hS_split n).symm)
  exact (hS_log.sub tendsto_H_sub_log).congr (fun n => by ring)

/-- The real Dirichlet series `∑_{n ≥ 1} (Λ(n) - 1) / n^(1 + σ)`. -/
private noncomputable def D_diff (σ : ℝ) : ℝ :=
  ∑' n : ℕ, if n = 0 then 0 else (Λ n - 1) / (n : ℝ) ^ (1 + σ)

private lemma summable_D_diff_term {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun n : ℕ => if n = 0 then 0 else (Λ n - 1) / (n : ℝ) ^ (1 + σ)) := by
  let s : ℂ := ((1 + σ : ℝ) : ℂ)
  have hs : 1 < s.re := by simp [s, hσ]
  have hΛ : Summable (LSeries.term (fun n : ℕ => (Λ n : ℂ)) s) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have h1 : Summable (LSeries.term 1 s) := LSeriesSummable_one_iff.mpr hs
  have hsub : Summable (fun n : ℕ => LSeries.term (fun k : ℕ => (Λ k : ℂ)) s n - LSeries.term 1 s n) :=
    hΛ.sub h1
  have hre : Summable (fun n : ℕ => (LSeries.term (fun k : ℕ => (Λ k : ℂ)) s n - LSeries.term 1 s n).re) :=
    Complex.reCLM.summable hsub
  refine hre.congr fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte, LSeries.term_of_ne_zero hn, Pi.one_apply, s]
    have hcpow : (n : ℂ) ^ ((1 + σ : ℝ) : ℂ) = (((n : ℝ) ^ (1 + σ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg n)]
    rw [hcpow]
    norm_cast
    simp [sub_div]

private lemma D_diff_eq_re_LSeries {σ : ℝ} (hσ : 0 < σ) :
    D_diff σ = (LSeries (fun n : ℕ => (Λ n : ℂ)) ((1 + σ : ℝ) : ℂ) -
      LSeries 1 ((1 + σ : ℝ) : ℂ)).re := by
  let s : ℂ := ((1 + σ : ℝ) : ℂ)
  have hs : 1 < s.re := by simp [s, hσ]
  have hΛ : Summable (LSeries.term (fun n : ℕ => (Λ n : ℂ)) s) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have h1 : Summable (LSeries.term 1 s) := LSeriesSummable_one_iff.mpr hs
  have hsub : Summable (fun n : ℕ => LSeries.term (fun k : ℕ => (Λ k : ℂ)) s n - LSeries.term 1 s n) :=
    hΛ.sub h1
  rw [D_diff, LSeries, LSeries, ← hΛ.tsum_sub h1]
  rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hsub]
  congr 1
  ext n
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte, LSeries.term_of_ne_zero hn, Pi.one_apply, Complex.reCLM_apply, s]
    have hcpow : (n : ℂ) ^ ((1 + σ : ℝ) : ℂ) = (((n : ℝ) ^ (1 + σ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg n)]
    rw [hcpow]
    norm_cast
    simp [sub_div]

private lemma tendsto_D_diff_zeta :
    Tendsto D_diff (nhdsWithin 0 (Set.Ioi 0)) (nhds (-2 * Real.eulerMascheroniConstant)) := by
  -- Map σ ↦ ((1 + σ : ℝ) : ℂ) sends nhdsWithin 0 (Ioi 0) to nhdsWithin 1 {1}ᶜ
  let φ : ℝ → ℂ := fun σ => ((1 + σ : ℝ) : ℂ)
  have hφ : Tendsto φ (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous φ := Complex.continuous_ofReal.comp (continuous_const.add continuous_id)
      simpa [φ] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_Ioi] at hσ ⊢
      intro h
      have hre := congr_arg Complex.re h
      simp [φ] at hre
      linarith
  have hlogderiv : Tendsto (fun s : ℂ => deriv riemannZeta s / riemannZeta s + (s - 1)⁻¹ -
      (Real.eulerMascheroniConstant : ℂ)) (nhdsWithin 1 {1}ᶜ) (nhds 0) :=
    log_deriv_riemannZeta_add_inv_sub_sub_isLittleO.tendsto_div_nhds_zero.congr (fun s => by simp)
  have hzeta : Tendsto (fun s : ℂ => riemannZeta s - (s - 1)⁻¹) (nhdsWithin 1 {1}ᶜ)
      (nhds (Real.eulerMascheroniConstant : ℂ)) := by
    simpa [one_div] using tendsto_riemannZeta_sub_one_div
  have hcomb : Tendsto (fun s : ℂ => -deriv riemannZeta s / riemannZeta s - riemannZeta s)
      (nhdsWithin 1 {1}ᶜ) (nhds ((-2 * Real.eulerMascheroniConstant : ℝ) : ℂ)) := by
    have h := (hlogderiv.neg.sub hzeta).sub (tendsto_const_nhds (x := (Real.eulerMascheroniConstant : ℂ)))
    have hlim : -0 - (Real.eulerMascheroniConstant : ℂ) - (Real.eulerMascheroniConstant : ℂ) =
        ((-2 * Real.eulerMascheroniConstant : ℝ) : ℂ) := by
      push_cast; ring
    rw [hlim] at h
    exact h.congr (fun s => by ring)
  have hre := (Complex.continuous_re.tendsto _).comp (hcomb.comp hφ)
  simp only [Complex.ofReal_re] at hre
  refine hre.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  simp only [Set.mem_Ioi] at hσ
  have hs : 1 < (φ σ).re := by simp [φ, hσ]
  simp only [Function.comp_apply]
  rw [D_diff_eq_re_LSeries hσ, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,
    LSeries_one_eq_riemannZeta hs]

private lemma partial_sum_abel (u : ℕ → ℝ) (hu0 : u 0 = 0) (σ : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (u n - u (n - 1)) * (n : ℝ) ^ (-σ) =
      u N * (N : ℝ) ^ (-σ) +
        ∑ n ∈ Finset.Icc 1 (N - 1), u n * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
  induction N with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp [hu0]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hIcc1 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIcc2 : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc1, Finset.sum_insert (by simp), ih hk1, Nat.add_sub_cancel]
      rw [hIcc2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have hsub : k - 1 + 1 = k := by omega
      ring

private lemma tendsto_D_diff_abel (L : ℝ) (hu : Tendsto (fun n : ℕ => S n - H n) atTop (nhds L)) :
    Tendsto D_diff (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
  let u : ℕ → ℝ := fun n => S n - H n
  have hu0 : u 0 = 0 := by simp [u, S_zero, H_zero]
  have hu_step : ∀ n : ℕ, 1 ≤ n → u n - u (n - 1) = (Λ n - 1) / (n : ℝ) := by
    intro n hn
    cases n with
    | zero => omega
    | succ m =>
      simp only [u, S_succ, H_succ, Nat.add_sub_cancel]
      ring
  -- Weight w σ n = n^(-σ) - (n+1)^(-σ) for n ≥ 1
  let w : ℝ → ℕ → ℝ := fun σ n => if n = 0 then 0 else (n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)
  have hw_nonneg : ∀ σ > 0, ∀ n : ℕ, 0 ≤ w σ n := by
    intro σ hσ n
    simp only [w]
    split_ifs with hn
    · exact le_rfl
    · have hn1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      have hpow : ((n + 1 : ℕ) : ℝ) ^ (-σ) ≤ (n : ℝ) ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos hn1 hle (by linarith)
      linarith
  have hw_sum : ∀ σ > 0, ∀ M : ℕ,
      ∑ n ∈ Finset.Icc 1 M, w σ n = 1 - ((M + 1 : ℕ) : ℝ) ^ (-σ) := by
    intro σ hσ M
    induction M with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]
      simp only [w, Nat.succ_ne_zero, ↓reduceIte]
      ring
  have hw_hasSum : ∀ σ > 0, HasSum (w σ) 1 := by
    intro σ hσ
    rw [hasSum_iff_tendsto_nat_of_nonneg (hw_nonneg σ hσ)]
    have hpow : Tendsto (fun M : ℕ => ((M : ℝ)) ^ (-σ)) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hσ).comp tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun M : ℕ => 1 - ((M : ℝ)) ^ (-σ)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hpow
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hrange : ∑ n ∈ Finset.range M, w σ n = ∑ n ∈ Finset.Icc 1 (M - 1), w σ n := by
      symm
      refine Finset.sum_subset_zero_on_sdiff (s₁ := Finset.Icc 1 (M - 1)) (s₂ := Finset.range M) ?_ ?_ (fun _ _ => rfl)
      · intro x hx; rw [Finset.mem_Icc] at hx; rw [Finset.mem_range]; omega
      · intro x hx
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc] at hx
        have : x = 0 := by omega
        subst this; simp [w]
    rw [hrange, hw_sum σ hσ (M - 1), show M - 1 + 1 = M by omega]
  -- Boundedness of u
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ n : ℕ, |u n| ≤ C := by
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto u hu).subset_closedBall 0
    refine ⟨max C 0, fun n => ?_⟩
    have hn := hC ⟨n, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hn
    exact hn.trans (le_max_left _ _)
  -- Representation D_diff σ = ∑' n, u n * w σ n for σ > 0
  have hD_rep : ∀ σ > 0, D_diff σ = ∑' n : ℕ, u n * w σ n := by
    intro σ hσ
    have hsum_uw : Summable (fun n : ℕ => u n * w σ n) := by
      refine Summable.of_abs <| Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_)
        ((hw_hasSum σ hσ).summable.mul_left (max C 0))
      rw [abs_mul, abs_of_nonneg (hw_nonneg σ hσ n)]
      exact mul_le_mul_of_nonneg_right ((hC n).trans (le_max_left _ _)) (hw_nonneg σ hσ n)
    have hLHS : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (u n - u (n - 1)) * (n : ℝ) ^ (-σ))
        atTop (nhds (D_diff σ)) := by
      have hts := (summable_D_diff_term hσ).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      refine hts.congr fun N => ?_
      dsimp only [Function.comp_apply]
      have hsub : ∑ n ∈ Finset.range (N + 1), (if n = 0 then 0 else (Λ n - 1) / (n : ℝ) ^ (1 + σ)) =
          ∑ n ∈ Finset.Icc 1 N, (Λ n - 1) / (n : ℝ) ^ (1 + σ) := by
        symm
        refine Finset.sum_subset_zero_on_sdiff (s₁ := Finset.Icc 1 N) (s₂ := Finset.range (N + 1)) ?_ ?_ ?_
        · intro x hx; rw [Finset.mem_Icc] at hx; rw [Finset.mem_range]; omega
        · intro x hx
          rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc] at hx
          have : x = 0 := by omega
          subst this; simp
        · intro x hx; rw [Finset.mem_Icc] at hx; simp [show x ≠ 0 by omega]
      rw [hsub]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Icc] at hn
      rw [hu_step n hn.1]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      rw [Real.rpow_add hn_pos, Real.rpow_one, Real.rpow_neg hn_pos.le]
      ring
    have hRHS1 : Tendsto (fun N : ℕ => u N * (N : ℝ) ^ (-σ)) atTop (nhds 0) := by
      have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ (-σ)) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop hσ).comp tendsto_natCast_atTop_atTop
      simpa using hu.mul hpow
    have hRHS2 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 (N - 1),
        u n * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ))) atTop (nhds (∑' n : ℕ, u n * w σ n)) := by
      have hts := hsum_uw.hasSum.tendsto_sum_nat
      refine hts.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      symm
      refine Finset.sum_subset_zero_on_sdiff (s₁ := Finset.Icc 1 (N - 1)) (s₂ := Finset.range N) ?_ ?_ ?_
      · intro x hx; rw [Finset.mem_Icc] at hx; rw [Finset.mem_range]; omega
      · intro x hx
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc] at hx
        have : x = 0 := by omega
        subst this; simp [w]
      · intro x hx; rw [Finset.mem_Icc] at hx; simp [w, show x ≠ 0 by omega]
    have hRHS := hRHS1.add hRHS2
    rw [zero_add] at hRHS
    have heq : ∀ᶠ N in atTop,
        ∑ n ∈ Finset.Icc 1 N, (u n - u (n - 1)) * (n : ℝ) ^ (-σ) =
        u N * (N : ℝ) ^ (-σ) +
          ∑ n ∈ Finset.Icc 1 (N - 1), u n * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact partial_sum_abel u hu0 σ N hN
    exact tendsto_nhds_unique hLHS (hRHS.congr' (heq.mono fun N h => h.symm))
  -- Now prove D_diff σ → L as σ → 0+ via ε/2 splitting
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  rw [Metric.tendsto_atTop] at hu
  obtain ⟨N0, hN0⟩ := hu (ε / 2) (by linarith)
  have hfin_tendsto : Tendsto (fun σ : ℝ => ∑ n ∈ Finset.range (N0 + 1), |u n - L| * w σ n)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hterm : ∀ n ∈ Finset.range (N0 + 1),
        Tendsto (fun σ : ℝ => |u n - L| * w σ n) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      intro n _
      by_cases hn : n = 0
      · subst hn; simp [w]
      · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hc1 : Tendsto (fun σ : ℝ => (n : ℝ) ^ (-σ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
          have : ContinuousAt (fun σ : ℝ => (n : ℝ) ^ (-σ)) 0 :=
            ContinuousAt.rpow continuousAt_const continuousAt_neg (Or.inl hn_pos.ne')
          simpa using this.tendsto.mono_left nhdsWithin_le_nhds
        have hc2 : Tendsto (fun σ : ℝ => ((n + 1 : ℕ) : ℝ) ^ (-σ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
          have : ContinuousAt (fun σ : ℝ => ((n + 1 : ℕ) : ℝ) ^ (-σ)) 0 :=
            ContinuousAt.rpow continuousAt_const continuousAt_neg (Or.inl hn1_pos.ne')
          simpa using this.tendsto.mono_left nhdsWithin_le_nhds
        have hsub := hc1.sub hc2
        rw [sub_self] at hsub
        simpa [w, hn] using hsub.const_mul |u n - L|
    simpa using tendsto_finsetSum _ hterm
  rw [Metric.tendsto_nhdsWithin_nhds] at hfin_tendsto
  obtain ⟨δ, hδ, hfin_small⟩ := hfin_tendsto (ε / 2) (by linarith)
  refine ⟨δ, hδ, fun σ hσ_pos hσ_dist => ?_⟩
  simp only [Set.mem_Ioi] at hσ_pos
  rw [Real.dist_eq, hD_rep σ hσ_pos]
  have hsum_w : Summable (w σ) := (hw_hasSum σ hσ_pos).summable
  have hsum_uw : Summable (fun n : ℕ => u n * w σ n) := by
    refine Summable.of_abs <| Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_)
      (hsum_w.mul_left (max C 0))
    rw [abs_mul, abs_of_nonneg (hw_nonneg σ hσ_pos n)]
    exact mul_le_mul_of_nonneg_right ((hC n).trans (le_max_left _ _)) (hw_nonneg σ hσ_pos n)
  have hsum_diff : Summable (fun n : ℕ => |u n - L| * w σ n) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (hw_nonneg σ hσ_pos n))
      (fun n => ?_) (hsum_w.mul_left (max C 0 + |L|))
    have : |u n - L| ≤ max C 0 + |L| :=
      (abs_sub (u n) L).trans (add_le_add ((hC n).trans (le_max_left _ _)) le_rfl)
    exact mul_le_mul_of_nonneg_right this (hw_nonneg σ hσ_pos n)
  have hsub_eq : (∑' n : ℕ, u n * w σ n) - L = ∑' n : ℕ, (u n - L) * w σ n := by
    have hL : L = ∑' n : ℕ, L * w σ n := by
      rw [tsum_mul_left, (hw_hasSum σ hσ_pos).tsum_eq, mul_one]
    conv_lhs => rw [hL]
    rw [← hsum_uw.tsum_sub (hsum_w.mul_left L)]
    congr 1; ext n; ring
  rw [hsub_eq]
  have hnorm_le : |∑' n : ℕ, (u n - L) * w σ n| ≤ ∑' n : ℕ, |u n - L| * w σ n := by
    have hnorm := norm_tsum_le_tsum_norm (f := fun n : ℕ => (u n - L) * w σ n)
    have heq : (fun n : ℕ => ‖(u n - L) * w σ n‖) = (fun n : ℕ => |u n - L| * w σ n) := by
      ext n; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg σ hσ_pos n)]
    rw [heq] at hnorm
    exact hnorm hsum_diff
  -- Split ∑' n, |u n - L| * w σ n at N0 + 1
  have hsplit : ∑' n : ℕ, |u n - L| * w σ n =
      (∑ n ∈ Finset.range (N0 + 1), |u n - L| * w σ n) +
      ∑' n : ℕ, if N0 + 1 ≤ n then |u n - L| * w σ n else 0 :=
    tsum_eq_sum_range_add_tail hsum_diff (N0 + 1)
  have htail_le : (∑' n : ℕ, if N0 + 1 ≤ n then |u n - L| * w σ n else 0) ≤ ε / 2 := by
    have h2 : Summable (fun n : ℕ => if N0 + 1 ≤ n then |u n - L| * w σ n else 0) :=
      hsum_diff.indicator {n : ℕ | N0 + 1 ≤ n} |>.congr (fun n => by simp [Set.indicator_apply])
    calc (∑' n : ℕ, if N0 + 1 ≤ n then |u n - L| * w σ n else 0)
        ≤ ∑' n : ℕ, (ε / 2) * w σ n := by
          refine h2.tsum_le_tsum (fun n => ?_) (hsum_w.mul_left (ε / 2))
          split_ifs with hgt
          · have hdist := hN0 n (by omega)
            rw [Real.dist_eq] at hdist
            exact mul_le_mul_of_nonneg_right hdist.le (hw_nonneg σ hσ_pos n)
          · exact mul_nonneg (by linarith) (hw_nonneg σ hσ_pos n)
      _ = (ε / 2) * ∑' n : ℕ, w σ n := tsum_mul_left
      _ = ε / 2 := by rw [(hw_hasSum σ hσ_pos).tsum_eq, mul_one]
  have hfin_lt : ∑ n ∈ Finset.range (N0 + 1), |u n - L| * w σ n < ε / 2 := by
    have h := hfin_small hσ_pos hσ_dist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg] at h
    · exact h
    · exact Finset.sum_nonneg (fun n _ => mul_nonneg (abs_nonneg _) (hw_nonneg σ hσ_pos n))
  linarith

private lemma Psum_eq_B3_sub_gamma (B3 : ℝ) (hB3 : Tendsto mertens3 atTop (nhds B3)) :
    Psum = B3 - Real.eulerMascheroniConstant := by
  have h1 := tendsto_D_diff_abel (Psum - B3 - Real.eulerMascheroniConstant) (tendsto_S_sub_H B3 hB3)
  have h2 := tendsto_D_diff_zeta
  have heq : Psum - B3 - Real.eulerMascheroniConstant = -2 * Real.eulerMascheroniConstant :=
    tendsto_nhds_unique h1 h2
  linarith

end OEISA138321

theorem OMA.solution : type_of% @OMA.S_oeis_a138321.main := by
  intro B3 hB3
  rw [← OEISA138321.Psum_eq_B3_sub_gamma B3 hB3]
  exact OEISA138321.tendsto_F_sub_H
