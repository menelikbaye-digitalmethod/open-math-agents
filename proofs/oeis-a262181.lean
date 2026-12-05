import OMAStatements.S_oeis_a262181
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic
open Finset Nat Int Real Polynomial Fin Complex

namespace OMA.P_oeis_a262181

open OMA.S_oeis_a262181

private noncomputable def omegaC (p : ℕ) : ℂ :=
  Complex.exp (Complex.I * Real.pi / (p : ℂ))

private noncomputable def zetaC (p : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))

private lemma omegaC_pow (p s : ℕ) :
    (omegaC p) ^ s = Complex.exp (Complex.I * (s : ℝ) * Real.pi / (p : ℂ)) := by
  unfold omegaC
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma omegaC_sq (p : ℕ) : (omegaC p) ^ 2 = zetaC p := by
  unfold omegaC zetaC
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma omegaC_pow_p {p : ℕ} (hp : 1 ≤ p) : (omegaC p) ^ p = -1 := by
  rw [omegaC_pow]
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : Complex.I * (p : ℝ) * Real.pi / (p : ℂ) = Real.pi * Complex.I := by
    push_cast
    field_simp [hpC]
  rw [harg, Complex.exp_pi_mul_I]

private lemma zetaC_pow_p {p : ℕ} (hp : 1 ≤ p) : (zetaC p) ^ p = 1 := by
  rw [← omegaC_sq, ← pow_mul, mul_comm 2 p, pow_mul, omegaC_pow_p hp]
  norm_num

private lemma zetaC_ne_one {p : ℕ} (hp : 3 ≤ p) : zetaC p ≠ 1 := by
  intro h
  have hre := congrArg re h
  unfold zetaC at hre
  have harg : (2 * Real.pi * Complex.I / (p : ℂ)) = ((2 * Real.pi / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, exp_ofReal_mul_I_re, one_re] at hre
  have hpos : 0 < 2 * Real.pi / (p : ℝ) := by positivity
  have hlt : 2 * Real.pi / (p : ℝ) < Real.pi := by
    have hpR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 2 < p)
    have hp0 : (0 : ℝ) < (p : ℝ) := by positivity
    rw [div_lt_iff₀ hp0]
    nlinarith [pi_pos]
  have hcos : Real.cos (2 * Real.pi / (p : ℝ)) < Real.cos 0 :=
    strictAntiOn_cos ⟨le_refl 0, le_of_lt pi_pos⟩ ⟨le_of_lt hpos, le_of_lt hlt⟩ hpos
  rw [Real.cos_zero] at hcos
  linarith

private lemma sum_zetaC_eq_zero {p : ℕ} (hp : 3 ≤ p) :
    ∑ r ∈ range p, (zetaC p) ^ r = 0 := by
  rw [geom_sum_eq (zetaC_ne_one hp), zetaC_pow_p (by omega), sub_self, zero_div]

private lemma zetaC_pow_mod {p : ℕ} (hp : 1 ≤ p) (q : ℕ) :
    (zetaC p) ^ q = (zetaC p) ^ (q % p) := by
  conv_lhs => rw [← div_add_mod q p, pow_add, pow_mul, zetaC_pow_p hp, one_pow, one_mul]

private def signOf (s : ℕ) : ℤ :=
  if s % 2 = 0 then 1 else -1

private def resOf (p s : ℕ) : ℕ :=
  (if s % 2 = 0 then s / 2 else (s + p) / 2) % p

private lemma omegaC_pow_eq_sign_zeta {p : ℕ} (hp_odd : p % 2 = 1) (hp1 : 1 ≤ p) (s : ℕ) :
    (omegaC p) ^ s = (signOf s : ℂ) * (zetaC p) ^ (resOf p s) := by
  unfold signOf resOf
  by_cases hs : s % 2 = 0
  · rw [if_pos hs, if_pos hs, Int.cast_one, one_mul, ← zetaC_pow_mod hp1, ← omegaC_sq, ← pow_mul,
      show 2 * (s / 2) = s by omega]
  · rw [if_neg hs, if_neg hs, Int.cast_neg, Int.cast_one, ← zetaC_pow_mod hp1, ← omegaC_sq,
      ← pow_mul, show 2 * ((s + p) / 2) = s + p by omega, pow_add, omegaC_pow_p hp1]
    ring

/-- Cyclotomic rigidity for an odd prime `p`: if `∑_{r < p} c_r * ζ_p^r = 0` with `c_r ∈ ℤ`,
then all `c_r` are equal. -/
private lemma eq_of_sum_zetaC_eq_zero {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (c : ℕ → ℤ) (hsum : ∑ r ∈ range p, (c r : ℂ) * (zetaC p) ^ r = 0) :
    ∀ r < p, c r = c 0 := by
  let P : Polynomial ℚ := ∑ r ∈ range p, Polynomial.C (c r : ℚ) * Polynomial.X ^ r
  have hP_coeff : ∀ r, P.coeff r = if r < p then (c r : ℚ) else 0 := by
    intro r
    simp only [P, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    by_cases hr : r < p
    · rw [if_pos hr, sum_eq_single r]
      · simp
      · intro b _ hbr; simp [hbr.symm]
      · intro hnot; exact absurd (mem_range.mpr hr) hnot
    · rw [if_neg hr]
      refine sum_eq_zero fun b hb => ?_
      rw [mem_range] at hb
      have hne : r ≠ b := by omega
      simp [hne]
  have hP_eval : aeval (zetaC p) P = 0 := by
    simp only [P, map_sum, map_mul, map_pow, aeval_C, aeval_X]
    simpa [Algebra.algebraMap_eq_smul_one] using hsum
  let Φ : Polynomial ℚ := cyclotomic p ℚ
  have : Fact p.Prime := ⟨hp⟩
  have hΦ_eq : Φ = ∑ r ∈ range p, Polynomial.X ^ r :=
    cyclotomic_prime ℚ p
  have hΦ_eval : aeval (zetaC p) Φ = 0 := by
    rw [hΦ_eq]
    simp only [map_sum, map_pow, aeval_X]
    exact sum_zetaC_eq_zero hp3
  have hΦ_irred : Irreducible Φ := cyclotomic.irreducible_rat hp.pos
  have hΦ_dvd : Φ ∣ P := by
    obtain ⟨g, hg⟩ : ∃ g, g = EuclideanDomain.gcd P Φ := ⟨_, rfl⟩
    have hg_dvd_Φ : g ∣ Φ := hg ▸ EuclideanDomain.gcd_dvd_right P Φ
    have hg_dvd_P : g ∣ P := hg ▸ EuclideanDomain.gcd_dvd_left P Φ
    obtain ⟨q, hq⟩ := hg_dvd_Φ
    rcases hΦ_irred.isUnit_or_isUnit hq with hgu | hqu
    · -- Contradiction: g is a unit, so evaluating Bezout u*P + v*Φ = g at ζ gives 0 = aeval ζ g ≠ 0
      exfalso
      have hbez : g = P * EuclideanDomain.gcdA P Φ + Φ * EuclideanDomain.gcdB P Φ :=
        hg.trans (EuclideanDomain.gcd_eq_gcd_ab P Φ)
      have hev := congrArg (aeval (zetaC p)) hbez
      rw [map_add, map_mul, map_mul, hP_eval, hΦ_eval, zero_mul, zero_mul, add_zero] at hev
      obtain ⟨u, hu⟩ := hgu
      have h1 := congrArg (aeval (zetaC p)) (show (u : Polynomial ℚ) * (u⁻¹ : (Polynomial ℚ)ˣ) = 1 from u.mul_inv)
      rw [map_mul, map_one, hu, hev, zero_mul] at h1
      exact zero_ne_one h1
    · -- q is a unit, so Φ ∣ g ∣ P
      obtain ⟨u, hu⟩ := hqu
      have hΦ_dvd_g : Φ ∣ g := ⟨((u⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ), by
        calc g = g * ((u : Polynomial ℚ) * ((u⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ)) := by
                rw [Units.mul_inv, mul_one]
          _ = (g * q) * ((u⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ) := by rw [hu]; ring
          _ = Φ * ((u⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ) := by rw [← hq]⟩
      exact dvd_trans hΦ_dvd_g hg_dvd_P
  obtain ⟨Q, hPQ⟩ := hΦ_dvd
  have hΦ_deg : Φ.natDegree = p - 1 := by
    rw [natDegree_cyclotomic, totient_prime hp]
  have hP_deg : P.natDegree < p := by
    by_cases hP0 : P = 0
    · rw [hP0, natDegree_zero]; omega
    · by_contra hge
      have hne : P.coeff P.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hP0
      have h0 := hP_coeff P.natDegree
      rw [if_neg (by omega)] at h0
      exact hne h0
  have hQ_const : Q = Polynomial.C (Q.coeff 0) := by
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · have hΦ0 : Φ ≠ 0 := hΦ_irred.ne_zero
      have hdeg := natDegree_mul hΦ0 hQ0
      rw [← hPQ, hΦ_deg] at hdeg
      have hQdeg0 : Q.natDegree = 0 := by omega
      exact eq_C_of_natDegree_eq_zero hQdeg0
  have hΦ_coeff : ∀ r < p, Φ.coeff r = 1 := by
    intro r hr
    rw [hΦ_eq, finsetSum_coeff]
    rw [sum_eq_single r]
    · simp [coeff_X_pow]
    · intro b _ hbr; simp [coeff_X_pow, hbr.symm]
    · intro hnot; exact absurd (mem_range.mpr hr) hnot
  intro r hr
  have hc_r : (c r : ℚ) = Q.coeff 0 := by
    have h1 := hP_coeff r
    rw [if_pos hr] at h1
    calc (c r : ℚ) = P.coeff r := h1.symm
      _ = (Polynomial.C (Q.coeff 0) * Φ).coeff r := by rw [hPQ, mul_comm, ← hQ_const]
      _ = Q.coeff 0 := by rw [coeff_C_mul, hΦ_coeff r hr, mul_one]
  have hc_0 : (c 0 : ℚ) = Q.coeff 0 := by
    have h1 := hP_coeff 0
    rw [if_pos (by omega : 0 < p)] at h1
    calc (c 0 : ℚ) = P.coeff 0 := h1.symm
      _ = (Polynomial.C (Q.coeff 0) * Φ).coeff 0 := by rw [hPQ, mul_comm, ← hQ_const]
      _ = Q.coeff 0 := by rw [coeff_C_mul, hΦ_coeff 0 (by omega), mul_one]
  exact cast_injective (hc_r.trans hc_0.symm)

private theorem prove_main : type_of% @OMA.S_oeis_a262181.main := by
  intro p hp hp3
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  refine ⟨fun _ => p - 2, ?_, ?_⟩
  · -- Existence: regular p-gon m(k) = p - 2
    refine ⟨fun _ => ⟨by dsimp; omega, by dsimp; omega⟩, ?_, ?_⟩
    · simp [show p - (p - 2) = 2 by omega]
      ring
    · have hcum : ∀ k : Fin p, cumTurn p (fun _ => p - 2) k = 2 * k.1 := by
        intro k
        unfold cumTurn
        have h2 : p - (p - 2) = 2 := by omega
        simp only [h2]
        rw [sum_univ_eq_sum_range (fun j => if j < k.1 then 2 else 0)]
        have hfilt : ∑ j ∈ range p, (if j < k.1 then 2 else 0) =
            ∑ _j ∈ range k.1, 2 := by
          rw [← sum_filter]
          have hset : (Finset.range p).filter (fun j => j < k.1) = Finset.range k.1 := by
            ext x; simp only [mem_filter, mem_range]; omega
          rw [hset]
        rw [hfilt, Finset.sum_const, Finset.card_range, smul_eq_mul]
        ring
      have hterm : ∀ k : Fin p,
          Complex.exp (Complex.I * (cumTurn p (fun _ => p - 2) k : ℝ) * Real.pi / (p : ℝ)) =
            (zetaC p) ^ k.1 := by
        intro k
        rw [hcum k, ← omegaC_sq, ← pow_mul, omegaC_pow]
        push_cast
        rfl
      simp_rw [hterm]
      rw [sum_univ_eq_sum_range (fun k => (zetaC p) ^ k)]
      exact sum_zetaC_eq_zero hp3
  · -- Uniqueness: any valid m must equal fun _ => p - 2
    intro m ⟨hm_bounds, hm_sum, hm_zero⟩
    let s : Fin p → ℕ := fun k => cumTurn p m k
    let c : ℕ → ℤ := fun r =>
      ∑ k : Fin p, if resOf p (s k) = r then signOf (s k) else 0
    have hsum_zeta : ∑ r ∈ range p, (c r : ℂ) * (zetaC p) ^ r = 0 := by
      have hrewrite : ∑ r ∈ range p, (c r : ℂ) * (zetaC p) ^ r =
          ∑ k : Fin p, (omegaC p) ^ (s k) := by
        simp only [c, Int.cast_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun k _ => ?_
        have hres_lt : resOf p (s k) < p := mod_lt _ (by omega)
        rw [sum_eq_single (resOf p (s k))]
        · simp only [↓reduceIte]
          exact (omegaC_pow_eq_sign_zeta hp_odd (by omega) (s k)).symm
        · intro r _ hr; simp [hr.symm]
        · intro hnot; exact absurd (mem_range.mpr hres_lt) hnot
      rw [hrewrite]
      have hmatch : ∀ k : Fin p,
          (omegaC p) ^ (s k) =
            Complex.exp (Complex.I * (cumTurn p m k : ℝ) * Real.pi / (p : ℝ)) := by
        intro k
        rw [omegaC_pow]
        push_cast
        rfl
      simp_rw [hmatch]
      exact hm_zero
    have hall_eq : ∀ r < p, c r = c 0 := eq_of_sum_zetaC_eq_zero hp hp3 c hsum_zeta
    -- Bound ∑ |c r| ≤ p
    have hsum_abs : ∑ r ∈ range p, (c r).natAbs ≤ p := by
      have hnatAbs_sum : ∀ (S : Finset (Fin p)) (f : Fin p → ℤ),
          (∑ k ∈ S, f k).natAbs ≤ ∑ k ∈ S, (f k).natAbs := by
        intro S f
        induction S using cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
      have hle_each : ∀ r ∈ Finset.range p,
          (c r).natAbs ≤ ∑ k : Fin p, if resOf p (s k) = r then 1 else 0 := by
        intro r _
        calc (c r).natAbs
            ≤ ∑ k : Fin p, (if resOf p (s k) = r then signOf (s k) else 0).natAbs :=
              hnatAbs_sum univ _
          _ = ∑ k : Fin p, if resOf p (s k) = r then 1 else 0 := by
              refine sum_congr rfl fun k _ => ?_
              by_cases h : resOf p (s k) = r
              · rw [if_pos h, if_pos h]; unfold signOf; split_ifs <;> decide
              · rw [if_neg h, if_neg h]; decide
      calc ∑ r ∈ range p, (c r).natAbs
          ≤ ∑ r ∈ range p, ∑ k : Fin p, if resOf p (s k) = r then 1 else 0 :=
            sum_le_sum hle_each
        _ = ∑ k : Fin p, ∑ r ∈ range p, if resOf p (s k) = r then 1 else 0 :=
            sum_comm
        _ = ∑ _k : Fin p, 1 := by
            refine sum_congr rfl fun k _ => ?_
            have hlt : resOf p (s k) < p := mod_lt _ (by omega)
            rw [sum_eq_single (resOf p (s k))]
            · simp
            · intro r _ hr; simp [hr.symm]
            · intro hnot; exact absurd (mem_range.mpr hlt) hnot
        _ = p := by simp
    have hconst_abs : ∑ r ∈ range p, (c r).natAbs = p * (c 0).natAbs := by
      have hcongr : ∑ r ∈ range p, (c r).natAbs = ∑ _r ∈ range p, (c 0).natAbs :=
        sum_congr rfl fun r hr => by rw [hall_eq r (mem_range.mp hr)]
      rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hc0_le1 : (c 0).natAbs ≤ 1 := by nlinarith
    -- Parity: ∑ c r ≡ p ≡ 1 (mod 2), so c 0 ≠ 0!
    have hsum_c : ∑ r ∈ range p, c r = ∑ k : Fin p, signOf (s k) := by
      simp only [c]
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      have hlt : resOf p (s k) < p := mod_lt _ (by omega)
      rw [sum_eq_single (resOf p (s k))]
      · simp
      · intro r _ hr; simp [hr.symm]
      · intro hnot; exact absurd (mem_range.mpr hlt) hnot
    have hsum_c_const : ∑ r ∈ range p, c r = (p : ℤ) * c 0 := by
      have hcongr : ∑ r ∈ range p, c r = ∑ _r ∈ range p, c 0 :=
        sum_congr rfl fun r hr => hall_eq r (mem_range.mp hr)
      rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hc0_ne0 : c 0 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hsum_c_const
      have hmod : (∑ k : Fin p, signOf (s k)) % 2 = (p : ℤ) % 2 := by
        rw [sum_int_mod]
        have h1 : ∀ k : Fin p, signOf (s k) % 2 = 1 := by
          intro k; unfold signOf; split_ifs <;> decide
        simp_rw [h1]
        simp
      rw [← hsum_c, hsum_c_const] at hmod
      omega
    -- Hence (c 0).natAbs = 1, so c 0 = 1 or c 0 = -1, and EVERY k has signOf (s k) = c 0!
    have hc0_abs1 : (c 0).natAbs = 1 := by omega
    have hsign_eq : ∀ k : Fin p, signOf (s k) = c 0 := by
      have hsum_sign : ∑ k : Fin p, signOf (s k) = (p : ℤ) * c 0 := hsum_c.symm.trans hsum_c_const
      rcases natAbs_eq (c 0) with hpos | hneg
      · rw [hc0_abs1] at hpos
        have hpos' : c 0 = 1 := by omega
        rw [hpos', mul_one] at hsum_sign
        intro k
        rw [hpos']
        by_contra hne
        have hle_all : ∀ j : Fin p, signOf (s j) ≤ 1 := fun j => by unfold signOf; split_ifs <;> omega
        have hk_neg : signOf (s k) ≤ -1 := by unfold signOf at hne ⊢; split_ifs at hne ⊢ <;> omega
        have hsum_lt : ∑ j : Fin p, signOf (s j) < (p : ℤ) := by
          calc ∑ j : Fin p, signOf (s j)
              = signOf (s k) + ∑ j ∈ univ.erase k, signOf (s j) :=
                (add_sum_erase univ (fun j => signOf (s j)) (mem_univ k)).symm
            _ ≤ -1 + ∑ _j ∈ univ.erase k, (1 : ℤ) :=
                add_le_add hk_neg (sum_le_sum fun j _ => hle_all j)
            _ < (p : ℤ) := by
                simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
                omega
        omega
      · rw [hc0_abs1] at hneg
        have hneg' : c 0 = -1 := by omega
        rw [hneg'] at hsum_sign
        intro k
        rw [hneg']
        by_contra hne
        have hge_all : ∀ j : Fin p, -1 ≤ signOf (s j) := fun j => by unfold signOf; split_ifs <;> omega
        have hk_pos : 1 ≤ signOf (s k) := by unfold signOf at hne ⊢; split_ifs at hne ⊢ <;> omega
        have hsum_gt : (p : ℤ) * (-1) < ∑ j : Fin p, signOf (s j) := by
          calc (p : ℤ) * (-1)
              < 1 + ∑ _j ∈ univ.erase k, (-1 : ℤ) := by
                simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                omega
            _ ≤ signOf (s k) + ∑ j ∈ univ.erase k, signOf (s j) :=
                add_le_add hk_pos (sum_le_sum fun j _ => hge_all j)
            _ = ∑ j : Fin p, signOf (s j) :=
                add_sum_erase univ (fun j => signOf (s j)) (mem_univ k)
        omega
    -- Since s 0 = 0, signOf (s 0) = 1, hence c 0 = 1 and EVERY s k is EVEN!
    have hs0 : s ⟨0, by omega⟩ = 0 := by
      unfold s cumTurn
      exact sum_eq_zero fun j _ => if_neg (by dsimp only; omega)
    have hc0_eq1 : c 0 = 1 := by
      have := hsign_eq ⟨0, by omega⟩
      rw [hs0] at this
      simpa [signOf] using this.symm
    have hs_even : ∀ k : Fin p, s k % 2 = 0 := by
      intro k
      have := hsign_eq k
      rw [hc0_eq1] at this
      unfold signOf at this
      by_cases h : s k % 2 = 0
      · exact h
      · rw [if_neg h] at this; omega
    -- Also every residue r ∈ {0..p-1} is hit at least once (since c r = 1 > 0), hence resOf p (s ·) is injective!
    have hsurj : ∀ r ∈ Finset.range p, ∃ k : Fin p, resOf p (s k) = r := by
      intro r hr
      have hcr : c r = 1 := by rw [hall_eq r (mem_range.mp hr), hc0_eq1]
      by_contra hnone
      push Not at hnone
      have hzero : c r = 0 := sum_eq_zero fun k _ => if_neg (hnone k)
      omega
    have hinj : Function.Injective (fun k : Fin p => (⟨resOf p (s k), mod_lt _ (by omega)⟩ : Fin p)) := by
      apply Finite.injective_iff_surjective.mpr
      intro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hsurj r (mem_range.mpr hr)
      exact ⟨k, Fin.ext hk⟩
    -- Notice s k ≤ 2 * p - 1 for all k? Wait: s k ≤ ∑ j, (p - m j) = 2 * p, and if s k = 2 * p
    -- then resOf p (s k) = (2 * p / 2) % p = 0 = resOf p (s 0), contradicting injectivity for k > 0!
    have hs_le : ∀ k : Fin p, s k ≤ 2 * p := by
      intro k
      calc s k = ∑ j : Fin p, if j.1 < k.1 then p - m j else 0 := rfl
        _ ≤ ∑ j : Fin p, (p - m j) := sum_le_sum fun j _ => by split_ifs <;> omega
        _ = 2 * p := hm_sum
    have hs_lt : ∀ k : Fin p, s k < 2 * p := by
      intro k
      have hle := hs_le k
      by_contra hge
      have heq2p : s k = 2 * p := by omega
      have hres_k : resOf p (s k) = 0 := by
        rw [heq2p]; unfold resOf; simp [show 2 * p % 2 = 0 by omega, show 2 * p / 2 = p by omega]
      have hres_0 : resOf p (s ⟨0, by omega⟩) = 0 := by
        rw [hs0]; unfold resOf; simp
      have hk0 : k = ⟨0, by omega⟩ := hinj (Fin.ext (by simp [hres_k, hres_0]))
      rw [hk0, hs0] at heq2p
      omega
    -- Therefore s k / 2 < p, so resOf p (s k) = s k / 2!
    have hres_eq : ∀ k : Fin p, resOf p (s k) = s k / 2 := by
      intro k
      unfold resOf
      rw [if_pos (hs_even k), mod_eq_of_lt (by have := hs_lt k; omega)]
    -- s k is nondecreasing, and s k / 2 is injective, so s k / 2 is strictly increasing on Fin p -> s k / 2 = k!
    have hs_mono : ∀ i j : Fin p, i.1 ≤ j.1 → s i ≤ s j := by
      intro i j hij
      refine sum_le_sum fun t _ => ?_
      split_ifs <;> omega
    have hhalf_strict : ∀ i j : Fin p, i.1 < j.1 → s i / 2 < s j / 2 := by
      intro i j hij
      have hle : s i / 2 ≤ s j / 2 := Nat.div_le_div_right (hs_mono i j (le_of_lt hij))
      have hne : s i / 2 ≠ s j / 2 := by
        intro heq
        have := @hinj i j (Fin.ext (by dsimp; rw [hres_eq, hres_eq, heq]))
        exact absurd (congrArg Fin.val this) (by omega)
      omega
    have hhalf_eq : ∀ k : Fin p, s k / 2 = k.1 := by
      have hge : ∀ a : ℕ, (ha : a < p) → a ≤ s ⟨a, ha⟩ / 2 := by
        intro a
        induction a with
        | zero => intro _; omega
        | succ a ih =>
          intro ha
          have hprev := ih (by omega)
          have hlt := hhalf_strict ⟨a, by omega⟩ ⟨a + 1, ha⟩ (by simp)
          omega
      have hle : ∀ d : ℕ, ∀ a : ℕ, (ha : a < p) → a + d = p - 1 → s ⟨a, ha⟩ / 2 ≤ a := by
        intro d
        induction d with
        | zero =>
          intro a ha hsum
          have := hs_lt ⟨a, ha⟩
          omega
        | succ d ih =>
          intro a ha hsum
          have hnext := ih (a + 1) (by omega) (by omega)
          have hlt := hhalf_strict ⟨a, ha⟩ ⟨a + 1, by omega⟩ (by simp)
          omega
      intro k
      have h1 := hge k.1 k.2
      have h2 := hle (p - 1 - k.1) k.1 k.2 (by omega)
      simp only [Fin.eta] at h1 h2
      omega
    have hs_exact : ∀ k : Fin p, s k = 2 * k.1 := by
      intro k
      have h1 := hs_even k
      have h2 := hhalf_eq k
      omega
    -- Finally extract p - m k = 2, i.e., m k = p - 2, for every k : Fin p!
    funext k
    have hbound := hm_bounds k
    by_cases hlast : k.1 + 1 < p
    · have hdiff : s ⟨k.1 + 1, hlast⟩ - s k = p - m k := by
        have hadd : s ⟨k.1 + 1, hlast⟩ = s k + (p - m k) := by
          dsimp only [s, cumTurn]
          rw [← add_sum_erase _ _ (mem_univ k)]
          conv_rhs => rw [← add_sum_erase _ _ (mem_univ k)]
          simp only [show k.1 < k.1 + 1 by omega, ↓reduceIte, lt_irrefl, zero_add]
          have hrest : ∑ j ∈ univ.erase k, (if j.1 < k.1 + 1 then p - m j else 0) =
              ∑ j ∈ univ.erase k, (if j.1 < k.1 then p - m j else 0) := by
            refine sum_congr rfl fun j hj => ?_
            have hjne : j.1 ≠ k.1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
            by_cases hlt : j.1 < k.1
            · rw [if_pos (by omega), if_pos hlt]
            · rw [if_neg (by omega), if_neg hlt]
          rw [hrest, add_comm]
        omega
      have h1 := hs_exact ⟨k.1 + 1, hlast⟩
      have h2 := hs_exact k
      dsimp at h1
      omega
    · -- Last index k.1 = p - 1: s k + (p - m k) = ∑ j, (p - m j) = 2 * p
      have hk_last : k.1 = p - 1 := by omega
      have htot : s k + (p - m k) = 2 * p := by
        rw [← hm_sum]
        dsimp only [s, cumTurn]
        conv_rhs => rw [← add_sum_erase _ _ (mem_univ k)]
        conv_lhs => rw [← add_sum_erase _ _ (mem_univ k)]
        simp only [lt_irrefl, ↓reduceIte, zero_add]
        have hrest : ∑ j ∈ univ.erase k, (if j.1 < k.1 then p - m j else 0) =
            ∑ j ∈ univ.erase k, (p - m j) := by
          refine sum_congr rfl fun j hj => ?_
          have hjne : j.1 ≠ k.1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
          rw [if_pos (by omega)]
        rw [hrest, add_comm]
      have h2 := hs_exact k
      omega

end OMA.P_oeis_a262181

theorem OMA.solution : type_of% @OMA.S_oeis_a262181.main :=
  OMA.P_oeis_a262181.prove_main
