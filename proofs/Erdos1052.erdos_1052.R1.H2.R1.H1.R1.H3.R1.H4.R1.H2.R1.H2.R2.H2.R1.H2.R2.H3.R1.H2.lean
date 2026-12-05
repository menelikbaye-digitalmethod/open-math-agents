import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R2_H3_R1
import Mathlib

/-!
For a terminal simple prime (p) in the divisor chains, the half-shift ((p+1)/2)
is supported on the repeated primes and 2. Its 17-adic exponent is even by the
supplier hypothesis, and its residue modulo 3 then forces an even 2-adic exponent.
Summing over the resulting products of powers bounds the terminal weights.
-/

namespace OMA.Erdos1052FourRepeated

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance master_gen one_add_le_B)

private def weight (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem weight_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ weight p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  unfold weight
  exact div_nonneg (by positivity) (by linarith)

/-- The chain bound from reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1,
with the simple-prime 17-adic parity retained at each terminal prime. -/
private theorem terminal_bound {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p : ℕ, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (ha : 10 ≤ padicValNat 2 n) (h17 : 17 ∈ S)
    (hmod : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1)
    (hno : ¬ ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 17 ∧ n.factorization p = 1 ∧
      Odd ((1 + p ^ n.factorization p).factorization 17)) :
    ∃ L : Finset ℕ,
      (∀ p ∈ L, p.Prime ∧ p ≠ 2 ∧ p % 3 = 1 ∧ p ∉ S ∧
        (p + 1).primeFactors ⊆ insert 2 S ∧ Even ((p + 1).factorization 17)) ∧
      (2 : ℚ) ≤ (1025 / 1024) * (∏ z ∈ S, (1 + 1 / (z : ℚ) ^ 2)) *
        ∏ p ∈ L, weight p := by
  classical
  have hn0 := hn.2.ne'
  have ha' : 10 ≤ n.factorization 2 := by rwa [Nat.factorization_def n Nat.prime_two]
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hsimple (p : ℕ) (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hps : p ∉ S) :
      n.factorization p = 1 := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpos := hprime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hlt : ¬ 2 ≤ n.factorization p := fun h =>
      hps ((hS p).2 ⟨hprime, hp2, (hprime.pow_dvd_iff_le_factorization hn0).2 h⟩)
    omega
  have hfilter : (n.primeFactors.erase 2).filter (· ∈ S) = S := by
    ext p
    refine ⟨fun h => (mem_filter.mp h).2, fun hp => ?_⟩
    obtain ⟨hprime, hp2, hd⟩ := (hS p).1 hp
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr
      ⟨hprime, (dvd_pow_self p two_ne_zero).trans hd, hn0⟩⟩, hp⟩
  have E := kernel_balance hn h2 hsimple
  rw [hfilter] at E
  let P := (n.primeFactors.erase 2).filter (· ∉ S)
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≠ 2 := by
    obtain ⟨hp2, hp'⟩ := mem_erase.mp (mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors hp', hp2⟩
  have hK (r : ℕ) (hr : r.Prime) (hd : r ∣ ∏ z ∈ S, z ^ n.factorization z) : r ∈ S := by
    obtain ⟨p, hp, hpow⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp hd
    rwa [(Nat.prime_dvd_prime_iff_eq hr ((hS p).1 hp).1).mp (hr.dvd_of_dvd_pow hpow)]
  have hKpos : 0 < ∏ p ∈ S, p ^ n.factorization p :=
    prod_pos fun p hp => pow_pos ((hS p).1 hp).1.pos _
  obtain ⟨L, hLP, hterminal, hlower⟩ := master_gen hP hK hKpos E weight
    (fun p hp => ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩)
    (fun _ _ _ _ _ _ h => False.elim (h rfl))
  have hkernel : ((∏ p ∈ S, (1 + p ^ n.factorization p) : ℕ) : ℚ) /
      (∏ p ∈ S, p ^ n.factorization p : ℕ) ≤ ∏ p ∈ S, (1 + 1 / (p : ℚ) ^ 2) := by
    push_cast
    rw [← prod_div_distrib]
    apply prod_le_prod (fun p _ => by positivity)
    intro p hp
    obtain ⟨hprime, _, hd⟩ := (hS p).1 hp
    have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast hprime.one_lt.le
    have hp0 : (0 : ℚ) < p := zero_lt_one.trans_le hp1
    have hpow : (p : ℚ) ^ 2 ≤ (p : ℚ) ^ n.factorization p :=
      pow_le_pow_right₀ hp1 ((hprime.pow_dvd_iff_le_factorization hn0).1 hd)
    rw [add_div, div_self (pow_pos hp0 _).ne']
    linarith [one_div_le_one_div_of_le (pow_pos hp0 2) hpow]
  have hbinary : 1 + 1 / (2 : ℚ) ^ n.factorization 2 ≤ 1025 / 1024 := by
    have hp := pow_le_pow_right₀ (show (1 : ℚ) ≤ 2 by norm_num) ha'
    norm_num at hp
    linarith [one_div_le_one_div_of_le (show (0 : ℚ) < 1024 by norm_num) hp]
  refine ⟨L, ?_, hlower.trans ?_⟩
  · intro p hp
    obtain ⟨hp', hps⟩ := mem_filter.mp (hLP hp)
    obtain ⟨hp2, hp'⟩ := mem_erase.mp hp'
    have hpe := hsimple p hp' hp2 hps
    have hparity : Even ((p + 1).factorization 17) := by
      apply Nat.not_odd_iff_even.mp
      intro hodd
      apply hno
      exact ⟨p, hp', hp2, fun h => hps (h ▸ h17), hpe, by simpa [hpe, add_comm] using hodd⟩
    refine ⟨(hP p (hLP hp)).1, hp2, hmod p hp' hp2 hpe, hps, ?_, hparity⟩
    intro c hc
    by_cases hc2 : c = 2
    · simp [hc2]
    · exact mem_insert_of_mem (hterminal p hp c (Nat.prime_of_mem_primeFactors hc) hc2
        (Nat.dvd_of_mem_primeFactors hc))
  · apply mul_le_mul_of_nonneg_right (mul_le_mul hbinary hkernel (by positivity) (by norm_num))
    apply prod_nonneg
    exact fun p hp => weight_nonneg (hP p (hLP hp)).1.two_le

/-- A finite family of distinct products of powers is bounded by the product of
the geometric sums over the allowed bases. -/
private theorem reciprocal_sum_bound (U F : Finset ℕ) (b : ℕ → ℕ) (e : ℕ → ℕ → ℕ)
    (hb : ∀ p ∈ F, 2 ≤ b p) (hprod : ∀ t ∈ U, t = ∏ p ∈ F, b p ^ e t p) :
    ∑ t ∈ U, (t : ℚ)⁻¹ ≤ ∏ p ∈ F, (b p : ℚ) / ((b p : ℚ) - 1) := by
  classical
  let M := U.sup (fun t => F.sup (e t)) + 1
  let code (t : ℕ) (p : F) : Fin M := ⟨e t p % M, Nat.mod_lt _ (Nat.succ_pos _)⟩
  have hcode (t : ℕ) (ht : t ∈ U) (p : F) : (code t p : ℕ) = e t p := by
    have h₁ : e t p ≤ F.sup (e t) := Finset.le_sup p.property
    have h₂ : F.sup (e t) ≤ U.sup (fun t => F.sup (e t)) := Finset.le_sup (f := fun t => F.sup (e t)) ht
    exact Nat.mod_eq_of_lt (by dsimp [M]; omega)
  have heq (t : ℕ) (ht : t ∈ U) : t = ∏ p : F, b p ^ (code t p : ℕ) := by
    simp_rw [hcode t ht]
    rw [univ_eq_attach, prod_attach F (fun p => b p ^ e t p)]
    exact hprod t ht
  have hinj : Set.InjOn code ↑U := by
    intro t ht u hu h
    rw [heq t ht, heq u hu, h]
  calc
    ∑ t ∈ U, (t : ℚ)⁻¹ =
        ∑ f ∈ U.image code, ∏ p : F, ((b p : ℚ)⁻¹) ^ (f p : ℕ) := by
      rw [sum_image hinj]
      apply sum_congr rfl
      intro t ht
      have h := congrArg (Nat.cast : ℕ → ℚ) (heq t ht)
      push_cast at h
      rw [h, ← prod_inv_distrib]
      simp_rw [inv_pow]
    _ ≤ ∑ f : F → Fin M, ∏ p : F, ((b p : ℚ)⁻¹) ^ (f p : ℕ) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
        prod_nonneg fun _ _ => by positivity)
    _ = ∏ p : F, ∑ j : Fin M, ((b p : ℚ)⁻¹) ^ (j : ℕ) :=
      (Fintype.prod_sum (fun (p : F) (j : Fin M) => ((b p : ℚ)⁻¹) ^ (j : ℕ))).symm
    _ ≤ ∏ p : F, (b p : ℚ) / ((b p : ℚ) - 1) := by
      apply prod_le_prod (fun p _ => sum_nonneg fun _ _ => by positivity)
      intro p _
      have hbp : (2 : ℚ) ≤ b p := by exact_mod_cast hb p p.property
      have hb₀ : (0 : ℚ) < b p := by linarith
      have hi : (b p : ℚ)⁻¹ < 1 := (inv_lt_one₀ hb₀).2 (by linarith)
      rw [Fin.sum_univ_eq_sum_range, range_eq_Ico]
      apply (geom_sum_Ico_le_of_lt_one (by positivity) hi).trans_eq
      rw [pow_zero]
      field_simp [show (b p : ℚ) - 1 ≠ 0 by linarith]
    _ = ∏ p ∈ F, (b p : ℚ) / ((b p : ℚ) - 1) := by
      rw [univ_eq_attach, prod_attach F (fun p => (b p : ℚ) / ((b p : ℚ) - 1))]

private def base (p : ℕ) : ℕ := if p = 2 ∨ p = 17 then p ^ 2 else p

private def exponent (t p : ℕ) : ℕ :=
  if p = 2 ∨ p = 17 then t.factorization p / 2 else t.factorization p

private theorem powers_of_two_even_mod_three (k : ℕ) (h : 2 ^ k ≡ 1 [MOD 3]) :
    k % 2 = 0 := by
  by_contra hne
  have he : k = 2 * (k / 2) + 1 := by omega
  have h' : (2 : ℕ) ^ k ≡ 2 [MOD 3] := by
    rw [he, pow_succ, pow_mul]
    simpa using ((show (2 : ℕ) ^ 2 ≡ 1 [MOD 3] by decide).pow (k / 2)).mul
      (Nat.ModEq.refl 2)
  exact (by decide : ¬ (1 ≡ 2 [MOD 3])) (h.symm.trans h')

/-- Modulo 3 the odd repeated primes other than 17 contribute 1.
The parity of the 17-adic exponent therefore determines the parity at 2. -/
private theorem half_shift_expansion {t q : ℕ} (ht : t ≠ 0) (hq : q % 204 = 67)
    (hs : t.primeFactors ⊆ ({2, 17, 7, 184417, q} : Finset ℕ))
    (hm : t % 3 = 1) (h17 : Even (t.factorization 17)) :
    t = ∏ p ∈ ({2, 17, 7, 184417, q} : Finset ℕ), base p ^ exponent t p := by
  have hq2 : q ≠ 2 := by omega
  have hq17 : q ≠ 17 := by omega
  have hq7 : q ≠ 7 := by omega
  have hq184417 : q ≠ 184417 := by omega
  have hq3 : q ≡ 1 [MOD 3] := by change q % 3 = 1; omega
  have hexp : t = ∏ p ∈ ({2, 17, 7, 184417, q} : Finset ℕ), p ^ t.factorization p := by
    calc
      t = ∏ p ∈ t.primeFactors, p ^ t.factorization p :=
        Nat.prod_primeFactors_pow_factorization ht
      _ = _ := by
        apply prod_subset hs
        intro p _ hp
        by_cases hprime : p.Prime
        · rw [Nat.factorization_eq_zero_of_not_dvd (fun hd =>
            hp <| Nat.mem_primeFactors.mpr ⟨hprime, hd, ht⟩), pow_zero]
        · rw [Nat.factorization_eq_zero_of_not_prime _ hprime, pow_zero]
  have h17mod : 17 ^ t.factorization 17 ≡ 1 [MOD 3] := by
    obtain ⟨k, hk⟩ := h17
    rw [hk, ← two_mul, pow_mul]
    simpa using (show (17 : ℕ) ^ 2 ≡ 1 [MOD 3] by decide).pow k
  have h2mod : 2 ^ t.factorization 2 ≡ t [MOD 3] := by
    conv_rhs => rw [hexp]
    simp only [prod_insert (show 2 ∉ ({17, 7, 184417, q} : Finset ℕ) by simp [Ne.symm hq2]),
      prod_insert (show 17 ∉ ({7, 184417, q} : Finset ℕ) by simp [Ne.symm hq17]),
      prod_insert (show 7 ∉ ({184417, q} : Finset ℕ) by simp [Ne.symm hq7]),
      prod_insert (show 184417 ∉ ({q} : Finset ℕ) by simp [Ne.symm hq184417]),
      prod_singleton]
    have hrest := h17mod.mul (((show 7 ≡ 1 [MOD 3] by decide).pow (t.factorization 7)).mul
      (((show 184417 ≡ 1 [MOD 3] by decide).pow (t.factorization 184417)).mul (hq3.pow (t.factorization q))))
    simpa only [one_pow, mul_one] using ((Nat.ModEq.refl (2 ^ t.factorization 2)).mul hrest).symm
  have h2even := powers_of_two_even_mod_three _ (h2mod.trans (show t ≡ 1 [MOD 3] from hm))
  have h17even := Nat.even_iff.mp h17
  refine hexp.trans (prod_congr rfl fun p _ => ?_)
  by_cases hp : p = 2 ∨ p = 17
  · have h : t.factorization p = 2 * (t.factorization p / 2) := by
      rcases hp with rfl | rfl <;> omega
    rw [base, exponent, if_pos hp, if_pos hp, ← pow_mul, ← h]
  · simp [base, exponent, hp]

private theorem one_sub_sum_mul_prod_le_one (L : Finset ℕ) (x : ℕ → ℚ)
    (hx : ∀ p ∈ L, 0 ≤ x p) :
    (1 - ∑ p ∈ L, x p) * ∏ p ∈ L, (1 + x p) ≤ 1 := by
  classical
  induction L using Finset.induction_on with
  | empty => simp
  | insert p L hp ih =>
    rw [sum_insert hp, prod_insert hp]
    have hxL (j : ℕ) (hj : j ∈ L) := hx j (mem_insert_of_mem hj)
    have hxp := hx p (mem_insert_self p L)
    have hsum := sum_nonneg hxL
    have hprod : 0 ≤ ∏ j ∈ L, (1 + x j) :=
      prod_nonneg fun j hj => add_nonneg zero_le_one (hxL j hj)
    calc
      _ = (1 - ∑ j ∈ L, x j) * (∏ j ∈ L, (1 + x j)) -
            (x p * (x p + ∑ j ∈ L, x j)) * ∏ j ∈ L, (1 + x j) := by ring
      _ ≤ _ := sub_le_self _ (mul_nonneg (mul_nonneg hxp (add_nonneg hxp hsum)) hprod)
      _ ≤ _ := ih hxL

private theorem ratio_le_of_le {a b : ℚ} (ha : 1 < a) (hab : a ≤ b) :
    b / (b - 1) ≤ a / (a - 1) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

private theorem euler_bound {q : ℕ} (hq : q % 204 = 67) :
    (∏ p ∈ ({2,17,7,184417,q} : Finset ℕ), (base p : ℚ) / ((base p : ℚ) - 1)) ≤ 13 / 8 := by
  have hq2 : q ≠ 2 := by omega
  have hq17 : q ≠ 17 := by omega
  have hq7 : q ≠ 7 := by omega
  have hq184417 : q ≠ 184417 := by omega
  have hq67 : (67 : ℚ) ≤ q := by exact_mod_cast (show 67 ≤ q by omega)
  simp only [prod_insert (show 2 ∉ ({17, 7, 184417, q} : Finset ℕ) by simp [Ne.symm hq2]),
    prod_insert (show 17 ∉ ({7, 184417, q} : Finset ℕ) by simp [Ne.symm hq17]),
    prod_insert (show 7 ∉ ({184417, q} : Finset ℕ) by simp [Ne.symm hq7]),
    prod_insert (show 184417 ∉ ({q} : Finset ℕ) by simp [Ne.symm hq184417]),
    prod_singleton, base, hq2, hq17, or_self, if_false]
  norm_num
  have hrat := ratio_le_of_le (by norm_num : (1 : ℚ) < 67) hq67
  linarith

private theorem terminal_weights {L : Finset ℕ} {q : ℕ} (hq : q % 204 = 67)
    (hL : ∀ p ∈ L, p.Prime ∧ p ≠ 2 ∧ p % 3 = 1 ∧ p ∉ ({7,17,184417,q} : Finset ℕ) ∧
      (p + 1).primeFactors ⊆ ({2,7,17,184417,q} : Finset ℕ) ∧
      Even ((p + 1).factorization 17)) :
    ∏ p ∈ L, weight p ≤ 16 / 9 := by
  classical
  let half (p : ℕ) := (p + 1) / 2
  have hdouble (p : ℕ) (hp : p ∈ L) : 2 * half p = p + 1 := by
    obtain ⟨hprime, hp2, _⟩ := hL p hp
    have hodd := Nat.odd_iff.mp (hprime.odd_of_ne_two hp2)
    dsimp [half]
    omega
  have hmin (p : ℕ) (hp : p ∈ L) : 7 ≤ half p := by
    obtain ⟨hprime, hp2, hm, hps, _⟩ := hL p hp
    have hge := hprime.two_le
    have hne : p ≠ 7 := fun h => hps (h ▸ by simp)
    have he := hdouble p hp
    omega
  have hinj : Set.InjOn half ↑L := by
    intro p hp r hr h
    have h1 := hdouble p hp
    have h2 := hdouble r hr
    omega
  let U := insert 1 (insert 4 (L.image half))
  let F : Finset ℕ := {2,17,7,184417,q}
  have hF (p : ℕ) (hp : p ∈ F) : 2 ≤ base p := by
    simp only [F, mem_insert, mem_singleton] at hp
    rcases hp with hp | hp | hp | hp | hp <;> subst p
    · decide
    · decide
    · decide
    · decide
    · simp [base, show q ≠ 2 by omega, show q ≠ 17 by omega]
      omega
  have hexp (t : ℕ) (ht : t ∈ U) : t = ∏ p ∈ F, base p ^ exponent t p := by
    simp only [U, mem_insert] at ht
    rcases ht with rfl | rfl | ht
    · exact half_shift_expansion (by decide) hq (by simp) (by decide) (by simp)
    · refine half_shift_expansion (by decide) hq ?_ (by decide) ?_
      · rw [show (4 : ℕ) = 2 ^ 2 by decide,
          Nat.primeFactors_prime_pow two_ne_zero Nat.prime_two]
        simp
      · rw [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬17 ∣ 4)]
        decide
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
      obtain ⟨_, _, hmod, _, hsupport, hparity⟩ := hL p hp
      have htwo := hdouble p hp
      have ht0 : half p ≠ 0 := by have := hmin p hp; omega
      refine half_shift_expansion ht0 hq ?_ (by omega) ?_
      · intro r hr
        have hd : r ∣ p + 1 := by
          rw [← htwo]
          exact (Nat.dvd_of_mem_primeFactors hr).trans (dvd_mul_left _ _)
        have h := hsupport (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr, hd, by omega⟩)
        simpa only [mem_insert, mem_singleton, or_left_comm, or_assoc] using h
      · rwa [← htwo, Nat.factorization_mul (by decide) ht0, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 17 ∣ 2), zero_add] at hparity
  have hsmall (i : ℕ) (hi : i < 7) : i ∉ L.image half := by
    intro he
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    exact (not_lt_of_ge (hmin p hp)) hi
  have hrecip := (reciprocal_sum_bound U F base exponent hF hexp).trans (euler_bound hq)
  dsimp only [U] at hrecip
  rw [sum_insert (by simp [hsmall 1 (by decide)]), sum_insert (hsmall 4 (by decide)),
    sum_image hinj] at hrecip
  norm_num at hrecip
  let x (p : ℕ) : ℚ := (7 / 6) * (half p : ℚ)⁻¹
  have hx (p : ℕ) (_ : p ∈ L) : 0 ≤ x p := by dsimp [x]; positivity
  have hxsum : ∑ p ∈ L, x p ≤ 7 / 16 := by
    simp only [x, ← mul_sum]
    linarith
  have hpoint (p : ℕ) (hp : p ∈ L) : weight p ≤ 1 + x p := by
    have hcast : 2 * (half p : ℚ) = (p : ℚ) + 1 := by exact_mod_cast hdouble p hp
    have ht : (7 : ℚ) ≤ half p := by exact_mod_cast hmin p hp
    have hp' : (p : ℚ) = 2 * (half p : ℚ) - 1 := by linarith
    have heq : weight p = 1 + 1 / ((half p : ℚ) - 1) := by
      unfold weight
      rw [hp']
      field_simp [show (half p : ℚ) - 1 ≠ 0 by linarith,
        show 2 * (half p : ℚ) - 1 - 1 ≠ 0 by linarith]
      ring
    rw [heq]
    change 1 + 1 / ((half p : ℚ) - 1) ≤ 1 + (7 / 6) * (half p : ℚ)⁻¹
    rw [add_le_add_iff_left, ← one_div, mul_one_div,
      div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  refine (prod_le_prod (fun p hp => weight_nonneg (hL p hp).1.two_le) hpoint).trans ?_
  have hprod : 0 ≤ ∏ p ∈ L, (1 + x p) :=
    prod_nonneg fun p hp => add_nonneg zero_le_one (hx p hp)
  have hbound := one_sub_sum_mul_prod_le_one L x hx
  have h : (9 / 16 : ℚ) * ∏ p ∈ L, (1 + x p) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith : (9 / 16 : ℚ) ≤ 1 - ∑ p ∈ L, x p) hprod).trans hbound
  linarith

private theorem repeated_weights {q : ℕ} (hq : q % 204 = 67) :
    (1025 / 1024 : ℚ) * (∏ p ∈ ({7,17,184417,q} : Finset ℕ), (1 + 1 / (p : ℚ) ^ 2)) ≤
      21 / 20 := by
  have hq17 : q ≠ 17 := by omega
  have hq7 : q ≠ 7 := by omega
  have hq184417 : q ≠ 184417 := by omega
  have hq67 : (67 : ℚ) ≤ q := by exact_mod_cast (show 67 ≤ q by omega)
  have hsq : (67 : ℚ) ^ 2 ≤ (q : ℚ) ^ 2 := by gcongr
  have hinv := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 67 ^ 2) hsq
  simp only [prod_insert (show 7 ∉ ({17, 184417, q} : Finset ℕ) by simp [Ne.symm hq7]),
    prod_insert (show 17 ∉ ({184417, q} : Finset ℕ) by simp [Ne.symm hq17]),
    prod_insert (show 184417 ∉ ({q} : Finset ℕ) by simp [Ne.symm hq184417]), prod_singleton]
  norm_num at hinv ⊢
  linarith

end OMA.Erdos1052FourRepeated

open OMA.Erdos1052FourRepeated in
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R2_H3_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n hn S hS _ _ _ _ ha hmod _ _ _ _ _ h17 _ hno _ _ _ _ _ _ _ _ _ _ hlast
  obtain ⟨q, _, rfl, hq, _⟩ := hlast
  obtain ⟨L, hL, hlower⟩ := terminal_bound hn hS (by omega) h17 hmod hno
  have hlim := terminal_weights hq hL
  have hnonneg : 0 ≤ ∏ p ∈ L, weight p :=
    Finset.prod_nonneg fun p hp => weight_nonneg (hL p hp).1.two_le
  have h : (2 : ℚ) ≤ (21 / 20) * (16 / 9) :=
    hlower.trans (mul_le_mul (repeated_weights hq) hlim hnonneg (by norm_num))
  norm_num at h
