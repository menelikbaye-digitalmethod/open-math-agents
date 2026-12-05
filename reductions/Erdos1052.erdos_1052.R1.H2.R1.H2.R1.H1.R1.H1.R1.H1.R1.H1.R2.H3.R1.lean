import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2

/-!
When 17 divides the binary exponent, the four odd prime factors of 2^272+1
must all occur with multiplicity at least two. The admissibility product
allows at most six such primes. Two further collections of three primes
then exclude entire exponent classes for 65537 and 5441. A separate parity
argument on the odd factors of 2^688+1 removes 43 for the whole family.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.Erdos1052C17
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2 (prime_65537 dvd_odd_mul_16 dvd_base_of_mod kernel_component_dvd_2n)

-- Lucas verifier from @Menelik Baye and @futurum-dev, as adapted in Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.
set_option maxRecDepth 12000 in
theorem prime_of_cert (p a : ℕ) (L : List ℕ) :
    let power := Nat.binaryRec (motive := fun _ => ℕ) (1 % p)
      (fun b _ t => (if b then a * (t * t) else t * t) % p)
    (decide (1 < p) && (p - 1 == L.prod) && (power (p - 1) == 1) &&
      L.all (fun q => power ((p - 1) / q) != 1)) = true →
    (∀ q ∈ L, q.Prime) → p.Prime := by
  intro power hc hL
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨hp, hprod⟩, hfull⟩, hall⟩ := hc
  have cast_power (n : ℕ) : (power n : ZMod p) = (a : ZMod p) ^ n := by
    induction n using Nat.binaryRec with
    | zero => simp [power, Nat.binaryRec_zero, ZMod.natCast_mod]
    | bit b n ih =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      change (((if b then a * (power n * power n) else power n * power n) % p : ℕ) : ZMod p) =
        (a : ZMod p) ^ (n.bit b)
      rw [ZMod.natCast_mod]
      cases b
      · simp [Nat.bit, two_mul, pow_add, ih]
      · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]
  have power_lt (n : ℕ) : power n < p := by
    induction n using Nat.binaryRec with
    | zero => exact Nat.mod_lt _ (by omega)
    | bit b n _ =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · simpa only [hfull, Nat.cast_one] using (cast_power (p - 1)).symm
  · intro q hq hqd h
    rw [hprod] at hqd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    have hqx' : q = x := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx
    subst hqx'
    have hcast : (power ((p - 1) / q) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [cast_power, h, Nat.cast_one]
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    exact hall q hx (by simpa only [Nat.mod_eq_of_lt (power_lt _), Nat.mod_eq_of_lt hp] using hmod)

set_option maxRecDepth 16000 in
lemma prime_109367 : Nat.Prime 109367 := by
  apply prime_of_cert 109367 5 [2, 149, 367] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first
    | norm_num

set_option maxRecDepth 16000 in
lemma prime_317371 : Nat.Prime 317371 := by
  apply prime_of_cert 317371 12 [2, 3, 5, 71, 149] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | norm_num

set_option maxRecDepth 16000 in
lemma prime_33641327 : Nat.Prime 33641327 := by
  apply prime_of_cert 33641327 5 [2, 53, 317371] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first
    | exact prime_317371
    | norm_num

set_option maxRecDepth 16000 in
lemma prime_34061 : Nat.Prime 34061 := by
  apply prime_of_cert 34061 2 [2, 2, 5, 13, 131] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | norm_num

set_option maxRecDepth 16000 in
lemma prime_16421 : Nat.Prime 16421 := by
  apply prime_of_cert 16421 2 [2, 2, 5, 821] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first
    | norm_num

set_option maxRecDepth 16000 in
lemma prime_32843 : Nat.Prime 32843 := by
  apply prime_of_cert 32843 2 [2, 16421] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  all_goals first
    | exact prime_16421
    | norm_num

set_option maxRecDepth 16000 in
lemma prime_65687 : Nat.Prime 65687 := by
  apply prime_of_cert 65687 5 [2, 32843] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  all_goals first
    | exact prime_32843
    | norm_num

set_option maxRecDepth 16000 in
lemma prime_572765416193 : Nat.Prime 572765416193 := by
  apply prime_of_cert 572765416193 3 [2, 2, 2, 2, 2, 2, 2, 2, 34061, 65687] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact prime_34061
    | exact prime_65687
    | norm_num

set_option maxRecDepth 16000 in
lemma prime_37802517468739 : Nat.Prime 37802517468739 := by
  apply prime_of_cert 37802517468739 2 [2, 3, 11, 572765416193] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first
    | exact prime_572765416193
    | norm_num

set_option maxRecDepth 16000 in
lemma prime_335631827046798245410603730138717057 : Nat.Prime 335631827046798245410603730138717057 := by
  apply prime_of_cert 335631827046798245410603730138717057 3 [2, 2, 2, 2, 2, 2, 2, 17, 569, 1949, 109367, 33641327, 37802517468739] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact prime_109367
    | exact prime_33641327
    | exact prime_37802517468739
    | norm_num

set_option maxRecDepth 16000 in
lemma prime_20249 : Nat.Prime 20249 := by
  apply prime_of_cert 20249 3 [2, 2, 2, 2531] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first
    | norm_num

set_option maxRecDepth 16000 in
lemma prime_66841 : Nat.Prime 66841 := by
  apply prime_of_cert 66841 7 [2, 2, 2, 3, 5, 557] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | norm_num

set_option maxRecDepth 16000 in
lemma prime_5105341 : Nat.Prime 5105341 := by
  apply prime_of_cert 5105341 2 [2, 2, 3, 3, 5, 113, 251] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | norm_num

set_option maxRecDepth 16000 in
lemma prime_38039 : Nat.Prime 38039 := by
  apply prime_of_cert 38039 7 [2, 7, 11, 13, 19] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | norm_num

set_option maxRecDepth 16000 in
lemma prime_76079 : Nat.Prime 76079 := by
  apply prime_of_cert 76079 11 [2, 38039] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  all_goals first
    | exact prime_38039
    | norm_num

set_option maxRecDepth 16000 in
lemma prime_608633 : Nat.Prime 608633 := by
  apply prime_of_cert 608633 3 [2, 2, 2, 76079] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first
    | exact prime_76079
    | norm_num

set_option maxRecDepth 16000 in
lemma prime_20528439005046674987321 : Nat.Prime 20528439005046674987321 := by
  apply prime_of_cert 20528439005046674987321 3 [2, 2, 2, 5, 7, 353, 66841, 5105341, 608633] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact prime_66841
    | exact prime_5105341
    | exact prime_608633
    | norm_num

set_option maxRecDepth 16000 in
lemma prime_347464358599420020835395247 : Nat.Prime 347464358599420020835395247 := by
  apply prime_of_cert 347464358599420020835395247 5 [2, 3, 7, 13, 31, 20528439005046674987321] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact prime_20528439005046674987321
    | norm_num

set_option maxRecDepth 16000 in
lemma prime_63406006407727721042109834220642811713 : Nat.Prime 63406006407727721042109834220642811713 := by
  apply prime_of_cert 63406006407727721042109834220642811713 7 [2, 2, 2, 2, 2, 2, 3, 11, 17, 251, 20249, 347464358599420020835395247] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact prime_20249
    | exact prime_347464358599420020835395247
    | norm_num

set_option maxRecDepth 16000 in
lemma prime_4365089 : Nat.Prime 4365089 := by
  apply prime_of_cert 4365089 12 [2, 2, 2, 2, 2, 7, 13, 1499] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | norm_num

set_option maxRecDepth 16000 in
lemma prime_41609 : Nat.Prime 41609 := by
  apply prime_of_cert 41609 3 [2, 2, 2, 7, 743] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | norm_num

set_option maxRecDepth 16000 in
lemma prime_332873 : Nat.Prime 332873 := by
  apply prime_of_cert 332873 3 [2, 2, 2, 41609] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first
    | exact prime_41609
    | norm_num

set_option maxRecDepth 16000 in
lemma prime_6657461 : Nat.Prime 6657461 := by
  apply prime_of_cert 6657461 2 [2, 2, 5, 332873] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first
    | exact prime_332873
    | norm_num

set_option maxRecDepth 16000 in
lemma prime_33766642193 : Nat.Prime 33766642193 := by
  apply prime_of_cert 33766642193 3 [2, 2, 2, 2, 317, 6657461] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact prime_6657461
    | norm_num

set_option maxRecDepth 16000 in
lemma prime_38899171806337 : Nat.Prime 38899171806337 := by
  apply prime_of_cert 38899171806337 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 33766642193] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact prime_33766642193
    | norm_num

set_option maxRecDepth 16000 in
lemma prime_16693 : Nat.Prime 16693 := by
  apply prime_of_cert 16693 2 [2, 2, 3, 13, 107] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | norm_num

set_option maxRecDepth 16000 in
lemma prime_29416339 : Nat.Prime 29416339 := by
  apply prime_of_cert 29416339 3 [2, 3, 3, 3, 7, 59, 1319] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | norm_num

set_option maxRecDepth 16000 in
lemma prime_731762088686190817 : Nat.Prime 731762088686190817 := by
  apply prime_of_cert 731762088686190817 5 [2, 2, 2, 2, 2, 3, 19, 19, 43, 16693, 29416339] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact prime_16693
    | exact prime_29416339
    | norm_num

set_option maxRecDepth 16000 in
lemma prime_4453937 : Nat.Prime 4453937 := by
  apply prime_of_cert 4453937 3 [2, 2, 2, 2, 29, 29, 331] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | norm_num

set_option maxRecDepth 16000 in
lemma prime_2144033 : Nat.Prime 2144033 := by
  apply prime_of_cert 2144033 3 [2, 2, 2, 2, 2, 11, 6091] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | norm_num

set_option maxRecDepth 16000 in
lemma prime_22807 : Nat.Prime 22807 := by
  apply prime_of_cert 22807 3 [2, 3, 3, 7, 181] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | norm_num

set_option maxRecDepth 16000 in
lemma prime_103487173 : Nat.Prime 103487173 := by
  apply prime_of_cert 103487173 2 [2, 2, 3, 1721, 5011] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | norm_num

set_option maxRecDepth 16000 in
lemma prime_40218352506571441 : Nat.Prime 40218352506571441 := by
  apply prime_of_cert 40218352506571441 13 [2, 2, 2, 2, 3, 5, 71, 22807, 103487173] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact prime_22807
    | exact prime_103487173
    | norm_num


lemma three_shift {q : ℕ} (hq : q%3 = 2) : 3 ∣ q+1 := by omega

lemma subproduct {S T : Finset ℕ} {t : ℕ} (hT : T ⊆ S)
    (hs : ∀ z ∈ S, S.card+3 ≤ z)
    (hu : ∏ z ∈ S, (((z : ℚ)+1)/(z-2-(S.card : ℚ))) ≤ 2101/2097)
    (ht : t ≤ S.card) : ∏ z ∈ T, (((z : ℚ)+1)/(z-2-(t : ℚ))) ≤ 2101/2097 := by
  let F (i z : ℕ) : ℚ := ((z : ℚ)+1)/(z-2-(i : ℚ))
  have lower {z : ℕ} (hz : z ∈ S) : (S.card : ℚ)+3 ≤ z := by exact_mod_cast hs z hz
  have ht' : (t : ℚ) ≤ S.card := by exact_mod_cast ht
  have h1 {z : ℕ} (hz : z ∈ S) : 1 ≤ F S.card z := by
    have := lower hz
    apply (le_div_iff₀ (by linarith)).mpr
    linarith
  have hm : ∏ z ∈ T, F t z ≤ ∏ z ∈ T, F S.card z := by
    apply Finset.prod_le_prod
    · intro z hz
      have := lower (hT hz)
      exact div_nonneg (by positivity) (by linarith)
    · intro z hz
      have := lower (hT hz)
      exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  exact hm.trans ((Finset.prod_le_prod_of_subset_of_one_le hT
    (fun z hz => zero_le_one.trans (h1 (hT hz))) (fun z hz _ => h1 hz)).trans hu)

lemma pair_bound {S : Finset ℕ} {p q t : ℕ} (hp : p ∈ S) (hq : q ∈ S) (hne : p ≠ q)
    (hs : ∀ z ∈ S, S.card+3 ≤ z)
    (hu : ∏ z ∈ S, (((z : ℚ)+1)/(z-2-(S.card : ℚ))) ≤ 2101/2097)
    (ht : t ≤ S.card) :
    (((p : ℚ)+1)/(p-2-(t : ℚ))) * (((q : ℚ)+1)/(q-2-(t : ℚ))) ≤ 2101/2097 := by
  have hsub : ({p,q} : Finset ℕ) ⊆ S := Finset.insert_subset_iff.mpr ⟨hp,Finset.singleton_subset_iff.mpr hq⟩
  simpa only [Finset.prod_pair hne] using subproduct hsub hs hu ht

lemma cutoff {z : ℕ} (hz : 128 ≤ z)
    (h : (((z : ℚ)+1)/(z-2-5)) * ((5442/5434)*(65538/65530)) ≤ 2101/2097) : 25606 ≤ z := by
  have zl : (128 : ℚ) ≤ z := by exact_mod_cast hz
  have den : (0 : ℚ) < z-2-5 := by linarith
  have hh := (le_div_iff₀ (by norm_num : (0 : ℚ) < (5442/5434)*(65538/65530))).mpr h
  rw [div_le_iff₀ den] at hh
  norm_num at hh
  by_contra! bad
  have zu : (z : ℚ) ≤ 25605 := by exact_mod_cast (Nat.le_of_lt_succ bad)
  linarith

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2000000 in
lemma restrictions {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ)+1)/(z-2-(S.card : ℚ))) ≤ 2101/2097)
    (h5 : 5 ∣ n) (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (ha : padicValNat 2 n % 32 = 16) (hf : 65537^2 ∣ n)
    (hcases : n.factorization 65537 % 32 = 16 ∨ 128 ∣ n.factorization 65537)
    (h17 : 17 ∣ padicValNat 2 n → 5441^2 ∣ n) :
    (¬43 ∣ padicValNat 2 n) ∧ (17 ∣ padicValNat 2 n → (({5441,65537,335631827046798245410603730138717057,
    63406006407727721042109834220642811713} : Finset ℕ) ⊆ S ∧
  S.card ≤ 6 ∧ 128 ∣ n.factorization 65537 ∧
  n.factorization 5441 % 8 ≠ 4 ∧ n.factorization 5441 % 16 ≠ 8 ∧
  n.factorization 5441 % 64 ≠ 32 ∧
  (∀ z ∈ S, z ≠ 5441 → z ≠ 65537 → 25606 ≤ z) ∧
  (∀ r ∈ ([13,31,41,73,83,109,229] : List ℕ), ¬r ∣ padicValNat 2 n))) := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card+3 ≤ z :=
    fun z hz => ⟨((hS z).mp hz).1,hadm z hz⟩
  have hNb := adm_ge_2100 hNS hprod
  obtain ⟨K,K',P,hP,hK,hK1,hKr,E,hmem⟩ := setup7 h hS h2
  obtain ⟨closed, seed, unique, _, _, _, _, _⟩ := facts hP hK E
  have m5 := (hmem 5).mpr ⟨by decide, by decide,h5,big_notMem hNb (by decide)⟩
  have absent {q : ℕ} (hq : q.Prime) (hlt : q < 2100)
      (hout : q ∉ ([2,3,5,7,19,31,223,607] : List ℕ)) : ¬q ∣ n := fun hd =>
    hout (by simpa using hsmall q hq hd hlt)
  have clash {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 2^(padicValNat 2 n)+1)
      (hneq : p ≠ 5) (h3 : 3 ∣ p+1) : p ∈ S := by
    by_contra hs
    exact hneq (unique 3 (by decide) (by decide) (big_notMem hNb (by decide))
      p (seed p hp hp2 hs hd) 5 m5 h3 (by decide))
  have below {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ n)
      (hq : q.Prime) (hq2 : q ≠ 2) (hlt : q < 2100) (hout : q ∉ ([2,3,5,7,19,31,223,607] : List ℕ))
      (hdiv : q ∣ p+1) : p ∈ S := by
    by_contra hs
    have hm := (hmem p).mpr ⟨hp,hp2,hd,hs⟩
    exact absent hq hlt hout (((hmem q).mp (closed q hq hq2 (big_notMem hNb hlt) p hm hdiv)).2.2.1)
  have seed_n {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 2^(padicValNat 2 n)+1) : p ∣ n := by
    by_cases hs : p ∈ S
    · exact (dvd_pow_self _ (by decide : 2 ≠ 0)).trans ((hS p).mp hs).2.2
    · exact ((hmem p).mp (seed p hp hp2 hs hd)).2.2.1
  have Fmem := (hS 65537).mpr ⟨prime_65537, by decide, hf⟩
  have cap {p t : ℕ} (hp : p ∈ S) (hne : p ≠ 65537)
      (hnum : 2101/2097 < (((p : ℚ)+1)/(p-2-(t : ℚ))) * ((65537+1)/(65537-2-(t : ℚ)))) : S.card < t := by
    by_contra! hle
    exact (not_lt_of_ge (pair_bound hp Fmem hne (fun z hz => (hadm z hz).2) hprod hle)) hnum
  have comp {p q : ℕ} (hpm : p ∈ S) (hq : q.Prime) (hqt : q ≠ 2)
      (hd : q ∣ p^n.factorization p+1) : q ∣ n := by
    have H := kernel_component_dvd_2n h hS h2 hpm (by decide : Nat.Prime 5)
      (by decide) h5 (big_notMem hNb (by decide))
    have Hq := (hd.trans (dvd_mul_right _ _)).trans H
    exact (hq.dvd_mul.mp Hq).resolve_left (fun hh => hqt ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hh))
  constructor
  · intro h43
    let D := (2^688+1)/(2753*65537)
    have DH : D % 3 = 2 := by decide +kernel
    obtain ⟨q,hq,hd,hres⟩ := exists_prime_mod3 D DH
    have hsmallD {p : ℕ} (hh : ¬p ∣ D) : q ≠ p := fun he => hh (he ▸ hd)
    have root := dvd_odd_mul_16 (p:=q) ha (by decide) h43 (hd.trans (by decide +kernel : D ∣ 2^(16*43)+1))
    have mQ := clash hq (hsmallD (by decide +kernel)) root (hsmallD (by decide +kernel)) (three_shift hres)
    have mP := clash (by norm_num : Nat.Prime 2753) (by decide)
      (dvd_odd_mul_16 ha (by decide) h43 (by decide +kernel)) (by decide) (by decide)
    have upper := cap (t:=3) mP (by decide) (by norm_num)
    have sub : ({q,2753,65537} : Finset ℕ) ⊆ S := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨mQ,mP,Fmem⟩
    have lower := Finset.card_le_card sub
    have hqp := hsmallD (p:=2753) (by decide +kernel)
    have hqf := hsmallD (p:=65537) (by decide +kernel)
    simp [hqp,hqf] at lower
    exact (Nat.not_le_of_gt upper) lower
  · intro hdiv
    have m5441 := (hS 5441).mpr ⟨by norm_num,by decide,h17 hdiv⟩
    have upper := cap (t:=7) m5441 (by decide) (by norm_num)
    have extract {p : ℕ} (hd : p ∣ 2^272+1) : p ∣ 2^(padicValNat 2 n)+1 :=
      dvd_odd_mul_16 ha (by decide) hdiv hd
    have mB := clash prime_335631827046798245410603730138717057 (by decide)
      (extract (by decide +kernel)) (by decide) (by decide)
    have mC := below prime_63406006407727721042109834220642811713 (by decide)
      (seed_n prime_63406006407727721042109834220642811713 (by decide) (extract (by decide +kernel)))
      (by decide : Nat.Prime 839) (by decide) (by decide) (by decide) (by decide)
    have base : ({5441,65537,335631827046798245410603730138717057,
        63406006407727721042109834220642811713} : Finset ℕ) ⊆ S := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨m5441,Fmem,mB,mC⟩
    have gap (z : ℕ) (hz : z ∈ S) (h1 : z ≠ 5441) (h2 : z ≠ 65537) : 25606 ≤ z := by
      by_contra! hlo
      have hb : z ≠ 335631827046798245410603730138717057 := Nat.ne_of_lt (hlo.trans (by decide))
      have hc : z ≠ 63406006407727721042109834220642811713 := Nat.ne_of_lt (hlo.trans (by decide))
      have T : insert z ({5441,65537,335631827046798245410603730138717057,
          63406006407727721042109834220642811713} : Finset ℕ) ⊆ S := Finset.insert_subset_iff.mpr ⟨hz,base⟩
      have cc := Finset.card_le_card T
      have hc5 : 5 ≤ S.card := by simpa [h1,h2,hb,hc] using cc
      have U : ({z,5441,65537} : Finset ℕ) ⊆ S := by
        simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨hz,m5441,Fmem⟩
      have up := subproduct U (fun x hx => (hadm x hx).2) hprod hc5
      have hfar : 25606 ≤ z := cutoff (hadm z hz).1 (by
        norm_num [Finset.prod_insert, h1, h2] at up ⊢
        rw [mul_div_mul_comm] at up
        norm_num at up
        exact up)
      exact (Nat.not_le_of_gt hlo) hfar
    have sieve (r p q : ℕ) (hr : r % 2 = 1) (hp : p.Prime) (hp2 : p ≠ 2)
        (hpow : p ∣ 2^(16*r)+1) (hq : q.Prime) (hq2 : q ≠ 2) (hqsmall : q < 2100)
        (hout : q ∉ ([2,3,5,7,19,31,223,607] : List ℕ)) (hd : q ∣ p+1)
        (h1 : p ≠ 5441) (h2 : p ≠ 65537) (h3 : p < 25606) : ¬r ∣ padicValNat 2 n := by
      intro rd
      have pm := below hp hp2 (seed_n hp hp2 (dvd_odd_mul_16 ha hr rd hpow)) hq hq2 hqsmall hout hd
      exact (not_le_of_gt h3) (gap p pm h1 h2)
    have full {x y z : ℕ} (hm : ({x,y,z} : Finset ℕ) ⊆ S)
        (hc : ({5441,65537,335631827046798245410603730138717057,
            63406006407727721042109834220642811713,x,y,z} : Finset ℕ).card = 7) : False := by
      have sub : ({5441,65537,335631827046798245410603730138717057,
          63406006407727721042109834220642811713,x,y,z} : Finset ℕ) ⊆ S := by
        simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff] at base hm ⊢
        exact ⟨base.1,base.2.1,base.2.2.1,base.2.2.2,hm⟩
      have lower := Finset.card_le_card sub
      rw [hc] at lower
      exact (Nat.not_le_of_gt upper) lower
    have exclusions (r : ℕ) (hr : r ∈ ([13,31,41,73,83,109,229] : List ℕ)) : ¬r ∣ padicValNat 2 n := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · intro h13
        have h221 : 221 ∣ padicValNat 2 n := (show Nat.Coprime 17 13 by decide).mul_dvd_of_dvd_of_dvd hdiv h13
        let N := 2^(16*221)+1
        let D := N/((2^272+1)*1272961*13988417)
        have lift {p : ℕ} (hp : p ∣ N) : p ∣ 2^(padicValNat 2 n)+1 := dvd_odd_mul_16 ha (by decide) h221 hp
        have mX := below (by norm_num : Nat.Prime 1272961) (by decide)
          (seed_n (by norm_num : Nat.Prime 1272961) (by decide) (lift (by decide +kernel)))
          (by decide : Nat.Prime 139) (by decide) (by decide) (by decide) (by decide)
        have mY := clash (by norm_num : Nat.Prime 13988417) (by decide) (lift (by decide +kernel))
          (by decide) (by decide)
        obtain ⟨q,hq,hD,hres⟩ := exists_prime_mod3 D (by decide +kernel)
        have ne {p : ℕ} (h : ¬p ∣ D) : q ≠ p := fun he => h (he ▸ hD)
        have mQ := clash hq (ne (by decide +kernel)) (lift (hD.trans (by decide +kernel : D ∣ N)))
          (ne (by decide +kernel)) (three_shift hres)
        apply full (x:=1272961) (y:=13988417) (z:=q)
        · simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨mX,mY,mQ⟩
        · have hq1 := ne (p:=5441) (by decide +kernel)
          have hq2 := ne (p:=65537) (by decide +kernel)
          have hq3 := ne (p:=335631827046798245410603730138717057) (by decide +kernel)
          have hq4 := ne (p:=63406006407727721042109834220642811713) (by decide +kernel)
          have hqx := ne (p:=1272961) (by decide +kernel)
          have hqy := ne (p:=13988417) (by decide +kernel)
          norm_num [Ne.symm hq1, Ne.symm hq2, Ne.symm hq3, Ne.symm hq4, Ne.symm hqx, Ne.symm hqy]
      · exact sieve 31 5953 13 (by decide) (by norm_num) (by decide) (by decide +kernel)
          (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact sieve 41 7873 127 (by decide) (by norm_num) (by decide) (by decide +kernel)
          (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact sieve 73 4673 41 (by decide) (by norm_num) (by decide) (by decide +kernel)
          (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact sieve 83 15937 13 (by decide) (by norm_num) (by decide) (by decide +kernel)
          (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact sieve 109 6977 1163 (by decide) (by norm_num) (by decide) (by decide +kernel)
          (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact sieve 229 14657 349 (by decide) (by norm_num) (by decide) (by decide +kernel)
          (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have gain {b k p q : ℕ} (hb : b ∈ S) (he : n.factorization b % (2*k) = k)
        (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ b^k+1)
        (hq : q.Prime) (h2q : q ≠ 2) (hlt : q < 2100)
        (hout : q ∉ ([2,3,5,7,19,31,223,607] : List ℕ)) (hs : q ∣ p+1) : p ∈ S :=
      below hp hp2 (comp hb hp hp2 (dvd_base_of_mod he hd)) hq h2q hlt hout hs
    refine ⟨base,Nat.le_of_lt_succ upper, hcases.resolve_left (fun he => ?_), ?_, ?_, ?_, gap, exclusions⟩
    · apply full (x:=4365089) (y:=38899171806337) (z:=731762088686190817) _ (by decide)
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨gain Fmem (k:=16) he prime_4365089 (by decide) (by decide +kernel) (by decide : Nat.Prime 17)
          (by decide) (by decide) (by decide) (by decide),
        gain Fmem (k:=16) he prime_38899171806337 (by decide) (by decide +kernel) (by decide : Nat.Prime 23)
          (by decide) (by decide) (by decide) (by decide),
        gain Fmem (k:=16) he prime_731762088686190817 (by decide) (by decide +kernel) (by decide : Nat.Prime 131)
          (by decide) (by decide) (by decide) (by decide)⟩
    · intro he
      exact absent (by decide : Nat.Prime 89) (by decide) (by decide)
        (comp m5441 (by decide) (by decide) (dvd_base_of_mod (c:=4) he (by decide +kernel)))
    · intro he
      apply full (x:=4453937) (y:=2144033) (z:=40218352506571441) _ (by decide)
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨gain m5441 (k:=8) he prime_4453937 (by decide) (by decide +kernel) (by decide : Nat.Prime 349)
          (by decide) (by decide) (by decide) (by decide),
        gain m5441 (k:=8) he prime_2144033 (by decide) (by decide +kernel) (by decide : Nat.Prime 311)
          (by decide) (by decide) (by decide) (by decide),
        gain m5441 (k:=8) he prime_40218352506571441 (by decide) (by decide +kernel) (by decide : Nat.Prime 17)
          (by decide) (by decide) (by decide) (by decide)⟩
    · intro he
      exact absent (by decide : Nat.Prime 257) (by decide) (by decide)
        (comp m5441 (by decide) (by decide) (dvd_base_of_mod (c:=32) he (by decide +kernel)))

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    16 ∣ n.factorization 65537 →
    (n.factorization 65537 % 32 = 16 ∨ 128 ∣ n.factorization 65537) →
    ¬ 5 ∣ padicValNat 2 n → ¬ 11 ∣ padicValNat 2 n →
    ¬43 ∣ padicValNat 2 n → ¬17 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    16 ∣ n.factorization 65537 →
    (n.factorization 65537 % 32 = 16 ∨ 128 ∣ n.factorization 65537) →
    ¬ 5 ∣ padicValNat 2 n → ¬ 11 ∣ padicValNat 2 n →
    ¬43 ∣ padicValNat 2 n → 17 ∣ padicValNat 2 n →
    Even (n.factorization 5441) → (({5441,65537,335631827046798245410603730138717057,
    63406006407727721042109834220642811713} : Finset ℕ) ⊆ S ∧
  S.card ≤ 6 ∧ 128 ∣ n.factorization 65537 ∧
  n.factorization 5441 % 8 ≠ 4 ∧ n.factorization 5441 % 16 ≠ 8 ∧
  n.factorization 5441 % 64 ≠ 32 ∧
  (∀ z ∈ S, z ≠ 5441 → z ≠ 65537 → 25606 ≤ z) ∧
  (∀ r ∈ ([13,31,41,73,83,109,229] : List ℕ), ¬r ∣ padicValNat 2 n)) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2.H3 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, ?_⟩
  intro n h nsq S hs size upper h4 d3 d5 d7 d19 hall h16 h64 d31 small d223 d607 h48 thick card ha F h3 h7 e16 ec h5 h11 h17
  obtain ⟨h43,branch⟩ := restrictions h hs size upper d5 small ha F ec (fun hd => (h17 hd).1)
  by_cases hd : 17 ∣ padicValNat 2 n
  · exact (hB n h nsq S hs size upper h4 d3 d5 d7 d19 hall h16 h64 d31 small d223 d607 h48 thick card
      ha F h3 h7 e16 ec h5 h11 h43 hd (h17 hd).2 (branch hd)).trans (le_max_right _ _)
  · exact (hA n h nsq S hs size upper h4 d3 d5 d7 d19 hall h16 h64 d31 small d223 d607 h48 thick card
      ha F h3 h7 e16 ec h5 h11 h43 hd).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H3_R1
