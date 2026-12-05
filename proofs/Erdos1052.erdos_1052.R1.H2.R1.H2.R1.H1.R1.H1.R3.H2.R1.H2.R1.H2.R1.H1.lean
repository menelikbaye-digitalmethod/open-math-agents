import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R1_H2_R1_H2_R1

-- Credit: @ruben-deev
-- The unitary factor and layer lemmas are from @MBMMurad in #78986, adapted from @cole-dexter.
-- The Lucas primality certificate below is from @adammcarter.
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R1_H2_R1_H2_R1
open scoped BigOperators
namespace RubenCase
private theorem large_prime : Nat.Prime 67280421310721 := by
  refine lucas_primality 67280421310721 (3 : ZMod 67280421310721) ?_ (fun q hq hd => ?_)
  · rw [show 67280421310721 - 1 = 67280421310720 from by norm_num]
    reduce_mod_char
  · have e : 67280421310721 - 1 = [2 ^ 8, 5 ^ 1, 47 ^ 1, 373 ^ 1, 2998279 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 2 = 33640210655360 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 33640210655360 = ((67280421310720 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      decide
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 5 = 13456084262144 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 13456084262144 = ((8348471219631 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      decide
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 47 = 1431498325760 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 1431498325760 = ((29801263682154 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      decide
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 373 = 180376464640 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 180376464640 = ((65541179653181 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      decide
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 2998279 = 22439680 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 22439680 = ((61150258807256 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      decide

private theorem remove_two {p n : ℕ} (hp : p.Prime) (hne : p ≠ 2)
    (h : p ∣ 2 * n) : p ∣ n := by
  exact ((Nat.coprime_primes hp Nat.prime_two).mpr hne).dvd_of_dvd_mul_left h

private theorem exponent_one {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hd : p ∣ n) (hs : ¬ p ^ 2 ∣ n) : n.factorization p = 1 := by
  have ha := hp.factorization_pos_of_dvd hn hd
  have hb := mt (hp.pow_dvd_iff_le_factorization hn).mpr hs
  omega

private theorem repeated {n p c : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hd : p ∣ n) (hc : c.Prime) (ho : c ≠ 2)
    (hdiv : c ∣ p + 1) (hcnot : ¬ c ∣ n) : p ^ 2 ∣ n := by
  by_contra h
  have hf := ufac hu hp hd
  rw [exponent_one hu.2.ne' hp hd h, pow_one] at hf
  exact hcnot (remove_two hc ho (hdiv.trans hf))

private theorem product_contradiction (S : Finset ℕ) (hk : 6 ≤ S.card)
    (hsize : ∀ z ∈ S, S.card + 3 ≤ z)
    (hm : ({5197, 85121, 137089, 168449} : Finset ℕ) ⊆ S)
    (hcap : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    False := by
  let T : Finset ℕ := {5197, 85121, 137089, 168449}
  let w (k z : ℕ) : ℚ := (z + 1 : ℚ) / ((z : ℚ) - 2 - (k : ℚ))
  have hzpos (z : ℕ) (hz : z ∈ S) : 0 < (z : ℚ) - 2 - (S.card : ℚ) := by
    have h : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast hsize z hz
    linarith
  have hone (z : ℕ) (hz : z ∈ S) : 1 ≤ w S.card z := by
    apply (le_div_iff₀ (hzpos z hz)).mpr
    have hn : (0 : ℚ) ≤ S.card := by positivity
    linarith
  have ht : ∏ z ∈ T, w 6 z ≤ ∏ z ∈ T, w S.card z := by
    apply Finset.prod_le_prod
    · intro z hz
      have h := hzpos z (hm hz)
      have hc : (6 : ℚ) ≤ S.card := by exact_mod_cast hk
      dsimp [w]
      exact div_nonneg (by positivity) (by linarith)
    · intro z hz
      have hc : (6 : ℚ) ≤ S.card := by exact_mod_cast hk
      apply div_le_div_of_nonneg_left (by positivity) (hzpos z (hm hz))
      exact sub_le_sub_left (show ((6 : ℕ) : ℚ) ≤ (S.card : ℚ) by exact_mod_cast hk) _
  have hs : ∏ z ∈ T, w S.card z ≤ ∏ z ∈ S, w S.card z :=
    Finset.prod_le_prod_of_subset_of_one_le hm (fun z hz => (hone z (hm hz)).trans' zero_le_one)
      (fun z hz _ => hone z hz)
  have hc : (2101 / 2097 : ℚ) < ∏ z ∈ T, w 6 z := by
    norm_num [T, w, Finset.prod_insert]
  exact (not_lt_of_ge hcap) (hc.trans_le (ht.trans hs))

end RubenCase

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
open RubenCase in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R1_H2_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hu _ S hS hsize hcap h3 h5 h7 h19 _ h31 low h223 ha h137 _ h85 _ h168 _ _ he
  exfalso
  have forbidden (r : ℕ) (hr : r.Prime) (hlt : r < 152)
      (hne : r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 5 ∧ r ≠ 7 ∧ r ≠ 19 ∧ r ≠ 31) : ¬r ∣ n := by
    intro h
    obtain ⟨a,b,c,d,e,f⟩ := hne
    rcases low r hr h hlt with h | h | h | h | h | h
    · exact a h
    · exact b h
    · exact c h
    · exact d h
    · exact e h
    · exact f h
  have h85data := (hS 85121).mp h85
  have h85d : 85121 ∣ n := (dvd_pow_self 85121 (by decide : 2 ≠ 0)).trans h85data.2.2
  have hsmall : 85121 ^ 2 + 1 ∣ 2*n :=
    (layer (z := 85121) (d := 2) he).trans (ufac hu h85data.1 h85d)
  have h5197 : 5197 ∣ n := remove_two (by norm_num1) (by decide)
    ((show 5197 ∣ 85121^2+1 by decide).trans hsmall)
  have h697 : 697093 ∣ n := remove_two (by norm_num1) (by decide)
    ((show 697093 ∣ 85121^2+1 by decide).trans hsmall)
  have h5197s : 5197 ∈ S := (hS _).mpr ⟨by norm_num1, by decide,
    repeated (c := 23) hu (by norm_num1) h5197 (by norm_num1) (by decide) (by decide)
      (forbidden _ (by norm_num1) (by decide) (by decide))⟩
  have h2exp : n.factorization 2 % 128 = 64 := by
    rw [Nat.factorization_def n Nat.prime_two]
    exact ha
  have h2d : 2 ∣ n := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_dvd h] at h2exp
    norm_num at h2exp
  have hfdiv : 2^64+1 ∣ 2*n :=
    (layer (z := 2) (d := 64) h2exp).trans (ufac hu Nat.prime_two h2d)
  have hbig : 67280421310721 ∣ n := remove_two large_prime (by decide)
    ((show 67280421310721 ∣ 2^64+1 by decide).trans hfdiv)
  have hbigs : 67280421310721 ∈ S := (hS _).mpr ⟨large_prime, by decide,
    repeated (c := 109) hu large_prime hbig (by norm_num1) (by decide) (by decide)
      (forbidden _ (by norm_num1) (by decide) (by decide))⟩
  have halt : 697093 ∈ S ∨ 348547 ∈ S := by
    by_cases hsq : 697093^2 ∣ n
    · exact Or.inl ((hS _).mpr ⟨by norm_num1, by decide, hsq⟩)
    · have h := ufac hu (by norm_num1 : Nat.Prime 697093) h697
      rw [exponent_one hu.2.ne' (by norm_num1) h697 hsq, pow_one] at h
      have hd : 348547 ∣ n := remove_two (by norm_num1) (by decide)
        ((show 348547 ∣ 697093+1 by decide).trans h)
      exact Or.inr ((hS _).mpr ⟨by norm_num1, by decide,
        repeated (c := 79) hu (by norm_num1) hd (by norm_num1) (by decide) (by decide)
          (forbidden _ (by norm_num1) (by decide) (by decide))⟩)
  have hfour : ({5197, 85121, 137089, 168449} : Finset ℕ) ⊆ S := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨h5197s,h85,h137,h168⟩
  have hsix : 6 ≤ S.card := by
    rcases halt with ha | ha
    · have hsub : ({697093,67280421310721,5197,85121,137089,168449} : Finset ℕ) ⊆ S := by
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨ha,hbigs,h5197s,h85,h137,h168⟩
      exact le_trans (by decide) (Finset.card_le_card hsub)
    · have hsub : ({348547,67280421310721,5197,85121,137089,168449} : Finset ℕ) ⊆ S := by
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨ha,hbigs,h5197s,h85,h137,h168⟩
      exact le_trans (by decide) (Finset.card_le_card hsub)
  exact product_contradiction S hsix (fun z hz => (hsize z hz).2) hfour hcap
