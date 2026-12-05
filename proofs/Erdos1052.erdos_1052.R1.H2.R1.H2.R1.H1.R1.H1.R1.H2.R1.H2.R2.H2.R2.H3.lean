import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R2

/-! Prime factors and exponent restrictions for the factor-59 branch. -/

-- Step H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R2.H2.R2 (reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R2.H2.R2.lean)
-- Credit: @julianibarz

open Finset

namespace OMA.Factor59

private abbrev PrimeList (q : ℕ) : Prop :=
  q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967

private theorem unitary_factor {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) : p ^ n.factorization p + 1 ∣ 2 * n := by
  have hm := Nat.mem_primeFactors.mpr ⟨hp, hpn, h.2.ne'⟩
  have hd := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hm
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h] at hd
  simpa only [add_comm 1] using hd

private theorem layer {p e d : ℕ} (he : e % (2 * d) = d) :
    p ^ d + 1 ∣ p ^ e + 1 := by
  have hdm := Nat.div_add_mod e (2 * d)
  rw [he] at hdm
  have eq : e = d * (2 * (e / (2 * d)) + 1) := by calc
    e = 2 * d * (e / (2 * d)) + d := hdm.symm
    _ = _ := by ring
  rw [eq, pow_mul]
  simpa using (show Odd (2 * (e / (2 * d)) + 1) from ⟨_, rfl⟩).nat_add_dvd_pow_add_pow
    (p ^ d) 1

private theorem exclude_layer {n p c d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (low : ∀ q, q.Prime → q ∣ n → q < 5057 → PrimeList q)
    (hp : p.Prime) (hpn : p ∣ n) (hc : c.Prime) (hlt : c < 5057)
    (hnot : ¬ PrimeList c) (hd : c ∣ p ^ d + 1) :
    n.factorization p % (2 * d) ≠ d := by
  intro he
  have hprod := (hd.trans (layer he)).trans (unitary_factor h hp hpn)
  have hc2 : c ≠ 2 := fun eq => hnot (Or.inl eq)
  have hcn := (hc.dvd_mul.mp hprod).resolve_left
    (fun hdiv => hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp hdiv))
  exact hnot (low c hc hcn hlt)

private theorem repeated_of_seed {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∣ n) (h5 : 5 ∣ n) (e5 : n.factorization 5 = 1) (h9 : ¬ 9 ∣ n)
    (hq : q.Prime) (q2 : q ≠ 2) (q5 : q ≠ 5) (cm : q % 3 = 2)
    (seed : q ∣ 2 ^ padicValNat 2 n + 1) : q ^ 2 ∣ n := by
  let f := fun p : ℕ => 1 + p ^ n.factorization p
  have prod : (∏ p ∈ n.primeFactors, f p) = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h
  have qprod : q ∣ 2 * n := by
    rw [← Nat.factorization_def n Nat.prime_two] at seed
    exact seed.trans (unitary_factor h Nat.prime_two h2)
  have qn : q ∣ n := (hq.dvd_mul.mp qprod).resolve_left
    (fun d => q2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp d))
  by_contra no
  have hpos := hq.factorization_pos_of_dvd h.2.ne' qn
  have n2 : ¬ 2 ≤ n.factorization q :=
    fun e => no ((hq.pow_dvd_iff_le_factorization h.2.ne').mpr e)
  have eq : n.factorization q = 1 := by omega
  have two : ({q, 5} : Finset ℕ) ⊆ n.primeFactors := Finset.insert_subset
    (Nat.mem_primeFactors.mpr ⟨hq, qn, h.2.ne'⟩)
    (Finset.singleton_subset_iff.mpr (Nat.mem_primeFactors.mpr ⟨by decide, h5, h.2.ne'⟩))
  have pair := Finset.prod_dvd_prod_of_subset _ _ f two
  rw [prod, Finset.prod_insert (by simpa using q5), Finset.prod_singleton] at pair
  have three : 3 ∣ 1 + q := by omega
  have nine : 9 ∣ 2 * n := by
    apply dvd_trans _ pair
    simpa only [f, eq, e5, pow_one] using Nat.mul_dvd_mul three (by decide : 3 ∣ 1+5)
  exact h9 ((by decide : Nat.Coprime 9 2).dvd_of_dvd_mul_left nine)

private theorem seed_layer {a : ℕ} (ha : a % 128 = 64) (h59 : 59 ∣ a) :
    a % (2 * 3776) = 3776 := by
  have h64 : 64 ∣ a := by omega
  have hm : 3776 ∣ a := (by decide : Nat.Coprime 64 59).mul_dvd_of_dvd_of_dvd h64 h59
  obtain ⟨k, hk⟩ := hm
  omega

private def weight (k z : ℕ) : ℚ := ((z : ℚ) + 1) / ((z : ℚ) - 2 - (k : ℚ))

private theorem card_cap {S : Finset ℕ} (ha : 75521 ∈ S) (hb : 438017 ∈ S)
    (hc : 274177 ∈ S ∨ 137089 ∈ S) (hfloor : ∀ z ∈ S, S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, weight S.card z ≤ 2101 / 2097) : S.card ≤ 96 := by
  by_contra! hbig
  have h97 : 97 ≤ S.card := hbig
  have hd {z : ℕ} (hz : z ∈ S) : 0 < (z : ℚ) - 2 - (S.card : ℚ) := by
    have hz' : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast hfloor z hz
    linarith
  have hone {z : ℕ} (hz : z ∈ S) : 1 ≤ weight S.card z := by
    rw [weight, le_div_iff₀ (hd hz), one_mul]
    linarith [show (0 : ℚ) ≤ (S.card : ℚ) by positivity]
  have hmono {z : ℕ} (hz : z ∈ S) : weight 97 z ≤ weight S.card z := by
    have h97' : (97 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast h97
    unfold weight
    apply div_le_div_of_nonneg_left (by positivity) (hd hz)
    push_cast
    linarith
  have hcert {c : ℕ} (hcm : c ∈ S) (hcA : c ≠ 75521) (hcB : c ≠ 438017)
      (cert : 2101 / 2097 < weight 97 c * (weight 97 75521 * weight 97 438017)) :
      False := by
    let T : Finset ℕ := {c, 75521, 438017}
    have hsub : T ⊆ S := insert_subset hcm (insert_subset ha (singleton_subset_iff.mpr hb))
    have hT : 2101 / 2097 < ∏ z ∈ T, weight 97 z := by
      simpa only [T, prod_insert (show c ∉ ({75521, 438017} : Finset ℕ) by simp [hcA, hcB]),
        prod_insert (show 75521 ∉ ({438017} : Finset ℕ) by decide), prod_singleton] using cert
    have hcmp : (∏ z ∈ T, weight 97 z) ≤ ∏ z ∈ T, weight S.card z := by
      apply prod_le_prod
      · intro z hz
        exact div_nonneg (by positivity) (by
          have hp := hd (hsub hz)
          have h97' : (97 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast h97
          push_cast
          linarith)
      · exact fun _ hz => hmono (hsub hz)
    have hfull : (∏ z ∈ T, weight S.card z) ≤ ∏ z ∈ S, weight S.card z :=
      prod_le_prod_of_subset_of_one_le hsub
        (fun _ hz => zero_le_one.trans (hone (hsub hz))) (fun _ hz _ => hone hz)
    exact (not_lt_of_ge (hcmp.trans (hfull.trans hprod))) hT
  rcases hc with hc | hc
  · exact hcert hc (by decide) (by decide) (by norm_num [weight])
  · exact hcert hc (by decide) (by decide) (by norm_num [weight])

end OMA.Factor59

open OMA.Factor59

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R2.H3 := by
  intro n S hn hS hfloor hprod henlarge hlow h2 h5 hlarge ha hc h59
  have small {p : ℕ} (hp : p.Prime) (hne : p ≠ 2) (hlt : p < 25000) : ¬ p ^ 2 ∣ n :=
    fun hdiv => (not_le_of_gt hlt) (hlarge p ((hS p).mpr ⟨hp, hne, hdiv⟩))
  have e5lo := (by decide : Nat.Prime 5).factorization_pos_of_dvd hn.2.ne' h5
  have e5hi : ¬ 2 ≤ n.factorization 5 := fun e =>
    small (by decide : Nat.Prime 5) (by decide) (by decide)
      (((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization hn.2.ne').mpr e)
  have e5 : n.factorization 5 = 1 := by omega
  have h9 : ¬ 9 ∣ n := small (by decide : Nat.Prime 3) (by decide) (by decide)
  have hf : (2 : ℕ) ^ 3776 + 1 ∣ 2 ^ padicValNat 2 n + 1 := layer (seed_layer ha h59)
  have hpA : Nat.Prime 75521 := by norm_num
  have hpB : Nat.Prime 438017 := by norm_num
  have hmA : 75521 ∈ S := (hS _).mpr ⟨hpA, by decide, repeated_of_seed hn h2 h5 e5 h9
    hpA (by decide) (by decide) (by decide) ((by decide +kernel : 75521 ∣ 2 ^ 3776 + 1).trans hf)⟩
  have hmB : 438017 ∈ S := (hS _).mpr ⟨hpB, by decide, repeated_of_seed hn h2 h5 e5 h9
    hpB (by decide) (by decide) (by decide) ((by decide +kernel : 438017 ∣ 2 ^ 3776 + 1).trans hf)⟩
  have hpnA : 75521 ∣ n := (dvd_pow_self _ two_ne_zero).trans ((hS _).mp hmA).2.2
  have hpnB : 438017 ∣ n := (dvd_pow_self _ two_ne_zero).trans ((hS _).mp hmB).2.2
  have heven := (henlarge S (fun _ h => h) (fun z hz => ⟨((hS z).mp hz).1, hfloor z hz⟩) hprod).2
  have evenA : 2 ∣ n.factorization 75521 := even_iff_two_dvd.mp (heven _ hmA (by decide))
  have evenB : 2 ∣ n.factorization 438017 := even_iff_two_dvd.mp (heven _ hmB (by decide))
  have hA2 := exclude_layer (c := 173) (d := 2) hn hlow hpA hpnA
    (by norm_num) (by decide) (by decide) (by decide)
  have hA4 := exclude_layer (c := 1193) (d := 4) hn hlow hpA hpnA
    (by norm_num) (by decide) (by decide) (by decide)
  have hA8 := exclude_layer (c := 17) (d := 8) hn hlow hpA hpnA
    (by norm_num) (by decide) (by decide) (by decide)
  have hA16 := exclude_layer (c := 97) (d := 16) hn hlow hpA hpnA
    (by norm_num) (by decide) (by decide) (by decide)
  have hB2 := exclude_layer (c := 13) (d := 2) hn hlow hpB hpnB
    (by norm_num) (by decide) (by decide) (by decide)
  have hB4 := exclude_layer (c := 41) (d := 4) hn hlow hpB hpnB
    (by norm_num) (by decide) (by decide) (by decide)
  have hB8 := exclude_layer (c := 17) (d := 8) hn hlow hpB hpnB
    (by norm_num) (by decide) (by decide) (by decide)
  exact ⟨hmA, hmB, card_cap hmA hmB hc (fun z hz => (hfloor z hz).2) hprod,
    by clear * - evenA hA2 hA4 hA8 hA16; omega,
    by clear * - evenB hB2 hB4 hB8; omega⟩

