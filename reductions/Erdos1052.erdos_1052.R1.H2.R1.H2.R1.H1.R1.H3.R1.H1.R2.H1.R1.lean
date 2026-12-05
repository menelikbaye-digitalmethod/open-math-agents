import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2

/-! Reduction of the odd-exponent branch at 3967. Credit: @ogawa-tdu.
When 3967 repeats, the weight cap bounds the number and sizes of other repeated odd primes.
The two-weight comparison and the factor-forcing and residue lemmas follow parent PR #40802.
The neighboring branch already obtains the bound 7756. Cardinalities three and four give sharper bounds.
The additional exponent restrictions use a second forced prime dividing the successor of the first. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 991 ∣ n → ¬ 1213 ∣ n → ¬ 1783 ∣ n →
    3967 ∣ n →
    Odd (n.factorization 3967) →
    ¬ 31 ∣ n.factorization 3967 →
    (∀ d ∈ ({5,11,13,23,29,41,53} : Finset ℕ), ¬ d ∣ n.factorization 3967) →
    (∀ q ∈ n.primeFactors, q ≠ 3967 → ¬ 31 ∣ 1 + q ^ n.factorization q) →
    n.factorization 3967 = 1 →
    padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 991 ∣ n → ¬ 1213 ∣ n → ¬ 1783 ∣ n →
    3967 ∣ n →
    Odd (n.factorization 3967) →
    ¬ 31 ∣ n.factorization 3967 →
    (∀ d ∈ ({5,11,13,23,29,41,53} : Finset ℕ), ¬ d ∣ n.factorization 3967) →
    (∀ q ∈ n.primeFactors, q ≠ 3967 → ¬ 31 ∣ 1 + q ^ n.factorization q) →
    3 ≤ n.factorization 3967 → 3967 ∈ S →
    2 ≤ S.card → S.card ≤ 4 →
    (∀ z ∈ S, z ≠ 3967 → 7756 ≤ z ∧
      (3 ≤ S.card → 15292 ≤ z) ∧ (4 ≤ S.card → 50003 ≤ z)) →
    (∀ d ∈ ({17,47,137,173,193,233,281,443,491} : Finset ℕ), ¬ d ∣ n.factorization 3967) →
    padicValNat 2 n ≤ A

open Finset

private theorem pair_weight_bound (S : Finset ℕ) {x y m : ℕ}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (hm : m ≤ S.card)
    (hsize : ∀ z ∈ S, S.card + 3 ≤ z)
    (hcap : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    (((x : ℚ) + 1) / ((x : ℚ) - 2 - (m : ℚ))) * (((y : ℚ) + 1) / ((y : ℚ) - 2 - (m : ℚ))) ≤ 2101 / 2097 := by
  have pos (z : ℕ) (hz : z ∈ S) : 0 < (z : ℚ) - 2 - S.card := by
    have h : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hsize z hz
    linarith
  have lower (z : ℕ) (hz : z ∈ S) : 1 ≤ (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
    rw [le_div_iff₀ (pos z hz)]
    have hc : 0 ≤ (S.card : ℚ) := by positivity
    linarith
  have grow (z : ℕ) (hz : z ∈ S) : (((z : ℚ) + 1) / ((z : ℚ) - 2 - (m : ℚ))) ≤ (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
    apply div_le_div_of_nonneg_left (by positivity) (pos z hz)
    have hh : (m : ℚ) ≤ S.card := by exact_mod_cast hm
    linarith
  have nonneg (z : ℕ) (hz : z ∈ S) : 0 ≤ (((z : ℚ) + 1) / ((z : ℚ) - 2 - (m : ℚ))) := by
    have hh : (m : ℚ) ≤ S.card := by exact_mod_cast hm
    exact div_nonneg (by positivity) (by linarith [pos z hz])
  have hsub : ({x,y} : Finset ℕ) ⊆ S := by simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hx hy
  have hb := Finset.prod_le_prod_of_subset_of_one_le hsub
    (fun z hz => zero_le_one.trans (lower z (hsub hz))) (fun z hz _ => lower z hz)
  rw [Finset.prod_insert (by simpa using hxy), Finset.prod_singleton] at hb
  exact (mul_le_mul (grow x hx) (grow y hy) (nonneg y hy)
    (zero_le_one.trans (lower x hx))).trans (hb.trans hcap)

private theorem restrictions {S : Finset ℕ}
    (hx : 3967 ∈ S) (hseed : ∃ z ∈ S, z % 3 = 2)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hcap : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    2 ≤ S.card ∧ S.card ≤ 4 ∧ ∀ z ∈ S, z ≠ 3967 →
      7756 ≤ z ∧ (3 ≤ S.card → 15292 ≤ z) ∧ (4 ≤ S.card → 50003 ≤ z) := by
  obtain ⟨s, hs, hmod⟩ := hseed
  have hne : 3967 ≠ s := by
    intro heq
    rw [← heq] at hmod
    norm_num at hmod
  have hsub : ({3967, s} : Finset ℕ) ⊆ S := by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hx hs
  have hmin : 2 ≤ S.card := by simpa [hne] using Finset.card_le_card hsub
  have size (z : ℕ) (hz : z ∈ S) := (hadm z hz).2
  have den (z : ℕ) (hz : z ∈ S) : 0 < (z : ℚ) - 2 - (S.card : ℚ) := by
    have h : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast size z hz
    linarith
  have lower (z : ℕ) (hz : z ∈ S) :
      1 ≤ (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
    rw [le_div_iff₀ (den z hz)]
    have h : 0 ≤ (S.card : ℚ) := by positivity
    linarith
  refine ⟨hmin, ?_, ?_⟩
  · have sub : ({3967} : Finset ℕ) ⊆ S := Finset.singleton_subset_iff.mpr hx
    have hb := Finset.prod_le_prod_of_subset_of_one_le sub
      (fun z hz => zero_le_one.trans (lower z (sub hz))) (fun z hz _ => lower z hz)
    rw [Finset.prod_singleton] at hb
    have hu := (div_le_iff₀ (den 3967 hx)).mp (hb.trans hcap)
    by_contra! h
    have h5n : 5 ≤ S.card := by omega
    have h5 : (5 : ℚ) ≤ S.card := by exact_mod_cast h5n
    linarith
  · intro z hz hne'
    have hz128 := (hadm z hz).1
    have hh : (128 : ℚ) ≤ z := by exact_mod_cast hz128
    refine ⟨?_, ?_, ?_⟩
    · have h := pair_weight_bound S hx hz (Ne.symm hne') hmin size hcap
      have hp : 0 < (z : ℚ) - 2 - ((2 : ℕ) : ℚ) := by norm_num; linarith
      rw [← mul_div_assoc, div_le_iff₀ hp] at h
      by_contra! hsmall
      have hn : z ≤ 7755 := by omega
      have hr : (z : ℚ) ≤ 7755 := by exact_mod_cast hn
      norm_num at h
      linarith
    · intro hm
      have h := pair_weight_bound S hx hz (Ne.symm hne') (show 3 ≤ S.card from hm) size hcap
      have hp : 0 < (z : ℚ) - 2 - ((3 : ℕ) : ℚ) := by norm_num; linarith
      rw [← mul_div_assoc, div_le_iff₀ hp] at h
      by_contra! hsmall
      have hn : z ≤ 15291 := by omega
      have hr : (z : ℚ) ≤ 15291 := by exact_mod_cast hn
      norm_num at h
      linarith
    · intro hm
      have h := pair_weight_bound S hx hz (Ne.symm hne') (show 4 ≤ S.card from hm) size hcap
      have hp : 0 < (z : ℚ) - 2 - ((4 : ℕ) : ℚ) := by norm_num; linarith
      rw [← mul_div_assoc, div_le_iff₀ hp] at h
      by_contra! hsmall
      have hn : z ≤ 50002 := by omega
      have hr : (z : ℚ) ≤ 50002 := by exact_mod_cast hn
      norm_num at h
      linarith

private theorem forced_factor {n p r : ℕ} (hn : n ≠ 0)
    (hprod : ∏ z ∈ n.primeFactors, (1 + z ^ n.factorization z) = 2 * n)
    (hp : p.Prime) (hpn : p ∣ n) (hr : r.Prime) (hr2 : r ≠ 2)
    (hdiv : r ∣ 1 + p ^ n.factorization p) : r ∣ n := by
  have hmem := Nat.mem_primeFactors.mpr ⟨hp,hpn,hn⟩
  have h := Finset.dvd_prod_of_mem (fun z => 1 + z ^ n.factorization z) hmem
  rw [hprod] at h
  exact (hr.dvd_mul.mp (hdiv.trans h)).resolve_left
    (fun hd => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd))

private theorem power_residue {p e k r : ℕ} [NeZero p] (he : e % k = r)
    (hk : (3967 : ZMod p) ^ k = 1) (hr : 1 + (3967 : ZMod p) ^ r = 0) :
    p ∣ 1 + 3967 ^ e := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  have h : e = r + k * (e / k) := by rw [←he, Nat.mod_add_div]
  rw [h, pow_add, pow_mul, hk, one_pow, mul_one]
  exact hr


set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem second_prime_exclusions {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hd : 3967 ∣ n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (hgap : ∀ z ∈ S, z ≠ 3967 → 7756 ≤ z)
    (ho : Odd (n.factorization 3967)) :
    (∀ d ∈ ({17,47,137,173,193,233,281,443,491} : Finset ℕ), ¬ d ∣ n.factorization 3967) := by
  have prod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h
  have odd := Nat.odd_iff.mp ho
  have exclude {d r t : ℕ} [NeZero r]
      (hr : r.Prime) (hr2 : r ≠ 2) (hr3967 : r ≠ 3967) (hrbound : r < 7756)
      (ht : t.Prime) (ht2 : t ≠ 2) (htbound : t < 152) (htdvd : t ∣ 1 + r)
      (hforbid : ¬ (t = 2 ∨ t = 3 ∨ t = 5 ∨ t = 7 ∨ t = 19 ∨ t = 31))
      (hrem : n.factorization 3967 % (2 * d) = d)
      (hk : (3967 : ZMod r) ^ (2 * d) = 1) (hx : 1 + (3967 : ZMod r) ^ d = 0) : False := by
    have hrn := forced_factor h.2.ne' prod (by norm_num : Nat.Prime 3967) hd hr hr2
      (power_residue hrem hk hx)
    have hpos := hr.factorization_pos_of_dvd h.2.ne' hrn
    have he : n.factorization r = 1 := by
      by_contra hne
      have hrep : r ^ 2 ∣ n := (hr.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)
      exact (Nat.not_le_of_lt hrbound) (hgap r ((hS r).mpr ⟨hr, hr2, hrep⟩) hr3967)
    have htn := forced_factor h.2.ne' prod hr hrn ht ht2 (by simpa [he] using htdvd)
    exact hforbid (hsmall t ht htn htbound)
  intro d hdmem hdiv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdmem
  rcases hdmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exclude (d := 17) (r := 307) (t := 11) (by norm_num) (by decide) (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by omega) (by decide) (by decide)
  · exact exclude (d := 47) (r := 2069) (t := 23) (by norm_num) (by decide) (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by omega) (by decide) (by decide)
  · exact exclude (d := 137) (r := 823) (t := 103) (by norm_num) (by decide) (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by omega) (by decide) (by decide)
  · exact exclude (d := 173) (r := 347) (t := 29) (by norm_num) (by decide) (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by omega) (by decide) (by decide)
  · exact exclude (d := 193) (r := 773) (t := 43) (by norm_num) (by decide) (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by omega) (by decide) (by decide)
  · exact exclude (d := 233) (r := 467) (t := 13) (by norm_num) (by decide) (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by omega) (by decide) (by decide)
  · exact exclude (d := 281) (r := 563) (t := 47) (by norm_num) (by decide) (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by omega) (by decide) (by decide)
  · exact exclude (d := 443) (r := 887) (t := 37) (by norm_num) (by decide) (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by omega) (by decide) (by decide)
  · exact exclude (d := 491) (r := 983) (t := 41) (by norm_num) (by decide) (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by omega) (by decide) (by decide)

private theorem three_le_of_odd_ne_one {e : ℕ} (ho : Odd e) (hne : e ≠ 1) : 3 ≤ e := by
  obtain ⟨k, hk⟩ := ho
  omega

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hns S hS hadm hcap h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h607 h223
    h433 h991 h1213 h1783 h3967 ho h31e hexc hunique
  by_cases he : n.factorization 3967 = 1
  · exact (hA n hn hns S hS hadm hcap h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
      h607 h223 h433 h991 h1213 h1783 h3967 ho h31e hexc hunique he).trans (le_max_left _ _)
  · have h3e := three_le_of_odd_ne_one ho he
    have hp : Nat.Prime 3967 := by norm_num
    have hx : 3967 ∈ S := (hS _).mpr
      ⟨hp, by decide, (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr ((by decide : 2 ≤ 3).trans h3e)⟩
    obtain ⟨z, hz, _, hmod⟩ := (hN S (by intro q hq; exact hq)
      (fun q hq => ⟨((hS q).mp hq).1, hadm q hq⟩) hcap).1
    obtain ⟨hl, hu, hgap⟩ := restrictions hx ⟨z, hz, hmod⟩ hadm hcap
    have hnew := second_prime_exclusions hn h3967 hS hsmall (fun z hz hne => (hgap z hz hne).1) ho
    exact (hB n hn hns S hS hadm hcap h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
      h607 h223 h433 h991 h1213 h1783 h3967 ho h31e hexc hunique h3e hx hl hu hgap hnew).trans
        (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1
