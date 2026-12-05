import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2_H3_R1

/-!
Decompose the fixed-component-count composite odd-cofactor step by the 2-adic valuation
`s = (padicValNat 2 n).factorization 2 ≥ 2`:
- `two_pow_succ_dvd_pred`: from `a = 2 ^ s * ordCompl[2] a` and `z ∣ 2 ^ a + 1`, the element
  `(2 : ZMod z) ^ (ordCompl[2] a)` has order `2 ^ (s + 1)`, forcing `2 ^ (s + 1) ∣ z - 1`.
- `z_ge_257_of_sixteen_dvd_pred`: whenever `16 ∣ z - 1` (`s ≥ 3`), `z % 24 = 17` and `137 ≤ z`
  rule out `161 = 7 * 23` and `209 = 11 * 19`, forcing `257 ≤ z`.
- Split `s ≥ 2` into `H1` (`a % 8 = 4`, `n.factorization 17 = 1`), `H2` (`a % 16 = 8`, `257 ∣ n`,
  `z % 48 = 17`, `257 ≤ z`), `H3` (`a % 32 = 16`, `65537 ∣ n`, `z % 96 = 65`, `257 ≤ z`), and
  `H4` (`32 ∣ a`, `z % 192 = 65`, `257 ≤ z`).
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H2.R2.H3.R1.H2.R1
-- Credit: @konradber11-png

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2_H3_R1_H2_R1

private lemma pow_two_order_dvd_pred {z r : ℕ} (hz : z.Prime) (hz2 : z ≠ 2)
    {x : ZMod z} (hx : x ^ (2 ^ r) = -1) :
    2 ^ (r + 1) ∣ z - 1 := by
  let _ : Fact z.Prime := ⟨hz⟩
  have hneg1 : (-1 : ZMod z) ≠ 1 := by
    intro h
    have h2zero : (2 : ZMod z) = 0 := by linear_combination -h
    have hzdvd : z ∣ 2 := (ZMod.natCast_eq_zero_iff 2 z).mp (by simpa using h2zero)
    exact hz2 (((Nat.dvd_prime Nat.prime_two).mp hzdvd).resolve_left hz.ne_one)
  have hxpow : x ^ (2 ^ (r + 1)) = 1 := by
    rw [pow_succ, pow_mul, hx]
    norm_num
  have hord_dvd : orderOf x ∣ 2 ^ (r + 1) := orderOf_dvd_of_pow_eq_one hxpow
  obtain ⟨j, _, hj_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd
  have hj_eq_top : j = r + 1 := by
    by_contra hne
    have hj_le_r : j ≤ r := by omega
    have hdvd_r : orderOf x ∣ 2 ^ r := by
      rw [hj_eq]
      exact Nat.pow_dvd_pow 2 hj_le_r
    have hx1 : x ^ (2 ^ r) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd_r
    exact hneg1 (hx.symm.trans hx1)
  have hord_eq : orderOf x = 2 ^ (r + 1) := by rw [hj_eq, hj_eq_top]
  have hx_ne : x ≠ 0 := by
    intro h0
    rw [h0, zero_pow (pow_ne_zero r two_ne_zero)] at hx
    have h1 : (1 : ZMod z) = 0 := by linear_combination hx
    exact one_ne_zero h1
  let u : (ZMod z)ˣ := Units.mk0 x hx_ne
  have hu_pow : u ^ (z - 1) = 1 := by
    ext
    change x ^ (z - 1) = 1
    exact ZMod.pow_card_sub_one_eq_one hx_ne
  have hu_ord_dvd : orderOf u ∣ z - 1 := orderOf_dvd_of_pow_eq_one hu_pow
  have hu_ord_eq : orderOf u = orderOf x := by
    simpa [u] using (orderOf_units (y := u)).symm
  rw [hu_ord_eq, hord_eq] at hu_ord_dvd
  exact hu_ord_dvd

private lemma two_pow_succ_dvd_pred {z a : ℕ} (hz : z.Prime) (hz2 : z ≠ 2)
    (hdvd : z ∣ 2 ^ a + 1) :
    2 ^ (a.factorization 2 + 1) ∣ z - 1 := by
  let _ : Fact z.Prime := ⟨hz⟩
  have hcast : (2 : ZMod z) ^ a = -1 := by
    have h0 : ((2 ^ a + 1 : ℕ) : ZMod z) = 0 := (ZMod.natCast_eq_zero_iff _ z).mpr hdvd
    push_cast at h0
    linear_combination h0
  have ha_eq : 2 ^ a.factorization 2 * ordCompl[2] a = a :=
    Nat.ordProj_mul_ordCompl_eq_self a 2
  have hx : ((2 : ZMod z) ^ ordCompl[2] a) ^ (2 ^ a.factorization 2) = -1 := by
    rw [← pow_mul, mul_comm, ha_eq]
    exact hcast
  exact pow_two_order_dvd_pred hz hz2 hx

private lemma dvd_of_dvd_odd_part {d n : ℕ} (hd : d ∣ n / 2 ^ padicValNat 2 n) : d ∣ n := by
  have h2 : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
  obtain ⟨c, hc⟩ := hd
  refine ⟨2 ^ padicValNat 2 n * c, ?_⟩
  calc n = 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) := (Nat.mul_div_cancel' h2).symm
    _ = 2 ^ padicValNat 2 n * (d * c) := by rw [hc]
    _ = d * (2 ^ padicValNat 2 n * c) := by ring

private lemma z_ge_257_of_sixteen_dvd_pred {z : ℕ} (hz : z.Prime) (hz137 : 137 ≤ z)
    (hz24 : z % 24 = 17) (h16 : 16 ∣ z - 1) : 257 ≤ z := by
  obtain ⟨k, hk⟩ := h16
  have hz48 : z % 48 = 17 := by omega
  by_contra hlt
  have hcases : z = 161 ∨ z = 209 := by omega
  rcases hcases with rfl | rfl <;> norm_num at hz

def H1 : Prop :=
  ∀ K : ℕ, ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ≤ padicValNat 2 n → padicValNat 2 n % 8 = 4 →
    3 ≤ ordCompl[2] (padicValNat 2 n) → Odd (ordCompl[2] (padicValNat 2 n)) →
    n.factorization 3 = 1 → n.factorization 17 = 1 →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∃ z ∈ S, z.Prime ∧ 137 ≤ z ∧ z % 24 = 17 ∧
      z ∣ 2 ^ padicValNat 2 n + 1 ∧ Even (n.factorization z) ∧
      (1 + z ^ n.factorization z).factorization 2 = 1) →
    S.card ≤ K → padicValNat 2 n ≤ A₂

def H2 : Prop :=
  ∀ K : ℕ, ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ≤ padicValNat 2 n → padicValNat 2 n % 16 = 8 →
    3 ≤ ordCompl[2] (padicValNat 2 n) → Odd (ordCompl[2] (padicValNat 2 n)) →
    n.factorization 3 = 1 → 257 ∣ n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∃ z ∈ S, z.Prime ∧ 257 ≤ z ∧ z % 48 = 17 ∧
      z ∣ 2 ^ padicValNat 2 n + 1 ∧ Even (n.factorization z) ∧
      (1 + z ^ n.factorization z).factorization 2 = 1) →
    S.card ≤ K → padicValNat 2 n ≤ A₂

def H3 : Prop :=
  ∀ K : ℕ, ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ≤ padicValNat 2 n → padicValNat 2 n % 32 = 16 →
    3 ≤ ordCompl[2] (padicValNat 2 n) → Odd (ordCompl[2] (padicValNat 2 n)) →
    n.factorization 3 = 1 → 65537 ∣ n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∃ z ∈ S, z.Prime ∧ 257 ≤ z ∧ z % 96 = 65 ∧
      z ∣ 2 ^ padicValNat 2 n + 1 ∧ Even (n.factorization z) ∧
      (1 + z ^ n.factorization z).factorization 2 = 1) →
    S.card ≤ K → padicValNat 2 n ≤ A₂

def H4 : Prop :=
  ∀ K : ℕ, ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    32 ∣ padicValNat 2 n →
    3 ≤ ordCompl[2] (padicValNat 2 n) → Odd (ordCompl[2] (padicValNat 2 n)) →
    n.factorization 3 = 1 →
    2 ^ (2 ^ (padicValNat 2 n).factorization 2) + 1 ∣ 2 ^ padicValNat 2 n + 1 →
    2 ^ (2 ^ (padicValNat 2 n).factorization 2) + 1 ∣ n / 2 ^ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∃ z ∈ S, z.Prime ∧ 257 ≤ z ∧ z % 192 = 65 ∧
      z ∣ 2 ^ padicValNat 2 n + 1 ∧ Even (n.factorization z) ∧
      (1 + z ^ n.factorization z).factorization 2 = 1) →
    S.card ≤ K → padicValNat 2 n ≤ A₂

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2_H3_R1.H2 := by
  intro h1 h2 h3 h4 K
  obtain ⟨A₁, hA₁⟩ := h1 K
  obtain ⟨A₂, hA₂⟩ := h2 K
  obtain ⟨A₃, hA₃⟩ := h3 K
  obtain ⟨A₄, hA₄⟩ := h4 K
  refine ⟨max A₁ (max A₂ (max A₃ A₄)), ?_⟩
  intro n hn hnsq S hS hlarge hprod ha4 h4a hord hodd h3 hferm hoddpart hsum hz hcard
  let a := padicValNat 2 n
  have ha_def : a = padicValNat 2 n := rfl
  have ha_ne : a ≠ 0 := by omega
  have h2sq : 2 ^ 2 ∣ a := by
    obtain ⟨c, hc⟩ := h4a
    exact ⟨c, by rw [ha_def, hc]; norm_num⟩
  have hs2 : 2 ≤ a.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization ha_ne).mp h2sq
  have ha_eq : 2 ^ a.factorization 2 * ordCompl[2] a = a :=
    Nat.ordProj_mul_ordCompl_eq_self a 2
  obtain ⟨z, hzS, hzpr, hz137, hz24, hzdvd, hzev, hzv2⟩ := hz
  have hzne2 : z ≠ 2 := by omega
  have hdivz : 2 ^ (a.factorization 2 + 1) ∣ z - 1 :=
    two_pow_succ_dvd_pred hzpr hzne2 hzdvd
  have hs_cases :
      a.factorization 2 = 2 ∨ a.factorization 2 = 3 ∨
      a.factorization 2 = 4 ∨ 5 ≤ a.factorization 2 := by
    omega
  rcases hs_cases with hs | hs | hs | hs5
  · obtain ⟨m, hm⟩ := id hodd
    change ordCompl[2] a = 2 * m + 1 at hm
    have ha_val : 4 * (2 * m + 1) = a := by
      have htmp := ha_eq
      rw [hm, hs] at htmp
      simpa using htmp
    have ha8 : a % 8 = 4 := by omega
    have hodd17 : 17 ∣ n / 2 ^ a := by
      have htmp := hoddpart
      change 2 ^ (2 ^ a.factorization 2) + 1 ∣ n / 2 ^ a at htmp
      rw [hs] at htmp
      simpa using htmp
    have h17n : 17 ∣ n := dvd_of_dvd_odd_part hodd17
    have hp17 : Nat.Prime 17 := by norm_num
    have hfac17 : n.factorization 17 = 1 := by
      have hpos : 1 ≤ n.factorization 17 := hp17.factorization_pos_of_dvd hn.2.ne' h17n
      have hnot2 : ¬ 2 ≤ n.factorization 17 := by
        intro h2
        have hsq : 17 ^ 2 ∣ n := (hp17.pow_dvd_iff_le_factorization hn.2.ne').mpr h2
        have hmem : 17 ∈ S := (hS 17).mpr ⟨hp17, by decide, hsq⟩
        have := (hlarge 17 hmem).1
        omega
      omega
    exact (hA₁ n hn hnsq S hS hlarge hprod ha4 ha8 hord hodd h3 hfac17 hsum
      ⟨z, hzS, hzpr, hz137, hz24, hzdvd, hzev, hzv2⟩ hcard).trans (le_max_left _ _)
  · obtain ⟨m, hm⟩ := id hodd
    change ordCompl[2] a = 2 * m + 1 at hm
    have ha_val : 8 * (2 * m + 1) = a := by
      have htmp := ha_eq
      rw [hm, hs] at htmp
      simpa using htmp
    have ha16 : a % 16 = 8 := by omega
    have hodd257 : 257 ∣ n / 2 ^ a := by
      have htmp := hoddpart
      change 2 ^ (2 ^ a.factorization 2) + 1 ∣ n / 2 ^ a at htmp
      rw [hs] at htmp
      simpa using htmp
    have h257n : 257 ∣ n := dvd_of_dvd_odd_part hodd257
    have h16z : 16 ∣ z - 1 := by
      have htmp := hdivz
      rw [hs] at htmp
      simpa using htmp
    have hz48 : z % 48 = 17 := by
      obtain ⟨k, hk⟩ := h16z
      omega
    have hz257 : 257 ≤ z := z_ge_257_of_sixteen_dvd_pred hzpr hz137 hz24 h16z
    exact (hA₂ n hn hnsq S hS hlarge hprod ha4 ha16 hord hodd h3 h257n hsum
      ⟨z, hzS, hzpr, hz257, hz48, hzdvd, hzev, hzv2⟩ hcard).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · obtain ⟨m, hm⟩ := id hodd
    change ordCompl[2] a = 2 * m + 1 at hm
    have ha_val : 16 * (2 * m + 1) = a := by
      have htmp := ha_eq
      rw [hm, hs] at htmp
      simpa using htmp
    have ha32 : a % 32 = 16 := by omega
    have hodd65537 : 65537 ∣ n / 2 ^ a := by
      have htmp := hoddpart
      change 2 ^ (2 ^ a.factorization 2) + 1 ∣ n / 2 ^ a at htmp
      rw [hs] at htmp
      simpa using htmp
    have h65537n : 65537 ∣ n := dvd_of_dvd_odd_part hodd65537
    have h32z : 32 ∣ z - 1 := by
      have htmp := hdivz
      rw [hs] at htmp
      simpa using htmp
    have h16z : 16 ∣ z - 1 := (show 16 ∣ 32 by decide).trans h32z
    have hz96 : z % 96 = 65 := by
      obtain ⟨k, hk⟩ := h32z
      omega
    have hz257 : 257 ≤ z := z_ge_257_of_sixteen_dvd_pred hzpr hz137 hz24 h16z
    exact (hA₃ n hn hnsq S hS hlarge hprod ha4 ha32 hord hodd h3 h65537n hsum
      ⟨z, hzS, hzpr, hz257, hz96, hzdvd, hzev, hzv2⟩ hcard).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · have h32pow : 32 ∣ 2 ^ a.factorization 2 := by
      change 2 ^ 5 ∣ 2 ^ a.factorization 2
      exact Nat.pow_dvd_pow 2 hs5
    have hpow_a : 2 ^ a.factorization 2 ∣ a := ⟨ordCompl[2] a, ha_eq.symm⟩
    have h32a : 32 ∣ a := h32pow.trans hpow_a
    have h64pow : 64 ∣ 2 ^ (a.factorization 2 + 1) := by
      change 2 ^ 6 ∣ 2 ^ (a.factorization 2 + 1)
      exact Nat.pow_dvd_pow 2 (by omega)
    have h64z : 64 ∣ z - 1 := h64pow.trans hdivz
    have h16z : 16 ∣ z - 1 := (show 16 ∣ 64 by decide).trans h64z
    have hz192 : z % 192 = 65 := by
      obtain ⟨k, hk⟩ := h64z
      omega
    have hz257 : 257 ≤ z := z_ge_257_of_sixteen_dvd_pred hzpr hz137 hz24 h16z
    exact (hA₄ n hn hnsq S hS hlarge hprod h32a hord hodd h3 hferm hoddpart hsum
      ⟨z, hzS, hzpr, hz257, hz192, hzdvd, hzev, hzv2⟩ hcard).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2_H3_R1_H2_R1
