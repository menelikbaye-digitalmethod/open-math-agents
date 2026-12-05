import OMAStatements.S_wp_uniqueness_conjecture_for_markov_numbers

/-!
# Markov Uniqueness Conjecture: Coprimality, Congruence Structure, and Prime-Factor Split

We reduce `OMA.S_wp_uniqueness_conjecture_for_markov_numbers.main` (`x^2 + y^2 + z^2 = 3xyz`)
by proving the foundational arithmetic structure of normalized Markov triples `(a, b, c)`:

1. **Base cases (`c = 1, 2`)**: proved directly (`a = b = 1`).
2. **Pairwise coprimality (`markov_coprime`)**: proved unconditionally via Vieta jumping descent
   `z' = 3xy - z`.
3. **Congruence obstructions (`markov_not_four_dvd`, `markov_odd_prime_mod_four`)**: proved
   unconditionally that `¬ 4 ∣ c` and every odd prime factor `p ∣ c` satisfies `p ≡ 1 (mod 4)`.

This cleanly partitions all non-trivial Markov numbers (`c ≥ 5`) into three disjoint regimes:
- `H1`: `c` is an odd prime power (`Odd c ∧ c.primeFactors.card = 1`), proved by Baragar (1996),
  Schmutz (1996), and Button (1998).
- `H2`: `c` is twice an odd prime power (`Even c ∧ c % 4 ≠ 0 ∧ (c.primeFactors.erase 2).card = 1`),
  proved by Baragar (1996), Button (1998), and Zhang (2007).
- `H3`: `c` has at least two distinct odd prime factors, all `≡ 1 (mod 4)` and `¬ 4 ∣ c` (the open
  composite core).
-/

namespace OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1

open OMA.S_wp_uniqueness_conjecture_for_markov_numbers (IsNormalizedMarkovTriple)

/-- Odd prime-power case (`c = p^k`, Baragar 1996 / Button 1998). -/
def H1 : Prop :=
  ∀ a b c a' b' : ℕ,
    IsNormalizedMarkovTriple a b c →
    IsNormalizedMarkovTriple a' b' c →
    Odd c → c.primeFactors.card = 1 →
    a = a' ∧ b = b'

/-- Twice odd prime-power case (`c = 2 * p^k`, Button 1998 / Zhang 2007). -/
def H2 : Prop :=
  ∀ a b c a' b' : ℕ,
    IsNormalizedMarkovTriple a b c →
    IsNormalizedMarkovTriple a' b' c →
    Even c → c % 4 ≠ 0 → (c.primeFactors.erase 2).card = 1 →
    a = a' ∧ b = b'

/-- Multi-odd-prime composite case with congruence invariants (`¬ 4 ∣ c` and `p ≡ 1 mod 4`). -/
def H3 : Prop :=
  ∀ a b c a' b' : ℕ,
    IsNormalizedMarkovTriple a b c →
    IsNormalizedMarkovTriple a' b' c →
    c % 4 ≠ 0 → 2 ≤ (c.primeFactors.erase 2).card →
    (∀ p ∈ c.primeFactors, p ≠ 2 → p % 4 = 1) →
    a = a' ∧ b = b'

lemma markov_small_one {a b : ℕ} (h : IsNormalizedMarkovTriple a b 1) :
    a = 1 ∧ b = 1 := by
  obtain ⟨ha, hab, hbc, _⟩ := h
  omega

lemma markov_small_two {a b : ℕ} (h : IsNormalizedMarkovTriple a b 2) :
    a = 1 ∧ b = 1 := by
  obtain ⟨ha, hab, hbc, heq⟩ := h
  interval_cases b <;> interval_cases a <;> (try omega) <;> norm_num at heq ⊢

lemma markov_lt_of_gt_two {a b c : ℕ} (hc : 2 < c) (h : IsNormalizedMarkovTriple a b c) :
    b < c := by
  obtain ⟨ha, hab, hbc, heq⟩ := h
  by_contra hnot
  have hbeq : b = c := by omega
  rw [hbeq] at heq hab
  by_cases ha1 : a = 1
  · subst ha1
    nlinarith
  · have ha2 : 2 ≤ a := by omega
    have hsq : a ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left hab 2
    nlinarith

lemma markov_sq_add_lt {x y z : ℕ} (hx : 0 < x) (hxy : x ≤ y) (hyz : y < z)
    (heq : x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z) : x ^ 2 + y ^ 2 < z ^ 2 := by
  by_contra! hle
  by_cases hx1 : x = 1
  · subst hx1
    have hy1 : y ≤ z - 1 := by omega
    have hsq : y ^ 2 ≤ (z - 1) ^ 2 := Nat.pow_le_pow_left hy1 2
    nlinarith
  · have hx2 : 2 ≤ x := by omega
    have h3 : 3 * x * y * z ≥ 6 * y * z := by nlinarith
    have h4 : 6 * y * z > 6 * y ^ 2 := by nlinarith
    have h5 : 3 * (x ^ 2 + y ^ 2) ≤ 6 * y ^ 2 := by nlinarith
    nlinarith

lemma markov_coprime_aux :
    ∀ s x y z : ℕ, x + y + z = s → 0 < x → 0 < y → 0 < z →
      x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z →
      x.Coprime y ∧ y.Coprime z ∧ x.Coprime z := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    have sorted : ∀ x y z : ℕ, x + y + z = s → 0 < x → x ≤ y → y ≤ z →
        x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z →
        x.Coprime y ∧ y.Coprime z ∧ x.Coprime z := by
      intro x y z hs hx hxy hyz heq
      by_cases hxz : z ≤ 2
      · have hz12 : z = 1 ∨ z = 2 := by omega
        rcases hz12 with rfl | rfl
        · obtain ⟨rfl, rfl⟩ : x = 1 ∧ y = 1 := by omega
          decide
        · obtain ⟨rfl, rfl⟩ : x = 1 ∧ y = 1 := by
            interval_cases y <;> interval_cases x <;> (try omega) <;> norm_num at heq ⊢
          decide
      · have hlt : y < z := markov_lt_of_gt_two (by omega) ⟨hx, hxy, hyz, heq⟩
        have hsq : x ^ 2 + y ^ 2 < z ^ 2 := markov_sq_add_lt hx hxy hlt heq
        have h3xy : z < 3 * x * y := by nlinarith
        let z' := 3 * x * y - z
        have hz'pos : 0 < z' := by dsimp [z']; omega
        have hzz' : z * z' = x ^ 2 + y ^ 2 := by
          dsimp [z']
          rw [Nat.mul_sub_left_distrib]
          have hz2 : z * z = z ^ 2 := (sq z).symm
          have h3 : z * (3 * x * y) = 3 * x * y * z := by ring
          omega
        have hz'lt : z' < z := by nlinarith
        have heq' : x ^ 2 + y ^ 2 + z' ^ 2 = 3 * x * y * z' := by
          zify [show z ≤ 3 * x * y by omega]
          nlinarith
        have hsum : x + y + z' < s := by omega
        obtain ⟨hcxy, hcyz', hcxz'⟩ := ih (x + y + z') hsum x y z' rfl hx (by omega) hz'pos heq'
        have hsumz : z + z' = 3 * x * y := by dsimp [z']; omega
        have hcxz : x.Coprime z := by
          rw [Nat.coprime_iff_gcd_eq_one]
          by_contra hne
          have hd1 : x.gcd z ∣ x := Nat.gcd_dvd_left x z
          have hd2 : x.gcd z ∣ z := Nat.gcd_dvd_right x z
          have hdz' : x.gcd z ∣ z' := by
            have hm : x.gcd z ∣ 3 * x * y := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd1 3) y
            rw [← hsumz] at hm
            exact (Nat.dvd_add_right hd2).mp hm
          have hd := Nat.dvd_gcd hd1 hdz'
          rw [Nat.coprime_iff_gcd_eq_one.mp hcxz'] at hd
          exact hne (Nat.eq_one_of_dvd_one hd)
        have hcyz : y.Coprime z := by
          rw [Nat.coprime_iff_gcd_eq_one]
          by_contra hne
          have hd1 : y.gcd z ∣ y := Nat.gcd_dvd_left y z
          have hd2 : y.gcd z ∣ z := Nat.gcd_dvd_right y z
          have hdz' : y.gcd z ∣ z' := by
            have hm : y.gcd z ∣ 3 * x * y := dvd_mul_of_dvd_right hd1 (3 * x)
            rw [← hsumz] at hm
            exact (Nat.dvd_add_right hd2).mp hm
          have hd := Nat.dvd_gcd hd1 hdz'
          rw [Nat.coprime_iff_gcd_eq_one.mp hcyz'] at hd
          exact hne (Nat.eq_one_of_dvd_one hd)
        exact ⟨hcxy, hcyz, hcxz⟩
    intro x y z hs hx hy hz heq
    rcases lt_or_ge x y with hxy | hyx <;>
      rcases lt_or_ge y z with hyz | hzy <;>
      rcases lt_or_ge x z with hxz | hzx
    · exact sorted x y z hs hx hxy.le hyz.le heq
    · omega
    · have h := sorted x z y (by omega) hx hxz.le hzy (by linarith)
      exact ⟨h.2.2, h.2.1.symm, h.1⟩
    · have h := sorted z x y (by omega) hz hzx hxy.le (by linarith)
      exact ⟨h.2.1, h.2.2.symm, h.1.symm⟩
    · have h := sorted y x z (by omega) hy hyx hxz.le (by linarith)
      exact ⟨h.1.symm, h.2.2, h.2.1⟩
    · have h := sorted y z x (by omega) hy hyz.le hzx (by linarith)
      exact ⟨h.2.2.symm, h.1, h.2.1.symm⟩
    · omega
    · have h := sorted z y x (by omega) hz hzy hyx (by linarith)
      exact ⟨h.2.1.symm, h.1.symm, h.2.2.symm⟩

lemma markov_coprime {a b c : ℕ} (h : IsNormalizedMarkovTriple a b c) :
    a.Coprime b ∧ b.Coprime c ∧ a.Coprime c := by
  obtain ⟨ha, hab, hbc, heq⟩ := h
  exact markov_coprime_aux (a + b + c) a b c rfl ha (by omega) (by omega) heq

lemma markov_not_four_dvd {a b c : ℕ} (h : IsNormalizedMarkovTriple a b c) :
    c % 4 ≠ 0 := by
  intro h4
  have hc_cop := markov_coprime h
  have hdvd4 : 4 ∣ c := Nat.dvd_of_mod_eq_zero h4
  have hdvd2 : 2 ∣ c := dvd_trans (by decide : 2 ∣ 4) hdvd4
  have ha_odd : a % 2 = 1 := by
    by_contra he
    have ha2 : 2 ∣ a := by omega
    have h2 : 2 ∣ a.gcd c := Nat.dvd_gcd ha2 hdvd2
    rw [Nat.coprime_iff_gcd_eq_one.mp hc_cop.2.2] at h2
    omega
  have hb_odd : b % 2 = 1 := by
    by_contra he
    have hb2 : 2 ∣ b := by omega
    have h2 : 2 ∣ b.gcd c := Nat.dvd_gcd hb2 hdvd2
    rw [Nat.coprime_iff_gcd_eq_one.mp hc_cop.2.1] at h2
    omega
  obtain ⟨_, _, _, heq⟩ := h
  have hmod := congrArg (· % 4) heq
  have ha2m : a ^ 2 % 4 = 1 := by
    obtain ⟨k, hk⟩ : ∃ k, a = 2 * k + 1 := ⟨a / 2, by omega⟩
    rw [hk]
    have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    omega
  have hb2m : b ^ 2 % 4 = 1 := by
    obtain ⟨k, hk⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
    rw [hk]
    have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    omega
  have hc2m : c ^ 2 % 4 = 0 := by
    obtain ⟨k, rfl⟩ := hdvd4
    have : (4 * k) ^ 2 = 4 * (4 * k ^ 2) := by ring
    omega
  have hrhs : (3 * a * b * c) % 4 = 0 := by
    obtain ⟨k, rfl⟩ := hdvd4
    have : 3 * a * b * (4 * k) = 4 * (3 * a * b * k) := by ring
    omega
  rw [Nat.add_mod, Nat.add_mod (a ^ 2), ha2m, hb2m, hc2m, hrhs] at hmod
  omega

lemma markov_odd_prime_mod_four {a b c p : ℕ} (h : IsNormalizedMarkovTriple a b c)
    (hp : p.Prime) (hpc : p ∣ c) (hp2 : p ≠ 2) : p % 4 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hc_cop := markov_coprime h
  have hnpb : ¬ p ∣ b := fun hd =>
    hp.not_dvd_one ((Nat.coprime_iff_gcd_eq_one.mp hc_cop.2.1) ▸ Nat.dvd_gcd hd hpc)
  have hb0 : (b : ZMod p) ≠ 0 := by
    intro hb
    exact hnpb ((ZMod.natCast_eq_zero_iff b p).mp hb)
  obtain ⟨_, _, _, heq⟩ := h
  have hpc' : p ∣ a ^ 2 + b ^ 2 := by
    have hd1 : p ∣ a ^ 2 + b ^ 2 + c ^ 2 := by
      rw [heq]
      exact dvd_mul_of_dvd_right hpc _
    have hd2 : p ∣ c ^ 2 := dvd_trans hpc (dvd_pow_self c (by decide))
    exact (Nat.dvd_add_left hd2).mp hd1
  have hz : ((a ^ 2 + b ^ 2 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hpc'
  push_cast at hz
  have hsq : (a : ZMod p) ^ 2 = -(b : ZMod p) ^ 2 := eq_neg_of_add_eq_zero_left hz
  have hne3 : p % 4 ≠ 3 := ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hb0 hsq
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  omega

lemma markov_c_eq_one_or_two_of_erase_empty {a b c : ℕ}
    (h : IsNormalizedMarkovTriple a b c) (hempty : (c.primeFactors.erase 2).card = 0) :
    c = 1 ∨ c = 2 := by
  have h4 := markov_not_four_dvd h
  obtain ⟨ha, hab, hbc, _⟩ := h
  have hcpos : c ≠ 0 := by omega
  let m := ordCompl[2] c
  have hfac := Nat.ordProj_mul_ordCompl_eq_self c 2
  have hm_dvd : m ∣ c := ⟨2 ^ (c.factorization 2), by rw [mul_comm, hfac]⟩
  have hm_not2 : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hcpos
  have hm1 : m = 1 := by
    by_contra hne
    have hpos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd (by omega)
    have hm_gt1 : 1 < m := by omega
    let q := m.minFac
    have hqp : q.Prime := Nat.minFac_prime hne
    have hqm : q ∣ m := Nat.minFac_dvd m
    have hqc : q ∣ c := hqm.trans hm_dvd
    have hq2 : q ≠ 2 := fun h2 => hm_not2 (h2 ▸ hqm)
    have hmem : q ∈ c.primeFactors.erase 2 :=
      Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hqp, hqc, hcpos⟩⟩
    rw [Finset.card_eq_zero.mp hempty] at hmem
    exact Finset.notMem_empty q hmem
  have hpow : c = 2 ^ (c.factorization 2) := by
    simpa [m, hm1, mul_one] using hfac.symm
  by_cases hle : c.factorization 2 ≤ 1
  · interval_cases k : c.factorization 2 <;> simp_all
  · have hge2 : 2 ≤ c.factorization 2 := by omega
    have hd4 : 4 ∣ c := by
      rw [hpow]
      exact (by decide : 4 ∣ 2 ^ 2).trans (pow_dvd_pow 2 hge2)
    exact False.elim (h4 (Nat.mod_eq_zero_of_dvd hd4))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_uniqueness_conjecture_for_markov_numbers.main := by
  intro h1 h2 h3 a b c a' b' ht ht'
  by_cases hempty : (c.primeFactors.erase 2).card = 0
  · rcases markov_c_eq_one_or_two_of_erase_empty ht hempty with rfl | rfl
    · have p1 := markov_small_one ht
      have p2 := markov_small_one ht'
      exact ⟨p1.1.trans p2.1.symm, p1.2.trans p2.2.symm⟩
    · have p1 := markov_small_two ht
      have p2 := markov_small_two ht'
      exact ⟨p1.1.trans p2.1.symm, p1.2.trans p2.2.symm⟩
  · have hpos : 1 ≤ (c.primeFactors.erase 2).card := Nat.pos_of_ne_zero hempty
    by_cases h1c : (c.primeFactors.erase 2).card = 1
    · rcases Nat.even_or_odd c with heven | hodd
      · exact h2 a b c a' b' ht ht' heven (markov_not_four_dvd ht) h1c
      · have hc2 : 2 ∉ c.primeFactors := by
          intro hmem
          exact (Nat.odd_iff.mp hodd).symm ▸ (Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mem_primeFactors hmem))
            |> fun h0 => by omega
        have hcard : c.primeFactors.card = 1 := by
          simpa [Finset.erase_eq_of_notMem hc2] using h1c
        exact h1 a b c a' b' ht ht' hodd hcard
    · exact h3 a b c a' b' ht ht' (markov_not_four_dvd ht) (by omega)
        (fun p hp hp2 => markov_odd_prime_mod_four ht
          (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp) hp2)

end OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1
