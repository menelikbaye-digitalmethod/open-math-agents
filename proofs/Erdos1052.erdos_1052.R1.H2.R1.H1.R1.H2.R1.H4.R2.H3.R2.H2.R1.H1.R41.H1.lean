import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2_H2_R1_H1_R41

/-!
Frei bound for a unitary perfect number prime to 3: every exact prime power is
1 modulo 3, the exponent of 2 is even, and a spacing bound on the odd prime
powers forces that exponent to be at least 50.
-/

open Finset

def r41h1P (k : ℕ) : ℚ := ∏ j ∈ Finset.range k, (1 + 1 / (6 * j + 7 : ℚ))

def r41h1F (a : ℕ) : ℚ := (1 + 1 / (2 : ℚ) ^ a) * r41h1P (a + 1)

theorem r41h1_pow_gt {a : ℕ} (ha : 5 ≤ a) : 3 * a + 6 < 2 ^ a := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
    omega

theorem r41h1P_nonneg (k : ℕ) : 0 ≤ r41h1P k := by
  rw [r41h1P]
  exact Finset.prod_nonneg (fun j _ => by positivity)

theorem r41h1P_mono (k : ℕ) : ∀ d : ℕ, r41h1P k ≤ r41h1P (k + d) := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    have hfac : (1 : ℚ) ≤ 1 + 1 / (6 * (k + d) + 7 : ℚ) := by
      have h0 : (0 : ℚ) ≤ 1 / (6 * (k + d) + 7 : ℚ) := by positivity
      linarith
    have hstep : r41h1P (k + d) ≤ r41h1P (k + (d + 1)) := by
      have heq : r41h1P (k + (d + 1)) = r41h1P (k + d) * (1 + 1 / (6 * (k + d) + 7 : ℚ)) := by
        rw [r41h1P, r41h1P, show k + (d + 1) = (k + d) + 1 by ring, Finset.prod_range_succ]
        push_cast
        ring_nf
      rw [heq]
      have hnn := r41h1P_nonneg (k + d)
      nlinarith [hnn, hfac]
    linarith [ih, hstep]

theorem r41h1_core_step {a : ℕ} (ha : 5 ≤ a) :
    (1 + 1 / (2 : ℚ) ^ a) ≤ (1 + 1 / (2 : ℚ) ^ (a + 1)) * (1 + 1 / (6 * a + 13 : ℚ)) := by
  have hpowN := r41h1_pow_gt ha
  have hpow : (3 * a + 6 : ℚ) < (2 : ℚ) ^ a := by
    have h1 : ((3 * a + 6 : ℕ) : ℚ) < ((2 ^ a : ℕ) : ℚ) := by exact_mod_cast hpowN
    push_cast at h1
    linarith [h1]
  set t : ℚ := (2 : ℚ) ^ a with ht
  have htpos : (0 : ℚ) < t := by rw [ht]; positivity
  have haQ : (5 : ℚ) ≤ a := by exact_mod_cast ha
  have ht2 : (2 : ℚ) ^ (a + 1) = 2 * t := by rw [ht, pow_succ]; ring
  rw [ht2]
  rw [show (1 + 1 / (6 * (a : ℚ) + 13)) = (6 * (a : ℚ) + 14) / (6 * (a : ℚ) + 13) by field_simp; ring]
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : (0 : ℚ) < 6 * (a : ℚ) + 13)]
  have h2t : (0 : ℚ) < 2 * t := by positivity
  refine (mul_le_mul_iff_left₀ h2t).mp ?_
  field_simp
  nlinarith [hpow, htpos, haQ]

theorem r41h1F_step {a : ℕ} (ha : 5 ≤ a) : r41h1F a ≤ r41h1F (a + 1) := by
  have hPeq : r41h1P (a + 1 + 1) = r41h1P (a + 1) * (1 + 1 / (6 * a + 13 : ℚ)) := by
    rw [r41h1P, r41h1P, Finset.prod_range_succ]
    push_cast
    ring_nf
  have hcore := r41h1_core_step ha
  have hnn := r41h1P_nonneg (a + 1)
  rw [r41h1F, r41h1F, hPeq]
  calc (1 + 1 / (2 : ℚ) ^ a) * r41h1P (a + 1)
      ≤ ((1 + 1 / (2 : ℚ) ^ (a + 1)) * (1 + 1 / (6 * (a : ℚ) + 13))) * r41h1P (a + 1) :=
        mul_le_mul_of_nonneg_right hcore hnn
    _ = (1 + 1 / (2 : ℚ) ^ (a + 1)) * (r41h1P (a + 1) * (1 + 1 / (6 * (a : ℚ) + 13))) := by ring

theorem r41h1F_mono {a : ℕ} (ha : 5 ≤ a) : ∀ d : ℕ, r41h1F a ≤ r41h1F (a + d) := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : r41h1F (a + d) ≤ r41h1F (a + (d + 1)) := by
      have h1 := r41h1F_step (a := a + d) (by omega)
      have heq : a + (d + 1) = (a + d) + 1 := by ring
      rw [heq]
      exact h1
    linarith [ih, hstep]

theorem r41h1F_lt_two {a : ℕ} (hae : Even a) (ha2 : 2 ≤ a) (ha48 : a ≤ 48) : r41h1F a < 2 := by
  by_cases hle : a ≤ 4
  · have h24 : a = 2 ∨ a = 4 := by
      obtain ⟨t, ht⟩ := hae
      omega
    rcases h24 with rfl | rfl
    · norm_num [r41h1F, r41h1P, Finset.prod_range_succ]
    · norm_num [r41h1F, r41h1P, Finset.prod_range_succ]
  · have ha5 : 5 ≤ a := by omega
    have hle48 : r41h1F a ≤ r41h1F 48 := by
      have h1 := r41h1F_mono ha5 (48 - a)
      have heq : a + (48 - a) = 48 := by omega
      rw [heq] at h1
      exact h1
    have h48 : r41h1F 48 < 2 := by
      norm_num [r41h1F, r41h1P, Finset.prod_range_succ]
    linarith [hle48, h48]

theorem r41h1_prod_bound : ∀ (k : ℕ) (T : Finset ℕ) (m : ℕ), T.card = k →
    (∀ q ∈ T, q % 6 = 1 ∧ 6 * m + 1 ≤ q) →
    ∏ q ∈ T, (1 + 1 / (q : ℚ)) ≤ ∏ j ∈ Finset.range k, (1 + 1 / ((6 * (m + j) + 1 : ℕ) : ℚ)) := by
  intro k
  induction k with
  | zero =>
    intro T m hcard _
    have hT : T = ∅ := Finset.card_eq_zero.mp hcard
    simp [hT]
  | succ k ih =>
    intro T m hcard hT
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    set μ := T.min' hne with hμdef
    have hμmem : μ ∈ T := Finset.min'_mem T hne
    have hμ := hT μ hμmem
    have hcardE : (T.erase μ).card = k := by
      rw [Finset.card_erase_of_mem hμmem, hcard]
      omega
    have hTE : ∀ q ∈ T.erase μ, q % 6 = 1 ∧ 6 * (m + 1) + 1 ≤ q := by
      intro q hq
      have hqT : q ∈ T := Finset.mem_of_mem_erase hq
      have hqne : q ≠ μ := (Finset.mem_erase.mp hq).1
      have hqprop := hT q hqT
      have hle : μ ≤ q := Finset.min'_le T q hqT
      refine ⟨hqprop.1, by omega⟩
    have hih := ih (T.erase μ) (m + 1) hcardE hTE
    have hμfac : (1 + 1 / (μ : ℚ)) ≤ 1 + 1 / ((6 * (m + 0) + 1 : ℕ) : ℚ) := by
      have hpos : (0 : ℚ) < ((6 * (m + 0) + 1 : ℕ) : ℚ) := by
        exact_mod_cast (by omega : 0 < 6 * (m + 0) + 1)
      have hle : ((6 * (m + 0) + 1 : ℕ) : ℚ) ≤ (μ : ℚ) := by
        exact_mod_cast hμ.2
      have hinv := one_div_le_one_div_of_le hpos hle
      linarith [hinv]
    have hsplit : (1 + 1 / (μ : ℚ)) * ∏ q ∈ T.erase μ, (1 + 1 / (q : ℚ)) = ∏ q ∈ T, (1 + 1 / (q : ℚ)) :=
      Finset.mul_prod_erase T (fun q : ℕ => (1 + 1 / (q : ℚ))) hμmem
    have hrhs : ∏ j ∈ Finset.range (k + 1), (1 + 1 / ((6 * (m + j) + 1 : ℕ) : ℚ))
        = (∏ j ∈ Finset.range k, (1 + 1 / ((6 * ((m + 1) + j) + 1 : ℕ) : ℚ))) * (1 + 1 / ((6 * (m + 0) + 1 : ℕ) : ℚ)) := by
      rw [Finset.prod_range_succ']
      congr 1
      exact Finset.prod_congr rfl (fun j _ => by rw [show 6 * (m + (j + 1)) + 1 = 6 * ((m + 1) + j) + 1 by ring])
    have hnnE : 0 ≤ ∏ q ∈ T.erase μ, (1 + 1 / (q : ℚ)) :=
      Finset.prod_nonneg (fun q _ => by positivity)
    have hnn0 : 0 ≤ (1 + 1 / ((6 * (m + 0) + 1 : ℕ) : ℚ)) := by positivity
    rw [← hsplit, hrhs]
    calc (1 + 1 / (μ : ℚ)) * ∏ q ∈ T.erase μ, (1 + 1 / (q : ℚ))
        ≤ (1 + 1 / ((6 * (m + 0) + 1 : ℕ) : ℚ)) * ∏ j ∈ Finset.range k, (1 + 1 / ((6 * ((m + 1) + j) + 1 : ℕ) : ℚ)) :=
          mul_le_mul hμfac hih hnnE hnn0
      _ = (∏ j ∈ Finset.range k, (1 + 1 / ((6 * ((m + 1) + j) + 1 : ℕ) : ℚ))) * (1 + 1 / ((6 * (m + 0) + 1 : ℕ) : ℚ)) := by ring

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2_H2_R1_H1_R41.H1 := by
  intro n hn h3n
  have hpos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hpos.ne'
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hself := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn0
  set a := padicValNat 2 n with hadef
  have hexp : ∀ p ∈ n.primeFactors, 0 < n.factorization p := fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
  have hmod1 : ∀ p ∈ n.primeFactors, p ^ n.factorization p % 3 = 1 := by
    intro p hp
    set q := p ^ n.factorization p with hqdef
    have hdvd1 : (1 + q) ∣ 2 * n := by
      have h1 : (1 + q) ∣ ∏ x ∈ n.primeFactors, (1 + x ^ n.factorization x) :=
        Finset.dvd_prod_of_mem (fun x : ℕ => 1 + x ^ n.factorization x) hp
      rwa [hprod] at h1
    have hdvdq : q ∣ n := by
      have h1 : q ∣ ∏ x ∈ n.primeFactors, x ^ n.factorization x :=
        Finset.dvd_prod_of_mem (fun x : ℕ => x ^ n.factorization x) hp
      rwa [hself] at h1
    have hcases : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · exfalso
      have h3q : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
      exact h3n (h3q.trans hdvdq)
    · exact h1
    · exfalso
      have h31 : 3 ∣ 1 + q := Nat.dvd_of_mod_eq_zero (by omega)
      have h32n : 3 ∣ 2 * n := h31.trans hdvd1
      rcases (Nat.prime_iff.mp (by norm_num : Nat.Prime 3)).dvd_mul.mp h32n with h | h
      · norm_num at h
      · exact h3n h
  have h2dvd : 2 ∣ n := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hfact2 : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have ha_pos : 0 < a := by
    have h1 := hexp 2 h2mem
    omega
  have ha_even : Even a := by
    by_contra hne
    have hodd : a % 2 = 1 := by
      have h1 : Odd a := Nat.not_even_iff_odd.mp hne
      obtain ⟨t, ht⟩ := h1
      omega
    have hdvd := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.three_dvd_two_pow_add_one hodd
    have hm := hmod1 2 h2mem
    rw [hfact2] at hm
    have h0 : (2 ^ a + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    omega
  have ha2 : 2 ≤ a := by
    obtain ⟨t, ht⟩ := ha_even
    omega
  refine ⟨ha_even, ?_, fun p hp _ => hmod1 p hp⟩
  by_contra hlt
  have hlt : a < 50 := Nat.lt_of_not_ge hlt
  have ha48 : a ≤ 48 := by
    obtain ⟨t, ht⟩ := ha_even
    omega
  -- product formula in ℚ
  have hQprod : ∏ p ∈ n.primeFactors, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) = 2 := by
    have hterm : ∀ p ∈ n.primeFactors,
        (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) = ((1 + p ^ n.factorization p : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ) := by
      intro p hp
      have hqpos : (0 : ℚ) < ((p ^ n.factorization p : ℕ) : ℚ) := by
        have hp0 : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
        positivity
      field_simp
      push_cast
      ring
    calc ∏ p ∈ n.primeFactors, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ))
        = ∏ p ∈ n.primeFactors, (((1 + p ^ n.factorization p : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ)) :=
          Finset.prod_congr rfl hterm
      _ = (∏ p ∈ n.primeFactors, ((1 + p ^ n.factorization p : ℕ) : ℚ)) / (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) := by
          rw [Finset.prod_div_distrib]
      _ = (2 * (n : ℚ)) / (n : ℚ) := by
          congr 1
          · rw [← Nat.cast_prod, hprod]
            push_cast
            ring
          · rw [← Nat.cast_prod, hself]
      _ = 2 := by
          have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
          field_simp
  set S := n.primeFactors.erase 2 with hSdef
  have hSeq : S = n.primeFactors.filter (fun p => p ≠ 2) := by
    ext x
    simp [hSdef, and_comm]
  have hScard : S.card ≤ a + 1 := by
    have h1 := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn
    rw [hSeq]
    exact h1
  have hinj : Set.InjOn (fun p => p ^ n.factorization p) n.primeFactors := by
    intro p hp p' hp' heq
    have e1 := Nat.primeFactors_prime_pow (hexp p hp).ne' (Nat.prime_of_mem_primeFactors hp)
    have e2 := Nat.primeFactors_prime_pow (hexp p' hp').ne' (Nat.prime_of_mem_primeFactors hp')
    simp only at heq
    rw [heq, e2] at e1
    exact (Finset.singleton_inj.mp e1).symm
  have hinjS : Set.InjOn (fun p => p ^ n.factorization p) S := by
    intro p hp p' hp' heq
    exact hinj (Finset.mem_of_mem_erase hp) (Finset.mem_of_mem_erase hp') heq
  set Q := S.image (fun p => p ^ n.factorization p) with hQdef
  have hQcard : Q.card = S.card := Finset.card_image_of_injOn hinjS
  have hsplit2 : (2 : ℚ) = (1 + 1 / (2 : ℚ) ^ a) * ∏ q ∈ Q, (1 + 1 / (q : ℚ)) := by
    have h1 : (1 + 1 / ((2 ^ n.factorization 2 : ℕ) : ℚ)) * ∏ p ∈ S, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) = 2 := by
      have hmul := Finset.mul_prod_erase n.primeFactors (fun p : ℕ => (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ))) h2mem
      rw [hQprod] at hmul
      exact hmul
    have h2 : ∏ p ∈ S, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) = ∏ q ∈ Q, (1 + 1 / (q : ℚ)) := by
      rw [hQdef, Finset.prod_image hinjS]
    rw [h2] at h1
    have hfac : (1 + 1 / (2 : ℚ) ^ a) = (1 + 1 / ((2 ^ n.factorization 2 : ℕ) : ℚ)) := by
      rw [hfact2]
      push_cast
      ring
    rw [hfac]
    exact h1.symm
  have hQprop : ∀ q ∈ Q, q % 6 = 1 ∧ 6 * 1 + 1 ≤ q := by
    intro q hq
    obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hq
    have hp : p ∈ n.primeFactors := Finset.mem_of_mem_erase hpS
    have hp2 : p ≠ 2 := (Finset.mem_erase.mp hpS).1
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hodd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hp2).pow
    have hm3 := hmod1 p hp
    have hm2 : p ^ n.factorization p % 2 = 1 := Nat.odd_iff.mp hodd
    have hpge : 3 ≤ p := by
      have h1 := hpp.two_le
      omega
    have hqge : 3 ≤ p ^ n.factorization p := by
      calc 3 ≤ p := hpge
        _ ≤ p ^ n.factorization p := Nat.le_self_pow (hexp p hp).ne' p
    refine ⟨by omega, by omega⟩
  have hQbound : ∏ q ∈ Q, (1 + 1 / (q : ℚ)) ≤ r41h1P (a + 1) := by
    have h1 := r41h1_prod_bound Q.card Q 1 rfl hQprop
    have h2eq : (∏ j ∈ Finset.range Q.card, (1 + 1 / ((6 * (1 + j) + 1 : ℕ) : ℚ))) = r41h1P Q.card := by
      rw [r41h1P]
      exact Finset.prod_congr rfl (fun j _ => by push_cast; ring_nf)
    have h3 : r41h1P Q.card ≤ r41h1P (a + 1) := by
      have hle : Q.card ≤ a + 1 := by omega
      have hmono := r41h1P_mono Q.card (a + 1 - Q.card)
      have heq : Q.card + (a + 1 - Q.card) = a + 1 := by omega
      rw [heq] at hmono
      exact hmono
    calc ∏ q ∈ Q, (1 + 1 / (q : ℚ)) ≤ ∏ j ∈ Finset.range Q.card, (1 + 1 / ((6 * (1 + j) + 1 : ℕ) : ℚ)) := h1
      _ = r41h1P Q.card := h2eq
      _ ≤ r41h1P (a + 1) := h3
  have hleF : (2 : ℚ) ≤ r41h1F a := by
    rw [hsplit2, r41h1F]
    exact mul_le_mul_of_nonneg_left hQbound (by positivity)
  have hltF : r41h1F a < 2 := r41h1F_lt_two ha_even ha2 ha48
  linarith [hleF, hltF]
