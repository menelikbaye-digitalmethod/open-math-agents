import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1_H4_R2_H3_R41
import Mathlib

theorem prod_le_range_bound : ∀ (t : ℕ) (Q : Finset ℕ), Q.card = t →
    (∀ q ∈ Q, q % 6 = 1 ∧ 7 ≤ q) →
    ∏ q ∈ Q, (1 + (q : ℚ)⁻¹) ≤ ∏ j ∈ Finset.range t, (1 + (((6 * j + 7 : ℕ)) : ℚ)⁻¹) := by
  intro t
  induction t with
  | zero =>
    intro Q hcard hQ
    have hQ0 : Q = ∅ := Finset.card_eq_zero.mp hcard
    simp [hQ0]
  | succ t ih =>
    intro Q hcard hQ
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    set m := Q.max' hne with hmdef
    have hm : m ∈ Q := Finset.max'_mem Q hne
    have hm7 : 7 ≤ m := (hQ m hm).2
    have hsub : Q ⊆ (Finset.Icc 1 ((m - 1) / 6)).image (fun k => 6 * k + 1) := by
      intro x hx
      obtain ⟨hx6, hx7⟩ := hQ x hx
      have hxle : x ≤ m := Finset.le_max' Q x hx
      refine Finset.mem_image.mpr ⟨(x - 1) / 6, ?_, ?_⟩
      · rw [Finset.mem_Icc]
        constructor
        · omega
        · exact Nat.div_le_div_right (by omega)
      · omega
    have hcardle : t + 1 ≤ (m - 1) / 6 := by
      have h1 : Q.card ≤ ((Finset.Icc 1 ((m - 1) / 6)).image (fun k => 6 * k + 1)).card :=
        Finset.card_le_card hsub
      have h2 : ((Finset.Icc 1 ((m - 1) / 6)).image (fun k => 6 * k + 1)).card ≤
          (Finset.Icc 1 ((m - 1) / 6)).card := Finset.card_image_le
      rw [Nat.card_Icc] at h2
      omega
    have hmge : 6 * t + 7 ≤ m := by omega
    have hcard' : (Q.erase m).card = t := by
      rw [Finset.card_erase_of_mem hm, hcard]
      rfl
    have ih' := ih (Q.erase m) hcard' (fun q hq => hQ q (Finset.mem_of_mem_erase hq))
    have hfac : (1 + (m : ℚ)⁻¹) ≤ 1 + (((6 * t + 7 : ℕ)) : ℚ)⁻¹ := by
      have hpos : (0 : ℚ) < ((6 * t + 7 : ℕ) : ℚ) := by positivity
      have hle : (((6 * t + 7 : ℕ)) : ℚ) ≤ (m : ℚ) := by exact_mod_cast hmge
      have h := inv_anti₀ hpos hle
      linarith
    have hprodpos : (0 : ℚ) ≤ ∏ q ∈ Q.erase m, (1 + (q : ℚ)⁻¹) :=
      Finset.prod_nonneg (fun q hq => by positivity)
    have hfacpos : (0 : ℚ) ≤ 1 + (((6 * t + 7 : ℕ)) : ℚ)⁻¹ := by positivity
    calc ∏ q ∈ Q, (1 + (q : ℚ)⁻¹)
        = (1 + (m : ℚ)⁻¹) * ∏ q ∈ Q.erase m, (1 + (q : ℚ)⁻¹) :=
          (Finset.mul_prod_erase Q (fun q => 1 + (q : ℚ)⁻¹) hm).symm
      _ ≤ (1 + (((6 * t + 7 : ℕ)) : ℚ)⁻¹) * ∏ j ∈ Finset.range t, (1 + (((6 * j + 7 : ℕ)) : ℚ)⁻¹) :=
          mul_le_mul hfac ih' hprodpos hfacpos
      _ = ∏ j ∈ Finset.range (t + 1), (1 + (((6 * j + 7 : ℕ)) : ℚ)⁻¹) := by
          rw [Finset.prod_range_succ]
          ring

theorem range_prod_mono {t s : ℕ} (h : t ≤ s) :
    ∏ j ∈ Finset.range t, (1 + (((6 * j + 7 : ℕ)) : ℚ)⁻¹) ≤
      ∏ j ∈ Finset.range s, (1 + (((6 * j + 7 : ℕ)) : ℚ)⁻¹) := by
  apply Finset.prod_le_prod_of_subset_of_one_le (by intro x hx; simp only [Finset.mem_range] at hx ⊢; omega)
  · intro i hi
    positivity
  · intro i hi his
    have : (0 : ℚ) ≤ (((6 * i + 7 : ℕ)) : ℚ)⁻¹ := by positivity
    linarith

theorem numeric_bound (a : ℕ) (hev : Even a) (ha2 : 2 ≤ a) (ha48 : a ≤ 48) :
    (1 + ((2 : ℚ) ^ a)⁻¹) * ∏ j ∈ Finset.range (a + 1), (1 + (((6 * j + 7 : ℕ)) : ℚ)⁻¹) < 2 := by
  obtain ⟨k, hk⟩ := hev
  have hk1 : 1 ≤ k := by omega
  have hk24 : k ≤ 24 := by omega
  subst hk
  interval_cases k <;> norm_num [Finset.prod_range_succ]

theorem rat_factor (q : ℕ) (hq : 0 < q) : (1 + (q : ℚ)⁻¹) = (((1 + q : ℕ)) : ℚ) / (q : ℚ) := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  field_simp
  push_cast
  ring


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1_H4_R2_H3_R41.H1 := by
  intro n hn h3
  have hpos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hpos.ne'
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn0
  have ha1 : 1 ≤ padicValNat 2 n :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R2.two_dvd_of_isUnitaryPerfect hn
  have hmod1 : ∀ p ∈ n.primeFactors, p ^ n.factorization p % 3 = 1 := by
    intro p hp
    have hqdvd : p ^ n.factorization p ∣ n := by
      have h := Finset.dvd_prod_of_mem (fun p => p ^ n.factorization p) hp
      rwa [hself] at h
    have h1qdvd : 1 + p ^ n.factorization p ∣ 2 * n := by
      have h := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hp
      rwa [hprod] at h
    have hcases : p ^ n.factorization p % 3 = 0 ∨ p ^ n.factorization p % 3 = 1 ∨
        p ^ n.factorization p % 3 = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · exfalso
      exact h3 ((Nat.dvd_of_mod_eq_zero h0).trans hqdvd)
    · exact h1
    · exfalso
      have hd3 : 3 ∣ 1 + p ^ n.factorization p := Nat.dvd_of_mod_eq_zero (by omega)
      have hd : 3 ∣ 2 * n := hd3.trans h1qdvd
      exact h3 (Nat.Coprime.dvd_of_dvd_mul_left (by norm_num) hd)
  have hev : Even (padicValNat 2 n) := by
    by_contra hne
    have hodd : Odd (padicValNat 2 n) := Nat.not_even_iff_odd.mp hne
    have hd : 3 ∣ 2 * n :=
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R2.three_dvd_two_pow_odd_add_one hodd).trans
        (OMA.R_Erdos1052_erdos_1052_R1_H2_R2.two_pow_add_one_dvd_two_mul hn)
    exact h3 (Nat.Coprime.dvd_of_dvd_mul_left (by norm_num) hd)
  refine ⟨hev, ?_, fun p hp hp2 => hmod1 p hp⟩
  by_contra hlt
  obtain ⟨k, hk⟩ := hev
  have ha2 : 2 ≤ padicValNat 2 n := by omega
  have ha48 : padicValNat 2 n ≤ 48 := by omega
  have hrat : ∏ p ∈ n.primeFactors, (1 + (((p ^ n.factorization p : ℕ)) : ℚ)⁻¹) = 2 := by
    have hnum : (((∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) : ℕ) : ℚ) = 2 * (n : ℚ) := by
      exact_mod_cast hprod
    have hden : (((∏ p ∈ n.primeFactors, p ^ n.factorization p) : ℕ) : ℚ) = (n : ℚ) := by
      exact_mod_cast hself
    have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
    calc ∏ p ∈ n.primeFactors, (1 + (((p ^ n.factorization p : ℕ)) : ℚ)⁻¹)
        = ∏ p ∈ n.primeFactors, (((1 + p ^ n.factorization p : ℕ)) : ℚ) /
            (((p ^ n.factorization p : ℕ)) : ℚ) := by
          apply Finset.prod_congr rfl
          intro p hp
          exact rat_factor _ (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
      _ = (((∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) : ℕ) : ℚ) /
            (((∏ p ∈ n.primeFactors, p ^ n.factorization p) : ℕ) : ℚ) := by
          rw [Nat.cast_prod, Nat.cast_prod, Finset.prod_div_distrib]
      _ = 2 * (n : ℚ) / (n : ℚ) := by rw [hnum, hden]
      _ = 2 := by field_simp
  have h2dvd : 2 ∣ n := by
    have hf : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h := (padicValNat_dvd_iff_le hn0).mpr ha1
    simpa using h
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hexp : ∀ p ∈ n.primeFactors, 0 < n.factorization p := fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
  have hinj : Set.InjOn (fun p => p ^ n.factorization p) (n.primeFactors.erase 2) := by
    intro p hp p' hp' heq
    have hpF : p ∈ n.primeFactors := Finset.mem_of_mem_erase hp
    have hpF' : p' ∈ n.primeFactors := Finset.mem_of_mem_erase hp'
    have e1 := Nat.primeFactors_prime_pow (hexp p hpF).ne' (Nat.prime_of_mem_primeFactors hpF)
    have e2 := Nat.primeFactors_prime_pow (hexp p' hpF').ne' (Nat.prime_of_mem_primeFactors hpF')
    simp only at heq
    rw [heq, e2] at e1
    exact (Finset.singleton_inj.mp e1).symm
  set Qset := (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p) with hQdef
  have hQcard : Qset.card ≤ padicValNat 2 n + 1 := by
    have hcard := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn
    have hfilter : n.primeFactors.filter (fun p => p ≠ 2) = n.primeFactors.erase 2 := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_erase]
      tauto
    have hcardeq : Qset.card = (n.primeFactors.erase 2).card := by
      rw [hQdef, Finset.card_image_of_injOn hinj]
    rw [hcardeq, ← hfilter]
    exact hcard
  have hQprop : ∀ q ∈ Qset, q % 6 = 1 ∧ 7 ≤ q := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    have hpF : p ∈ n.primeFactors := Finset.mem_of_mem_erase hp
    have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpF
    have hmod3 : p ^ n.factorization p % 3 = 1 := hmod1 p hpF
    have hoddq : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hp2).pow
    have hmod2 : p ^ n.factorization p % 2 = 1 := Nat.odd_iff.mp hoddq
    have hmod6 : p ^ n.factorization p % 6 = 1 := by omega
    have hgt1 : 1 < p ^ n.factorization p := one_lt_pow₀ hpp.one_lt (hexp p hpF).ne'
    exact ⟨hmod6, by omega⟩
  have hprodbound : ∏ q ∈ Qset, (1 + (q : ℚ)⁻¹) ≤
      ∏ j ∈ Finset.range (padicValNat 2 n + 1), (1 + (((6 * j + 7 : ℕ)) : ℚ)⁻¹) :=
    (prod_le_range_bound Qset.card Qset rfl hQprop).trans (range_prod_mono hQcard)
  have hsplit : (1 + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) * ∏ q ∈ Qset, (1 + (q : ℚ)⁻¹) = 2 := by
    have h1 : (1 + (((2 ^ n.factorization 2 : ℕ)) : ℚ)⁻¹) *
        ∏ p ∈ n.primeFactors.erase 2, (1 + (((p ^ n.factorization p : ℕ)) : ℚ)⁻¹) = 2 := by
      rw [← hrat]
      exact Finset.mul_prod_erase n.primeFactors (fun p => 1 + (((p ^ n.factorization p : ℕ)) : ℚ)⁻¹) h2mem
    have h2 : ∏ p ∈ n.primeFactors.erase 2, (1 + (((p ^ n.factorization p : ℕ)) : ℚ)⁻¹) =
        ∏ q ∈ Qset, (1 + (q : ℚ)⁻¹) := by
      rw [hQdef, Finset.prod_image hinj]
    rw [h2] at h1
    have hcast : (((2 ^ n.factorization 2 : ℕ)) : ℚ) = (2 : ℚ) ^ padicValNat 2 n := by
      rw [hfac2]
      push_cast
      ring
    rwa [hcast] at h1
  have hnumlt := numeric_bound (padicValNat 2 n) ⟨k, hk⟩ ha2 ha48
  have hfactorpos : (0 : ℚ) ≤ 1 + ((2 : ℚ) ^ padicValNat 2 n)⁻¹ := by positivity
  have hle2 : (2 : ℚ) ≤ (1 + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ∏ j ∈ Finset.range (padicValNat 2 n + 1), (1 + (((6 * j + 7 : ℕ)) : ℚ)⁻¹) := by
    have hmul := mul_le_mul_of_nonneg_left hprodbound hfactorpos
    rwa [hsplit] at hmul
  linarith
