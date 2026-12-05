import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R3.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R3.H1
-- Credit: @Nutcasey


/-!
A repeated prime below 4200 with odd exponent must be 3967. The odd
prime factors of its successor can be drawn only from 31, 223 and 607,
each used at most once. The four smaller odd core primes already have
suppliers. In this case a minimal thick subset containing 3967 is its singleton.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R3_H1_R1

open scoped BigOperators

private theorem two_suppliers {n p u q : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ n.primeFactors)
    (hu : u ∈ n.primeFactors) (hne : p ≠ u)
    (hpq : q ∣ 1 + p ^ n.factorization p) (huq : q ∣ 1 + u ^ n.factorization u) :
    q ^ 2 ∣ 2 * n := by
  have hsub : ({p, u} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hp
    · exact (Finset.mem_singleton.mp hx) ▸ hu
  have hd := Finset.prod_dvd_prod_of_subset _ _ (fun r => 1 + r ^ n.factorization r) hsub
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, Finset.prod_pair hne] at hd
  exact (by simpa only [pow_two] using Nat.mul_dvd_mul hpq huq : q ^ 2 ∣ _).trans hd

private theorem odd_prime_coprime_two {q : ℕ} (hq : q.Prime) (hne : q ≠ 2) :
    q.Coprime 2 :=
  (Nat.coprime_primes hq Nat.prime_two).mpr hne

private theorem repeated_floor {S : Finset ℕ}
    (hsize : ∀ z ∈ S, S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    ∀ z ∈ S, 2100 ≤ z := by
  intro z hz
  let f (r : ℕ) : ℚ := ((r : ℚ) + 1) / ((r : ℚ) - 2 - S.card)
  have hsizeQ (r : ℕ) (hr : r ∈ S) : (S.card : ℚ) + 3 ≤ r := by
    exact_mod_cast hsize r hr
  have hpos (r : ℕ) (hr : r ∈ S) : 0 < (r : ℚ) - 2 - S.card := by
    linarith [hsizeQ r hr]
  have hone (r : ℕ) (hr : r ∈ S) : 1 ≤ f r := by
    dsimp only [f]
    rw [le_div_iff₀ (hpos r hr)]
    have hnonneg : (0 : ℚ) ≤ S.card := by positivity
    linarith
  have hmono := Finset.prod_le_prod_of_subset_of_one_le (f := f)
    (Finset.singleton_subset_iff.mpr hz)
    (fun r hr => zero_le_one.trans (hone r ((Finset.singleton_subset_iff.mpr hz) hr)))
    (fun r hr _ => hone r hr)
  rw [Finset.prod_singleton] at hmono
  have hbound := hmono.trans hprod
  dsimp only [f] at hbound
  rw [div_le_iff₀ (hpos z hz)] at hbound
  have hc : (1 : ℚ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr ⟨z, hz⟩
  have hzQ : (2100 : ℚ) ≤ z := by linarith
  exact_mod_cast hzQ

private theorem factorization_one_of_small {n q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hspec : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hfloor : ∀ r ∈ S, 2100 ≤ r)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqn : q ∣ n) (hsmall : q < 2100) :
    n.factorization q = 1 := by
  have hpos := hq.factorization_pos_of_dvd hn.2.ne' hqn
  have hle : ¬ 2 ≤ n.factorization q := fun h =>
    (not_le_of_gt hsmall) (hfloor q ((hspec q).mpr
      ⟨hq, hq2, (hq.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩))
  omega

private theorem small_prime_candidates {p : ℕ} (hlo : 2100 ≤ p) (hhi : p < 4200)
    (hp : p.Prime) (hd : p + 1 ∣ 2 ^ 12 * 31 * 223 * 607) : p = 3967 := by
  have hgroup : p + 1 ∣ 2 ^ 12 * ((31 * 223) * 607) := by
    simpa only [mul_assoc] using hd
  obtain ⟨a, b, ha, hb, he⟩ := exists_dvd_and_dvd_of_dvd_mul hgroup
  obtain ⟨t, ht, rfl⟩ := ((Nat.dvd_prime_pow Nat.prime_two).mp ha)
  obtain ⟨c, w, hc, hw, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hb
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hc
  have hpValue : p = 2 ^ t * (u * v * w) - 1 := by omega
  subst p
  have hU := (by norm_num : Nat.Prime 31).eq_one_or_self_of_dvd u hu
  have hV := (by norm_num : Nat.Prime 223).eq_one_or_self_of_dvd v hv
  have hW := (by norm_num : Nat.Prime 607).eq_one_or_self_of_dvd w hw
  rcases hU with rfl | rfl <;> rcases hV with rfl | rfl <;> rcases hW with rfl | rfl <;>
    interval_cases t <;> norm_num at hlo <;> norm_num at hhi <;> norm_num at hp
  rfl

private theorem odd_small_prime {n p : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hspec : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hlarge : ∀ r ∈ S, 2100 ≤ r)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n)
    (h223 : 223 ∣ n) (h607 : 607 ∣ n)
    (hps : p ∈ S) (hpSmall : p < 4200) (hodd : Odd (n.factorization p)) :
    p = 3967 := by
  have hn0 : n ≠ 0 := hn.2.ne'
  obtain ⟨hp, hp2, hpSq⟩ := (hspec p).mp hps
  have hpLarge := hlarge p hps
  have hpm := Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p two_ne_zero).trans hpSq, hn0⟩
  have hplus : p + 1 ∣ 1 + p ^ n.factorization p := by
    simpa only [one_pow, add_comm] using hodd.nat_add_dvd_pow_add_pow 1 p
  have htotal : p + 1 ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact hplus.trans (Finset.dvd_prod_of_mem _ hpm)
  have hexclude {q u : ℕ} (hq : q.Prime) (hqu : q ∣ 1 + u)
      (hq2 : q ≠ 2) (hqn : q ∣ n) (hqsmall : q < 2100)
      (hu : u.Prime) (hun : u ∣ n) (huSmall : u < 2100) (hu2 : u ≠ 2) :
      ¬ q ∣ p + 1 := by
    intro hd
    have hue := factorization_one_of_small hn hspec hlarge hu hu2 hun huSmall
    have hqe := factorization_one_of_small hn hspec hlarge hq hq2 hqn hqsmall
    have hum := Nat.mem_primeFactors.mpr ⟨hu, hun, hn0⟩
    have hs := two_suppliers hn hpm hum (by omega) (hd.trans hplus)
      (by simpa only [hue, pow_one] using hqu)
    have hsq := ((odd_prime_coprime_two hq hq2).pow_left 2).dvd_of_dvd_mul_left hs
    have hbad := (hq.pow_dvd_iff_le_factorization hn0).mp hsq
    omega
  have h3no := hexclude Nat.prime_three (show 3 ∣ 1 + 5 by decide) (by decide) h3
    (by decide) Nat.prime_five h5 (by decide) (by decide)
  have h5no := hexclude Nat.prime_five (show 5 ∣ 1 + 19 by decide) (by decide) h5
    (by decide) (by norm_num) h19 (by decide) (by decide)
  have h7no := hexclude (by norm_num : Nat.Prime 7) (show 7 ∣ 1 + 223 by decide) (by decide)
    h7 (by decide) (by norm_num) h223 (by decide) (by decide)
  have h19no := hexclude (by norm_num : Nat.Prime 19) (show 19 ∣ 1 + 607 by decide) (by decide)
    h19 (by decide) (by norm_num) h607 (by decide) (by decide)
  have hM : (2 ^ 12 * 31 * 223 * 607 : ℕ).factorization =
      Finsupp.single 2 12 + Finsupp.single 31 1 + Finsupp.single 223 1 + Finsupp.single 607 1 := by
    rw [Nat.factorization_mul (by decide) (by decide), Nat.factorization_mul (by decide) (by decide),
      Nat.factorization_mul (by decide) (by decide), Nat.factorization_pow, Nat.prime_two.factorization,
      (by norm_num : Nat.Prime 31).factorization, (by norm_num : Nat.Prime 223).factorization,
      (by norm_num : Nat.Prime 607).factorization]
    simp
  have hcert : p + 1 ∣ 2 ^ 12 * 31 * 223 * 607 := by
    apply (Nat.factorization_prime_le_iff_dvd (by omega) (by decide)).mp
    intro q hq
    rw [hM]
    by_cases he : (p + 1).factorization q = 0
    · simp [he]
    by_cases hq2 : q = 2
    · subst q
      have hval : (p + 1).factorization 2 ≤ 12 := by
        by_contra! hbad
        have hdiv := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr
          (Nat.succ_le_of_lt hbad)
        have hupper : p + 1 < 2 ^ 13 := (Nat.succ_le_of_lt hpSmall).trans_lt (by decide)
        exact hupper.not_ge (Nat.le_of_dvd (Nat.succ_pos p) hdiv)
      simpa using hval
    have hqd : q ∣ p + 1 := Nat.dvd_of_factorization_pos he
    have hqn := (odd_prime_coprime_two hq hq2).dvd_of_dvd_mul_left (hqd.trans htotal)
    have h2d : 2 ∣ p + 1 := even_iff_two_dvd.mp ((hp.odd_of_ne_two hp2).add_odd odd_one)
    have hqle := Nat.le_of_dvd (Nat.succ_pos p)
      (Nat.Prime.dvd_mul_of_dvd_ne hq2 hq Nat.prime_two hqd h2d)
    have hqle' : q * 2 ≤ 2100 * 2 := hqle.trans (Nat.succ_le_of_lt hpSmall)
    have hqSmall : q < 2100 :=
      lt_of_le_of_ne (Nat.le_of_mul_le_mul_right hqle' (by decide))
        (fun h => (by norm_num : ¬ Nat.Prime 2100) (h ▸ hq))
    have hqfac : (p + 1).factorization q ≤ 1 := by
      have hqnFac := factorization_one_of_small hn hspec hlarge hq hq2 hqn hqSmall
      have hle := (Nat.factorization_le_iff_dvd (Nat.succ_ne_zero p)
        (mul_ne_zero (by decide : (2 : ℕ) ≠ 0) hn0)).mpr htotal q
      rw [Nat.factorization_mul (by decide) hn0, Finsupp.add_apply, Nat.prime_two.factorization,
        Finsupp.single_eq_of_ne hq2, zero_add, hqnFac] at hle
      exact hle
    rcases hsmall q hq hqn hqSmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hq2 rfl).elim
    · exact (h3no hqd).elim
    · exact (h5no hqd).elim
    · exact (h7no hqd).elim
    · exact (h19no hqd).elim
    all_goals simpa using hqfac
  exact small_prime_candidates hpLarge hpSmall hp hcert

private theorem singleton_of_3967 {T : Finset ℕ} (hmem : 3967 ∈ T)
    (hminimal : ∀ r ∈ T, (∏ q ∈ T.erase r, (1 + 5 / (q : ℚ))) ≤ 5001 / 5000) :
    T = {3967} := by
  ext r
  simp only [Finset.mem_singleton]
  constructor
  · intro hr
    by_contra! hne
    have hsub : ({3967} : Finset ℕ) ⊆ T.erase r :=
      Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hne.symm, hmem⟩)
    have hprod := Finset.prod_le_prod_of_subset_of_one_le (f := fun q : ℕ => 1 + 5 / (q : ℚ)) hsub
      (fun q _ => by positivity) (fun q _ _ => by
        have h : (0 : ℚ) ≤ 5 / (q : ℚ) := by positivity
        linarith)
    rw [Finset.prod_singleton] at hprod
    have hbound := hprod.trans (hminimal r hr)
    norm_num at hbound
  · rintro rfl
    exact hmem

def H1 : Prop :=
  ∀ T : Finset ℕ, (5001/5000 < ∏ q ∈ T, (1+5/(q:ℚ))) ∧
      (∀ r ∈ T, (∏ q ∈ T.erase r, (1+5/(q:ℚ))) ≤ 5001/5000) →
    ∀ p ∈ T, ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    T ⊆ S → p = 3967 → T = {3967} → Odd (n.factorization p) →
    min (padicValNat 2 n) (n.factorization p) ≤ L

def H2 : Prop :=
  ∀ T : Finset ℕ, (5001/5000 < ∏ q ∈ T, (1+5/(q:ℚ))) ∧
      (∀ r ∈ T, (∏ q ∈ T.erase r, (1+5/(q:ℚ))) ≤ 5001/5000) →
    ∀ p ∈ T, ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    T ⊆ S → (4200 ≤ p ∨ Even (n.factorization p)) →
    min (padicValNat 2 n) (n.factorization p) ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R3.H1 := by
  intro smallOdd remaining T hminimal p hpT
  obtain ⟨A, hA⟩ := smallOdd T hminimal p hpT
  obtain ⟨B, hB⟩ := remaining T hminimal p hpT
  refine ⟨max A B, ?_⟩
  intro n hn hns S hspec hfloor hratio h4 h3 h5 h7 h19 hsuperset h16 h64 h31
    hsmall h223 h607 h48 hthick hTS
  have finish (h : 4200 ≤ p ∨ Even (n.factorization p)) :
      min (padicValNat 2 n) (n.factorization p) ≤ max A B :=
    (hB n hn hns S hspec hfloor hratio h4 h3 h5 h7 h19 hsuperset h16 h64 h31
      hsmall h223 h607 h48 hthick hTS h).trans (le_max_right A B)
  by_cases hp : p < 4200
  · rcases Nat.even_or_odd (n.factorization p) with heven | hodd
    · exact finish (Or.inr heven)
    · have hlarge := repeated_floor (fun q hq => (hfloor q hq).2) hratio
      have hpEq := odd_small_prime hn hspec hlarge hsmall h3 h5 h7 h19 h223 h607
        (hTS hpT) hp hodd
      have hT := singleton_of_3967 (hpEq ▸ hpT) hminimal.2
      exact (hA n hn hns S hspec hfloor hratio h4 h3 h5 h7 h19 hsuperset h16 h64 h31
        hsmall h223 h607 h48 hthick hTS hpEq hT hodd).trans (le_max_left A B)
  · exact finish (Or.inl (Nat.le_of_not_gt hp))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R3_H1_R1
