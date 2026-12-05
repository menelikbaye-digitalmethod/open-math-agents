import OMAStatements.S_oeis_a369040

-- Credit: @Jakeybakeypants

namespace OEISA369040Disproof

open OMA.S_oeis_a369040
open scoped BigOperators

private def modPow (a e m : ℕ) : ℕ :=
  if e = 0 then 1 % m
  else
    let h := modPow a (e / 2) m
    if e % 2 = 0 then (h * h) % m else (((h * h) % m) * a) % m
termination_by e

private lemma modPow_eq (a e m : ℕ) : modPow a e m = a ^ e % m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    unfold modPow
    by_cases he : e = 0
    · simp [he]
    · rw [if_neg he]
      have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he) (by decide)
      rw [ih (e / 2) hlt]
      by_cases hpar : e % 2 = 0
      · rw [if_pos hpar]
        have heq : e = e / 2 + e / 2 := by omega
        conv_rhs => rw [heq, pow_add]
        simp [Nat.mul_mod]
      · rw [if_neg hpar]
        have heq : e = e / 2 + e / 2 + 1 := by omega
        conv_rhs => rw [heq, pow_succ, pow_add]
        simp [Nat.mul_mod]

private lemma prime_dvd_list_prod {p : ℕ} (hp : p.Prime) :
    ∀ {L : List ℕ}, p ∣ L.prod → ∃ q ∈ L, p ∣ q
  | [], h => absurd h hp.not_dvd_one
  | a :: t, h => by
    rw [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with ha | ht
    · exact ⟨a, List.mem_cons_self .., ha⟩
    · obtain ⟨q, hqt, hpq⟩ := prime_dvd_list_prod hp ht
      exact ⟨q, List.mem_cons_of_mem a hqt, hpq⟩

private lemma prime_of_sub_one_le_totient {p : ℕ} (hp2 : 2 ≤ p) (h : p - 1 ≤ Nat.totient p) :
    p.Prime := by
  by_contra hnp
  set d := p.minFac
  have hd_pr : d.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : d ∣ p := Nat.minFac_dvd p
  have hd_lt : d < p := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd_dvd) (fun heq => hnp (heq ▸ hd_pr))
  have hsub : (Finset.range p).filter (Nat.Coprime p) ⊆ (Finset.Ico 1 p).erase d := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_Ico.mpr ⟨?_, hk.1⟩⟩
    · intro hkd
      subst hkd
      have hg : d ∣ Nat.gcd p d := Nat.dvd_gcd hd_dvd dvd_rfl
      rw [hk.2] at hg
      exact hd_pr.not_dvd_one hg
    · by_contra hk0
      have hkeq : k = 0 := by omega
      subst hkeq
      have hcop := hk.2
      simp only [Nat.coprime_zero_right] at hcop
      omega
  have hcard : Nat.totient p ≤ ((Finset.Ico 1 p).erase d).card := by
    rw [Nat.totient_eq_card_coprime]
    exact Finset.card_le_card hsub
  have hd_mem : d ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr ⟨hd_pr.one_le, hd_lt⟩
  rw [Finset.card_erase_of_mem hd_mem, Nat.card_Ico] at hcard
  omega

private lemma prime_of_pratt {p a : ℕ} {L : List (ℕ × ℕ)}
    (hp2 : 2 ≤ p)
    (hprod : (L.map (fun x => x.1 ^ x.2)).prod = p - 1)
    (hprimes : ∀ x ∈ L, x.1.Prime)
    (hpow1 : modPow a (p - 1) p = 1)
    (hpowNe : ∀ x ∈ L, modPow a ((p - 1) / x.1) p ≠ 1) :
    p.Prime := by
  have : NeZero p := ⟨by omega⟩
  have ha1 : (a : ZMod p) ^ (p - 1) = 1 := by
    rw [modPow_eq] at hpow1
    have h1 : ((a ^ (p - 1) % p : ℕ) : ZMod p) = (1 : ZMod p) := by rw [hpow1]; simp
    simpa [ZMod.natCast_mod] using h1
  have hu_ex : ∃ u : (ZMod p)ˣ, (u : ZMod p) = (a : ZMod p) := by
    refine ⟨⟨(a : ZMod p), (a : ZMod p) ^ (p - 2), ?_, ?_⟩, rfl⟩
    · rw [← pow_succ', show p - 2 + 1 = p - 1 by omega, ha1]
    · rw [← pow_succ, show p - 2 + 1 = p - 1 by omega, ha1]
  obtain ⟨u, hu⟩ := hu_ex
  have hu_pow : u ^ (p - 1) = 1 := by
    apply Units.ext
    simpa [hu] using ha1
  have hd_dvd : orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one hu_pow
  have hd_eq : orderOf u = p - 1 := by
    by_contra hne
    have hlt : orderOf u < p - 1 := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd_dvd) hne
    have hq_gt1 : 1 < (p - 1) / orderOf u := by
      have hd_pos : 0 < orderOf u := orderOf_pos u
      have := Nat.mul_div_cancel' hd_dvd
      nlinarith
    set q := ((p - 1) / orderOf u).minFac
    have hq_pr : q.Prime := Nat.minFac_prime (by omega)
    have hq_dvd_quo : q ∣ (p - 1) / orderOf u := Nat.minFac_dvd _
    have hq_dvd_pm1 : q ∣ p - 1 := dvd_trans hq_dvd_quo (Nat.div_dvd_of_dvd hd_dvd)
    have hq_mem : ∃ x ∈ L, x.1 = q := by
      rw [← hprod] at hq_dvd_pm1
      obtain ⟨y, hy, hqy⟩ := prime_dvd_list_prod hq_pr hq_dvd_pm1
      rw [List.mem_map] at hy
      obtain ⟨x, hxL, rfl⟩ := hy
      have hqx : q ∣ x.1 := hq_pr.dvd_of_dvd_pow hqy
      exact ⟨x, hxL, ((Nat.prime_dvd_prime_iff_eq hq_pr (hprimes x hxL)).mp hqx).symm⟩
    obtain ⟨x, hxL, hxq⟩ := hq_mem
    have hord_dvd_div : orderOf u ∣ (p - 1) / x.1 := by
      rw [hxq]
      obtain ⟨c, hc⟩ := hq_dvd_quo
      refine ⟨c, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left hq_pr.pos
      rw [Nat.mul_div_cancel' hq_dvd_pm1]
      symm
      calc q * (orderOf u * c) = orderOf u * (q * c) := by ring
        _ = orderOf u * ((p - 1) / orderOf u) := by rw [← hc]
        _ = p - 1 := Nat.mul_div_cancel' hd_dvd
    have hu_div : u ^ ((p - 1) / x.1) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd_div
    have hmod : a ^ ((p - 1) / x.1) % p = 1 := by
      have hcast : ((a ^ ((p - 1) / x.1) : ℕ) : ZMod p) = (1 : ZMod p) := by
        have := congr_arg Units.val hu_div
        simpa [hu] using this
      have hval := congr_arg ZMod.val hcast
      have : Fact (1 < p) := ⟨by omega⟩
      rw [ZMod.val_natCast, ZMod.val_one] at hval
      exact hval
    have hne1 := hpowNe x hxL
    rw [modPow_eq] at hne1
    exact hne1 hmod
  have hle_tot : p - 1 ≤ Nat.totient p := by
    have hdvd_card : orderOf u ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
    rw [ZMod.card_units_eq_totient, hd_eq] at hdvd_card
    exact Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) hdvd_card
  exact prime_of_sub_one_le_totient hp2 hle_tot

private lemma prime_72980831449 : Nat.Prime 72980831449 := by
  refine prime_of_pratt (a := 13)
    (L := [(2, 3), (3, 2), (7, 1), (19, 2), (37, 2), (293, 1)])
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma prime_r : Nat.Prime 188504318069161 := by
  refine prime_of_pratt (a := 7)
    (L := [(2, 3), (3, 1), (5, 1), (331, 1), (1231, 1), (1277, 1), (3019, 1)])
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma prime_s : Nat.Prime 5311544912858221 := by
  refine prime_of_pratt (a := 2)
    (L := [(2, 2), (3, 1), (5, 1), (1213, 1), (72980831449, 1)])
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_72980831449

private lemma factorization_prod_distinct_primes : ∀ (L : List ℕ), L.Nodup →
    (∀ q ∈ L, q.Prime) → ∀ p ∈ L, L.prod.factorization p = 1
  | [], _, _, _, hp => nomatch hp
  | a :: t, hnd, hpr, p, hpL => by
    simp only [List.nodup_cons] at hnd
    simp only [List.mem_cons] at hpL
    have ha_pr : a.Prime := hpr a (List.mem_cons_self ..)
    have ht_pr : ∀ q ∈ t, q.Prime := fun q hq => hpr q (List.mem_cons_of_mem a hq)
    have ht_ne0 : t.prod ≠ 0 := fun h0 =>
      (ht_pr 0 (List.prod_eq_zero_iff.mp h0)).ne_zero rfl
    rw [List.prod_cons, Nat.factorization_mul ha_pr.ne_zero ht_ne0, Finsupp.add_apply]
    rcases hpL with rfl | hpt
    · have hndvd : ¬ p ∣ t.prod := by
        intro hdvd
        obtain ⟨q, hqt, hpq⟩ := prime_dvd_list_prod ha_pr hdvd
        have hqe := (Nat.prime_dvd_prime_iff_eq ha_pr (ht_pr q hqt)).mp hpq
        exact hnd.1 (hqe ▸ hqt)
      rw [ha_pr.factorization_self, Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
    · have hpne : p ≠ a := fun h => hnd.1 (h ▸ hpt)
      have hndvd : ¬ p ∣ a := fun hdvd =>
        hpne ((Nat.prime_dvd_prime_iff_eq (ht_pr p hpt) ha_pr).mp hdvd)
      rw [Nat.factorization_eq_zero_of_not_dvd hndvd, zero_add]
      exact factorization_prod_distinct_primes t hnd.2 ht_pr p hpt

private lemma deriv_prod_distinct_primes (L : List ℕ) (hnd : L.Nodup)
    (hpr : ∀ p ∈ L, p.Prime) :
    OMA.S_oeis_a369040.deriv L.prod = (L.map (fun p => L.prod / p)).sum := by
  have hne0 : L.prod ≠ 0 := fun h0 =>
    (hpr 0 (List.prod_eq_zero_iff.mp h0)).ne_zero rfl
  have hpf : L.prod.primeFactors = L.toFinset := by
    ext p
    simp only [Nat.mem_primeFactors, List.mem_toFinset]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      obtain ⟨q, hqL, hpq⟩ := prime_dvd_list_prod hp hdvd
      rwa [(Nat.prime_dvd_prime_iff_eq hp (hpr q hqL)).mp hpq]
    · intro hpL
      exact ⟨hpr p hpL, List.dvd_prod hpL, hne0⟩
  unfold OMA.S_oeis_a369040.deriv
  rw [hpf]
  have hsum : ∑ p ∈ L.toFinset, L.prod.factorization p * (L.prod / p) =
      ∑ p ∈ L.toFinset, (L.prod / p) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [factorization_prod_distinct_primes L hnd hpr p (List.mem_toFinset.mp hp), one_mul]
  rw [hsum, List.sum_toFinset _ hnd]

private theorem main_disproof : ¬ (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → f i = f j →
    OMA.S_oeis_a369040.deriv i = OMA.S_oeis_a369040.deriv j ∧ g i = g j) := by
  intro h
  let Li : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 163, 313]
  let Lj : List ℕ := [188504318069161, 5311544912858221]
  have hLi_pr : ∀ p ∈ Li, p.Prime := by
    intro p hp
    simp only [Li, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num
  have hLj_pr : ∀ p ∈ Lj, p.Prime := by
    intro p hp
    simp only [Lj, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_r
    · exact prime_s
  have hdi : OMA.S_oeis_a369040.deriv Li.prod = 5500049230927382 := by
    rw [deriv_prod_distinct_primes Li (by decide) hLi_pr]
    decide +kernel
  have hdj : OMA.S_oeis_a369040.deriv Lj.prod = 5500049230927382 := by
    rw [deriv_prod_distinct_primes Lj (by decide) hLj_pr]
    decide +kernel
  have hfi : f Li.prod = f Lj.prod := by
    unfold f
    rw [if_neg (by decide : Li.prod ≠ 1), if_neg (by decide : Lj.prod ≠ 1), hdi, hdj]
    congr 1
    exact Prod.ext rfl (by decide)
  have hres := (h Li.prod Lj.prod (by decide) (by decide) hfi).2
  unfold g at hres
  rw [hdi, hdj] at hres
  exact absurd hres (by decide)

end OEISA369040Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a369040.main) :=
  OEISA369040Disproof.main_disproof
