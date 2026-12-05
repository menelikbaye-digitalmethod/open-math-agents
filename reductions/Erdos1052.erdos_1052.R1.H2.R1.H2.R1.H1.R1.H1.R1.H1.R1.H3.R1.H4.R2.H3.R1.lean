import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R2

/-! Raising an even base to successive odd prime powers adds a distinct prime
factor at each step. For a simple prime q in these factors, the odd prime divisors
of q + 1 either all belong to the repeated-prime set or supply a simple
prime outside the full seed. Such a simple prime has a unique supplier. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R2_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (setup7)

private lemma quotient_large {x : ℕ} (hx : 4 ≤ x) :
    ∀ m : ℕ, (m + 3) * (x + 1) < x ^ (m + 3) + 1 := by
  intro m
  induction m with
  | zero =>
    simp only [Nat.zero_add]
    nlinarith [Nat.mul_self_le_mul_self hx, Nat.pow_le_pow_left hx 3]
  | succ m ih =>
    rw [show m + 1 + 3 = (m + 3) + 1 by omega, pow_succ]
    nlinarith [Nat.mul_le_mul_right (x ^ (m + 3)) hx]

/-- The old primes in the quotient can account for at most one copy of p. -/
private lemma strict_layer {x p : ℕ} (hx : 4 ≤ x) (he : Even x)
    (hp : p.Prime) (ho : Odd p) :
    (x + 1).primeFactors ⊂ (x ^ p + 1).primeFactors := by
  have hd : x + 1 ∣ x ^ p + 1 := by simpa using ho.nat_add_dvd_pow_add_pow x 1
  obtain ⟨b, hb⟩ := hd
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Nat.primeFactors_mono ⟨b,hb⟩ (by positivity), ?_⟩
  intro eqs
  have hbp : b ∣ p := by
    apply (Nat.factorization_le_iff_dvd hb0 hp.ne_zero).mp
    intro q
    by_cases hq : q ∈ b.primeFactors
    · obtain ⟨hprime, hdq, _⟩ := Nat.mem_primeFactors.mp hq
      have hm := Nat.primeFactors_mono (show b ∣ x ^ p + 1 from hb ▸ dvd_mul_left _ _)
        (by positivity) hq
      rw [← eqs] at hm
      have hdiv := Nat.dvd_of_mem_primeFactors hm
      have hn2 : q ≠ 2 := by
        rintro rfl
        obtain ⟨v, hv⟩ := he
        omega
      have : Fact q.Prime := ⟨hprime⟩
      have hn : ¬ q ∣ x := fun h => hprime.not_dvd_one ((Nat.dvd_add_iff_right h).mpr hdiv)
      have hv := padicValNat.pow_add_pow (hprime.odd_of_ne_two hn2) hdiv hn ho
      rw [one_pow, hb, padicValNat.mul (by omega) hb0] at hv
      simp only [Nat.factorization_def _ hprime]
      omega
    · have hz : b.factorization q = 0 := by
        apply Finsupp.notMem_support_iff.mp
        simpa only [Nat.support_factorization] using hq
      simp [hz]
  have hle := Nat.le_of_dvd hp.pos hbp
  have hodd := Nat.odd_iff.mp ho
  have hpl := hp.two_le
  obtain ⟨m, hm⟩ : ∃ m, p = m + 3 := ⟨p - 3, by omega⟩
  have hbig := quotient_large hx m
  rw [← hm, hb, mul_comm p] at hbig
  nlinarith

private lemma count_layers {x p : ℕ} (hx : 4 ≤ x) (he : Even x)
    (hp : p.Prime) (ho : Odd p) (j : ℕ) :
    j ≤ (x ^ (p ^ j) + 1).primeFactors.card := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have hpos := pow_pos hp.pos j
    have hge := Nat.pow_le_pow_right (by omega : 0 < x) (show 1 ≤ p ^ j by omega)
    rw [pow_one] at hge
    have hlt := Finset.card_lt_card (strict_layer (hx.trans hge) (he.pow_of_ne_zero hpos.ne') hp ho)
    rw [pow_succ p, pow_mul]
    omega

/-- Count the simple primes whose successors have all their odd factors in S. -/
def H1 : Prop :=
  ∀ k p : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    1024 ∣ padicValNat 2 n →
    ∀ t z : ℕ, 10 ≤ k → Odd t → padicValNat 2 n = 2 ^ k * t → z ∈ S →
    z % 3 = 2 → z ∣ Nat.fermatNumber k → 2 ^ (k + 2) ∣ z - 1 →
    p.Prime → p ∣ t → (p % 3 ≠ 2 ∨ ¬ p ∣ 2 ^ padicValNat 2 n + 1) →
    ∀ j : ℕ, p ^ j ∣ t →
    let R := (2 ^ (2 ^ k * p ^ j) + 1 : ℕ).primeFactors
    ((R \ S).filter (fun q => (q + 1).primeFactors ⊆ insert 2 S)).card ≤ B

/-- Count the distinct simple primes outside the full seed supplied by the other successors. -/
def H2 : Prop :=
  ∀ k p : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    1024 ∣ padicValNat 2 n →
    ∀ t z : ℕ, 10 ≤ k → Odd t → padicValNat 2 n = 2 ^ k * t → z ∈ S →
    z % 3 = 2 → z ∣ Nat.fermatNumber k → 2 ^ (k + 2) ∣ z - 1 →
    p.Prime → p ∣ t → (p % 3 ≠ 2 ∨ ¬ p ∣ 2 ^ padicValNat 2 n + 1) →
    ∀ j : ℕ, p ^ j ∣ t →
    let R := (2 ^ (2 ^ k * p ^ j) + 1 : ℕ).primeFactors
    (n.primeFactors.filter (fun r => r ≠ 2 ∧ r ∉ S ∧ r % 3 = 1 ∧
      ¬ r ∣ 2 ^ padicValNat 2 n + 1 ∧ ∃ q ∈ R \ S, r ∣ q + 1)).card ≤ B

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R2.H3 := by
  classical
  intro h1 h2 k p
  obtain ⟨B, hB⟩ := h1 k p
  obtain ⟨C, hC⟩ := h2 k p
  refine ⟨44 + B + C, ?_⟩
  intro n hn hns S hs ha hb h4 h3 h5 h7 h19 hres h16 h64 h31 hsmall h223 h607
    h48 hthick hc2 hc44 hge hw h1024 t z hk ht hat hz hz3 hzf hzd hp hpt hresid
  let j := t.factorization p
  have hj : p ^ j ∣ t := (hp.pow_dvd_iff_le_factorization ht.pos.ne').mpr le_rfl
  let R := (2 ^ (2 ^ k * p ^ j) + 1 : ℕ).primeFactors
  let A := R \ S
  let D := A.filter (fun q => (q + 1).primeFactors ⊆ insert 2 S)
  let T := n.primeFactors.filter (fun r => r ≠ 2 ∧ r ∉ S ∧ r % 3 = 1 ∧
    ¬ r ∣ 2 ^ padicValNat 2 n + 1 ∧ ∃ q ∈ A, r ∣ q + 1)
  have db : D.card ≤ B := hB n hn hns S hs ha hb h4 h3 h5 h7 h19 hres h16 h64 h31 hsmall
    h223 h607 h48 hthick hc2 hc44 hge hw h1024 t z hk ht hat hz hz3 hzf hzd hp hpt hresid j hj
  have tc : T.card ≤ C := hC n hn hns S hs ha hb h4 h3 h5 h7 h19 hres h16 h64 h31 hsmall
    h223 h607 h48 hthick hc2 hc44 hge hw h1024 t z hk ht hat hz hz3 hzf hzd hp hpt hresid j hj
  clear hB hC hns ha hb h4 h3 h7 hres h64 h31 hsmall h223 h607 hthick hc2 hw h1024 hz hz3 hzf hzd hresid
  have hroot : ∀ q ∈ R, q ∣ 2 ^ padicValNat 2 n + 1 := by
    obtain ⟨u, hu⟩ := hj
    have huo := (Nat.odd_mul.mp (hu ▸ ht : Odd (p ^ j * u))).2
    intro q hq
    apply (Nat.dvd_of_mem_primeFactors hq).trans
    rw [hat, hu, ← mul_assoc, pow_mul (2 : ℕ) (2 ^ k * p ^ j)]
    simpa using huo.nat_add_dvd_pow_add_pow (2 ^ (2 ^ k * p ^ j)) 1
  have hpow2 : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self _ (by omega)
  have hn2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  obtain ⟨K, K', P, hP, hK, _, _, E, hm⟩ := setup7 hn hs hn2
  obtain ⟨hchild, hseed, hsingle, hdisj, _⟩ := facts hP hK E
  have inP {q : ℕ} (hq : q ∈ A) : q ∈ P := by
    obtain ⟨hqr,hqs⟩ := Finset.mem_sdiff.mp hq
    have hd := hroot q hqr
    exact hseed q (Nat.prime_of_mem_primeFactors hqr) (by rintro rfl; omega) hqs hd
  have outside {r : ℕ} (hr : r < 2626) : r ∉ S := fun h => (not_le_of_gt hr) (hge r h)
  have five := (hm 5).mpr ⟨by decide, by decide, h5, outside (by decide)⟩
  have nineteen := (hm 19).mpr ⟨by decide, by decide, h19, outside (by decide)⟩
  have qlarge {q : ℕ} (hq : q ∈ R) : 19 < q := by
    have hd := hroot q hq
    have hq2 : q ≠ 2 := by rintro rfl; omega
    obtain ⟨v, hv⟩ := h16
    rw [hv, mul_comm, pow_mul] at hd
    obtain ⟨i, hi⟩ := Nat.pow_pow_add_primeFactors_one_lt (n := 4)
      (Nat.prime_of_mem_primeFactors hq) hq2 hd
    have hpr := (Nat.prime_of_mem_primeFactors hq).two_le
    change q = i * 32 + 1 at hi
    omega
  have next {q : ℕ} (hq : q ∈ A \ D) : ∃ r ∈ T, r ∣ q + 1 := by
    obtain ⟨hqa,hqd⟩ := Finset.mem_sdiff.mp hq
    have bad : ¬ (q + 1).primeFactors ⊆ insert 2 S :=
      fun h => hqd (Finset.mem_filter.mpr ⟨hqa,h⟩)
    obtain ⟨r, hr, hout⟩ := Finset.not_subset.mp bad
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hd := Nat.dvd_of_mem_primeFactors hr
    have hr2 : r ≠ 2 := fun e => hout (e ▸ Finset.mem_insert_self _ _)
    have hrs : r ∉ S := fun h => hout (Finset.mem_insert_of_mem h)
    have hqp := inP hqa
    have hrP := hchild r hrp hr2 hrs q hqp hd
    have hnsd := fun h => hdisj r hrp hr2 hrs h q hqp hd
    have hqbig := qlarge (Finset.mem_sdiff.mp hqa).1
    have hr3 : r % 3 = 1 := by
      by_cases h : r % 3 = 0
      · have er := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hrp).mp
          (Nat.dvd_of_mod_eq_zero h)
        subst r
        have eq := hsingle 3 (by decide) (by decide) (outside (by decide)) q hqp 5 five hd (by decide)
        omega
      by_contra hnot
      have three := hsingle 3 (by decide) (by decide) (outside (by decide)) r hrP 5 five
        (by omega) (by decide)
      subst r
      have eq := hsingle 5 (by decide) (by decide) (outside (by decide)) q hqp 19 nineteen hd (by decide)
      omega
    have hrn := ((hm r).mp hrP).2.2.1
    exact ⟨r, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hrp, hrn, hn.2.ne'⟩,
      hr2, hrs, hr3, hnsd, q, hqa, hd⟩, hd⟩
  have bound : (A \ D).card ≤ T.card := by
    let f (q : ℕ) := if h : q ∈ A \ D then (next h).choose else 0
    have spec {q : ℕ} (h : q ∈ A \ D) : f q ∈ T ∧ f q ∣ q + 1 := by
      simpa only [f, dif_pos h] using (next h).choose_spec
    apply Finset.card_le_card_of_injOn f (fun q h => (spec h).1)
    intro q hq w hw eq
    have hr := Finset.mem_filter.mp (spec hq).1
    exact hsingle (f q) (Nat.prime_of_mem_primeFactors hr.1) hr.2.1 hr.2.2.1
      q (inP (Finset.mem_sdiff.mp hq).1) w (inP (Finset.mem_sdiff.mp hw).1)
      (spec hq).2 (eq ▸ (spec hw).2)
  have hx : 4 ≤ (2 : ℕ) ^ (2 ^ k) := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 1 ≤ k by omega))
  have he := (show Even (2 : ℕ) from even_two).pow_of_ne_zero (show (2 : ℕ) ^ k ≠ 0 by positivity)
  have count := count_layers hx he hp (ht.of_dvd_nat hpt) j
  rw [← pow_mul] at count
  change j ≤ R.card at count
  have first : R.card ≤ A.card + S.card := Finset.card_le_card_sdiff_add_card
  have second : A.card ≤ (A \ D).card + D.card := Finset.card_le_card_sdiff_add_card
  change j ≤ 44 + B + C
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R2_H3_R1
