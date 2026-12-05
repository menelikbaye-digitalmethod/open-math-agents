import OMAStatements.S_oeis_a161894

/-! Proof of oeis-a161894: every record highly composite number c(n), n > 1, has
non-increasing exponents with two equal consecutive positive exponents. -/

namespace OMA.Aux161894

open OMA.S_oeis_a161894

lemma card_divisors_pp {p : ℕ} (hp : p.Prime) (k : ℕ) : (p ^ k).divisors.card = k + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

lemma card_divisors_pp2 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (x y : ℕ) :
    (p ^ x * q ^ y).divisors.card = (x + 1) * (y + 1) := by
  rw [Nat.Coprime.card_divisors_mul (Nat.coprime_pow_primes _ _ hp hq hpq),
    card_divisors_pp hp, card_divisors_pp hq]

lemma card_divisors_pp3 {p q t : ℕ} (hp : p.Prime) (hq : q.Prime) (ht : t.Prime) (hpq : p ≠ q)
    (hpt : p ≠ t) (hqt : q ≠ t) (x y : ℕ) :
    (p ^ x * q ^ y * t).divisors.card = (x + 1) * (y + 1) * 2 := by
  have h1 : Nat.Coprime (p ^ x * q ^ y) t := by
    apply Nat.Coprime.mul_left
    · exact Nat.Coprime.pow_left _ ((Nat.coprime_primes hp ht).2 hpt)
    · exact Nat.Coprime.pow_left _ ((Nat.coprime_primes hq ht).2 hqt)
  rw [Nat.Coprime.card_divisors_mul h1, card_divisors_pp2 hp hq hpq, Nat.Prime.divisors ht,
    Finset.card_pair ht.one_lt.ne]

lemma not_hc_of_replace {c A X Y : ℕ} (hc : IsHighlyComposite c) (hcAX : c = A * X)
    (hAX : Nat.Coprime A X) (hAY : Nat.Coprime A Y) (hY : 0 < Y) (hYX : Y < X)
    (hτ : X.divisors.card ≤ Y.divisors.card) : False := by
  obtain ⟨hc0, hc⟩ := hc
  have hA : 0 < A := by
    rcases Nat.eq_zero_or_pos A with h | h
    · subst h; simp at hcAX; omega
    · exact h
  have h1 := hc (A * Y) (Nat.mul_pos hA hY) (by rw [hcAX]; exact Nat.mul_lt_mul_of_pos_left hYX hA)
  rw [Nat.Coprime.card_divisors_mul hAY, hcAX, Nat.Coprime.card_divisors_mul hAX] at h1
  have := Nat.mul_le_mul_left A.divisors.card hτ
  omega

/-- Split off the parts of `c` at two distinct primes. -/
lemma decomp2 {c r s : ℕ} (hc : c ≠ 0) (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s) :
    ∃ A, c = A * (r ^ c.factorization r * s ^ c.factorization s) ∧ Nat.Coprime r A ∧
      Nat.Coprime s A ∧ A ∣ c := by
  set d := c / r ^ c.factorization r with hd
  have hd0 : d ≠ 0 := by
    intro h
    have := Nat.ordProj_mul_ordCompl_eq_self c r
    rw [← hd, h, mul_zero] at this
    exact hc this.symm
  have hds : d.factorization s = c.factorization s := by
    rw [hd, Nat.factorization_ordCompl]
    exact Finsupp.erase_ne hrs.symm
  refine ⟨d / s ^ d.factorization s, ?_, ?_, ?_, ?_⟩
  · have e1 := Nat.ordProj_mul_ordCompl_eq_self c r
    have e2 := Nat.ordProj_mul_ordCompl_eq_self d s
    rw [← hd] at e1
    conv_lhs => rw [← e1, ← e2]
    rw [hds]
    ring
  · exact Nat.Coprime.coprime_dvd_right (Nat.ordCompl_dvd d s) (Nat.coprime_ordCompl hr hc)
  · exact Nat.coprime_ordCompl hs hd0
  · exact (Nat.ordCompl_dvd d s).trans (Nat.ordCompl_dvd c r)

lemma decomp1 {c r : ℕ} (hc : c ≠ 0) (hr : r.Prime) :
    ∃ A, c = A * r ^ c.factorization r ∧ Nat.Coprime r A ∧ A ∣ c := by
  refine ⟨c / r ^ c.factorization r, ?_, Nat.coprime_ordCompl hr hc, Nat.ordCompl_dvd c r⟩
  have := Nat.ordProj_mul_ordCompl_eq_self c r
  rw [mul_comm] at this
  exact this.symm

/-- Exponents of a highly composite number are non-increasing along the primes. -/
lemma fact_anti {c p q : ℕ} (hc : IsHighlyComposite c) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) : c.factorization q ≤ c.factorization p := by
  by_contra h
  push Not at h
  have hc0 : c ≠ 0 := hc.1.ne'
  obtain ⟨A, hcA, hpA, hqA, -⟩ := decomp2 hc0 hp hq hpq.ne
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt h
  set a := c.factorization p
  set b := c.factorization q
  have hcop : ∀ x y : ℕ, Nat.Coprime A (p ^ x * q ^ y) := fun x y =>
    Nat.Coprime.mul_right (Nat.Coprime.pow_right _ hpA.symm) (Nat.Coprime.pow_right _ hqA.symm)
  apply not_hc_of_replace hc hcA (hcop a b) (hcop b a) (Y := p ^ b * q ^ a)
  · exact Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
  · rw [hd]
    have h1 : p ^ (d + 1) < q ^ (d + 1) := Nat.pow_lt_pow_left hpq (by omega)
    have h2 : 0 < p ^ a * q ^ a := Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
    calc p ^ (a + d + 1) * q ^ a = (p ^ a * q ^ a) * p ^ (d + 1) := by ring
      _ < (p ^ a * q ^ a) * q ^ (d + 1) := Nat.mul_lt_mul_of_pos_left h1 h2
      _ = p ^ a * q ^ (a + d + 1) := by ring
  · rw [card_divisors_pp2 hp hq hpq.ne, card_divisors_pp2 hp hq hpq.ne, mul_comm]


lemma pr_mono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma pr_next {i q : ℕ} (hq : q.Prime) (h : Nat.nth Nat.Prime i < q) :
    Nat.nth Nat.Prime (i + 1) ≤ q := by
  have hc := Nat.nth_count hq
  rw [← hc] at h ⊢
  exact pr_mono.monotone (pr_mono.lt_iff_lt.1 h)

lemma pr_bertrand (i : ℕ) : Nat.nth Nat.Prime (i + 1) ≤ 2 * Nat.nth Nat.Prime i := by
  obtain ⟨q, hq, h1, h2⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (Nat.nth Nat.Prime i) (Nat.prime_nth_prime i).ne_zero
  exact (pr_next hq h1).trans h2

lemma hc_structure {m : ℕ} (hm : IsHighlyComposite m) (h2 : 2 ≤ m) :
    ∃ L, (∀ i, i ≤ L → 0 < m.factorization (Nat.nth Nat.Prime i)) ∧
      (∀ i, L < i → m.factorization (Nat.nth Nat.Prime i) = 0) ∧
      m.primeFactors = (Finset.range (L + 1)).image (Nat.nth Nat.Prime) := by
  classical
  have hm0 : m ≠ 0 := by omega
  have hbd : ∀ i, 0 < m.factorization (Nat.nth Nat.Prime i) → i ≤ m := by
    intro i hi
    have hdvd : Nat.nth Nat.Prime i ∣ m := Nat.dvd_of_factorization_pos hi.ne'
    exact (pr_mono.id_le i).trans (Nat.le_of_dvd (by omega) hdvd)
  obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  have hfq : 0 < m.factorization (Nat.nth Nat.Prime (Nat.count Nat.Prime q)) := by
    rw [Nat.nth_count hq]; exact hq.factorization_pos_of_dvd hm0 hqm
  refine ⟨Nat.findGreatest (fun i => 0 < m.factorization (Nat.nth Nat.Prime i)) m, ?_⟩
  set L := Nat.findGreatest (fun i => 0 < m.factorization (Nat.nth Nat.Prime i)) m with hLdef
  have hL : 0 < m.factorization (Nat.nth Nat.Prime L) := Nat.findGreatest_spec (P := fun i => 0 < m.factorization (Nat.nth Nat.Prime i)) (hbd _ hfq) hfq
  have hgt : ∀ i, L < i → m.factorization (Nat.nth Nat.Prime i) = 0 := by
    intro i hi
    by_contra h
    have hpos := Nat.pos_of_ne_zero h
    have := Nat.le_findGreatest (P := fun i => 0 < m.factorization (Nat.nth Nat.Prime i)) (hbd i hpos) hpos
    omega
  have hle : ∀ i, i ≤ L → 0 < m.factorization (Nat.nth Nat.Prime i) := by
    intro i hi
    rcases hi.lt_or_eq with h | h
    · exact lt_of_lt_of_le hL
        (fact_anti hm (Nat.prime_nth_prime _) (Nat.prime_nth_prime _) (pr_mono h))
    · rw [h]; exact hL
  refine ⟨hle, hgt, ?_⟩
  ext q
  simp only [Nat.mem_primeFactors, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨hq, hqm, -⟩
    refine ⟨Nat.count Nat.Prime q, ?_, Nat.nth_count hq⟩
    by_contra hc
    have := hgt (Nat.count Nat.Prime q) (by omega)
    rw [Nat.nth_count hq] at this
    exact absurd this (hq.factorization_pos_of_dvd hm0 hqm).ne'
  · rintro ⟨i, hi, rfl⟩
    exact ⟨Nat.prime_nth_prime i, Nat.dvd_of_factorization_pos (hle i (by omega)).ne', hm0⟩

lemma exp_bound {m r q : ℕ} (hm : IsHighlyComposite m) (hr : r.Prime) (hq : q.Prime)
    (hqm : ¬ q ∣ m) : m.factorization r < 2 * q := by
  by_contra h
  push Not at h
  have hm0 : m ≠ 0 := hm.1.ne'
  have hrq : r ≠ q := by
    rintro rfl
    exact hqm (Nat.dvd_of_factorization_pos (by have := hr.two_le; omega))
  obtain ⟨A, hmA, hrA, hAm⟩ := decomp1 hm0 hr
  set e := m.factorization r with he
  have hAq : Nat.Coprime A q :=
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hq).2 (fun h => hqm (h.trans hAm)))
  apply not_hc_of_replace hm hmA (Nat.Coprime.pow_right _ hrA.symm)
    (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ hrA.symm) hAq) (Y := r ^ (e - q) * q)
  · exact Nat.mul_pos (pow_pos hr.pos _) hq.pos
  · have h1 : q < r ^ q := Nat.lt_pow_self hr.one_lt
    calc r ^ (e - q) * q < r ^ (e - q) * r ^ q := Nat.mul_lt_mul_of_pos_left h1 (pow_pos hr.pos _)
      _ = r ^ e := by rw [← pow_add]; congr 1; omega
  · rw [card_divisors_pp hr, Nat.Coprime.card_divisors_mul
      (Nat.Coprime.pow_left _ ((Nat.coprime_primes hr hq).2 hrq)), card_divisors_pp hr,
      Nat.Prime.divisors hq, Finset.card_pair hq.one_lt.ne]
    omega

lemma hc_le {m K : ℕ} (hm : IsHighlyComposite m) (hK : m.primeFactors.card < K) :
    m ≤ (Nat.nth Nat.Prime K ^ (2 * Nat.nth Nat.Prime K)) ^ K := by
  have hP : 2 ≤ Nat.nth Nat.Prime K := (Nat.prime_nth_prime K).two_le
  rcases Nat.lt_or_ge m 2 with h | h
  · have : 1 ≤ (Nat.nth Nat.Prime K ^ (2 * Nat.nth Nat.Prime K)) ^ K :=
      Nat.one_le_pow _ _ (pow_pos (by omega) _)
    omega
  obtain ⟨L, hle, hgt, hpf⟩ := hc_structure hm h
  have hcard : m.primeFactors.card = L + 1 := by
    rw [hpf, Finset.card_image_of_injective _ pr_mono.injective, Finset.card_range]
  have hm0 : m ≠ 0 := by omega
  have hQ : ¬ Nat.nth Nat.Prime (L + 1) ∣ m := by
    intro hd
    have := (Nat.prime_nth_prime (L + 1)).factorization_pos_of_dvd hm0 hd
    rw [hgt (L + 1) (by omega)] at this
    exact lt_irrefl _ this
  have hQP : Nat.nth Nat.Prime (L + 1) ≤ Nat.nth Nat.Prime K := pr_mono.monotone (by omega)
  have heq := Nat.prod_factorization_pow_eq_self hm0
  rw [Finsupp.prod, Nat.support_factorization] at heq
  calc m = ∏ r ∈ m.primeFactors, r ^ m.factorization r := heq.symm
    _ ≤ ∏ r ∈ m.primeFactors, Nat.nth Nat.Prime K ^ (2 * Nat.nth Nat.Prime K) := by
        apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        intro r hr
        have hr' := hr
        rw [hpf, Finset.mem_image] at hr'
        obtain ⟨i, hi, rfl⟩ := hr'
        rw [Finset.mem_range] at hi
        have hrK : Nat.nth Nat.Prime i ≤ Nat.nth Nat.Prime K := pr_mono.monotone (by omega)
        have he := exp_bound hm (Nat.prime_nth_prime i) (Nat.prime_nth_prime (L + 1)) hQ
        calc Nat.nth Nat.Prime i ^ m.factorization (Nat.nth Nat.Prime i)
            ≤ Nat.nth Nat.Prime K ^ m.factorization (Nat.nth Nat.Prime i) :=
              Nat.pow_le_pow_left hrK _
          _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    _ = (Nat.nth Nat.Prime K ^ (2 * Nat.nth Nat.Prime K)) ^ m.primeFactors.card :=
        Finset.prod_const _
    _ ≤ _ := Nat.pow_le_pow_right (pow_pos (by omega) _) hK.le

lemma exists_hc (K : ℕ) : ∃ m, IsHighlyComposite m ∧ K ≤ m.primeFactors.card := by
  classical
  have hex : ∃ m : ℕ, (Nat.nth Nat.Prime K ^ (2 * Nat.nth Nat.Prime K)) ^ K + 1 ≤ m.divisors.card :=
    ⟨2 ^ ((Nat.nth Nat.Prime K ^ (2 * Nat.nth Nat.Prime K)) ^ K + 1), by
      rw [card_divisors_pp Nat.prime_two]; omega⟩
  have hmspec := Nat.find_spec hex
  have hm0 : 0 < Nat.find hex := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h] at hmspec; simp at hmspec
    · exact h
  have hhc : IsHighlyComposite (Nat.find hex) := by
    refine ⟨hm0, fun k hk hkm => ?_⟩
    have := Nat.find_min hex hkm
    omega
  refine ⟨Nat.find hex, hhc, ?_⟩
  by_contra hlt
  push Not at hlt
  have h1 := hc_le hhc hlt
  have h2 := Nat.card_divisors_le_self (Nat.find hex)
  omega

lemma card_pf_le (m : ℕ) (hm : m ≠ 0) : m.primeFactors.card + 1 ≤ m := by
  have hsub : m.primeFactors ⊆ Finset.Icc 2 m := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    exact Finset.mem_Icc.2 ⟨hp.1.two_le, Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hp.2.1⟩
  have := Finset.card_le_card hsub
  rw [Nat.card_Icc] at this
  omega

lemma record_unbounded (N : ℕ) : ∃ m, IsRecord m ∧ N < m := by
  classical
  have hex : ∃ m, IsHighlyComposite m ∧ N + 2 ≤ m.primeFactors.card := exists_hc (N + 2)
  obtain ⟨hhc, hK⟩ := Nat.find_spec hex
  have hle := card_pf_le (Nat.find hex) hhc.1.ne'
  refine ⟨Nat.find hex, ⟨by omega, hhc, fun k hk hkhc => ?_⟩, by omega⟩
  have := Nat.find_min hex hk
  by_contra h'
  exact this ⟨hkhc, by omega⟩

lemma record_infinite : (Set.ofPred IsRecord).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨N, hN⟩
  obtain ⟨m, hm, hNm⟩ := record_unbounded N
  have := hN hm
  omega

lemma hc_two : IsHighlyComposite 2 := ⟨by norm_num, fun k hk hk2 => by interval_cases k; decide⟩

lemma hc_six : IsHighlyComposite 6 := ⟨by norm_num, fun k hk hk2 => by interval_cases k <;> decide⟩

lemma hc_sixty : IsHighlyComposite 60 :=
  ⟨by norm_num, fun k hk hk2 => by interval_cases k <;> decide⟩

lemma pf_six : 2 ≤ (Nat.primeFactors 6).card := by
  have : ({2, 3} : Finset ℕ) ⊆ Nat.primeFactors 6 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp [Nat.mem_primeFactors] <;> norm_num
  exact (Finset.card_le_card this).trans' (by decide)

lemma pf_sixty : 3 ≤ (Nat.primeFactors 60).card := by
  have : ({2, 3, 5} : Finset ℕ) ⊆ Nat.primeFactors 60 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> simp [Nat.mem_primeFactors] <;> norm_num
  exact (Finset.card_le_card this).trans' (by decide)


lemma main_aux {c : ℕ} (hrec : IsRecord c) (hc2 : 2 < c) : InA161812 c := by
  obtain ⟨-, hhc, hrecw⟩ := hrec
  have hc0 : c ≠ 0 := by omega
  have anti : ∀ i j : ℕ, i ≤ j →
      c.factorization (Nat.nth Nat.Prime j) ≤ c.factorization (Nat.nth Nat.Prime i) := by
    intro i j hij
    rcases hij.lt_or_eq with h | h
    · exact fact_anti hhc (Nat.prime_nth_prime _) (Nat.prime_nth_prime _) (pr_mono h)
    · rw [h]
  refine ⟨anti, ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨L, hle, hgt, hpf⟩ := hc_structure hhc (by omega)
  have hcard : c.primeFactors.card = L + 1 := by
    rw [hpf, Finset.card_image_of_injective _ pr_mono.injective, Finset.card_range]
  have hstrict : ∀ i, i < L →
      c.factorization (Nat.nth Nat.Prime (i + 1)) < c.factorization (Nat.nth Nat.Prime i) :=
    fun i hi => lt_of_le_of_ne (anti _ _ (by omega)) (hne i (hle _ (by omega)))
  have hω2 : 1 < c.primeFactors.card := by
    have := hrecw 2 hc2 hc_two
    rwa [Nat.Prime.primeFactors Nat.prime_two, Finset.card_singleton] at this
  rcases (show L = 1 ∨ L = 2 ∨ 3 ≤ L by omega) with h1 | h2 | h3
  · subst h1
    have a1 := hle 1 (by omega)
    have a0 := hstrict 0 (by omega)
    rw [Nat.nth_prime_one_eq_three] at a1
    rw [Nat.nth_prime_one_eq_three, Nat.nth_prime_zero_eq_two] at a0
    have d4 : 2 ^ 2 ∣ c := (Nat.prime_two.pow_dvd_iff_le_factorization hc0).2 (by omega)
    have d3 : 3 ^ 1 ∣ c := (Nat.prime_three.pow_dvd_iff_le_factorization hc0).2 (by omega)
    have d12 : 12 ∣ c := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d4 d3
    have hge := Nat.le_of_dvd (by omega) d12
    have := hrecw 6 (by omega) hc_six
    have := pf_six
    omega
  · subst h2
    have a1 := hstrict 1 (by omega)
    have a0 := hstrict 0 (by omega)
    have a2 := hle 2 (by omega)
    rw [Nat.nth_prime_two_eq_five] at a2
    rw [Nat.nth_prime_two_eq_five, Nat.nth_prime_one_eq_three] at a1
    rw [Nat.nth_prime_one_eq_three, Nat.nth_prime_zero_eq_two] at a0
    have d8 : 2 ^ 3 ∣ c := (Nat.prime_two.pow_dvd_iff_le_factorization hc0).2 (by omega)
    have d9 : 3 ^ 2 ∣ c := (Nat.prime_three.pow_dvd_iff_le_factorization hc0).2 (by omega)
    have d72 : 72 ∣ c := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d8 d9
    have hge := Nat.le_of_dvd (by omega) d72
    have := hrecw 60 (by omega) hc_sixty
    have := pf_sixty
    omega
  · obtain ⟨M, rfl⟩ : ∃ M, L = M + 3 := ⟨L - 3, by omega⟩
    have hr := Nat.prime_nth_prime (M + 1)
    have hs := Nat.prime_nth_prime (M + 2)
    have ht := Nat.prime_nth_prime (M + 4)
    have hrs : Nat.nth Nat.Prime (M + 1) ≠ Nat.nth Nat.Prime (M + 2) :=
      (pr_mono (show M + 1 < M + 2 by omega)).ne
    have hrt : Nat.nth Nat.Prime (M + 1) ≠ Nat.nth Nat.Prime (M + 4) :=
      (pr_mono (show M + 1 < M + 4 by omega)).ne
    have hst : Nat.nth Nat.Prime (M + 2) ≠ Nat.nth Nat.Prime (M + 4) :=
      (pr_mono (show M + 2 < M + 4 by omega)).ne
    have htc : ¬ Nat.nth Nat.Prime (M + 4) ∣ c := by
      intro hd
      have := ht.factorization_pos_of_dvd hc0 hd
      rw [hgt (M + 4) (by omega)] at this
      exact lt_irrefl _ this
    have e3 := hle (M + 3) (by omega)
    have e2 : c.factorization (Nat.nth Nat.Prime (M + 3)) <
        c.factorization (Nat.nth Nat.Prime (M + 2)) := hstrict (M + 2) (by omega)
    have e1 : c.factorization (Nat.nth Nat.Prime (M + 2)) <
        c.factorization (Nat.nth Nat.Prime (M + 1)) := hstrict (M + 1) (by omega)
    obtain ⟨A, hcA, hrA, hsA, hAc⟩ := decomp2 hc0 hr hs hrs
    set r := Nat.nth Nat.Prime (M + 1) with hrdef
    set s := Nat.nth Nat.Prime (M + 2) with hsdef
    set t := Nat.nth Nat.Prime (M + 4) with htdef
    set a := c.factorization r with hadef
    set b := c.factorization s with hbdef
    have ha : 3 ≤ a := by omega
    have hb : 2 ≤ b := by omega
    have hAt : Nat.Coprime A t :=
      Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd ht).2 (fun h => htc (h.trans hAc)))
    have hcop : ∀ x y : ℕ, Nat.Coprime A (r ^ x * s ^ y) := fun x y =>
      Nat.Coprime.mul_right (Nat.Coprime.pow_right _ hrA.symm) (Nat.Coprime.pow_right _ hsA.symm)
    have hts : t < r * s := by
      rcases Nat.eq_zero_or_pos M with hM | hM
      · subst hM
        simp only [hrdef, hsdef, htdef, Nat.nth_prime_two_eq_five, Nat.nth_prime_four_eq_eleven]
        norm_num
      · have b1 : t ≤ 2 * Nat.nth Nat.Prime (M + 3) := pr_bertrand (M + 3)
        have b2 : Nat.nth Nat.Prime (M + 3) ≤ 2 * s := pr_bertrand (M + 2)
        have b3 : 5 ≤ r := by
          rw [← Nat.nth_prime_two_eq_five]; exact pr_mono.monotone (by omega)
        have hs2 := hs.two_le
        nlinarith
    apply not_hc_of_replace hhc hcA (hcop a b) (Nat.Coprime.mul_right (hcop (a - 1) (b - 1)) hAt)
      (Y := r ^ (a - 1) * s ^ (b - 1) * t)
    · exact Nat.mul_pos (Nat.mul_pos (pow_pos hr.pos _) (pow_pos hs.pos _)) ht.pos
    · have hpos : 0 < r ^ (a - 1) * s ^ (b - 1) :=
        Nat.mul_pos (pow_pos hr.pos _) (pow_pos hs.pos _)
      calc r ^ (a - 1) * s ^ (b - 1) * t < r ^ (a - 1) * s ^ (b - 1) * (r * s) :=
            Nat.mul_lt_mul_of_pos_left hts hpos
        _ = r ^ (a - 1 + 1) * s ^ (b - 1 + 1) := by ring
        _ = r ^ a * s ^ b := by rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]
    · rw [card_divisors_pp2 hr hs hrs, card_divisors_pp3 hr hs ht hrs hrt hst,
        Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]
      nlinarith

end OMA.Aux161894

open OMA.S_oeis_a161894 in
theorem OMA.solution : type_of% @OMA.S_oeis_a161894.main := by
  intro n hn
  have hinf := OMA.Aux161894.record_infinite
  have hmem := Nat.nth_mem_of_infinite hinf (n - 1)
  have h0 := Nat.nth_mem_of_infinite hinf 0
  have hlt : Nat.nth IsRecord 0 < Nat.nth IsRecord (n - 1) := Nat.nth_strictMono hinf (by omega)
  have h02 := h0.1
  show InA161812 (Nat.nth IsRecord (n - 1))
  exact OMA.Aux161894.main_aux hmem (by omega)

-- The statement statements/oeis-a161894.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
