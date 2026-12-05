import OMAStatements.S_oeis_a378738
import Mathlib

open OMA.S_oeis_a378738

theorem OMA.np_spec (p : ℕ) : (nextPrime p).Prime ∧ p < nextPrime p := by
  have h : {q : ℕ | q.Prime ∧ p < q}.Nonempty := by
    obtain ⟨q, hq1, hq2⟩ := Nat.exists_infinite_primes (p + 1)
    exact ⟨q, hq2, by omega⟩
  exact Nat.sInf_mem h

theorem OMA.np_add_two {p : ℕ} (hp : 3 ≤ p) (hodd : p % 2 = 1) : p + 2 ≤ nextPrime p := by
  obtain ⟨h1, h2⟩ := OMA.np_spec p
  rcases h1.eq_two_or_odd with h | h
  · omega
  · omega

theorem OMA.np_seven : 11 ≤ nextPrime 7 := by
  obtain ⟨h1, h2⟩ := OMA.np_spec 7
  by_contra h
  have h3 : nextPrime 7 = 8 ∨ nextPrime 7 = 9 ∨ nextPrime 7 = 10 := by omega
  rcases h3 with h3 | h3 | h3 <;> rw [h3] at h1 <;> exact absurd h1 (by norm_num)

theorem OMA.pS_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    primeShift (a * b) = primeShift a * primeShift b := by
  unfold primeShift
  rw [Nat.factorization_mul ha hb]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem OMA.pS_prime_pow {q f : ℕ} (hq : q.Prime) : primeShift (q ^ f) = nextPrime q ^ f := by
  unfold primeShift
  rw [hq.factorization_pow]
  exact Finsupp.prod_single_index (pow_zero _)

theorem OMA.pS_one : primeShift 1 = 1 := by
  unfold primeShift
  simp

theorem OMA.pS_two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    primeShift (p * q) = nextPrime p * nextPrime q := by
  rw [OMA.pS_mul hp.ne_zero hq.ne_zero]
  have h1 := OMA.pS_prime_pow (f := 1) hp
  have h2 := OMA.pS_prime_pow (f := 1) hq
  rw [pow_one, pow_one] at h1 h2
  rw [h1, h2]

theorem OMA.geom (r f : ℕ) :
    (∑ i ∈ Finset.range (f + 1), (r + 1) ^ i) * r + 1 = (r + 1) ^ (f + 1) := by
  induction f with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, pow_succ (r + 1) (n + 1)]
    nlinarith [ih]

theorem OMA.Qgen {q c N' N f0 f : ℕ} (hb : q ^ (4 * f0 + 7) ≤ c ^ 7 * N' ^ (4 * f0))
    (hqN : q ≤ N') (hN : N' ≤ N) (hf : f0 ≤ f) :
    q ^ (4 * f + 7) ≤ c ^ 7 * N ^ (4 * f) := by
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le hf
  calc q ^ (4 * (f0 + g) + 7) = q ^ (4 * f0 + 7) * q ^ (4 * g) := by
        rw [← pow_add]; congr 1; ring
    _ ≤ (c ^ 7 * N' ^ (4 * f0)) * N' ^ (4 * g) :=
        Nat.mul_le_mul hb (Nat.pow_le_pow_left hqN _)
    _ = c ^ 7 * N' ^ (4 * (f0 + g)) := by
        rw [mul_assoc, ← pow_add]; congr 2; ring
    _ ≤ c ^ 7 * N ^ (4 * (f0 + g)) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN _)

theorem OMA.poly11 (x : ℕ) : (x + 11) ^ 11 ≤ (x + 10) ^ 7 * (x + 13) ^ 4 := by
  have h : (x + 10) ^ 7 * (x + 13) ^ 4 = (x + 11) ^ 11 + (x ^ 10 + 99 * x ^ 9 + 4353 * x ^ 8
      + 111591 * x ^ 7 + 1838508 * x ^ 6 + 20196918 * x ^ 5 + 148068570 * x ^ 4
      + 699934635 * x ^ 3 + 1946976995 * x ^ 2 + 2495329389 * x + 298329389) := by ring
  rw [h]
  exact Nat.le_add_right _ _

theorem OMA.PP {q f : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (hf : 0 < f) :
    ArithmeticFunction.sigma 1 (q ^ f) ^ 7 ≤ (nextPrime q ^ f) ^ 4 * (q ^ f) ^ 3 := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hq]
  have hg := OMA.geom r (g + 1)
  generalize hS : ∑ k ∈ Finset.range (g + 1 + 1), (r + 1) ^ k = S at hg ⊢
  by_cases hsp : r = 4 ∧ g = 0
  · obtain ⟨rfl, rfl⟩ := hsp
    have hS6 : S = 6 := by norm_num at hg; omega
    have hN7 : 5 + 2 ≤ nextPrime 5 := OMA.np_add_two (by norm_num) (by norm_num)
    rw [hS6]
    have h1 : (7 : ℕ) ^ 4 ≤ nextPrime 5 ^ 4 := Nat.pow_le_pow_left hN7 4
    norm_num
    omega
  · have hQ : (r + 1) ^ (4 * (g + 1) + 7) ≤ r ^ 7 * nextPrime (r + 1) ^ (4 * (g + 1)) := by
      have hcase : r = 4 ∨ r = 6 ∨ 10 ≤ r := by
        by_contra hc
        push_neg at hc
        have h4 : r = 5 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by omega
        rcases h4 with rfl | rfl | rfl | rfl <;> exact absurd hq (by norm_num)
      rcases hcase with rfl | rfl | hr
      · have hg1 : 1 ≤ g := by
          by_contra h
          exact hsp ⟨rfl, by omega⟩
        have hN7 : 5 + 2 ≤ nextPrime 5 := OMA.np_add_two (by norm_num) (by norm_num)
        exact OMA.Qgen (q := 4 + 1) (c := 4) (N' := 7) (f0 := 2) (by norm_num) (by norm_num)
          hN7 (by omega)
      · exact OMA.Qgen (q := 6 + 1) (c := 6) (N' := 11) (f0 := 1) (by norm_num) (by norm_num)
          OMA.np_seven (by omega)
      · have hNq : r + 1 + 2 ≤ nextPrime (r + 1) :=
          OMA.np_add_two (by omega) (by rcases hq.eq_two_or_odd with h | h <;> omega)
        obtain ⟨x, rfl⟩ : ∃ x, r = x + 10 := ⟨r - 10, by omega⟩
        refine OMA.Qgen (q := x + 10 + 1) (c := x + 10) (N' := x + 10 + 1 + 2) (f0 := 1) ?_
          (by omega) hNq (by omega)
        have h11 := OMA.poly11 x
        have e1 : x + 10 + 1 = x + 11 := by omega
        have e2 : x + 10 + 1 + 2 = x + 13 := by omega
        rw [e2, e1]
        exact h11
    have h1 : S * r < (r + 1) ^ (g + 1 + 1) := by omega
    have h2 : (S * r) ^ 7 < ((r + 1) ^ (g + 1 + 1)) ^ 7 := Nat.pow_lt_pow_left h1 (by norm_num)
    have h3 : ((r + 1) ^ (g + 1 + 1)) ^ 7
        = (r + 1) ^ (4 * (g + 1) + 7) * (r + 1) ^ (3 * (g + 1)) := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    have h4 : r ^ 7 * S ^ 7
        < r ^ 7 * (nextPrime (r + 1) ^ (4 * (g + 1)) * (r + 1) ^ (3 * (g + 1))) := by
      calc r ^ 7 * S ^ 7 = (S * r) ^ 7 := by ring
        _ < ((r + 1) ^ (g + 1 + 1)) ^ 7 := h2
        _ = (r + 1) ^ (4 * (g + 1) + 7) * (r + 1) ^ (3 * (g + 1)) := h3
        _ ≤ (r ^ 7 * nextPrime (r + 1) ^ (4 * (g + 1))) * (r + 1) ^ (3 * (g + 1)) :=
            Nat.mul_le_mul_right _ hQ
        _ = r ^ 7 * (nextPrime (r + 1) ^ (4 * (g + 1)) * (r + 1) ^ (3 * (g + 1))) := by ring
    have h5 := Nat.lt_of_mul_lt_mul_left h4
    calc S ^ 7 ≤ nextPrime (r + 1) ^ (4 * (g + 1)) * (r + 1) ^ (3 * (g + 1)) := h5.le
      _ = (nextPrime (r + 1) ^ (g + 1)) ^ 4 * ((r + 1) ^ (g + 1)) ^ 3 := by
          rw [← pow_mul, ← pow_mul]; congr 2 <;> ring

theorem OMA.lemM (t : ℕ) : Nat.Coprime t 6 →
    ArithmeticFunction.sigma 1 t ^ 7 ≤ primeShift t ^ 4 * t ^ 3 := by
  refine Nat.recOnPosPrimePosCoprime ?_ ?_ ?_ ?_ t
  · intro q f hq hf hc
    have hcq : Nat.Coprime q 6 := Nat.Coprime.coprime_dvd_left (dvd_pow_self q hf.ne') hc
    have hq2 : q ≠ 2 := by rintro rfl; exact absurd hcq (by decide)
    have hq3 : q ≠ 3 := by rintro rfl; exact absurd hcq (by decide)
    have hq4 : q ≠ 4 := by rintro rfl; exact absurd hq (by norm_num)
    have hq5 : 5 ≤ q := by have := hq.two_le; omega
    rw [OMA.pS_prime_pow hq]
    exact OMA.PP hq hq5 hf
  · intro hc
    exact absurd hc (by decide)
  · intro _
    rw [OMA.pS_one, ArithmeticFunction.isMultiplicative_sigma.map_one]
    norm_num
  · intro a b ha hb hab iha ihb hc
    have hca : Nat.Coprime a 6 := Nat.Coprime.coprime_dvd_left (Dvd.intro _ rfl) hc
    have hcb : Nat.Coprime b 6 := Nat.Coprime.coprime_dvd_left (Dvd.intro_left _ rfl) hc
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hab,
      OMA.pS_mul (by omega) (by omega)]
    have h1 := iha hca
    have h2 := ihb hcb
    calc (ArithmeticFunction.sigma 1 a * ArithmeticFunction.sigma 1 b) ^ 7
        = ArithmeticFunction.sigma 1 a ^ 7 * ArithmeticFunction.sigma 1 b ^ 7 := mul_pow _ _ _
      _ ≤ (primeShift a ^ 4 * a ^ 3) * (primeShift b ^ 4 * b ^ 3) := Nat.mul_le_mul h1 h2
      _ = (primeShift a * primeShift b) ^ 4 * (a * b) ^ 3 := by ring

theorem OMA.claimC {k : ℕ} (hodd : k % 2 = 1) (h3 : 3 ∣ k)
    (hab : 2 * k < ArithmeticFunction.sigma 1 k) : 2 * (k / 3) < primeShift (k / 3) := by
  have hk0 : k ≠ 0 := by omega
  obtain ⟨e, t, ht, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk0 3 (by norm_num)
  have he : e ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at h3
    exact ht h3
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  have ht0 : t ≠ 0 := by rintro rfl; simp at hk0
  have ht2 : ¬ 2 ∣ t := by
    intro h
    have : 2 ∣ 3 ^ (e' + 1) * t := Dvd.dvd.mul_left h _
    omega
  have hct : Nat.Coprime t 6 := by
    have h2 : Nat.Coprime t 2 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 ht2).symm
    have h3' : Nat.Coprime t 3 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 ht).symm
    exact Nat.Coprime.mul_right h2 h3'
  have hM := OMA.lemM t hct
  have hcop : Nat.Coprime (3 ^ (e' + 1)) t :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 ht)
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
    ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_three] at hab
  have hg : (∑ i ∈ Finset.range (e' + 1 + 1), 3 ^ i) * 2 + 1 = 3 ^ (e' + 1 + 1) :=
    OMA.geom 2 (e' + 1)
  generalize hS : ∑ i ∈ Finset.range (e' + 1 + 1), 3 ^ i = S at hg hab
  have hk3 : 3 ^ (e' + 1) * t / 3 = 3 ^ e' * t :=
    Nat.div_eq_of_eq_mul_left (by norm_num) (by ring)
  rw [hk3, OMA.pS_mul (pow_ne_zero _ (by norm_num)) ht0, OMA.pS_prime_pow Nat.prime_three]
  have hN3 : 3 + 2 ≤ nextPrime 3 := OMA.np_add_two (by norm_num) (by norm_num)
  generalize ArithmeticFunction.sigma 1 t = s at hab hM
  generalize primeShift t = P at hM ⊢
  generalize nextPrime 3 = N3 at hN3 ⊢
  have e1 : 3 ^ (e' + 1 + 1) = 3 * 3 ^ (e' + 1) := by ring
  have e2 : 2 * (S * s) + s = 3 * (3 ^ (e' + 1) * s) := by
    have : (S * 2 + 1) * s = 3 * 3 ^ (e' + 1) * s := by rw [hg, e1]
    linarith
  have h43 : 4 * t < 3 * s := by
    apply Nat.lt_of_mul_lt_mul_left (a := 3 ^ (e' + 1))
    have e3 : 3 ^ (e' + 1) * (4 * t) = 2 * (2 * (3 ^ (e' + 1) * t)) := by ring
    have e4 : 3 ^ (e' + 1) * (3 * s) = 3 * (3 ^ (e' + 1) * s) := by ring
    rw [e3, e4]
    omega
  rcases Nat.eq_zero_or_pos e' with he0 | he0
  · subst he0
    have hS4 : S = 4 := by norm_num at hg; omega
    subst hS4
    have h32 : 3 * t < 2 * s := by norm_num at hab; omega
    rw [pow_zero, pow_zero, one_mul, one_mul]
    by_contra hcon
    push_neg at hcon
    have b1 : P ^ 4 ≤ (2 * t) ^ 4 := Nat.pow_le_pow_left hcon 4
    have b2 : (3 * t) ^ 7 < (2 * s) ^ 7 := Nat.pow_lt_pow_left h32 (by norm_num)
    have b3 : s ^ 7 ≤ 16 * t ^ 7 := by
      calc s ^ 7 ≤ P ^ 4 * t ^ 3 := hM
        _ ≤ (2 * t) ^ 4 * t ^ 3 := Nat.mul_le_mul_right _ b1
        _ = 16 * t ^ 7 := by ring
    have b4 : (3 * t) ^ 7 = 2187 * t ^ 7 := by ring
    have b5 : (2 * s) ^ 7 = 128 * s ^ 7 := by ring
    rw [b4, b5] at b2
    omega
  · obtain ⟨e'', rfl⟩ : ∃ e'', e' = e'' + 1 := ⟨e' - 1, by omega⟩
    have h65 : 6 * t < 5 * P := by
      by_contra hcon
      push_neg at hcon
      have a1 : (5 * P) ^ 4 ≤ (6 * t) ^ 4 := Nat.pow_le_pow_left hcon 4
      have a2 : (4 * t) ^ 7 < (3 * s) ^ 7 := Nat.pow_lt_pow_left h43 (by norm_num)
      have a3 : 625 * s ^ 7 ≤ 1296 * t ^ 7 := by
        calc 625 * s ^ 7 ≤ 625 * (P ^ 4 * t ^ 3) := Nat.mul_le_mul_left _ hM
          _ = (5 * P) ^ 4 * t ^ 3 := by ring
          _ ≤ (6 * t) ^ 4 * t ^ 3 := Nat.mul_le_mul_right _ a1
          _ = 1296 * t ^ 7 := by ring
      have a4 : (4 * t) ^ 7 = 16384 * t ^ 7 := by ring
      have a5 : (3 * s) ^ 7 = 2187 * s ^ 7 := by ring
      rw [a4, a5] at a2
      omega
    calc 2 * (3 ^ (e'' + 1) * t) = 3 ^ e'' * (6 * t) := by ring
      _ < 3 ^ e'' * (5 * P) := (Nat.mul_lt_mul_left (by positivity)).2 h65
      _ ≤ N3 ^ e'' * (N3 * P) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.mul_le_mul_right _ hN3)
      _ = N3 ^ (e'' + 1) * P := by ring

open Classical in
theorem OMA.keyK {k : ℕ} (h : InSeq k) : primeShift (k / k.minFac) ≤ 2 * (k / k.minFac) := by
  obtain ⟨hk1, ⟨hab, hprim⟩, hlt⟩ := h
  have hkne : k ≠ 1 := by
    rintro rfl
    rw [ArithmeticFunction.isMultiplicative_sigma.map_one] at hab
    omega
  have hmfp : k.minFac.Prime := Nat.minFac_prime hkne
  have hmf : k.minFac ∣ k := Nat.minFac_dvd k
  have hdk : k / k.minFac ∣ k := Nat.div_dvd_of_dvd hmf
  have hdlt : k / k.minFac < k := Nat.div_lt_self (by omega) hmfp.one_lt
  have hdna : NonAbundant (k / k.minFac) := hprim _ (Nat.mem_properDivisors.2 ⟨hdk, hdlt⟩)
  have h65 : A378665 k ≤ k / k.minFac := by
    unfold A378665
    apply Finset.sup_le
    intro x hx
    rw [Finset.mem_filter, Nat.mem_divisors] at hx
    obtain ⟨⟨hxk, _⟩, hxna⟩ := hx
    have hxne : x ≠ k := by
      rintro rfl
      unfold NonAbundant at hxna
      omega
    obtain ⟨c, hc⟩ := hxk
    have hc0 : c ≠ 0 := by rintro rfl; omega
    have hc1 : c ≠ 1 := by rintro rfl; omega
    have hcmf : k.minFac ≤ c := Nat.minFac_le_of_dvd (by omega) (Dvd.intro_left x hc.symm)
    have hxe : x = k / c := by
      rw [hc]
      exact (Nat.mul_div_cancel x (by omega)).symm
    show x ≤ k / k.minFac
    rw [hxe]
    exact Nat.div_le_div_left hcmf hmfp.pos
  by_contra hcon
  push_neg at hcon
  have h64 : k / k.minFac ≤ A378664 k := by
    unfold A378664
    apply le_max_of_le_right
    exact Finset.le_sup (f := id)
      (Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨hdk, by omega⟩, hdna, hcon⟩)
  omega

theorem OMA.abund6 {u : ℕ} (hu : 2 ≤ u) :
    2 * (6 * u) < ArithmeticFunction.sigma 1 (6 * u) := by
  rw [ArithmeticFunction.sigma_one_apply]
  have hsub : ({1, u, 2 * u, 3 * u, 6 * u} : Finset ℕ) ⊆ (6 * u).divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Nat.mem_divisors]
    refine ⟨?_, by omega⟩
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact one_dvd _
    · exact Dvd.intro_left 6 rfl
    · exact ⟨3, by ring⟩
    · exact ⟨2, by ring⟩
    · exact dvd_rfl
  have hsum : ∑ x ∈ ({1, u, 2 * u, 3 * u, 6 * u} : Finset ℕ), x
      = 1 + (u + (2 * u + (3 * u + 6 * u))) := by
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
      Finset.sum_singleton]
    all_goals first
      | rfl
      | (simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
  have h2 : ∑ x ∈ ({1, u, 2 * u, 3 * u, 6 * u} : Finset ℕ), x ≤ ∑ x ∈ (6 * u).divisors, x :=
    Finset.sum_le_sum_of_subset hsub
  rw [hsum] at h2
  omega

theorem OMA.evenCase {k : ℕ} (h2 : 2 ∣ k) (h3 : 3 ∣ k)
    (hab : 2 * k < ArithmeticFunction.sigma 1 k)
    (hprim : ∀ d ∈ k.properDivisors, NonAbundant d) :
    ArithmeticFunction.cardFactors k = 3 := by
  have h6 : 6 ∣ k := by omega
  obtain ⟨t, rfl⟩ := h6
  have ht0 : t ≠ 0 := by rintro rfl; simp at hab
  have ht1 : t ≠ 1 := by
    rintro rfl
    have h12 : ArithmeticFunction.sigma 1 (6 * 1) = 12 := by decide
    rw [h12] at hab
    omega
  have htp : t.Prime := by
    by_contra hnp
    obtain ⟨p, hp, hpt⟩ := Nat.exists_prime_and_dvd ht1
    obtain ⟨u, rfl⟩ := hpt
    have hu0 : u ≠ 0 := by rintro rfl; simp at ht0
    have hu1 : u ≠ 1 := by rintro rfl; rw [mul_one] at hnp; exact hnp hp
    have hu2 : 2 ≤ u := by omega
    have hd : 6 * u ∈ (6 * (p * u)).properDivisors := by
      rw [Nat.mem_properDivisors]
      refine ⟨⟨p, by ring⟩, ?_⟩
      have hp2 : 2 * u ≤ p * u := Nat.mul_le_mul_right u hp.two_le
      omega
    have hna := hprim _ hd
    unfold NonAbundant at hna
    have hA := OMA.abund6 hu2
    omega
  have e : (6 : ℕ) * t = 2 * 3 * t := by norm_num
  rw [e, ArithmeticFunction.cardFactors_mul (by norm_num) ht0,
    ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num),
    ArithmeticFunction.cardFactors_apply_prime Nat.prime_two,
    ArithmeticFunction.cardFactors_apply_prime Nat.prime_three,
    ArithmeticFunction.cardFactors_apply_prime htp]

theorem OMA.sigma_mul_le (m n : ℕ) :
    ArithmeticFunction.sigma 1 (m * n)
      ≤ ArithmeticFunction.sigma 1 m * ArithmeticFunction.sigma 1 n := by
  simp only [ArithmeticFunction.sigma_one_apply]
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_mul_sum, ← Finset.sum_product']
  exact Finset.sum_image_le_of_nonneg (f := fun u => u) (g := fun p : ℕ × ℕ => p.1 * p.2)
    (fun _ _ => Nat.zero_le _)

theorem OMA.sigma_prime {p : ℕ} (hp : p.Prime) : ArithmeticFunction.sigma 1 p = p + 1 := by
  have h := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp
  rw [pow_one] at h
  rw [h, Finset.sum_range_succ, Finset.sum_range_one]
  ring

theorem OMA.class3 {k : ℕ} (hΩ : ArithmeticFunction.cardFactors k = 3) (h3 : ¬ 3 ∣ k)
    (hab : 2 * k < ArithmeticFunction.sigma 1 k) : k = 20 ∨ k = 70 := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hab
  rw [ArithmeticFunction.cardFactors_apply] at hΩ
  obtain ⟨a, b, c, habc⟩ := List.length_eq_three.1 hΩ
  have hprod : a * b * c = k := by
    have h := Nat.prod_primeFactorsList hk0
    rw [habc] at h
    simpa [mul_assoc] using h
  have ha : a.Prime := Nat.prime_of_mem_primeFactorsList (n := k) (by rw [habc]; simp)
  have hb : b.Prime := Nat.prime_of_mem_primeFactorsList (n := k) (by rw [habc]; simp)
  have hc : c.Prime := Nat.prime_of_mem_primeFactorsList (n := k) (by rw [habc]; simp)
  have hs := (Nat.primeFactorsList_sorted k).pairwise
  rw [habc] at hs
  simp at hs
  obtain ⟨⟨hab1, hac1⟩, hbc1⟩ := hs
  clear habc hΩ
  subst hprod
  have ha3 : a ≠ 3 := by rintro rfl; exact h3 ⟨b * c, by ring⟩
  have hb3 : b ≠ 3 := by rintro rfl; exact h3 ⟨a * c, by ring⟩
  have hc3 : c ≠ 3 := by rintro rfl; exact h3 ⟨a * b, by ring⟩
  have ha4 : a ≠ 4 := by rintro rfl; exact absurd ha (by norm_num)
  have hb4 : b ≠ 4 := by rintro rfl; exact absurd hb (by norm_num)
  have hb6 : b ≠ 6 := by rintro rfl; exact absurd hb (by norm_num)
  have hc4 : c ≠ 4 := by rintro rfl; exact absurd hc (by norm_num)
  have hc6 : c ≠ 6 := by rintro rfl; exact absurd hc (by norm_num)
  have hc8 : c ≠ 8 := by rintro rfl; exact absurd hc (by norm_num)
  have ha2 := ha.two_le
  have hb2 := hb.two_le
  have hc2 := hc.two_le
  have hsa := OMA.sigma_prime ha
  have hsb := OMA.sigma_prime hb
  have hsc := OMA.sigma_prime hc
  have hbound : ArithmeticFunction.sigma 1 (a * b * c) ≤ (a + 1) * (b + 1) * (c + 1) := by
    calc ArithmeticFunction.sigma 1 (a * b * c)
        ≤ ArithmeticFunction.sigma 1 (a * b) * ArithmeticFunction.sigma 1 c :=
          OMA.sigma_mul_le _ _
      _ ≤ (ArithmeticFunction.sigma 1 a * ArithmeticFunction.sigma 1 b)
            * ArithmeticFunction.sigma 1 c := Nat.mul_le_mul_right _ (OMA.sigma_mul_le _ _)
      _ = (a + 1) * (b + 1) * (c + 1) := by rw [hsa, hsb, hsc]
  have haeq : a = 2 := by
    by_contra hne
    have ha5 : 5 ≤ a := by omega
    have e1 : 5 * (a + 1) ≤ 6 * a := by omega
    have e2 : 5 * (b + 1) ≤ 6 * b := by omega
    have e3 : 5 * (c + 1) ≤ 6 * c := by omega
    have e4 : (5 * (a + 1)) * (5 * (b + 1)) * (5 * (c + 1)) ≤ (6 * a) * (6 * b) * (6 * c) :=
      Nat.mul_le_mul (Nat.mul_le_mul e1 e2) e3
    have hpos : 0 < a * b * c := by positivity
    nlinarith [e4, hbound, hab, hpos]
  subst haeq
  rcases (by omega : b = 2 ∨ 5 ≤ b) with rfl | hb5
  · have h4 : ArithmeticFunction.sigma 1 (2 * 2) = 7 := by decide
    have hb4' : ArithmeticFunction.sigma 1 (2 * 2 * c) ≤ 7 * (c + 1) := by
      calc ArithmeticFunction.sigma 1 (2 * 2 * c)
          ≤ ArithmeticFunction.sigma 1 (2 * 2) * ArithmeticFunction.sigma 1 c :=
            OMA.sigma_mul_le _ _
        _ = 7 * (c + 1) := by rw [hsc, h4]
    have hceq : c = 2 ∨ c = 5 := by omega
    rcases hceq with rfl | rfl
    · exfalso
      have h8 : ArithmeticFunction.sigma 1 (2 * 2 * 2) = 15 := by decide
      rw [h8] at hab
      omega
    · left; norm_num
  · have hb7 : b < 7 := by
      by_contra h
      push_neg at h
      have h7 : 7 * c ≤ b * c := Nat.mul_le_mul_right c h
      nlinarith [h7, hbound, hab, hbc1]
    have hbeq : b = 5 := by omega
    subst hbeq
    have hceq : c = 5 ∨ c = 7 := by omega
    rcases hceq with rfl | rfl
    · exfalso
      have h50 : ArithmeticFunction.sigma 1 (2 * 5 * 5) = 93 := by decide
      rw [h50] at hab
      omega
    · right; norm_num

theorem OMA.solution : type_of% @OMA.S_oeis_a378738.main := by
  intro k hk
  have hK := OMA.keyK hk
  obtain ⟨hk1, ⟨hab, hprim⟩, hlt⟩ := hk
  constructor
  · intro hΩ
    by_contra h3
    have h2 : 2 < nextPrime 2 := (OMA.np_spec 2).2
    have h5 : 5 + 2 ≤ nextPrime 5 := OMA.np_add_two (by norm_num) (by norm_num)
    have h7 := OMA.np_seven
    rcases OMA.class3 hΩ h3 hab with rfl | rfl
    · have e1 : Nat.minFac 20 = 2 := by norm_num
      rw [e1] at hK
      have e0 : (20 / 2 : ℕ) = 2 * 5 := by norm_num
      have e2 : primeShift (2 * 5) = nextPrime 2 * nextPrime 5 :=
        OMA.pS_two_primes Nat.prime_two (by norm_num)
      rw [e0, e2] at hK
      have e3 : 3 * 7 ≤ nextPrime 2 * nextPrime 5 := Nat.mul_le_mul h2 h5
      omega
    · have e1 : Nat.minFac 70 = 2 := by norm_num
      rw [e1] at hK
      have e0 : (70 / 2 : ℕ) = 5 * 7 := by norm_num
      have e2 : primeShift (5 * 7) = nextPrime 5 * nextPrime 7 :=
        OMA.pS_two_primes (by norm_num) (by norm_num)
      rw [e0, e2] at hK
      have e3 : 7 * 11 ≤ nextPrime 5 * nextPrime 7 := Nat.mul_le_mul h5 h7
      omega
  · intro h3
    by_cases h2 : 2 ∣ k
    · exact OMA.evenCase h2 h3 hab hprim
    · exfalso
      have hk1' : k ≠ 1 := by rintro rfl; omega
      have hmf : k.minFac = 3 := by
        have h1 : k.minFac ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) h3
        have h2' : k.minFac.Prime := Nat.minFac_prime hk1'
        have h4 : k.minFac ≠ 2 := by
          intro h
          exact h2 (h ▸ Nat.minFac_dvd k)
        have h5 := h2'.two_le
        omega
      rw [hmf] at hK
      have hC := OMA.claimC (by omega) h3 hab
      omega
