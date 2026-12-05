import OMAStatements.S_oeis_a353239

/- Proof that OEIS A353239 is a permutation of the positive integers.
Plan (the argument was found with GPT 6.2 Astra, the Lean text is by Claude Code):
1. a candidate always exists (a prime in exactly one of the two prime sets times a new big prime),
   so the terms are well defined and distinct;
2. infinitely many primes divide terms;
3. every prime divides infinitely many terms (replace a new big prime by a high power of p);
4. every prime occurs as a term;
5. every number occurs: find a term sharing a factor with it followed by a term coprime to it. -/

namespace HybridProof

open OMA.S_oeis_a353239

def Sset (n : ℕ) : Set ℕ :=
  {x : ℕ | 0 < x ∧ (∀ i : Fin n, 0 < (i : ℕ) → a i ≠ x) ∧
      ((1 < Nat.gcd x (a (n - 1))) ↔ ¬ (1 < Nat.gcd x (a (n - 2)))) ∧
      x.primeFactors ≠ (a (n - 1)).primeFactors}

theorem a_small (n : ℕ) (h : n ≤ 3) : a n = n := by
  rw [a]
  rw [dif_pos h]

theorem a_def (n : ℕ) (h : 4 ≤ n) : a n = sInf (Sset n) := by
  rw [a]
  rw [dif_neg (by omega)]
  rfl

theorem le_sum (N i : ℕ) (hi : i < N) : a i ≤ ∑ t ∈ Finset.range N, a t :=
  Finset.single_le_sum (f := fun t => a t) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)

theorem gcd_gt_one_of_dvd {q x y : ℕ} (hq : 2 ≤ q) (hx : q ∣ x) (hy : q ∣ y) (hy0 : 0 < y) :
    1 < Nat.gcd x y := by
  have h1 : q ∣ Nat.gcd x y := Nat.dvd_gcd hx hy
  have h2 : 0 < Nat.gcd x y := Nat.gcd_pos_of_pos_right x hy0
  have := Nat.le_of_dvd h2 h1
  omega

theorem gcd_two_primes {r Q y : ℕ} (hr : r.Prime) (hQ : Q.Prime) (hy : 0 < y) (hQy : ¬ Q ∣ y) :
    1 < Nat.gcd (r * Q) y ↔ r ∣ y := by
  constructor
  · intro h
    by_contra hry
    have c1 : Nat.Coprime r y := (Nat.Prime.coprime_iff_not_dvd hr).2 hry
    have c2 : Nat.Coprime Q y := (Nat.Prime.coprime_iff_not_dvd hQ).2 hQy
    have c3 : Nat.Coprime (r * Q) y := Nat.coprime_mul_iff_left.2 ⟨c1, c2⟩
    have c4 : Nat.gcd (r * Q) y = 1 := c3
    omega
  · intro h
    exact gcd_gt_one_of_dvd hr.two_le (Dvd.intro _ rfl) h hy

theorem exists_sep {s t : Finset ℕ} (h : s ≠ t) : ∃ r, (r ∈ s ∧ r ∉ t) ∨ (r ∈ t ∧ r ∉ s) := by
  by_contra hcon
  apply h
  ext r
  constructor
  · intro hr
    by_contra hrt
    exact hcon ⟨r, Or.inl ⟨hr, hrt⟩⟩
  · intro hr
    by_contra hrs
    exact hcon ⟨r, Or.inr ⟨hr, hrs⟩⟩

theorem basic : ∀ n, 3 ≤ n → 0 < a n ∧ (a (n - 1)).primeFactors ≠ (a n).primeFactors ∧
    (4 ≤ n → a n ∈ Sset n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 4 with h | h
    · have e : n = 3 := by omega
      subst e
      refine ⟨by rw [a_small 3 (by norm_num)]; norm_num, ?_, fun h4 => by omega⟩
      show (a 2).primeFactors ≠ (a 3).primeFactors
      rw [a_small 2 (by norm_num), a_small 3 (by norm_num)]
      rw [Nat.Prime.primeFactors Nat.prime_two, Nat.Prime.primeFactors Nat.prime_three]
      decide
    · have hv := ih (n - 1) (by omega) (by omega)
      have hvpos : 0 < a (n - 1) := hv.1
      have hsep : (a (n - 1 - 1)).primeFactors ≠ (a (n - 1)).primeFactors := hv.2.1
      have e2 : n - 1 - 1 = n - 2 := by omega
      rw [e2] at hsep
      have hupos : 0 < a (n - 2) := by
        rcases Nat.lt_or_ge (n - 2) 3 with h3 | h3
        · rw [a_small (n - 2) (by omega)]
          omega
        · exact (ih (n - 2) (by omega) h3).1
      obtain ⟨r, hr⟩ := exists_sep hsep
      obtain ⟨Q, hQge, hQ⟩ := Nat.exists_infinite_primes ((∑ t ∈ Finset.range n, a t) + 1)
      have hQu : ¬ Q ∣ a (n - 2) := by
        intro hd
        have h1 := Nat.le_of_dvd hupos hd
        have h2 := le_sum n (n - 2) (by omega)
        omega
      have hQv : ¬ Q ∣ a (n - 1) := by
        intro hd
        have h1 := Nat.le_of_dvd hvpos hd
        have h2 := le_sum n (n - 1) (by omega)
        omega
      have hrP : r.Prime := by
        rcases hr with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (Nat.mem_primeFactors.1 h1).1
        · exact (Nat.mem_primeFactors.1 h1).1
      have hru : r ∣ a (n - 2) ↔ r ∈ (a (n - 2)).primeFactors := by
        constructor
        · intro hd
          exact Nat.mem_primeFactors.2 ⟨hrP, hd, by omega⟩
        · intro hm
          exact (Nat.mem_primeFactors.1 hm).2.1
      have hrv : r ∣ a (n - 1) ↔ r ∈ (a (n - 1)).primeFactors := by
        constructor
        · intro hd
          exact Nat.mem_primeFactors.2 ⟨hrP, hd, by omega⟩
        · intro hm
          exact (Nat.mem_primeFactors.1 hm).2.1
      have hne : (Sset n).Nonempty := by
        refine ⟨r * Q, Nat.mul_pos hrP.pos hQ.pos, ?_, ?_, ?_⟩
        · intro i _ hi
          have h1 := le_sum n i i.isLt
          have h2 : 1 * Q ≤ r * Q := Nat.mul_le_mul_right _ hrP.pos
          omega
        · rw [gcd_two_primes hrP hQ hvpos hQv, gcd_two_primes hrP hQ hupos hQu, hru, hrv]
          rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨fun h => absurd h h2, fun h => absurd h1 h⟩
          · exact ⟨fun _ => h2, fun _ => h1⟩
        · intro heq
          have hQmem : Q ∈ (r * Q).primeFactors :=
            Nat.mem_primeFactors.2 ⟨hQ, Dvd.intro_left _ rfl, (Nat.mul_pos hrP.pos hQ.pos).ne'⟩
          rw [heq] at hQmem
          exact hQv (Nat.mem_primeFactors.1 hQmem).2.1
      have hmem : a n ∈ Sset n := by
        rw [a_def n h]
        exact Nat.sInf_mem hne
      exact ⟨hmem.1, fun heq => hmem.2.2.2 heq.symm, fun _ => hmem⟩

theorem a_pos (n : ℕ) (hn : 0 < n) : 0 < a n := by
  rcases Nat.lt_or_ge n 3 with h | h
  · rw [a_small n (by omega)]
    exact hn
  · exact (basic n h).1

theorem a_mem (n : ℕ) (h : 4 ≤ n) : a n ∈ Sset n := (basic n (by omega)).2.2 h

theorem a_ne {i n : ℕ} (hi : 0 < i) (h : i < n) : a i ≠ a n := by
  rcases Nat.lt_or_ge n 4 with h4 | h4
  · rw [a_small n (by omega), a_small i (by omega)]
    omega
  · exact (a_mem n h4).2.1 ⟨i, h⟩ hi

theorem a_inj (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (h : a i = a j) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h1 | h1
  · exact a_ne hi h1 h
  · exact a_ne hj h1 h.symm

theorem a_min (n x : ℕ) (h : 4 ≤ n) (hx : 0 < x) (hnew : ∀ i, 0 < i → a i ≠ x)
    (hg : (1 < Nat.gcd x (a (n - 1))) ↔ ¬ (1 < Nat.gcd x (a (n - 2))))
    (hpf : x.primeFactors ≠ (a (n - 1)).primeFactors) : a n ≤ x := by
  rw [a_def n h]
  exact Nat.sInf_le ⟨hx, fun i hi => hnew i hi, hg, hpf⟩

/-- The terms tend to infinity. -/
theorem eventually_large : ∀ B : ℕ, ∃ N, ∀ n, N ≤ n → B < a n := by
  intro B
  induction B with
  | zero => exact ⟨1, fun n hn => a_pos n (by omega)⟩
  | succ B ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases hex : ∃ n0, N ≤ n0 ∧ 0 < n0 ∧ a n0 = B + 1
    · obtain ⟨n0, hn0, hpos, he⟩ := hex
      refine ⟨n0 + 1, fun n hn => ?_⟩
      have h1 := hN n (by omega)
      have h2 : a n0 ≠ a n := a_ne hpos (by omega)
      omega
    · refine ⟨N + 1, fun n hn => ?_⟩
      have h1 := hN n (by omega)
      have h2 : a n ≠ B + 1 := fun he => hex ⟨n, by omega, by omega, he⟩
      omega

/-- Arbitrarily large primes divide terms. -/
theorem many_primes (K : ℕ) : ∃ q n, q.Prime ∧ K < q ∧ 0 < n ∧ q ∣ a n := by
  by_contra hcon
  have hsmall : ∀ q n, q.Prime → 0 < n → q ∣ a n → q ≤ K := by
    intro q n hq hn hd
    by_contra hlt
    exact hcon ⟨q, n, hq, by omega, hn, hd⟩
  obtain ⟨Q, hQge, hQ⟩ := Nat.exists_infinite_primes (K + 1)
  have hQno : ∀ n, 0 < n → ¬ Q ∣ a n := by
    intro n hn hd
    have := hsmall Q n hQ hn hd
    omega
  obtain ⟨N, hN⟩ := eventually_large (Q * Q)
  have hbig := hN (N + 4) (by omega)
  have hmem := a_mem (N + 4) (by omega)
  have hvpos : 0 < a (N + 4 - 1) := a_pos _ (by omega)
  have hupos : 0 < a (N + 4 - 2) := a_pos _ (by omega)
  have hanpos : 0 < a (N + 4) := hmem.1
  have key : ∃ r, r.Prime ∧ r ∣ a (N + 4) ∧ (r ∣ a (N + 4 - 1) ↔ ¬ r ∣ a (N + 4 - 2)) := by
    by_cases hv : 1 < Nat.gcd (a (N + 4)) (a (N + 4 - 1))
    · have hu : ¬ 1 < Nat.gcd (a (N + 4)) (a (N + 4 - 2)) := hmem.2.2.1.1 hv
      obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd
        (show Nat.gcd (a (N + 4)) (a (N + 4 - 1)) ≠ 1 by omega)
      have hra : r ∣ a (N + 4) := hd.trans (Nat.gcd_dvd_left _ _)
      have hrv : r ∣ a (N + 4 - 1) := hd.trans (Nat.gcd_dvd_right _ _)
      refine ⟨r, hr, hra, fun _ => ?_, fun _ => hrv⟩
      intro hru
      exact hu (gcd_gt_one_of_dvd hr.two_le hra hru hupos)
    · have hu : 1 < Nat.gcd (a (N + 4)) (a (N + 4 - 2)) := by
        by_contra hu
        exact hv (hmem.2.2.1.2 hu)
      obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd
        (show Nat.gcd (a (N + 4)) (a (N + 4 - 2)) ≠ 1 by omega)
      have hra : r ∣ a (N + 4) := hd.trans (Nat.gcd_dvd_left _ _)
      have hru : r ∣ a (N + 4 - 2) := hd.trans (Nat.gcd_dvd_right _ _)
      refine ⟨r, hr, hra, fun hrv => ?_, fun h => absurd hru h⟩
      intro _
      exact hv (gcd_gt_one_of_dvd hr.two_le hra hrv hvpos)
  obtain ⟨r, hr, hra, hiff⟩ := key
  have hrK : r ≤ K := hsmall r (N + 4) hr (by omega) hra
  have hnew : ∀ i, 0 < i → a i ≠ r * Q := by
    intro i hi he
    apply hQno i hi
    rw [he]
    exact Dvd.intro_left r rfl
  have hg : (1 < Nat.gcd (r * Q) (a (N + 4 - 1))) ↔ ¬ (1 < Nat.gcd (r * Q) (a (N + 4 - 2))) := by
    rw [gcd_two_primes hr hQ hvpos (hQno _ (by omega)),
      gcd_two_primes hr hQ hupos (hQno _ (by omega))]
    exact hiff
  have hpf : (r * Q).primeFactors ≠ (a (N + 4 - 1)).primeFactors := by
    intro heq
    have hQmem : Q ∈ (r * Q).primeFactors :=
      Nat.mem_primeFactors.2 ⟨hQ, Dvd.intro_left _ rfl, (Nat.mul_pos hr.pos hQ.pos).ne'⟩
    rw [heq] at hQmem
    exact hQno _ (by omega) (Nat.mem_primeFactors.1 hQmem).2.1
  have hle := a_min (N + 4) (r * Q) (by omega) (Nat.mul_pos hr.pos hQ.pos) hnew hg hpf
  have hlt : r * Q < Q * Q := Nat.mul_lt_mul_of_pos_right (by omega) hQ.pos
  exact lt_irrefl _ (lt_trans (lt_of_le_of_lt hle hlt) hbig)

/-- Every prime divides infinitely many terms. -/
theorem prime_inf (p : ℕ) (hp : p.Prime) : ∀ N, ∃ n, N ≤ n ∧ p ∣ a n := by
  classical
  by_contra hcon
  have hex : ∃ N0, ∀ n, N0 ≤ n → ¬ p ∣ a n := by
    by_contra h2
    apply hcon
    intro N
    by_contra h3
    exact h2 ⟨N, fun n hn hd => h3 ⟨n, hn, hd⟩⟩
  obtain ⟨N0, hN0⟩ := hex
  obtain ⟨E, hE⟩ : ∃ E, E = (∑ t ∈ Finset.range N0, a t) + 1 := ⟨_, rfl⟩
  have hpow : E < p ^ E := Nat.lt_pow_self hp.one_lt
  have hno : ∀ i, 0 < i → ¬ p ^ E ∣ a i := by
    intro i hi hd
    have hpd : p ∣ a i := (dvd_pow_self p (by omega)).trans hd
    have hlt : i < N0 := by
      by_contra hc
      exact hN0 i (by omega) hpd
    have h1 := le_sum N0 i hlt
    have h2 := Nat.le_of_dvd (a_pos i hi) hd
    omega
  obtain ⟨Q, m0, hQ, hQgt, hm0, hQd⟩ :=
    many_primes (p ^ E + ∑ t ∈ Finset.range (N0 + 4), a t)
  have hexm : ∃ m, 0 < m ∧ Q ∣ a m := ⟨m0, hm0, hQd⟩
  obtain ⟨m, hm, hmin⟩ : ∃ m, (0 < m ∧ Q ∣ a m) ∧ ∀ i, i < m → ¬ (0 < i ∧ Q ∣ a i) :=
    ⟨Nat.find hexm, Nat.find_spec hexm, fun i hi => Nat.find_min hexm hi⟩
  have hmbig : N0 + 4 ≤ m := by
    by_contra hc
    have h1 := le_sum (N0 + 4) m (by omega)
    have h2 := Nat.le_of_dvd (a_pos m hm.1) hm.2
    omega
  have hm4 : 4 ≤ m := by omega
  have hmem := a_mem m hm4
  have hpv : ¬ p ∣ a (m - 1) := hN0 _ (by omega)
  have hpu : ¬ p ∣ a (m - 2) := hN0 _ (by omega)
  have hQv : ¬ Q ∣ a (m - 1) := fun hd => hmin (m - 1) (by omega) ⟨by omega, hd⟩
  have hQu : ¬ Q ∣ a (m - 2) := fun hd => hmin (m - 2) (by omega) ⟨by omega, hd⟩
  obtain ⟨t, ht⟩ := hm.2
  have htpos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · rw [h0, Nat.mul_zero] at ht
      have := a_pos m hm.1
      omega
    · exact h0
  have cQv : Nat.Coprime Q (a (m - 1)) := (Nat.Prime.coprime_iff_not_dvd hQ).2 hQv
  have cQu : Nat.Coprime Q (a (m - 2)) := (Nat.Prime.coprime_iff_not_dvd hQ).2 hQu
  have cpv : Nat.Coprime (p ^ E) (a (m - 1)) :=
    Nat.Coprime.pow_left E ((Nat.Prime.coprime_iff_not_dvd hp).2 hpv)
  have cpu : Nat.Coprime (p ^ E) (a (m - 2)) :=
    Nat.Coprime.pow_left E ((Nat.Prime.coprime_iff_not_dvd hp).2 hpu)
  have e1 : Nat.gcd (a m) (a (m - 1)) = Nat.gcd t (a (m - 1)) := by
    rw [ht, Nat.mul_comm Q t]
    exact Nat.Coprime.gcd_mul_right_cancel t cQv
  have e2 : Nat.gcd (a m) (a (m - 2)) = Nat.gcd t (a (m - 2)) := by
    rw [ht, Nat.mul_comm Q t]
    exact Nat.Coprime.gcd_mul_right_cancel t cQu
  have e3 : Nat.gcd (t * p ^ E) (a (m - 1)) = Nat.gcd t (a (m - 1)) :=
    Nat.Coprime.gcd_mul_right_cancel t cpv
  have e4 : Nat.gcd (t * p ^ E) (a (m - 2)) = Nat.gcd t (a (m - 2)) :=
    Nat.Coprime.gcd_mul_right_cancel t cpu
  have hxpos : 0 < t * p ^ E := Nat.mul_pos htpos (pow_pos hp.pos E)
  have hnew : ∀ i, 0 < i → a i ≠ t * p ^ E := by
    intro i hi he
    apply hno i hi
    rw [he]
    exact Dvd.intro_left t rfl
  have hg : (1 < Nat.gcd (t * p ^ E) (a (m - 1))) ↔ ¬ (1 < Nat.gcd (t * p ^ E) (a (m - 2))) := by
    rw [e3, e4, ← e1, ← e2]
    exact hmem.2.2.1
  have hpf : (t * p ^ E).primeFactors ≠ (a (m - 1)).primeFactors := by
    intro heq
    have hpm : p ∈ (t * p ^ E).primeFactors :=
      Nat.mem_primeFactors.2 ⟨hp, (dvd_pow_self p (by omega)).trans (Dvd.intro_left t rfl),
        hxpos.ne'⟩
    rw [heq] at hpm
    exact hpv (Nat.mem_primeFactors.1 hpm).2.1
  have hle := a_min m (t * p ^ E) hm4 hxpos hnew hg hpf
  have hlt : t * p ^ E < t * Q := Nat.mul_lt_mul_of_pos_left (by omega) htpos
  rw [ht, Nat.mul_comm Q t] at hle
  exact lt_irrefl _ (lt_of_le_of_lt hle hlt)

/-- Every prime occurs as a term. -/
theorem prime_occurs (p : ℕ) (hp : p.Prime) : ∃ n, 0 < n ∧ a n = p := by
  by_contra hcon
  have hnever : ∀ i, 0 < i → a i ≠ p := fun i hi he => hcon ⟨i, hi, he⟩
  obtain ⟨N, hN⟩ := eventually_large p
  obtain ⟨j, hj, hpj⟩ := prime_inf p hp (N + 4)
  have hstep : ∀ i, 4 ≤ i → N ≤ i → p ∣ a i → ¬ p ∣ a (i + 1) → False := by
    intro i hi hNi hd hnd
    have e1 : i + 2 - 1 = i + 1 := by omega
    have e2 : i + 2 - 2 = i := by omega
    have hg : (1 < Nat.gcd p (a (i + 2 - 1))) ↔ ¬ (1 < Nat.gcd p (a (i + 2 - 2))) := by
      rw [e1, e2]
      have c : Nat.gcd p (a (i + 1)) = 1 := (Nat.Prime.coprime_iff_not_dvd hp).2 hnd
      have g : Nat.gcd p (a i) = p := Nat.gcd_eq_left hd
      rw [c, g]
      have h2 := hp.two_le
      constructor
      · intro h
        omega
      · intro h
        omega
    have hpf : p.primeFactors ≠ (a (i + 2 - 1)).primeFactors := by
      rw [e1]
      intro heq
      have hpm : p ∈ p.primeFactors := Nat.mem_primeFactors.2 ⟨hp, dvd_refl p, hp.pos.ne'⟩
      rw [heq] at hpm
      exact hnd (Nat.mem_primeFactors.1 hpm).2.1
    have hle := a_min (i + 2) p (by omega) hp.pos hnever hg hpf
    have hbig := hN (i + 2) (by omega)
    omega
  by_cases h1 : p ∣ a (j + 1)
  · by_cases h2 : p ∣ a (j + 2)
    · have hmem := a_mem (j + 2) (by omega)
      have e1 : j + 2 - 1 = j + 1 := by omega
      have e2 : j + 2 - 2 = j := by omega
      have hg := hmem.2.2.1
      rw [e1, e2] at hg
      have g1 : 1 < Nat.gcd (a (j + 2)) (a (j + 1)) :=
        gcd_gt_one_of_dvd hp.two_le h2 h1 (a_pos _ (by omega))
      have g2 : 1 < Nat.gcd (a (j + 2)) (a j) :=
        gcd_gt_one_of_dvd hp.two_le h2 hpj (a_pos _ (by omega))
      exact (hg.1 g1) g2
    · exact hstep (j + 1) (by omega) (by omega) h1 h2
  · exact hstep j (by omega) (by omega) hpj h1

/-- Every positive integer occurs as a term. -/
theorem all_occur (m : ℕ) (hm : 0 < m) : ∃ n, 0 < n ∧ a n = m := by
  classical
  by_contra hcon
  have hnever : ∀ i, 0 < i → a i ≠ m := fun i hi he => hcon ⟨i, hi, he⟩
  have hm2 : 2 ≤ m := by
    by_contra h
    have h1 : m = 1 := by omega
    apply hcon
    refine ⟨1, by norm_num, ?_⟩
    rw [a_small 1 (by norm_num)]
    omega
  obtain ⟨N, hN⟩ := eventually_large m
  have hpP : (m.minFac).Prime := Nat.minFac_prime (by omega)
  have hpm : m.minFac ∣ m := Nat.minFac_dvd m
  obtain ⟨j1, hj1, hpj1⟩ := prime_inf m.minFac hpP (N + 4)
  obtain ⟨q, hqge, hq⟩ :=
    Nat.exists_infinite_primes (m + (∑ t ∈ Finset.range (j1 + 1), a t) + 1)
  obtain ⟨nq, hnq, hanq⟩ := prime_occurs q hq
  have hnq_gt : j1 < nq := by
    by_contra hc
    have h1 := le_sum (j1 + 1) nq (by omega)
    omega
  have hcop_q : ¬ (1 < Nat.gcd m (a nq)) := by
    rw [hanq]
    have c : Nat.Coprime m q := by
      rw [Nat.coprime_comm]
      refine (Nat.Prime.coprime_iff_not_dvd hq).2 (fun hd => ?_)
      have h1 := Nat.le_of_dvd hm hd
      omega
    have c2 : Nat.gcd m q = 1 := c
    omega
  have hex : ∃ i, j1 ≤ i ∧ ¬ (1 < Nat.gcd m (a i)) := ⟨nq, by omega, hcop_q⟩
  obtain ⟨i, hi, hmin⟩ : ∃ i, (j1 ≤ i ∧ ¬ (1 < Nat.gcd m (a i))) ∧
      ∀ k, k < i → ¬ (j1 ≤ k ∧ ¬ (1 < Nat.gcd m (a k))) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hsh1 : 1 < Nat.gcd m (a j1) :=
    gcd_gt_one_of_dvd hpP.two_le hpm hpj1 (a_pos _ (by omega))
  have hi_gt : j1 < i := by
    rcases Nat.lt_or_ge j1 i with h | h
    · exact h
    · have h1 : i = j1 := by omega
      rw [h1] at hi
      exact absurd hsh1 hi.2
  have hsh : 1 < Nat.gcd m (a (i - 1)) := by
    by_contra h
    exact hmin (i - 1) (by omega) ⟨by omega, h⟩
  have e1 : i + 1 - 1 = i := by omega
  have e2 : i + 1 - 2 = i - 1 := by omega
  have hg : (1 < Nat.gcd m (a (i + 1 - 1))) ↔ ¬ (1 < Nat.gcd m (a (i + 1 - 2))) := by
    rw [e1, e2]
    exact ⟨fun h => absurd h hi.2, fun h => absurd hsh h⟩
  have hpf : m.primeFactors ≠ (a (i + 1 - 1)).primeFactors := by
    rw [e1]
    intro heq
    have hpmem : m.minFac ∈ m.primeFactors := Nat.mem_primeFactors.2 ⟨hpP, hpm, by omega⟩
    rw [heq] at hpmem
    have hd := (Nat.mem_primeFactors.1 hpmem).2.1
    exact hi.2 (gcd_gt_one_of_dvd hpP.two_le hpm hd (a_pos _ (by omega)))
  have hle := a_min (i + 1) m (by omega) hm hnever hg hpf
  have hbig := hN (i + 1) (by omega)
  omega

end HybridProof

theorem OMA.solution : type_of% @OMA.S_oeis_a353239.main :=
  ⟨fun m hm => HybridProof.all_occur m hm, fun i j hi hj h => HybridProof.a_inj i j hi hj h⟩
