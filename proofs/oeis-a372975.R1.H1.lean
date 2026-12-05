import OMAReductions.R_oeis_a372975_R1
import Mathlib

/- Step H1 of the reduction oeis-a372975.R1: A372975 is a permutation of the positive integers.

Write `b k` for the newest term at stage `k`; the next term is the least unused positive number
sharing a factor with `b k` and having a different number of distinct prime factors.

1. The terms are distinct, so they tend to infinity (`b_large`).
2. Every prime `p` divides infinitely many terms (`prime_inf`). Suppose `p` divides no term from
   some stage on, so that large multiples of `p` are unused. With `r` the least prime factor of a
   late term `x`, the numbers `p * r` and `t * p * r` (`t <= 5` a third prime) have two and three
   distinct prime factors, so one of them is a candidate and the next term `y` is at most
   `5 * p * r`; `y = r1 * c` for a prime `r1 >= r` dividing `x`, hence `c <= 5 * p`. The same
   bound one stage later gives a bounded term unless `c = 1`. So every late term is a prime
   dividing its predecessor, and two consecutive late terms would be equal.
3. Let `m >= 2` not be a term and `p` a prime factor of `m`. A late term divisible by `p` has as
   many distinct prime factors as `m`, otherwise `m` is a candidate after it. If `m` is a prime
   power, such a term is a power of `p`, the next term is again divisible by `p`, and both have
   one prime factor, against the rule. Otherwise a large power of `p` is never a term and is a
   candidate after a late multiple of `p`, which bounds the next term. -/

namespace OMA.P_oeis_a372975_R1_H1
open OMA.S_oeis_a372975

/-- The newest term at stage `k`. -/
noncomputable def b (k : ℕ) : ℕ := (terms k).headD 0

/-- The candidates for the next term. -/
def S (k : ℕ) : Set ℕ :=
  {m | 0 < m ∧ m ∉ terms k ∧ 1 < Nat.gcd m (b k) ∧
    m.primeFactors.card ≠ (b k).primeFactors.card}

theorem le_sum : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.sum := by
  intro l
  induction l with
  | nil => intro x h; simp at h
  | cons y l ih =>
    intro x h
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := ih x h
      simp only [List.sum_cons]
      omega

theorem terms_succ (k : ℕ) : terms (k + 1) = next (terms k) :: terms k := rfl

theorem b_zero : b 0 = 2 := rfl

theorem b_succ (k : ℕ) : b (k + 1) = next (terms k) := rfl

theorem b_succ_eq (k : ℕ) : b (k + 1) = sInf (S k) := rfl

theorem mem_terms (k x : ℕ) : x ∈ terms k ↔ x = 1 ∨ ∃ j, j ≤ k ∧ b j = x := by
  induction k with
  | zero =>
    constructor
    · intro h
      have h' : x = 2 ∨ x = 1 := by simpa [terms] using h
      rcases h' with h | h
      · exact Or.inr ⟨0, le_refl 0, by rw [b_zero, h]⟩
      · exact Or.inl h
    · rintro (h | ⟨j, hj, h⟩)
      · simp [terms, h]
      · have hj0 : j = 0 := by omega
        subst hj0
        rw [b_zero] at h
        simp [terms, ← h]
  | succ k ih =>
    rw [terms_succ, List.mem_cons, ih]
    constructor
    · rintro (h | h | ⟨j, hj, h⟩)
      · exact Or.inr ⟨k + 1, le_refl _, by rw [b_succ, h]⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, by omega, h⟩
    · rintro (h | ⟨j, hj, h⟩)
      · exact Or.inr (Or.inl h)
      · rcases Nat.lt_or_ge j (k + 1) with hlt | hge
        · exact Or.inr (Or.inr ⟨j, by omega, h⟩)
        · have hj1 : j = k + 1 := by omega
          subst hj1
          exact Or.inl (by rw [← h, b_succ])

theorem om_prime_mul (t u : ℕ) (ht : t.Prime) (hu0 : u ≠ 0) (hu : ¬ t ∣ u) :
    (t * u).primeFactors.card = u.primeFactors.card + 1 := by
  have hnot : t ∉ u.primeFactors := fun h => hu (Nat.dvd_of_mem_primeFactors h)
  rw [Nat.primeFactors_mul ht.ne_zero hu0, ht.primeFactors, Finset.singleton_union,
    Finset.card_insert_of_notMem hnot]

theorem om_prime (t : ℕ) (ht : t.Prime) : t.primeFactors.card = 1 := by
  rw [ht.primeFactors, Finset.card_singleton]

theorem om_prime_pow (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) : (p ^ e).primeFactors.card = 1 := by
  rw [Nat.primeFactors_prime_pow he hp, Finset.card_singleton]

theorem S_nonempty (k : ℕ) (hb : 2 ≤ b k) : (S k).Nonempty := by
  obtain ⟨T, hTge, hT⟩ := Nat.exists_infinite_primes ((terms k).sum + b k + 1)
  have hnd : ¬ T ∣ b k := by
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  have h1 : T * 1 ≤ T * b k := Nat.mul_le_mul_left T (by omega)
  refine ⟨T * b k, Nat.mul_pos (by omega) (by omega), ?_, ?_, ?_⟩
  · intro hmem
    have h2 := le_sum _ _ hmem
    omega
  · rw [Nat.gcd_eq_right (Dvd.intro_left _ rfl)]
    omega
  · rw [om_prime_mul T (b k) hT (by omega) hnd]
    omega

theorem b_succ_mem (k : ℕ) (hb : 2 ≤ b k) : b (k + 1) ∈ S k := by
  rw [b_succ_eq]
  exact Nat.sInf_mem (S_nonempty k hb)

theorem b_succ_le (k m : ℕ) (hm : m ∈ S k) : b (k + 1) ≤ m := by
  rw [b_succ_eq]
  exact Nat.sInf_le hm

theorem two_le_b : ∀ k, 2 ≤ b k := by
  intro k
  induction k with
  | zero => rw [b_zero]
  | succ k ih =>
    have h := b_succ_mem k ih
    have h1 : b (k + 1) ≠ 1 := by
      intro h1
      exact h.2.1 ((mem_terms k _).mpr (Or.inl h1))
    have h0 := h.1
    omega

theorem b_ne (j k : ℕ) (h : j < k) : b j ≠ b k := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  intro heq
  have hm := b_succ_mem i (two_le_b i)
  exact hm.2.1 ((mem_terms i _).mpr (Or.inr ⟨j, by omega, heq⟩))

theorem b_inj : Function.Injective b := by
  intro j k h
  rcases Nat.lt_trichotomy j k with hlt | heq | hgt
  · exact absurd h (b_ne j k hlt)
  · exact heq
  · exact absurd h.symm (b_ne k j hgt)

theorem b_large (B : ℕ) : ∃ N, ∀ k, N ≤ k → B < b k := by
  have hfin : (b ⁻¹' Set.Iic B).Finite := (Set.finite_Iic B).preimage b_inj.injOn
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, fun k hk => ?_⟩
  by_contra hle
  have hmem : k ∈ b ⁻¹' Set.Iic B := by
    simp only [Set.mem_preimage, Set.mem_Iic]
    omega
  have := hN hmem
  omega

theorem early_bound (N : ℕ) : ∃ K, ∀ j, j < N → b j ≤ K :=
  ⟨(Finset.range N).sup b, fun j hj => Finset.le_sup (f := b) (Finset.mem_range.mpr hj)⟩

theorem not_mem_terms_of (m : ℕ) (hm1 : m ≠ 1) (h : ∀ j, b j ≠ m) (k : ℕ) : m ∉ terms k := by
  intro hmem
  rcases (mem_terms k m).mp hmem with h1 | ⟨j, _, hj⟩
  · exact hm1 h1
  · exact h j hj

/-- A number that never occurs, sharing a prime with `b k` and with a different number of
distinct prime factors, bounds the next term. -/
theorem cand (k q w : ℕ) (hq : q.Prime) (hqb : q ∣ b k) (hqw : q ∣ w) (hw : 0 < w)
    (hom : w.primeFactors.card ≠ (b k).primeFactors.card) (hnt : ∀ j, b j ≠ w) :
    b (k + 1) ≤ w := by
  apply b_succ_le
  have hw1 : w ≠ 1 := by
    rintro rfl
    exact hq.one_lt.ne' (Nat.dvd_one.mp hqw)
  refine ⟨hw, not_mem_terms_of w hw1 hnt k, ?_, hom⟩
  have hdvd : q ∣ Nat.gcd w (b k) := Nat.dvd_gcd hqw hqb
  have hpos : 0 < Nat.gcd w (b k) := Nat.gcd_pos_of_pos_left _ hw
  have h1 := Nat.le_of_dvd hpos hdvd
  have h2 := hq.two_le
  omega

/-- A prime dividing both numbers, from a nontrivial greatest common divisor. -/
theorem common_prime (x y : ℕ) (h : 1 < Nat.gcd x y) : ∃ q, q.Prime ∧ q ∣ x ∧ q ∣ y := by
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd x y ≠ 1)
  exact ⟨q, hq, dvd_trans hqd (Nat.gcd_dvd_left _ _), dvd_trans hqd (Nat.gcd_dvd_right _ _)⟩

theorem small_prime (p r : ℕ) : ∃ t, t.Prime ∧ t ≠ p ∧ t ≠ r ∧ t ≤ 5 := by
  by_cases h2 : p ≠ 2 ∧ r ≠ 2
  · exact ⟨2, Nat.prime_two, fun h => h2.1 h.symm, fun h => h2.2 h.symm, by omega⟩
  · by_cases h3 : p ≠ 3 ∧ r ≠ 3
    · exact ⟨3, Nat.prime_three, fun h => h3.1 h.symm, fun h => h3.2 h.symm, by omega⟩
    · exact ⟨5, Nat.prime_five, by omega, by omega, le_refl 5⟩

theorem prime_inf (p : ℕ) (hp : p.Prime) : ∀ N, ∃ k, N ≤ k ∧ p ∣ b k := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨N, hN⟩ := hcon
  obtain ⟨K, hK⟩ := early_bound N
  have never : ∀ x, K < x → p ∣ x → ∀ j, b j ≠ x := by
    intro x hx hd j hj
    rcases Nat.lt_or_ge j N with hlt | hge
    · have := hK j hlt
      omega
    · apply hN j hge
      rw [hj]
      exact hd
  have hp2 := hp.two_le
  obtain ⟨T1, hT1ge, hT1⟩ := Nat.exists_infinite_primes (K + 1)
  obtain ⟨T2, hT2ge, hT2⟩ := Nat.exists_infinite_primes (T1 * K + 1)
  obtain ⟨N', hN'⟩ := b_large (T2 * (T1 * K) + 25 * p * p)
  obtain ⟨M, hMN, hMN'⟩ : ∃ M, N ≤ M ∧ N' ≤ M := ⟨max N N', le_max_left _ _, le_max_right _ _⟩
  have stepA : ∀ k, M ≤ k → b (k + 1) ≤ 5 * p * (b k).minFac ∧
      ∃ r1, r1.Prime ∧ r1 ∣ b k ∧ r1 ∣ b (k + 1) ∧ (b k).minFac ≤ r1 := by
    intro k hk
    have hb2 := two_le_b k
    have hnp : ¬ p ∣ b k := hN k (by omega)
    obtain ⟨r, hr⟩ : ∃ r, r = (b k).minFac := ⟨_, rfl⟩
    have hrp : r.Prime := by
      rw [hr]
      exact Nat.minFac_prime (by omega)
    have hrb : r ∣ b k := by
      rw [hr]
      exact Nat.minFac_dvd _
    have hr2 := hrp.two_le
    have hpr : ¬ p ∣ r := by
      intro h
      have heq := (Nat.prime_dvd_prime_iff_eq hp hrp).mp h
      rw [heq] at hnp
      exact hnp hrb
    have hmem := b_succ_mem k hb2
    have hbig := hN' (k + 1) (by omega)
    obtain ⟨r1, hr1p, hr1b', hr1b⟩ := common_prime _ _ hmem.2.2.1
    have hrr1 : r ≤ r1 := by
      rw [hr]
      exact Nat.minFac_le_of_dvd hr1p.two_le hr1b
    rw [← hr]
    refine ⟨?_, r1, hr1p, hr1b, hr1b', hrr1⟩
    have hprpos : 0 < p * r := Nat.mul_pos (by omega) (by omega)
    have hom2 : (p * r).primeFactors.card = 2 := by
      rw [om_prime_mul p r hp hrp.ne_zero hpr, om_prime r hrp]
    have hassoc : 5 * p * r = 5 * (p * r) := Nat.mul_assoc 5 p r
    rcases Nat.lt_or_ge K (p * r) with hcase | hcase
    · obtain ⟨t, ht, htp, htr, ht5⟩ := small_prime p r
      have htnd : ¬ t ∣ p * r := by
        intro h
        rcases (Nat.Prime.dvd_mul ht).mp h with h1 | h1
        · exact htp ((Nat.prime_dvd_prime_iff_eq ht hp).mp h1)
        · exact htr ((Nat.prime_dvd_prime_iff_eq ht hrp).mp h1)
      have hom3 : (t * (p * r)).primeFactors.card = 3 := by
        rw [om_prime_mul t (p * r) ht (by omega) htnd, hom2]
      have ht1 : 1 * (p * r) ≤ t * (p * r) := Nat.mul_le_mul_right _ ht.pos
      have ht2 : t * (p * r) ≤ 5 * (p * r) := Nat.mul_le_mul_right _ ht5
      by_cases hw2 : (b k).primeFactors.card = 2
      · have hle : b (k + 1) ≤ t * (p * r) :=
          cand k r (t * (p * r)) hrp hrb (Dvd.dvd.mul_left (Dvd.intro_left p rfl) t) (by omega)
            (by rw [hom3, hw2]; omega)
            (never (t * (p * r)) (by omega) (Dvd.dvd.mul_left (Dvd.intro r rfl) t))
        omega
      · have hle : b (k + 1) ≤ p * r :=
          cand k r (p * r) hrp hrb (Dvd.intro_left p rfl) hprpos
            (by rw [hom2]; exact Ne.symm hw2) (never (p * r) hcase (Dvd.intro r rfl))
        omega
    · exfalso
      have hT1nd : ¬ T1 ∣ p * r := by
        intro h
        have := Nat.le_of_dvd hprpos h
        omega
      have hom3 : (T1 * (p * r)).primeFactors.card = 3 := by
        rw [om_prime_mul T1 (p * r) hT1 (by omega) hT1nd, hom2]
      have h1 : T1 * (p * r) ≤ T1 * K := Nat.mul_le_mul_left T1 hcase
      have h1' : T1 * 1 ≤ T1 * (p * r) := Nat.mul_le_mul_left T1 hprpos
      have hpos3 : 0 < T1 * (p * r) := Nat.mul_pos hT1.pos hprpos
      have hT2nd : ¬ T2 ∣ T1 * (p * r) := by
        intro h
        have := Nat.le_of_dvd hpos3 h
        omega
      have hom4 : (T2 * (T1 * (p * r))).primeFactors.card = 4 := by
        rw [om_prime_mul T2 (T1 * (p * r)) hT2 (by omega) hT2nd, hom3]
      have h2 : T2 * (T1 * (p * r)) ≤ T2 * (T1 * K) := Nat.mul_le_mul_left T2 h1
      have h2' : 1 * (T1 * (p * r)) ≤ T2 * (T1 * (p * r)) := Nat.mul_le_mul_right _ hT2.pos
      have h3 : 1 * (T1 * K) ≤ T2 * (T1 * K) := Nat.mul_le_mul_right _ hT2.pos
      by_cases hw3 : (b k).primeFactors.card = 3
      · have hle : b (k + 1) ≤ T2 * (T1 * (p * r)) :=
          cand k r (T2 * (T1 * (p * r))) hrp hrb
            (Dvd.dvd.mul_left (Dvd.dvd.mul_left (Dvd.intro_left p rfl) T1) T2) (by omega)
            (by rw [hom4, hw3]; omega)
            (never (T2 * (T1 * (p * r))) (by omega)
              (Dvd.dvd.mul_left (Dvd.dvd.mul_left (Dvd.intro r rfl) T1) T2))
        omega
      · have hle : b (k + 1) ≤ T1 * (p * r) :=
          cand k r (T1 * (p * r)) hrp hrb (Dvd.dvd.mul_left (Dvd.intro_left p rfl) T1) hpos3
            (by rw [hom3]; exact Ne.symm hw3)
            (never (T1 * (p * r)) (by omega) (Dvd.dvd.mul_left (Dvd.intro r rfl) T1))
        omega
  have stepB : ∀ k, M ≤ k → (b (k + 1)).Prime ∧ b (k + 1) ∣ b k := by
    intro k hk
    obtain ⟨hle, r1, hr1p, hr1b, hr1b', hrr1⟩ := stepA k hk
    obtain ⟨hle2, _⟩ := stepA (k + 1) (by omega)
    have hbig2 := hN' (k + 1 + 1) (by omega)
    obtain ⟨c, hc⟩ := hr1b'
    have hbpos : 0 < b (k + 1) := by
      have := two_le_b (k + 1)
      omega
    have hc_pos : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · rw [h] at hc
        omega
      · exact h
    have hr1pos : 0 < r1 := hr1p.pos
    have hc_le : c ≤ 5 * p := by
      have h1 : 5 * p * (b k).minFac ≤ 5 * p * r1 := Nat.mul_le_mul_left _ hrr1
      have h2 : r1 * c ≤ r1 * (5 * p) := by
        rw [← hc, Nat.mul_comm r1 (5 * p)]
        omega
      exact Nat.le_of_mul_le_mul_left h2 hr1pos
    have hc1 : c = 1 := by
      by_contra hne
      have hc2 : 2 ≤ c := by omega
      have hmf : (c.minFac).Prime := Nat.minFac_prime (by omega)
      have hdvd : c.minFac ∣ b (k + 1) := by
        rw [hc]
        exact Dvd.dvd.mul_left (Nat.minFac_dvd c) r1
      have h1 : (b (k + 1)).minFac ≤ c.minFac := Nat.minFac_le_of_dvd hmf.two_le hdvd
      have h2 : c.minFac ≤ c := Nat.minFac_le hc_pos
      have h3 : 5 * p * (b (k + 1)).minFac ≤ 5 * p * (5 * p) :=
        Nat.mul_le_mul_left _ (by omega)
      have h4 : 5 * p * (5 * p) = 25 * p * p := by ring
      omega
    rw [hc1, mul_one] at hc
    rw [hc]
    exact ⟨hr1p, hr1b⟩
  obtain ⟨hp1, _⟩ := stepB M (le_refl M)
  obtain ⟨hp2', hd2⟩ := stepB (M + 1) (by omega)
  have heq : b (M + 1 + 1) = b (M + 1) := (Nat.prime_dvd_prime_iff_eq hp2' hp1).mp hd2
  have := b_inj heq
  omega

theorem all_terms (m : ℕ) (hm : 2 ≤ m) : ∃ j, b j = m := by
  by_contra hno
  push_neg at hno
  have hp := Nat.minFac_prime (by omega : m ≠ 1)
  have hpm := Nat.minFac_dvd m
  obtain ⟨p, hpdef⟩ : ∃ p, p = m.minFac := ⟨_, rfl⟩
  rw [← hpdef] at hp hpm
  have hp2 := hp.two_le
  obtain ⟨N1, hN1⟩ := b_large m
  -- a late multiple of `p` has as many distinct prime factors as `m`
  have same : ∀ k, N1 ≤ k → p ∣ b k → (b k).primeFactors.card = m.primeFactors.card := by
    intro k hk hpk
    by_contra hne
    have hle := cand k p m hp hpk hpm (by omega) (Ne.symm hne) hno
    have := hN1 (k + 1) (by omega)
    omega
  by_cases hw : m.primeFactors.card = 1
  · obtain ⟨k, hk, hpk⟩ := prime_inf p hp N1
    have hcard : (b k).primeFactors.card = 1 := by rw [same k hk hpk, hw]
    have hb2 := two_le_b k
    have hmem := b_succ_mem k hb2
    obtain ⟨q, hqp, hqb', hqb⟩ := common_prime _ _ hmem.2.2.1
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
    have hpz : p ∈ (b k).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpk, by omega⟩
    have hqz : q ∈ (b k).primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqb, by omega⟩
    rw [hz] at hpz hqz
    have hqp' : q = p := by
      rw [Finset.mem_singleton.mp hpz, Finset.mem_singleton.mp hqz]
    rw [hqp'] at hqb'
    have hcard' := same (k + 1) (by omega) hqb'
    exact hmem.2.2.2 (by rw [hcard', hw, hcard])
  · obtain ⟨K1, hK1⟩ := early_bound N1
    have hbigE : K1 + 1 < p ^ (K1 + 1) := Nat.lt_pow_self hp.one_lt
    have homE : (p ^ (K1 + 1)).primeFactors.card = 1 := om_prime_pow p (K1 + 1) hp (by omega)
    have hpE : p ∣ p ^ (K1 + 1) := dvd_pow_self p (by omega)
    have neverE : ∀ j, b j ≠ p ^ (K1 + 1) := by
      intro j hj
      rcases Nat.lt_or_ge j N1 with hlt | hge
      · have := hK1 j hlt
        omega
      · have h1 := same j hge (by rw [hj]; exact hpE)
        rw [hj, homE] at h1
        exact hw h1.symm
    obtain ⟨N2, hN2⟩ := b_large (p ^ (K1 + 1))
    obtain ⟨k, hk, hpk⟩ := prime_inf p hp (max N1 N2)
    have hk1 : N1 ≤ k := le_trans (le_max_left _ _) hk
    have hk2 : N2 ≤ k := le_trans (le_max_right _ _) hk
    have hsame := same k hk1 hpk
    have hle := cand k p (p ^ (K1 + 1)) hp hpk hpE (by omega)
      (by rw [homE, hsame]; exact Ne.symm hw) neverE
    have := hN2 (k + 1) (by omega)
    omega

theorem length_terms (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [terms_succ, List.length_cons, ih]

theorem rev_getD (k : ℕ) : ∀ n, k ≤ n → ∀ i, i < k + 2 →
    (terms n).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => intro i _; rfl
  | succ n hn ih =>
    intro i hi
    rw [terms_succ, List.reverse_cons,
      List.getD_append _ _ _ _ (by rw [List.length_reverse, length_terms]; omega)]
    exact ih i hi

theorem rev_last (l : List ℕ) (x : ℕ) : (x :: l).reverse.getD l.length 0 = x := by
  rw [List.reverse_cons, List.getD_append_right _ _ _ _ (by rw [List.length_reverse])]
  simp

theorem a_one : a 1 = 1 := by
  have h := rev_getD 0 1 (by omega) 0 (by omega)
  have ha : a 1 = (terms 1).reverse.getD 0 0 := by
    unfold a
    rw [if_neg (by omega)]
  rw [ha, h]
  rfl

theorem a_add_two (k : ℕ) : a (k + 2) = b k := by
  have h := rev_getD k (k + 2) (by omega) (k + 1) (by omega)
  have ha : a (k + 2) = (terms (k + 2)).reverse.getD (k + 1) 0 := by
    unfold a
    rw [if_neg (by omega)]
    rfl
  rw [ha, h]
  cases k with
  | zero => rfl
  | succ j =>
    have h2 := rev_last (terms j) (next (terms j))
    rw [length_terms] at h2
    rw [terms_succ, h2, b_succ]

theorem perm : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have hn' : 1 ≤ n := hn
    show 1 ≤ a n
    rcases Nat.lt_or_ge n 2 with h | h
    · have h1 : n = 1 := by omega
      rw [h1, a_one]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      rw [a_add_two]
      have := two_le_b k
      omega
  · intro n hn n' hn' heq
    have hn1 : 1 ≤ n := hn
    have hn2 : 1 ≤ n' := hn'
    rcases Nat.lt_or_ge n 2 with h | h <;> rcases Nat.lt_or_ge n' 2 with h' | h'
    · omega
    · have h1 : n = 1 := by omega
      obtain ⟨k, rfl⟩ : ∃ k, n' = k + 2 := ⟨n' - 2, by omega⟩
      rw [h1, a_one, a_add_two] at heq
      have := two_le_b k
      omega
    · have h1 : n' = 1 := by omega
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      rw [h1, a_one, a_add_two] at heq
      have := two_le_b k
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      obtain ⟨k', rfl⟩ : ∃ k', n' = k' + 2 := ⟨n' - 2, by omega⟩
      rw [a_add_two, a_add_two] at heq
      have := b_inj heq
      omega
  · intro m hm
    have hm' : 1 ≤ m := hm
    rcases Nat.lt_or_ge m 2 with h | h
    · refine ⟨1, by show 1 ≤ 1; omega, ?_⟩
      rw [a_one]
      omega
    · obtain ⟨j, hj⟩ := all_terms m h
      exact ⟨j + 2, by show 1 ≤ j + 2; omega, by rw [a_add_two, hj]⟩

end OMA.P_oeis_a372975_R1_H1

theorem OMA.solution : OMA.R_oeis_a372975_R1.H1 := OMA.P_oeis_a372975_R1_H1.perm
