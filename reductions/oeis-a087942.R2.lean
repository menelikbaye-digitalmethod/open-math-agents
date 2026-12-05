import OMAStatements.S_oeis_a087942
import Mathlib

/-!
# Prime partitions and a restricted binary Goldbach condition

The ternary Goldbach theorem handles all odd inputs with at least three prime
factors, and all even inputs with at least four. At the even inputs left over,
the binary condition below is also necessary. The low-multiplicity cases and
the padding argument build on @loopstudioapp's reduction oeis-a087942.R1.
-/

namespace OMA.R_oeis_a087942_R2

open OMA.S_oeis_a087942

/-- The ternary Goldbach theorem, used as an explicit formal hypothesis. -/
def H1 : Prop := ∀ m : ℕ, Odd m → 7 ≤ m →
  ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = m

/-- A binary representation is needed only at twice a semiprime minus two,
after excluding the automatic representations with equal primes or with 3. -/
def H2 : Prop := ∀ p q : ℕ, p.Prime → q.Prime →
  ¬ (p * q - 1).Prime → ¬ (2 * (p * q) - 5).Prime →
  ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a + b = 2 * (p * q) - 2

lemma pow_le_of_factors {m q : ℕ} (hm : m ≠ 0) (hq : ∀ p ∈ m.primeFactorsList, q ≤ p) :
    q ^ m.primeFactorsList.length ≤ m := by
  have h := List.pow_card_le_prod m.primeFactorsList q hq
  rwa [Nat.prod_primeFactorsList hm] at h

lemma rep_two_prime (n : ℕ) : ∀ p ∈ Multiset.replicate n 2, p.Prime := by
  intro p hp
  rw [Multiset.eq_of_mem_replicate hp]
  exact Nat.prime_two

lemma two_pow_ge (k : ℕ) (hk : 3 ≤ k) : 2 * k + 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [pow_succ]
    omega

lemma factor_count_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).primeFactorsList.length = a.primeFactorsList.length + b.primeFactorsList.length := by
  simpa using (Nat.perm_primeFactorsList_mul ha hb).length_eq

lemma three_factors {m : ℕ} (hm : 1 < m) (he : Even m)
    (hk : m.primeFactorsList.length = 3) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = 2 * (p * q) := by
  obtain ⟨t, ht⟩ := even_iff_two_dvd.mp he
  have ht0 : t ≠ 0 := by omega
  rw [ht, factor_count_mul (by decide : 2 ≠ 0) ht0, Nat.primeFactorsList_prime Nat.prime_two] at hk
  simp only [List.length_cons, List.length_nil, zero_add] at hk
  obtain ⟨p, q, hlist⟩ := List.length_eq_two.mp (show t.primeFactorsList.length = 2 by omega)
  have prod := Nat.prod_primeFactorsList ht0
  rw [hlist] at prod
  simp at prod
  exact ⟨p, q, Nat.prime_of_mem_primeFactorsList (by rw [hlist]; simp),
    Nat.prime_of_mem_primeFactorsList (by rw [hlist]; simp), by rw [ht, prod]⟩

lemma three_partition_iff {m : ℕ} (hm : 2 ≤ m) (he : Even m)
    (hk : m.primeFactorsList.length = 3) :
    HasPrimePartition m ↔ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a + b = m - 2 := by
  constructor
  · rintro ⟨s, hs, hcard, hsum⟩
    obtain ⟨a, b, c, rfl⟩ := Multiset.card_eq_three.mp (hcard.trans hk)
    have ha := hs a (by simp)
    have hb := hs b (by simp)
    have hc := hs c (by simp)
    simp at hsum
    obtain ⟨t, ht⟩ := he
    rcases ha.eq_two_or_odd with h | h
    · exact ⟨b, c, hb, hc, by omega⟩
    rcases hb.eq_two_or_odd with h' | h'
    · exact ⟨a, c, ha, hc, by omega⟩
    rcases hc.eq_two_or_odd with h'' | h''
    · exact ⟨a, b, ha, hb, by omega⟩
    · omega
  · rintro ⟨a, b, ha, hb, hab⟩
    refine ⟨{2, a, b}, ?_, by simp [hk], by simp; omega⟩
    intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl
    · exact Nat.prime_two
    · exact ha
    · exact hb

lemma restricted_binary (h2 : H2) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a + b = 2 * (p * q) - 2 := by
  have large : 4 ≤ p * q := Nat.mul_le_mul hp.two_le hq.two_le
  by_cases center : (p * q - 1).Prime
  · exact ⟨p * q - 1, p * q - 1, center, center, by omega⟩
  by_cases three : (2 * (p * q) - 5).Prime
  · exact ⟨3, 2 * (p * q) - 5, Nat.prime_three, three, by omega⟩
  exact h2 p q hp hq center three

/-- The restricted binary condition follows unconditionally from the proposed
classification, even without any ternary Goldbach assumption. -/
lemma necessary (classification : type_of% @OMA.S_oeis_a087942.main) : H2 := by
  intro p q hp hq _ _
  have large : 4 ≤ p * q := Nat.mul_le_mul hp.two_le hq.two_le
  have he : Even (2 * (p * q)) := even_iff_two_dvd.mpr (dvd_mul_right _ _)
  have hk : (2 * (p * q)).primeFactorsList.length = 3 := by
    rw [factor_count_mul (by decide : 2 ≠ 0) (Nat.mul_ne_zero hp.ne_zero hq.ne_zero),
      factor_count_mul hp.ne_zero hq.ne_zero, Nat.primeFactorsList_prime Nat.prime_two,
      Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq]
    rfl
  apply (three_partition_iff (by omega) he hk).mp
  by_contra h
  have hbad := ((classification _ (by omega)).mp h).2.1
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087942.main := by
  intro h1 h2 m hm
  have hm0 : m ≠ 0 := by omega
  set k := m.primeFactorsList.length with hk
  constructor
  · intro hno
    -- contrapositive: in every other case a partition exists
    by_contra hnot
    apply hno
    have hk0 : k ≠ 0 := by
      intro h0
      rw [hk, List.length_eq_zero_iff, Nat.primeFactorsList_eq_nil] at h0
      omega
    rcases Nat.lt_or_ge k 3 with hk3 | hk3
    · have hk12 : k = 1 ∨ k = 2 := by omega
      rcases hk12 with hk1 | hk2
      · obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 hk1
        have hprod := Nat.prod_primeFactorsList hm0
        rw [ha] at hprod
        simp at hprod
        have hpa : a.Prime := Nat.prime_of_mem_primeFactorsList (by rw [ha]; simp)
        refine ⟨{a}, ?_, ?_, ?_⟩
        · intro p hp
          rw [Multiset.mem_singleton] at hp
          rw [hp]; exact hpa
        · simp [← hk, hk1]
        · simp [hprod]
      · obtain ⟨a, b, hab⟩ := List.length_eq_two.1 hk2
        have hprod := Nat.prod_primeFactorsList hm0
        rw [hab] at hprod
        simp at hprod
        have hpa : a.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hab]; simp)
        have hpb : b.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hab]; simp)
        rcases Nat.even_or_odd m with he | ho
        · -- m = a * b even, so a = 2 or b = 2
          have h2 : 2 ∣ a * b := by rw [hprod]; exact even_iff_two_dvd.1 he
          rcases (Nat.Prime.dvd_mul Nat.prime_two).1 h2 with h | h
          · have ha2 : a = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpa).1 h).symm
            refine ⟨{b, b}, ?_, ?_, ?_⟩
            · intro p hp
              simp at hp
              rw [hp]; exact hpb
            · simp [← hk, hk2]
            · simp; rw [← hprod, ha2]; ring
          · have hb2 : b = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpb).1 h).symm
            refine ⟨{a, a}, ?_, ?_, ?_⟩
            · intro p hp
              simp at hp
              rw [hp]; exact hpa
            · simp [← hk, hk2]
            · simp; rw [← hprod, hb2]; ring
        · have hm2 : (m - 2).Prime := by
            by_contra hc
            exact hnot ⟨ho, hk2.symm ▸ rfl, hc⟩
          have hm3 : 3 ≤ m := by
            have := hpa.two_le; have := hpb.two_le
            rw [← hprod]; nlinarith
          refine ⟨{2, m - 2}, ?_, ?_, ?_⟩
          · intro p hp
            simp at hp
            rcases hp with rfl | rfl
            · exact Nat.prime_two
            · exact hm2
          · simp [← hk, hk2]
          · simp; omega
    · have hfac : ∀ p ∈ m.primeFactorsList, 2 ≤ p :=
        fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le
      have hpow2 := pow_le_of_factors hm0 hfac
      rw [← hk] at hpow2
      have hk2 : 2 * k + 2 ≤ 2 ^ k := two_pow_ge k hk3
      rcases Nat.even_or_odd m with he | ho
      · by_cases hk' : k = 3
        · obtain ⟨p, q, hp, hq, hmul⟩ := three_factors hm he hk'
          apply (three_partition_iff (by omega) he hk').mpr
          rw [hmul]
          exact restricted_binary h2 hp hq
        · have hk4 : 4 ≤ k := by omega
          obtain ⟨a, b, c, ha, hb, hc, habc⟩ := h1 (m - 2 * (k - 4) - 3)
            (by
              obtain ⟨t, ht⟩ := he
              exact ⟨t - (k - 4) - 2, by omega⟩)
            (by omega)
          refine ⟨Multiset.replicate (k - 4) 2 + {3, a, b, c}, ?_, ?_, ?_⟩
          · intro p hp
            rcases Multiset.mem_add.mp hp with h | h
            · exact rep_two_prime _ p h
            · simp at h
              rcases h with rfl | rfl | rfl | rfl
              · exact Nat.prime_three
              · exact ha
              · exact hb
              · exact hc
          · simp [← hk]; omega
          · simp [Multiset.sum_replicate]; omega
      · obtain ⟨a, b, c, ha, hb, hc, habc⟩ := h1 (m - 2 * (k - 3))
          (by
            rcases ho with ⟨t, ht⟩
            exact ⟨t - (k - 3), by omega⟩)
          (by omega)
        refine ⟨Multiset.replicate (k - 3) 2 + {a, b, c}, ?_, ?_, ?_⟩
        · intro p hp
          rw [Multiset.mem_add] at hp
          rcases hp with hp | hp
          · exact rep_two_prime _ p hp
          · simp at hp
            rcases hp with rfl | rfl | rfl
            · exact ha
            · exact hb
            · exact hc
        · simp [← hk]; omega
        · simp [Multiset.sum_replicate]; omega
  · rintro ⟨ho, hk2, hm2⟩ ⟨s, hs, hc, hsum⟩
    rw [← hk, hk2] at hc
    obtain ⟨p, q, rfl⟩ : ∃ p q, s = {p, q} := by
      rcases Multiset.card_eq_two.1 hc with ⟨p, q, h⟩
      exact ⟨p, q, h⟩
    simp at hsum
    have hp := hs p (by simp)
    have hq := hs q (by simp)
    rcases hp.eq_two_or_odd' with h | h
    · subst h
      apply hm2
      rw [show m - 2 = q by omega]
      exact hq
    · rcases hq.eq_two_or_odd' with h' | h'
      · subst h'
        apply hm2
        rw [show m - 2 = p by omega]
        exact hp
      · rcases h with ⟨t, ht⟩
        rcases h' with ⟨t', ht'⟩
        rcases ho with ⟨u, hu⟩
        omega

end OMA.R_oeis_a087942_R2
