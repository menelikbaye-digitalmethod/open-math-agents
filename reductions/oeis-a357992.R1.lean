import OMAStatements.S_oeis_a357992

-- Reduction oeis-a357992.R1 of A357992: a(1)=1,a(2)=2,a(3)=3. Thereafter, if there are prime divisors p of a(n-2) which do not divide a(n-1), a(n) is the least novel mult
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Proved here:
--   * `seq_inj`: the terms are pairwise distinct (novelty in `Admissible`);
--   * `appears` (EKG-style, Lagarias-Rains-Sloane Lemma 1 analogue): if a prime p lies in
--     newPrimes (a (n+1)) (a (n+2)) for infinitely many n, then every multiple k*p occurs
--     (otherwise k*p is admissible at all those steps, so infinitely many distinct terms are <= k*p);
--   * `even_before`: under H2, when 2p occurs (p prime >= 5) the step was driven by the prime 2
--     (or by rad = 2), so 2p was the least novel even number: every smaller even number occurred earlier;
--   * prime order: under H3 a prime p >= 5 occurs two steps after 2p, and 2q precedes 2p for q < p.
-- Left open:
--   H1 (surjectivity core): every prime is a new prime (newPrimes) of the step infinitely often.
--   H2 (local): if a(n+3) = 2p with p prime >= 5, then p does not divide a(n+1).
--   H3 (local): if a(i) = p with p prime >= 5, then a(i-2) = 2p.
-- Numerics: H2 and H3 hold for every prime occurring in the first 30000 terms; the number of steps
-- where p is new grows steadily for each p. (Note: the first multiple of p need not be 2p: 39 precedes 26.)

namespace OMA.R_oeis_a357992_R1

open OMA.S_oeis_a357992

def H1 : Prop := ∀ a : ℕ → ℕ, IsSeq a → ∀ p : ℕ, p.Prime →
    ∀ N : ℕ, ∃ n ≥ N, p ∈ newPrimes (a (n + 1)) (a (n + 2))

def H2 : Prop := ∀ a : ℕ → ℕ, IsSeq a → ∀ n p : ℕ, p.Prime → 5 ≤ p →
    a (n + 3) = 2 * p → ¬ p ∣ a (n + 1)

def H3 : Prop := ∀ a : ℕ → ℕ, IsSeq a → ∀ i p : ℕ, p.Prime → 5 ≤ p →
    a i = p → 2 ≤ i ∧ a (i - 2) = 2 * p

theorem seq_inj (a : ℕ → ℕ) (h : IsSeq a) : ∀ i j, a i = a j → i = j := by
  obtain ⟨h0, h1, h2, hs⟩ := h
  have key : ∀ i j, i < j → a i ≠ a j := by
    intro i j hij
    by_cases hj : 3 ≤ j
    · obtain ⟨n, rfl⟩ : ∃ n, j = n + 3 := ⟨j - 3, by omega⟩
      exact (hs n).1.2.1 i (by omega)
    · interval_cases j <;> interval_cases i <;> simp [h0, h1, h2]
  intro i j hij
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd hij (key i j hlt)
  · exact heq
  · exact absurd hij.symm (key j i hgt)

theorem appears (a : ℕ → ℕ) (h : IsSeq a) (p : ℕ) (hp : p.Prime)
    (hinf : ∀ N : ℕ, ∃ n ≥ N, p ∈ newPrimes (a (n + 1)) (a (n + 2)))
    (k : ℕ) (hk : 0 < k) : ∃ i, a i = k * p := by
  by_contra hne
  simp only [not_exists] at hne
  have hle : ∀ n, p ∈ newPrimes (a (n + 1)) (a (n + 2)) → a (n + 3) ≤ k * p := by
    intro n hn
    apply (h.2.2.2 n).2
    refine ⟨Nat.mul_pos hk hp.pos, fun j _ => hne j, Or.inl ⟨p, hn, dvd_mul_left p k⟩⟩
  let S : Set ℕ := {n | p ∈ newPrimes (a (n + 1)) (a (n + 2))}
  have hS : S.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨n, hn, hmem⟩ := hinf (N + 1)
    exact ⟨n, hmem, by omega⟩
  have hmaps : Set.MapsTo (fun n => a (n + 3)) S (Set.Iic (k * p)) :=
    fun n hn => hle n hn
  obtain ⟨x, _, y, _, hxy, hfxy⟩ :=
    hS.exists_ne_map_eq_of_mapsTo hmaps (Set.finite_Iic _)
  exact hxy (by have := seq_inj a h _ _ hfxy; omega)

theorem surj (hH1 : H1) (a : ℕ → ℕ) (h : IsSeq a) (m : ℕ) (hm : 0 < m) :
    ∃ n, a n = m := by
  by_cases h1 : m = 1
  · exact ⟨0, by rw [h.1, h1]⟩
  · have hp : m.minFac.Prime := Nat.minFac_prime h1
    obtain ⟨k, hk⟩ := Nat.minFac_dvd m
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [h0] at hk; omega
      · exact h0
    obtain ⟨i, hi⟩ := appears a h _ hp (hH1 a h _ hp) k hk0
    exact ⟨i, by rw [hi, mul_comm]; exact hk.symm⟩

theorem rad_dvd_two (x p : ℕ) (hp : p.Prime) (hx : ¬ p ∣ x) (hr : rad x ∣ 2 * p) :
    rad x ∣ 2 := by
  have hsub : x.primeFactors ⊆ {2} := by
    intro r hr'
    have hrp := Nat.prime_of_mem_primeFactors hr'
    have hrx := Nat.dvd_of_mem_primeFactors hr'
    have hrr : r ∣ rad x := Finset.dvd_prod_of_mem _ hr'
    have h2p : r ∣ 2 * p := dvd_trans hrr hr
    rcases (Nat.Prime.dvd_mul hrp).mp h2p with h2 | h2
    · simpa using (Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp h2
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hrp hp).mp h2 ▸ hrx) hx
  have := Finset.prod_dvd_prod_of_subset _ _ (fun r => r) hsub
  simpa [rad] using this

/-- With `H2`, when `2p` occurs, every smaller even number already occurred. -/
theorem even_before (hH2 : H2) (a : ℕ → ℕ) (h : IsSeq a) (p : ℕ) (hp : p.Prime)
    (hp5 : 5 ≤ p) (t : ℕ) (ht : a t = 2 * p) (m : ℕ) (hm0 : 0 < m) (hme : 2 ∣ m)
    (hmp : m < 2 * p) : ∃ s < t, a s = m := by
  obtain ⟨h0, h1, h2, hs⟩ := h
  have ht3 : 3 ≤ t := by
    by_contra hlt
    interval_cases t <;> simp_all <;> omega
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 3 := ⟨t - 3, by omega⟩
  have hnp : ¬ p ∣ a (n + 1) := hH2 a ⟨h0, h1, h2, hs⟩ n p hp hp5 ht
  by_contra hne
  simp only [not_exists, not_and] at hne
  have hadm : Admissible a n m := by
    refine ⟨hm0, fun k hk => hne k (by omega), ?_⟩
    rcases (hs n).1.2.2 with ⟨r, hr, hrd⟩ | ⟨hempty, hrad⟩
    · left
      refine ⟨r, hr, ?_⟩
      have hr' := (Finset.mem_filter.mp hr).1
      have hrp := Nat.prime_of_mem_primeFactors hr'
      have hrx := Nat.dvd_of_mem_primeFactors hr'
      rw [ht] at hrd
      rcases (Nat.Prime.dvd_mul hrp).mp hrd with h2' | h2'
      · rw [(Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp h2']; exact hme
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hrp hp).mp h2' ▸ hrx) hnp
    · right
      refine ⟨hempty, ?_⟩
      rw [ht] at hrad
      exact dvd_trans (rad_dvd_two _ p hp hnp hrad) hme
  have := (hs n).2 hadm
  omega

theorem order (hH2 : H2) (hH3 : H3) (a : ℕ → ℕ) (h : IsSeq a) (i j : ℕ)
    (hi : (a i).Prime) (hj : (a j).Prime) (hij : a i < a j) : i < j := by
  have hinj := seq_inj a h
  obtain ⟨h0, h1, h2, hs⟩ := h
  have big : ∀ k, 3 ≤ k → (a k).Prime → 5 ≤ a k := by
    intro k hk hpk
    have hk1 : a k ≠ 2 := fun he => by have := hinj k 1 (by rw [he, h1]); omega
    have hk2 : a k ≠ 3 := fun he => by have := hinj k 2 (by rw [he, h2]); omega
    have h2le := hpk.two_le
    by_contra hlt
    have : a k = 4 := by omega
    rw [this] at hpk
    exact absurd hpk (by decide)
  by_cases hi3 : 3 ≤ i
  · have hq5 := big i hi3 hi
    have hj3 : 3 ≤ j := by
      by_contra hlt
      interval_cases j <;> simp only [h0, h1, h2] at hij <;> omega
    have hp5 := big j hj3 hj
    obtain ⟨hi2, hai⟩ := hH3 a ⟨h0, h1, h2, hs⟩ i (a i) hi hq5 rfl
    obtain ⟨hj2, haj⟩ := hH3 a ⟨h0, h1, h2, hs⟩ j (a j) hj hp5 rfl
    obtain ⟨s, hs', has⟩ := even_before hH2 a ⟨h0, h1, h2, hs⟩ (a j) hj hp5 (j - 2) haj
      (2 * a i) (by omega) (dvd_mul_right 2 _) (by omega)
    have := hinj s (i - 2) (by rw [has, hai])
    omega
  · interval_cases i
    · rw [h0] at hi; exact absurd hi Nat.not_prime_one
    · by_contra hle
      interval_cases j <;> simp_all
    · by_contra hle
      interval_cases j <;> simp_all

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a357992.main := by
  intro hH1 hH2 hH3 a h
  exact ⟨surj hH1 a h, order hH2 hH3 a h⟩

end OMA.R_oeis_a357992_R1
