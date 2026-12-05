import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2

-- Credit: @astrobiopunk
-- Split off the unconditional small-prime estimate of Ford and Konyagin,
-- Divisibility of the central binomial coefficient, Proposition 1 with ℓ = 1.
-- Use x = N+9 and δ = 1/k, and sum the exceptional count over 18 shifts.
namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2

-- The next two lemmas are from the merged reduction
-- Erdos396.erdos_396.R1.H2.R1.H3.R1 (prime_hits_window and large_prime_window).
theorem prime_hits_window (a L p : ℕ) (hp : p.Prime)
    (h : p ∣ (a+L).descFactorial L) :
    ∃ j : ℕ, 0 < j ∧ j ≤ L ∧ p ∣ a+j := by
  induction L with
  | zero => simp [hp.not_dvd_one] at h
  | succ L ih =>
    change p ∣ (a+L+1).descFactorial (L+1) at h
    rw [Nat.succ_descFactorial_succ] at h
    obtain ht | ht := hp.dvd_mul.mp h
    · exact ⟨L+1, by omega, by omega, by simpa [Nat.add_assoc] using ht⟩
    · obtain ⟨j, hj, hjL, hd⟩ := ih ht
      exact ⟨j, hj, by omega, hd⟩

/-- Advancing a window by one can only decrease the central coefficient's
p-valuation at a multiple of p. If such a multiple is reached, all preceding
terms in the window are units at p, so the certificate there suffices. -/
theorem large_prime_window (a L p : ℕ) (hp : p.Prime) (hL : L < p)
    (h : ∀ j : ℕ, 0 < j → j ≤ L →
      (a+j).factorization p ≤ (a+j).centralBinom.factorization p) :
    ((a+L).descFactorial L).factorization p ≤ (a+L).centralBinom.factorization p := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hpos : (a+L).descFactorial L ≠ 0 := (Nat.descFactorial_pos.mpr (by omega)).ne'
    change ((a+L+1).descFactorial (L+1)).factorization p ≤ (a+L+1).centralBinom.factorization p
    rw [Nat.succ_descFactorial_succ,
      Nat.factorization_mul (show a+L+1 ≠ 0 by omega) hpos, Finsupp.add_apply]
    by_cases hd : p ∣ a+L+1
    · have hrest : ¬ p ∣ (a+L).descFactorial L := by
        intro hh
        obtain ⟨j, hj, hjL, hjp⟩ := prime_hits_window a L p hp hh
        have hdelta := Nat.dvd_sub hd hjp
        have := Nat.le_of_dvd (show 0 < (a+L+1)-(a+j) by omega) hdelta
        omega
      rw [Nat.factorization_eq_zero_of_not_dvd hrest, Nat.add_zero]
      simpa [Nat.add_assoc] using h (L+1) (by omega) (by omega)
    · rw [Nat.factorization_eq_zero_of_not_dvd hd, Nat.zero_add]
      apply le_trans (ih (by omega) (fun j hj hjL => h j hj (by omega)))
      have hdiv : (a+L).centralBinom ∣ (a+L+1) * (a+L+1).centralBinom := by
        rw [Nat.succ_mul_centralBinom_succ]
        exact dvd_mul_left _ _
      have hval := (Nat.factorization_le_iff_dvd (Nat.centralBinom_ne_zero (a+L))
        (mul_ne_zero (show a+L+1 ≠ 0 by omega) (Nat.centralBinom_ne_zero (a+L+1)))).mpr hdiv p
      simpa [Nat.factorization_mul (show a+L+1 ≠ 0 by omega) (Nat.centralBinom_ne_zero _),
        Nat.factorization_eq_zero_of_not_dvd hd] using hval

theorem hblock (n : ℕ) (hn : 9 ≤ n) (p : ℕ) (hp : p.Prime) (h17 : 17 < p)
    (h : ∀ t ∈ Finset.Icc (n - 8) n, t.factorization p ≤ t.centralBinom.factorization p) :
    (n.descFactorial 9).factorization p ≤ n.centralBinom.factorization p := by
  have shift : n - 9 + 9 = n := by omega
  have hwin := large_prime_window (n - 9) 9 p hp (by omega) (fun j hj hj9 =>
    h (n - 9 + j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  simpa only [shift] using hwin

/-- Joint density for the primes above the moving cutoff, with each binomial
coefficient evaluated at the individual integer whose factorization is tested. -/
def H1 : Prop := by
  classical
  exact ∃ C : ℕ, ∀ k : ℕ, 1 ≤ k → ∀ L : ℕ, ∃ N ≥ L,
    N < C * ((Finset.range N).filter (fun m => 9 ≤ m ∧
      ∀ t ∈ Finset.Icc (m - 8) (m + 9), ∀ p : ℕ, p.Prime → 17 < p →
        N < p ^ k → t.factorization p ≤ t.centralBinom.factorization p)).card

/-- The absolute density lost to small prime powers can be made arbitrarily small.
Proposition 1 applies at each t without conditioning on the large-prime tests. -/
def H2 : Prop := by
  classical
  exact ∀ D : ℕ, ∃ k : ℕ, 1 ≤ k ∧ ∃ L : ℕ, ∀ N ≥ L,
    D * ((Finset.range N).filter (fun m => 9 ≤ m ∧
      ∃ t ∈ Finset.Icc (m - 8) (m + 9), ∃ p : ℕ, p.Prime ∧ 17 < p ∧
        p ^ k ≤ N ∧ t.centralBinom.factorization p < t.factorization p)).card ≤ N

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2.H2 := by
  classical
  rintro ⟨C, hC⟩ hsmall
  refine ⟨2 * C, fun M => ?_⟩
  obtain ⟨k, hk, L, hL⟩ := hsmall (2 * C)
  obtain ⟨N, hN, hlarge⟩ := hC k hk (max M L)
  refine ⟨N, (le_max_left M L).trans hN, ?_⟩
  have hbad := hL N ((le_max_right M L).trans hN)
  let G := (Finset.range N).filter (fun m => 9 ≤ m ∧
    ∀ t ∈ Finset.Icc (m - 8) (m + 9), ∀ p : ℕ, p.Prime → 17 < p →
      N < p ^ k → t.factorization p ≤ t.centralBinom.factorization p)
  let B := (Finset.range N).filter (fun m => 9 ≤ m ∧
    ∃ t ∈ Finset.Icc (m - 8) (m + 9), ∃ p : ℕ, p.Prime ∧ 17 < p ∧
      p ^ k ≤ N ∧ t.centralBinom.factorization p < t.factorization p)
  let F := (Finset.range N).filter (fun m => 9 ≤ m ∧
    ∀ p : ℕ, p.Prime → 17 < p →
      (m.descFactorial 9).factorization p ≤ m.centralBinom.factorization p ∧
      ((m + 9).descFactorial 9).factorization p ≤ (m + 9).centralBinom.factorization p)
  change N < C * G.card at hlarge
  change (2 * C) * B.card ≤ N at hbad
  change N < (2 * C) * F.card
  have hsub : G ⊆ F ∪ B := by
    intro m hm
    obtain ⟨hr, hm9, htests⟩ := Finset.mem_filter.mp hm
    by_cases hb : m ∈ B
    · exact Finset.mem_union_right _ hb
    apply Finset.mem_union_left
    refine Finset.mem_filter.mpr ⟨hr, hm9, fun p hp h17 => ?_⟩
    have pass (t : ℕ) (ht : t ∈ Finset.Icc (m - 8) (m + 9)) :
        t.factorization p ≤ t.centralBinom.factorization p := by
      by_cases hcut : N < p ^ k
      · exact htests t ht p hp h17 hcut
      by_contra! hfail
      exact hb (Finset.mem_filter.mpr ⟨hr, hm9, t, ht, p, hp, h17, by omega, hfail⟩)
    constructor
    · apply hblock m hm9 p hp h17
      intro t ht
      exact pass t (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1,
        (Finset.mem_Icc.mp ht).2.trans (by omega)⟩)
    · apply hblock (m + 9) (by omega) p hp h17
      intro t ht
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp ht
      exact pass t (Finset.mem_Icc.mpr ⟨by omega, hhi⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le F B)
  have hmul := Nat.mul_le_mul_left C hcard
  rw [Nat.mul_add] at hmul
  rw [Nat.mul_assoc] at hbad ⊢
  omega

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2
