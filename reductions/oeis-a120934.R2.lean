import OMAStatements.S_oeis_a120934

-- Reduction oeis-a120934.R2 of A120934: Least prime p such that the interval [p,p+log(p)] contains n primes.
-- Credit: @goncalomsdias
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Both hypotheses are known theorems, so this reduction shows the conjecture holds.
--   H1: for every m some prime p has at least m primes in [p, p + floor(log p)]. This follows
--       from Maynard-Tao (bounded gaps between m consecutive primes): take a cluster of m primes
--       of bounded width H with first prime p > e^(H+1).
--   H2: eventually pi(x) log x <= (3/2) x, a Chebyshev-type bound (Rosser-Schoenfeld give
--       pi(x) < 1.26 x / log x for x > 1; the prime number theorem also implies it).
-- Proof of main. n = 1 is p = 2. For n >= 2 write c(p) for the window count and p_k for the
-- k-th prime.
--   (i) c(p_{k+1}) >= c(p_k) - 1: every prime of the old window other than p_k lies in the new
--       one.
--   (ii) If c(p_k) >= n+1 for all k >= a, then p_{k+n} <= p_k + log p_k. Iterating gives
--        pi(x) >= 2(x - p_a)/log x along x = p_{a+jn}, which contradicts H2. So the count drops
--        to <= n after the H1 prime.
--   (iii) A discrete intermediate value argument along the primes then gives c(p) = n exactly.

namespace OMA.R_oeis_a120934_R2
open OMA.S_oeis_a120934

def H1 : Prop := ∀ m : ℕ, ∃ p : ℕ, p.Prime ∧ m ≤ primesInLogInterval p

def H2 : Prop := ∃ X : ℕ, ∀ x : ℕ, X ≤ x → (Nat.primeCounting x : ℝ) * Real.log x ≤ 3 / 2 * x


lemma P_prime (k : ℕ) : ((Nat.nth Nat.Prime) k).Prime := Nat.prime_nth_prime k

lemma P_mono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma L_mono {a b : ℕ} (h : a ≤ b) :
    Nat.floor (Real.log (a : ℝ)) ≤ Nat.floor (Real.log (b : ℝ)) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · exact Nat.floor_le_floor (Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast h))

/-- Prime `q` with `(Nat.nth Nat.Prime) k ≤ q` and no prime index in between: index of a prime. -/
lemma prime_eq_P {q : ℕ} (hq : q.Prime) : (Nat.nth Nat.Prime) (Nat.count Nat.Prime q) = q :=
  Nat.nth_count hq

/-- Moving to the next prime loses at most one prime from the window. -/
lemma step (k : ℕ) : primesInLogInterval ((Nat.nth Nat.Prime) k) ≤ primesInLogInterval ((Nat.nth Nat.Prime) (k + 1)) + 1 := by
  unfold primesInLogInterval
  have hsub : (Finset.Icc ((Nat.nth Nat.Prime) k) ((Nat.nth Nat.Prime) k + Nat.floor (Real.log ((Nat.nth Nat.Prime) k : ℝ)))).filter Nat.Prime ⊆
      insert ((Nat.nth Nat.Prime) k) ((Finset.Icc ((Nat.nth Nat.Prime) (k + 1)) ((Nat.nth Nat.Prime) (k + 1) + Nat.floor (Real.log ((Nat.nth Nat.Prime) (k + 1) : ℝ)))).filter Nat.Prime) := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq
    rcases eq_or_ne q ((Nat.nth Nat.Prime) k) with h | h
    · exact Finset.mem_insert.2 (Or.inl h)
    · apply Finset.mem_insert.2; right
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have hlt : (Nat.nth Nat.Prime) k < q := lt_of_le_of_ne hq.1.1 (Ne.symm h)
      have hidx : k < Nat.count Nat.Prime q := by
        by_contra hc; push Not at hc
        have := P_mono.monotone hc
        rw [prime_eq_P hq.2] at this; omega
      have h1 : (Nat.nth Nat.Prime) (k + 1) ≤ q := by
        rw [← prime_eq_P hq.2]; exact P_mono.monotone hidx
      refine ⟨⟨h1, ?_⟩, hq.2⟩
      have h2 := L_mono (le_of_lt (P_mono (show k < k + 1 by omega)))
      have h3 := hq.1.2
      have h4 := le_of_lt (P_mono (show k < k + 1 by omega))
      omega
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-- Many primes in the window force a short gap over `n` steps. -/
lemma window_gap (k n : ℕ) (h : n + 1 ≤ primesInLogInterval ((Nat.nth Nat.Prime) k)) :
    (Nat.nth Nat.Prime) (k + n) ≤ (Nat.nth Nat.Prime) k + Nat.floor (Real.log ((Nat.nth Nat.Prime) k : ℝ)) := by
  unfold primesInLogInterval at h
  set S := (Finset.Icc ((Nat.nth Nat.Prime) k) ((Nat.nth Nat.Prime) k + Nat.floor (Real.log ((Nat.nth Nat.Prime) k : ℝ)))).filter Nat.Prime
  by_contra hc; push Not at hc
  have himg : S.image (Nat.count Nat.Prime) ⊆ Finset.Ico k (k + n) := by
    intro j hj
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hj
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hq
    simp only [Finset.mem_Ico]
    constructor
    · by_contra hc'; push Not at hc'
      have := P_mono hc'; rw [prime_eq_P hq.2] at this; omega
    · by_contra hc'; push Not at hc'
      have := P_mono.monotone hc'; rw [prime_eq_P hq.2] at this; omega
  have hinj : Set.InjOn (Nat.count Nat.Prime) S := by
    intro a ha b hb hab
    simp only [S, Finset.coe_filter, Set.mem_setOf_eq] at ha hb
    rw [← prime_eq_P ha.2, ← prime_eq_P hb.2, hab]
  have := Finset.card_le_card himg
  rw [Finset.card_image_of_injOn hinj] at this
  simp at this; omega

/-- Discrete intermediate value theorem along the primes. -/
lemma ivt (n a b : ℕ) (hab : a ≤ b) (ha : n ≤ primesInLogInterval ((Nat.nth Nat.Prime) a))
    (hb : primesInLogInterval ((Nat.nth Nat.Prime) b) ≤ n) : ∃ k, primesInLogInterval ((Nat.nth Nat.Prime) k) = n := by
  have hex : ∃ j, primesInLogInterval ((Nat.nth Nat.Prime) (a + j)) ≤ n := ⟨b - a, by rwa [Nat.add_sub_cancel' hab]⟩
  classical
  let j := Nat.find hex
  have hj : primesInLogInterval ((Nat.nth Nat.Prime) (a + j)) ≤ n := Nat.find_spec hex
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · refine ⟨a, ?_⟩
    have : primesInLogInterval ((Nat.nth Nat.Prime) (a + 0)) ≤ n := h0 ▸ hj
    simp at this; omega
  · have hprev : ¬ primesInLogInterval ((Nat.nth Nat.Prime) (a + (j - 1))) ≤ n := Nat.find_min hex (by omega)
    have hs := step (a + (j - 1))
    rw [show a + (j - 1) + 1 = a + j by omega] at hs
    exact ⟨a + j, by omega⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a120934.main := by
  intro h1 h2 n hn
  rcases eq_or_lt_of_le hn with rfl | hn2
  · refine ⟨2, Nat.prime_two, ?_⟩
    unfold primesInLogInterval
    have : Nat.floor (Real.log ((2 : ℕ) : ℝ)) = 0 := by
      rw [Nat.floor_eq_zero]; push_cast
      have := Real.log_two_lt_d9; linarith
    rw [this]; decide
  obtain ⟨p, hp, hcp⟩ := h1 n
  set a := Nat.count Nat.Prime p
  have hpa : (Nat.nth Nat.Prime) a = p := prime_eq_P hp
  -- some later prime has at most `n` primes in its window
  have hlater : ∃ b, a ≤ b ∧ primesInLogInterval ((Nat.nth Nat.Prime) b) ≤ n := by
    by_contra hcon; push Not at hcon
    have hgap : ∀ k, a ≤ k → (Nat.nth Nat.Prime) (k + n) ≤ (Nat.nth Nat.Prime) k + Nat.floor (Real.log ((Nat.nth Nat.Prime) k : ℝ)) :=
      fun k hk => window_gap k n (hcon k hk)
    -- iterate
    have hiter : ∀ j : ℕ, ((Nat.nth Nat.Prime) (a + j * n) : ℝ) ≤ (Nat.nth Nat.Prime) a + j * Real.log ((Nat.nth Nat.Prime) (a + j * n)) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have hg := hgap (a + j * n) (by omega)
        rw [show a + j * n + n = a + (j + 1) * n by ring] at hg
        have hmono : (Nat.nth Nat.Prime) (a + j * n) ≤ (Nat.nth Nat.Prime) (a + (j + 1) * n) :=
          P_mono.monotone (by nlinarith)
        have hlog1 : Real.log ((Nat.nth Nat.Prime) (a + j * n)) ≤ Real.log ((Nat.nth Nat.Prime) (a + (j + 1) * n)) :=
          Real.log_le_log (by exact_mod_cast (P_prime _).pos) (by exact_mod_cast hmono)
        have hfl : (Nat.floor (Real.log ((Nat.nth Nat.Prime) (a + j * n) : ℝ)) : ℝ) ≤ Real.log ((Nat.nth Nat.Prime) (a + j * n)) :=
          Nat.floor_le (Real.log_nonneg (by exact_mod_cast (P_prime _).one_lt.le))
        have hg' : ((Nat.nth Nat.Prime) (a + (j + 1) * n) : ℝ) ≤ (Nat.nth Nat.Prime) (a + j * n) +
            (Nat.floor (Real.log ((Nat.nth Nat.Prime) (a + j * n) : ℝ)) : ℝ) := by exact_mod_cast hg
        have hlogpos : 0 ≤ Real.log ((Nat.nth Nat.Prime) (a + (j + 1) * n)) :=
          Real.log_nonneg (by exact_mod_cast (P_prime _).one_lt.le)
        push_cast
        nlinarith
    obtain ⟨X, hX⟩ := h2
    -- choose j large
    set j := X + 4 * (Nat.nth Nat.Prime) a + 1
    set x := (Nat.nth Nat.Prime) (a + j * n)
    have hxj : a + j * n ≤ x := P_mono.id_le (a + j * n)
    have hjx : j ≤ x := by nlinarith
    have hX' := hX x (by omega)
    have hpc : Nat.primeCounting x = a + j * n + 1 := by
      simp only [x]
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, ← Nat.primeCounting',
        Nat.primeCounting'_nth_eq, if_pos (P_prime _)]
    rw [hpc] at hX'
    have hit := hiter j
    have hlogpos : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast (P_prime _).one_lt.le)
    have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hxr : (j : ℝ) ≤ x := by exact_mod_cast hjx
    push_cast at hX' hit
    -- (j n) log x ≥ n (x - (Nat.nth Nat.Prime) a) ≥ 2 (x - (Nat.nth Nat.Prime) a), but ≤ 3/2 x
    have h3 : (j : ℝ) * n * Real.log x ≤ 3 / 2 * x := by nlinarith
    have h4 : (n : ℝ) * (x - (Nat.nth Nat.Prime) a) ≤ (j : ℝ) * n * Real.log x := by nlinarith
    have h5 : (4 : ℝ) * (Nat.nth Nat.Prime) a + 1 ≤ j := by simp only [j]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) X]
    nlinarith
  obtain ⟨b, hab, hb⟩ := hlater
  obtain ⟨k, hk⟩ := ivt n a b hab (hpa ▸ hcp) hb
  exact ⟨(Nat.nth Nat.Prime) k, P_prime k, hk⟩

end OMA.R_oeis_a120934_R2
