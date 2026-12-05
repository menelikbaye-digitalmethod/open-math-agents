import OMAStatements.S_oeis_a377078

-- Reduction oeis-a377078.R1 of A377078: Lexicographically earliest infinite sequence of distinct positive integers such that, for n > 2, a(n) shares a factor with a(n-2)
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Proved here (no hypotheses needed):
* `lex_prefix` / `lex_valid`: a lexicographically earliest sequence is itself `Valid`
  (every prefix extends; the infimum is attained);
* `extend`: an explicit continuation `g(j) = g(j-2) * (g(j-1) + 1)` shows that a prefix
  `a(1..n-1)` can be continued by any new value `m ≥ 2` with `gcd(m, a(n-2) mod a(n-1)) > 1`
  and `a(n-1) mod m ≠ 1`; hence `a(n)` is at most every such `m` (greedy step);
* `reduce_to_primes`: if `m` is the least value `≥ 2` that never occurs and `p` is a prime
  factor of `m`, then any late index `n` with `p ∣ a(n-2) mod a(n-1)` and `a(n-1) mod p ≠ 1`
  forces `a(n) = m`.  So surjectivity follows once every prime has infinitely many such
  "forcing" indices.

Remaining steps:
* `H1`: every prime divides infinitely many terms;
* `H2`: (forcing step) if a prime `p` divides infinitely many terms, then infinitely often
  `p ∣ a(n-2) mod a(n-1)` and `a(n-1) mod p ≠ 1`.
Numerically (first 20000 terms) both hold with thousands of witnesses for small primes.
-/

namespace OMA.R_oeis_a377078_R1

open OMA.S_oeis_a377078

lemma a377078_hseq_rec (h : ℕ → ℕ × ℕ)
    (hs : ∀ k, h (k + 1) = ((h k).2, (h k).1 * ((h k).2 + 1))) (k : ℕ) :
    (h (k+2)).1 = (h k).1 * ((h (k+1)).1 + 1) := by
  rw [hs (k + 1), hs k]

lemma a377078_hseq_ge (h : ℕ → ℕ × ℕ)
    (hs : ∀ k, h (k + 1) = ((h k).2, (h k).1 * ((h k).2 + 1)))
    (m c : ℕ) (h0 : h 0 = (m, c)) (hm : 2 ≤ m) (hc : 2 ≤ c) :
    ∀ k, 2 ≤ (h k).1 ∧ 2 ≤ (h k).2
  | 0 => by rw [h0]; exact ⟨hm, hc⟩
  | k+1 => by
    obtain ⟨h1, h2⟩ := a377078_hseq_ge h hs m c h0 hm hc k
    rw [hs k]
    refine ⟨h2, ?_⟩
    show 2 ≤ (h k).1 * ((h k).2 + 1)
    nlinarith

lemma a377078_hseq_lt (h : ℕ → ℕ × ℕ)
    (hs : ∀ k, h (k + 1) = ((h k).2, (h k).1 * ((h k).2 + 1)))
    (m c : ℕ) (h0 : h 0 = (m, c)) (hm : 2 ≤ m) (hmc : m < c) :
    ∀ k, (h k).1 < (h (k+1)).1
  | 0 => by rw [hs 0, h0]; exact hmc
  | k+1 => by
    rw [hs (k + 1), hs k]
    show (h k).2 < (h k).1 * ((h k).2 + 1)
    have := a377078_hseq_ge h hs m c h0 hm (by omega) k
    nlinarith

theorem extend (a : ℕ → ℕ) (n : ℕ) (hn : 3 ≤ n) (m : ℕ)
    (hpre : ∃ f, Valid f ∧ ∀ i < n, f i = a i)
    (hm2 : 2 ≤ m) (hnew : ∀ i, 1 ≤ i → i < n → a i ≠ m)
    (hg : 1 < Nat.gcd m (a (n - 2) % a (n - 1)))
    (hmod : a (n - 1) % m ≠ 1) :
    ∃ g, Valid g ∧ (∀ i < n, g i = a i) ∧ g n = m := by
  obtain ⟨f, ⟨hf0, hfinj, hfpos, hfgcd⟩, hfa⟩ := hpre
  set M := m + ∑ i ∈ Finset.range n, a i with hM
  have hMa : ∀ i < n, a i ≤ M := by
    intro i hi
    have : a i ≤ ∑ i ∈ Finset.range n, a i :=
      Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
    omega
  have hMm : m ≤ M := by omega
  set s := a (n - 1) % m with hs
  set c := (if s = 0 then 1 else s) * (M + 1) with hc
  have hcM : M < c := by
    have h1 : 1 ≤ (if s = 0 then 1 else s) := by split_ifs <;> omega
    rw [hc]; nlinarith
  have hcs : 1 < Nat.gcd c s := by
    by_cases h0 : s = 0
    · rw [h0, Nat.gcd_zero_right]; omega
    · have : c = s * (M + 1) := by rw [hc, if_neg h0]
      rw [Nat.gcd_eq_right (by rw [this]; exact dvd_mul_right s _)]
      omega
  obtain ⟨hh, hh0, hhs⟩ : ∃ hh : ℕ → ℕ × ℕ, hh 0 = (m, c) ∧
      ∀ k, hh (k + 1) = ((hh k).2, (hh k).1 * ((hh k).2 + 1)) :=
    ⟨fun k => Nat.rec (motive := fun _ => ℕ × ℕ) (m, c) (fun _ q => (q.2, q.1 * (q.2 + 1))) k,
      rfl, fun _ => rfl⟩
  set t : ℕ → ℕ := fun k => (hh k).1 with ht
  have ht0 : t 0 = m := by simp only [ht, hh0]
  have ht1 : t 1 = c := by simp only [ht, hhs 0, hh0]
  have htge : ∀ k, 2 ≤ t k := fun k => (a377078_hseq_ge hh hhs m c hh0 hm2 (by omega) k).1
  have htmono : StrictMono t :=
    strictMono_nat_of_lt_succ (fun k => a377078_hseq_lt hh hhs m c hh0 hm2 (by omega) k)
  have htrec : ∀ k, t (k+2) = t k * (t (k+1) + 1) := fun k => a377078_hseq_rec hh hhs k
  set g : ℕ → ℕ := fun i => if i < n then a i else t (i - n) with hgdef
  have hglt : ∀ i < n, g i = a i := fun i hi => by simp only [hgdef, if_pos hi]
  have hgge : ∀ i, n ≤ i → g i = t (i - n) := fun i hi => by
    simp only [hgdef, if_neg (show ¬ i < n by omega)]
  have hcross : ∀ i j, 1 ≤ i → i < n → n ≤ j → a i ≠ t (j - n) := by
    intro i j hi1 hi hj heq
    by_cases hjn : j = n
    · subst hjn
      rw [Nat.sub_self, ht0] at heq
      exact hnew i hi1 hi heq
    · have : t 1 ≤ t (j - n) := htmono.monotone (by omega)
      have := hMa i hi
      omega
  refine ⟨g, ⟨?_, ?_, ?_, ?_⟩, hglt, ?_⟩
  · rw [hglt 0 (by omega), ← hfa 0 (by omega), hf0]
  · intro i j hi hj hij
    by_cases hin : i < n <;> by_cases hjn : j < n
    · rw [hglt i hin, hglt j hjn, ← hfa i hin, ← hfa j hjn] at hij
      exact hfinj i j hi hj hij
    · rw [hglt i hin, hgge j (by omega)] at hij
      exact absurd hij (hcross i j hi hin (by omega))
    · rw [hglt j hjn, hgge i (by omega)] at hij
      exact absurd hij.symm (hcross j i hj hjn (by omega))
    · rw [hgge i (by omega), hgge j (by omega)] at hij
      have := htmono.injective hij
      omega
  · intro i hi
    by_cases hin : i < n
    · rw [hglt i hin, ← hfa i hin]; exact hfpos i hi
    · rw [hgge i (by omega)]; have := htge (i - n); omega
  · intro k hk
    rcases lt_trichotomy k n with hkn | hkn | hkn
    · rw [hglt k hkn, hglt (k-2) (by omega), hglt (k-1) (by omega), ← hfa k hkn,
        ← hfa (k-2) (by omega), ← hfa (k-1) (by omega)]
      exact hfgcd k hk
    · subst hkn
      rw [hgge k le_rfl, hglt (k-2) (by omega), hglt (k-1) (by omega), Nat.sub_self, ht0]
      exact hg
    · by_cases hk1 : k = n + 1
      · subst hk1
        rw [hgge (n+1) (by omega), hglt (n+1-2) (by omega), hgge (n+1-1) (by omega),
          show n + 1 - n = 1 by omega, show n + 1 - 1 - n = 0 by omega,
          show n + 1 - 2 = n - 1 by omega, ht1, ht0]
        exact hcs
      · obtain ⟨j, rfl⟩ : ∃ j, k = n + j + 2 := ⟨k - n - 2, by omega⟩
        rw [hgge _ (by omega), hgge (n + j + 2 - 2) (by omega), hgge (n + j + 2 - 1) (by omega),
          show n + j + 2 - n = j + 2 by omega, show n + j + 2 - 2 - n = j by omega,
          show n + j + 2 - 1 - n = j + 1 by omega, htrec j,
          Nat.mod_eq_of_lt (htmono (show j < j + 1 by omega)),
          Nat.gcd_eq_right (dvd_mul_right (t j) _)]
        have := htge j
        omega
  · rw [hgge n le_rfl, Nat.sub_self, ht0]

theorem valid_even : Valid (fun n => 2 * n) := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro i j _ _ h
    simp only at h
    omega
  · intro n hn
    show 0 < 2 * n
    omega
  · intro n hn
    show 1 < Nat.gcd (2 * n) (2 * (n - 2) % (2 * (n - 1)))
    have h1 : 2 * (n - 2) % (2 * (n - 1)) = 2 * (n - 2) := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : 2 ∣ Nat.gcd (2 * n) (2 * (n - 2)) :=
      Nat.dvd_gcd (dvd_mul_right 2 n) (dvd_mul_right 2 _)
    have h3 : 0 < Nat.gcd (2 * n) (2 * (n - 2)) := Nat.gcd_pos_of_pos_left _ (by omega)
    have := Nat.le_of_dvd h3 h2
    omega

theorem lex_prefix (a : ℕ → ℕ) (ha : IsLexEarliest a) :
    ∀ n, ∃ f, Valid f ∧ ∀ i < n, f i = a i := by
  intro n
  induction n with
  | zero => exact ⟨_, valid_even, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨f, hf, hfa⟩ := ih
    have hne : ({v : ℕ | ∃ f : ℕ → ℕ, Valid f ∧ (∀ i < n, f i = a i) ∧ f n = v} : Set ℕ).Nonempty :=
      ⟨f n, f, hf, hfa, rfl⟩
    have hmem := Nat.sInf_mem hne
    rw [← ha n] at hmem
    obtain ⟨g, hg, hga, hgn⟩ := hmem
    refine ⟨g, hg, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · exact hga i h
    · subst h; exact hgn

theorem lex_valid (a : ℕ → ℕ) (ha : IsLexEarliest a) : Valid a := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨f, hf, hfa⟩ := lex_prefix a ha 1
    rw [← hfa 0 (by omega)]; exact hf.1
  · intro i j hi hj h
    obtain ⟨f, hf, hfa⟩ := lex_prefix a ha (i + j + 1)
    apply hf.2.1 i j hi hj
    rw [hfa i (by omega), hfa j (by omega), h]
  · intro n hn
    obtain ⟨f, hf, hfa⟩ := lex_prefix a ha (n + 1)
    rw [← hfa n (by omega)]; exact hf.2.2.1 n hn
  · intro n hn
    obtain ⟨f, hf, hfa⟩ := lex_prefix a ha (n + 1)
    rw [← hfa n (by omega), ← hfa (n - 2) (by omega), ← hfa (n - 1) (by omega)]
    exact hf.2.2.2 n hn

theorem valid_ne_one (f : ℕ → ℕ) (hf : Valid f) (n : ℕ) (hn : 1 ≤ n) : f n ≠ 1 := by
  obtain ⟨_, hinj, hpos, hgcd⟩ := hf
  intro h1
  rcases (show n = 1 ∨ n = 2 ∨ 2 < n by omega) with rfl | rfl | h
  · have h2 : f 2 ≠ 1 := fun h => by
      have := hinj 1 2 le_rfl (by norm_num) (h1.trans h.symm); omega
    have h2' : 2 ≤ f 2 := by have := hpos 2 (by norm_num); omega
    have := hgcd 3 (by norm_num)
    simp only [show 3 - 2 = 1 from rfl, show 3 - 1 = 2 from rfl, h1,
      Nat.mod_eq_of_lt (show 1 < f 2 by omega), Nat.gcd_one_right] at this
    omega
  · have h3 : f 3 ≠ 1 := fun h => by
      have := hinj 2 3 (by norm_num) (by norm_num) (h1.trans h.symm); omega
    have h3' : 2 ≤ f 3 := by have := hpos 3 (by norm_num); omega
    have := hgcd 4 (by norm_num)
    simp only [show 4 - 2 = 2 from rfl, show 4 - 1 = 3 from rfl, h1,
      Nat.mod_eq_of_lt (show 1 < f 3 by omega), Nat.gcd_one_right] at this
    omega
  · have := hgcd n h
    rw [h1, Nat.gcd_one_left] at this
    omega

theorem bound_below (a : ℕ → ℕ) (m : ℕ)
    (hsmall : ∀ k, 2 ≤ k → k < m → ∃ i, 1 ≤ i ∧ a i = k) :
    ∀ K, K ≤ m → ∃ N, ∀ k, 2 ≤ k → k < K → ∃ i, 1 ≤ i ∧ i ≤ N ∧ a i = k := by
  intro K
  induction K with
  | zero => intro _; exact ⟨0, fun k _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | succ K ih =>
    intro hK
    obtain ⟨N, hN⟩ := ih (by omega)
    by_cases h2 : 2 ≤ K
    · obtain ⟨j, hj1, hjK⟩ := hsmall K h2 (by omega)
      refine ⟨N + j, fun k hk2 hkK => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hkK with h | h
      · obtain ⟨i, hi1, hiN, hik⟩ := hN k hk2 h
        exact ⟨i, hi1, by omega, hik⟩
      · exact ⟨j, hj1, by omega, h ▸ hjK⟩
    · exact ⟨N, fun k hk2 hkK => hN k hk2 (by omega)⟩

theorem reduce_to_primes
    (H : ∀ a : ℕ → ℕ, IsLexEarliest a → ∀ p : ℕ, p.Prime → ∀ N : ℕ, ∃ n > N,
      p ∣ a (n - 2) % a (n - 1) ∧ a (n - 1) % p ≠ 1) :
    ∀ a : ℕ → ℕ, IsLexEarliest a → ∀ m : ℕ, 2 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  intro a ha
  have hval := lex_valid a ha
  by_contra hcon
  push_neg at hcon
  have hex : ∃ m, 2 ≤ m ∧ ∀ n, 1 ≤ n → a n ≠ m := hcon
  classical
  set m := Nat.find hex with hm
  obtain ⟨hm2, hmiss⟩ := Nat.find_spec hex
  rw [← hm] at hm2 hmiss
  have hsmall : ∀ k, 2 ≤ k → k < m → ∃ i, 1 ≤ i ∧ a i = k := by
    intro k hk2 hkm
    have := Nat.find_min hex (show k < Nat.find hex from hm ▸ hkm)
    push_neg at this
    exact this hk2
  obtain ⟨N, hN⟩ := bound_below a m hsmall m le_rfl
  set p := m.minFac with hp
  have hpp : p.Prime := Nat.minFac_prime (by omega)
  have hpm : p ∣ m := Nat.minFac_dvd m
  have hp2 := hpp.two_le
  obtain ⟨n, hnN, hpr, hpmod⟩ := H a ha p hpp (N + 3)
  have hgpos : 0 < Nat.gcd m (a (n - 2) % a (n - 1)) := Nat.gcd_pos_of_pos_left _ (by omega)
  have hg : 1 < Nat.gcd m (a (n - 2) % a (n - 1)) := by
    have := Nat.le_of_dvd hgpos (Nat.dvd_gcd hpm hpr)
    omega
  have hmod : a (n - 1) % m ≠ 1 := by
    intro h
    apply hpmod
    rw [← Nat.mod_mod_of_dvd (a (n - 1)) hpm, h]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨g, hgv, hga, hgn⟩ := extend a n (by omega) m (lex_prefix a ha n) hm2
    (fun i hi _ => hmiss i hi) hg hmod
  have hle : a n ≤ m := by
    rw [ha n]
    exact Nat.sInf_le ⟨g, hgv, hga, hgn⟩
  have hne : a n ≠ m := hmiss n (by omega)
  have hpos := hval.2.2.1 n (by omega)
  have hne1 := valid_ne_one a hval n (by omega)
  obtain ⟨i, hi1, hiN, hia⟩ := hN (a n) (by omega) (by omega)
  have := hval.2.1 i n hi1 (by omega) hia
  omega

/-- Every prime divides infinitely many terms of the lexicographically earliest sequence. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → ∀ p : ℕ, p.Prime → ∀ N : ℕ, ∃ n > N, p ∣ a n

/-- Forcing step: if a prime `p` divides infinitely many terms, then infinitely often `p` divides
`a(n-2) mod a(n-1)` while `a(n-1) mod p ≠ 1`. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → ∀ p : ℕ, p.Prime → (∀ N : ℕ, ∃ n > N, p ∣ a n) →
    ∀ N : ℕ, ∃ n > N, p ∣ a (n - 2) % a (n - 1) ∧ a (n - 1) % p ≠ 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a377078.main := by
  intro h1 h2
  exact reduce_to_primes (fun a ha p hp => h2 a ha p hp (h1 a ha p hp))

end OMA.R_oeis_a377078_R1
