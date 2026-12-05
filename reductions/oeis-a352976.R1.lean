import OMAStatements.S_oeis_a352976

-- Reduction oeis-a352976.R1 of A352976: a(1) = 1, a(2) = 2; for n > 2, a(n) is the smallest positive number that has not appeared that shares a factor with max(a(n-2),a(n
-- Credit: @7fff-zip
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Notation: M(n) = max(a(n), a(n+1)) is the reference value for a(n+2): a(n+2) is the least unused
-- positive number sharing a factor with M(n).
--
-- What is proved here (in `main` and the lemmas, without using H1 or H2):
--   * the candidate set is never empty, a(n) >= 1 for n >= 1 and a is injective (`spec_aux`,
--     `two_le_max`, `a_pos`, `a_injective`), so the terms tend to infinity (`a_large`);
--   * every prime divides infinitely many terms (`inf_multiples`);
--   * if a prime q divides M(n) for infinitely many n, then every positive multiple of q is a
--     term (`all_multiples`).
-- What is NOT proved: that every prime divides M(n) for infinitely many n. That is H1 (the prime
-- 2) and H2 (every prime, given the prime 2). No proof of either is known to the author; together
-- they are the whole remaining difficulty of the conjecture. Since a term fails to be a reference
-- value exactly when it is smaller than both of its neighbours, the missing statement says: no
-- prime is, from some index on, confined to such local minima.
--
-- Proof of `inf_multiples`. Suppose p divides no term from index N on, and let T bound the first
-- N terms. Then every multiple of p greater than T is never used, so for each prime q dividing
-- M(n) the number p(T+1)q is an admissible candidate and a(n+2) <= Cq with C = p(T+1). Take n so
-- large that all terms from a(n) on exceed C^2, and suppose a(n+2) > a(n+1). Then
-- M(n+1) = a(n+2), so a(n+3) <= C minFac(a(n+2)) and hence minFac(a(n+2)) > C. Let r be a
-- prime dividing both a(n+2) and M(n) and write a(n+2) = r m. From a(n+2) <= C minFac(M(n))
-- <= C r we get m <= C, so m = 1 (otherwise minFac(a(n+2)) <= m <= C). Thus a(n+2) = r <= M(n).
-- So M is non-increasing from some index on, which contradicts the terms tending to infinity.

namespace OMA.R_oeis_a352976_R1

open OMA.S_oeis_a352976

/-- If infinitely many terms are even, then the reference value max(a(n), a(n+1)) is even for
infinitely many n. -/
def H1 : Prop := (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 2 ∣ a n) → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 2 ∣ max (a n) (a (n + 1))

/-- If the reference value is even infinitely often, then every prime that divides infinitely
many terms divides the reference value max(a(n), a(n+1)) for infinitely many n. -/
def H2 : Prop := (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 2 ∣ max (a n) (a (n + 1))) → ∀ p : ℕ, p.Prime → (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ p ∣ a n) → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ p ∣ max (a n) (a (n + 1))

lemma terms_succ (k : ℕ) : terms (k + 1) = next (terms k) :: terms k := by
  simp [terms]

lemma terms_length (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => simp [terms]
  | succ k ih => rw [terms_succ, List.length_cons, ih]

lemma rev_getD (k m i : ℕ) (hi : i < k + 2) (hkm : k ≤ m) :
    (terms m).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m hkm ih =>
    rw [terms_succ, List.reverse_cons, List.getD_append _ _ _ _ (by
      rw [List.length_reverse, terms_length]; omega), ih]

lemma a_one : a 1 = 1 := by
  simp only [a]
  rw [if_neg (by omega)]
  simp [terms]

lemma a_two : a 2 = 2 := by
  simp only [a]
  rw [if_neg (by omega)]
  simp [terms]

lemma a_add_three (k : ℕ) : a (k + 3) = next (terms k) := by
  have h := rev_getD (k + 1) (k + 3) (k + 2) (by omega) (by omega)
  simp only [a]
  rw [if_neg (by omega)]
  have e : k + 3 - 1 = k + 2 := by omega
  rw [e, h, terms_succ, List.reverse_cons,
    List.getD_append_right _ _ _ _ (by rw [List.length_reverse, terms_length])]
  rw [List.length_reverse, terms_length]
  simp

lemma terms_getD_zero (k : ℕ) : (terms k).getD 0 0 = a (k + 2) := by
  cases k with
  | zero => simp [terms, a_two]
  | succ k => rw [terms_succ, a_add_three]; simp

lemma terms_getD_one (k : ℕ) : (terms k).getD 1 0 = a (k + 1) := by
  cases k with
  | zero => simp [terms, a_one]
  | succ k => rw [terms_succ]; simpa using terms_getD_zero k

lemma mem_terms (k x : ℕ) : x ∈ terms k ↔ ∃ i, 1 ≤ i ∧ i ≤ k + 2 ∧ a i = x := by
  induction k with
  | zero =>
    constructor
    · intro h
      simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · exact ⟨2, by omega, by omega, by rw [a_two, h]⟩
      · exact ⟨1, by omega, by omega, by rw [a_one, h]⟩
    · rintro ⟨i, h1, h2, h3⟩
      have : i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl
      · rw [a_one] at h3; simp [terms, ← h3]
      · rw [a_two] at h3; simp [terms, ← h3]
  | succ k ih =>
    rw [terms_succ, List.mem_cons, ih, ← a_add_three]
    constructor
    · rintro (h | ⟨i, h1, h2, h3⟩)
      · exact ⟨k + 3, by omega, by omega, h.symm⟩
      · exact ⟨i, h1, by omega, h3⟩
    · rintro ⟨i, h1, h2, h3⟩
      rcases Nat.lt_or_ge i (k + 3) with h | h
      · exact Or.inr ⟨i, h1, by omega, h3⟩
      · have : i = k + 3 := by omega
        subst this
        exact Or.inl h3.symm

/-- The defining property of the term `a (k + 3)`, given that the reference value is at least 2. -/
lemma spec_aux (k : ℕ) (hM : 2 ≤ max (a (k + 2)) (a (k + 1))) :
    0 < a (k + 3) ∧ a (k + 3) ∉ terms k ∧ 1 < Nat.gcd (a (k + 3)) (max (a (k + 2)) (a (k + 1))) ∧
      ∀ x, 0 < x → x ∉ terms k → 1 < Nat.gcd x (max (a (k + 2)) (a (k + 1))) → a (k + 3) ≤ x := by
  set M := max (a (k + 2)) (a (k + 1)) with hMdef
  set S : Set ℕ := {x : ℕ | 0 < x ∧ x ∉ terms k ∧ 1 < Nat.gcd x M} with hS
  have hnext : a (k + 3) = sInf S := by
    rw [a_add_three, next, terms_getD_zero, terms_getD_one]
  have hne : S.Nonempty := by
    refine ⟨M * ((terms k).sum + 1), by positivity, ?_, ?_⟩
    · intro hmem
      have h1 : M * ((terms k).sum + 1) ≤ (terms k).sum := List.le_sum_of_mem hmem
      have h2 : (terms k).sum + 1 ≤ M * ((terms k).sum + 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · rw [Nat.gcd_eq_right (Dvd.intro _ rfl)]; omega
  have hmem := Nat.sInf_mem hne
  rw [← hnext] at hmem
  refine ⟨hmem.1, hmem.2.1, hmem.2.2, ?_⟩
  intro x h1 h2 h3
  rw [hnext]
  exact Nat.sInf_le ⟨h1, h2, h3⟩

lemma two_le_max (k : ℕ) : 2 ≤ max (a (k + 2)) (a (k + 1)) := by
  induction k with
  | zero => rw [a_two, a_one]; simp
  | succ k ih =>
    have h := (spec_aux k ih).2.2.1
    have h2 : 2 ≤ a (k + 3) := by
      by_contra hlt
      have h01 : a (k + 3) = 0 ∨ a (k + 3) = 1 := by omega
      rcases h01 with h0 | h0
      · have := (spec_aux k ih).1; omega
      · rw [h0, Nat.gcd_one_left] at h; omega
    exact le_trans h2 (le_max_left _ _)

lemma a_pos (n : ℕ) (hn : 1 ≤ n) : 0 < a n := by
  obtain rfl | rfl | ⟨k, rfl⟩ : n = 1 ∨ n = 2 ∨ ∃ k, n = k + 3 := by
    rcases Nat.lt_or_ge n 3 with h | h
    · omega
    · exact Or.inr (Or.inr ⟨n - 3, by omega⟩)
  · rw [a_one]; omega
  · rw [a_two]; omega
  · exact (spec_aux k (two_le_max k)).1

lemma a_zero : a 0 = 0 := by simp [a]

lemma a_ne (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  rcases Nat.lt_or_ge j 3 with h | h
  · have h1 : i = 1 := by omega
    have h2 : j = 2 := by omega
    subst h1; subst h2
    rw [a_one, a_two]; omega
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
    intro heq
    apply (spec_aux k (two_le_max k)).2.1
    rw [mem_terms]
    exact ⟨i, hi, by omega, heq⟩

lemma a_injective : Function.Injective a := by
  intro i j hij
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      have := a_pos j (by omega)
      rw [a_zero] at hij; omega
    · exact a_ne i j h0 h hij
  · rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      have := a_pos i (by omega)
      rw [a_zero] at hij; omega
    · exact a_ne j i h0 h hij.symm

/-- The terms tend to infinity: beyond some index they all exceed `B`. -/
lemma a_large (B : ℕ) : ∃ N, ∀ i, N ≤ i → B < a i := by
  have hfin : (a ⁻¹' Set.Iic B).Finite :=
    Set.Finite.preimage (a_injective.injOn) (Set.finite_Iic B)
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, fun i hi => ?_⟩
  by_contra hle
  have : i ≤ N := hN (by simpa using Nat.le_of_not_lt hle)
  omega

/-- For `n ≥ 1` the term `a (n + 2)` shares a factor with the reference value `max (a n) (a (n + 1))`. -/
lemma gcd_gt (n : ℕ) (hn : 1 ≤ n) : 1 < Nat.gcd (a (n + 2)) (max (a n) (a (n + 1))) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have := (spec_aux k (two_le_max k)).2.2.1
  rwa [max_comm] at this

/-- Minimality: an unused positive number sharing a factor with the reference value bounds the next term. -/
lemma le_of_cand (n x : ℕ) (hn : 1 ≤ n) (hx : 0 < x) (hun : ∀ i, 1 ≤ i → a i ≠ x)
    (hg : 1 < Nat.gcd x (max (a n) (a (n + 1)))) : a (n + 2) ≤ x := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  apply (spec_aux k (two_le_max k)).2.2.2 x hx
  · rw [mem_terms]
    rintro ⟨i, h1, -, h3⟩
    exact hun i h1 h3
  · rwa [max_comm]

/-- If a prime `q` divides the reference value infinitely often, every positive multiple of `q` is a term. -/
lemma all_multiples (q : ℕ) (hq : q.Prime)
    (h : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ q ∣ max (a n) (a (n + 1))) (m : ℕ) (hm : 0 < m) :
    ∃ i, 1 ≤ i ∧ a i = q * m := by
  by_contra hne
  push Not at hne
  obtain ⟨N, hN⟩ := a_large (q * m)
  obtain ⟨n, hn, hdvd⟩ := h (N + 1)
  have hle : a (n + 2) ≤ q * m := by
    apply le_of_cand n (q * m) (by omega) (Nat.mul_pos hq.pos hm) hne
    have hd : q ∣ Nat.gcd (q * m) (max (a n) (a (n + 1))) := Nat.dvd_gcd (dvd_mul_right q m) hdvd
    have hpos : 0 < Nat.gcd (q * m) (max (a n) (a (n + 1))) :=
      Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hq.pos hm)
    exact lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd hpos hd)
  have := hN (n + 2) (by omega)
  omega

/-- Every prime divides infinitely many terms. -/
lemma inf_multiples (p : ℕ) (hp : p.Prime) : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ p ∣ a n := by
  by_contra hcon
  push Not at hcon
  obtain ⟨N, hN⟩ := hcon
  -- every multiple of `p` that is a term is at most `T`
  set T := (Finset.range N).sup a with hT
  have hTle : ∀ i, i < N → a i ≤ T := fun i hi => Finset.le_sup (f := a) (Finset.mem_range.mpr hi)
  set C := p * (T + 1) with hC
  have hCpos : 0 < C := Nat.mul_pos hp.pos (by omega)
  -- the next term is at most `C * q` for every prime `q` dividing the reference value
  have key : ∀ n, 1 ≤ n → ∀ q : ℕ, q.Prime → q ∣ max (a n) (a (n + 1)) → a (n + 2) ≤ C * q := by
    intro n hn q hq hdvd
    apply le_of_cand n (C * q) hn (Nat.mul_pos hCpos hq.pos)
    · intro i hi heq
      rcases Nat.lt_or_ge i N with h | h
      · have h1 := hTle i h
        have h2 : T + 1 ≤ C * q := by
          have : 1 ≤ p * q := Nat.mul_pos hp.pos hq.pos
          calc T + 1 = (T + 1) * 1 := by ring
            _ ≤ (T + 1) * (p * q) := Nat.mul_le_mul_left _ this
            _ = C * q := by rw [hC]; ring
        omega
      · apply hN i h
        rw [heq, hC]
        exact Dvd.intro _ (by ring : p * ((T + 1) * q) = p * (T + 1) * q)
    · have hd : q ∣ Nat.gcd (C * q) (max (a n) (a (n + 1))) := Nat.dvd_gcd (dvd_mul_left q C) hdvd
      have hpos : 0 < Nat.gcd (C * q) (max (a n) (a (n + 1))) :=
        Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hCpos hq.pos)
      exact lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd hpos hd)
  obtain ⟨K, hK⟩ := a_large (C * C)
  -- from index `K + 1` on, the reference value never increases
  have step : ∀ n, K + 1 ≤ n → a (n + 2) ≤ max (a n) (a (n + 1)) := by
    intro n hn
    set M := max (a n) (a (n + 1)) with hM
    rcases Nat.lt_or_ge (a (n + 1)) (a (n + 2)) with hlt | hge
    swap
    · exact le_trans hge (le_max_right _ _)
    have hbig : C * C < a (n + 2) := hK _ (by omega)
    have hbig3 : C * C < a (n + 3) := hK _ (by omega)
    have h2 : a (n + 2) ≠ 1 := by nlinarith
    -- the least prime factor of `a (n + 2)` exceeds `C`
    have hq' : C < Nat.minFac (a (n + 2)) := by
      have hk : a (n + 3) ≤ C * Nat.minFac (a (n + 2)) := key (n + 1) (by omega) _ (Nat.minFac_prime h2)
        (by rw [max_eq_right (le_of_lt hlt)]; exact Nat.minFac_dvd _)
      by_contra hle
      have : C * Nat.minFac (a (n + 2)) ≤ C * C := Nat.mul_le_mul_left _ (Nat.le_of_not_lt hle)
      omega
    have hg := gcd_gt n (by omega)
    set g := Nat.gcd (a (n + 2)) M with hgdef
    have hg1 : g ≠ 1 := by omega
    set r := Nat.minFac g with hr
    have hrp : r.Prime := Nat.minFac_prime hg1
    have hra : r ∣ a (n + 2) := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_left _ _)
    have hrM : r ∣ M := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_right _ _)
    have hMpos : 0 < M := lt_of_lt_of_le (a_pos n (by omega)) (le_max_left _ _)
    have hM1 : M ≠ 1 := by
      have : C * C < a n := hK _ (by omega)
      have : a n ≤ M := le_max_left _ _
      nlinarith
    have hkq := key n (by omega) _ (Nat.minFac_prime hM1) (Nat.minFac_dvd M)
    have hqr : Nat.minFac M ≤ r := Nat.minFac_le_of_dvd hrp.two_le hrM
    obtain ⟨m, hm⟩ := hra
    have hmC : m ≤ C := by
      have h1 : r * m ≤ C * r := by
        calc r * m = a (n + 2) := hm.symm
          _ ≤ C * Nat.minFac M := hkq
          _ ≤ C * r := Nat.mul_le_mul_left _ hqr
      have h3 : r * m ≤ r * C := by rw [Nat.mul_comm r C]; exact h1
      exact Nat.le_of_mul_le_mul_left h3 hrp.pos
    have hm1 : m = 1 := by
      by_contra hne
      have hmpos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · rw [h0, Nat.mul_zero] at hm; omega
        · exact h0
      have : Nat.minFac (a (n + 2)) ≤ m :=
        Nat.minFac_le_of_dvd (by omega) (Dvd.intro_left r hm.symm)
      omega
    rw [hm1, Nat.mul_one] at hm
    rw [hm]
    exact Nat.le_of_dvd hMpos hrM
  have mono : ∀ n, K + 1 ≤ n → max (a n) (a (n + 1)) ≤ max (a (K + 1)) (a (K + 2)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_refl _
    | succ n hn ih =>
      exact le_trans (max_le (le_max_right _ _) (step n hn)) ih
  obtain ⟨L, hL⟩ := a_large (max (a (K + 1)) (a (K + 2)))
  have h1 := hL (max L (K + 1)) (le_max_left _ _)
  have h2 := mono (max L (K + 1)) (le_max_right _ _)
  have h3 : a (max L (K + 1)) ≤ max (a (max L (K + 1))) (a (max L (K + 1) + 1)) := le_max_left _ _
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a352976.main := by
  intro h1 h2
  have hE := h1 (inf_multiples 2 Nat.prime_two)
  have hP : ∀ p : ℕ, p.Prime → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ p ∣ max (a n) (a (n + 1)) :=
    fun p hp => h2 hE p hp (inf_multiples p hp)
  refine ⟨fun n hn => a_pos n hn, a_injective.injOn, ?_⟩
  intro m hm
  have hm' : 1 ≤ m := hm
  rcases Nat.eq_or_lt_of_le hm' with h | h
  · exact ⟨1, le_refl 1, by rw [a_one, h]⟩
  · have hm1 : m ≠ 1 := by omega
    have hp := Nat.minFac_prime hm1
    obtain ⟨c, hc⟩ := Nat.minFac_dvd m
    have hcpos : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · rw [h0, Nat.mul_zero] at hc; omega
      · exact h0
    obtain ⟨i, hi, hai⟩ := all_multiples _ hp (hP _ hp) c hcpos
    exact ⟨i, hi, by rw [hai, ← hc]⟩

end OMA.R_oeis_a352976_R1
