import OMAStatements.S_oeis_a257312

-- Reduction oeis-a257312.R1 of A257312: a(1) = 6; a(2) = 7; for n > 2, a(n) is the smallest number of the form prime + 4 not already used which shares a factor with a(n-1
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Proved here (EKG-style argument, Lagarias-Rains-Sloane Lemma 1 analogue):
--   * every term is p + 4 with p prime: the head always has an odd prime factor q, and by Dirichlet
--     (-4 is a unit mod q) there are unused candidates p + 4 divisible by q;
--   * the terms are pairwise distinct;
--   * `appears`: if a prime q divides infinitely many terms, then every m with m - 4 prime and q ∣ m
--     is a term (otherwise m bounds infinitely many terms, contradicting distinctness);
--   * every p + 4 with p an odd prime has an odd prime factor.
-- Left open:
--   H1: some odd prime divides infinitely many terms (the core).
--   H2: propagation: if an odd prime q divides infinitely many terms, so does every odd prime q'
--       (this follows from `appears` and Dirichlet modulo q*q'; see `propagate` below, proved here).

namespace OMA.R_oeis_a257312_R1

open OMA.S_oeis_a257312

def H1 : Prop := ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ ∀ N, ∃ n ≥ N, q ∣ OMA.S_oeis_a257312.a n

def H2 : Prop := ∀ q q' : ℕ, q.Prime → q'.Prime → q ≠ 2 → q' ≠ 2 →
    (∀ N, ∃ n ≥ N, q ∣ OMA.S_oeis_a257312.a n) → ∀ N, ∃ n ≥ N, q' ∣ OMA.S_oeis_a257312.a n

theorem f_succ (k : ℕ) : f (k + 1) =
    sInf {m : ℕ | Nat.Prime (m - 4) ∧ m ∉ f k ∧ 1 < Nat.gcd m (f k).headI} :: f k := rfl

theorem head_mem (k : ℕ) : (f k).headI ∈ f k := by
  cases k with
  | zero => simp [f]
  | succ k => rw [f_succ]; simp

theorem odd_factor (h : ℕ) (hp : (h - 4).Prime) : ∃ q, q.Prime ∧ q ≠ 2 ∧ q ∣ h := by
  have h2 := hp.two_le
  rcases Nat.even_or_odd h with he | ho
  · have : Even (h - 4) := by
      rcases he with ⟨r, hr⟩
      exact ⟨r - 2, by omega⟩
    have := (hp.even_iff).mp this
    exact ⟨3, Nat.prime_three, by norm_num, ⟨2, by omega⟩⟩
  · refine ⟨h.minFac, Nat.minFac_prime (by omega), ?_, Nat.minFac_dvd h⟩
    intro h2'
    have : 2 ∣ h := h2' ▸ Nat.minFac_dvd h
    rcases ho with ⟨r, hr⟩
    omega

theorem exists_big (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (N : ℕ) :
    ∃ p > N, p.Prime ∧ q ∣ p + 4 := by
  have hc : Nat.Coprime 4 q := by
    have : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2)
    simpa using this.pow_left 2
  have hc' : IsCoprime (-4 : ℤ) q := by
    have : IsCoprime ((4 : ℕ) : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hc
    simpa using this.neg_left
  obtain ⟨p, hpN, hpp, hpm⟩ := Nat.forall_exists_prime_gt_and_zmodEq N hq.ne_zero hc'
  refine ⟨p, hpN, hpp, ?_⟩
  have h1 : (q : ℤ) ∣ (p : ℤ) - -4 := hpm.symm.dvd
  have h2 : (q : ℤ) ∣ ((p + 4 : ℕ) : ℤ) := by push_cast; simpa using h1
  exact_mod_cast h2

theorem S_nonempty (k : ℕ) (hk : ∀ x ∈ f k, (x - 4).Prime) :
    {m : ℕ | Nat.Prime (m - 4) ∧ m ∉ f k ∧ 1 < Nat.gcd m (f k).headI}.Nonempty := by
  obtain ⟨q, hq, hq2, hqh⟩ := odd_factor _ (hk _ (head_mem k))
  obtain ⟨p, hpN, hpp, hqp⟩ := exists_big q hq hq2 (f k).sum
  refine ⟨p + 4, ?_, ?_, ?_⟩
  · simpa using hpp
  · intro hm
    have := List.le_sum_of_mem hm
    omega
  · have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.dvd_gcd hqp hqh)
    have := hq.two_le
    omega

theorem inv (k : ℕ) : (∀ x ∈ f k, (x - 4).Prime) ∧ (f k).Nodup := by
  induction k with
  | zero => simp [f]; norm_num
  | succ k ih =>
    obtain ⟨h1, h2, _⟩ := Nat.sInf_mem (S_nonempty k ih.1)
    rw [f_succ]
    refine ⟨?_, List.nodup_cons.mpr ⟨h2, ih.2⟩⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1
    · exact ih.1 x hx

theorem a_succ (k : ℕ) : a (k + 3) =
    sInf {m : ℕ | Nat.Prime (m - 4) ∧ m ∉ f k ∧ 1 < Nat.gcd m (f k).headI} := by
  simp [a, f_succ]

theorem a_two (k : ℕ) : a (k + 2) = (f k).headI := by
  simp [a]

theorem a_mem (k : ℕ) : ∀ n, 1 ≤ n → n ≤ k + 2 → a n ∈ f k := by
  induction k with
  | zero =>
    intro n h1 h2
    interval_cases n <;> simp [a, f]
  | succ k ih =>
    intro n h1 h2
    rcases Nat.lt_or_ge n (k + 3) with h | h
    · rw [f_succ]; exact List.mem_cons_of_mem _ (ih n h1 (by omega))
    · obtain rfl : n = k + 3 := by omega
      rw [a_succ, f_succ]; simp

theorem mem_a (k : ℕ) : ∀ x ∈ f k, ∃ n, 1 ≤ n ∧ n ≤ k + 2 ∧ a n = x := by
  induction k with
  | zero =>
    intro x hx
    simp [f] at hx
    rcases hx with rfl | rfl
    · exact ⟨2, by norm_num, by norm_num, by simp [a, f]⟩
    · exact ⟨1, by norm_num, by norm_num, by simp [a]⟩
  | succ k ih =>
    intro x hx
    rw [f_succ] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨k + 3, by omega, le_refl _, a_succ k⟩
    · obtain ⟨n, h1, h2, h3⟩ := ih x hx
      exact ⟨n, h1, by omega, h3⟩

theorem a_prime (n : ℕ) (hn : 1 ≤ n) : (a n - 4).Prime := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    simp [a]; norm_num
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [a_two]
    exact (inv k).1 _ (head_mem k)

theorem a_ge (n : ℕ) (hn : 1 ≤ n) : 6 ≤ a n := by
  have := (a_prime n hn).two_le
  omega

theorem a_inj : Function.Injective a := by
  have key : ∀ m n, m < n → a m ≠ a n := by
    intro m n hmn h
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have := a_ge n (by omega)
      have h0 : a 0 = 0 := by simp [a]
      rw [h0] at h
      omega
    rcases Nat.lt_or_ge n 3 with hn | hn
    · obtain rfl : m = 1 := by omega
      obtain rfl : n = 2 := by omega
      simp [a, f] at h
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      have hmem := a_mem k m hm (by omega)
      obtain ⟨_, h2, _⟩ := Nat.sInf_mem (S_nonempty k (inv k).1)
      rw [h, a_succ] at hmem
      exact h2 hmem
  intro m n h
  rcases lt_trichotomy m n with hlt | heq | hgt
  · exact absurd h (key m n hlt)
  · exact heq
  · exact absurd h.symm (key n m hgt)

/-- EKG Lemma 1 analogue: a prime dividing infinitely many terms forces all its admissible
multiples to appear. -/
theorem appears (q : ℕ) (hq : q.Prime) (hinf : ∀ N, ∃ n ≥ N, q ∣ a n)
    (m : ℕ) (hm : (m - 4).Prime) (hqm : q ∣ m) : ∃ n, 1 ≤ n ∧ a n = m := by
  by_contra H
  push Not at H
  have hle : ∀ k, q ∣ a (k + 2) → a (k + 3) ≤ m := by
    intro k hk
    rw [a_succ]
    apply Nat.sInf_le
    refine ⟨hm, ?_, ?_⟩
    · intro hmf
      obtain ⟨n, h1, _, h3⟩ := mem_a k m hmf
      exact H n h1 h3
    · rw [← a_two]
      have := hm.two_le
      have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.dvd_gcd hqm hk)
      have := hq.two_le
      omega
  have hfin : (a ⁻¹' Set.Iic m).Finite := (Set.finite_Iic m).preimage a_inj.injOn
  apply hfin.not_infinite
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hn, hqn⟩ := hinf (N + 2)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  exact ⟨k + 3, hle k hqn, by omega⟩

/-- H2 holds: propagation from one odd prime to every odd prime (Dirichlet modulo q * q'). -/
theorem propagate (q q' : ℕ) (hq : q.Prime) (hq' : q'.Prime) (hq2 : q ≠ 2) (hq2' : q' ≠ 2)
    (hinf : ∀ N, ∃ n ≥ N, q ∣ a n) : ∀ N, ∃ n ≥ N, q' ∣ a n := by
  intro N
  by_cases hqq : q = q'
  · subst hqq; exact hinf N
  have hc : Nat.Coprime 4 (q * q') := by
    have h2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2)
    have h2q' : Nat.Coprime 2 q' := (Nat.coprime_primes Nat.prime_two hq').mpr (Ne.symm hq2')
    simpa using (Nat.Coprime.mul_right h2q h2q').pow_left 2
  have hc' : IsCoprime (-4 : ℤ) ((q * q' : ℕ) : ℤ) := by
    have : IsCoprime ((4 : ℕ) : ℤ) ((q * q' : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr hc
    simpa using this.neg_left
  obtain ⟨p, hpN, hpp, hpm⟩ := Nat.forall_exists_prime_gt_and_zmodEq
    ((Finset.range (N + 1)).sum a) (Nat.mul_ne_zero hq.ne_zero hq'.ne_zero) hc'
  have h1 : ((q * q' : ℕ) : ℤ) ∣ (p : ℤ) - -4 := hpm.symm.dvd
  have h2 : ((q * q' : ℕ) : ℤ) ∣ ((p + 4 : ℕ) : ℤ) := by
    have : ((p + 4 : ℕ) : ℤ) = (p : ℤ) - -4 := by push_cast; ring
    rw [this]; exact h1
  have h3 : q * q' ∣ p + 4 := Int.natCast_dvd_natCast.mp h2
  obtain ⟨n, hn1, hn⟩ := appears q hq hinf (p + 4) (by simpa using hpp)
    (Dvd.dvd.trans (Dvd.intro _ rfl) h3)
  refine ⟨n, ?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have : a n ≤ (Finset.range (N + 1)).sum a :=
      Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    omega
  · rw [hn]; exact Dvd.dvd.trans (Dvd.intro_left _ rfl) h3

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257312.main := by
  intro h1 h2
  constructor
  · intro m hm n hn h
    have := a_ge m hm
    have := a_ge n hn
    simp only at h
    exact a_inj (by omega)
  · ext p
    simp only [Set.mem_image, Set.mem_Ici, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact a_prime n hn
    · intro hp
      rcases hp.eq_two_or_odd' with rfl | hodd
      · exact ⟨1, le_refl _, by simp [a]⟩
      · obtain ⟨q, hq, hq2, hinf⟩ := h1
        have hm1 : p + 4 ≠ 1 := by omega
        have hq' := Nat.minFac_prime hm1
        have hq2' : (p + 4).minFac ≠ 2 := by
          intro h2'
          have : 2 ∣ p + 4 := h2' ▸ Nat.minFac_dvd (p + 4)
          rcases hodd with ⟨r, hr⟩
          omega
        obtain ⟨n, hn1, hn⟩ := appears _ hq' (h2 q _ hq hq' hq2 hq2' hinf) (p + 4)
          (by simpa using hp) (Nat.minFac_dvd _)
        exact ⟨n, hn1, by omega⟩

end OMA.R_oeis_a257312_R1
