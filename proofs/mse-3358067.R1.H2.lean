import OMAReductions.R_mse_3358067_R1
-- Credit: @LordMike
-- The lemma not_sq is the proof by @futurum-dev from the step proof mse-3358067.R1.H1.

/-!
Step mse-3358067.R1.H2: `(1² + 1)(2² + 1)⋯(n² + 1)` is not a square for `n > 200`
(Cilleruelo, J. Number Theory 128 (2008)), by an explicit elementary route.

Write `P n` for the product. If `P n` is a square, every prime factor is `< 2n` (`lt_of_isSquare`),
is `2` or `≡ 1 mod 4`, and its exponent is at most `2 v_p(n!) + 2 log_p (n² + 1)`
(`factorization_P_le`). Since `(n!)² < P n`, cancelling the `1 mod 4` part of `(n!)²` leaves
`(2^(v_2(n!)) * M3 n)² < 2^((n+1)/2) * E n`, where `M3 n` is the part of `n!` made of the 28 primes
`≡ 3 mod 4` below 250. The product of the primes `≡ 1 mod 4` up to `x` is at most `2^x x²`
(`T1_le`, from `n! ∣ 2^n ∏ (4k+1)`), which bounds `E n` by about `2^(8n)`, while
`M3 n ≥ 2^(3.41 n)`. This is a contradiction for `n ≥ 2^20`. The range `200 < n < 2^20` is covered by
the two primes `33857 = 184² + 1` and `2119937 = 1456² + 1`.
-/

namespace OMA.Cill

open Finset

/-- The product `(1² + 1)⋯(n² + 1)`. -/
def P (n : ℕ) : ℕ := ∏ j ∈ Finset.Icc 1 n, (j ^ 2 + 1)

/-- The primes `p ≤ x` with `p ≡ 1 mod 4`. -/
def F (x : ℕ) : Finset ℕ := (Finset.range (x + 1)).filter (fun p => p.Prime ∧ p % 4 = 1)

/-- The product of the primes `p ≤ x` with `p ≡ 1 mod 4`. -/
def T1 (x : ℕ) : ℕ := ∏ p ∈ F x, p

/-- The 28 primes `q ≡ 3 mod 4` below 250. -/
def S : Finset ℕ := {3, 7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83, 103, 107, 127, 131, 139,
  151, 163, 167, 179, 191, 199, 211, 223, 227, 239}

/-- The part of `n!` made of the primes in `S`. -/
def M3 (n : ℕ) : ℕ := ∏ q ∈ S, q ^ (n.factorial).factorization q

/-- The part of `n!` made of the primes `≡ 1 mod 4` (those above `n` contribute `1`). -/
def R1 (n : ℕ) : ℕ := ∏ p ∈ F (2 * n), p ^ (n.factorial).factorization p

/-- The excess of `P n` over the `1 mod 4` part of `(n!)²`. -/
def E (n : ℕ) : ℕ := ∏ p ∈ F (2 * n), p ^ (2 * Nat.log p (n ^ 2 + 1))

/-! ### Valuation counting -/

theorem card_modEq_le (n r v : ℕ) (hr : 0 < r) :
    ((Finset.Icc 1 n).filter (fun k => k % r = v)).card ≤ n / r + 1 := by
  have _hr := hr
  rw [← Finset.card_range (n / r + 1)]
  apply Finset.card_le_card_of_injOn (fun k => k / r)
  · intro k hk
    have h := Finset.mem_filter.1 (Finset.mem_coe.1 hk)
    exact Finset.mem_coe.2 (Finset.mem_range.2
      (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_Icc.1 h.1).2)))
  · intro a ha b hb hab
    have h1 := Finset.mem_filter.1 (Finset.mem_coe.1 ha)
    have h2 := Finset.mem_filter.1 (Finset.mem_coe.1 hb)
    have hab' : a / r = b / r := hab
    calc a = r * (a / r) + a % r := (Nat.div_add_mod a r).symm
      _ = r * (b / r) + b % r := by rw [hab', h1.2, h2.2]
      _ = b := Nat.div_add_mod b r

theorem card_sq_add_one_le_aux1 (p j : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hj : 1 ≤ j) (a b : ℤ)
    (h1 : (p : ℤ) ^ j ∣ a ^ 2 + 1) (h2 : (p : ℤ) ^ j ∣ b ^ 2 + 1) :
    (p : ℤ) ^ j ∣ a - b ∨ (p : ℤ) ^ j ∣ a + b := by
  have hP : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have h : (p : ℤ) ^ j ∣ (a - b) * (a + b) := by
    have e : (a - b) * (a + b) = (a ^ 2 + 1) - (b ^ 2 + 1) := by ring
    rw [e]
    exact dvd_sub h1 h2
  by_cases hd : (p : ℤ) ∣ a - b
  · left
    have hs : ¬ (p : ℤ) ∣ a + b := by
      intro hs
      have h2a : (p : ℤ) ∣ 2 * a := by
        have e : 2 * a = (a - b) + (a + b) := by ring
        rw [e]
        exact dvd_add hd hs
      rcases hP.dvd_or_dvd h2a with h3 | h3
      · have h4 : p ∣ 2 := Int.natCast_dvd_natCast.1 (by exact_mod_cast h3)
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h4)
      · have h5 : (p : ℤ) ∣ a ^ 2 := dvd_pow h3 (by norm_num)
        have h6 : (p : ℤ) ∣ a ^ 2 + 1 := dvd_trans (dvd_pow_self _ (by omega)) h1
        exact hP.not_dvd_one ((dvd_add_right h5).1 h6)
    exact Prime.pow_dvd_of_dvd_mul_right hP j hs h
  · right
    exact Prime.pow_dvd_of_dvd_mul_left hP j hd h

theorem card_sq_add_one_le_aux2 (p j : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hj : 1 ≤ j) (k k0 : ℕ)
    (h1 : p ^ j ∣ k ^ 2 + 1) (h2 : p ^ j ∣ k0 ^ 2 + 1) :
    k % p ^ j = k0 % p ^ j ∨ k % p ^ j = (p ^ j - k0 % p ^ j) % p ^ j := by
  have hpos : 0 < p ^ j := Nat.pos_of_ne_zero (pow_ne_zero _ hp.ne_zero)
  have h1' : (p : ℤ) ^ j ∣ (k : ℤ) ^ 2 + 1 := by
    exact_mod_cast Int.natCast_dvd_natCast.2 h1
  have h2' : (p : ℤ) ^ j ∣ (k0 : ℤ) ^ 2 + 1 := by
    exact_mod_cast Int.natCast_dvd_natCast.2 h2
  rcases card_sq_add_one_le_aux1 p j hp hp2 hj k k0 h1' h2' with h | h
  · left
    have e : (k0 : ℤ) - k = -((k : ℤ) - k0) := by ring
    refine Nat.modEq_iff_dvd.2 ?_
    push_cast
    rw [e]
    exact (dvd_neg).2 h
  · right
    have hm : k0 % p ^ j ≤ p ^ j := (Nat.mod_lt _ hpos).le
    obtain ⟨c, hc⟩ := h
    refine Nat.modEq_iff_dvd.2 ?_
    refine ⟨1 + (k0 : ℤ) / (p : ℤ) ^ j - c, ?_⟩
    push_cast [Nat.cast_sub hm]
    have h3 := Int.emod_add_mul_ediv (k0 : ℤ) ((p : ℤ) ^ j)
    linear_combination -h3 - hc

theorem card_sq_add_one_le (n p j : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hj : 1 ≤ j) :
    ((Finset.Icc 1 n).filter (fun k => p ^ j ∣ k ^ 2 + 1)).card ≤ 2 * (n / p ^ j) + 2 := by
  have hpos : 0 < p ^ j := Nat.pos_of_ne_zero (pow_ne_zero _ hp.ne_zero)
  rcases Finset.eq_empty_or_nonempty ((Finset.Icc 1 n).filter (fun k => p ^ j ∣ k ^ 2 + 1))
    with he | ⟨k0, hk0⟩
  · rw [he]
    simp
  · have hk0' := (Finset.mem_filter.1 hk0).2
    have hsub : (Finset.Icc 1 n).filter (fun k => p ^ j ∣ k ^ 2 + 1)
        ⊆ (Finset.Icc 1 n).filter (fun k => k % p ^ j = k0 % p ^ j)
          ∪ (Finset.Icc 1 n).filter (fun k => k % p ^ j = (p ^ j - k0 % p ^ j) % p ^ j) := by
      intro k hk
      have hk' := Finset.mem_filter.1 hk
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases card_sq_add_one_le_aux2 p j hp hp2 hj k k0 hk'.2 hk0' with h | h
      · exact Or.inl ⟨hk'.1, h⟩
      · exact Or.inr ⟨hk'.1, h⟩
    calc ((Finset.Icc 1 n).filter (fun k => p ^ j ∣ k ^ 2 + 1)).card
        ≤ ((Finset.Icc 1 n).filter (fun k => k % p ^ j = k0 % p ^ j)
          ∪ (Finset.Icc 1 n).filter
            (fun k => k % p ^ j = (p ^ j - k0 % p ^ j) % p ^ j)).card :=
          Finset.card_le_card hsub
      _ ≤ ((Finset.Icc 1 n).filter (fun k => k % p ^ j = k0 % p ^ j)).card
          + ((Finset.Icc 1 n).filter
            (fun k => k % p ^ j = (p ^ j - k0 % p ^ j) % p ^ j)).card :=
          Finset.card_union_le _ _
      _ ≤ (n / p ^ j + 1) + (n / p ^ j + 1) :=
          Nat.add_le_add (card_modEq_le n (p ^ j) _ hpos) (card_modEq_le n (p ^ j) _ hpos)
      _ = 2 * (n / p ^ j) + 2 := by ring

theorem factorization_prod_eq_sum_card (p B : ℕ) (hp : p.Prime) (s : Finset ℕ) (f : ℕ → ℕ)
    (h0 : ∀ k ∈ s, f k ≠ 0) (hB : ∀ k ∈ s, f k < p ^ (B + 1)) :
    (∏ k ∈ s, f k).factorization p
      = ∑ j ∈ Finset.Icc 1 B, (s.filter (fun k => p ^ j ∣ f k)).card := by
  rw [Nat.factorization_prod h0, Finsupp.finsetSum_apply]
  have key : ∀ k ∈ s, (f k).factorization p
      = ((Finset.Icc 1 B).filter (fun j => p ^ j ∣ f k)).card := by
    intro k hk
    have hle : (f k).factorization p ≤ B := by
      by_contra hc
      have h1 : p ^ (B + 1) ∣ f k :=
        (hp.pow_dvd_iff_le_factorization (h0 k hk)).2 (by omega)
      have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero (h0 k hk)) h1
      have h3 := hB k hk
      omega
    have h4 : (Finset.Icc 1 B).filter (fun j => p ^ j ∣ f k)
        = Finset.Icc 1 ((f k).factorization p) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc,
        hp.pow_dvd_iff_le_factorization (h0 k hk)]
      omega
    rw [h4, Nat.card_Icc]
    omega
  rw [Finset.sum_congr rfl key]
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

theorem factorization_factorial_eq (p n B : ℕ) (hp : p.Prime) (hB : n < p ^ (B + 1)) :
    (n.factorial).factorization p = ∑ j ∈ Finset.Icc 1 B, n / p ^ j := by
  have hfact := Fact.mk hp
  have hlog : Nat.log p n < B + 1 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp
    · exact Nat.log_lt_of_lt_pow (by omega) hB
  rw [Nat.factorization_def _ hp, padicValNat_factorial hlog]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext j
  simp only [Finset.mem_Ico, Finset.mem_Icc]
  omega

theorem factorization_P_le (n p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (P n).factorization p
      ≤ 2 * (n.factorial).factorization p + 2 * Nat.log p (n ^ 2 + 1) := by
  have hlt : n ^ 2 + 1 < p ^ (Nat.log p (n ^ 2 + 1) + 1) :=
    Nat.lt_pow_succ_log_self hp.one_lt _
  have h1 : (P n).factorization p = ∑ j ∈ Finset.Icc 1 (Nat.log p (n ^ 2 + 1)),
      ((Finset.Icc 1 n).filter (fun k => p ^ j ∣ k ^ 2 + 1)).card := by
    unfold P
    refine factorization_prod_eq_sum_card p _ hp (Finset.Icc 1 n) (fun k => k ^ 2 + 1) ?_ ?_
    · intro k _
      exact Nat.succ_ne_zero _
    · intro k hk
      have h3 := Nat.pow_le_pow_left (Finset.mem_Icc.1 hk).2 2
      show k ^ 2 + 1 < p ^ (Nat.log p (n ^ 2 + 1) + 1)
      omega
  have hn : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
  have h2 : (n.factorial).factorization p
      = ∑ j ∈ Finset.Icc 1 (Nat.log p (n ^ 2 + 1)), n / p ^ j :=
    factorization_factorial_eq p n _ hp (by omega)
  rw [h1, h2, Finset.mul_sum]
  calc ∑ j ∈ Finset.Icc 1 (Nat.log p (n ^ 2 + 1)),
        ((Finset.Icc 1 n).filter (fun k => p ^ j ∣ k ^ 2 + 1)).card
      ≤ ∑ j ∈ Finset.Icc 1 (Nat.log p (n ^ 2 + 1)), (2 * (n / p ^ j) + 2) :=
        Finset.sum_le_sum
          (fun j hj => card_sq_add_one_le n p j hp hp2 (Finset.mem_Icc.1 hj).1)
    _ = ∑ j ∈ Finset.Icc 1 (Nat.log p (n ^ 2 + 1)), 2 * (n / p ^ j)
        + 2 * Nat.log p (n ^ 2 + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
        omega

/-! ### A prime above 2n, and the shape of P n -/

theorem not_sq (n j p : ℕ) (hp : p.Prime) (hj1 : 1 ≤ j) (hjn : j ≤ n) (hpn : 2 * n < p)
    (hdvd : p ∣ j ^ 2 + 1) : ¬ IsSquare (∏ i ∈ Finset.Icc 1 n, (i ^ 2 + 1)) := by
  have hjmem : j ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨hj1, hjn⟩
  rw [← Finset.mul_prod_erase _ _ hjmem]
  set R := ∏ i ∈ (Finset.Icc 1 n).erase j, (i ^ 2 + 1)
  have hR : ¬ p ∣ R := by
    intro h
    obtain ⟨i, hi, hpi⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h
    obtain ⟨hij, hi'⟩ := Finset.mem_erase.1 hi
    obtain ⟨hi1, hin⟩ := Finset.mem_Icc.1 hi'
    have hz : (p : ℤ) ∣ ((i : ℤ) - j) * ((i : ℤ) + j) := by
      have h1 : (p : ℤ) ∣ ((i ^ 2 + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 hpi
      have h2 : (p : ℤ) ∣ ((j ^ 2 + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 hdvd
      have he : ((i : ℤ) - j) * ((i : ℤ) + j) = ((i ^ 2 + 1 : ℕ) : ℤ) - ((j ^ 2 + 1 : ℕ) : ℤ) := by
        push_cast; ring
      rw [he]
      exact dvd_sub h1 h2
    rcases (Int.prime_iff_natAbs_prime.2 (by simpa using hp)).dvd_or_dvd hz with h3 | h3
    · have h4 := Int.natAbs_dvd_natAbs.2 h3
      simp only [Int.natAbs_natCast] at h4
      have h5 : ((i : ℤ) - j).natAbs ≠ 0 := by omega
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero h5) h4
      omega
    · have h4 := Int.natAbs_dvd_natAbs.2 h3
      simp only [Int.natAbs_natCast] at h4
      have h5 : ((i : ℤ) + j).natAbs = i + j := by omega
      rw [h5] at h4
      have := Nat.le_of_dvd (by omega) h4
      omega
  have hsq : ¬ p ^ 2 ∣ j ^ 2 + 1 := by
    intro h
    have := Nat.le_of_dvd (by positivity) h
    have : j ^ 2 + 1 < p ^ 2 := by nlinarith
    omega
  rintro ⟨m, hm⟩
  have hpm : p ∣ m := by
    have : p ∣ m * m := hm ▸ dvd_mul_of_dvd_left hdvd _
    rcases (Nat.Prime.dvd_mul hp).1 this with h | h <;> exact h
  have hp2 : p ^ 2 ∣ (j ^ 2 + 1) * R := by
    rw [hm, pow_two]
    exact Nat.mul_dvd_mul hpm hpm
  have hcop : Nat.Coprime (p ^ 2) R := Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hR)
  exact hsq (hcop.dvd_of_dvd_mul_right hp2)

theorem lt_of_isSquare (n p : ℕ) (hn : 2 ≤ n) (hsq : IsSquare (P n)) (hp : p.Prime)
    (hdvd : p ∣ P n) : p < 2 * n := by
  by_contra hlt
  have hne : p ≠ 2 * n := by
    intro h
    have h2 : 2 ∣ p := by rw [h]; exact dvd_mul_right 2 n
    have := hp.eq_one_or_self_of_dvd 2 h2
    omega
  unfold P at hsq hdvd
  obtain ⟨j, hj, hpj⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
  obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.1 hj
  exact not_sq n j p hp hj1 hjn (by omega) hpj hsq

theorem prime_33857 : Nat.Prime 33857 := by
  norm_num

theorem prime_2119937 : Nat.Prime 2119937 := by
  norm_num

theorem fact_sq_lt (n : ℕ) (hn : 1 ≤ n) : n.factorial ^ 2 < P n := by
  induction n, hn using Nat.le_induction with
  | base => simp [P]
  | succ n hn ih =>
    have h1 : P (n + 1) = P n * ((n + 1) ^ 2 + 1) := by
      unfold P
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1)]
    have h2 : (n + 1).factorial ^ 2 = n.factorial ^ 2 * (n + 1) ^ 2 := by
      rw [Nat.factorial_succ]
      ring
    rw [h1, h2]
    exact Nat.mul_lt_mul'' ih (Nat.lt_succ_self _)

theorem factorization_two_le_aux1 (n : ℕ) : P n ≠ 0 := by
  unfold P
  rw [Finset.prod_ne_zero_iff]
  intro j _
  omega

theorem factorization_two_le_aux2 (n : ℕ) : P (n + 1) = P n * ((n + 1) ^ 2 + 1) := by
  unfold P
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1)]

theorem factorization_two_le_aux3 (m : ℕ) : ¬ 2 ^ 2 ∣ m ^ 2 + 1 := by
  rintro ⟨c, hc⟩
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have : (2 * k) ^ 2 = 4 * (k * k) := by ring
    omega
  · have : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
    omega

theorem factorization_two_le_aux4 (m : ℕ) : (m ^ 2 + 1).factorization 2 ≤ 1 := by
  by_contra h
  have h2 : 2 ≤ (m ^ 2 + 1).factorization 2 := by omega
  exact factorization_two_le_aux3 m
    ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).2 h2)

theorem factorization_two_le_aux5 (m : ℕ) (hm : m % 2 = 0) :
    (m ^ 2 + 1).factorization 2 = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  rintro ⟨c, hc⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
  have : (2 * k) ^ 2 = 2 * (2 * (k * k)) := by ring
  omega

theorem factorization_two_le (n : ℕ) : (P n).factorization 2 ≤ (n + 1) / 2 := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    rw [factorization_two_le_aux2, Nat.factorization_mul (factorization_two_le_aux1 n) (by omega),
      Finsupp.add_apply]
    by_cases hpar : (n + 1) % 2 = 0
    · have := factorization_two_le_aux5 (n + 1) hpar
      omega
    · have := factorization_two_le_aux4 (n + 1)
      omega

theorem mod_four_of_dvd (n p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hdvd : p ∣ P n) : p % 4 = 1 := by
  unfold P at hdvd
  obtain ⟨j, hj, hpj⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
  have : Fact p.Prime := ⟨hp⟩
  have h0 : ((j ^ 2 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hpj
  push_cast at h0
  have h1 : (j : ZMod p) ^ 2 = -1 := eq_neg_of_add_eq_zero_left h0
  have h3 : p % 4 ≠ 3 := ZMod.mod_four_ne_three_of_sq_eq_neg_one h1
  rcases hp.eq_two_or_odd with h | h <;> omega

theorem P_le_aux1 (n : ℕ) :
    ∏ p ∈ F (2 * n), p ^ (P n).factorization p ≤ R1 n ^ 2 * E n := by
  unfold R1 E
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro p hp
  unfold F at hp
  obtain ⟨_, hpp, hp4⟩ := Finset.mem_filter.1 hp
  have hp2 : p ≠ 2 := by
    intro h
    omega
  calc p ^ (P n).factorization p
      ≤ p ^ (2 * (n.factorial).factorization p + 2 * Nat.log p (n ^ 2 + 1)) :=
        Nat.pow_le_pow_right hpp.pos (factorization_P_le n p hpp hp2)
    _ = (p ^ (n.factorial).factorization p) ^ 2 * p ^ (2 * Nat.log p (n ^ 2 + 1)) := by ring

theorem P_le (n : ℕ) (hn : 2 ≤ n) (hsq : IsSquare (P n)) :
    P n ≤ 2 ^ ((n + 1) / 2) * R1 n ^ 2 * E n := by
  have hm : P n ≠ 0 := factorization_two_le_aux1 n
  have hsub : (P n).primeFactors ⊆ insert 2 (F (2 * n)) := by
    intro p hp
    obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.1 hp
    by_cases h2 : p = 2
    · subst h2
      exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      unfold F
      rw [Finset.mem_filter, Finset.mem_range]
      have := lt_of_isSquare n p hn hsq hpp hpd
      exact ⟨by omega, hpp, mod_four_of_dvd n p hpp h2 hpd⟩
  have h2F : 2 ∉ F (2 * n) := by
    unfold F
    rw [Finset.mem_filter]
    rintro ⟨_, _, h⟩
    omega
  have hEq := Nat.prod_factorization_pow_eq_self hm
  rw [Nat.prod_factorization_eq_prod_primeFactors] at hEq
  have hone : ∀ p ∈ insert 2 (F (2 * n)), p ∉ (P n).primeFactors →
      1 ≤ p ^ (P n).factorization p := by
    intro p hp _
    apply Nat.one_le_pow
    rcases Finset.mem_insert.1 hp with h | h
    · omega
    · unfold F at h
      exact (Finset.mem_filter.1 h).2.1.pos
  calc P n = ∏ p ∈ (P n).primeFactors, p ^ (P n).factorization p := hEq.symm
    _ ≤ ∏ p ∈ insert 2 (F (2 * n)), p ^ (P n).factorization p :=
        Finset.prod_le_prod_of_subset_of_one_le' hsub hone
    _ = 2 ^ (P n).factorization 2 * ∏ p ∈ F (2 * n), p ^ (P n).factorization p :=
        Finset.prod_insert h2F
    _ ≤ 2 ^ ((n + 1) / 2) * (R1 n ^ 2 * E n) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (factorization_two_le n))
          (P_le_aux1 n)
    _ = 2 ^ ((n + 1) / 2) * R1 n ^ 2 * E n := by ring

/-! ### Primes 1 mod 4 -/

theorem card_four_mul_add_one_aux1 (q : ℕ) (hq : 0 < q) (hcop : Nat.Coprime 4 q) :
    ∃ k0, k0 < q ∧ q ∣ 4 * k0 + 1 := by
  have : NeZero q := ⟨hq.ne'⟩
  refine ⟨(-(↑(ZMod.unitOfCoprime 4 hcop)⁻¹ : ZMod q)).val, ZMod.val_lt _, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ZMod.natCast_zmod_val]
  have h4 : (4 : ZMod q) = ((ZMod.unitOfCoprime 4 hcop : (ZMod q)ˣ) : ZMod q) := by
    rw [ZMod.coe_unitOfCoprime]; norm_num
  rw [h4, mul_neg, Units.mul_inv, neg_add_cancel]

theorem card_four_mul_add_one (n p j : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    n / p ^ j ≤ ((Finset.range n).filter (fun k => p ^ j ∣ 4 * k + 1)).card := by
  have hq : 0 < p ^ j := Nat.pos_of_ne_zero (pow_ne_zero _ hp.ne_zero)
  have hcop : Nat.Coprime 4 (p ^ j) := by
    apply Nat.Coprime.pow_right
    have h2 : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2)
    have h3 : Nat.Coprime (2 ^ 2) p := Nat.Coprime.pow_left 2 h2
    exact h3
  obtain ⟨k0, hk0, hdvd0⟩ := card_four_mul_add_one_aux1 (p ^ j) hq hcop
  calc n / p ^ j = (Finset.range (n / p ^ j)).card := (Finset.card_range _).symm
    _ ≤ _ := by
      apply Finset.card_le_card_of_injOn (fun i => k0 + i * p ^ j)
      · intro i hi
        have hi1 : i ∈ Finset.range (n / p ^ j) := hi
        have hi2 : i < n / p ^ j := Finset.mem_range.1 hi1
        have h1 : (i + 1) * p ^ j ≤ n :=
          le_trans (Nat.mul_le_mul_right _ hi2) (Nat.div_mul_le_self n _)
        have h2 : (i + 1) * p ^ j = i * p ^ j + p ^ j := by ring
        have hmem : k0 + i * p ^ j ∈ (Finset.range n).filter (fun k => p ^ j ∣ 4 * k + 1) := by
          refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, ?_⟩
          · linarith
          · have h3 : 4 * (k0 + i * p ^ j) + 1 = (4 * k0 + 1) + p ^ j * (4 * i) := by ring
            rw [h3]
            exact dvd_add hdvd0 (dvd_mul_right _ _)
        exact hmem
      · intro a _ b _ h
        have h1 : k0 + a * p ^ j = k0 + b * p ^ j := h
        exact Nat.eq_of_mul_eq_mul_right hq (Nat.add_left_cancel h1)

theorem factorial_dvd_two_pow_mul_aux1 (n : ℕ) : (n.factorial).factorization 2 ≤ n := by
  have h := Nat.factorization_factorial_le_div_pred Nat.prime_two n
  simpa using h

theorem factorial_dvd_two_pow_mul (n : ℕ) :
    n.factorial ∣ 2 ^ n * ∏ k ∈ Finset.range n, (4 * k + 1) := by
  have hV : ∏ k ∈ Finset.range n, (4 * k + 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun k _ => Nat.succ_ne_zero _)
  have h2n : (2 : ℕ) ^ n ≠ 0 := by positivity
  rw [← Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero n) (mul_ne_zero h2n hV)]
  intro p
  rw [Nat.factorization_mul h2n hV, Finsupp.add_apply]
  by_cases hp : p.Prime
  swap
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _
  by_cases hp2 : p = 2
  · subst hp2
    rw [Nat.Prime.factorization_pow Nat.prime_two]
    simp only [Finsupp.single_eq_same]
    exact le_trans (factorial_dvd_two_pow_mul_aux1 n) (Nat.le_add_right _ _)
  · have hlt : 4 * n < p ^ (Nat.log p (4 * n) + 1) := Nat.lt_pow_succ_log_self hp.one_lt (4 * n)
    have hlt2 : n < p ^ (Nat.log p (4 * n) + 1) := lt_of_le_of_lt (by omega) hlt
    have e1 := factorization_factorial_eq p n (Nat.log p (4 * n)) hp hlt2
    have e2 := factorization_prod_eq_sum_card p (Nat.log p (4 * n)) hp (Finset.range n)
      (fun k => 4 * k + 1) (fun k _ => Nat.succ_ne_zero _)
      (fun k hk => by
        have h1 := Finset.mem_range.1 hk
        show 4 * k + 1 < p ^ (Nat.log p (4 * n) + 1)
        omega)
    have e3 : (∏ k ∈ Finset.range n, (4 * k + 1)).factorization p
        = ∑ j ∈ Finset.Icc 1 (Nat.log p (4 * n)),
            ((Finset.range n).filter (fun k => p ^ j ∣ 4 * k + 1)).card := e2
    rw [e1, e3]
    exact le_trans (Finset.sum_le_sum (fun j _ => card_four_mul_add_one n p j hp hp2))
      (Nat.le_add_left _ _)

theorem prod_four_mul_le (n : ℕ) :
    ∏ k ∈ Finset.range n, (4 * k + 1) ≤ 4 ^ n * n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Nat.factorial_succ, pow_succ]
    calc (∏ k ∈ Finset.range n, (4 * k + 1)) * (4 * n + 1)
        ≤ (4 ^ n * n.factorial) * (4 * (n + 1)) := Nat.mul_le_mul ih (by omega)
      _ = 4 ^ n * 4 * ((n + 1) * n.factorial) := by ring

theorem T1_step (x : ℕ) : T1 x ≤ T1 ((x + 3) / 4) * 8 ^ ((x + 3) / 4) := by
  have hnx : (x + 3) / 4 ≤ x := by omega
  have hx4 : x ≤ 4 * ((x + 3) / 4) := by omega
  generalize (x + 3) / 4 = n at hnx hx4 ⊢
  obtain ⟨Z, hZ⟩ := factorial_dvd_two_pow_mul n
  have hV : ∏ k ∈ Finset.range n, (4 * k + 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun k _ => Nat.succ_ne_zero _)
  have h2n : (2 : ℕ) ^ n ≠ 0 := by positivity
  have hZ0 : Z ≠ 0 := by
    intro h
    rw [h, mul_zero] at hZ
    exact (mul_ne_zero h2n hV) hZ
  have hsplit : T1 x = (∏ p ∈ (F x).filter (fun p => p ≤ n), p)
      * ∏ p ∈ (F x).filter (fun p => ¬ p ≤ n), p := by
    unfold T1
    exact (Finset.prod_filter_mul_prod_filter_not (F x) (fun p => p ≤ n) (fun p => p)).symm
  have hF : (F x).filter (fun p => p ≤ n) = F n := by
    ext p
    simp only [F, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, h⟩, h1⟩
      exact ⟨by omega, h⟩
    · rintro ⟨h1, h⟩
      exact ⟨⟨by omega, h⟩, by omega⟩
  have hdvd : (∏ p ∈ (F x).filter (fun p => ¬ p ≤ n), p) ∣ Z := by
    apply Finset.prod_primes_dvd
    · intro p hp
      simp only [F, Finset.mem_filter, Finset.mem_range] at hp
      exact hp.1.2.1.prime
    · intro p hp
      simp only [F, Finset.mem_filter, Finset.mem_range] at hp
      obtain ⟨⟨hpx, hpp, hp4⟩, hpn⟩ := hp
      have hmem : p / 4 ∈ Finset.range n := Finset.mem_range.2 (by omega)
      have h0 : 4 * (p / 4) + 1 ∣ ∏ k ∈ Finset.range n, (4 * k + 1) :=
        Finset.dvd_prod_of_mem (fun k => 4 * k + 1) hmem
      have he : 4 * (p / 4) + 1 = p := by omega
      rw [he] at h0
      have h2 : p ∣ n.factorial * Z := by
        rw [← hZ]
        exact Dvd.dvd.mul_left h0 _
      rcases (Nat.Prime.dvd_mul hpp).1 h2 with h | h
      · exact absurd ((Nat.Prime.dvd_factorial hpp).1 h) hpn
      · exact h
  have hZle : Z ≤ 8 ^ n := by
    have h3 := prod_four_mul_le n
    have h4 : n.factorial * Z ≤ n.factorial * 8 ^ n := by
      rw [← hZ]
      calc 2 ^ n * ∏ k ∈ Finset.range n, (4 * k + 1)
          ≤ 2 ^ n * (4 ^ n * n.factorial) := Nat.mul_le_mul_left _ h3
        _ = n.factorial * 8 ^ n := by
          have h5 : (8 : ℕ) ^ n = 2 ^ n * 4 ^ n := by norm_num [← mul_pow]
          rw [h5]
          ring
    exact Nat.le_of_mul_le_mul_left h4 (Nat.factorial_pos n)
  rw [hsplit, hF]
  exact Nat.mul_le_mul_left _ ((Nat.le_of_dvd (Nat.pos_of_ne_zero hZ0) hdvd).trans hZle)

theorem T1_le_aux1 (n : ℕ) (hn : n ≤ 4) : T1 n = 1 := by
  unfold T1
  apply Finset.prod_eq_one
  intro p hp
  simp only [F, Finset.mem_filter, Finset.mem_range] at hp
  obtain ⟨h1, hpp, h4⟩ := hp
  have h2 := hpp.two_le
  omega

theorem T1_le (x : ℕ) (hx : 1 ≤ x) : T1 x ≤ 2 ^ x * x ^ 2 := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    have hstep := T1_step x
    by_cases h1 : x = 1
    · subst h1
      rw [T1_le_aux1 1 (by norm_num)]
      norm_num
    by_cases h8 : x < 8
    · have hn : T1 ((x + 3) / 4) = 1 := T1_le_aux1 _ (by omega)
      rw [hn, one_mul] at hstep
      refine hstep.trans ?_
      interval_cases x <;> first | exact absurd rfl h1 | norm_num
    · have hn1 : 1 ≤ (x + 3) / 4 := by omega
      have hnx : (x + 3) / 4 < x := by omega
      have h4 : 4 * ((x + 3) / 4) ≤ x + 3 := by omega
      have ihn := ih ((x + 3) / 4) hnx hn1
      generalize (x + 3) / 4 = n at hstep hn1 hnx h4 ihn
      have hx8 : 8 ≤ x := by omega
      have hsq : 8 * n ^ 2 ≤ x ^ 2 := by
        nlinarith [Nat.mul_le_mul h4 h4, Nat.mul_le_mul_left x hx8]
      calc T1 x ≤ T1 n * 8 ^ n := hstep
        _ ≤ 2 ^ n * n ^ 2 * 8 ^ n := Nat.mul_le_mul_right _ ihn
        _ = 2 ^ (4 * n) * n ^ 2 := by
          have h5 : (8 : ℕ) ^ n = 2 ^ (3 * n) := by
            rw [pow_mul]
            norm_num
          rw [h5, show 4 * n = n + 3 * n by ring, pow_add]
          ring
        _ ≤ 2 ^ (x + 3) * n ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) h4)
        _ = 2 ^ x * (8 * n ^ 2) := by
          rw [pow_add]
          ring
        _ ≤ 2 ^ x * x ^ 2 := Nat.mul_le_mul_left _ hsq

/-! ### Lower bounds and the final count -/

theorem S_prime : ∀ q ∈ S, q.Prime ∧ q % 4 = 3 := by
  intro q hq
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  constructor <;> norm_num

theorem two_adic_ge (n : ℕ) : n ≤ (n.factorial).factorization 2 + Nat.log 2 n + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hf : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.factorization_def _ Nat.prime_two]
  have h := sub_one_mul_padicValNat_factorial (p := 2) n
  have hlen : (Nat.digits 2 n).length = Nat.log 2 n + 1 :=
    Nat.length_digits 2 n (by norm_num) (by omega)
  have hsum : (Nat.digits 2 n).sum ≤ (Nat.digits 2 n).length • 1 := by
    apply List.sum_le_card_nsmul
    intro d hd
    have := Nat.digits_lt_base (by norm_num) hd
    omega
  simp only [smul_eq_mul, mul_one] at hsum
  omega

theorem q_adic_ge (n q : ℕ) (hq : q.Prime) :
    n / q + n / q ^ 2 ≤ (n.factorial).factorization q := by
  have hf : Fact q.Prime := ⟨hq⟩
  rw [Nat.factorization_def _ hq]
  rw [padicValNat_factorial (p := q) (n := n) (b := max (Nat.log q n + 1) 3)
    (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))]
  have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Ico 1 (max (Nat.log q n + 1) 3) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_Ico]
    have := le_max_right (Nat.log q n + 1) 3
    omega
  calc n / q + n / q ^ 2 = ∑ i ∈ ({1, 2} : Finset ℕ), n / q ^ i := by
        rw [Finset.sum_pair (by norm_num)]; simp
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

theorem M3_pow_ge (n : ℕ) :
    2 ^ (∑ q ∈ S, Nat.log 2 (q ^ 8) * (n / q + n / q ^ 2)) ≤ M3 n ^ 8 := by
  unfold M3
  rw [← Finset.prod_pow, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) ?_
  intro q hq
  have hqp := (S_prime q hq).1
  have h1 : 2 ^ Nat.log 2 (q ^ 8) ≤ q ^ 8 := Nat.pow_log_le_self 2 (pow_ne_zero _ hqp.ne_zero)
  calc 2 ^ (Nat.log 2 (q ^ 8) * (n / q + n / q ^ 2))
      = (2 ^ Nat.log 2 (q ^ 8)) ^ (n / q + n / q ^ 2) := pow_mul _ _ _
    _ ≤ (q ^ 8) ^ (n / q + n / q ^ 2) := Nat.pow_le_pow_left h1 _
    _ ≤ (q ^ 8) ^ (n.factorial).factorization q :=
        Nat.pow_le_pow_right (pow_pos hqp.pos _) (q_adic_ge n q hqp)
    _ = (q ^ (n.factorial).factorization q) ^ 8 := by rw [← pow_mul, ← pow_mul, mul_comm]

theorem log_sqrt_le_aux2 (m : ℕ) (a : 21 ≤ m) : (m + 1) ^ 4 ≤ 2 * m ^ 4 := by
  have m2 : 21 * m ≤ m ^ 2 := by nlinarith
  have m3 : 21 * m ^ 2 ≤ m ^ 3 := by nlinarith
  have m4 : 21 * m ^ 3 ≤ m ^ 4 := by nlinarith
  have e : (m + 1) ^ 4 = m ^ 4 + 4 * m ^ 3 + 6 * m ^ 2 + 4 * m + 1 := by ring
  rw [e]
  linarith

theorem log_sqrt_le_aux1 (L : ℕ) (hL : 20 ≤ L) : (L + 1) ^ 4 ≤ 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    calc (k + 1 + 1) ^ 4 ≤ 2 * (k + 1) ^ 4 := log_sqrt_le_aux2 (k + 1) (by omega)
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (k + 1) := by ring

theorem log_sqrt_le (n : ℕ) (hn : 2 ^ 20 ≤ n) : 32 * (Nat.log 2 n + 1) * Nat.sqrt n ≤ n := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    norm_num at hn
  have hL : 20 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hn
  have h2 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn0
  have h4 : (Nat.log 2 n + 1) ^ 4 ≤ n := (log_sqrt_le_aux1 _ hL).trans h2
  have hs : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  apply (Nat.pow_le_pow_iff_left (by norm_num : 4 ≠ 0)).1
  calc (32 * (Nat.log 2 n + 1) * Nat.sqrt n) ^ 4
      = 2 ^ 20 * (Nat.log 2 n + 1) ^ 4 * (Nat.sqrt n * Nat.sqrt n) ^ 2 := by ring
    _ ≤ n * n * n ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul hn h4) (Nat.pow_le_pow_left hs 2)
    _ = n ^ 4 := by ring

theorem sum_S_ge_aux1 (f : ℕ → ℕ) :
    ∑ q ∈ S, f q = f 3 + (f 7 + (f 11 + (f 19 + (f 23 + (f 31 + (f 43 + (f 47 + (f 59 + (f 67 + (f 71 + (f 79 + (f 83 + (f 103 + (f 107 + (f 127 + (f 131 + (f 139 + (f 151 + (f 163 + (f 167 + (f 179 + (f 191 + (f 199 + (f 211 + (f 223 + (f 227 + (f 239))))))))))))))))))))))))))) := by
  unfold S
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
theorem sum_S_ge (n : ℕ) :
    27 * n ≤ (∑ q ∈ S, Nat.log 2 (q ^ 8) * (n / q + n / q ^ 2)) + 2752 := by
  rw [sum_S_ge_aux1]
  norm_num
  have h3 : n < 3 * (n / 3) + 3 := by omega
  have h9 : n < 9 * (n / 9) + 9 := by omega
  have h7 : n < 7 * (n / 7) + 7 := by omega
  have h49 : n < 49 * (n / 49) + 49 := by omega
  have h11 : n < 11 * (n / 11) + 11 := by omega
  have h121 : n < 121 * (n / 121) + 121 := by omega
  have h19 : n < 19 * (n / 19) + 19 := by omega
  have h361 : n < 361 * (n / 361) + 361 := by omega
  have h23 : n < 23 * (n / 23) + 23 := by omega
  have h529 : n < 529 * (n / 529) + 529 := by omega
  have h31 : n < 31 * (n / 31) + 31 := by omega
  have h961 : n < 961 * (n / 961) + 961 := by omega
  have h43 : n < 43 * (n / 43) + 43 := by omega
  have h1849 : n < 1849 * (n / 1849) + 1849 := by omega
  have h47 : n < 47 * (n / 47) + 47 := by omega
  have h2209 : n < 2209 * (n / 2209) + 2209 := by omega
  have h59 : n < 59 * (n / 59) + 59 := by omega
  have h3481 : n < 3481 * (n / 3481) + 3481 := by omega
  have h67 : n < 67 * (n / 67) + 67 := by omega
  have h4489 : n < 4489 * (n / 4489) + 4489 := by omega
  have h71 : n < 71 * (n / 71) + 71 := by omega
  have h5041 : n < 5041 * (n / 5041) + 5041 := by omega
  have h79 : n < 79 * (n / 79) + 79 := by omega
  have h6241 : n < 6241 * (n / 6241) + 6241 := by omega
  have h83 : n < 83 * (n / 83) + 83 := by omega
  have h6889 : n < 6889 * (n / 6889) + 6889 := by omega
  have h103 : n < 103 * (n / 103) + 103 := by omega
  have h10609 : n < 10609 * (n / 10609) + 10609 := by omega
  have h107 : n < 107 * (n / 107) + 107 := by omega
  have h11449 : n < 11449 * (n / 11449) + 11449 := by omega
  have h127 : n < 127 * (n / 127) + 127 := by omega
  have h16129 : n < 16129 * (n / 16129) + 16129 := by omega
  have h131 : n < 131 * (n / 131) + 131 := by omega
  have h17161 : n < 17161 * (n / 17161) + 17161 := by omega
  have h139 : n < 139 * (n / 139) + 139 := by omega
  have h19321 : n < 19321 * (n / 19321) + 19321 := by omega
  have h151 : n < 151 * (n / 151) + 151 := by omega
  have h22801 : n < 22801 * (n / 22801) + 22801 := by omega
  have h163 : n < 163 * (n / 163) + 163 := by omega
  have h26569 : n < 26569 * (n / 26569) + 26569 := by omega
  have h167 : n < 167 * (n / 167) + 167 := by omega
  have h27889 : n < 27889 * (n / 27889) + 27889 := by omega
  have h179 : n < 179 * (n / 179) + 179 := by omega
  have h32041 : n < 32041 * (n / 32041) + 32041 := by omega
  have h191 : n < 191 * (n / 191) + 191 := by omega
  have h36481 : n < 36481 * (n / 36481) + 36481 := by omega
  have h199 : n < 199 * (n / 199) + 199 := by omega
  have h39601 : n < 39601 * (n / 39601) + 39601 := by omega
  have h211 : n < 211 * (n / 211) + 211 := by omega
  have h44521 : n < 44521 * (n / 44521) + 44521 := by omega
  have h223 : n < 223 * (n / 223) + 223 := by omega
  have h49729 : n < 49729 * (n / 49729) + 49729 := by omega
  have h227 : n < 227 * (n / 227) + 227 := by omega
  have h51529 : n < 51529 * (n / 51529) + 51529 := by omega
  have h239 : n < 239 * (n / 239) + 239 := by omega
  have h57121 : n < 57121 * (n / 57121) + 57121 := by omega
  linarith

theorem numeric (n : ℕ) (hn : 2 ^ 20 ≤ n) :
    26 * n + 74 + 56 * Nat.log 2 n + 16 * Nat.sqrt n * (Nat.log 2 n + 1)
      ≤ ∑ q ∈ S, Nat.log 2 (q ^ 8) * (n / q + n / q ^ 2) := by
  have h1 := sum_S_ge n
  have h2 := log_sqrt_le n hn
  have h3 : 1024 ≤ Nat.sqrt n := by
    rw [Nat.le_sqrt]
    have : (2 : ℕ) ^ 20 = 1024 * 1024 := by norm_num
    omega
  have h4 : 1024 * (Nat.log 2 n + 1) ≤ Nat.sqrt n * (Nat.log 2 n + 1) :=
    Nat.mul_le_mul_right _ h3
  have e1 : 16 * Nat.sqrt n * (Nat.log 2 n + 1) = 16 * (Nat.sqrt n * (Nat.log 2 n + 1)) := by
    ring
  have e2 : 32 * (Nat.log 2 n + 1) * Nat.sqrt n = 32 * (Nat.sqrt n * (Nat.log 2 n + 1)) := by
    ring
  rw [e1]
  rw [e2] at h2
  generalize Nat.sqrt n * (Nat.log 2 n + 1) = t at *
  generalize (∑ q ∈ S, Nat.log 2 (q ^ 8) * (n / q + n / q ^ 2)) = Sg at *
  omega

theorem final_ineq_aux1 (n L s : ℕ) (hn : 1 ≤ n) (hlt : n < 2 ^ (L + 1)) :
    T1 (2 * n) * T1 n ^ 2 * (n ^ 2 + 1) ^ s
      ≤ 2 ^ (4 * n + 6 * L + 8 + 2 * (s * (L + 1))) := by
  have h2 : 2 ^ (L + 2) = 2 * 2 ^ (L + 1) := by ring
  have hA : T1 (2 * n) ≤ 2 ^ (2 * n + 2 * L + 4) := by
    calc T1 (2 * n) ≤ 2 ^ (2 * n) * (2 * n) ^ 2 := T1_le _ (by omega)
      _ ≤ 2 ^ (2 * n) * (2 ^ (L + 2)) ^ 2 := by
          apply Nat.mul_le_mul_left
          apply Nat.pow_le_pow_left
          omega
      _ = 2 ^ (2 * n + 2 * L + 4) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          ring
  have hB : T1 n ≤ 2 ^ (n + 2 * L + 2) := by
    calc T1 n ≤ 2 ^ n * n ^ 2 := T1_le _ hn
      _ ≤ 2 ^ n * (2 ^ (L + 1)) ^ 2 := by
          apply Nat.mul_le_mul_left
          apply Nat.pow_le_pow_left
          omega
      _ = 2 ^ (n + 2 * L + 2) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          ring
  have hC : n ^ 2 + 1 ≤ 2 ^ (2 * L + 2) := by
    calc n ^ 2 + 1 ≤ (n + 1) ^ 2 := by nlinarith
      _ ≤ (2 ^ (L + 1)) ^ 2 := Nat.pow_le_pow_left hlt 2
      _ = 2 ^ (2 * L + 2) := by
          rw [← pow_mul]
          congr 1
          ring
  calc T1 (2 * n) * T1 n ^ 2 * (n ^ 2 + 1) ^ s
      ≤ 2 ^ (2 * n + 2 * L + 4) * (2 ^ (n + 2 * L + 2)) ^ 2 * (2 ^ (2 * L + 2)) ^ s :=
        Nat.mul_le_mul (Nat.mul_le_mul hA (Nat.pow_le_pow_left hB 2)) (Nat.pow_le_pow_left hC s)
    _ = 2 ^ (4 * n + 6 * L + 8 + 2 * (s * (L + 1))) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        congr 1
        ring

theorem final_ineq (n : ℕ) (hn : 2 ^ 20 ≤ n) :
    2 ^ ((n + 1) / 2) * (T1 (2 * n) * T1 n ^ 2 * (n ^ 2 + 1) ^ Nat.sqrt n) ^ 2
      ≤ (2 ^ (n.factorial).factorization 2 * M3 n) ^ 2 := by
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have hX := final_ineq_aux1 n (Nat.log 2 n) (Nat.sqrt n) hn1
    (Nat.lt_pow_succ_log_self (by norm_num) n)
  have h2a := two_adic_ge n
  have hnum := numeric n hn
  have hM := M3_pow_ge n
  have e2 : 16 * Nat.sqrt n * (Nat.log 2 n + 1) = 16 * (Nat.sqrt n * (Nat.log 2 n + 1)) := by
    ring
  rw [e2] at hnum
  apply (Nat.pow_le_pow_iff_left (by norm_num : 4 ≠ 0)).1
  generalize (∑ q ∈ S, Nat.log 2 (q ^ 8) * (n / q + n / q ^ 2)) = Sg at hnum hM
  generalize T1 (2 * n) * T1 n ^ 2 * (n ^ 2 + 1) ^ Nat.sqrt n = X at hX ⊢
  generalize M3 n = M at hM ⊢
  generalize (n.factorial).factorization 2 = v at h2a ⊢
  generalize Nat.sqrt n * (Nat.log 2 n + 1) = t at hX hnum
  generalize Nat.log 2 n = L at hX hnum h2a
  calc (2 ^ ((n + 1) / 2) * X ^ 2) ^ 4 = 2 ^ ((n + 1) / 2 * 4) * X ^ 8 := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ 2 ^ ((n + 1) / 2 * 4) * (2 ^ (4 * n + 6 * L + 8 + 2 * t)) ^ 8 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hX 8)
    _ = 2 ^ ((n + 1) / 2 * 4 + (4 * n + 6 * L + 8 + 2 * t) * 8) := by
        rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ (v * 8 + Sg) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = (2 ^ v) ^ 8 * 2 ^ Sg := by rw [pow_add, pow_mul]
    _ ≤ (2 ^ v) ^ 8 * M ^ 8 := Nat.mul_le_mul_left _ hM
    _ = ((2 ^ v * M) ^ 2) ^ 4 := by ring

/-! ### The part of n! away from primes 1 mod 4, and the excess -/

theorem prod_pow_factorization_dvd (m : ℕ) (_hm : m ≠ 0) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime) : ∏ p ∈ T, p ^ m.factorization p ∣ m := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hs : ∀ p ∈ s, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
    have hap : a.Prime := hT a (Finset.mem_insert_self a s)
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ (Nat.ordProj_dvd m a) (ih hs)
    refine Nat.Coprime.prod_right fun p hp => ?_
    exact Nat.coprime_pow_primes _ _ hap (hs p hp) (fun h => ha (h ▸ hp))

theorem sub_prod_le_aux1 (x : ℕ) : ∀ p ∈ F x, p.Prime ∧ p % 4 = 1 := by
  intro p hp
  simp only [F, Finset.mem_filter] at hp
  exact hp.2

theorem sub_prod_le (n : ℕ) :
    R1 n * 2 ^ (n.factorial).factorization 2 * M3 n ≤ n.factorial := by
  have hF := sub_prod_le_aux1 (2 * n)
  have d1 : Disjoint (F (2 * n)) {2} := by
    rw [Finset.disjoint_singleton_right]
    intro h
    have := (hF 2 h).2
    omega
  have d2 : Disjoint (F (2 * n) ∪ {2}) S := by
    rw [Finset.disjoint_left]
    intro p hp hS
    have h3 := (S_prime p hS).2
    rcases Finset.mem_union.1 hp with h | h
    · have := (hF p h).2
      omega
    · rw [Finset.mem_singleton] at h
      omega
  have key : R1 n * 2 ^ (n.factorial).factorization 2 * M3 n
      = ∏ p ∈ (F (2 * n) ∪ {2}) ∪ S, p ^ (n.factorial).factorization p := by
    rw [Finset.prod_union d2, Finset.prod_union d1, Finset.prod_singleton]
    rfl
  rw [key]
  apply Nat.le_of_dvd (Nat.factorial_pos n)
  apply prod_pow_factorization_dvd _ (Nat.factorial_ne_zero n)
  intro p hp
  simp only [Finset.mem_union, Finset.mem_singleton] at hp
  rcases hp with (h | h) | h
  · exact (hF p h).1
  · rw [h]
    exact Nat.prime_two
  · exact (S_prime p h).1

theorem pow_log_le_aux (n p : ℕ) (hp : p.Prime) (hn : 1 ≤ n) :
    p ^ Nat.log p (n ^ 2 + 1)
      ≤ p * (if p ≤ n then p ^ 2 else 1) * (if p ≤ Nat.sqrt n then n ^ 2 + 1 else 1) := by
  have hne : n ^ 2 + 1 ≠ 0 := by positivity
  by_cases h1 : p ≤ Nat.sqrt n
  · have hpn : p ≤ n := h1.trans (Nat.sqrt_le_self n)
    rw [if_pos h1, if_pos hpn]
    calc p ^ Nat.log p (n ^ 2 + 1) ≤ n ^ 2 + 1 := Nat.pow_log_le_self p hne
      _ ≤ p * p ^ 2 * (n ^ 2 + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.mul_pos hp.pos (pow_pos hp.pos 2))
  · rw [if_neg h1, mul_one]
    by_cases h2 : p ≤ n
    · rw [if_pos h2]
      have h3 : n < p ^ 2 := Nat.sqrt_lt'.1 (not_le.1 h1)
      have h3b : (n + 1) ^ 2 ≤ (p ^ 2) ^ 2 := Nat.pow_le_pow_left h3 2
      have h3c : (p ^ 2) ^ 2 = p ^ 4 := by ring
      have h4 : n ^ 2 + 1 < p ^ 4 := by nlinarith
      have h5 : Nat.log p (n ^ 2 + 1) < 4 := Nat.log_lt_of_lt_pow hne h4
      calc p ^ Nat.log p (n ^ 2 + 1) ≤ p ^ 3 := Nat.pow_le_pow_right hp.pos (by omega)
        _ = p * p ^ 2 := by ring
    · rw [if_neg h2, mul_one]
      have h3 : n + 1 ≤ p := by omega
      have h3b : (n + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left h3 2
      have h4 : n ^ 2 + 1 < p ^ 2 := by nlinarith
      have h5 : Nat.log p (n ^ 2 + 1) < 2 := Nat.log_lt_of_lt_pow hne h4
      calc p ^ Nat.log p (n ^ 2 + 1) ≤ p ^ 1 := Nat.pow_le_pow_right hp.pos (by omega)
        _ = p := pow_one p

theorem E_le_aux1 (n : ℕ) :
    ∏ p ∈ F (2 * n), (if p ≤ n then p ^ 2 else 1) = T1 n ^ 2 := by
  rw [← Finset.prod_filter, T1, ← Finset.prod_pow]
  refine Finset.prod_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [F, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, h⟩, h2⟩
    exact ⟨by omega, h⟩
  · rintro ⟨h1, h⟩
    exact ⟨⟨by omega, h⟩, by omega⟩

theorem E_le_aux2 (n : ℕ) :
    ∏ p ∈ F (2 * n), (if p ≤ Nat.sqrt n then n ^ 2 + 1 else 1) ≤ (n ^ 2 + 1) ^ Nat.sqrt n := by
  rw [← Finset.prod_filter, Finset.prod_const]
  apply Nat.pow_le_pow_right (by positivity)
  calc ((F (2 * n)).filter (fun p => p ≤ Nat.sqrt n)).card
      ≤ (Finset.Icc 1 (Nat.sqrt n)).card := by
        apply Finset.card_le_card
        intro p hp
        simp only [F, Finset.mem_filter, Finset.mem_range] at hp
        rw [Finset.mem_Icc]
        exact ⟨hp.1.2.1.pos, hp.2⟩
    _ = Nat.sqrt n := by simp

theorem E_le (n : ℕ) (hn : 1 ≤ n) :
    E n ≤ (T1 (2 * n) * T1 n ^ 2 * (n ^ 2 + 1) ^ Nat.sqrt n) ^ 2 := by
  have hE : E n = (∏ p ∈ F (2 * n), p ^ Nat.log p (n ^ 2 + 1)) ^ 2 := by
    rw [E, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_mul, mul_comm]
  rw [hE]
  apply Nat.pow_le_pow_left
  have hF := sub_prod_le_aux1 (2 * n)
  calc ∏ p ∈ F (2 * n), p ^ Nat.log p (n ^ 2 + 1)
      ≤ ∏ p ∈ F (2 * n), (p * (if p ≤ n then p ^ 2 else 1)
          * (if p ≤ Nat.sqrt n then n ^ 2 + 1 else 1)) :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
          (fun p hp => pow_log_le_aux n p (hF p hp).1 hn)
    _ = T1 (2 * n) * (∏ p ∈ F (2 * n), (if p ≤ n then p ^ 2 else 1))
          * (∏ p ∈ F (2 * n), (if p ≤ Nat.sqrt n then n ^ 2 + 1 else 1)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        rfl
    _ ≤ T1 (2 * n) * T1 n ^ 2 * (n ^ 2 + 1) ^ Nat.sqrt n := by
        rw [E_le_aux1]
        exact Nat.mul_le_mul_left _ (E_le_aux2 n)

/-! ### Assembly -/

theorem tail (n : ℕ) (hn : 2 ^ 20 ≤ n) : ¬ IsSquare (P n) := by
  intro hsq
  have h1 := fact_sq_lt n (by omega)
  have h2 := P_le n (by omega) hsq
  have h3 := sub_prod_le n
  have h4 := E_le n (by omega)
  have h5 := final_ineq n hn
  have h6 : (R1 n * 2 ^ (n.factorial).factorization 2 * M3 n) ^ 2 ≤ n.factorial ^ 2 :=
    Nat.pow_le_pow_left h3 2
  have h7 : P n ≤ (R1 n * 2 ^ (n.factorial).factorization 2 * M3 n) ^ 2 := by
    calc P n ≤ 2 ^ ((n + 1) / 2) * R1 n ^ 2 * E n := h2
      _ ≤ 2 ^ ((n + 1) / 2) * R1 n ^ 2
            * (T1 (2 * n) * T1 n ^ 2 * (n ^ 2 + 1) ^ Nat.sqrt n) ^ 2 :=
          Nat.mul_le_mul_left _ h4
      _ = R1 n ^ 2
            * (2 ^ ((n + 1) / 2) * (T1 (2 * n) * T1 n ^ 2 * (n ^ 2 + 1) ^ Nat.sqrt n) ^ 2) := by
          ring
      _ ≤ R1 n ^ 2 * (2 ^ (n.factorial).factorization 2 * M3 n) ^ 2 :=
          Nat.mul_le_mul_left _ h5
      _ = (R1 n * 2 ^ (n.factorial).factorization 2 * M3 n) ^ 2 := by ring
  exact absurd (lt_of_lt_of_le h1 (h7.trans h6)) (lt_irrefl _)

end OMA.Cill

theorem OMA.solution : OMA.R_mse_3358067_R1.H2 := by
  intro n hn
  by_cases h1 : n ≤ 16928
  · exact OMA.Cill.not_sq n 184 33857 OMA.Cill.prime_33857 (by norm_num) (by omega) (by omega)
      (by norm_num)
  · by_cases h2 : n < 2 ^ 20
    · exact OMA.Cill.not_sq n 1456 2119937 OMA.Cill.prime_2119937 (by norm_num) (by omega)
        (by omega) (by norm_num)
    · exact OMA.Cill.tail n (by omega)
