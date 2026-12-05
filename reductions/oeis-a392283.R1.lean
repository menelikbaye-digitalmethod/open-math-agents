import OMAStatements.S_oeis_a392283

/-!
This reduction verifies the equivalence for every number with at most two distinct
prime factors. It also bounds the totient of any A039777 member. The remaining
cases are the even exclusion and the two implications for odd numbers.
-/

namespace OMA.R_oeis_a392283_R1

open OMA.S_oeis_a392283

private theorem factor_sum_bound (n d : ℕ) (hn : 1 < n)
    (hbelow : (∏ p ∈ n.primeFactors, p) + (∏ p ∈ n.primeFactors, n.factorization p) < n + 1)
    (hmin : ∀ t, 2 ≤ t → t ∣ n → d ≤ t) :
    d * ((∏ p ∈ n.primeFactors, p) + (∏ p ∈ n.primeFactors, n.factorization p)) ≤ n + d ^ 2 := by
  let r := ∏ p ∈ n.primeFactors, p
  let s := ∏ p ∈ n.factorization.support, p ^ (n.factorization p - 1)
  have hprime (p : ℕ) (hp : p ∈ n.factorization.support) : p.Prime :=
    Nat.prime_of_mem_primeFactors hp
  have hpositive (p : ℕ) (hp : p ∈ n.factorization.support) : 0 < n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  have hprod : r * s = n := by
    change (∏ p ∈ n.factorization.support, p) *
      (∏ p ∈ n.factorization.support, p ^ (n.factorization p - 1)) = n
    rw [← Finset.prod_mul_distrib]
    calc
      _ = n.factorization.prod (· ^ ·) := by
        apply Finset.prod_congr rfl
        intro p hp
        have hpos := hpositive p hp
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n.factorization p)]
      _ = n := Nat.prod_factorization_pow_eq_self (by omega)
  have he : (∏ p ∈ n.primeFactors, n.factorization p) ≤ s := by
    apply Finset.prod_le_prod'
    intro p hp
    have hpos := hpositive p hp
    exact (show n.factorization p ≤ 2 ^ (n.factorization p - 1) by
      have hl := @Nat.lt_two_pow_self (n.factorization p - 1)
      omega).trans (Nat.pow_le_pow_left (hprime p hp).two_le _)
  have hposr : 0 < r := Finset.prod_pos fun p hp => (hprime p hp).pos
  have hposs : 0 < s := Finset.prod_pos fun p hp => pow_pos (hprime p hp).pos _
  have hpose : 0 < (∏ p ∈ n.primeFactors, n.factorization p) := Finset.prod_pos hpositive
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hpr : p ∣ r := Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩)
  have hr : 2 ≤ r := hp.two_le.trans (Nat.le_of_dvd hposr hpr)
  have hs : 2 ≤ s := by
    by_contra! h
    have hs1 : s = 1 := by omega
    have hrn : r = n := by simpa only [hs1, mul_one] using hprod
    change r + (∏ p ∈ n.primeFactors, n.factorization p) < n + 1 at hbelow
    omega
  have hdr := hmin r hr ⟨s, hprod.symm⟩
  have hds := hmin s hs ⟨r, by rw [Nat.mul_comm, hprod]⟩
  have hsums : (∏ p ∈ n.primeFactors, p) + (∏ p ∈ n.primeFactors, n.factorization p) ≤ r + s := Nat.add_le_add_left he r
  refine (Nat.mul_le_mul_left d hsums).trans ?_
  have hnn : (0 : ℤ) ≤ ((r : ℤ) - d) * ((s : ℤ) - d) :=
    mul_nonneg (by omega) (by omega)
  zify at hprod ⊢
  nlinarith

private theorem totient_bound {m d : ℕ} (hm : 9 < m) (hs : satisfiesA039777 m)
    (hmin : ∀ t, 2 ≤ t → t ∣ m - 1 → d ≤ t) : d * m.totient ≤ (m - 1) + d ^ 2 := by
  change m.totient = (∏ p ∈ (m - 1).primeFactors, p) +
    (∏ p ∈ (m - 1).primeFactors, (m - 1).factorization p) at hs
  rw [hs]
  exact factor_sum_bound (m - 1) d (by omega) (by
    rw [← hs]
    have := Nat.totient_lt m (by omega)
    omega) hmin

/-- A039777 membership bounds the totient. The stronger bound applies when m is even. -/
theorem solution_bounds {m : ℕ} (hm : 9 < m) (hs : satisfiesA039777 m) :
    2 * m.totient ≤ m + 3 ∧ (Even m → 3 * m.totient ≤ m + 8) := by
  constructor
  · have hb := totient_bound hm hs (d := 2) (fun _ ht _ => ht)
    omega
  · intro he
    have hmod := Nat.even_iff.mp he
    have hb := totient_bound hm hs (d := 3) (by
      intro t ht hd
      by_contra! h
      have : t = 2 := by omega
      subst t
      omega)
    omega

private theorem totient_bound_of_six_dvd {m : ℕ} (hm : 9 < m) (hs : satisfiesA039777 m)
    (h2 : 2 ∣ m) (h3 : 3 ∣ m) : 5 * m.totient ≤ m + 24 := by
  have ht := totient_bound hm hs (d := 5) (by
    intro t hle hd
    by_contra! h
    have ht : t = 2 ∨ t = 3 ∨ t = 4 := by omega
    rcases ht with rfl | rfl | rfl
    · omega
    · omega
    · have := (by decide : 2 ∣ 4).trans hd
      omega)
  omega

/-- Both sets omit m when its totient exceeds (m+3)/2. -/
theorem both_false_of_large_totient {m : ℕ} (hm : 9 < m) (h : m + 3 < 2 * m.totient) :
    (¬ m.totient ∣ m + 3) ∧ ¬ satisfiesA039777 m := by
  constructor
  · intro hd
    have eq := Nat.eq_of_dvd_of_lt_two_mul (by omega : m + 3 ≠ 0) hd h
    have := Nat.totient_lt m (by omega)
    omega
  · intro hs
    have := (solution_bounds hm hs).1
    omega

private theorem even_not_divides {m : ℕ} (hm : 9 < m) (he : Even m) :
    ¬ m.totient ∣ m + 3 := by
  intro h
  have hd := (even_iff_two_dvd.mp (Nat.totient_even (by omega : 2 < m))).trans h
  have := Nat.even_iff.mp he
  omega

private theorem ratio_mono {d p : ℕ} (h0 : 0 < d) (hle : d ≤ p) :
    (1 : ℚ) - (d : ℚ)⁻¹ ≤ 1 - (p : ℚ)⁻¹ :=
  sub_le_sub_left (inv_anti₀ (by exact_mod_cast h0) (by exact_mod_cast hle)) 1

private theorem totient_pair {m p q : ℕ} (hne : p ≠ q) (h : m.primeFactors = {p, q}) :
    (m.totient : ℚ) = m * ((1 - (p : ℚ)⁻¹) * (1 - (q : ℚ)⁻¹)) := by
  rw [Nat.totient_eq_mul_prod_factors, h, Finset.prod_insert (by simp [hne]), Finset.prod_singleton]

private theorem one_prime_above_45 {m p : ℕ} (hm : 45 < m) (hp : p.Prime)
    (h : m.primeFactors = {p}) : (m.totient ∣ m + 3) ↔ satisfiesA039777 m := by
  have pm : p ∣ m := Nat.dvd_of_mem_primeFactors (by simp [h])
  have form : (m.totient : ℚ) = m * (1 - (p : ℚ)⁻¹) := by
    rw [Nat.totient_eq_mul_prod_factors, h, Finset.prod_singleton]
  have hM : (45 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  by_cases eq : p = 2
  · subst p
    have he := even_iff_two_dvd.mpr pm
    have form' : (m.totient : ℚ) = m / 2 := by rw [form]; norm_num; ring
    refine iff_of_false (even_not_divides (by omega) he) fun hs => ?_
    have hb : 3 * (m.totient : ℚ) ≤ m + 8 := by exact_mod_cast (solution_bounds (by omega) hs).2 he
    linarith
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have lower : (2 : ℚ) / 3 ≤ 1 - (p : ℚ)⁻¹ := by
      convert ratio_mono (by decide : 0 < 3) hp3 using 1
      norm_num
    have ht := mul_le_mul_of_nonneg_left lower (by positivity : (0 : ℚ) ≤ (m : ℚ))
    have large : m + 3 < 2 * m.totient := by
      exact_mod_cast (show (m : ℚ) + 3 < 2 * (m.totient : ℚ) by linarith)
    obtain ⟨hd, hs⟩ := both_false_of_large_totient (by omega) large
    exact iff_of_false hd hs

private theorem two_primes_above_45 {m p q : ℕ} (hm : 45 < m) (hp : p.Prime)
    (hq : q.Prime) (hpq : p < q) (h : m.primeFactors = {p, q}) :
    (m.totient ∣ m + 3) ↔ satisfiesA039777 m := by
  have pm : p ∣ m := Nat.dvd_of_mem_primeFactors (by simp [h])
  have qm : q ∣ m := Nat.dvd_of_mem_primeFactors (by simp [h])
  have hM : (45 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  have form := totient_pair hpq.ne h
  have hq4 : q ≠ 4 := fun eq => (by decide : ¬ Nat.Prime 4) (eq ▸ hq)
  by_cases eq : p = 2
  · subst p
    have he := even_iff_two_dvd.mpr pm
    refine iff_of_false (even_not_divides (by omega) he) fun hs => ?_
    by_cases eq : q = 3
    · subst q
      have form' : (m.totient : ℚ) = m / 3 := by rw [form]; norm_num; ring
      have hb : 5 * (m.totient : ℚ) ≤ m + 24 := by
        exact_mod_cast totient_bound_of_six_dvd (by omega) hs pm qm
      linarith
    · have hq5 : 5 ≤ q := by omega
      have low : (4 : ℚ) / 5 ≤ 1 - (q : ℚ)⁻¹ := by
        convert ratio_mono (by decide : 0 < 5) hq5 using 1
        norm_num
      have hfrac : (2 : ℚ) / 5 ≤ (1 - ((2 : ℕ) : ℚ)⁻¹) * (1 - (q : ℚ)⁻¹) := by
        norm_num
        linarith
      have ht := mul_le_mul_of_nonneg_left hfrac (by positivity : (0 : ℚ) ≤ (m : ℚ))
      have hb : 3 * (m.totient : ℚ) ≤ m + 8 := by
        exact_mod_cast (solution_bounds (by omega) hs).2 he
      linarith
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hq5 : 5 ≤ q := by omega
    have hlowp : (2 : ℚ) / 3 ≤ 1 - (p : ℚ)⁻¹ := by
      convert ratio_mono (by decide : 0 < 3) hp3 using 1
      norm_num
    have hlowq : (4 : ℚ) / 5 ≤ 1 - (q : ℚ)⁻¹ := by
      convert ratio_mono (by decide : 0 < 5) hq5 using 1
      norm_num
    have hfrac : (8 : ℚ) / 15 ≤ (1 - (p : ℚ)⁻¹) * (1 - (q : ℚ)⁻¹) := by
      calc
        _ = (2 / 3) * (4 / 5) := by norm_num
        _ ≤ _ := mul_le_mul hlowp hlowq (by norm_num) (by linarith)
    have ht := mul_le_mul_of_nonneg_left hfrac (by positivity : (0 : ℚ) ≤ (m : ℚ))
    have large : m + 3 < 2 * m.totient := by
      exact_mod_cast (show (m : ℚ) + 3 < 2 * (m.totient : ℚ) by linarith)
    obtain ⟨hd, hs⟩ := both_false_of_large_totient (by omega) large
    exact iff_of_false hd hs

/-- The equivalence holds when m has at most two distinct prime factors. -/
theorem at_most_two_primes {m : ℕ} (hm : 9 < m) (hcard : m.primeFactors.card ≤ 2) :
    (m.totient ∣ m + 3) ↔ satisfiesA039777 m := by
  by_cases hsmall : m < 46
  · have h : ∀ x : Fin 46, 9 < x.val →
        ((x.val.totient ∣ x.val + 3) ↔ satisfiesA039777 x.val) := by
      unfold satisfiesA039777
      decide +kernel
    exact h ⟨m, hsmall⟩ hm
  · have hpos : 0 < m.primeFactors.card := by
      obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
      exact Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩⟩
    have cases : m.primeFactors.card = 1 ∨ m.primeFactors.card = 2 := by omega
    rcases cases with h1 | h2
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
      exact one_prime_above_45 (by omega) (Nat.prime_of_mem_primeFactors (show p ∈ m.primeFactors by simp [hp])) hp
    · obtain ⟨p, q, ne, h⟩ := Finset.card_eq_two.mp h2
      have hp : p.Prime := Nat.prime_of_mem_primeFactors (show p ∈ m.primeFactors by simp [h])
      have hq : q.Prime := Nat.prime_of_mem_primeFactors (show q ∈ m.primeFactors by simp [h])
      rcases lt_or_gt_of_ne ne with hlt | hlt
      · exact two_primes_above_45 (by omega) hp hq hlt h
      · exact two_primes_above_45 (by omega) hq hp hlt (by simpa [Finset.pair_comm] using h)

/-- Exclude even members of A039777 after the unconditional totient bounds. -/
def H1 : Prop :=
  ∀ m : ℕ, 9 < m → 3 ≤ m.primeFactors.card → Even m →
    3 * m.totient ≤ m + 8 → (6 ∣ m → 5 * m.totient ≤ m + 24) →
    ¬ satisfiesA039777 m

/-- Show that the remaining odd totient-divisibility solutions belong to A039777. -/
def H2 : Prop :=
  ∀ m : ℕ, 9 < m → 3 ≤ m.primeFactors.card → Odd m →
    2 * m.totient ≤ m + 3 → m.totient ∣ m + 3 → satisfiesA039777 m

/-- Show that the remaining odd A039777 members satisfy totient divisibility. -/
def H3 : Prop :=
  ∀ m : ℕ, 9 < m → 3 ≤ m.primeFactors.card → Odd m →
    2 * m.totient ≤ m + 3 → satisfiesA039777 m → m.totient ∣ m + 3

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a392283.main := by
  intro evenCase oddForward oddBackward m hm
  by_cases hcard : m.primeFactors.card ≤ 2
  · exact at_most_two_primes hm hcard
  have hthree : 3 ≤ m.primeFactors.card := by omega
  by_cases he : Even m
  · refine iff_of_false (even_not_divides hm he) fun hs => ?_
    exact evenCase m hm hthree he ((solution_bounds hm hs).2 he) (fun h6 =>
      totient_bound_of_six_dvd hm hs ((by decide : 2 ∣ 6).trans h6)
        ((by decide : 3 ∣ 6).trans h6)) hs
  · have ho : Odd m := Nat.not_even_iff_odd.mp he
    by_cases hlarge : m + 3 < 2 * m.totient
    · obtain ⟨hd, hs⟩ := both_false_of_large_totient hm hlarge
      exact iff_of_false hd hs
    have hb : 2 * m.totient ≤ m + 3 := by omega
    exact ⟨oddForward m hm hthree ho hb, oddBackward m hm hthree ho hb⟩

end OMA.R_oeis_a392283_R1
