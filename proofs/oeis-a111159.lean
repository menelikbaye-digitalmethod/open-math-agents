import OMAStatements.S_oeis_a111159

-- Problem: A111159: Numbers k such that A111075(k) is odd.
-- Credit: @sobrien032

/-!
# Parity of Paul D. Hanna's Fibonacci divisor sum

Max Alekseyev confirmed the square families in OEIS A111159 (2005).
The quotient parity also follows from Lemma 2 of Tamás Lengyel,
*The Order of the Fibonacci and Lucas Numbers* (1995). Here the
Fibonacci addition formula proves it directly. Complementary divisors
then count the odd summands, including when the index is divisible by 3.
-/

namespace A111159Fib

theorem odd_fib_iff (n : ℕ) : Odd (Nat.fib n) ↔ ¬ 3 ∣ n := by
  constructor
  · intro ho h
    apply ho.not_two_dvd_nat
    exact (Nat.fib_dvd 3 n h : Nat.fib 3 ∣ Nat.fib n)
  · intro h
    apply Nat.coprime_two_left.mp
    change Nat.gcd (Nat.fib 3) (Nat.fib n) = 1
    rw [← Nat.fib_gcd, ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr h).gcd_eq_one]
    rfl

theorem ratio_mul_odd (d : ℕ) (hd : 0 < d) (h3 : 3 ∣ d) (k : ℕ) :
    Odd (Nat.fib (k * d) / Nat.fib d) ↔ Odd k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hd1 : d - 1 + 1 = d := by omega
    have hshift : k * d + (d - 1) + 1 = (k + 1) * d := by
      rw [Nat.add_assoc, hd1, Nat.add_mul, Nat.one_mul]
    have hf := Nat.fib_add (k * d) (d - 1)
    rw [hshift, hd1] at hf
    have hmul : Nat.fib (k * d) / Nat.fib d * Nat.fib d = Nat.fib (k * d) :=
      Nat.div_mul_cancel (Nat.fib_dvd d (k * d) (dvd_mul_left d k))
    have hq : Nat.fib ((k + 1) * d) / Nat.fib d =
        (Nat.fib (k * d) / Nat.fib d) * Nat.fib (d - 1) + Nat.fib (k * d + 1) := by
      rw [hf]
      apply Nat.div_eq_of_eq_mul_left (Nat.fib_pos.mpr hd)
      rw [Nat.add_mul]
      calc
        _ = (Nat.fib (k * d) / Nat.fib d * Nat.fib d) * Nat.fib (d - 1) +
            Nat.fib (k * d + 1) * Nat.fib d := by rw [hmul]
        _ = _ := by ring
    have ho1 : Odd (Nat.fib (d - 1)) := (odd_fib_iff _).mpr (by omega)
    have h3k : 3 ∣ k * d := dvd_mul_of_dvd_right h3 k
    have ho2 : ¬ Even (Nat.fib (k * d + 1)) :=
      Nat.not_even_iff_odd.mpr ((odd_fib_iff _).mpr (by omega))
    simp only [hq, Nat.odd_add, Nat.odd_mul, ho1, and_true, ho2, iff_false, ih, Nat.odd_add_one]

theorem ratio_odd (n d : ℕ) (hn : 0 < n) (hd : d ∈ n.divisors) :
    Odd (Nat.fib n / Nat.fib d) ↔ if 3 ∣ n then 3 ∣ d ∧ Odd (n / d) else True := by
  have hdn := (Nat.mem_divisors.mp hd).1
  have hmul := Nat.div_mul_cancel (Nat.fib_dvd d n hdn)
  by_cases h3 : 3 ∣ n
  · rw [if_pos h3]
    by_cases h3d : 3 ∣ d
    · simpa [h3d, Nat.div_mul_cancel hdn] using
        ratio_mul_odd d (Nat.pos_of_dvd_of_pos hdn hn) h3d (n / d)
    · have hno : ¬ Odd (Nat.fib n / Nat.fib d) := by
        intro ho
        apply (odd_fib_iff n).mp _ h3
        rw [← hmul]
        exact ho.mul ((odd_fib_iff d).mpr h3d)
      simp [h3d, hno]
  · rw [if_neg h3, iff_true]
    have hodd := (odd_fib_iff n).mpr h3
    rw [← hmul] at hodd
    exact (Nat.odd_mul.mp hodd).1

end A111159Fib

namespace A111159Count

open Finset OMA.S_oeis_a111159

/-- When n = 3m, complementary divisors identify the odd summands with
the odd divisors of m. -/
private theorem count_complements (m : ℕ) (hm : 0 < m) :
    ((3*m).divisors.filter (fun d => 3 ∣ d ∧ Odd (3*m/d))).card =
      (m.divisors.filter Odd).card := by
  have inv {d : ℕ} (hd : d ∣ m) : m / (m/d) = d := by
    exact Nat.div_div_self hd hm.ne'
  have cancel (d : ℕ) : 3*m/(3*d) = m/d := Nat.mul_div_mul_left _ _ (by decide)
  apply Finset.card_bij' (fun d _ => 3*m/d) (fun k _ => 3*(m/k))
  · intro d hd
    obtain ⟨hd, ⟨s,rfl⟩, ho⟩ := mem_filter.mp hd
    have hs : s ∣ m := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3)
      (Nat.dvd_of_mem_divisors hd)
    rw [cancel] at ho ⊢
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hs, hm.ne'⟩, ho⟩
  · intro k hk
    obtain ⟨hk, ho⟩ := mem_filter.mp hk
    have hd := Nat.dvd_of_mem_divisors hk
    apply mem_filter.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left 3 (Nat.div_dvd_of_dvd hd),
      by positivity⟩, dvd_mul_right _ _, ?_⟩
    rwa [cancel, inv hd]
  · intro d hd
    obtain ⟨hd, ⟨s,rfl⟩, _⟩ := mem_filter.mp hd
    have hs : s ∣ m := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3)
      (Nat.dvd_of_mem_divisors hd)
    rw [cancel, inv hs]
  · intro k hk
    rw [cancel, inv (Nat.dvd_of_mem_divisors (mem_filter.mp hk).1)]

theorem criterion
    (ratio : ∀ n d : ℕ, 0 < n → d ∈ n.divisors →
      (Odd (Nat.fib n / Nat.fib d) ↔ if 3 ∣ n then 3 ∣ d ∧ Odd (n/d) else True))
    (n : ℕ) (hn : 0 < n) :
    Odd (a111075 n) ↔ if 3 ∣ n then Odd (((n/3).divisors.filter Odd).card)
      else Odd n.divisors.card := by
  rw [a111075, Finset.odd_sum_iff_odd_card_odd]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    have h3 : 3 ∣ 3*m := dvd_mul_right _ _
    have hfilter : ∀ d ∈ (3*m).divisors, Odd (Nat.fib (3*m)/Nat.fib d) ↔ 3 ∣ d ∧ Odd (3*m/d) :=
      fun d hd => by simpa only [if_pos h3] using ratio _ d hn hd
    rw [Finset.filter_congr hfilter, count_complements,
      Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
    omega
  · have hfull : ∀ d ∈ n.divisors, Odd (Nat.fib n / Nat.fib d) :=
      fun d hd => (ratio _ d hn hd).2 (by simp [h])
    rw [Finset.filter_true_of_mem hfull]

end A111159Count

namespace A111159Squares

open OMA.S_oeis_a111159

private theorem card_square_divisors (m : ℕ) (hm : 0 < m) :
    Odd ((m ^ 2).divisors.card) := by
  rw [Nat.card_divisors (by positivity)]
  suffices aux : ∀ s : Finset ℕ, Odd (s.prod fun p => (m ^ 2).factorization p + 1) from aux _
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp]
    apply Odd.mul _ ih
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact ⟨m.factorization p, rfl⟩

private theorem drop_two_power (k n : ℕ) (hn : n ≠ 0) :
    ((2 ^ k * n).divisors.filter Odd) = n.divisors.filter Odd := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  by_cases hd : Odd d
  · have hc := (hd.coprime_two_right.pow_right k).dvd_mul_left (n := n)
    simp [hd, hn, hc]
  · simp [hd]

private theorem card_odd_square_divisors (m : ℕ) (hm : 0 < m) :
    Odd (((m ^ 2).divisors.filter Odd).card) := by
  obtain ⟨k, s, hs, heq⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
  have hpos : 0 < s := by obtain ⟨t, ht⟩ := hs; omega
  rw [heq, mul_pow, ← pow_mul, drop_two_power _ _ (by positivity)]
  have allOdd : (s ^ 2).divisors.filter Odd = (s ^ 2).divisors := by
    apply Finset.filter_eq_self.mpr
    intro d hd
    exact (hs.pow).of_dvd_nat (Nat.mem_divisors.mp hd).1
  rw [allOdd]
  exact card_square_divisors s hpos

theorem square_consequences
    (criterion : ∀ n : ℕ, 0 < n → (Odd (a111075 n) ↔
      if 3 ∣ n then Odd (((n / 3).divisors.filter Odd).card)
      else Odd n.divisors.card)) :
    (∀ m : ℕ, 0 < m → ¬ 3 ∣ m → Odd (a111075 (m ^ 2))) ∧
    (∀ m : ℕ, 0 < m → Odd (a111075 (3 * m ^ 2)) ∧ Odd (a111075 (6 * m ^ 2))) := by
  constructor
  · intro m hm h3
    have hn : ¬ 3 ∣ m ^ 2 := fun h => h3 (Nat.prime_three.dvd_of_dvd_pow h)
    rw [criterion _ (by positivity), if_neg hn]
    exact card_square_divisors m hm
  · intro m hm
    have multiple (n : ℕ) (hn : 0 < n) :
        Odd (a111075 (3 * n)) ↔ Odd ((n.divisors.filter Odd).card) := by
      simpa using criterion (3 * n) (by positivity)
    have h := card_odd_square_divisors m hm
    constructor
    · exact (multiple _ (by positivity)).mpr h
    · rw [show 6 * m ^ 2 = 3 * (2 * m ^ 2) by ring, multiple _ (by positivity)]
      simpa using (drop_two_power 1 (m ^ 2) (by positivity)) ▸ h

end A111159Squares

theorem OMA.solution : type_of% @OMA.S_oeis_a111159.main := by
  have criterion := A111159Count.criterion A111159Fib.ratio_odd
  exact ⟨criterion, A111159Squares.square_consequences criterion⟩
