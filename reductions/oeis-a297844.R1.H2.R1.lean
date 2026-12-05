import OMAReductions.R_oeis_a297844_R1

-- Credit: @e-zl

/-!
# Fifth-power divisor sums on odd inputs

The divisor pairing for an odd exponent gives
`a(q^(2h+1)) = 2 (q^(h+1))^5 (1 + q^5 + ... + q^(5h))`.
The same geometric sum occurs for a prime times a smaller prime power.
A fifth power here gives a second positive solution to a binomial Thue equation
whose coefficients are consecutive. The first hypothesis is a special case of
M. A. Bennett, J. reine angew. Math. 535 (2001), Theorem 1.1,
https://doi.org/10.1515/crll.2001.044. Its proof is a separate formalization task.
-/
namespace OMA.R_oeis_a297844_R1_H2_R1

open OMA.S_oeis_a297844
open Finset

/-- The remaining consecutive-coefficient equations. Bennett's uniqueness theorem
excludes a second positive solution besides (1,1). -/
def H1 : Prop := ∀ q h y : ℕ, 1 < q → 0 < h → 0 < y → h % 4 ≠ 1 →
  5*(q^5-1) < q^h → q^5*(q^h)^5 ≠ (q^5-1)*y^5+1

/-- Remaining odd inputs after removing squares, prime powers, and a prime times
a strictly smaller positive power of a prime. -/
def H2 : Prop := ∀ p m : ℕ, 1 < m → ¬ m.Prime → Odd m →
  (∀ s : ℕ, m ≠ s ^ 2) →
  (∀ q e : ℕ, q.Prime → m ≠ q ^ e) →
  (∀ q r e : ℕ, q.Prime → r.Prime → 0 < e → r ^ e < q → m ≠ q * r ^ e) →
  a m = 2 * p ^ 5 → p.Prime

lemma odd_square_sum {s : ℕ} (ho : Odd (s^2)) : Odd (a (s^2)) := by
  have hn : s^2 ≠ 0 := by intro hz; rw [hz] at ho; simp at ho
  rw [a, Finset.odd_sum_iff_odd_card_odd, Finset.filter_eq_self.mpr, Nat.card_divisors hn]
  · apply Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one
    intro q _
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact ⟨_, rfl⟩
  · intro d hd
    have dv := (Nat.mem_divisors.mp hd).1
    rcases le_total d (s^2 / d) with h | h
    · rw [max_eq_right h]
      exact (ho.of_dvd_nat (Nat.div_dvd_of_dvd dv)).pow
    · rw [max_eq_left h]
      exact (ho.of_dvd_nat dv).pow

/-- A fifth power cannot exceed another positive fifth power by just one. -/
lemma fifth_gap {x y : ℕ} (hx : 0 < x) : x^5 + 1 ≠ y^5 := by
  intro eq
  have hxy : x < y := by
    by_contra! h
    have := Nat.pow_le_pow_left h 5
    omega
  have hnext := Nat.pow_le_pow_left (show x+1 ≤ y by omega) 5
  rw [show (x+1)^5 = x^5 + 5*x + (5*x^4+10*x^3+10*x^2) + 1 by ring] at hnext
  omega

/-- A repunit with twice an odd number of terms has a coprime factor one
greater than a positive fifth power. This obstruction needs no Thue theorem. -/
lemma twice_odd_length {q t y : ℕ} (hq : 1 < q) (ht : Odd t) :
    (∑ j ∈ range (t+t), (q^5)^j) ≠ y^5 := by
  intro eq
  let b := q^5
  let s := ∑ j ∈ range t, b^j
  have hb : 1 < b := one_lt_pow₀ hq (by decide)
  have htpos : 0 < t := by obtain ⟨k,h⟩ := ht; omega
  have fac : (b^t+1) * s = y^5 := by
    rw [sum_range_add] at eq
    simp_rw [pow_add] at eq
    rw [← Finset.mul_sum] at eq
    change s + b^t*s = _ at eq
    nlinarith
  let g := Nat.gcd (b^t+1) s
  have da : g ∣ b^t+1 := Nat.gcd_dvd_left _ _
  have ds : g ∣ s := Nat.gcd_dvd_right _ _
  have prod : s*(b-1) = b^t-1 := geom_sum_mul_of_one_le hb.le _
  have db : g ∣ b^t-1 := prod ▸ ds.mul_right (b-1)
  have diff := Nat.dvd_sub da db
  have bpos : 0 < b^t := pow_pos (by omega) _
  rw [show b^t+1-(b^t-1) = 2 by omega] at diff
  have cop : g = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp diff with h | h
    · exact h
    · exfalso
      by_cases hodd : Odd b
      · have oddsum : Odd s := by
          dsimp [s]
          rw [Finset.odd_sum_iff_odd_card_odd, Finset.filter_eq_self.mpr (fun j _ => hodd.pow),
            Finset.card_range]
          exact ht
        exact oddsum.not_two_dvd_nat (h ▸ ds)
      · have eb := Nat.not_odd_iff_even.mp hodd
        have ebpow : Even (b^t) := eb.pow_of_ne_zero htpos.ne'
        have eplus : Odd (b^t+1) := by obtain ⟨k,hk⟩ := ebpow; exact ⟨k, by omega⟩
        exact eplus.not_two_dvd_nat (h ▸ da)
  obtain ⟨z,hz⟩ := exists_eq_pow_of_mul_eq_pow (show IsUnit (gcd (b^t+1) s) by
    change IsUnit g; rw [cop]; exact isUnit_one) fac
  change (q^5)^t + 1 = z^5 at hz
  rw [← pow_mul, Nat.mul_comm 5 t, pow_mul] at hz
  exact fifth_gap (pow_pos (by omega) _) hz

/-- A direct binomial bound for the small-solution range of Bennett's equation. -/
lemma small_thue {c x y : ℕ} (hx : 1 < x) (hsmall : x ≤ 5*c) :
    (c+1)*x^5 ≠ c*y^5+1 := by
  intro eq
  have hx5 : 1 < x^5 := one_lt_pow₀ hx (by decide)
  have lt : x < y := by
    by_contra! le
    have hle := Nat.mul_le_mul_left c (Nat.pow_le_pow_left le 5)
    nlinarith
  have lower := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (show x+1 ≤ y by omega) 5)
  have upper := Nat.mul_le_mul_right (x^4) hsmall
  have lower' : x^5 + 5*x^4 ≤ (x+1)^5 := by
    rw [show (x+1)^5 = x^5 + 5*x^4 + (10*x^3+10*x^2+5*x+1) by ring]
    omega
  have lower'' := Nat.mul_le_mul_left c lower'
  rw [Nat.mul_add] at lower''
  rw [show x*x^4 = x^5 by ring, show 5*c*x^4 = c*(5*x^4) by ring] at upper
  rw [Nat.add_mul, Nat.one_mul] at eq
  omega

/-- All these conditions on a fifth-power repunit are unconditional. -/
lemma geometric_obstruction {q h y : ℕ} (hq : 1 < q) (hh : 0 < h)
    (hs : (∑ j ∈ range (h+1), (q ^ 5) ^ j) = y ^ 5) :
    0 < y ∧ h % 4 ≠ 1 ∧ 5*(q^5-1) < q^h ∧ q^5*(q^h)^5 = (q^5-1)*y^5+1 := by
  have hq5 : 1 < q ^ 5 := one_lt_pow₀ hq (by decide)
  let c := q^5 - 1
  have hc : c + 1 = q^5 := by dsimp [c]; omega
  have hpos : 0 < c := by omega
  have key := geom_sum_mul_add c (h+1)
  rw [hc, hs, pow_succ (q^5) h, ← pow_mul q 5 h, Nat.mul_comm 5 h, pow_mul] at key
  have hy : 0 < y := by
    by_contra! hy
    have hz : y = 0 := by omega
    subst y
    simp at key
    have hp : 0 < (q^h)^5 := pow_pos (pow_pos (by omega) _) _
    nlinarith
  have thue : (c+1)*(q^h)^5 = c*y^5+1 := by rw [hc]; nlinarith
  have hx : 1 < q^h := one_lt_pow₀ hq hh.ne'
  refine ⟨hy, ?_, lt_of_not_ge (fun e => small_thue hx e thue), by simpa only [hc] using thue⟩
  intro rem
  let t := 2*(h/4)+1
  have len : h+1 = t+t := by dsimp [t]; omega
  exact twice_odd_length hq (show Odd t from ⟨_, rfl⟩) (by rwa [← len])

lemma no_geometric_fifth (hb : H1) {q h y : ℕ} (hq : 1 < q) (hh : 0 < h) :
    (∑ j ∈ range (h+1), (q ^ 5) ^ j) ≠ y ^ 5 := by
  intro hs
  obtain ⟨hy, rem, bound, eq⟩ := geometric_obstruction hq hh hs
  exact hb q h y hq hh hy rem bound eq

lemma cancel_fifth {s p v : ℕ} (hs : 0 < s) (h : s^5 * v = p^5) :
    ∃ y : ℕ, v = y^5 := by
  have hd : s^5 ∣ p^5 := ⟨v, h.symm⟩
  obtain ⟨y,rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : (5:ℕ) ≠ 0)).mp hd
  rw [mul_pow] at h
  exact ⟨y, Nat.eq_of_mul_eq_mul_left (pow_pos hs _) h⟩

lemma paired_powers (q h : ℕ) (hp : q.Prime) :
    a (q^(2*h+1)) =
      2 * ((q^(h+1))^5 * ∑ i ∈ range (h+1), (q^5)^i) := by
  let term := fun i : ℕ => (max (q^i) (q^(2*h+1) / q^i)) ^ 5
  have small : ∀ i ∈ range (h+1), term i = (q^(h+1))^5 * (q^5)^(h-i) := by
    intro i hi
    have hi' := mem_range.mp hi
    dsimp [term]
    rw [Nat.pow_div (by omega) hp.pos, max_eq_right (Nat.pow_le_pow_right hp.pos (by omega)),
      show 2*h+1-i = (h+1)+(h-i) by omega, pow_add, mul_pow, ← pow_mul q (h-i) 5, Nat.mul_comm (h-i) 5, pow_mul]
  have large : ∀ i ∈ range (h+1), term (h+1+i) = (q^(h+1))^5 * (q^5)^i := by
    intro i hi
    have hi' := mem_range.mp hi
    dsimp [term]
    rw [Nat.pow_div (by omega) hp.pos, max_eq_left (Nat.pow_le_pow_right hp.pos (by omega)),
      pow_add q (h+1) i, mul_pow, ← pow_mul q i 5, Nat.mul_comm i 5, pow_mul]
  unfold a
  rw [Nat.sum_divisors_prime_pow hp]
  change (∑ i ∈ range (2*h+1+1), term i) = _
  rw [show 2*h+1+1 = (h+1)+(h+1) by omega, sum_range_add,
    sum_congr rfl small, sum_congr rfl large, ← Finset.mul_sum, ← Finset.mul_sum]
  have reflect := Finset.sum_range_reflect (fun i : ℕ => (q^5)^i) (h+1)
  simp only [Nat.add_sub_cancel] at reflect
  rw [reflect, two_mul]

/- The next three divisor-pairing lemmas are from the sibling reduction in
https://github.com/lefttosolve2/open-math-agents/pull/133921 (Apache-2.0). -/
theorem split_divisors (prime cofactor : ℕ) (primality : prime.Prime) (positive : 0 < cofactor) :
    (prime * cofactor).divisors = cofactor.divisors ∪ cofactor.divisors.image (prime * ·) := by
  ext divisor
  rw [mem_union, mem_image]
  have nonzero := (Nat.mul_pos primality.pos positive).ne'
  constructor
  · intro present
    have divides := (Nat.mem_divisors.mp present).1
    by_cases multiple : prime ∣ divisor
    · obtain ⟨smaller, rfl⟩ := multiple
      exact Or.inr ⟨smaller, Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left primality.pos divides,
        positive.ne'⟩, rfl⟩
    · have coprime := (primality.coprime_iff_not_dvd.mpr multiple).symm
      exact Or.inl (Nat.mem_divisors.mpr ⟨coprime.dvd_of_dvd_mul_left divides, positive.ne'⟩)
  · rintro (present | ⟨smaller, present, rfl⟩)
    · exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp present).1.trans (Nat.dvd_mul_left _ _), nonzero⟩
    · exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left prime (Nat.mem_divisors.mp present).1, nonzero⟩

theorem split_disjoint (prime cofactor : ℕ) (positive : 0 < cofactor) (larger : cofactor < prime) :
    Disjoint cofactor.divisors (cofactor.divisors.image (prime * ·)) := by
  rw [Finset.disjoint_left]
  intro divisor present image
  obtain ⟨small, member, rfl⟩ := mem_image.mp image
  have upper := Nat.le_of_dvd positive (Nat.mem_divisors.mp present).1
  have smallPositive := Nat.pos_of_mem_divisors member
  have lower := Nat.le_of_dvd (Nat.mul_pos (by omega : 0 < prime) smallPositive) (Nat.dvd_mul_right prime small)
  omega

theorem separated_formula (prime cofactor : ℕ) (primality : prime.Prime)
    (positive : 0 < cofactor) (larger : cofactor < prime) :
    a (prime * cofactor) = 2 * (prime ^ 5 * ∑ divisor ∈ cofactor.divisors, divisor ^ 5) := by
  have injective : Function.Injective (prime * ·) := fun _ _ => Nat.eq_of_mul_eq_mul_left primality.pos
  rw [a, split_divisors prime cofactor primality positive, sum_union (split_disjoint prime cofactor positive larger),
    sum_image (fun _ _ _ _ eq => injective eq)]
  have smallSum : (∑ divisor ∈ cofactor.divisors, max divisor (prime * cofactor / divisor) ^ 5) =
      prime ^ 5 * ∑ divisor ∈ cofactor.divisors, divisor ^ 5 := by
    calc
      _ = ∑ divisor ∈ cofactor.divisors, prime ^ 5 * (cofactor / divisor) ^ 5 := by
        apply sum_congr rfl
        intro divisor mem
        have div := (Nat.mem_divisors.mp mem).1
        have small := Nat.le_of_dvd positive div
        have nonzero := Nat.pos_of_mem_divisors mem
        have quotientPositive := Nat.div_pos small nonzero
        have lower := Nat.le_of_dvd (Nat.mul_pos primality.pos quotientPositive) (Nat.dvd_mul_right prime (cofactor / divisor))
        rw [Nat.mul_div_assoc prime div, max_eq_right (by omega), mul_pow]
      _ = _ := by rw [← Finset.mul_sum, Nat.sum_div_divisors cofactor (fun divisor => divisor ^ 5)]
  have largeSum : (∑ divisor ∈ cofactor.divisors, max (prime * divisor) (prime * cofactor / (prime * divisor)) ^ 5) =
      prime ^ 5 * ∑ divisor ∈ cofactor.divisors, divisor ^ 5 := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro divisor mem
    have bound := Nat.div_le_self cofactor divisor
    have lower := Nat.le_of_dvd (Nat.mul_pos primality.pos (Nat.pos_of_mem_divisors mem)) (Nat.dvd_mul_right prime divisor)
    rw [Nat.mul_div_mul_left _ _ primality.pos, max_eq_left (by omega), mul_pow]
  rw [smallSum, largeSum, two_mul]

lemma mixed_impossible (hb : H1) {q r e p : ℕ} (hq : q.Prime) (hr : r.Prime)
    (he : 0 < e) (hlt : r^e < q) : a (q * r^e) ≠ 2 * p^5 := by
  intro eq
  rw [separated_formula q (r^e) hq (pow_pos hr.pos _) hlt, Nat.sum_divisors_prime_pow hr] at eq
  obtain ⟨y,hy⟩ := cancel_fifth hq.pos (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) eq)
  apply no_geometric_fifth hb hr.one_lt he (y := y)
  convert hy using 1
  apply sum_congr rfl
  intro i _
  rw [← pow_mul, ← pow_mul, Nat.mul_comm]

theorem main : H1 → H2 → OMA.R_oeis_a297844_R1.H2 := by
  intro hb rest p m hm composite odd eq
  have nonsquare : ∀ s : ℕ, m ≠ s^2 := by
    rintro s rfl
    have h := odd_square_sum odd
    rw [eq] at h
    exact h.not_two_dvd_nat (dvd_mul_right _ _)
  apply rest p m hm composite odd nonsquare _ _ eq
  · rintro q e prime rfl
    rcases Nat.even_or_odd e with ⟨h,he⟩ | ⟨h,he⟩
    · apply nonsquare (q^h)
      rw [he, ← pow_mul]
      congr 1
      omega
    · rw [he] at eq composite
      have hpos : 0 < h := by
        by_contra! hz
        have hz' : h = 0 := by omega
        exact composite (by simpa [hz'] using prime)
      rw [paired_powers q h prime] at eq
      obtain ⟨y,hy⟩ := cancel_fifth (pow_pos prime.pos _) (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) eq)
      exact no_geometric_fifth hb prime.one_lt hpos hy
  · rintro q r e hq hr he hlt rfl
    exact mixed_impossible hb hq hr he hlt eq

end OMA.R_oeis_a297844_R1_H2_R1
