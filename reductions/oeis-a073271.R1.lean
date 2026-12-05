import OMAStatements.S_oeis_a073271

namespace OMA.R_oeis_a073271_R1

open OMA.S_oeis_a073271

def H1 : Prop := ∀ n : ℕ, 9 ≤ n → prime (n + 1) < gap n * gap (n + 1) →
  Even ((gap n * gap (n + 1) - 1) / prime (n + 1))

def H2 : Prop := ∀ n : ℕ, 9 ≤ n →
  (2 * prime (n + 1) < gap n * gap (n + 1) ∨
    2 * prime (n + 2) < gap (n + 1) * gap (n + 2)) →
  let c := fun j : ℕ => (gap j * gap (j + 1) - 1) / prime (j + 1)
  gap n + gap (n + 2) + c n = gap (n + 1) + c (n + 1) → c n = c (n + 1)

theorem quotientFormula (p g h : ℕ) (hp : 0 < p) (hg : 0 < g) (hh : 0 < h) :
    p * (p + g + h) / (p + g) + (g * h - 1) / (p + g) + 1 = p + h := by
  let q := p + g
  let numerator := p * (p + g + h)
  change numerator / q + (g * h - 1) / q + 1 = p + h
  have pos : 0 < q := by dsimp [q]; omega
  have identity : numerator + g * h = q * (p + h) := by dsimp [q, numerator]; ring
  have gpos := Nat.mul_pos hg hh
  have first := Nat.mod_add_div numerator q
  have second := Nat.mod_add_div (g * h - 1) q
  have lim1 := Nat.mod_lt numerator pos
  have lim2 := Nat.mod_lt (g * h - 1) pos
  have lower : q * (numerator / q + (g * h - 1) / q) < q * (p + h) := by
    rw [Nat.mul_add]; omega
  have upper : q * (p + h) < q * (numerator / q + (g * h - 1) / q + 2) := by
    rw [Nat.mul_add q _ 2, Nat.mul_add q (numerator / q), Nat.mul_two]; omega
  have lo := Nat.lt_of_mul_lt_mul_left lower
  have hi := Nat.lt_of_mul_lt_mul_left upper
  omega

private theorem primeStep (n : ℕ) (pos : 1 ≤ n) : prime n < prime (n + 1) := by
  apply Nat.nth_strictMono Nat.infinite_setOfPred_prime
  omega

private theorem primePos (n : ℕ) : 0 < prime n :=
  (Nat.prime_nth_prime (n - 1)).pos

private theorem gapPos (n : ℕ) (pos : 1 ≤ n) : 0 < gap n := Nat.sub_pos_of_lt (primeStep n pos)

private theorem nextPrime (n : ℕ) (pos : 1 ≤ n) : prime n + gap n = prime (n + 1) := by
  unfold gap
  have h := primeStep n pos
  omega

private theorem oddPrime (n : ℕ) (two : 2 ≤ n) : Odd (prime n) := by
  apply (Nat.prime_nth_prime (n - 1)).odd_of_ne_two
  have lower := Nat.add_two_le_nth_prime (n - 1)
  omega

private theorem evenGap (n : ℕ) (two : 2 ≤ n) : Even (gap n) := by
  obtain ⟨u, hu⟩ := oddPrime n two
  obtain ⟨v, hv⟩ := oddPrime (n + 1) (by omega)
  have sum := nextPrime n (by omega)
  exact ⟨v - u, by omega⟩

theorem exactGap (n : ℕ) (pos : 1 ≤ n) :
    a n + (gap n * gap (n + 1) - 1) / prime (n + 1) + 1 = prime n + gap (n + 1) := by
  have form := quotientFormula (prime n) (gap n) (gap (n + 1)) (primePos n)
    (gapPos n pos) (gapPos (n + 1) (by omega))
  simpa only [a, nextPrime n pos, nextPrime (n + 1) (by omega)] using form

private theorem early (n : ℕ) (pos : 1 ≤ n) (small : n ≤ 8) :
    (Odd (a n) ↔ n = 1 ∨ n = 3 ∨ n = 8) ∧
    (a n = a (n + 1) → gap (n + 1) = gap n + gap (n + 2)) := by
  have p1 : prime 1 = 2 := Nat.nth_count (by decide : Nat.Prime 2)
  have p2 : prime 2 = 3 := Nat.nth_count (by decide : Nat.Prime 3)
  have p3 : prime 3 = 5 := Nat.nth_count (by decide : Nat.Prime 5)
  have p4 : prime 4 = 7 := Nat.nth_count (by decide : Nat.Prime 7)
  have p5 : prime 5 = 11 := Nat.nth_count (by decide : Nat.Prime 11)
  have p6 : prime 6 = 13 := Nat.nth_count (by decide : Nat.Prime 13)
  have p7 : prime 7 = 17 := Nat.nth_count (by decide : Nat.Prime 17)
  have p8 : prime 8 = 19 := Nat.nth_count (by decide : Nat.Prime 19)
  have p9 : prime 9 = 23 := Nat.nth_count (by decide : Nat.Prime 23)
  have p10 : prime 10 = 29 := Nat.nth_count (by decide : Nat.Prime 29)
  have p11 : prime 11 = 31 := Nat.nth_count (by decide : Nat.Prime 31)
  interval_cases n <;> norm_num [a, gap, Nat.odd_iff, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a073271.main := by
  intro parity rarePair
  let corr := fun j : ℕ => (gap j * gap (j + 1) - 1) / prime (j + 1)
  constructor
  · intro n pos
    by_cases small : n ≤ 8
    · exact (early n pos small).1
    have even : Even (corr n) := by
      by_cases detector : prime (n + 1) < gap n * gap (n + 1)
      · exact parity n (by omega) detector
      · have hq := primePos (n + 1)
        have zero : corr n = 0 := Nat.div_eq_of_lt (by omega)
        rw [zero]; exact ⟨0, rfl⟩
    have form : a n + corr n + 1 = prime n + gap (n + 1) := exactGap n pos
    obtain ⟨p, hp⟩ := oddPrime n (by omega)
    obtain ⟨h, hh⟩ := evenGap (n + 1) (by omega)
    obtain ⟨c, hc⟩ := even
    constructor
    · rintro ⟨k, hk⟩; omega
    · omega
  · intro n pos same
    by_cases small : n ≤ 8
    · exact (early n pos small).2 same
    have first : a n + corr n + 1 = prime n + gap (n + 1) := exactGap n pos
    have second : a (n + 1) + corr (n + 1) + 1 = prime (n + 1) + gap (n + 2) :=
      exactGap (n + 1) (by omega)
    have step := nextPrime n pos
    have relation : gap n + gap (n + 2) + corr n = gap (n + 1) + corr (n + 1) := by omega
    have eqCorr : corr n = corr (n + 1) := by
      by_cases outlier : 2 * prime (n + 1) < gap n * gap (n + 1) ∨
        2 * prime (n + 2) < gap (n + 1) * gap (n + 2)
      · exact rarePair n (by omega) outlier relation
      · have qpos := primePos (n + 1)
        have rpos := primePos (n + 2)
        have low : corr n < 2 := (Nat.div_lt_iff_lt_mul qpos).mpr (by omega)
        have high : corr (n + 1) < 2 := by
          change (gap (n + 1) * gap (n + 2) - 1) / prime (n + 2) < 2
          exact (Nat.div_lt_iff_lt_mul rpos).mpr (by omega)
        obtain ⟨g, hg⟩ := evenGap n (by omega)
        obtain ⟨h, hh⟩ := evenGap (n + 1) (by omega)
        obtain ⟨k, hk⟩ := evenGap (n + 2) (by omega)
        omega
    omega

end OMA.R_oeis_a073271_R1
