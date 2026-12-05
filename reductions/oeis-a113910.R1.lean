import OMAStatements.S_oeis_a113910

-- Reduction oeis-a113910.R1 of A113910: Integers of the form (Lucas(i+1) - 2*A006206(i+2))/(A006206(i+2) - A006206(i)), i > 2; Lucas = A000204.
-- Credit: @classicluna
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
At a lesser twin prime p, both A006206(p) and A006206(p+2) reduce to (Lucas - 1)/n, and
Lucas(p) + Lucas(p+1) = Lucas(p+2) makes the ratio exactly p (proved below). The good
indices up to 8 are 3, 4, 5, 8 with values 3, 7, 5, 9 (checked below), so the conjecture
a(n+4) = A001359(n+2) says that the good indices from 9 on are exactly the lesser twin
primes. Two inputs remain.

H1 is the twin prime conjecture. The target needs it: if there were only finitely many
twin primes, Nat.nth would return 0 on the right, while the left side would be
ratio 0 = -1.

H2 is elementary. Writing n * A006206(n) = Lucas(n) + S(n), where S(n) sums over the
proper divisors, the ratio is i - i(i+2)(S(i+2) - S(i))/E with E of size about
i * Lucas(i+1). Since S(n) has size about Lucas of the largest proper divisor, the ratio
is not an integer unless S(i) = S(i+2), and that happens only at twin primes.
-/

namespace OMA.R_oeis_a113910_R1

open OMA.S_oeis_a113910

/-- There are infinitely many twin primes. -/
def H1 : Prop := {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite

/-- From 9 on, an index where the ratio is a well-defined integer is a lesser twin prime. -/
def H2 : Prop := ∀ i : ℕ, 9 ≤ i → Good i → i.Prime ∧ (i + 2).Prime

lemma lucas_add_two (n : ℕ) : lucas (n + 2) = lucas n + lucas (n + 1) := by
  simp [lucas]

lemma lucas_le_succ (k : ℕ) : lucas (k + 1) ≤ lucas (k + 2) := by
  rw [lucas_add_two]; omega

lemma neck_eq (n : ℕ) : neck n =
    ((∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : ℤ) * (lucas d : ℤ) : ℤ) : ℚ) / n := by
  unfold neck
  push_cast
  ring

lemma neck_prime {p : ℕ} (hp : p.Prime) : neck p = ((lucas p : ℚ) - 1) / p := by
  unfold neck
  rw [Nat.Prime.divisors hp, Finset.sum_pair (Ne.symm hp.one_lt.ne')]
  rw [Nat.div_one, Nat.div_self hp.pos, ArithmeticFunction.moebius_apply_prime hp]
  simp [lucas]
  ring

/-- At a lesser twin prime the ratio is a well-defined integer, namely the prime itself. -/
lemma twin_ratio {p : ℕ} (hp : p.Prime) (hp2 : (p + 2).Prime) : Good p ∧ ratio p = p := by
  have h3 : 3 ≤ p := by
    rcases hp.two_le.eq_or_lt with h | h
    · subst h; norm_num at hp2
    · omega
  have hL : (lucas (p + 2) : ℚ) = lucas p + lucas (p + 1) := by
    rw [lucas_add_two]; push_cast; ring
  have hmono : (lucas p : ℚ) ≤ lucas (p + 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    exact_mod_cast lucas_le_succ k
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hp3 : (3 : ℚ) ≤ p := by exact_mod_cast h3
  have hl0 : (0 : ℚ) ≤ lucas p := by positivity
  have hD : neck (p + 2) - neck p ≠ 0 := by
    rw [neck_prime hp, neck_prime hp2]
    push_cast
    rw [div_sub_div _ _ (by positivity) hpq.ne']
    apply div_ne_zero _ (by positivity)
    rw [hL]
    nlinarith
  have hr : ratio p = p := by
    unfold ratio
    rw [div_eq_iff hD, neck_prime hp, neck_prime hp2]
    push_cast
    field_simp
    rw [hL]
    ring
  exact ⟨⟨by omega, hD, p, by rw [hr]; norm_cast⟩, hr⟩

lemma neck_four : neck 4 = 1 := by
  rw [neck_eq, show (∑ d ∈ (4 : ℕ).divisors,
    (ArithmeticFunction.moebius (4 / d) : ℤ) * (lucas d : ℤ)) = 4 by decide +kernel]
  norm_num

lemma neck_six : neck 6 = 2 := by
  rw [neck_eq, show (∑ d ∈ (6 : ℕ).divisors,
    (ArithmeticFunction.moebius (6 / d) : ℤ) * (lucas d : ℤ)) = 12 by decide +kernel]
  norm_num

lemma neck_seven : neck 7 = 4 := by
  rw [neck_eq, show (∑ d ∈ (7 : ℕ).divisors,
    (ArithmeticFunction.moebius (7 / d) : ℤ) * (lucas d : ℤ)) = 28 by decide +kernel]
  norm_num

lemma neck_eight : neck 8 = 5 := by
  rw [neck_eq, show (∑ d ∈ (8 : ℕ).divisors,
    (ArithmeticFunction.moebius (8 / d) : ℤ) * (lucas d : ℤ)) = 40 by decide +kernel]
  norm_num

lemma neck_nine : neck 9 = 8 := by
  rw [neck_eq, show (∑ d ∈ (9 : ℕ).divisors,
    (ArithmeticFunction.moebius (9 / d) : ℤ) * (lucas d : ℤ)) = 72 by decide +kernel]
  norm_num

lemma neck_ten : neck 10 = 11 := by
  rw [neck_eq, show (∑ d ∈ (10 : ℕ).divisors,
    (ArithmeticFunction.moebius (10 / d) : ℤ) * (lucas d : ℤ)) = 110 by decide +kernel]
  norm_num

lemma ratio_four : ratio 4 = 7 := by
  unfold ratio
  rw [neck_four, neck_six, show lucas 5 = 11 by decide]
  norm_num

lemma ratio_six : ratio 6 = 19 / 3 := by
  unfold ratio
  rw [neck_six, neck_eight, show lucas 7 = 29 by decide]
  norm_num

lemma ratio_seven : ratio 7 = 31 / 4 := by
  unfold ratio
  rw [neck_seven, neck_nine, show lucas 8 = 47 by decide]
  norm_num

lemma ratio_eight : ratio 8 = 9 := by
  unfold ratio
  rw [neck_eight, neck_ten, show lucas 9 = 76 by decide]
  norm_num

lemma good_four : Good 4 :=
  ⟨by norm_num, by rw [neck_six, neck_four]; norm_num, 7, by rw [ratio_four]; norm_num⟩

lemma good_eight : Good 8 :=
  ⟨by norm_num, by rw [neck_ten, neck_eight]; norm_num, 9, by rw [ratio_eight]; norm_num⟩

lemma not_good_six : ¬ Good 6 := by
  rintro ⟨-, -, z, hz⟩
  rw [ratio_six] at hz
  have : (19 : ℚ) = 3 * z := by rw [← hz]; ring
  have : (19 : ℤ) = 3 * z := by exact_mod_cast this
  omega

lemma not_good_seven : ¬ Good 7 := by
  rintro ⟨-, -, z, hz⟩
  rw [ratio_seven] at hz
  have : (31 : ℚ) = 4 * z := by rw [← hz]; ring
  have : (31 : ℤ) = 4 * z := by exact_mod_cast this
  omega

lemma good_iff (h2 : H2) (i : ℕ) :
    Good i ↔ i = 4 ∨ i = 8 ∨ (i.Prime ∧ (i + 2).Prime) := by
  constructor
  · intro hg
    by_cases hi : 9 ≤ i
    · exact Or.inr (Or.inr (h2 i hi hg))
    · have h2i : 2 < i := hg.1
      interval_cases i
      · exact Or.inr (Or.inr (by norm_num))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (by norm_num))
      · exact absurd hg not_good_six
      · exact absurd hg not_good_seven
      · exact Or.inr (Or.inl rfl)
  · rintro (rfl | rfl | ⟨hp, hp2⟩)
    · exact good_four
    · exact good_eight
    · exact (twin_ratio hp hp2).1

lemma count_shift (x : ℕ) (hx : 9 ≤ x) :
    Nat.count (fun i => i = 4 ∨ i = 8 ∨ (i.Prime ∧ (i + 2).Prime)) x =
      Nat.count (fun p => p.Prime ∧ (p + 2).Prime) x + 2 := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  have hset : (Finset.range x).filter (fun i => i = 4 ∨ i = 8 ∨ (i.Prime ∧ (i + 2).Prime)) =
      insert 4 (insert 8 ((Finset.range x).filter (fun p => p.Prime ∧ (p + 2).Prime))) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    constructor
    · rintro ⟨hj, h | h | h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨hj, h⟩)
    · rintro (h | h | ⟨hj, h⟩)
      · exact ⟨by omega, Or.inl h⟩
      · exact ⟨by omega, Or.inr (Or.inl h)⟩
      · exact ⟨hj, Or.inr (Or.inr h)⟩
  rw [hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem]
  · simp only [Finset.mem_filter]; norm_num
  · simp only [Finset.mem_insert, Finset.mem_filter]; norm_num

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a113910.main := by
  intro h1 h2 n hn
  have hG : Good = fun i => i = 4 ∨ i = 8 ∨ (i.Prime ∧ (i + 2).Prime) :=
    funext fun i => propext (good_iff h2 i)
  set x := Nat.nth (fun p => p.Prime ∧ (p + 2).Prime) (n + 1) with hxdef
  have hxT : x.Prime ∧ (x + 2).Prime := Nat.nth_mem_of_infinite h1 (n + 1)
  have hcT : Nat.count (fun p => p.Prime ∧ (p + 2).Prime) x = n + 1 :=
    Nat.count_nth_of_infinite h1 (n + 1)
  have hx9 : 9 ≤ x := by
    by_contra hlt
    have hx : x = 3 ∨ x = 5 := by
      interval_cases x <;> first | (left; rfl) | (right; rfl) | (exfalso; norm_num at hxT)
    rcases hx with hx | hx
    · rw [hx] at hcT
      have : Nat.count (fun p => p.Prime ∧ (p + 2).Prime) 3 = 0 := by decide
      omega
    · rw [hx] at hcT
      have : Nat.count (fun p => p.Prime ∧ (p + 2).Prime) 5 = 1 := by decide
      omega
  have hcG : Nat.count (fun i => i = 4 ∨ i = 8 ∨ (i.Prime ∧ (i + 2).Prime)) x = n + 3 := by
    rw [count_shift x hx9, hcT]
  have hnth : Nat.nth (fun i => i = 4 ∨ i = 8 ∨ (i.Prime ∧ (i + 2).Prime)) (n + 3) = x := by
    rw [← hcG]
    exact Nat.nth_count (Or.inr (Or.inr hxT))
  unfold a
  rw [show n + 4 - 1 = n + 3 by omega, hG, hnth]
  exact (twin_ratio hxT.1 hxT.2).2

end OMA.R_oeis_a113910_R1
