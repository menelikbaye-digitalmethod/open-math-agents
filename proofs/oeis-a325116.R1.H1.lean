import OMAReductions.R_oeis_a325116_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.IntervalCases

section OMAPrattHelper

private def powMod (a b m : ℕ) : ℕ :=
  if h0 : b = 0 then 1 % m
  else
    let h := powMod a (b / 2) m
    let sq := (h * h) % m
    if b % 2 = 0 then sq else (sq * (a % m)) % m
termination_by b
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)

private lemma powMod_eq (a b m : ℕ) : powMod a b m = a ^ b % m := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    unfold powMod
    split_ifs with h0 hpar
    · subst h0; simp
    · have ih' := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide))
      rw [ih']
      have hb : b = b / 2 + b / 2 := by omega
      conv_rhs => rw [hb, pow_add, Nat.mul_mod]
    · have ih' := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide))
      rw [ih']
      have hb : b = b / 2 + b / 2 + 1 := by omega
      conv_rhs => rw [hb, pow_add, pow_add, pow_one,
        Nat.mul_mod ((a ^ (b / 2)) * (a ^ (b / 2))) a m,
        Nat.mul_mod (a ^ (b / 2)) (a ^ (b / 2)) m]

private lemma powMod_zmod_eq_one {p g e : ℕ} (h : powMod g e p = 1 % p) :
    (g : ZMod p) ^ e = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', ← powMod_eq, h]

private lemma powMod_zmod_ne_one {p g e : ℕ} (h : powMod g e p ≠ 1 % p) :
    (g : ZMod p) ^ e ≠ 1 := by
  intro hg
  apply h
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', ← powMod_eq] at hg
  exact hg

private lemma mem_prime_pow_list_of_dvd_prod {q : ℕ} (hq : q.Prime) :
    ∀ {fs : List (ℕ × ℕ)}, (∀ x ∈ fs, x.1.Prime) → q ∣ (fs.map fun x => x.1 ^ x.2).prod →
      ∃ x ∈ fs, q = x.1
  | [], _, hd => absurd hd hq.not_dvd_one
  | (r, e) :: tl, hfs, hd => by
    simp only [List.map_cons, List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h1 | h2
    · exact ⟨(r, e), List.mem_cons_self,
        (Nat.prime_dvd_prime_iff_eq hq (hfs _ List.mem_cons_self)).mp (hq.dvd_of_dvd_pow h1)⟩
    · obtain ⟨x, hx1, hx2⟩ :=
        mem_prime_pow_list_of_dvd_prod hq (fun t ht => hfs t (List.mem_cons_of_mem _ ht)) h2
      exact ⟨x, List.mem_cons_of_mem _ hx1, hx2⟩

private lemma lucas_from_pow_factors (p g : ℕ) (fs : List (ℕ × ℕ))
    (hprod : (fs.map fun x => x.1 ^ x.2).prod = p - 1)
    (hprime : ∀ x ∈ fs, x.1.Prime)
    (hfull : powMod g (p - 1) p = 1 % p)
    (htest : ∀ x ∈ fs, powMod g ((p - 1) / x.1) p ≠ 1 % p) : p.Prime := by
  apply lucas_primality p (g : ZMod p) (powMod_zmod_eq_one hfull)
  intro q hq hd
  rw [← hprod] at hd
  obtain ⟨x, hx1, hx2⟩ := mem_prime_pow_list_of_dvd_prod hq hprime hd
  subst hx2
  exact powMod_zmod_ne_one (htest x hx1)

private lemma card_divisors_mul_prime_pow {p e m : ℕ} (hp : p.Prime)
    (hcop : (p ^ e).Coprime m) :
    (p ^ e * m).divisors.card = (e + 1) * m.divisors.card := by
  rw [Nat.Coprime.card_divisors_mul hcop, ← ArithmeticFunction.sigma_zero_apply (p ^ e),
    ArithmeticFunction.sigma_zero_apply_prime_pow hp]

private lemma card_divisors_prime_pow {p e : ℕ} (hp : p.Prime) :
    (p ^ e).divisors.card = e + 1 := by
  rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hp]

end OMAPrattHelper

private theorem prime_15121 : Nat.Prime 15121 := by
  apply lucas_from_pow_factors 15121 11 [(2, 4), (3, 3), (5, 1), (7, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_228797 : Nat.Prime 228797 := by
  apply lucas_from_pow_factors 228797 2 [(2, 2), (47, 1), (1217, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide +kernel

private theorem prime_7180903 : Nat.Prime 7180903 := by
  apply lucas_from_pow_factors 7180903 3 [(2, 1), (3, 2), (17, 1), (31, 1), (757, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_157007 : Nat.Prime 157007 := by
  apply lucas_from_pow_factors 157007 10 [(2, 1), (29, 1), (2707, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide +kernel

private theorem prime_7536337 : Nat.Prime 7536337 := by
  apply lucas_from_pow_factors 7536337 10 [(2, 4), (3, 1), (157007, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_157007
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide +kernel

private theorem prime_180872089 : Nat.Prime 180872089 := by
  apply lucas_from_pow_factors 180872089 11 [(2, 3), (3, 1), (7536337, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_7536337
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide +kernel

private theorem prime_12205009 : Nat.Prime 12205009 := by
  apply lucas_from_pow_factors 12205009 7 [(2, 4), (3, 2), (131, 1), (647, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1366961009 : Nat.Prime 1366961009 := by
  apply lucas_from_pow_factors 1366961009 3 [(2, 4), (7, 1), (12205009, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_12205009
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide +kernel

private theorem prime_1581379 : Nat.Prime 1581379 := by
  apply lucas_from_pow_factors 1581379 3 [(2, 1), (3, 1), (449, 1), (587, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_2558671223 : Nat.Prime 2558671223 := by
  apply lucas_from_pow_factors 2558671223 5 [(2, 1), (809, 1), (1581379, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_1581379
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide +kernel

private theorem prime_66525451799 : Nat.Prime 66525451799 := by
  apply lucas_from_pow_factors 66525451799 7 [(2, 1), (13, 1), (2558671223, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_2558671223
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide +kernel

private theorem prime_11549 : Nat.Prime 11549 := by
  apply lucas_from_pow_factors 11549 2 [(2, 2), (2887, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · norm_num
    · norm_num
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide +kernel

private theorem prime_23099 : Nat.Prime 23099 := by
  apply lucas_from_pow_factors 23099 2 [(2, 1), (11549, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · norm_num
    · exact prime_11549
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide +kernel

private theorem prime_39623 : Nat.Prime 39623 := by
  apply lucas_from_pow_factors 39623 5 [(2, 1), (11, 1), (1801, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide +kernel

private theorem prime_4358531 : Nat.Prime 4358531 := by
  apply lucas_from_pow_factors 4358531 7 [(2, 1), (5, 1), (11, 1), (39623, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_39623
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_349553000679569 : Nat.Prime 349553000679569 := by
  apply lucas_from_pow_factors 349553000679569 3 [(2, 4), (7, 1), (31, 1), (23099, 1), (4358531, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_23099
    · exact prime_4358531
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_21313 : Nat.Prime 21313 := by
  apply lucas_from_pow_factors 21313 5 [(2, 6), (3, 2), (37, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide +kernel

private theorem prime_36947 : Nat.Prime 36947 := by
  apply lucas_from_pow_factors 36947 2 [(2, 1), (7, 2), (13, 1), (29, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1995139 : Nat.Prime 1995139 := by
  apply lucas_from_pow_factors 1995139 2 [(2, 1), (3, 3), (36947, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_36947
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide +kernel

private theorem prime_167793380562623 : Nat.Prime 167793380562623 := by
  apply lucas_from_pow_factors 167793380562623 5 [(2, 1), (1973, 1), (21313, 1), (1995139, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_21313
    · exact prime_1995139
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1006760283375739 : Nat.Prime 1006760283375739 := by
  apply lucas_from_pow_factors 1006760283375739 2 [(2, 1), (3, 1), (167793380562623, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_167793380562623
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide +kernel

private theorem prime_11273 : Nat.Prime 11273 := by
  apply lucas_from_pow_factors 11273 3 [(2, 3), (1409, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · norm_num
    · norm_num
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide +kernel

private theorem prime_29814034977121 : Nat.Prime 29814034977121 := by
  apply lucas_from_pow_factors 29814034977121 11 [(2, 5), (3, 1), (5, 1), (17, 1), (101, 1), (3209, 1), (11273, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_11273
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_222174188649505693 : Nat.Prime 222174188649505693 := by
  apply lucas_from_pow_factors 222174188649505693 7 [(2, 2), (3, 4), (23, 1), (29814034977121, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_29814034977121
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_617473 : Nat.Prime 617473 := by
  apply lucas_from_pow_factors 617473 5 [(2, 10), (3, 2), (67, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide +kernel

private theorem prime_3038267 : Nat.Prime 3038267 := by
  apply lucas_from_pow_factors 3038267 2 [(2, 1), (7, 1), (11, 1), (109, 1), (181, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1142062882646789161 : Nat.Prime 1142062882646789161 := by
  apply lucas_from_pow_factors 1142062882646789161 26 [(2, 3), (3, 2), (5, 1), (19, 1), (89, 1), (617473, 1), (3038267, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_617473
    · exact prime_3038267
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_13711 : Nat.Prime 13711 := by
  apply lucas_from_pow_factors 13711 6 [(2, 1), (3, 1), (5, 1), (457, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_39631 : Nat.Prime 39631 := by
  apply lucas_from_pow_factors 39631 3 [(2, 1), (3, 1), (5, 1), (1321, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_3488241359 : Nat.Prime 3488241359 := by
  apply lucas_from_pow_factors 3488241359 7 [(2, 1), (7, 1), (6287, 1), (39631, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_39631
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_27654209992165304291 : Nat.Prime 27654209992165304291 := by
  apply lucas_from_pow_factors 27654209992165304291 2 [(2, 1), (5, 1), (67, 1), (863, 1), (13711, 1), (3488241359, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_13711
    · exact prime_3488241359
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_44058857 : Nat.Prime 44058857 := by
  apply lucas_from_pow_factors 44058857 3 [(2, 3), (761, 1), (7237, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide +kernel

private theorem prime_62989 : Nat.Prime 62989 := by
  apply lucas_from_pow_factors 62989 2 [(2, 2), (3, 1), (29, 1), (181, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_43142929793 : Nat.Prime 43142929793 := by
  apply lucas_from_pow_factors 43142929793 3 [(2, 7), (5351, 1), (62989, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_62989
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide +kernel

private theorem prime_79834783321054717243 : Nat.Prime 79834783321054717243 := by
  apply lucas_from_pow_factors 79834783321054717243 2 [(2, 1), (3, 1), (7, 1), (44058857, 1), (43142929793, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_44058857
    · exact prime_43142929793
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_512593 : Nat.Prime 512593 := by
  apply lucas_from_pow_factors 512593 15 [(2, 4), (3, 1), (59, 1), (181, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_336029 : Nat.Prime 336029 := by
  apply lucas_from_pow_factors 336029 3 [(2, 2), (7, 1), (11, 1), (1091, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_672059 : Nat.Prime 672059 := by
  apply lucas_from_pow_factors 672059 2 [(2, 1), (336029, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · norm_num
    · exact prime_336029
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide +kernel

private theorem prime_207139 : Nat.Prime 207139 := by
  apply lucas_from_pow_factors 207139 2 [(2, 1), (3, 1), (19, 1), (23, 1), (79, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_6214171 : Nat.Prime 6214171 := by
  apply lucas_from_pow_factors 6214171 2 [(2, 1), (3, 1), (5, 1), (207139, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_207139
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_323136893 : Nat.Prime 323136893 := by
  apply lucas_from_pow_factors 323136893 2 [(2, 2), (13, 1), (6214171, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_6214171
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide +kernel

private theorem prime_3116912773444936126949 : Nat.Prime 3116912773444936126949 := by
  apply lucas_from_pow_factors 3116912773444936126949 2 [(2, 2), (7, 1), (512593, 1), (672059, 1), (323136893, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_512593
    · exact prime_672059
    · exact prime_323136893
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_620561 : Nat.Prime 620561 := by
  apply lucas_from_pow_factors 620561 3 [(2, 4), (5, 1), (7757, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide +kernel

private theorem prime_43319 : Nat.Prime 43319 := by
  apply lucas_from_pow_factors 43319 11 [(2, 1), (11, 2), (179, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide +kernel

private theorem prime_346553 : Nat.Prime 346553 := by
  apply lucas_from_pow_factors 346553 3 [(2, 3), (43319, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · norm_num
    · exact prime_43319
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide +kernel

private theorem prime_699370292029 : Nat.Prime 699370292029 := by
  apply lucas_from_pow_factors 699370292029 2 [(2, 2), (3, 1), (43, 1), (3911, 1), (346553, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_346553
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_12588665256523 : Nat.Prime 12588665256523 := by
  apply lucas_from_pow_factors 12588665256523 2 [(2, 1), (3, 2), (699370292029, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_699370292029
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide +kernel

private theorem prime_13780429211246590826893 : Nat.Prime 13780429211246590826893 := by
  apply lucas_from_pow_factors 13780429211246590826893 2 [(2, 2), (3, 2), (7, 2), (620561, 1), (12588665256523, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_620561
    · exact prime_12588665256523
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_20359 : Nat.Prime 20359 := by
  apply lucas_from_pow_factors 20359 11 [(2, 1), (3, 3), (13, 1), (29, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_3820051 : Nat.Prime 3820051 := by
  apply lucas_from_pow_factors 3820051 3 [(2, 1), (3, 2), (5, 2), (13, 1), (653, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_2351554634683 : Nat.Prime 2351554634683 := by
  apply lucas_from_pow_factors 2351554634683 2 [(2, 1), (3, 2), (11, 1), (3109, 1), (3820051, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3820051
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_356192238007883305681 : Nat.Prime 356192238007883305681 := by
  apply lucas_from_pow_factors 356192238007883305681 23 [(2, 4), (3, 1), (5, 1), (31, 1), (20359, 1), (2351554634683, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_20359
    · exact prime_2351554634683
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_191631424048241218456379 : Nat.Prime 191631424048241218456379 := by
  apply lucas_from_pow_factors 191631424048241218456379 2 [(2, 1), (269, 1), (356192238007883305681, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_356192238007883305681
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide +kernel

private theorem prime_10711 : Nat.Prime 10711 := by
  apply lucas_from_pow_factors 10711 3 [(2, 1), (3, 2), (5, 1), (7, 1), (17, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_17021 : Nat.Prime 17021 := by
  apply lucas_from_pow_factors 17021 2 [(2, 2), (5, 1), (23, 1), (37, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_16979 : Nat.Prime 16979 := by
  apply lucas_from_pow_factors 16979 2 [(2, 1), (13, 1), (653, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide +kernel

private theorem prime_13243621 : Nat.Prime 13243621 := by
  apply lucas_from_pow_factors 13243621 2 [(2, 2), (3, 1), (5, 1), (13, 1), (16979, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_16979
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_278097644449246944707977 : Nat.Prime 278097644449246944707977 := by
  apply lucas_from_pow_factors 278097644449246944707977 5 [(2, 3), (3, 1), (593, 1), (8093, 1), (10711, 1), (17021, 1), (13243621, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_10711
    · exact prime_17021
    · exact prime_13243621
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_119617 : Nat.Prime 119617 := by
  apply lucas_from_pow_factors 119617 15 [(2, 6), (3, 1), (7, 1), (89, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_39079 : Nat.Prime 39079 := by
  apply lucas_from_pow_factors 39079 3 [(2, 1), (3, 2), (13, 1), (167, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_76360367 : Nat.Prime 76360367 := by
  apply lucas_from_pow_factors 76360367 5 [(2, 1), (977, 1), (39079, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_39079
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide +kernel

private theorem prime_4825975194401 : Nat.Prime 4825975194401 := by
  apply lucas_from_pow_factors 4825975194401 3 [(2, 5), (5, 2), (79, 1), (76360367, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_76360367
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_353742162173557953435763 : Nat.Prime 353742162173557953435763 := by
  apply lucas_from_pow_factors 353742162173557953435763 2 [(2, 1), (3, 1), (41, 1), (47, 1), (53, 1), (119617, 1), (4825975194401, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_119617
    · exact prime_4825975194401
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_30211 : Nat.Prime 30211 := by
  apply lucas_from_pow_factors 30211 2 [(2, 1), (3, 1), (5, 1), (19, 1), (53, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_63941021 : Nat.Prime 63941021 := by
  apply lucas_from_pow_factors 63941021 2 [(2, 2), (5, 1), (11, 1), (13, 1), (79, 1), (283, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_11590333112587 : Nat.Prime 11590333112587 := by
  apply lucas_from_pow_factors 11590333112587 3 [(2, 1), (3, 1), (30211, 1), (63941021, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_30211
    · exact prime_63941021
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_5192469234438977 : Nat.Prime 5192469234438977 := by
  apply lucas_from_pow_factors 5192469234438977 3 [(2, 6), (7, 1), (11590333112587, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_11590333112587
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide +kernel

private theorem prime_135004200095413403 : Nat.Prime 135004200095413403 := by
  apply lucas_from_pow_factors 135004200095413403 2 [(2, 1), (13, 1), (5192469234438977, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_5192469234438977
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide +kernel

private theorem prime_5984736190229676154991 : Nat.Prime 5984736190229676154991 := by
  apply lucas_from_pow_factors 5984736190229676154991 19 [(2, 1), (5, 1), (11, 1), (13, 1), (31, 1), (135004200095413403, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_135004200095413403
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_371053643794239921609443 : Nat.Prime 371053643794239921609443 := by
  apply lucas_from_pow_factors 371053643794239921609443 5 [(2, 1), (31, 1), (5984736190229676154991, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_5984736190229676154991
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide +kernel

private theorem prime_2279707 : Nat.Prime 2279707 := by
  apply lucas_from_pow_factors 2279707 3 [(2, 1), (3, 1), (11, 1), (13, 1), (2657, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_12814019 : Nat.Prime 12814019 := by
  apply lucas_from_pow_factors 12814019 2 [(2, 1), (7, 1), (19, 1), (67, 1), (719, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1563310319 : Nat.Prime 1563310319 := by
  apply lucas_from_pow_factors 1563310319 7 [(2, 1), (61, 1), (12814019, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_12814019
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide +kernel

private theorem prime_4576034088977148373 : Nat.Prime 4576034088977148373 := by
  apply lucas_from_pow_factors 4576034088977148373 2 [(2, 2), (3, 1), (107, 1), (2279707, 1), (1563310319, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2279707
    · exact prime_1563310319
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_594454284362665436542939 : Nat.Prime 594454284362665436542939 := by
  apply lucas_from_pow_factors 594454284362665436542939 2 [(2, 1), (3, 2), (7, 1), (1031, 1), (4576034088977148373, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_4576034088977148373
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_34057 : Nat.Prime 34057 := by
  apply lucas_from_pow_factors 34057 5 [(2, 3), (3, 2), (11, 1), (43, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1391084089 : Nat.Prime 1391084089 := by
  apply lucas_from_pow_factors 1391084089 11 [(2, 3), (3, 1), (19, 1), (769, 1), (3967, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_5564336357 : Nat.Prime 5564336357 := by
  apply lucas_from_pow_factors 5564336357 2 [(2, 2), (1391084089, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · norm_num
    · exact prime_1391084089
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide +kernel

private theorem prime_111286727141 : Nat.Prime 111286727141 := by
  apply lucas_from_pow_factors 111286727141 2 [(2, 2), (5, 1), (5564336357, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_5564336357
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide +kernel

private theorem prime_1171919207434126086623 : Nat.Prime 1171919207434126086623 := by
  apply lucas_from_pow_factors 1171919207434126086623 5 [(2, 1), (19, 1), (79, 1), (103, 1), (34057, 1), (111286727141, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_34057
    · exact prime_111286727141
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_5358014616388824468040357 : Nat.Prime 5358014616388824468040357 := by
  apply lucas_from_pow_factors 5358014616388824468040357 2 [(2, 2), (3, 2), (127, 1), (1171919207434126086623, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1171919207434126086623
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_279541 : Nat.Prime 279541 := by
  apply lucas_from_pow_factors 279541 2 [(2, 2), (3, 2), (5, 1), (1553, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_64439 : Nat.Prime 64439 := by
  apply lucas_from_pow_factors 64439 7 [(2, 1), (11, 1), (29, 1), (101, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_94811 : Nat.Prime 94811 := by
  apply lucas_from_pow_factors 94811 2 [(2, 1), (5, 1), (19, 1), (499, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_1137733 : Nat.Prime 1137733 := by
  apply lucas_from_pow_factors 1137733 2 [(2, 2), (3, 1), (94811, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_94811
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide +kernel

private theorem prime_9962983919092579 : Nat.Prime 9962983919092579 := by
  apply lucas_from_pow_factors 9962983919092579 7 [(2, 1), (3, 1), (11, 1), (29, 1), (71, 1), (64439, 1), (1137733, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_64439
    · exact prime_1137733
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_9982909886930764159 : Nat.Prime 9982909886930764159 := by
  apply lucas_from_pow_factors 9982909886930764159 29 [(2, 1), (3, 1), (167, 1), (9962983919092579, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_9962983919092579
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_11162530450810050975084077 : Nat.Prime 11162530450810050975084077 := by
  apply lucas_from_pow_factors 11162530450810050975084077 2 [(2, 2), (279541, 1), (9982909886930764159, 1)]
  · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · exact prime_279541
    · exact prime_9982909886930764159
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide +kernel

private theorem term_0 : (2 * (401851096229161835103026761 + 0)).divisors.card = 24 := by
  have hmul : 2 * (401851096229161835103026761 + 0) = 2 ^ 1 * (29 ^ 2 * (1366961009 ^ 1 * (349553000679569 ^ 1))) := by norm_num
  rw [hmul, card_divisors_mul_prime_pow (by norm_num) (by norm_num), card_divisors_mul_prime_pow (by norm_num) (by norm_num), card_divisors_mul_prime_pow prime_1366961009 (by norm_num), card_divisors_prime_pow prime_349553000679569]

private theorem term_1 : (2 * (401851096229161835103026761 + 1)).divisors.card = 24 := by
  have hmul : 2 * (401851096229161835103026761 + 1) = 2 ^ 2 * (11 ^ 1 * (228797 ^ 1 * (79834783321054717243 ^ 1))) := by norm_num
  rw [hmul, card_divisors_mul_prime_pow (by norm_num) (by norm_num), card_divisors_mul_prime_pow (by norm_num) (by norm_num), card_divisors_mul_prime_pow prime_228797 (by norm_num), card_divisors_prime_pow prime_79834783321054717243]

private theorem term_2 : (2 * (401851096229161835103026761 + 2)).divisors.card = 24 := by
  have hmul : 2 * (401851096229161835103026761 + 2) = 2 ^ 1 * (3 ^ 2 * (233 ^ 1 * (191631424048241218456379 ^ 1))) := by norm_num
  rw [hmul, card_divisors_mul_prime_pow (by norm_num) (by norm_num), card_divisors_mul_prime_pow (by norm_num) (by norm_num), card_divisors_mul_prime_pow (by norm_num) (by norm_num), card_divisors_prime_pow prime_191631424048241218456379]

private theorem term_3 : (2 * (401851096229161835103026761 + 3)).divisors.card = 24 := by
  have hmul : 2 * (401851096229161835103026761 + 3) = 2 ^ 3 * (13 ^ 2 * (594454284362665436542939 ^ 1)) := by norm_num
  rw [hmul, card_divisors_mul_prime_pow (by norm_num) (by norm_num), card_divisors_mul_prime_pow (by norm_num) (by norm_num), card_divisors_prime_pow prime_594454284362665436542939]

private theorem term_4 : (2 * (401851096229161835103026761 + 4)).divisors.card = 24 := by
  have hmul : 2 * (401851096229161835103026761 + 4) = 2 ^ 1 * (5 ^ 1 * (17 ^ 2 * (278097644449246944707977 ^ 1))) := by norm_num
  rw [hmul, card_divisors_mul_prime_pow (by norm_num) (by norm_num), card_divisors_mul_prime_pow (by norm_num) (by norm_num), card_divisors_mul_prime_pow (by norm_num) (by norm_num), card_divisors_prime_pow prime_278097644449246944707977]

private theorem term_5 : (2 * (401851096229161835103026761 + 5)).divisors.card = 24 := by
  have hmul : 2 * (401851096229161835103026761 + 5) = 2 ^ 2 * (3 ^ 1 * (66525451799 ^ 1 * (1006760283375739 ^ 1))) := by norm_num
  rw [hmul, card_divisors_mul_prime_pow (by norm_num) (by norm_num), card_divisors_mul_prime_pow (by norm_num) (by norm_num), card_divisors_mul_prime_pow prime_66525451799 (by norm_num), card_divisors_prime_pow prime_1006760283375739]

private theorem term_6 : (2 * (401851096229161835103026761 + 6)).divisors.card = 24 := by
  have hmul : 2 * (401851096229161835103026761 + 6) = 2 ^ 1 * (7 ^ 2 * (7180903 ^ 1 * (1142062882646789161 ^ 1))) := by norm_num
  rw [hmul, card_divisors_mul_prime_pow (by norm_num) (by norm_num), card_divisors_mul_prime_pow (by norm_num) (by norm_num), card_divisors_mul_prime_pow prime_7180903 (by norm_num), card_divisors_prime_pow prime_1142062882646789161]

private theorem term_7 : (2 * (401851096229161835103026761 + 7)).divisors.card = 24 := by
  have hmul : 2 * (401851096229161835103026761 + 7) = 2 ^ 5 * (71 ^ 1 * (353742162173557953435763 ^ 1)) := by norm_num
  rw [hmul, card_divisors_mul_prime_pow (by norm_num) (by norm_num), card_divisors_mul_prime_pow (by norm_num) (by norm_num), card_divisors_prime_pow prime_353742162173557953435763]

private theorem term_8 : (2 * (401851096229161835103026761 + 8)).divisors.card = 24 := by
  have hmul : 2 * (401851096229161835103026761 + 8) = 2 ^ 1 * (3 ^ 1 * (19 ^ 2 * (371053643794239921609443 ^ 1))) := by norm_num
  rw [hmul, card_divisors_mul_prime_pow (by norm_num) (by norm_num), card_divisors_mul_prime_pow (by norm_num) (by norm_num), card_divisors_mul_prime_pow (by norm_num) (by norm_num), card_divisors_prime_pow prime_371053643794239921609443]

private theorem term_9 : (2 * (401851096229161835103026761 + 9)).divisors.card = 24 := by
  have hmul : 2 * (401851096229161835103026761 + 9) = 2 ^ 2 * (5 ^ 1 * (180872089 ^ 1 * (222174188649505693 ^ 1))) := by norm_num
  rw [hmul, card_divisors_mul_prime_pow (by norm_num) (by norm_num), card_divisors_mul_prime_pow (by norm_num) (by norm_num), card_divisors_mul_prime_pow prime_180872089 (by norm_num), card_divisors_prime_pow prime_222174188649505693]

private theorem term_10 : (2 * (401851096229161835103026761 + 10)).divisors.card = 24 := by
  have hmul : 2 * (401851096229161835103026761 + 10) = 2 ^ 1 * (31 ^ 2 * (15121 ^ 1 * (27654209992165304291 ^ 1))) := by norm_num
  rw [hmul, card_divisors_mul_prime_pow (by norm_num) (by norm_num), card_divisors_mul_prime_pow (by norm_num) (by norm_num), card_divisors_mul_prime_pow prime_15121 (by norm_num), card_divisors_prime_pow prime_27654209992165304291]

private theorem term_11 : (2 * (401851096229161835103026761 + 11)).divisors.card = 24 := by
  have hmul : 2 * (401851096229161835103026761 + 11) = 2 ^ 3 * (3 ^ 2 * (11162530450810050975084077 ^ 1)) := by norm_num
  rw [hmul, card_divisors_mul_prime_pow (by norm_num) (by norm_num), card_divisors_mul_prime_pow (by norm_num) (by norm_num), card_divisors_prime_pow prime_11162530450810050975084077]

private theorem term_12 : (2 * (401851096229161835103026761 + 12)).divisors.card = 24 := by
  have hmul : 2 * (401851096229161835103026761 + 12) = 2 ^ 1 * (11 ^ 2 * (241 ^ 1 * (13780429211246590826893 ^ 1))) := by norm_num
  rw [hmul, card_divisors_mul_prime_pow (by norm_num) (by norm_num), card_divisors_mul_prime_pow (by norm_num) (by norm_num), card_divisors_mul_prime_pow (by norm_num) (by norm_num), card_divisors_prime_pow prime_13780429211246590826893]

private theorem term_13 : (2 * (401851096229161835103026761 + 13)).divisors.card = 24 := by
  have hmul : 2 * (401851096229161835103026761 + 13) = 2 ^ 2 * (7 ^ 1 * (9209 ^ 1 * (3116912773444936126949 ^ 1))) := by norm_num
  rw [hmul, card_divisors_mul_prime_pow (by norm_num) (by norm_num), card_divisors_mul_prime_pow (by norm_num) (by norm_num), card_divisors_mul_prime_pow (by norm_num) (by norm_num), card_divisors_prime_pow prime_3116912773444936126949]

private theorem term_14 : (2 * (401851096229161835103026761 + 14)).divisors.card = 24 := by
  have hmul : 2 * (401851096229161835103026761 + 14) = 2 ^ 1 * (3 ^ 1 * (5 ^ 2 * (5358014616388824468040357 ^ 1))) := by norm_num
  rw [hmul, card_divisors_mul_prime_pow (by norm_num) (by norm_num), card_divisors_mul_prime_pow (by norm_num) (by norm_num), card_divisors_mul_prime_pow (by norm_num) (by norm_num), card_divisors_prime_pow prime_5358014616388824468040357]

theorem OMA.solution : OMA.R_oeis_a325116_R1.H1 := by
  refine ⟨401851096229161835103026761, by norm_num, fun i hi => ?_⟩
  interval_cases i
  · exact term_0
  · exact term_1
  · exact term_2
  · exact term_3
  · exact term_4
  · exact term_5
  · exact term_6
  · exact term_7
  · exact term_8
  · exact term_9
  · exact term_10
  · exact term_11
  · exact term_12
  · exact term_13
  · exact term_14
