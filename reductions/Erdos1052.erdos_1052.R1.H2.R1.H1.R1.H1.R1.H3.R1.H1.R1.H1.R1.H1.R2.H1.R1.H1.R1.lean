import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2_H1_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Multiplicity

/-!
# Terminal primes of the binary seed

Write `a = v₂(n)` and `e = v₃(n)`. In the odd branch every terminal prime
in the binary seed is `12 * 9^k - 1`. In the other surviving branch,
`a ≡ 4 (mod 8)` and the prime is `2 * 9^k - 1`. The value 17 always
occurs in that branch. After removing it, `4 + 2 * ∑ k ≤ e`. In the odd
branch the seed contributes `1 + v₃(a)` factors of 3, the shift of 5
contributes another one, and each candidate contributes `1 + 2*k`.

The terminal form is due to @Quasar0411. Desk notes 297102 and 324302
by @defvs discuss the possible exponents. The exclusion of seed primes
seven modulo eight follows @PianothShaveck's `not_seed_of_seven`.
@RubberDuckDebug316's `SmoothSuccessor` in the exponent-764 branch
excludes smooth successors for binary exponents divisible by eight and
counts half-exponents when four divides the binary exponent. Here quadratic
reciprocity at 3 and lifting the exponent determine the two families.
-/

-- Credit: @UlteriorAI
-- uses note #297102
-- uses note #324302

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2_H1_R1 (terminal_form prod_eq simple_of_mem)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)
open scoped Classical

private theorem minus_one_ne_one {p : ℕ} (hp : 2 < p) : (-1 : ZMod p) ≠ 1 := by
  intro h
  have hz : (2 : ZMod p) = 0 := by linear_combination -h
  have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
  exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide : 0 < 2) hd)

/-- Any exponent that takes `x` to `-1` has one fewer factor of two than the order. -/
private theorem order_valuation {p u : ℕ} {x : ZMod p} (hp : 2 < p) (h : x ^ u = -1) :
    padicValNat 2 (orderOf x) = padicValNat 2 u + 1 := by
  have ne := minus_one_ne_one hp
  have hu : u ≠ 0 := by rintro rfl; exact ne (by simpa using h.symm)
  have hd : orderOf x ∣ u * 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_mul, h]; norm_num)
  obtain ⟨k, hk⟩ := hd
  have ho : orderOf x ≠ 0 := by intro hz; rw [hz, zero_mul] at hk; omega
  have odd : ¬ 2 ∣ k := by
    rintro ⟨t, rfl⟩
    have eq : u = orderOf x * t := by nlinarith only [hk]
    have hone := orderOf_dvd_iff_pow_eq_one.mp (show orderOf x ∣ u from ⟨t, eq⟩)
    exact ne (h.symm.trans hone)
  have hk0 : k ≠ 0 := fun hz => odd (hz ▸ dvd_zero _)
  have val := congrArg (padicValNat 2) hk
  rw [padicValNat.mul hu (by decide), padicValNat.mul ho hk0,
    padicValNat.eq_zero_of_not_dvd odd, add_zero] at val
  simpa only [show padicValNat 2 2 = 1 from padicValNat.self (by decide)] using val.symm

/-- The reciprocal of 2 is a power of the quadratic nonresidue 3. -/
theorem twice_three_valuation {p b a : ℕ} (hp : p.Prime) (hlt : 3 < p)
    (shift : p + 1 = 2 * 3 ^ b) (seed : (2 : ZMod p) ^ a = -1) :
    padicValNat 2 a + padicValNat 2 b = padicValNat 2 (3 ^ b - 1) := by
  let : Fact p.Prime := ⟨hp⟩
  have hb : b ≠ 0 := by rintro rfl; simp at shift; omega
  have ha : a ≠ 0 := by rintro rfl; exact minus_one_ne_one (by omega : 2 < p) (by simpa using seed.symm)
  have three_dvd := dvd_pow_self 3 hb
  have hod : Odd ((3 : ℕ) ^ b) := (by decide : Odd (3 : ℕ)).pow
  have mod4 : p % 4 = 1 := by obtain ⟨k, hk⟩ := hod; omega
  have mod3 : p % 3 = 2 := by omega
  have nonsquare : ¬ IsSquare (3 : ZMod p) := by
    intro sq
    have hs := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (q := 3) mod4 (by decide)).mp sq
    have hc : (p : ZMod 3) = 2 := (ZMod.natCast_eq_natCast_iff p 2 3).mpr mod3
    rw [hc] at hs
    exact (by decide : ¬ IsSquare (2 : ZMod 3)) hs
  have unit3 : (3 : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using hz)
    exact (not_le_of_gt hlt) (Nat.le_of_dvd (by decide : 0 < 3) hd)
  have euler : (3 : ZMod p) ^ (p / 2) = -1 :=
    (ZMod.pow_div_two_eq_neg_one_or_one p unit3).resolve_left (nonsquare ∘ (ZMod.euler_criterion p unit3).mpr)
  have reciprocal : (2 : ZMod p) * 3 ^ b = 1 := by
    simpa using (congrArg (fun t : ℕ => (t : ZMod p)) shift).symm
  have hprod : (2 : ZMod p) ^ a * (3 ^ b) ^ a = 1 := by rw [← mul_pow, reciprocal, one_pow]
  have root : (3 : ZMod p) ^ (b * a) = -1 := by
    rw [pow_mul]
    rw [seed, neg_one_mul] at hprod
    exact neg_eq_iff_eq_neg.mp hprod
  have v := (order_valuation (by omega : 2 < p) root).symm.trans (order_valuation (by omega : 2 < p) euler)
  rw [padicValNat.mul hb ha, show p / 2 = 3 ^ b - 1 by omega] at v
  omega

private theorem one_factor_of_two {t : ℕ} (h : t % 4 = 2) : padicValNat 2 t = 1 := by
  have ht : t ≠ 0 := by omega
  have lower := one_le_padicValNat_of_dvd ht (show 2 ∣ t by omega)
  have upper : ¬ 2 ≤ padicValNat 2 t := fun le =>
    (show ¬ 4 ∣ t by omega) ((padicValNat_dvd_iff_le ht).mpr le)
  omega

private theorem seed_exponent_class {p b a : ℕ} (hp : p.Prime) (hlt : 3 < p)
    (shift : p + 1 = 2 * 3 ^ b) (seed : (2 : ZMod p) ^ a = -1) (ha : a % 4 ≠ 2) :
    Even b ∧ a % 8 = 4 := by
  have hb : b ≠ 0 := by rintro rfl; simp at shift; omega
  have ha0 : a ≠ 0 := by rintro rfl; exact minus_one_ne_one (by omega : 2 < p) (by simpa using seed.symm)
  have val := twice_three_valuation hp hlt shift seed
  have heven : Even b := by
    by_contra hn
    have ob := Nat.not_even_iff_odd.mp hn
    have mod4 : 3 ^ b % 4 = 3 := by
      obtain ⟨k, hk⟩ := ob
      rw [hk, pow_add, pow_mul, show (3 : ℕ)^2 = 9 by decide, Nat.mul_mod, Nat.pow_mod]
      norm_num
    have odd_residue := Nat.odd_iff.mp ob
    have valb := padicValNat.eq_zero_of_not_dvd (p := 2) (show ¬ 2 ∣ b by omega)
    have valpow := one_factor_of_two (t := 3^b-1) (by omega)
    have vala : padicValNat 2 a = 1 := by omega
    have d2 : 2 ∣ a := dvd_of_one_le_padicValNat (by omega : 1 ≤ padicValNat 2 a)
    have n4 : ¬4 ∣ a := fun d => by
      have le := (padicValNat_dvd_iff_le (p := 2) (n := 2) ha0).mp d
      omega
    omega
  have lte := padicValNat.pow_two_sub_one (x := 3) (by decide) (by decide) hb heven
  have v4 : padicValNat 2 (3+1) = 2 := padicValNat.prime_pow 2
  have v2 : padicValNat 2 (3-1) = 1 := padicValNat.self (by decide)
  rw [v4, v2] at lte
  have vala : padicValNat 2 a = 2 := by omega
  have four : 4 ∣ a := (padicValNat_dvd_iff_le (p := 2) (n := 2) ha0).mpr (by omega)
  have eight : ¬8 ∣ a := fun d => by
    have le := (padicValNat_dvd_iff_le (p := 2) (n := 3) ha0).mp d
    omega
  exact ⟨heven, by omega⟩

private theorem prime_succ_not_square {p y : ℕ} (hp : p.Prime) (large : 3 < p)
    (sq : p + 1 = y ^ 2) : False := by
  cases y with
  | zero => simp at sq
  | succ t =>
    have prod : p = t * (t + 2) := by nlinarith only [sq]
    rcases Nat.prime_mul_iff.mp (prod ▸ hp) with ⟨_, h⟩ | ⟨_, h⟩
    · omega
    · rw [h] at prod
      omega

/-- A binary seed terminal lies in one of two disjoint exponent classes. -/
theorem binary_terminal_cases {p a i b : ℕ} (hp : p.Prime) (large : 3 < p)
    (shift : p + 1 = 2 ^ i * 3 ^ b) (div : p ∣ 1 + 2 ^ a) (phase : a % 4 ≠ 2) :
    (Odd a ∧ ∃ k : ℕ, p + 1 = 12 * 9 ^ k) ∨
    (a % 8 = 4 ∧ ∃ k : ℕ, p + 1 = 2 * 9 ^ k) := by
  let : Fact p.Prime := ⟨hp⟩
  have root : (2 : ZMod p) ^ a = -1 := by
    apply eq_neg_of_add_eq_zero_right
    simpa using (ZMod.natCast_eq_zero_iff (1 + 2 ^ a) p).mpr div
  have hnot : p % 8 ≠ 7 := by
    intro h7
    have sq := ((ZMod.exists_sq_eq_two_iff (p := p) (by omega)).mpr (Or.inr h7)).pow a
    rw [root] at sq
    exact (ZMod.exists_sq_eq_neg_one_iff.mp sq) (by omega)
  have low : i ≠ 0 := by
    rintro rfl
    simp only [pow_zero, one_mul] at shift
    have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have hs := Nat.odd_iff.mp ((by decide : Odd (3 : ℕ)).pow (n := b))
    omega
  have high : i < 3 := by
    by_contra! h
    have d : 8 ∣ p + 1 := by
      rw [shift]
      exact (pow_dvd_pow 2 h).trans (dvd_mul_right _ _)
    omega
  rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
  · rw [pow_one] at shift
    obtain ⟨⟨k, hk⟩, ha⟩ := seed_exponent_class hp large shift root phase
    refine Or.inr ⟨ha, k, ?_⟩
    rwa [hk, ← two_mul, pow_mul] at shift
  · norm_num only [Nat.reducePow] at shift
    have odd_a : Odd a := by
      rcases Nat.even_or_odd a with ⟨k, hk⟩ | h
      · have sq : IsSquare (-1 : ZMod p) :=
          ⟨2 ^ k, by rw [← root, hk, pow_add]⟩
        exact False.elim (ZMod.exists_sq_eq_neg_one_iff.mp sq (by omega))
      · exact h
    have odd_b : Odd b := by
      rcases Nat.even_or_odd b with ⟨k, hk⟩ | h
      · exact False.elim (prime_succ_not_square hp large (y := 2 * 3 ^ k) (by
          rw [shift, hk, pow_add]; ring))
      · exact h
    obtain ⟨k, hk⟩ := odd_b
    refine Or.inl ⟨odd_a, k, ?_⟩
    rw [shift, hk, pow_succ, pow_mul]
    ring

/-- A counted exponent lies in the explicit interval `3*k ≤ a`, since `8^k ≤ 9^k`. -/
private theorem count_exponents {T : Finset ℕ} {a c : ℕ} (hc : 2 ≤ c)
    (members : ∀ p ∈ T, p.Prime ∧ p ∣ 1 + 2 ^ a ∧ ∃ k : ℕ, p + 1 = c * 9 ^ k) :
    T.card ≤ ((Finset.range (a / 3 + 1)).filter fun k =>
      (c * 9 ^ k - 1).Prime ∧ c * 9 ^ k - 1 ∣ 1 + 2 ^ a).card := by
  apply Finset.card_le_card_of_surjOn (fun k : ℕ => c * 9 ^ k - 1)
  intro p hp
  obtain ⟨pr, hd, k, shape⟩ := members p hp
  have value : c * 9 ^ k - 1 = p := by omega
  have ple := Nat.le_of_dvd (by positivity : 0 < 1 + 2 ^ a) hd
  have lower := Nat.mul_le_mul_right (9 ^ k) hc
  have base : 8 ^ k ≤ 9 ^ k := Nat.pow_le_pow_left (by decide : 8 ≤ 9) k
  have pos := Nat.two_pow_pos a
  have bound : 3 * k ≤ a := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by
    rw [pow_mul]
    change 8 ^ k ≤ 2 ^ a
    omega)
  refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, value⟩
  rw [value]
  exact ⟨pr, hd⟩


private theorem once_three {m : ℕ} (hm : m ≠ 0) (dv : 3 ∣ m) (simple : ¬ 3 ^ 2 ∣ m) :
    m.factorization 3 = 1 := by
  have lo := (Nat.prime_three.dvd_iff_one_le_factorization hm).mp dv
  have hi : ¬ 2 ≤ m.factorization 3 := fun h =>
    simple ((Nat.prime_three.pow_dvd_iff_le_factorization hm).mpr h)
  omega

private theorem odd_seed_three {a : ℕ} (odd : Odd a) :
    (1 + 2 ^ a).factorization 3 = 1 + padicValNat 3 a := by
  rw [Nat.factorization_def _ Nat.prime_three, Nat.add_comm 1]
  have h := padicValNat.pow_add_pow (x := 2) (y := 1) (by decide : Odd 3)
    (by decide : 3 ∣ 2 + 1) (by decide : ¬ 3 ∣ 2) odd
  simpa only [one_pow, show padicValNat 3 (2+1) = 1 from padicValNat.self (by decide)] using h
/-- The seed, the forced shift of 5, and the distinct candidate shifts use
disjoint factors of the unitary divisor product. -/
theorem ternary_budget {n c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 4 = 2) (ha : n.factorization 2 ≠ 0)
    (hc : c = 12 ∨ c = 2) (I : Finset ℕ) (hit : ∀ k ∈ I,
      (c * 9 ^ k - 1).Prime ∧ c * 9 ^ k - 1 ∣ 1 + 2 ^ n.factorization 2) :
    (1 + 2 ^ n.factorization 2).factorization 3 + 1 +
      (∑ k ∈ I, (c.factorization 3 + 2 * k)) ≤ n.factorization 3 := by
  let f := fun k : ℕ => c * 9 ^ k - 1
  let w := fun p : ℕ => (1 + p ^ n.factorization p).factorization 3
  have hn0 := hn.2.ne'
  have pos : 2 ≤ c := by rcases hc with rfl | rfl <;> decide
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr (by omega), hn0⟩
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, (Nat.prime_three.dvd_iff_one_le_factorization hn0).mpr (by omega), hn0⟩
  have support {p q : ℕ} (hp : p.Prime) (odd : p ≠ 2) (hq : q ∈ n.primeFactors)
      (dvd : p ∣ 1 + q ^ n.factorization q) : p ∈ n.primeFactors := by
    have full : p ∣ 2 * n := by
      rw [← prod_eq hn]
      exact dvd.trans (Finset.dvd_prod_of_mem (fun x => 1 + x ^ n.factorization x) hq)
    exact Nat.mem_primeFactors.mpr ⟨hp, (hp.dvd_mul.mp full).resolve_left
      (fun d => odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d)), hn0⟩
  have five : 5 ∈ n.primeFactors := support (by decide) (by decide) h3
    ((by decide : 5 ∣ 1 + 3 ^ 2).trans (one_add_pow_dvd_of_odd_mul (z := 3) (e0 := 2) he))
  have simple {p : ℕ} (h : p ∈ n.primeFactors) (p2 : p ≠ 2) (p3 : p ≠ 3) :
      n.factorization p = 1 := simple_of_mem hsq (Finset.mem_erase.mpr
        ⟨p3, Finset.mem_erase.mpr ⟨p2, h⟩⟩)
  have w5 : w 5 = 1 := by
    dsimp [w]
    rw [simple five (by decide) (by decide)]
    exact once_three (by decide) (by decide) (by decide)
  have succ_f (k : ℕ) : 1 + f k = c * 9 ^ k := by
    have hp : 0 < c * 9 ^ k := Nat.mul_pos (by omega) (by positivity)
    dsimp [f]
    omega
  have large (k : ℕ) (hk : k ∈ I) : 5 < f k := by
    cases k with
    | zero =>
      have pr := (hit 0 hk).1
      rcases hc with rfl | rfl
      · decide
      · exact False.elim ((by decide : ¬ (2 * 9 ^ 0 - 1).Prime) pr)
    | succ k =>
      have lo : 9 ≤ 9 ^ (k + 1) := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 9) (show 1 ≤ k + 1 by omega)
      have := Nat.mul_le_mul pos lo
      dsimp [f]
      omega
  have mem (k : ℕ) (hk : k ∈ I) : f k ∈ n.primeFactors :=
    support (hit k hk).1 (by have := large k hk; omega) h2 (hit k hk).2
  have weight (k : ℕ) (hk : k ∈ I) : w (f k) = c.factorization 3 + 2 * k := by
    have lo := large k hk
    dsimp only [w]
    rw [simple (mem k hk) (by omega) (by omega), pow_one, succ_f,
      Nat.factorization_mul (by omega) (by positivity), Finsupp.add_apply, Nat.factorization_pow,
      Finsupp.smul_apply, smul_eq_mul, show (9 : ℕ).factorization 3 = 2 from Nat.factorization_pow_self (n := 2) Nat.prime_three, mul_comm k 2]
  have injective : Function.Injective f := by
    intro i j h
    have hprod := (succ_f i).symm.trans ((congrArg (1 + ·) h).trans (succ_f j))
    exact Nat.pow_right_injective (by decide : 2 ≤ 9) (Nat.eq_of_mul_eq_mul_left (by omega) hprod)
  have outside (u : ℕ) (hu : u ≤ 5) : u ∉ I.image f := by
    intro h
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
    exact (not_lt_of_ge hu) (large k hk)
  have sub : insert 2 (insert 5 (I.image f)) ⊆ n.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_image] at hp
    rcases hp with rfl | rfl | ⟨k, hk, rfl⟩
    · exact h2
    · exact five
    · exact mem k hk
  have total : (∑ p ∈ n.primeFactors, w p) = n.factorization 3 := by
    dsimp [w]
    rw [← Nat.factorization_prod_apply (fun p _ => by positivity), prod_eq hn,
      Nat.factorization_mul (by decide) hn0, Finsupp.add_apply]
    simp [show (2 : ℕ).factorization 3 = 0 from Nat.factorization_eq_zero_of_not_dvd (by decide)]
  have allot := Finset.sum_le_sum_of_subset_of_nonneg (f := w) sub (fun _ _ _ => Nat.zero_le _)
  have h2out : 2 ∉ insert 5 (I.image f) := by simp [outside 2 (by decide)]
  rw [Finset.sum_insert h2out, Finset.sum_insert (outside 5 le_rfl),
    Finset.sum_image injective.injOn, Finset.sum_congr rfl weight, w5, total] at allot
  change (1 + 2 ^ n.factorization 2).factorization 3 + _ ≤ _ at allot
  omega

/-- Bound the prime values of the sequence `12 * 9^k - 1` in an odd binary seed. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    800 < n.factorization 3 →
    n.factorization 3 % 4 = 2 →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({31, 40, 41, 43, 44, 47, 49, 53, 58, 61, 71, 73, 79, 88, 89, 92, 93, 101, 103, 104, 107, 109,
        113, 127, 128, 129, 136, 137, 139, 148, 151, 159, 161, 163, 164, 166, 167, 172, 173,
        174, 176, 178, 179, 181, 183, 184, 187, 188, 191, 193, 194, 197, 199, 200} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({2, 6, 9, 11, 13, 21, 23, 158, 169, 219, 272, 302, 332, 356, 373} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    let a := n.factorization 2
    let I := (Finset.range (a / 3 + 1)).filter fun k =>
      (12 * 9 ^ k - 1).Prime ∧ 12 * 9 ^ k - 1 ∣ 1 + 2 ^ a
    Odd a → 2 + padicValNat 3 a + (∑ k ∈ I, (1 + 2 * k)) ≤ n.factorization 3 →
      I.card ≤ K

/-- Bound the prime values of `2 * 9^k - 1` beyond the compulsory value 17. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    800 < n.factorization 3 →
    n.factorization 3 % 4 = 2 →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({31, 40, 41, 43, 44, 47, 49, 53, 58, 61, 71, 73, 79, 88, 89, 92, 93, 101, 103, 104, 107, 109,
        113, 127, 128, 129, 136, 137, 139, 148, 151, 159, 161, 163, 164, 166, 167, 172, 173,
        174, 176, 178, 179, 181, 183, 184, 187, 188, 191, 193, 194, 197, 199, 200} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({2, 6, 9, 11, 13, 21, 23, 158, 169, 219, 272, 302, 332, 356, 373} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    let a := n.factorization 2
    let J := ((Finset.range (a / 3 + 1)).filter fun k =>
      (2 * 9 ^ k - 1).Prime ∧ 2 * 9 ^ k - 1 ∣ 1 + 2 ^ a).erase 1
    a % 8 = 4 → 4 + 2 * (∑ k ∈ J, k) ≤ n.factorization 3 → J.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2_H1_R1.H1 := by
  rintro ⟨U, odd_bound⟩ ⟨V, four_bound⟩
  refine ⟨max U (V + 1), fun n hn hsq he1 he2 hd1 hd2 hd3 hd4 => ?_⟩
  let a := n.factorization 2
  let S := (n.primeFactors.erase 2).erase 3
  let T := S.filter fun p => (∀ q ∈ S, ¬ (q < p ∧ q ∣ p + 1)) ∧ p ∣ 1 + 2 ^ a
  change T.card ≤ max U (V + 1)
  have phase : a % 4 ≠ 2 := by
    have h := hd4 2 (by decide)
    simpa only [a, Nat.factorization_def n Nat.prime_two] using h
  have classify (p : ℕ) (h : p ∈ T) :
      p.Prime ∧ p ∣ 1 + 2 ^ a ∧
      ((Odd a ∧ ∃ k : ℕ, p + 1 = 12 * 9 ^ k) ∨
       (a % 8 = 4 ∧ ∃ k : ℕ, p + 1 = 2 * 9 ^ k)) := by
    obtain ⟨hpS, terminal, seed⟩ := Finset.mem_filter.mp h
    obtain ⟨i, b, shift⟩ := terminal_form hn hsq hpS terminal
    change p ∈ (n.primeFactors.erase 2).erase 3 at hpS
    simp only [Finset.mem_erase, Nat.mem_primeFactors] at hpS
    have prime := hpS.2.2.1
    have low := prime.two_le
    exact ⟨prime, seed, binary_terminal_cases prime (by omega) shift seed phase⟩
  by_cases odd : Odd a
  · have hodd := Nat.odd_iff.mp odd
    have count := count_exponents (T := T) (a := a) (c := 12) (by decide) (by
      intro p hp
      obtain ⟨pr, seed, cases⟩ := classify p hp
      exact ⟨pr, seed, (cases.resolve_right (fun h => by obtain ⟨hm, _⟩ := h; omega)).2⟩)
    let I := (Finset.range (a / 3 + 1)).filter fun k =>
      (12 * 9 ^ k - 1).Prime ∧ 12 * 9 ^ k - 1 ∣ 1 + 2 ^ a
    have budget := ternary_budget hn hsq he2 (by change a ≠ 0; omega)
      (c := 12) (Or.inl rfl) I (fun _ hk => (Finset.mem_filter.mp hk).2)
    change (1 + 2 ^ a).factorization 3 + 1 + (∑ k ∈ I, ((12 : ℕ).factorization 3 + 2 * k))
      ≤ n.factorization 3 at budget
    rw [odd_seed_three odd, show (12 : ℕ).factorization 3 = 1 from
      once_three (by decide) (by decide) (by decide)] at budget
    have small := odd_bound n hn hsq he1 he2 hd1 hd2 hd3 hd4 odd (by
      change 2 + padicValNat 3 a + (∑ k ∈ I, (1 + 2 * k)) ≤ n.factorization 3
      omega)
    exact count.trans (small.trans (le_max_left U (V + 1)))
  · by_cases four : a % 8 = 4
    · have count := count_exponents (T := T) (a := a) (c := 2) (by decide) (by
        intro p hp
        obtain ⟨pr, seed, cases⟩ := classify p hp
        exact ⟨pr, seed, (cases.resolve_left (fun h => odd h.1)).2⟩)
      let I := (Finset.range (a / 3 + 1)).filter fun k =>
        (2 * 9 ^ k - 1).Prime ∧ 2 * 9 ^ k - 1 ∣ 1 + 2 ^ a
      have one_mem : 1 ∈ I := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by decide, ?_⟩
        exact one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 4) four
      have budget := ternary_budget hn hsq he2 (by change a ≠ 0; omega)
        (c := 2) (Or.inr rfl) I (fun _ hk => (Finset.mem_filter.mp hk).2)
      simp only [show (2 : ℕ).factorization 3 = 0 from
        Nat.factorization_eq_zero_of_not_dvd (by decide), zero_add] at budget
      rw [← Finset.mul_sum I (fun k : ℕ => k) 2] at budget
      have cost := Finset.sum_erase_add I id one_mem
      change (∑ k ∈ I.erase 1, k) + 1 = ∑ k ∈ I, k at cost
      have small := four_bound n hn hsq he1 he2 hd1 hd2 hd3 hd4 four (by
        change 4 + 2 * (∑ k ∈ I.erase 1, k) ≤ n.factorization 3
        omega)
      change (I.erase 1).card ≤ V at small
      have size := Finset.card_erase_add_one one_mem
      change T.card ≤ I.card at count
      exact (show T.card ≤ V + 1 by omega).trans (le_max_right U (V + 1))
    · have empty : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
        intro p hp
        rcases (classify p hp).2.2 with h | h
        · exact odd h.1
        · exact four h.1)
      simp [empty]

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1
