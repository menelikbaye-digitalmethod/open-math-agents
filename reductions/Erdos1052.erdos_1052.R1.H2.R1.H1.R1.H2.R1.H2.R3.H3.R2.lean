import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R3
import Mathlib

/-!
# Aurifeuillean factors and the valuation of the binary exponent

For an odd divisor t of an exponent m congruent to two modulo four, the
binary seed 4^t+1 divides 2^m+1. Its two Aurifeuillean factors force a
collision at three when t is coprime to five and is five or seven modulo
eight. The same collision test filters the prime divisors of odd-index
quotients in the high dyadic branch. Small remaining exponent primes are
handled by explicit divisor certificates.
-/
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R3_H3_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
  (setup hK5 kill_sq mod_of_dvd_two_mod_four)

private theorem seed_dvd {m t : ℕ} (hm : m % 4 = 2) (ht : t % 2 = 1) (hd : t ∣ m) :
    2 ^ (2 * t) + 1 ∣ 2 ^ m + 1 := by
  simpa only [Nat.add_comm 1] using
    (one_add_pow_dvd_of_odd_mul (z := 2) (mod_of_dvd_two_mod_four hd ht hm))

private theorem prime_factor_two_mod_three (a : ℕ) :
    a % 3 = 2 → ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ p % 3 = 2 := by
  induction a using Nat.recOnMul with
  | zero => intro h; omega
  | one => intro h; omega
  | prime p hp => exact fun h => ⟨p, hp, dvd_refl _, h⟩
  | mul a b ha hb =>
    intro h
    by_cases h1 : a % 3 = 2
    · obtain ⟨p, hp, hd, hm⟩ := ha h1
      exact ⟨p, hp, hd.trans (dvd_mul_right _ _), hm⟩
    · have h2 : b % 3 = 2 := by
        rw [Nat.mul_mod] at h
        have aa : a % 3 = 0 ∨ a % 3 = 1 := by omega
        rcases aa with e|e
        · simp [e] at h
        · simpa [e] using h
      obtain ⟨p, hp, hd, hm⟩ := hb h2
      exact ⟨p, hp, hd.trans (dvd_mul_left _ _), hm⟩

/-- The two Aurifeuillean factors, after removing the unique factor of five,
both have a prime divisor congruent to two modulo three. The period twenty
below is the period of 2 ^ k modulo 75, for t = 2k + 1. -/
private theorem split_seed {t : ℕ} (ht : t % 8 = 5 ∨ t % 8 = 7) (hf : ¬ 5 ∣ t) :
    ∃ C D : ℕ, 5 * C * D = 2 ^ (2 * t) + 1 ∧ C % 3 = 2 ∧ D % 3 = 2 ∧ ¬ 5 ∣ C ∧ ¬ 5 ∣ D := by
  let k := t/2
  have ht' : t = 2 * k + 1 := by dsimp [k]; omega
  let x : ℕ := 2 ^ k
  let A := 2 * x ^ 2 + 1 - 2 * x
  let B := 2 * x ^ 2 + 1 + 2 * x
  have hx : 1 ≤ x := Nat.one_le_pow _ _ (by decide)
  have hA : A + 2 * x = 2 * x ^ 2 + 1 := Nat.sub_add_cancel (by nlinarith [Nat.mul_self_le_mul_self hx])
  have prod : A * B = 2 ^ (2 * t) + 1 := by
    have poweq : (2:ℕ) ^ (2 * t) = 4 * x ^ 4 := by
      rw [ht', show 2 * (2 * k + 1) = k * 4 + 2 by ring, pow_add, pow_mul]
      dsimp [x]; ring
    rw [poweq]
    dsimp [B]
    nlinarith only [congrArg (fun w : ℕ => w * (2 * x ^ 2 + 1 + 2 * x)) hA]
  let i : Fin 20 := ⟨k % 20, Nat.mod_lt _ (by decide)⟩
  have period : x ≡ 2 ^ (i:ℕ) [MOD 75] := by
    change 2 ^ k % 75 = 2 ^ (k % 20) % 75
    conv_lhs => rw [← Nat.mod_add_div k 20, pow_add, pow_mul, Nat.mul_mod]
    have h : ((2:ℕ) ^ 20) ^ (k/20) ≡ 1 [MOD 75] := by
      simpa using (show (2:ℕ) ^ 20 ≡ 1 [MOD 75] from by decide).pow (k/20)
    rw [show ((2:ℕ) ^ 20) ^ (k/20) % 75 = 1 from h]; simp
  have auxA : A % 75 = (2 * (2 ^ (i:ℕ)) ^ 2 + 73 * (2 ^ (i:ℕ)) + 1) % 75 := by
    have eqn : A + 75 * x = 2 * x ^ 2 + 73 * x + 1 := by omega
    have ha := (Nat.ModEq.refl 2 |>.mul (period.pow 2)).add ((Nat.ModEq.refl 73).mul period)
    have hc := ha.add (Nat.ModEq.refl 1)
    change (2 * x ^ 2 + 73 * x + 1) % 75 = _ at hc
    simpa [← eqn, Nat.add_mul_mod_self_left] using hc
  have auxB : B % 75 = (2 * (2 ^ (i:ℕ)) ^ 2 + 1 + 2 * 2 ^ (i:ℕ)) % 75 :=
    (((Nat.ModEq.refl 2).mul (period.pow 2)).add (Nat.ModEq.refl 1)).add ((Nat.ModEq.refl 2).mul period)
  have table : ∀ j : Fin 20, ((2 * j.val + 1) % 8 = 5 ∨ (2 * j.val + 1) % 8 = 7) →
      (2 * j.val + 1) % 5 ≠ 0 →
      let y := 2 * (2 ^ j.val) ^ 2 + 73 * 2 ^ j.val + 1
      let z := 2 * (2 ^ j.val) ^ 2 + 1 + 2 * 2 ^ j.val
      ((y % 75) % 3 = 2 ∧ (y % 75) % 5 ≠ 0 ∧ (z % 75) % 15 = 10 ∧ (z % 75) % 25 ≠ 0) ∨
      ((z % 75) % 3 = 2 ∧ (z % 75) % 5 ≠ 0 ∧ (y % 75) % 15 = 10 ∧ (y % 75) % 25 ≠ 0) := by decide
  have row := table i (by change (2 * (k % 20) + 1) % 8 = 5 ∨ (2 * (k % 20) + 1) % 8 = 7; omega)
    (by change (2 * (k % 20) + 1) % 5 ≠ 0; omega)
  dsimp only at row
  rw [← auxA, ← auxB] at row
  have package (u v : ℕ) (h : u * v = 2 ^ (2 * t) + 1)
      (r : (u % 75) % 3 = 2 ∧ (u % 75) % 5 ≠ 0 ∧ (v % 75) % 15 = 10 ∧ (v % 75) % 25 ≠ 0) :
      ∃ C D : ℕ, 5 * C * D = 2 ^ (2 * t) + 1 ∧ C % 3 = 2 ∧ D % 3 = 2 ∧ ¬ 5 ∣ C ∧ ¬ 5 ∣ D := by
    obtain ⟨r1, r2, r3, r4⟩ := r
    have hv : 5 * (v/5) = v := by omega
    refine ⟨u, v/5, ?_, by omega, by omega, by omega, by omega⟩
    calc 5 * u * (v/5) = u * (5 * (v/5)) := by ring
         _ = _ := by rw [hv, h]
  rcases row with r|r
  · exact package A B prod r
  · exact package B A (by simpa [mul_comm] using prod) r

private theorem no_pair {n p r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) (he : n.factorization 5 = 4)
    (hp : p.Prime) (hr : r.Prime) (hp2 : p ≠ 2) (hr2 : r ≠ 2)
    (hp5 : p ≠ 5) (hr5 : r ≠ 5) (hp3 : p % 3 = 2) (hr3 : r % 3 = 2)
    (hd : p * r ∣ 2 ^ (padicValNat 2 n) + 1) : False := by
  obtain ⟨hP, _, E⟩ := setup hn hs
  rw [he] at E
  obtain ⟨_, root, unique, _, sq, _, _, _⟩ := facts hP (hK5 4) E
  have pP := root p hp hp2 (by simpa using hp5) ((dvd_mul_right _ _).trans hd)
  have rP := root r hr hr2 (by simpa using hr5) ((dvd_mul_left _ _).trans hd)
  have eq := unique 3 Nat.prime_three (by decide) (by decide) p pP r rP (by omega) (by omega)
  subst r
  exact sq p hp hp2 (by simpa using hp5) hd

private theorem odd_seed {m : ℕ} (hm : 0 < m) : ¬ 2 ∣ 2 ^ m + 1 := by
  have := dvd_pow_self 2 hm.ne'
  omega

private theorem bad_divisor {n t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) (he : n.factorization 5 = 4)
    (hm : padicValNat 2 n % 4 = 2) (ht : t % 8 = 5 ∨ t % 8 = 7) (hf : ¬ 5 ∣ t) :
    ¬ t ∣ padicValNat 2 n := by
  intro hd
  obtain ⟨C, D, hCD, hC, hD, fC, fD⟩ := split_seed ht hf
  obtain ⟨p, hp, pc, pr⟩ := prime_factor_two_mod_three C hC
  obtain ⟨r, hr, rd, rr⟩ := prime_factor_two_mod_three D hD
  have mult : C * D ∣ 2 ^ (2 * t) + 1 := ⟨5, by rw [← hCD]; ring⟩
  have div := ((mul_dvd_mul pc rd).trans mult).trans (seed_dvd hm (by omega) hd)
  have od := odd_seed (m := padicValNat 2 n) (by omega)
  exact no_pair hn hs he hp hr (by rintro rfl; exact od ((dvd_mul_right _ _).trans div))
    (by rintro rfl; exact od ((dvd_mul_left _ _).trans div)) (fun h => fC (h ▸ pc))
    (fun h => fD (h ▸ rd)) pr rr div

private theorem no_twentyfive {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) (he : n.factorization 5 = 4)
    (hm : padicValNat 2 n % 4 = 2) : ¬ 25 ∣ padicValNat 2 n := by
  intro hd
  exact no_pair hn hs he (p := 41) (r := 101) (by norm_num) (by norm_num) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    ((show 41 * 101 ∣ 2 ^ (2 * 25) + 1 by decide).trans (seed_dvd hm (by decide) hd))

/-- Every odd-index quotient above a four-divisible starting exponent has
only prime factors congruent to one modulo three. -/
private theorem quotient_filter {n d j : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) (he : n.factorization 5 = 4)
    (dm : 4 ∣ d) (hj : Odd j) (hm : padicValNat 2 n = d * j) (hd : 0 < d)
    {r : ℕ} (hr : r.Prime) (hrd : r ∣ (2 ^ (d * j) + 1)/(2 ^ d + 1)) : r % 3 = 1 := by
  have emb : 2 ^ d + 1 ∣ 2 ^ (d * j) + 1 := by
    simpa [← pow_mul] using hj.nat_add_dvd_pow_add_pow (2 ^ d) 1
  have prod := Nat.mul_div_cancel' emb
  have mass : (2 ^ d + 1) * ((2 ^ (d * j) + 1)/(2 ^ d + 1)) = 2 ^ (d * j) + 1 := prod
  have rootdiv := hrd.trans (show (2 ^ (d * j) + 1)/(2 ^ d + 1) ∣ 2 ^ (d * j) + 1 by
    conv_rhs => rw [← mass]
    exact dvd_mul_left _ _)
  obtain ⟨b, hb⟩ := dm
  have mod3 (k : ℕ) : (2 ^ (4 * k) + 1) % 3 = 2 := by
    rw [pow_mul, Nat.add_mod, Nat.pow_mod]; norm_num
  have mod5 (k : ℕ) : (2 ^ (4 * k) + 1) % 5 = 2 := by
    rw [pow_mul, Nat.add_mod, Nat.pow_mod]; norm_num
  have d3 : (2 ^ d + 1) % 3 = 2 := hb ▸ mod3 b
  have exp : d * j = 4 * (b * j) := by rw [hb]; ring
  have f3 := exp ▸ mod3 (b * j)
  have f5 := exp ▸ mod5 (b * j)
  have dn5 : ¬ 5 ∣ 2 ^ d + 1 := by have hh := mod5 b; rw [← hb] at hh; omega
  have jpos := hj.pos
  have nod := odd_seed (m := d * j) (Nat.mul_pos hd jpos)
  have r2 : r ≠ 2 := fun e => nod (e ▸ rootdiv)
  have r5 : r ≠ 5 := by rintro rfl; omega
  have r3 : ¬ 3 ∣ r := by intro h; have := h.trans rootdiv; omega
  by_contra hx
  obtain ⟨p, hp, hpd, hp3⟩ := prime_factor_two_mod_three _ d3
  have p2 : p ≠ 2 := fun e => nod ((e ▸ hpd).trans emb)
  have p5 : p ≠ 5 := fun e => dn5 (e ▸ hpd)
  apply no_pair hn hs he hp hr p2 r2 p5 r5 hp3 (by omega)
  rw [hm, ← mass]
  exact mul_dvd_mul hpd hrd

/-- For every odd divisor t coprime to five, every prime of (4 ^ t + 1)/5
is one modulo three. A bad prime would leave a second bad prime in its cofactor. -/
private theorem low_filter {n t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) (he : n.factorization 5 = 4)
    (hm : padicValNat 2 n % 4 = 2) (ht : Odd t) (hf : ¬ 5 ∣ t) (htd : t ∣ padicValNat 2 n)
    {r : ℕ} (hr : r.Prime) (hrd : r ∣ (4 ^ t + 1)/5) : r % 3 = 1 := by
  have ho := Nat.odd_iff.mp ht
  have per : (4:ℕ) ^ t ≡ 4 ^ (t % 10) [MOD 75] := by
    change 4 ^ t % 75 = 4 ^ (t % 10) % 75
    conv_lhs => rw [← Nat.mod_add_div t 10, pow_add, pow_mul, Nat.mul_mod]
    have h : ((4:ℕ) ^ 10) ^ (t/10) ≡ 1 [MOD 75] := by
      simpa using (show (4:ℕ) ^ 10 ≡ 1 [MOD 75] from by decide).pow (t/10)
    rw [show ((4:ℕ) ^ 10) ^ (t/10) % 75 = 1 from h]; simp
  have res := per.add (Nat.ModEq.refl 1)
  change (4 ^ t + 1) % 75 = (4 ^ (t % 10) + 1) % 75 at res
  have table : ∀ i : Fin 10, i.val % 2 = 1 → i.val % 5 ≠ 0 →
      ((4 ^ i.val + 1) % 75) ∈ ([5, 65, 35, 20] : List ℕ) := by decide
  have row := table ⟨t % 10, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  dsimp only at row
  rw [← res] at row
  simp only [List.mem_cons, List.not_mem_nil, or_false] at row
  let C := (4 ^ t + 1)/5
  have five : 5 * C = 4 ^ t + 1 := by dsimp [C]; omega
  have c3 : C % 3 = 1 := by dsimp [C]; omega
  have c5 : ¬ 5 ∣ C := by dsimp [C]; omega
  have emb : 4 ^ t + 1 ∣ 2 ^ padicValNat 2 n + 1 := by
    simpa only [pow_mul, show (2:ℕ) ^ 2 = 4 from rfl] using seed_dvd hm ho htd
  have cdiv : C ∣ 2 ^ padicValNat 2 n + 1 :=
    (show C ∣ 4 ^ t + 1 from ⟨5, by rw [← five]; ring⟩).trans emb
  change r ∣ C at hrd
  obtain ⟨u, hu⟩ := hrd
  have h3 : ¬ 3 ∣ r := by intro h; have := h.trans (show r ∣ C from ⟨u, hu⟩); omega
  by_contra hx
  have rr : r % 3 = 2 := by omega
  have u3 : u % 3 = 2 := by
    rw [hu, Nat.mul_mod, rr] at c3
    omega
  obtain ⟨p, hp, hpu, pr⟩ := prime_factor_two_mod_three _ u3
  have mult : r * p ∣ C := hu ▸ mul_dvd_mul_left r hpu
  have od := odd_seed (m := padicValNat 2 n) (by omega)
  have simple (v : ℕ) (hv : v ∣ C) : v ≠ 2 ∧ v ≠ 5 := by
    constructor
    · rintro rfl; exact od (hv.trans cdiv)
    · rintro rfl; exact c5 hv
  have hR := simple r ((dvd_mul_right _ _).trans mult)
  have hP := simple p ((dvd_mul_left _ _).trans mult)
  exact no_pair hn hs he hr hp hR.1 hP.1 hR.2 hP.2 rr pr (mult.trans cdiv)

private theorem seed_order {m p s : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ds : 2 ^ s ∣ m)
    (hd : p ∣ 2 ^ m + 1) : 2 ^ (s + 1) ∣ p - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ := ds
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at z
  let x := (2 : ZMod p) ^ k
  have hx : x ^ (2 ^ s) = -1 := by
    dsimp [x]; rw [← pow_mul, Nat.mul_comm k]; exact eq_neg_of_add_eq_zero_left z
  have two : (2 : ZMod p) ≠ 0 := by
    intro h
    have div := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp div)
  have neg : (-1 : ZMod p) ≠ 1 := fun h => two (by linear_combination -h)
  have ord : orderOf x = 2 ^ (s + 1) := orderOf_eq_prime_pow (p := 2) (n := s)
    (by rw [hx]; exact neg) (by rw [pow_succ 2, pow_mul, hx]; norm_num)
  exact ord ▸ ZMod.orderOf_dvd_card_sub_one (pow_ne_zero k two)

private theorem dyadic_level {m : ℕ} (hm : 4 ∣ m)
    (hr : ∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      m % 2 ^ (r + 1) ≠ 2 ^ r) : 2 ^ 20 ∣ m := by
  have go (i : ℕ) (hi : i ≤ 18) : 2 ^ (i + 2) ∣ m := by
    induction i with
    | zero => exact hm
    | succ i ih =>
      have old := ih (by omega)
      have mem : i + 2 ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ) := by
        have lim : i ≤ 17 := by omega
        interval_cases i <;> decide
      have miss := hr _ mem
      obtain ⟨k, hk⟩ := old
      rcases Nat.even_or_odd' k with ⟨j, h|h⟩
      · refine ⟨j, ?_⟩
        rw [hk, h, show i + 1 + 2 = (i + 2) + 1 by omega, pow_succ]; ring
      · have eq : m = 2 ^ (i + 2) + (2 ^ ((i + 2) + 1)) * j := by rw [hk, h, pow_succ]; ring
        have lt : (2:ℕ) ^ (i + 2) < 2 ^ ((i + 2) + 1) := by
          rw [pow_succ 2 (i + 2)]
          have hpos : 0 < (2:ℕ) ^ (i + 2) := by positivity
          omega
        rw [eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt] at miss
        contradiction
  exact go 18 (by decide)

-- The certificates at 27 and 19 are due to @ChristFollower873461 (reduction R1).
private theorem not_dvd_27 {m : ℕ} {P : Finset ℕ} (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ r ∈ P, (r + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) : ¬ 27 ∣ m := by
  intro hd
  obtain ⟨S1, S2, _, _, _, _, _, _⟩ := facts hP (hK5 4) E
  have hD := seed_dvd hm4 (by decide : 27 % 2 = 1) hd
  have g13 : 13 ∈ P := S2 13 (by norm_num) (by decide) (by simp)
    ((by norm_num : 13 ∣ 2 ^ 54 + 1).trans hD)
  have g279073 : 279073 ∈ P := S2 279073 (by norm_num) (by decide) (by simp)
    ((by norm_num : 279073 ∣ 2 ^ 54 + 1).trans hD)
  have g139537 : 139537 ∈ P := S1 139537 (by norm_num) (by decide) (by simp)
    279073 g279073 (by norm_num)
  refine kill_sq hP E (one_dvd _) (F := {13, 139537})
    (by simp [Finset.insert_subset_iff, g13, g139537]) (c := 7) (by norm_num) (by decide) (by decide) ?_
  rw [Finset.prod_pair (by decide)]
  norm_num

private theorem not_dvd_19 {m : ℕ} {P : Finset ℕ} (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ r ∈ P, (r + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) : ¬ 19 ∣ m := by
  intro hd
  obtain ⟨_, S2, _, _, _, _, _, _⟩ := facts hP (hK5 4) E
  have hD := seed_dvd hm4 (by decide : 19 % 2 = 1) hd
  have h229 : 229 ∣ 2 ^ m + 1 := (by norm_num : 229 ∣ 2 ^ 38 + 1).trans hD
  have g457 : 457 ∈ P := S2 457 (by norm_num) (by decide) (by simp)
    ((by norm_num : 457 ∣ 2 ^ 38 + 1).trans hD)
  refine kill_sq hP E h229 (F := {457}) (by simp [g457]) (c := 229) (by norm_num) (by decide) (by decide) ?_
  rw [Finset.prod_singleton]
  norm_num

private theorem no_eighty_three {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) (he : n.factorization 5 = 4)
    (hm : padicValNat 2 n % 4 = 2) : ¬ 83 ∣ padicValNat 2 n := by
  intro hd
  obtain ⟨hP, h5, E⟩ := setup hn hs
  rw [he] at E
  obtain ⟨step, root, _, _, _, _, fixed, _⟩ := facts hP (hK5 4) E
  have div := seed_dvd hm (by decide : 83 % 2 = 1) hd
  have r997 := root 997 (by norm_num) (by decide) (by decide)
    ((show 997 ∣ 2 ^ (2 * 83) + 1 by decide).trans div)
  have r499 := step 499 (by norm_num) (by decide) (by decide) 997 r997 (by decide)
  have r313 := fixed 313 (by norm_num) (by decide) (by decide) (by decide)
  have r157 := step 157 (by norm_num) (by decide) (by decide) 313 r313 (by decide)
  have r79 := step 79 (by norm_num) (by decide) (by decide) 157 r157 (by decide)
  apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.kill_v5 hP h5 E
    ((show 5 ∣ 2 ^ (2 * 83) + 1 by decide).trans div) (F := {499, 79})
    (Finset.insert_subset_iff.mpr ⟨r499, Finset.singleton_subset_iff.mpr r79⟩)
  rw [Finset.prod_pair (by decide)]
  decide

private theorem no_eighty_nine {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) (he : n.factorization 5 = 4)
    (hm : padicValNat 2 n % 4 = 2) : ¬ 89 ∣ padicValNat 2 n := by
  intro hd
  obtain ⟨hP, _, E⟩ := setup hn hs
  rw [he] at E
  obtain ⟨step, root, _, _, _, sq, _, _⟩ := facts hP (hK5 4) E
  have div := seed_dvd hm (by decide : 89 % 2 = 1) hd
  have r1069 := root 1069 (by norm_num) (by decide) (by decide)
    ((show 1069 ∣ 2 ^ (2 * 89) + 1 by decide).trans div)
  have r107 := step 107 (by norm_num) (by decide) (by decide) 1069 r1069 (by decide)
  exact sq 3 Nat.prime_three (by decide) (by decide) 107 r107 (by decide)

private theorem small_bound {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) (he : n.factorization 5 = 4)
    (hm : padicValNat 2 n % 4 = 2) (hq : q.Prime) (hq100 : q < 100)
    (classes : q % 8 = 1 ∨ q % 8 = 3) : (padicValNat 2 n).factorization q ≤ 2 := by
  by_contra! big
  have cube := (hq.pow_dvd_iff_le_factorization (by omega : padicValNat 2 n ≠ 0)).mpr
    (show 3 ≤ (padicValNat 2 n).factorization q by omega)
  have block (t p : ℕ) (ht : Odd t) (h5 : ¬ 5 ∣ t) (htq : t ∣ q ^ 3)
      (hp : p.Prime) (hd : p ∣ (4 ^ t + 1)/5) (h3 : p % 3 ≠ 1) : False :=
    h3 (low_filter hn hs he hm ht h5 (htq.trans cube) hp hd)
  have table : ∀ i : Fin 100, i.val.Prime → (i.val % 8 = 1 ∨ i.val % 8 = 3) →
      i.val ∈ ([3, 11, 17, 19, 41, 43, 59, 67, 73, 83, 89, 97] : List ℕ) := by decide
  have mem := table ⟨q, hq100⟩ hq classes
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  obtain ⟨hP, _, E⟩ := setup hn hs
  rw [he] at E
  rcases mem with h|h|h|h|h|h|h|h|h|h|h|h <;> change q = _ at h <;> subst q
  · exact not_dvd_27 hP E hm cube
  · exact block 121 3389 (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)
  · exact block 17 137 (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)
  · exact not_dvd_19 hP E hm ((by decide : 19 ∣ 19 ^ 3).trans cube)
  · exact block 41 10169 (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)
  · exact block 43 173 (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)
  · exact block 59 1181 (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)
  · exact block 67 269 (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)
  · exact block 73 293 (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)
  · exact no_eighty_three hn hs he hm ((by decide : 83 ∣ 83 ^ 3).trans cube)
  · exact no_eighty_nine hn hs he hm ((by decide : 89 ∣ 89 ^ 3).trans cube)
  · exact block 97 389 (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

/-- The high dyadic case. All roots are one modulo 2 ^ 21, and every odd-index
quotient above a four-divisible exponent consists of primes one modulo 3·2 ^ 21. -/
def H1 : Prop := ∀ q : ℕ, q.Prime → ∃ K : ℕ, ∀ n : ℕ,
  Erdos1052.IsUnitaryPerfect n →
  (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
  let m := padicValNat 2 n
  2 ^ 20 ∣ m →
  (∀ r ∈ ({21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ), m % 2 ^ (r + 1) ≠ 2 ^ r) →
  (∀ p : ℕ, p.Prime → p ∣ 2 ^ m + 1 → p % 2097152 = 1) →
  (∀ d j p : ℕ, 4 ∣ d → Odd j → m = d * j → p.Prime → p ∣ (2 ^ m + 1)/(2 ^ d + 1) → p % 6291456 = 1) →
  m.factorization q ≤ K

/-- The twice-odd case. Only two residue classes of large primes survive.
Every odd divisor t coprime to five passes the Aurifeuillean residue test,
and every prime of its stripped binary seed is one modulo twelve. -/
def H2 : Prop := ∀ q : ℕ, q.Prime → 100 ≤ q → (q % 8 = 1 ∨ q % 8 = 3) →
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
  let m := padicValNat 2 n
  128 ≤ m → m % 4 = 2 → ¬ 25 ∣ m →
  (∀ t : ℕ, Odd t → ¬ 5 ∣ t → t ∣ m →
    (t % 8 = 1 ∨ t % 8 = 3) ∧ ∀ p : ℕ, p.Prime → p ∣ (4 ^ t + 1)/5 → p % 12 = 1) →
  m.factorization q ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R3.H3 := by
  intro high low q
  by_cases qp : q.Prime
  · obtain ⟨A, high⟩ := high q qp
    have lowbound : ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
        (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
        128 ≤ padicValNat 2 n → padicValNat 2 n % 4 = 2 → (padicValNat 2 n).factorization q ≤ B := by
      by_cases classes : q % 8 = 1 ∨ q % 8 = 3
      · by_cases size : 100 ≤ q
        · obtain ⟨B, hB⟩ := low q qp size classes
          refine ⟨B, ?_⟩
          intro n hn hs he h128 hm
          apply hB n hn hs he h128 hm (no_twentyfive hn hs he hm)
          intro t ht h5 hd
          have odd := Nat.odd_iff.mp ht
          have good : t % 8 = 1 ∨ t % 8 = 3 := by
            by_contra no
            exact bad_divisor hn hs he hm (by omega) h5 hd
          refine ⟨good, ?_⟩
          intro p hp pd
          have three := low_filter hn hs he hm ht h5 hd hp pd
          have div : p ∣ 2 ^ (2 * t) + 1 := by
            rw [pow_mul, show (2:ℕ) ^ 2 = 4 from rfl]
            have five : 5 ∣ 4 ^ t + 1 := by simpa using ht.nat_add_dvd_pow_add_pow 4 1
            exact pd.trans (Nat.div_dvd_of_dvd five)
          have p2 : p ≠ 2 := by rintro rfl; exact odd_seed (by have := ht.pos; omega) div
          have four := seed_order hp p2 (s := 1) (show 2 ^ 1 ∣ 2 * t from dvd_mul_right _ _) div
          have pos := hp.pos
          change 4 ∣ p - 1 at four
          omega
        · exact ⟨2, fun n hn hs he _ hm => small_bound hn hs he hm qp (by omega) classes⟩
      · refine ⟨1, ?_⟩
        intro n hn hs he h128 hm
        by_contra! big
        have square := (qp.pow_dvd_iff_le_factorization (by omega : padicValNat 2 n ≠ 0)).mpr
          (show 2 ≤ (padicValNat 2 n).factorization q by omega)
        rcases qp.eq_two_or_odd with h|h
        · subst q; change 4 ∣ padicValNat 2 n at square; omega
        · by_cases eq5 : q = 5
          · subst q; exact no_twentyfive hn hs he hm square
          · have hf : ¬ 5 ∣ q := fun d => eq5 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five qp).mp d).symm
            exact bad_divisor hn hs he hm (by omega) hf ((dvd_pow_self q (by decide : 2 ≠ 0)).trans square)
    obtain ⟨B, hB⟩ := lowbound
    refine ⟨max A B, ?_⟩
    intro n hn hs he hev h128 hr
    by_cases dm : 4 ∣ padicValNat 2 n
    · have lev := dyadic_level dm hr
      have roots (p : ℕ) (hp : p.Prime) (pd : p ∣ 2 ^ padicValNat 2 n + 1) : p % 2097152 = 1 := by
        have p2 : p ≠ 2 := by rintro rfl; exact odd_seed (by omega) pd
        have dvd := seed_order hp p2 lev pd
        change 2097152 ∣ p - 1 at dvd
        have pos := hp.pos
        omega
      have sublevels : ({21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ) ⊆
          {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} := by decide
      apply le_trans (high n hn hs he lev (fun r mem => hr r (sublevels mem)) roots ?_) (le_max_left _ _)
      intro d j p hd hj eqn hp pd
      rw [eqn] at pd
      have dpos : 0 < d := by
        cases d with
        | zero => simp only [Nat.zero_mul] at eqn; change padicValNat 2 n = 0 at eqn; omega
        | succ _ => omega
      have three := quotient_filter hn hs he hd hj eqn dpos hp pd
      have sub : 2 ^ d + 1 ∣ 2 ^ (d * j) + 1 := by simpa [← pow_mul] using hj.nat_add_dvd_pow_add_pow (2 ^ d) 1
      have r := roots p hp (by rw [eqn]; exact pd.trans (Nat.div_dvd_of_dvd sub))
      exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 3 2097152)).mp
        (show p ≡ 1 [MOD 3] ∧ p ≡ 1 [MOD 2097152] from ⟨three, r⟩)
    · have hm := Nat.even_iff.mp hev
      exact (hB n hn hs he h128 (by omega)).trans (le_max_right _ _)
  · exact ⟨0, fun n _ _ _ _ _ _ => by rw [Nat.factorization_eq_zero_of_not_prime _ qp]⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R3_H3_R2
