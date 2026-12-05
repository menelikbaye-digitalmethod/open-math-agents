import OMAStatements.S_oeis_a214797

/-!
# Primality in OEIS A214797

Proof of A214797 by @thehalvo. The Fibonacci generator, the period of a product,
period lifting, and the prime Frobenius calculation are adapted from the earlier
project proof of step R1.H1 of OEIS A395522.

A first occurrence at index n + 9 forces every return time greater than 8 to be at
least n + 17. Reflection gives twice the index as a lower bound for even n. Upper
bounds for common periods then leave only odd moduli with two distinct prime
factors. The norm of the Fibonacci generator restricts the local return times at
each prime power. The final cases either have a short period or an explicit earlier
occurrence.
-/

namespace A214797

open QuadraticAlgebra OMA.S_oeis_a214797

lemma endpoint {n : ℕ} (h : IsLeast (S n) (n + 10)) : n ∣ Nat.fib (n + 9) + 21 :=
  h.1.2

lemma period_bound {n P : ℕ} (h : IsLeast (S n) (n + 10)) (hP : 8 < P)
    (h0 : Nat.fib P ≡ 0 [MOD n]) (h1 : Nat.fib (P + 1) ≡ 1 [MOD n]) :
    n + 17 ≤ P := by
  obtain ⟨j, hd⟩ : ∃ j : ℕ, P = j + 8 := ⟨P - 8, by omega⟩
  subst P
  have f8 : Nat.fib (j + 8) = Nat.fib j * 13 + Nat.fib (j + 1) * 21 := Nat.fib_add j 7
  have f9 : Nat.fib (j + 8 + 1) = Nat.fib j * 21 + Nat.fib (j + 1) * 34 := Nat.fib_add j 8
  have identity : Nat.fib j + 21 * Nat.fib (j + 8 + 1) = 34 * Nat.fib (j + 8) := by
    rw [f9, f8]
    ring
  have ha : Nat.fib j + 21 ≡ Nat.fib j + 21 * Nat.fib (j + 8 + 1) [MOD n] := by
    simpa using (h1.symm.mul_left 21).add_left (Nat.fib j)
  have hb : Nat.fib j + 21 ≡ 0 [MOD n] := by
    rw [identity] at ha
    exact ha.trans (by simpa using h0.mul_left 34)
  have hk : j + 1 ∈ S n := ⟨by omega, by simpa using Nat.modEq_zero_iff_dvd.mp hb⟩
  have := h.2 hk
  omega

lemma period_fib {m t : ℕ} (h0 : Nat.fib t ≡ 0 [MOD m])
    (h1 : Nat.fib (t + 1) ≡ 1 [MOD m]) :
    Function.Periodic (fun j => Nat.fib j % m) t := by
  have steps (j : ℕ) : Nat.fib (t + j) ≡ Nat.fib j [MOD m] ∧
      Nat.fib (t + j + 1) ≡ Nat.fib (j + 1) [MOD m] := by
    induction j with
    | zero => simpa using And.intro h0 h1
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      change Nat.fib (t + j + 2) ≡ Nat.fib (j + 2) [MOD m]
      simpa only [Nat.fib_add_two] using ih.1.add ih.2
  intro j
  exact (add_comm t j ▸ (steps j).1 : Nat.fib (j + t) ≡ Nat.fib j [MOD m])

lemma four_excluded {n : ℕ} (h : IsLeast (S n) (n + 10)) : ¬ 4 ∣ n := by
  intro hn
  have d := Nat.dvd_iff_mod_eq_zero.mp (hn.trans (endpoint h))
  have per := period_fib (m := 4) (t := 6) (by decide) (by decide)
  rw [Nat.add_mod, ← per.map_mod_nat (n + 9)] at d
  have cases : (n + 9) % 6 = 1 ∨ (n + 9) % 6 = 3 ∨ (n + 9) % 6 = 5 := by omega
  rcases cases with he | he | he <;> rw [he] at d <;> revert d <;> decide

lemma five_excluded {n : ℕ} (h : IsLeast (S n) (n + 10)) : ¬ 5 ∣ n := by
  intro hn
  have h4 := four_excluded h
  have d := Nat.dvd_iff_mod_eq_zero.mp (hn.trans (endpoint h))
  have per := period_fib (m := 5) (t := 20) (by decide) (by decide)
  rw [Nat.add_mod, ← per.map_mod_nat (n + 9)] at d
  have cases : (n + 9) % 20 = 4 ∨ (n + 9) % 20 = 14 ∨ (n + 9) % 20 = 19 := by omega
  rcases cases with he | he | he <;> rw [he] at d <;> revert d <;> decide

lemma six_excluded {n : ℕ} (h : IsLeast (S n) (n + 10)) : ¬ 6 ∣ n := by
  intro hn
  have hd : 3 ∣ n := dvd_trans (by decide : 3 ∣ 6) hn
  have d := Nat.dvd_iff_mod_eq_zero.mp (hd.trans (endpoint h))
  have per := period_fib (m := 3) (t := 8) (by decide) (by decide)
  rw [Nat.add_mod, ← per.map_mod_nat (n + 9)] at d
  have cases : (n + 9) % 8 = 1 ∨ (n + 9) % 8 = 3 ∨ (n + 9) % 8 = 5 ∨ (n + 9) % 8 = 7 := by omega
  rcases cases with he | he | he | he <;> rw [he] at d <;> revert d <;> decide

lemma even_period_bound {n P : ℕ} (h : IsLeast (S n) (n + 10)) (hn : Even n)
    (hP : 8 < P) (h0 : Nat.fib P ≡ 0 [MOD n]) (h1 : Nat.fib (P + 1) ≡ 1 [MOD n]) :
    2 * (n + 9) ≤ P := by
  have lower := period_bound h hP h0 h1
  have hf0 := (ZMod.natCast_eq_natCast_iff _ _ n).2 h0
  have hf1 := (ZMod.natCast_eq_natCast_iff _ _ n).2 h1
  simp only [Nat.cast_zero, Nat.cast_one] at hf0 hf1
  have iz : (Int.fib (P : ℤ) : ZMod n) = 0 := by simpa using hf0
  have io : (Int.fib ((P : ℤ) + 1) : ZMod n) = 1 := by
    rw [show (P : ℤ) + 1 = ((P + 1 : ℕ) : ℤ) by simp, Int.fib_natCast, Int.cast_natCast]
    exact hf1
  have periodic (a : ℤ) : (Int.fib (a + P) : ZMod n) = (Int.fib a : ZMod n) := by
    rw [Int.fib_add]
    simp only [Int.cast_add, Int.cast_mul, iz, io, mul_zero, mul_one, zero_add]
  obtain ⟨j, hj⟩ : ∃ j : ℕ, P = j + (n + 9) := ⟨P - (n + 9), by omega⟩
  have shift := periodic (-((n + 9 : ℕ) : ℤ))
  have ind_eq : -((n + 9 : ℕ) : ℤ) + P = (j : ℤ) := by omega
  have even_exp : Even (n + 9 + 1) := by
    obtain ⟨b, hb⟩ := hn
    exact ⟨b + 5, by omega⟩
  have fib_reflect : (Nat.fib j : ZMod n) = (Nat.fib (n + 9) : ZMod n) := by
    rw [ind_eq, Int.fib_neg_natCast, even_exp.neg_one_pow, one_mul] at shift
    simpa using shift
  have dj : n ∣ Nat.fib j + 21 := by
    have de := (ZMod.natCast_eq_zero_iff _ _).2 (endpoint h)
    apply (ZMod.natCast_eq_zero_iff _ n).1
    push_cast at de ⊢
    rwa [fib_reflect]
  have hk : j + 1 ∈ S n := ⟨by omega, by simpa using dj⟩
  have := h.2 hk
  omega

/- The Fibonacci generator and the two Frobenius values. -/

abbrev Q (n : ℕ) := QuadraticAlgebra (ZMod n) 1 1

def w {R : Type} [CommRing R] : QuadraticAlgebra R 1 1 := ⟨0, 1⟩

lemma w_pow {R : Type} [CommRing R] (x : ℕ) :
    (w : QuadraticAlgebra R 1 1) ^ x = ⟨(Nat.fib (x + 1) : R) - (Nat.fib x : R), (Nat.fib x : R)⟩ := by
  induction x with
  | zero => ext <;> simp [Nat.fib_one]
  | succ x ih =>
    rw [pow_succ, ih]
    have h : (Nat.fib (x + 1 + 1) : R) = Nat.fib x + Nat.fib (x + 1) := by
      exact_mod_cast congrArg (fun t : ℕ => (t : R)) (Nat.fib_add_two (n := x))
    ext
    · simp [w, h]
    · simp [w]

lemma w_mul_inv {R : Type} [CommRing R] : (w : QuadraticAlgebra R 1 1) * (w - 1) = 1 := by
  ext <;> simp [w]

lemma frobenius (p : ℕ) (hp : p.Prime) (h5 : 5 < p) :
    (w : Q p) ^ p = w ∨ (w : Q p) ^ p = 1 - w := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (Q p) p := charP_of_injective_algebraMap (R := ZMod p) (A := Q p)
    (algebraMap (ZMod p) (Q p)).injective p
  have odd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two (by omega))
  have nz : ∀ k : ℕ, 0 < k → k < p → (k : ZMod p) ≠ 0 := by
    intro k k0 kp h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd k0 h) (by omega)
  have two : (2 : ZMod p) ≠ 0 := by exact_mod_cast nz 2 (by omega) (by omega)
  have five : (5 : ZMod p) ≠ 0 := by exact_mod_cast nz 5 (by omega) (by omega)
  set s : Q p := 2 * w - 1 with hs
  have ssq : s ^ 2 = 5 := by
    have ww : (w : Q p) ^ 2 = w + 1 := by
      rw [pow_two]
      ext <;> simp [w]
    rw [hs]
    linear_combination (4 : Q p) * ww
  set e : ZMod p := (5 : ZMod p) ^ ((p - 1) / 2) with he
  have e2 : e ^ 2 = 1 := by
    rw [he, ← pow_mul, show (p - 1) / 2 * 2 = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one five
  have sp : s ^ p = algebraMap (ZMod p) (Q p) e * s := by
    have k : s ^ p = s ^ (2 * ((p - 1) / 2) + 1) := congrArg (fun m => s ^ m) (by omega)
    rw [k, pow_succ, pow_mul, ssq, he, map_pow, map_ofNat]
  have frob : s ^ p = 2 * w ^ p - 1 := by
    rw [hs, sub_pow_char, one_pow, mul_pow]
    have t : (2 : Q p) ^ p = 2 := by
      have c := congrArg (algebraMap (ZMod p) (Q p)) (ZMod.pow_card (2 : ZMod p))
      rwa [map_pow, map_ofNat] at c
    rw [t]
  have cancel : ∀ a b : Q p, 2 * a = 2 * b → a = b := by
    intro a b h
    have i : algebraMap (ZMod p) (Q p) 2⁻¹ * 2 = 1 := by
      have c := congrArg (algebraMap (ZMod p) (Q p)) (inv_mul_cancel₀ two)
      rwa [map_mul, map_ofNat, map_one] at c
    have c := congrArg (fun t => algebraMap (ZMod p) (Q p) 2⁻¹ * t) h
    simpa only [← mul_assoc, i, one_mul] using c
  rcases sq_eq_one_iff.1 e2 with h | h
  · left
    rw [h, map_one, one_mul, frob, hs] at sp
    exact cancel _ _ (by linear_combination sp)
  · right
    rw [h, map_neg, map_one, neg_one_mul, frob, hs] at sp
    exact cancel _ _ (by linear_combination sp)

lemma frobenius_iterate {p : ℕ} (hp : p.Prime) (h5 : 5 < p) (e : ℕ) :
    (w : Q p) ^ (p ^ e) = w ∨ (w : Q p) ^ (p ^ e) = 1 - w := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (Q p) p := charP_of_injective_algebraMap (R := ZMod p) (A := Q p)
    (algebraMap (ZMod p) (Q p)).injective p
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, pow_mul]
    rcases ih with h | h
    · rw [h]
      exact frobenius p hp h5
    · rw [h, sub_pow_char, one_pow]
      rcases frobenius p hp h5 with hpw | hpw <;> simp [hpw]

lemma two_prime_factor {p e : ℕ} (hp : p.Prime) (h5 : 5 < p) (he : 0 < e)
    (h : IsLeast (S (2 * p ^ e)) (2 * p ^ e + 10)) : p = 11 ∨ p = 17 := by
  have d : p ∣ Nat.fib (2 * p ^ e + 9) + 21 :=
    (dvd_mul_of_dvd_right (dvd_pow_self p he.ne') 2).trans h.1.2
  have hd := (ZMod.natCast_eq_zero_iff (Nat.fib (2 * p ^ e + 9) + 21) p).2 d
  push_cast at hd
  have hw : (w : Q p) ^ (2 * p ^ e + 9) = w ^ 11 ∨
      (w : Q p) ^ (2 * p ^ e + 9) = w ^ 7 := by
    rw [pow_add, Nat.mul_comm 2, pow_mul]
    rcases frobenius_iterate hp h5 e with h1 | h1
    · left
      rw [h1, ← pow_add]
    · right
      rw [h1]
      have cancel : ((1 : Q p) - w) * w = -1 := by
        linear_combination -w_mul_inv (R := ZMod p)
      calc
        (1 - w : Q p) ^ 2 * w ^ 9 = ((1 - w) * w) ^ 2 * w ^ 7 := by ring
        _ = w ^ 7 := by rw [cancel]; ring
  have transfer (k : ℕ) (hk : (w : Q p) ^ (2 * p ^ e + 9) = w ^ k) :
      p ∣ Nat.fib k + 21 := by
    have c := congrArg QuadraticAlgebra.im hk
    simp only [w_pow] at c
    apply (ZMod.natCast_eq_zero_iff _ p).1
    push_cast
    rwa [← c]
  rcases hw with hw | hw
  · have hh : p ∣ 110 := by simpa only [show Nat.fib 11 + 21 = 110 by decide] using transfer 11 hw
    have ht : p ∣ 2 ∨ p ∣ 5 ∨ p ∣ 11 := by
      change p ∣ 2 * (5 * 11) at hh
      rwa [hp.dvd_mul, hp.dvd_mul] at hh
    rcases ht with hh | hh | hh
    · have := Nat.le_of_dvd (by decide : 0 < 2) hh
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 5) hh
      omega
    · exact Or.inl (((Nat.dvd_prime (by decide : Nat.Prime 11)).1 hh).resolve_left hp.ne_one)
  · have hh : p ∣ 34 := by simpa only [show Nat.fib 7 + 21 = 34 by decide] using transfer 7 hw
    change p ∣ 2 * 17 at hh
    rcases hp.dvd_mul.1 hh with hh | hh
    · have := Nat.le_of_dvd (by decide : 0 < 2) hh
      omega
    · exact Or.inr (((Nat.dvd_prime (by decide : Nat.Prime 17)).1 hh).resolve_left hp.ne_one)

lemma period_obstruction {n m T a : ℕ} (h : IsLeast (S n) (n + 10)) (hm : m ∣ n)
    (per : Function.Periodic (fun j => Nat.fib j % m) T) (ha : (n + 9) % T = a)
    (bad : (Nat.fib a % m + 21 % m) % m ≠ 0) : False := by
  have d := Nat.dvd_iff_mod_eq_zero.mp (hm.trans (endpoint h))
  rw [Nat.add_mod, ← per.map_mod_nat (n + 9), ha] at d
  exact bad d

lemma seventeen_power_residue (s : ℕ) : 17 ^ (s + 1) ≡ 17 [MOD 612] ∨ 17 ^ (s + 1) ≡ 289 [MOD 612] := by
  induction s with
  | zero => left; decide
  | succ s ih =>
    rw [pow_succ]
    rcases ih with ih | ih
    · exact Or.inr ((ih.mul_right 17).trans (by decide : 17 * 17 ≡ 289 [MOD 612]))
    · exact Or.inl ((ih.mul_right 17).trans (by decide : 289 * 17 ≡ 17 [MOD 612]))

lemma twice_prime_power_excluded (p e : ℕ) (hp : p.Prime) (he : 0 < e) :
    ¬ IsLeast (S (2 * p ^ e)) (2 * p ^ e + 10) := by
  intro h
  have pd := dvd_pow_self p he.ne'
  by_cases small : p ≤ 5
  · have hmin := hp.two_le
    have twoP := Nat.mul_dvd_mul_left 2 pd
    interval_cases p
    · exact four_excluded h twoP
    · exact six_excluded h twoP
    · exact (by decide : ¬ Nat.Prime 4) hp
    · exact five_excluded h (dvd_mul_of_dvd_right pd 2)
  rcases two_prime_factor hp (by omega) he h with rfl | rfl
  · cases e with
    | zero => omega
    | succ e =>
      cases e with
      | zero =>
        have early : 2 ∈ S (2 * 11 ^ 1) := ⟨by decide, by decide⟩
        have hh := h.2 early
        omega
      | succ k =>
        have mods (s : ℕ) : 11 ^ (s + 1) ≡ 11 [MOD 110] := by
          induction s with
          | zero => decide
          | succ s ih =>
            rw [pow_succ]
            exact (ih.mul_right 11).trans (by decide : 11 * 11 ≡ 11 [MOD 110])
        have idx := ((mods (k+1)).mul_left 2).add_right 9
        have divs : 11 ^ 2 ∣ 11 ^ (k+2) := pow_dvd_pow 11 (by omega)
        exact period_obstruction h (dvd_mul_of_dvd_right divs 2)
          (period_fib (m := 121) (t := 110) (by norm_num [Nat.ModEq]) (by norm_num [Nat.ModEq]))
          (a := 31) idx (by decide)
  · cases e with
    | zero => omega
    | succ e =>
      cases e with
      | zero =>
        have early : 8 ∈ S (2 * 17 ^ 1) := ⟨by decide, by decide⟩
        have hh := h.2 early
        omega
      | succ k =>
        have divs : 17 ^ 2 ∣ 17 ^ (k + 2) := pow_dvd_pow 17 (by omega)
        have per := period_fib (m := 289) (t := 612) (by norm_num [Nat.ModEq]) (by norm_num [Nat.ModEq])
        rcases seventeen_power_residue (k + 1) with hm | hm
        · exact period_obstruction h (dvd_mul_of_dvd_right divs 2) per (a := 43)
            ((hm.mul_left 2).add_right 9) (by norm_num)
        · exact period_obstruction h (dvd_mul_of_dvd_right divs 2) per (a := 587)
            ((hm.mul_left 2).add_right 9) (by norm_num)

/- Bounds for periods of prime powers and coprime products. -/

noncomputable def per (n : ℕ) : ℕ := orderOf (w : Q n)

def P (n t : ℕ) : Prop := (Nat.fib t : ZMod n) = 0 ∧ (Nat.fib (t + 1) : ZMod n) = 1

instance (n t : ℕ) : Decidable (P n t) := inferInstanceAs (Decidable (_ ∧ _))

lemma pow_one_iff (n t : ℕ) : (w : Q n) ^ t = 1 ↔ P n t := by
  rw [w_pow]
  unfold P
  constructor
  · intro h
    have h1 := congrArg QuadraticAlgebra.re h
    have h2 := congrArg QuadraticAlgebra.im h
    simp only [re_one, im_one] at h1 h2
    exact ⟨h2, by rwa [h2, sub_zero] at h1⟩
  · rintro ⟨h1, h2⟩
    ext <;> simp [h1, h2]

lemma per_dvd_iff (n t : ℕ) : per n ∣ t ↔ P n t := by
  rw [per, orderOf_dvd_iff_pow_eq_one, pow_one_iff]

lemma P_per (n : ℕ) : P n (per n) := (per_dvd_iff n _).1 dvd_rfl

lemma P_iff_nat (n t : ℕ) : P n t ↔ n ∣ Nat.fib t ∧ n ∣ Nat.fib (t + 1) - 1 := by
  have pos : 1 ≤ Nat.fib (t + 1) := Nat.fib_pos.2 (by omega)
  unfold P
  rw [ZMod.natCast_eq_zero_iff, ← Nat.modEq_iff_dvd' pos, ← ZMod.natCast_eq_natCast_iff, Nat.cast_one]
  exact and_congr_right' eq_comm

lemma per_mono {n m : ℕ} (h : n ∣ m) : per n ∣ per m := by
  rw [per_dvd_iff, P_iff_nat]
  have q := (P_iff_nat m _).1 (P_per m)
  exact ⟨h.trans q.1, h.trans q.2⟩

lemma per_lcm (a b : ℕ) : per (Nat.lcm a b) ∣ Nat.lcm (per a) (per b) := by
  rw [per_dvd_iff, P_iff_nat]
  have qa := (P_iff_nat a _).1 ((per_dvd_iff a _).1 (Nat.dvd_lcm_left (per a) (per b)))
  have qb := (P_iff_nat b _).1 ((per_dvd_iff b _).1 (Nat.dvd_lcm_right (per a) (per b)))
  exact ⟨Nat.lcm_dvd qa.1 qb.1, Nat.lcm_dvd qa.2 qb.2⟩

lemma per_coprime {a b : ℕ} (h : Nat.Coprime a b) : per (a * b) = Nat.lcm (per a) (per b) := by
  apply Nat.dvd_antisymm
  · have q := per_lcm a b
    rwa [h.lcm_eq_mul] at q
  · exact Nat.lcm_dvd (per_mono (dvd_mul_right a b)) (per_mono (dvd_mul_left b a))

lemma per_lift (p e : ℕ) (he : 1 ≤ e) : per (p ^ e) ∣ per p * p ^ (e - 1) := by
  set t := per p with ht
  have base : ((p : ℕ) : QuadraticAlgebra ℤ 1 1) ∣ (w : QuadraticAlgebra ℤ 1 1) ^ t - 1 := by
    obtain ⟨h1, h2⟩ := P_per p
    rw [← ht] at h1 h2
    have d1 : (p : ℤ) ∣ (Nat.fib t : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast h1
    have d2 : (p : ℤ) ∣ (Nat.fib (t + 1) : ℤ) - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [h2, sub_self]
    obtain ⟨x, hx⟩ := d1
    obtain ⟨y, hy⟩ := d2
    refine ⟨⟨y - x, x⟩, ?_⟩
    rw [w_pow]
    ext
    · simp
      linear_combination hy - hx
    · simp [hx]
  have lift := dvd_sub_pow_of_dvd_sub base (e - 1)
  rw [one_pow, ← pow_mul, show e - 1 + 1 = e by omega] at lift
  obtain ⟨q, hq⟩ := lift
  rw [per_dvd_iff]
  set T := t * p ^ (e - 1) with hT
  rw [w_pow, ← Nat.cast_pow] at hq
  have hM : ((p ^ e : ℕ) : ZMod (p ^ e)) = 0 := ZMod.natCast_self _
  generalize p ^ e = M at hq hM ⊢
  have h1 := congrArg QuadraticAlgebra.re hq
  have h2 := congrArg QuadraticAlgebra.im hq
  simp at h1 h2
  have f0 : (Nat.fib T : ZMod M) = 0 := by
    have c := congrArg (fun v : ℤ => (v : ZMod M)) h2
    push_cast at c
    rw [c, hM, zero_mul]
  refine ⟨f0, ?_⟩
  have c := congrArg (fun v : ℤ => (v : ZMod M)) h1
  push_cast at c
  rw [f0, sub_zero, hM, zero_mul] at c
  exact sub_eq_zero.1 c

lemma prime_period_bound (p : ℕ) (hp : p.Prime) (h5 : 5 < p) : per p ∣ p - 1 ∨ per p ∣ 2 * (p + 1) := by
  rcases frobenius p hp h5 with wp | wp
  · left
    apply orderOf_dvd_of_pow_eq_one
    have c : (w : Q p) ^ (p - 1) * w = w := by
      rw [← pow_succ, show p - 1 + 1 = p by omega, wp]
    have d := congrArg (fun t => t * ((w : Q p) - 1)) c
    simpa only [mul_assoc, w_mul_inv, mul_one] using d
  · right
    apply orderOf_dvd_of_pow_eq_one
    have m : (w : Q p) ^ (p + 1) = -1 := by
      rw [pow_succ, wp]
      linear_combination (-1 : Q p) * (w_mul_inv (R := ZMod p))
    rw [mul_comm, pow_mul, m, neg_one_sq]

lemma prime_power_quarter {p e : ℕ} (pp : p.Prime) (hp : 7 ≤ p) (he : 0 < e) :
    ∃ u : ℕ, 0 < u ∧ per (p ^ e) ∣ 4 * u ∧ 7 * u ≤ 4 * p ^ e := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  have odd := Nat.odd_iff.1 (pp.odd_of_ne_two (by omega))
  have lift := per_lift p (s+1) (by omega)
  simp only [Nat.add_sub_cancel] at lift
  have aux (d : ℕ) (hd : 0 < d) (hle : 2 * d ≤ p + 1) (hdiv : per p ∣ 4 * d) :
      ∃ u : ℕ, 0 < u ∧ per (p ^ (s + 1)) ∣ 4 * u ∧ 7 * u ≤ 4 * p ^ (s+1) := by
    refine ⟨d * p ^ s, by positivity, ?_, ?_⟩
    · simpa only [mul_assoc] using lift.trans (Nat.mul_dvd_mul hdiv (dvd_refl (p ^ s)))
    · have rel : 7 * d ≤ 4 * p := by omega
      calc
        7 * (d * p ^ s) = (7 * d) * p ^ s := by ring
        _ ≤ (4 * p) * p ^ s := Nat.mul_le_mul_right _ rel
        _ = 4 * p ^ (s + 1) := by ring
  rcases prime_period_bound p pp (by omega) with h | h
  · have eqn : 4 * ((p - 1) / 2) = (p - 1) * 2 := by omega
    apply aux ((p - 1) / 2) (by omega) (by omega)
    rw [eqn]
    exact h.trans (dvd_mul_right _ _)
  · have eqn : 4 * ((p + 1) / 2) = 2 * (p + 1) := by omega
    exact aux ((p + 1) / 2) (by omega) (by omega) (eqn ▸ h)

lemma large_prime_factor_bound (m : ℕ) (hm : 1 < m)
    (good : ∀ p : ℕ, p.Prime → p ∣ m → 7 ≤ p) :
    ∃ u : ℕ, 0 < u ∧ per m ∣ 4 * u ∧ 7 * u ≤ 4 * m ∧
      ((¬ ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ m = p ^ e) → 3 * u ≤ m) := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => omega
  | prime_pow p e pp he =>
    obtain ⟨u, hu, hd, hb⟩ := prime_power_quarter pp (good p pp (dvd_pow_self p he.ne')) he
    exact ⟨u, hu, hd, hb, fun h => (h ⟨p, e, pp, he, rfl⟩).elim⟩
  | coprime a b ha hb cop ia ib =>
    obtain ⟨u, hu, du, bu, _⟩ := ia ha (fun p pp pd => good p pp (pd.trans (dvd_mul_right _ _)))
    obtain ⟨v, hv, dv, bv, _⟩ := ib hb (fun p pp pd => good p pp (pd.trans (dvd_mul_left _ _)))
    have product_bound := Nat.mul_le_mul bu bv
    have strong : 3 * (u * v) ≤ a * b := by nlinarith only [product_bound]
    refine ⟨u * v, by positivity, ?_, by omega, fun _ => strong⟩
    rw [per_coprime cop]
    apply Nat.lcm_dvd
    · exact du.trans ⟨v, by ring⟩
    · exact dv.trans ⟨u, by ring⟩

lemma all_odd {n : ℕ} (h : IsLeast (S n) (n + 10)) : Odd n := by
  by_contra not_odd
  obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero (show n % 2 = 0 by
    rw [Nat.odd_iff] at not_odd
    omega)
  subst n
  have four := four_excluded h
  have five := five_excluded h
  have six := six_excluded h
  have hm : 1 < m := by
    by_contra! small
    interval_cases m
    · exact four (by decide)
    · have hi := h.2 (show 2 ∈ S (2 * 1) from ⟨by decide, by decide⟩)
      omega
  have good (p : ℕ) (pp : p.Prime) (pd : p ∣ m) : 7 ≤ p := by
    have lower := pp.two_le
    by_contra! small
    interval_cases p
    · exact four (Nat.mul_dvd_mul_left 2 pd)
    · exact six (Nat.mul_dvd_mul_left 2 pd)
    · exact (by decide : ¬ Nat.Prime 4) pp
    · exact five (dvd_mul_of_dvd_right pd 2)
    · exact (by decide : ¬ Nat.Prime 6) pp
  have hpow : ¬ ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ m = p ^ e := by
    rintro ⟨p, e, pp, he, rfl⟩
    exact twice_prime_power_excluded p e pp he h
  obtain ⟨u, hu, hd, _, hb⟩ := large_prime_factor_bound m hm good
  have cop : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (fun h2 => four (Nat.mul_dvd_mul_left 2 h2))
  have P2 : per 2 ∣ 3 := (per_dvd_iff 2 3).2 (by decide)
  have full : per (2*m) ∣ 12*u := by
    rw [per_coprime cop]
    apply Nat.lcm_dvd
    · exact P2.trans ⟨4*u, by ring⟩
    · exact hd.trans ⟨3, by ring⟩
  obtain ⟨f0, f1⟩ := (per_dvd_iff _ _).1 full
  have h0 : Nat.fib (12*u) ≡ 0 [MOD 2*m] := (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa using f0)
  have h1 : Nat.fib (12*u+1) ≡ 1 [MOD 2*m] := (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa using f1)
  have lower := even_period_bound h (even_two_mul m) (by omega) h0 h1
  have upper := hb hpow
  omega

/- The two local values allowed by the norm at an odd modulus. -/

lemma root_separation {p e : ℕ} (pp : p.Prime) (he : 0 < e) (hne : p ≠ 47)
    (x : ZMod (p ^ e)) (hx : (x - 34) * (x + 13) = 0) : x = 34 ∨ x = -13 := by
  let _ : NeZero (p ^ e) := ⟨pow_ne_zero _ pp.ne_zero⟩
  let f := ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)
  have nz (z : ZMod (p ^ e)) (hz : f z ≠ 0) : IsUnit z := by
    rw [← ZMod.natCast_zmod_val z]
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow pp he).2
    intro d
    apply hz
    rw [← ZMod.natCast_zmod_val z, map_natCast, ZMod.natCast_eq_zero_iff]
    exact d
  by_cases h1 : f (x - 34) = 0
  · have h2 : f (x + 13) ≠ 0 := by
      intro h2
      rw [map_sub, map_ofNat] at h1
      rw [map_add, map_ofNat] at h2
      have c : (47 : ZMod p) = 0 := by linear_combination h2 - h1
      have d : p ∣ 47 := (ZMod.natCast_eq_zero_iff 47 p).mp c
      exact hne (((Nat.dvd_prime (by decide : Nat.Prime 47)).1 d).resolve_left pp.ne_one)
    left
    exact sub_eq_zero.mp ((nz _ h2).mul_right_cancel (by simpa using hx))
  · right
    have c : x + 13 = 0 := (nz _ h1).mul_left_cancel (by simpa using hx)
    linear_combination c

lemma local_branches {n p e : ℕ} (h : IsLeast (S n) (n + 10)) (od : Odd n)
    (pp : p.Prime) (he : 0 < e) (hne : p ≠ 47) (divs : p ^ e ∣ n) :
    per (p ^ e) ∣ n + 17 ∨ per (p ^ e) ∣ 2 * (n + 1) := by
  let M := p ^ e
  let x := (w : Q M) ^ (n+9)
  have fiz : x.im = -21 := by
    have d := (ZMod.natCast_eq_zero_iff _ _).2 (divs.trans (endpoint h))
    push_cast at d
    simp only [x, w_pow]
    linear_combination d
  have nw : (w : Q M).norm = -1 := by norm_num [norm_def, w]
  have ev : Even (n + 9) := by
    obtain ⟨k, hk⟩ := od
    exact ⟨k + 5, by omega⟩
  have nn : x.norm = 1 := by change ((w : Q M) ^ (n + 9)).norm = 1; rw [map_pow, nw, ev.neg_one_pow]
  rw [norm_def, fiz] at nn
  have prod : (x.re - 34) * (x.re + 13) = 0 := by linear_combination nn
  rcases root_separation pp he hne x.re prod with v | v
  · left
    have xv : x = ⟨34, -21⟩ := by ext <;> assumption
    apply orderOf_dvd_of_pow_eq_one
    change (w : Q M) ^ (n + 9 + 8) = 1
    rw [pow_add]
    change x * w ^ 8 = 1
    rw [xv, w_pow]
    ext <;> norm_num [re_mul, im_mul]
  · right
    have xv : x = -(w : Q M) ^ 8 := by
      rw [w_pow]
      ext <;> norm_num [v, fiz]
    have unit : IsUnit (w : Q M) := isUnit_iff_exists_inv.mpr ⟨w - 1, w_mul_inv⟩
    have ew : (w : Q M) ^ (n + 1) = -1 := (unit.pow 8).mul_right_cancel (by
      rw [← pow_add, neg_one_mul]
      exact xv)
    apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm, pow_mul, ew, neg_one_sq]

lemma no_lift {n p e : ℕ} (h : IsLeast (S n) (n + 10)) (od : Odd n)
    (pp : p.Prime) (he : 0 < e) (h2 : p ≠ 2) (h17 : p ≠ 17) (h47 : p ≠ 47)
    (divs : p ^ e ∣ n) : per (p ^ e) ∣ per p := by
  have pn := (dvd_pow_self p he.ne').trans divs
  have cop : Nat.Coprime p (per (p ^ e)) := by
    apply pp.coprime_iff_not_dvd.2
    intro bad
    rcases local_branches h od pp he h47 divs with d | d
    · have x : p ∣ 17 := (Nat.dvd_add_right pn).1 (bad.trans d)
      exact h17 (((Nat.dvd_prime (by decide : Nat.Prime 17)).1 x).resolve_left pp.ne_one)
    · rcases pp.dvd_mul.1 (bad.trans d) with x | x
      · exact h2 (((Nat.dvd_prime (by decide : Nat.Prime 2)).1 x).resolve_left pp.ne_one)
      · exact pp.not_dvd_one ((Nat.dvd_add_right pn).1 x)
  exact (cop.symm.pow_right (e-1)).dvd_of_dvd_mul_right (per_lift p e he)

lemma short_return {n N : ℕ} (h : IsLeast (S n) (n + 10)) (hN : 0 < N) (d : per n ∣ N)
    (small : N ≤ n+8) : False := by
  let P := (8 / N + 1) * N
  have step : P = N * (8 / N) + N := by dsimp [P]; ring
  have hm := Nat.mod_add_div 8 N
  have hr := Nat.mod_lt 8 hN
  have hP : 8 < P := by omega
  have dp : per n ∣ P := d.trans (dvd_mul_left _ _)
  obtain ⟨f0,f1⟩ := (per_dvd_iff _ _).1 dp
  have h0 : Nat.fib P ≡ 0 [MOD n] := (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa using f0)
  have h1 : Nat.fib (P + 1) ≡ 1 [MOD n] := (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa using f1)
  have := period_bound h hP h0 h1
  omega

/- Reduction of a composite modulus to two distinct prime powers. -/

lemma broad_quarter {p e : ℕ} (pp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) (he : 0 < e) :
    ∃ u : ℕ, 0 < u ∧ per (p ^ e) ∣ 4*u ∧ 3*u ≤ 2*p^e := by
  by_cases hp3 : p = 3
  · subst p
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    have d3 : per 3 ∣ 8 := (per_dvd_iff _ _).2 (by decide)
    have lift := per_lift 3 (s+1) (by omega)
    simp only [Nat.add_sub_cancel] at lift
    refine ⟨2*3^s, by positivity, ?_, ?_⟩
    · rw [show 4 * (2 * 3 ^ s) = 8 * 3 ^ s by ring]
      exact lift.trans (Nat.mul_dvd_mul d3 (dvd_refl (3 ^ s)))
    · rw [pow_succ]
      omega
  · have large : 7 ≤ p := by
      by_contra! small
      have := pp.two_le
      interval_cases p <;> contradiction
    obtain ⟨u, hu, hd, hb⟩ := prime_power_quarter pp large he
    exact ⟨u, hu, hd, by omega⟩

lemma seventeen_power {e : ℕ} (h2 : 2 ≤ e) : ¬ IsLeast (S (17^e)) (17^e+10) := by
  intro h
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
  have dd : 17 ^ 2 ∣ 17 ^ (s+1) := pow_dvd_pow 17 h2
  have per := period_fib (m := 289) (t := 612) (by norm_num [Nat.ModEq]) (by norm_num [Nat.ModEq])
  rcases seventeen_power_residue s with hm | hm
  · exact period_obstruction h dd per (a := 26) (hm.add_right 9) (by norm_num)
  · exact period_obstruction h dd per (a := 298) (hm.add_right 9) (by norm_num)

lemma prime_power_case {p e : ℕ} (pp : p.Prime) (he : 0 < e)
    (h : IsLeast (S (p ^ e)) (p ^ e + 10)) : (p ^ e).Prime := by
  by_cases e1 : e = 1
  · simpa [e1] using pp
  have e2 : 2 ≤ e := by omega
  have odd := all_odd h
  have h2 : p ≠ 2 := by
    intro eq
    subst p
    have d : 4 ∣ 2 ^ e := pow_dvd_pow 2 e2
    exact four_excluded h d
  have h5 : p ≠ 5 := by rintro rfl; exact five_excluded h (dvd_pow_self _ he.ne')
  by_cases h17 : p = 17
  · subst p
    exact (seventeen_power e2 h).elim
  by_cases h47 : p = 47
  · subst p
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    have d : per 47 ∣ 32 := (per_dvd_iff _ _).2 (by decide)
    have lift := per_lift 47 (s+1) (by omega)
    simp only [Nat.add_sub_cancel] at lift
    exact (short_return h (N := 32*47^s) (by positivity)
      (lift.trans (Nat.mul_dvd_mul d (dvd_refl (47^s)))) (by rw [pow_succ]; omega)).elim
  have lift := no_lift h odd pp he h2 h17 h47 dvd_rfl
  obtain ⟨u, hu, hd, hb⟩ := broad_quarter (e := 1) pp h2 h5 (by decide)
  simp only [pow_one] at hd hb
  have ps : 3 ≤ p := by have := pp.two_le; omega
  have lb := Nat.pow_le_pow_right pp.pos e2
  have lb' : 3*p ≤ p^2 := by nlinarith [Nat.zero_le (p*(p-3))]
  exact (short_return h (N := 4*u) (by positivity) (lift.trans hd) (by omega)).elim

lemma compound_return {a b u v : ℕ} (cop : a.Coprime b)
    (da : per a ∣ 4*u) (db : per b ∣ 4*v) : per (a*b) ∣ 4*(u*v) := by
  rw [per_coprime cop]
  exact Nat.lcm_dvd (da.trans ⟨v, by ring⟩) (db.trans ⟨u, by ring⟩)

lemma shape {n : ℕ} (h : IsLeast (S n) (n+10)) (nc : ¬ n.Prime) :
    ∃ p q e f : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ 3 ≤ p ∧ 7 ≤ q ∧ p ≠ 5 ∧
      0 < e ∧ 0 < f ∧ n = p^e*q^f := by
  have hn : 1 < n := by
    by_contra! small
    interval_cases n
    · exact four_excluded h (by decide)
    · have := h.2 (show 2 ∈ S 1 from ⟨by decide, by decide⟩)
      omega
  let p := n.minFac
  let e := n.factorization p
  let b := n / p^e
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have pn : p ∣ n := Nat.minFac_dvd n
  have he : 0 < e := pp.factorization_pos_of_dvd (by omega) pn
  have split : p^e*b=n := Nat.ordProj_mul_ordCompl_eq_self n p
  have cop0 : Nat.Coprime p b := Nat.coprime_ordCompl pp (by omega)
  have cop := cop0.pow_left e
  have p2 : p ≠ 2 := by
    intro hp
    have od := Nat.odd_iff.1 (all_odd h)
    rw [hp] at pn
    omega
  have p5 : p ≠ 5 := by rintro eq; exact five_excluded h (eq ▸ pn)
  have hp3 : 3 ≤ p := by have := pp.two_le; omega
  have bp : 0 < b := Nat.ordCompl_pos p (by omega)
  have b1 : 1 < b := by
    by_contra! small
    have eb : b=1 := by omega
    rw [eb, mul_one] at split
    exact nc (split ▸ prime_power_case pp he (split.symm ▸ h))
  have qbig (q : ℕ) (qq : q.Prime) (qb : q ∣ b) : p < q ∧ 7 ≤ q := by
    have bn : b ∣ n := split ▸ dvd_mul_left _ _
    have qn := qb.trans bn
    have pq : p ≤ q := Nat.minFac_le_of_dvd qq.one_lt qn
    have neq : p ≠ q := by rintro rfl; exact pp.coprime_iff_not_dvd.1 cop0 qb
    have ne5 : q ≠ 5 := by rintro rfl; exact five_excluded h qn
    have q7 : 7 ≤ q := by
      by_contra! small
      interval_cases q <;> first | omega | (revert qq; decide)
    exact ⟨by omega, q7⟩
  by_cases pow : ∃ q f : ℕ, q.Prime ∧ 0 < f ∧ b = q^f
  · obtain ⟨q, f, qq, hf, eq⟩ := pow
    have qb : q ∣ b := eq ▸ dvd_pow_self q hf.ne'
    obtain ⟨pq, q7⟩ := qbig q qq qb
    exact ⟨p, q, e, f, pp, qq, pq, hp3, q7, p5, he, hf, by rw [← eq, split]⟩
  · obtain ⟨v, hv, dv, _, bv⟩ := large_prime_factor_bound b b1 (fun q pp pd => (qbig q pp pd).2)
    obtain ⟨u, hu, du, bu⟩ := broad_quarter pp p2 p5 he
    have hb := bv pow
    have hh := Nat.mul_le_mul bu hb
    have bound : 4*(u*v) ≤ n+8 := by rw [← split]; nlinarith only [hh]
    exact (short_return h (by positivity) (split ▸ compound_return cop du dv) bound).elim

/- Split and inert primes in a product of two distinct primes. -/

lemma prime_types {p : ℕ} (pp : p.Prime) (p2 : p ≠ 2) (p5 : p ≠ 5) :
    (w : Q p)^p=w ∨ (w : Q p)^(p+1) = -1 := by
  by_cases small : p ≤ 5
  · have hp : p=3 := by
      have := pp.two_le
      interval_cases p <;> first | omega | (revert pp; decide)
    subst p
    right
    rw [w_pow]
    ext <;> decide
  · rcases frobenius p pp (by omega) with f | f
    · exact Or.inl f
    · right
      rw [pow_succ, f]
      linear_combination -w_mul_inv (R := ZMod p)

lemma split_div {p : ℕ} (hp : 0 < p) (hs : (w : Q p)^p=w) : per p ∣ p-1 := by
  apply orderOf_dvd_of_pow_eq_one
  have hu : IsUnit (w : Q p) := isUnit_iff_exists_inv.mpr ⟨w-1, w_mul_inv⟩
  apply hu.mul_right_cancel
  rw [← pow_succ, show p-1+1=p by omega, hs, one_mul]

lemma mixed_pair {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (cop : a.Coprime b)
    (hs : (w : Q a)^a = w) (hi : (w : Q b)^(b+1) = -1)
    (h : IsLeast (S (a*b)) (a*b+10)) : False := by
  have z : a ∣ Nat.fib (a*b+9)+21 := (dvd_mul_right a b).trans (endpoint h)
  have f : (w : Q a)^(a*b+9) = w^(b+9) := by rw [pow_add, pow_mul, hs, pow_add]
  have c := congrArg QuadraticAlgebra.im f
  simp only [w_pow] at c
  have da : a ∣ Nat.fib (b+9)+21 := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    have hz := (ZMod.natCast_eq_zero_iff _ _).2 z
    push_cast at hz ⊢
    rwa [← c]
  have f' : (w : Q b)^(b+9) = -w^8 := by
    change (w : Q b)^(b+1+8) = -w^8
    rw [pow_add, hi, neg_one_mul]
  have c' := congrArg QuadraticAlgebra.im f'
  simp only [w_pow, im_neg] at c'
  have db : b ∣ Nat.fib (b+9)+21 := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    push_cast
    norm_num at c'
    rw [c']
    ring
  have hh := h.2 (show b+10 ∈ S (a*b) from ⟨by omega, cop.mul_dvd_of_dvd_of_dvd da db⟩)
  have := lt_mul_of_one_lt_left (by omega : 0 < b) ha
  omega

lemma inert_size {q : ℕ} (qq : q.Prime) (q3 : 3 ≤ q) (hi : (w : Q q)^(q+1) = -1) :
    per q = 2*(q+1) ∨ ∃ u : ℕ, 0 < u ∧ per q ∣ 4*u ∧ 6*u ≤ q+1 := by
  have hd : per q ∣ 2*(q+1) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm, pow_mul, hi, neg_one_sq]
  obtain ⟨s, hs⟩ := hd
  have hpos : 0 < per q := by
    by_contra! hz
    have eq : per q = 0 := by omega
    rw [eq, zero_mul] at hs
    omega
  have spos : 0 < s := by
    by_contra! hz
    have eq : s = 0 := by omega
    rw [eq, mul_zero] at hs
    omega
  by_cases s1 : s=1
  · left
    simpa [s1] using hs.symm
  have so : ¬ 2 ∣ s := by
    rintro ⟨k,hk⟩
    have d : per q ∣ q+1 := ⟨k, by rw [hk] at hs; nlinarith only [hs]⟩
    have id := orderOf_dvd_iff_pow_eq_one.1 (show orderOf (w : Q q) ∣ q+1 from d)
    rw [hi] at id
    have c := congrArg QuadraticAlgebra.re id
    simp only [re_neg, re_one] at c
    have z : (2 : ZMod q) = 0 := by linear_combination -c
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 q).1 z)
    omega
  have cop : Nat.Coprime 4 s := (Nat.prime_two.coprime_iff_not_dvd.2 so).pow_left 2
  have odd := Nat.odd_iff.1 (qq.odd_of_ne_two (by omega))
  have d4 : 4 ∣ per q := cop.dvd_of_dvd_mul_right (hs ▸ (by omega : 4 ∣ 2*(q+1)))
  obtain ⟨u, hu⟩ := d4
  have s3 : 3 ≤ s := by omega
  right
  refine ⟨u, by omega, hu ▸ dvd_refl _, ?_⟩
  rw [hu] at hs
  nlinarith only [hs, Nat.mul_le_mul_left (4*u) s3]

lemma small_partner {a q v u : ℕ} (h : IsLeast (S (a*q)) (a*q+10)) (cop : a.Coprime q)
    (hq : 1 ≤ q) (hv : 0<v) (dv : per a ∣ 4*v) (bv : 3*v ≤ 2*a)
    (hu : 0<u) (du : per q ∣ 4*u) (bu : 6*u ≤ q+1) : False := by
  have hh := Nat.mul_le_mul bv bu
  have ha := Nat.mul_le_mul_left a hq
  apply short_return h (by positivity) (compound_return cop dv du)
  nlinarith only [hh, ha]

lemma cofactor_mod {a q c : ℕ} (d : q+1 ∣ a*q+c) : a ≡ c [MOD q+1] := by
  have da : q+1 ∣ a*q+a := ⟨a, by ring⟩
  exact Nat.ModEq.add_left_cancel' (a*q) ((Nat.modEq_zero_iff_dvd.2 da).trans (Nat.modEq_zero_iff_dvd.2 d).symm)

lemma full_restriction {a q : ℕ} (h : IsLeast (S (a*q)) (a*q+10))
    (qq : q.Prime) (q47 : q ≠ 47) (full : per q=2*(q+1)) :
    a ≡ 17 [MOD q+1] ∨ a ≡ 1 [MOD q+1] := by
  have d : q^1 ∣ a*q := by simp
  have cases := local_branches h (all_odd h) qq (e:=1) (by decide) q47 d
  rw [pow_one,full] at cases
  rcases cases with d | d
  · exact Or.inl (cofactor_mod ((dvd_mul_left _ _).trans d))
  · exact Or.inr (cofactor_mod (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) d))

lemma prime_pair_17 {q : ℕ} (qq : q.Prime) (qbig : 17 < q) (hi : (w : Q q)^(q+1) = -1)
    (h : IsLeast (S (17*q)) (17*q+10)) : False := by
  have prod : (w : Q q)^(17*q+9) * w^8 = -1 := by
    rw [← pow_add, show 17*q+9+8 = (q+1)*17 by ring, pow_mul, hi]
    norm_num
  have inv : (⟨-34,21⟩ : Q q) * w^8 = -1 := by
    rw [w_pow]
    ext <;> norm_num [im_mul, re_mul]
  have unit : IsUnit (w : Q q) := isUnit_iff_exists_inv.mpr ⟨w-1, w_mul_inv⟩
  have eq := (unit.pow 8).mul_right_cancel (prod.trans inv.symm)
  have ci := congrArg QuadraticAlgebra.im eq
  simp only [w_pow] at ci
  have d := (ZMod.natCast_eq_zero_iff _ _).2 ((dvd_mul_left q 17).trans (endpoint h))
  push_cast at d
  rw [ci] at d
  have q42 : q ∣ 42 := (ZMod.natCast_eq_zero_iff 42 q).1 (by norm_num at d ⊢; exact d)
  change q ∣ 2*(3*7) at q42
  rw [qq.dvd_mul, qq.dvd_mul] at q42
  rcases q42 with hq | hq | hq
  · have := Nat.le_of_dvd (by decide : 0<2) hq; omega
  · have := Nat.le_of_dvd (by decide : 0<3) hq; omega
  · have := Nat.le_of_dvd (by decide : 0<7) hq; omega

lemma tiny_pairs {p q : ℕ} (pp : p.Prime) (qq : q.Prime) (hp : 3≤p) (pq : p<q)
    (p5 : p ≠ 5) (hq : 7≤q) (small : q≤17) (h : IsLeast (S (p*q)) (p*q+10)) : False := by
  have endp := endpoint h
  have special : ¬ IsLeast (S 39) (39+10) := by
    intro hs
    have := hs.2 (show 21 ∈ S 39 from ⟨by decide, by norm_num⟩)
    omega
  interval_cases q <;> norm_num at qq <;> interval_cases p <;>
    first | omega | (norm_num at pp <;> contradiction)

lemma prime_pair {p q : ℕ} (pp : p.Prime) (qq : q.Prime) (hp : 3≤p) (pq : p<q)
    (p5 : p ≠ 5) (q7 : 7≤q) (q47 : q ≠ 47) (h : IsLeast (S (p*q)) (p*q+10)) : False := by
  have cop : Nat.Coprime p q := (Nat.coprime_primes pp qq).2 (by omega)
  rcases prime_types pp (by omega) p5 with ps | pi <;>
    rcases prime_types qq (by omega) (by omega) with qs | qi
  · have dt : per (p*q) ∣ (p-1)*(q-1) := by
      rw [per_coprime cop]
      exact Nat.lcm_dvd ((split_div pp.pos ps).trans (dvd_mul_right _ _))
        ((split_div qq.pos qs).trans (dvd_mul_left _ _))
    exact short_return h (Nat.mul_pos (by omega) (by omega)) dt
      (by have := Nat.mul_le_mul (Nat.sub_le p 1) (Nat.sub_le q 1); omega)
  · exact mixed_pair pp.one_lt qq.one_lt cop ps qi h
  · exact mixed_pair qq.one_lt pp.one_lt cop.symm qs pi (by simpa [Nat.mul_comm] using h)
  · rcases inert_size qq (by omega) qi with full | ⟨u,hu,du,bu⟩
    · by_cases small : q ≤ 17
      · exact tiny_pairs pp qq hp pq p5 q7 small h
      rcases full_restriction h qq q47 full with c | c
      · have eq : p=17 := by
          change p%(q+1)=17%(q+1) at c
          rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at c
        subst p
        exact prime_pair_17 qq (by omega) qi h
      · change p%(q+1)=1%(q+1) at c
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at c
        omega
    · obtain ⟨v,hv,dv,bv⟩ := broad_quarter pp (by omega) p5 (e:=1) (by decide)
      simp only [pow_one] at dv bv
      exact small_partner h cop (by omega) hv dv bv hu du bu

/- Exclusion of repeated factors, including the square of seventeen. -/

lemma seventeen_lift {e n : ℕ} (he : 2 ≤ e) (h : IsLeast (S n) (n+10)) (d : 17^e ∣ n) :
    per (17^e) ∣ 612 := by
  have d289 : 289 ∣ n := (show 17^2 ∣ 17^e from pow_dvd_pow 17 he).trans d
  have no : ¬ 289 ∣ per (17^e) := by
    intro bad
    rcases local_branches h (all_odd h) (by decide : Nat.Prime 17) (by omega) (by decide) d with a | a
    · have z := bad.trans a
      omega
    · have z := bad.trans a
      omega
  have low : per 17 ∣ 36 := (per_dvd_iff _ _).2 (by decide)
  have strip (k : ℕ) (dk : k ∣ per (17^e)) (nk : ¬ 17 ∣ k) : k ∣ 36 := by
    have cop := ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 17)).2 nk).symm.pow_right (e-1)
    exact (cop.dvd_of_dvd_mul_right (dk.trans (per_lift 17 e (by omega)))).trans low
  by_cases dv : 17 ∣ per (17^e)
  · obtain ⟨k,eq⟩ := dv
    have dk : k ∣ per (17^e) := eq ▸ dvd_mul_left _ _
    have nk : ¬ 17 ∣ k := by
      intro d17
      exact no (eq ▸ Nat.mul_dvd_mul_left 17 d17)
    have hs := Nat.mul_dvd_mul_left 17 (strip k dk nk)
    rwa [← eq] at hs
  · exact (strip _ dvd_rfl dv).trans (by decide)

lemma compact_power {n p e : ℕ} (h : IsLeast (S n) (n+10)) (pp : p.Prime)
    (hp : 3≤p) (p5 : p ≠ 5) (he : 0 < e) (d : p^e ∣ n) (active : p = 47 ∨ 2 ≤ e)
    (exc : ¬(p = 17 ∧ e = 2)) :
    ∃ u : ℕ, 0<u ∧ per (p^e) ∣ 4*u ∧ 4*u ≤ p^e := by
  by_cases p47 : p=47
  · subst p
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    have ret : per 47 ∣ 32 := (per_dvd_iff _ _).2 (by decide)
    have L := per_lift 47 (s+1) (by omega)
    simp only [Nat.add_sub_cancel] at L
    refine ⟨8*47^s, by positivity, ?_, ?_⟩
    · rw [show 4 * (8 * 47 ^ s) = 32 * 47 ^ s by ring]
      exact L.trans (Nat.mul_dvd_mul ret (dvd_refl (47^s)))
    · rw [pow_succ]
      omega
  have e2 := active.resolve_left p47
  by_cases p17 : p=17
  · subst p
    have e3 : 3 ≤ e := by omega
    have lb := Nat.pow_le_pow_right (by decide : 0<17) e3
    exact ⟨153, by decide, seventeen_lift e2 h d, by norm_num at lb ⊢; omega⟩
  obtain ⟨u, hu, du, bu⟩ := broad_quarter pp (by omega) p5 (e:=1) (by decide)
  simp only [pow_one] at du bu
  have L := no_lift h (all_odd h) pp he (by omega) p17 p47 d
  have lb := Nat.pow_le_pow_right pp.pos e2
  have hr : 3*p ≤ p^2 := by nlinarith [Nat.mul_le_mul_left p hp]
  exact ⟨u, hu, L.trans du, by omega⟩

lemma partner_power {a q f : ℕ} (h : IsLeast (S (a*q^f)) (a*q^f+10)) (cop : a.Coprime (q^f))
    (qq : q.Prime) (q3 : 3 ≤ q) (q5 : q ≠ 5) (hf : 0 < f)
    (compact : ∃ u : ℕ, 0<u ∧ per a ∣ 4*u ∧ 4*u ≤ a) : False := by
  obtain ⟨u,hu,du,bu⟩ := compact
  obtain ⟨v,hv,dv,bv⟩ := broad_quarter qq (by omega) q5 hf
  have hvq : v ≤ q^f := by omega
  have bound := Nat.mul_le_mul bu hvq
  apply short_return h (by positivity) (compound_return cop du dv)
  nlinarith only [bound]

lemma square_residue {q : ℕ} (h : IsLeast (S (289*q)) (289*q+10)) : q%36 = 19 := by
  have d := Nat.dvd_iff_mod_eq_zero.mp ((dvd_mul_right 289 q).trans (endpoint h))
  have per := period_fib (m := 289) (t := 612) (by norm_num [Nat.ModEq]) (by norm_num [Nat.ModEq])
  rw [Nat.add_mod, ← per.map_mod_nat (289*q+9)] at d
  have red : (289*q+9)%612 = (289*(q%36)+9)%612 := by
    have hq := Nat.mod_add_div q 36
    have eq : 289*q+9 = (289*(q%36)+9) + 17*(q/36)*612 := by omega
    rw [eq, Nat.add_mul_mod_self_right]
  rw [red] at d
  generalize hr : q % 36 = r at d ⊢
  have hlt : r < 36 := hr ▸ Nat.mod_lt q (by decide)
  interval_cases r <;> first | rfl | norm_num at d

lemma period_of_residues {m t : ℕ} (h0 : Nat.fib t ≡ 0 [MOD m])
    (h1 : Nat.fib (t+1) ≡ 1 [MOD m]) : per m ∣ t := by
  exact (per_dvd_iff _ _).2
    ⟨by simpa using (ZMod.natCast_eq_natCast_iff _ _ _).2 h0,
     by simpa using (ZMod.natCast_eq_natCast_iff _ _ _).2 h1⟩

lemma square_split {q : ℕ} (h : IsLeast (S (289*q)) (289*q+10)) (cop : Nat.Coprime 289 q)
    (hr : q%36=19) (dq : per q ∣ q-1) : False := by
  have div289 : per 289 ∣ 612 := period_of_residues (by norm_num [Nat.ModEq]) (by norm_num [Nat.ModEq])
  have form := Nat.mod_add_div q 36
  have step : 612 ∣ 34*(q-1) := ⟨2*(q/36)+1, by omega⟩
  have d : per (289*q) ∣ 34*(q-1) := by
    rw [per_coprime cop]
    exact Nat.lcm_dvd (div289.trans step) (dq.trans (dvd_mul_left _ _))
  exact short_return h (by omega) d (by omega)

lemma square_pair {q : ℕ} (qq : q.Prime) (q3 : 3≤q) (q5 : q≠5) (q47 : q≠47)
    (cop : Nat.Coprime 289 q) (h : IsLeast (S (289*q)) (289*q+10)) : False := by
  have hr := square_residue h
  rcases prime_types qq (by omega) q5 with split | inert
  · exact square_split h cop hr (split_div qq.pos split)
  rcases inert_size qq q3 inert with full | ⟨u,hu,du,bu⟩
  · have cand := full_restriction h qq q47 full
    have dc : q+1 ∣ 272 ∨ q+1 ∣ 288 := cand.imp (fun x => x.symm.dvd') (fun x => x.symm.dvd')
    have bound : q≤287 := by
      rcases dc with dd | dd
      · have := Nat.le_of_dvd (by decide : 0<272) dd; omega
      · have := Nat.le_of_dvd (by decide : 0<288) dd; omega
    have qeq : q=271 := by
      have form := Nat.mod_add_div q 36
      have qs : q=19 ∨ q=55 ∨ q=91 ∨ q=127 ∨ q=163 ∨ q=199 ∨ q=235 ∨ q=271 := by omega
      rcases qs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | norm_num at dc
    subst q
    exact square_split h cop hr (period_of_residues (by norm_num [Nat.ModEq]) (by norm_num [Nat.ModEq]))
  · obtain ⟨v,hv,dv,bv⟩ := broad_quarter (by decide : Nat.Prime 17) (by decide) (by decide) (e:=2) (by decide)
    exact small_partner h cop (by omega) hv dv bv hu du bu

end A214797

open A214797 in
theorem OMA.solution : type_of% @OMA.S_oeis_a214797.main := by
  intro n h
  by_contra np
  obtain ⟨p,q,e,f,pp,qq,pq,hp,hq,p5,he,hf,rfl⟩ := shape h np
  have cop := (Nat.coprime_primes pp qq).2 (show p ≠ q by omega)
  have copP := (cop.pow_left e).pow_right f
  have swapH : IsLeast (OMA.S_oeis_a214797.S (q^f*p^e)) (q^f*p^e+10) := by
    simpa only [Nat.mul_comm (q^f) (p^e)] using h
  by_cases ca : (p=47 ∨ 2≤e) ∧ ¬(p=17 ∧ e=2)
  · exact partner_power h copP qq (by omega) (by omega) hf
      (compact_power h pp hp p5 he (dvd_mul_right _ _) ca.1 ca.2)
  by_cases cb : (q=47 ∨ 2≤f) ∧ ¬(q=17 ∧ f=2)
  · exact partner_power swapH copP.symm pp hp p5 he
      (compact_power swapH qq (by omega) (by omega) hf (dvd_mul_right _ _) cb.1 cb.2)
  by_cases p17 : p=17 ∧ e=2
  · obtain ⟨rfl,rfl⟩ := p17
    have f1 : f=1 := by omega
    subst f
    simp only [pow_one] at h copP
    exact square_pair qq (by omega) (by omega) (by omega) copP h
  by_cases q17 : q=17 ∧ f=2
  · obtain ⟨rfl,rfl⟩ := q17
    have e1 : e=1 := by omega
    subst e
    simp only [pow_one] at swapH copP
    exact square_pair pp hp p5 (by omega) copP.symm swapH
  have e1 : e=1 := by omega
  have f1 : f=1 := by omega
  subst e
  subst f
  simp only [pow_one] at h
  exact prime_pair pp qq hp pq p5 hq (by omega) h
