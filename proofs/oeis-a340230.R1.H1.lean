import OMAReductions.R_oeis_a340230_R1
import Mathlib

/-!
The seven numbers 213536830501 + i (i < 7) have 2, 4, 8, 16, 32, 64, 128 divisors: explicit
factorizations, with the three large prime factors certified by Lucas certificates whose
modular powers are evaluated in the kernel.
-/

namespace A340230Member

private def pm (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f + 1, e => (if e % 2 = 1 then a else 1) * pm a m f (e / 2) ^ 2 % m

private theorem pm_eq (a m : ℕ) : ∀ f e, e < 2 ^ f → pm a m f e ≡ a ^ e [MOD m]
  | 0, e, h => by
    obtain rfl : e = 0 := by simpa using h
    rfl
  | f + 1, e, h => by
    have ih := pm_eq a m f (e / 2) (by rw [pow_succ] at h; omega)
    have hx : (if e % 2 = 1 then a else 1) ≡ a ^ (e % 2) [MOD m] := by
      rcases Nat.mod_two_eq_zero_or_one e with h | h <;> simp [h] <;> rfl
    rw [show a ^ e = a ^ (e % 2) * (a ^ (e / 2)) ^ 2 by
      rw [← pow_mul, ← pow_add]; congr 1; omega]
    exact (Nat.mod_modEq _ _).trans (hx.mul (ih.pow 2))

/-- Lucas primality certificate, with the modular powers evaluated by the kernel. -/
private theorem lucas (p a : ℕ) (l : List ℕ) (hl : ∀ q ∈ l, q.Prime)
    (h : 1 < p ∧ p < 2 ^ 99 ∧ l.prod ^ 99 % (p - 1) = 0 ∧ pm a p 99 (p - 1) = 1 ∧
      l.all (fun q => pm a p 99 ((p - 1) / q) ≠ 1) := by decide +kernel) : p.Prime := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  have k (e) (he : e ≤ p - 1) : (a : ZMod p) ^ e = 1 ↔ pm a p 99 e = 1 := by
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', ← pm_eq a p 99 e (by omega),
      Nat.one_mod_eq_one.mpr (by omega), show pm a p 99 e % p = pm a p 99 e from Nat.mod_mod _ _]
  refine lucas_primality p a ((k _ le_rfl).mpr h3) fun q hq hd => ?_
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp
    (hq.dvd_of_dvd_pow (hd.trans (Nat.dvd_of_mod_eq_zero h2)))
  rw [(Nat.prime_dvd_prime_iff_eq hq (hl r hr)).mp hqr, Ne, k _ (Nat.div_le_self _ _)]
  simpa using List.all_eq_true.mp h4 r hr

private theorem prime_a : Nat.Prime 213536830501 := lucas _ 6 [2, 3, 5, 7, 322807] (by norm_num)
private theorem prime_b : Nat.Prime 106768415251 := lucas _ 2 [2, 3, 5, 7, 322807] (by norm_num)
private theorem prime_c : Nat.Prime 1002520331 := lucas _ 2 [2, 5, 7, 59, 67, 3623] (by norm_num)

/-- Multiplying by a new prime factor doubles the number of divisors. -/
private theorem tau_step (p n : ℕ) (hp : p.Prime) (hn : ¬ p ∣ n) :
    (p * n).divisors.card = 2 * n.divisors.card := by
  rw [Nat.Coprime.card_divisors_mul ((Nat.Prime.coprime_iff_not_dvd hp).mpr hn), hp.divisors,
    Finset.card_pair hp.one_lt.ne]

private theorem tau_prime (p : ℕ) (hp : p.Prime) : p.divisors.card = 2 := by
  rw [hp.divisors, Finset.card_pair hp.one_lt.ne]

private theorem t0 : (213536830501 : ℕ).divisors.card = 2 := tau_prime _ prime_a

private theorem t1 : (213536830502 : ℕ).divisors.card = 4 := by
  rw [show (213536830502 : ℕ) = 2 * 106768415251 by norm_num,
    tau_step 2 _ Nat.prime_two (by norm_num), tau_prime _ prime_b]

private theorem t2 : (213536830503 : ℕ).divisors.card = 8 := by
  rw [show (213536830503 : ℕ) = 3 * (71 * 1002520331) by norm_num,
    tau_step 3 _ (by norm_num) (by norm_num), tau_step 71 _ (by norm_num) (by norm_num),
    tau_prime _ prime_c]

private theorem t3 : (213536830504 : ℕ).divisors.card = 16 := by
  have h8 : (8 : ℕ).divisors.card = 4 := by decide
  rw [show (213536830504 : ℕ) = 8 * (144961 * 184133) by norm_num,
    Nat.Coprime.card_divisors_mul (by norm_num), h8,
    tau_step 144961 _ (by norm_num) (by norm_num), tau_prime _ (by norm_num)]

private theorem t4 : (213536830505 : ℕ).divisors.card = 32 := by
  rw [show (213536830505 : ℕ) = 5 * (31 * (347 * (1277 * 3109))) by norm_num,
    tau_step 5 _ (by norm_num) (by norm_num), tau_step 31 _ (by norm_num) (by norm_num),
    tau_step 347 _ (by norm_num) (by norm_num), tau_step 1277 _ (by norm_num) (by norm_num),
    tau_prime _ (by norm_num)]

private theorem t5 : (213536830506 : ℕ).divisors.card = 64 := by
  rw [show (213536830506 : ℕ) = 2 * (3 * (23 * (53 * (503 * 58043)))) by norm_num,
    tau_step 2 _ (by norm_num) (by norm_num), tau_step 3 _ (by norm_num) (by norm_num),
    tau_step 23 _ (by norm_num) (by norm_num), tau_step 53 _ (by norm_num) (by norm_num),
    tau_step 503 _ (by norm_num) (by norm_num), tau_prime _ (by norm_num)]

private theorem t6 : (213536830507 : ℕ).divisors.card = 128 := by
  rw [show (213536830507 : ℕ) = 7 * (11 * (13 * (19 * (29 * (191 * 2027))))) by norm_num,
    tau_step 7 _ (by norm_num) (by norm_num), tau_step 11 _ (by norm_num) (by norm_num),
    tau_step 13 _ (by norm_num) (by norm_num), tau_step 19 _ (by norm_num) (by norm_num),
    tau_step 29 _ (by norm_num) (by norm_num), tau_step 191 _ (by norm_num) (by norm_num),
    tau_prime _ (by norm_num)]

theorem good : OMA.S_oeis_a340230.Good 7 213536830501 := by
  intro i hi
  rw [t0]
  interval_cases i
  · exact t0
  · exact t1
  · exact t2
  · exact t3
  · exact t4
  · exact t5
  · exact t6

end A340230Member

theorem OMA.solution : OMA.R_oeis_a340230_R1.H1 :=
  ⟨by norm_num, A340230Member.good⟩
