import OMAStatements.S_oeis_a396946
import Mathlib

namespace OMA.P_oeis_a396946

/-- Modular exponentiation by repeated squaring, with fuel; the fuel-free fallback is exact. -/
def pmf : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, e, m => a ^ e % m
  | f + 1, a, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then pmf f (a * a % m) (e / 2) m
    else a * pmf f (a * a % m) (e / 2) m % m

theorem pmf_eq (f a e m : ℕ) : pmf f a e m = a ^ e % m := by
  induction f generalizing a e with
  | zero => rfl
  | succ f ih =>
    simp only [pmf]
    split_ifs with h0 h2
    · subst h0; simp
    · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      congr 2; omega
    · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_two, ← pow_mul,
        ← pow_succ']
      congr 2; omega

/-- The computable part of a Lucas (Pratt) certificate. -/
def chk (p a : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  (L.map (fun qk => qk.1 ^ qk.2)).prod == p - 1 && pmf 64 a (p - 1) p == 1 &&
    L.all (fun qk => pmf 64 a ((p - 1) / qk.1) p != 1)

theorem pratt (p a : ℕ) (L : List (ℕ × ℕ)) (hc : chk p a L = true) (hp : 1 < p)
    (hL : ∀ qk ∈ L, qk.1.Prime) : p.Prime := by
  simp only [chk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne, ne_eq,
    pmf_eq] at hc
  obtain ⟨⟨hprod, hpow⟩, hall⟩ := hc
  have h1 : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt hp
  apply lucas_primality p (a : ZMod p)
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, hpow, Nat.cast_one]
  · intro q hq hdvd heq
    rw [← hprod] at hdvd
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    obtain ⟨qk, hqk, rfl⟩ := List.mem_map.mp hr
    have hq' : q = qk.1 := (Nat.prime_dvd_prime_iff_eq hq (hL qk hqk)).mp (hq.dvd_of_dvd_pow hqr)
    subst hq'
    apply hall qk hqk
    have h2 := (ZMod.natCast_eq_natCast_iff' (a ^ ((p - 1) / qk.1)) 1 p).mp
      (by rw [Nat.cast_pow, Nat.cast_one]; exact heq)
    rw [h1] at h2
    exact h2

/-- `5736805801` is prime: a Lucas certificate, `p - 1 = 2^3 3 5^2 11 251 3463`. -/
private lemma prime_5736805801 : Nat.Prime 5736805801 :=
  pratt 5736805801 35 [(2, 3), (3, 1), (5, 2), (11, 1), (251, 1), (3463, 1)] (by decide +kernel)
    (by norm_num) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num)

lemma disprove_a396946 :
    ¬ (∀ p : ℕ, Nat.Prime p →
        (∃ x y : ℤ, x ≠ 0 ∧ y ≠ 0 ∧ y ^ 2 = x ^ 3 + (p : ℤ) ^ 2) →
        (∃ x y : ℤ, x ≠ 0 ∧ y ≠ 0 ∧ y ^ 2 = x ^ 3 - (p : ℤ) ^ 2) →
        (∃ m : ℤ, (p : ℤ) = 4 * m ^ 2 + 1 ∨ (p : ℤ) = 12 * m ^ 2 - 1)) := by
  intro h
  have hplus : ∃ x y : ℤ, x ≠ 0 ∧ y ≠ 0 ∧ y ^ 2 = x ^ 3 + (5736805801 : ℤ) ^ 2 :=
    ⟨9415620, 29455769801, by norm_num, by norm_num, by norm_num⟩
  have hminus : ∃ x y : ℤ, x ≠ 0 ∧ y ≠ 0 ∧ y ^ 2 = x ^ 3 - (5736805801 : ℤ) ^ 2 :=
    ⟨28684029005, 4858030414791218, by norm_num, by norm_num, by norm_num⟩
  obtain ⟨m, hm | hm⟩ := h 5736805801 prime_5736805801 hplus hminus
  · norm_num at hm
    have hsq : m ^ 2 = 1434201450 := by linarith
    rcases le_or_gt 0 m with hm0 | hm0
    · by_cases hle : m ≤ 37870
      · nlinarith
      · have hge : 37871 ≤ m := by omega
        nlinarith
    · by_cases hle : -m ≤ 37870
      · nlinarith
      · have hge : 37871 ≤ -m := by omega
        nlinarith
  · norm_num at hm; omega

end OMA.P_oeis_a396946

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a396946.main) :=
  OMA.P_oeis_a396946.disprove_a396946
