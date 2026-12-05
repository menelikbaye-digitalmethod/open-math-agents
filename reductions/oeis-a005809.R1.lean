import OMAStatements.S_oeis_a005809
import Mathlib.Data.Nat.Choose.Factorization

/-!
Check n = 2 through 101 by the factorial formula. For a larger input
satisfying the congruence, Kummer's formula gives no carries in n+2n
at any prime divisor other than 3. At the prime 3 there must be exactly
one carry, whenever 3 divides n. The three hypotheses retain the odd-prime
direction and the two parity classes in the converse.
-/

namespace OMA.R_oeis_a005809_R1

open Finset

private theorem factorialCheck (n : ℕ)
    (h : ((3*n).factorial / (n.factorial * (2*n).factorial) ≡ 3 [MOD n^3]) ↔
      n.Prime ∧ n%2=1) :
    (Nat.choose (3*n) n ≡ 3 [MOD n^3]) ↔ n.Prime ∧ n%2=1 := by
  rwa [Nat.choose_eq_factorial_div_factorial (by omega), show 3*n-n=2*n by omega]

private theorem check2 (i : Fin 10) :
    (Nat.choose (3*(2+i.val)) (2+i.val) ≡ 3 [MOD (2+i.val)^3]) ↔
      (2+i.val).Prime ∧ (2+i.val)%2=1 := by
  apply factorialCheck
  revert i
  decide +kernel

private theorem check12 (i : Fin 10) :
    (Nat.choose (3*(12+i.val)) (12+i.val) ≡ 3 [MOD (12+i.val)^3]) ↔
      (12+i.val).Prime ∧ (12+i.val)%2=1 := by
  apply factorialCheck
  revert i
  decide +kernel

private theorem check22 (i : Fin 10) :
    (Nat.choose (3*(22+i.val)) (22+i.val) ≡ 3 [MOD (22+i.val)^3]) ↔
      (22+i.val).Prime ∧ (22+i.val)%2=1 := by
  apply factorialCheck
  revert i
  decide +kernel

private theorem check32 (i : Fin 10) :
    (Nat.choose (3*(32+i.val)) (32+i.val) ≡ 3 [MOD (32+i.val)^3]) ↔
      (32+i.val).Prime ∧ (32+i.val)%2=1 := by
  apply factorialCheck
  revert i
  decide +kernel

private theorem check42 (i : Fin 10) :
    (Nat.choose (3*(42+i.val)) (42+i.val) ≡ 3 [MOD (42+i.val)^3]) ↔
      (42+i.val).Prime ∧ (42+i.val)%2=1 := by
  apply factorialCheck
  revert i
  decide +kernel

private theorem check52 (i : Fin 10) :
    (Nat.choose (3*(52+i.val)) (52+i.val) ≡ 3 [MOD (52+i.val)^3]) ↔
      (52+i.val).Prime ∧ (52+i.val)%2=1 := by
  apply factorialCheck
  revert i
  decide +kernel

private theorem check62 (i : Fin 10) :
    (Nat.choose (3*(62+i.val)) (62+i.val) ≡ 3 [MOD (62+i.val)^3]) ↔
      (62+i.val).Prime ∧ (62+i.val)%2=1 := by
  apply factorialCheck
  revert i
  decide +kernel

private theorem check72 (i : Fin 10) :
    (Nat.choose (3*(72+i.val)) (72+i.val) ≡ 3 [MOD (72+i.val)^3]) ↔
      (72+i.val).Prime ∧ (72+i.val)%2=1 := by
  apply factorialCheck
  revert i
  decide +kernel

private theorem check82 (i : Fin 10) :
    (Nat.choose (3*(82+i.val)) (82+i.val) ≡ 3 [MOD (82+i.val)^3]) ↔
      (82+i.val).Prime ∧ (82+i.val)%2=1 := by
  apply factorialCheck
  revert i
  decide +kernel

private theorem check92 (i : Fin 10) :
    (Nat.choose (3*(92+i.val)) (92+i.val) ≡ 3 [MOD (92+i.val)^3]) ↔
      (92+i.val).Prime ∧ (92+i.val)%2=1 := by
  apply factorialCheck
  revert i
  decide +kernel

private theorem small (n : ℕ) (hn : 2 ≤ n) (hu : n < 102) :
    (Nat.choose (3*n) n ≡ 3 [MOD n^3]) ↔ n.Prime ∧ n%2=1 := by
  by_cases h12 : n < 12
  · let i : Fin 10 := ⟨n-2, by omega⟩
    have he : 2+i.val=n := by dsimp [i]; omega
    simpa only [he] using check2 i
  by_cases h22 : n < 22
  · let i : Fin 10 := ⟨n-12, by omega⟩
    have he : 12+i.val=n := by dsimp [i]; omega
    simpa only [he] using check12 i
  by_cases h32 : n < 32
  · let i : Fin 10 := ⟨n-22, by omega⟩
    have he : 22+i.val=n := by dsimp [i]; omega
    simpa only [he] using check22 i
  by_cases h42 : n < 42
  · let i : Fin 10 := ⟨n-32, by omega⟩
    have he : 32+i.val=n := by dsimp [i]; omega
    simpa only [he] using check32 i
  by_cases h52 : n < 52
  · let i : Fin 10 := ⟨n-42, by omega⟩
    have he : 42+i.val=n := by dsimp [i]; omega
    simpa only [he] using check42 i
  by_cases h62 : n < 62
  · let i : Fin 10 := ⟨n-52, by omega⟩
    have he : 52+i.val=n := by dsimp [i]; omega
    simpa only [he] using check52 i
  by_cases h72 : n < 72
  · let i : Fin 10 := ⟨n-62, by omega⟩
    have he : 62+i.val=n := by dsimp [i]; omega
    simpa only [he] using check62 i
  by_cases h82 : n < 82
  · let i : Fin 10 := ⟨n-72, by omega⟩
    have he : 72+i.val=n := by dsimp [i]; omega
    simpa only [he] using check72 i
  by_cases h92 : n < 92
  · let i : Fin 10 := ⟨n-82, by omega⟩
    have he : 82+i.val=n := by dsimp [i]; omega
    simpa only [he] using check82 i
  let i : Fin 10 := ⟨n-92, by omega⟩
  have he : 92+i.val=n := by dsimp [i]; omega
  simpa only [he] using check92 i

private theorem carryCount (n : ℕ) (h : Nat.choose (3*n) n ≡ 3 [MOD n^3])
    (p : ℕ) (hp : p.Prime) (hpn : p ∣ n) :
    ((Ico 1 (Nat.log p (3*n)+1)).filter (fun i => p^i ≤ n%p^i + (2*n)%p^i)).card =
      if p=3 then 1 else 0 := by
  have hc := Nat.factorization_choose hp (show n ≤ 3*n by omega)
    (Nat.lt_succ_self (Nat.log p (3*n)))
  rw [show 3*n-n=2*n by omega] at hc
  rw [← hc]
  by_cases hp3 : p=3
  · subst p
    simp only [if_true]
    have h27 : 27 ∣ n^3 := pow_dvd_pow_of_dvd hpn 3
    have h9 := h.of_dvd ((show 9 ∣ 27 by decide).trans h27)
    have h3 := h.of_dvd ((show 3 ∣ 27 by decide).trans h27)
    have h3n : 3 ∣ Nat.choose (3*n) n := by
      apply Nat.dvd_of_mod_eq_zero
      exact h3
    have h9n : ¬ 9 ∣ Nat.choose (3*n) n := by
      intro hd
      have hd0 := Nat.mod_eq_zero_of_dvd hd
      change Nat.choose (3*n) n % 9 = 3 at h9
      omega
    have hne := (Nat.choose_pos (show n ≤ 3*n by omega)).ne'
    have hprime : Nat.Prime 3 := by decide
    have hlo : 1 ≤ (Nat.choose (3*n) n).factorization 3 :=
      (hprime.pow_dvd_iff_le_factorization hne).mp (by simpa using h3n : 3^1 ∣ Nat.choose (3*n) n)
    have hhi : ¬ 2 ≤ (Nat.choose (3*n) n).factorization 3 := fun hj =>
      h9n ((hprime.pow_dvd_iff_le_factorization hne).mpr hj)
    omega
  · simp only [if_neg hp3]
    have hpmod := h.of_dvd (hpn.trans (dvd_pow_self n (by decide : (3:ℕ) ≠ 0)))
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have hp3' : p ∣ 3 :=
      Nat.modEq_zero_iff_dvd.mp (hpmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp hp3')

def H1 : Prop :=
  ∀ n : ℕ, 102 ≤ n → n.Prime → n%2=1 → Nat.choose (3*n) n ≡ 3 [MOD n^3]

def H2 : Prop :=
  ∀ n : ℕ, 102 ≤ n → n%2=0 →
    (∀ p : ℕ, p.Prime → p ∣ n →
      ((Ico 1 (Nat.log p (3*n)+1)).filter (fun i => p^i ≤ n%p^i + (2*n)%p^i)).card =
        if p=3 then 1 else 0) →
    ¬ Nat.choose (3*n) n ≡ 3 [MOD n^3]

def H3 : Prop :=
  ∀ n : ℕ, 102 ≤ n → n%2=1 →
    (∀ p : ℕ, p.Prime → p ∣ n →
      ((Ico 1 (Nat.log p (3*n)+1)).filter (fun i => p^i ≤ n%p^i + (2*n)%p^i)).card =
        if p=3 then 1 else 0) →
    (Nat.choose (3*n) n ≡ 3 [MOD n^3]) → n.Prime

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a005809.main := by
  intro h1 h2 h3 n hn
  by_cases hs : n < 102
  · exact small n (by omega) hs
  · have hn' : 102 ≤ n := by omega
    constructor
    · intro h
      rcases Nat.mod_two_eq_zero_or_one n with he | ho
      · exact (h2 n hn' he (carryCount n h) h).elim
      · exact ⟨h3 n hn' ho (carryCount n h) h,ho⟩
    · rintro ⟨hp,ho⟩
      exact h1 n hn' hp ho

end OMA.R_oeis_a005809_R1
