import OMAStatements.S_oeis_a071234

/-!
# Reduction R1 for oeis-a071234

Right to left (proved here): if `n > 2` and `n ≡ 2 [MOD 5]` then `m = 2n + 1 ≥ 15` ends in
the digit `5`. A number ending with the digits of `m` ends in `5`, so it is divisible by `5`;
a prime one is `5` itself, which is too short to begin with `m`.
Left to right is split into the small cases `n ≤ 2` (`H1`) and the general existence
statement for `n > 2`, `n ≢ 2 [MOD 5]` (`H2`).
-/

namespace OMA.R_oeis_a071234_R1

open OMA.S_oeis_a071234

/-- Small cases. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 2 → ∃ p : ℕ, Nat.Prime p ∧ BeginsAndEndsWith p (2 * n + 1)

/-- For `n > 2` with `n % 5 ≠ 2`, some prime begins and ends with `2n + 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n → n % 5 ≠ 2 → ∃ p : ℕ, Nat.Prime p ∧ BeginsAndEndsWith p (2 * n + 1)

theorem no_prime (n : ℕ) (hn : 2 < n) (h5 : n % 5 = 2) (p : ℕ) (hp : p.Prime)
    (hb : BeginsAndEndsWith p (2 * n + 1)) : False := by
  obtain ⟨-, hsuf⟩ := hb
  unfold msbDigits at hsuf
  rw [List.reverse_suffix] at hsuf
  rw [Nat.digits_def' (by norm_num) (by omega), Nat.digits_def' (by norm_num) hp.pos,
    List.cons_prefix_cons] at hsuf
  obtain ⟨hmod, hrest⟩ := hsuf
  have hp5 : p = 5 := by
    have h5p : 5 ∣ p := by omega
    exact ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h5p).symm
  subst hp5
  norm_num at hrest
  have h0 := Nat.digits_eq_nil_iff_eq_zero.mp hrest
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a071234.main := by
  intro h1 h2 n
  constructor
  · intro hno
    by_contra hc
    rcases Nat.lt_or_ge 2 n with hn | hn
    · exact hno (h2 n hn (fun h => hc ⟨hn, h⟩))
    · exact hno (h1 n hn)
  · rintro ⟨hn, h5⟩ ⟨p, hp, hb⟩
    exact no_prime n hn h5 p hp hb

end OMA.R_oeis_a071234_R1
