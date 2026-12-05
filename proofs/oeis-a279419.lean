import OMAStatements.S_oeis_a279419

/-!
Every integer of the form 2310j + 478 belongs to A284919, and its
successor belongs to A277688. In either putative triple of primes,
reduction modulo 3 forces one of the primes to be 3. The two
remaining exceptional possibilities have divisors 5, 7, or 11.
-/

namespace OMA.PrimePairs279419

private lemma prime_mod {p q : ℕ} (hp : p.Prime) (hq : 1 < q) :
    q ∣ p → p = q := fun h => ((Nat.dvd_prime hp).mp h).resolve_left (by omega) |>.symm

theorem member (j : ℕ) :
    OMA.S_oeis_a279419.InA284919 (2310*j + 478) ∧
    OMA.S_oeis_a279419.InA277688 (2310*j + 479) := by
  constructor
  · refine ⟨⟨1155*j + 239, by omega⟩, ?_⟩
    rintro ⟨p, hlt, hp, hm, ha⟩
    have h₁ := prime_mod hp (q := 3) (by decide)
    have h₂ := prime_mod hm (q := 3) (by decide)
    have h₃ := prime_mod ha (q := 3) (by decide)
    have h₄ := prime_mod hp (q := 5) (by decide)
    have h₅ := prime_mod hm (q := 5) (by decide)
    omega
  · refine ⟨⟨1155*j + 239, by omega⟩, ?_⟩
    rintro ⟨p, hlt, hp, hm, ha⟩
    have h₁ := prime_mod hp (q := 3) (by decide)
    have h₂ := prime_mod hm (q := 3) (by decide)
    have h₃ := prime_mod ha (q := 3) (by decide)
    have h₄ := prime_mod hp (q := 7) (by decide)
    have h₅ := prime_mod hm (q := 11) (by decide)
    have hcases : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases hcases with h | h | h <;> omega

end OMA.PrimePairs279419

theorem OMA.solution : type_of% @OMA.S_oeis_a279419.main := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨he, ho⟩ := OMA.PrimePairs279419.member N
  exact ⟨2310 * N + 478, ⟨he, Or.inr ho⟩, by omega⟩
