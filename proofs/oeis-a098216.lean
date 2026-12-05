import OMAStatements.S_oeis_a098216
import Mathlib

open OMA.S_oeis_a098216

theorem OMA.solution : type_of% @OMA.S_oeis_a098216.main := by
  intro hg k hk hrep
  refine ⟨⟨fun ⟨p, q, hp, hq, h⟩ => ?_, fun h1 => ?_⟩, fun p q hp hq h hpq => ?_⟩
  · rintro rfl
    have := hp.two_le; have := hq.two_le; omega
  · obtain ⟨j, rfl⟩ := hk
    exact hg _ (by omega) ⟨j + 1, by ring⟩
  · have ht : (p * q).totient = (p - 1) * (q - 1) := by
      rw [Nat.totient_mul ((Nat.coprime_primes hp hq).2 hpq), Nat.totient_prime hp,
        Nat.totient_prime hq]
    have h2 := hp.two_le; have h3 := hq.two_le
    have hk' : p * q - (p * q).totient = k := by
      rw [ht]
      obtain ⟨a, rfl⟩ : ∃ a, p = a + 1 := ⟨p - 1, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b, q = b + 1 := ⟨q - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have : (a + 1) * (b + 1) = a * b + (a + b + 1) := by ring
      rw [this]; omega
    refine ⟨hk', Nat.mul_pos (by omega) (by omega), Nat.not_prime_mul (by omega) (by omega), ?_⟩
    rw [hk']; exact hrep
