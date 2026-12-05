import OMAStatements.S_oeis_a204814

/-!
OEIS A204814 asks whether every even number 2n, for n > 10000,
is the sum of two Ramanujan primes. The first hypothesis asks for a pair
that passes a finite test. The second is an independent large-interval
prime-counting estimate, uniform in the possible summands.
-/

namespace OMA.R_oeis_a204814_R1

open OMA.S_oeis_a204814

/-- Find two summands whose prime-count differences stay above their
immediate predecessor values throughout the finite verification window. -/
def H1 : Prop :=
  let D := fun x : ℕ => Nat.primeCounting x - Nat.primeCounting (x / 2)
  ∀ n : ℕ, 10000 < n → ∃ p q : ℕ, 0 < p ∧ p ≤ q ∧ p + q = 2 * n ∧
    (∀ x : ℕ, p ≤ x → x ≤ n ^ 2 → D (p - 1) < D x) ∧
    (∀ x : ℕ, q ≤ x → x ≤ n ^ 2 → D (q - 1) < D x)

/-- Beyond n squared, each half-interval contains more primes than the
entire interval from 1 to the target 2n. -/
def H2 : Prop := ∀ n x : ℕ, 10000 < n → n ^ 2 < x →
  Nat.primeCounting (2 * n) < Nat.primeCounting x - Nat.primeCounting (x / 2)

theorem ramanujan_iff_above_predecessor {p : ℕ} (hp : 0 < p) :
    IsRamanujanPrime p ↔
      ∀ x : ℕ, p ≤ x → Nat.primeCounting (p - 1) - Nat.primeCounting ((p - 1) / 2) <
        Nat.primeCounting x - Nat.primeCounting (x / 2) := by
  let D := fun x : ℕ => Nat.primeCounting x - Nat.primeCounting (x / 2)
  change (∃ k : ℕ, 0 < k ∧ IsLeast {t : ℕ | ∀ x : ℕ, t ≤ x → k ≤ D x} p) ↔
    ∀ x : ℕ, p ≤ x → D (p - 1) < D x
  constructor
  · rintro ⟨k, _, hmin⟩
    have hprev : D (p - 1) < k := by
      by_contra! h
      have hm : p - 1 ∈ {t : ℕ | ∀ x : ℕ, t ≤ x → k ≤ D x} := by
        intro x hx
        by_cases hpx : p ≤ x
        · exact hmin.1 x hpx
        · have heq : x = p - 1 := by omega
          simpa [heq] using h
      have := hmin.2 hm
      omega
    intro x hx
    exact hprev.trans_le (hmin.1 x hx)
  · intro h
    refine ⟨D (p - 1) + 1, by omega, ?_, ?_⟩
    · exact fun x hx => h x hx
    · intro t ht
      by_contra! htp
      have hle : t ≤ p - 1 := by omega
      exact (Nat.not_succ_le_self _) (ht (p - 1) hle)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a204814.main := by
  intro hlocal htail n hn
  obtain ⟨p, q, hp, hpq, hsum, hleft, hright⟩ := hlocal n hn
  have extend (r : ℕ) (hr : 0 < r) (hrn : r ≤ 2 * n)
      (h : ∀ x : ℕ, r ≤ x → x ≤ n ^ 2 →
        Nat.primeCounting (r - 1) - Nat.primeCounting ((r - 1) / 2) <
          Nat.primeCounting x - Nat.primeCounting (x / 2)) : IsRamanujanPrime r := by
    apply (ramanujan_iff_above_predecessor hr).2
    intro x hrx
    by_cases hx : x ≤ n ^ 2
    · exact h x hrx hx
    · have hm : Nat.primeCounting (r - 1) ≤ Nat.primeCounting (2 * n) :=
        Nat.monotone_primeCounting (by omega)
      exact lt_of_le_of_lt ((Nat.sub_le _ _).trans hm) (htail n x hn (by omega))
  exact ⟨p, q, hpq, extend p hp (by omega) hleft, extend q (by omega) (by omega) hright, hsum⟩

end OMA.R_oeis_a204814_R1
