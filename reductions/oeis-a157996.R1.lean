import OMAStatements.S_oeis_a157996

/-!
# Reduction of OEIS A157996

`OMA.S_oeis_a157996.main` says that `q` is a prime of the form `1 + p₁ + p₂`, where `p₁ < p₂` are
primes with `p₂ - p₁ > 2` and a prime strictly between them, if and only if `q = 11` or `q` is a prime
at least 17.

All the difficulty sits in the `←` direction. It is split into the two genuine pieces `H1` and `H2`:

* `H1` is the Goldbach-type core: every prime `q ≥ 17` is `1 + p₁ + p₂` for primes `p₁ < p₂` with
  `p₂ - p₁ > 2`. In particular every even number `q - 1` with `q` prime is a sum of two primes, which
  is open.
* `H2` upgrades such a representation to one that also has a prime strictly between `p₁` and `p₂`; it
  is the only place the "nonconsecutive" condition of the entry is used.

What is proved here:

* `p₁ = 2` cannot occur, because then `q = 3 + p₂` is even while `q > 2`;
* hence `p₁` is odd, so `p₂ ≥ 7` and `q ≥ 11`;
* `q = 13` cannot occur: `p₁ + p₂ = 12` with `p₁ + 2 < p₂` forces `p₁ ≤ 4`, so `p₁ = 3` and then
  `p₂ = 9` is not prime;
* `11 = 1 + 3 + 7` with `5` between `3` and `7` is a term.
-/

namespace OMA.R_oeis_a157996_R1

open OMA.S_oeis_a157996

/-- Goldbach-type core: every prime `q ≥ 17` is `1 + p₁ + p₂` for primes `p₁ < p₂` with
`p₂ - p₁ > 2`. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 17 ≤ q →
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂

/-- Any representation `q = 1 + p₁ + p₂` with `p₁ + 2 < p₂` can be chosen so that a prime lies
strictly between `p₁` and `p₂`. -/
def H2 : Prop :=
  ∀ q : ℕ, (∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂) →
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧
      (∃ r : ℕ, r.Prime ∧ p₁ < r ∧ r < p₂) ∧ q = 1 + p₁ + p₂

theorem not_prime_4 : ¬ (4 : ℕ).Prime := by decide
theorem not_prime_6 : ¬ (6 : ℕ).Prime := by decide
theorem not_prime_9 : ¬ (9 : ℕ).Prime := by decide
theorem prime_11 : (11 : ℕ).Prime := by decide
theorem prime_3 : (3 : ℕ).Prime := by decide
theorem prime_7 : (7 : ℕ).Prime := by decide
theorem prime_5 : (5 : ℕ).Prime := by decide

/-- `p₁ = 2` cannot occur: then `q = 3 + p₂` is even, while `q` is a prime equal to `3 + p₂ > 2`. -/
theorem p1_ne_two {p₁ p₂ q : ℕ} (hp₂ : p₂.Prime) (hlt : p₁ + 2 < p₂)
    (hq : q.Prime) (h : q = 1 + p₁ + p₂) : p₁ ≠ 2 := by
  intro e
  subst e
  have h5 : 5 ≤ p₂ := by omega
  have hq3 : q = 3 + p₂ := by omega
  have hmod : p₂ % 2 = 1 := (hp₂.eq_two_or_odd).resolve_left (by omega)
  have hd : 2 ∣ q := by omega
  rcases hq.eq_one_or_self_of_dvd 2 hd with hc | hc
  · omega
  · omega

/-- The two components of `IsTerm q`, spelled out so that no step has to pattern match on `IsTerm`. -/
theorem prime_of {q : ℕ} (hq : IsTerm q) : q.Prime := hq.1

theorem repr_of {q : ℕ} (hq : IsTerm q) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧
      (∃ r : ℕ, r.Prime ∧ p₁ < r ∧ r < p₂) ∧ q = 1 + p₁ + p₂ := hq.2

/-- The elementary part: a term is at least `11` and is never `13`. -/
theorem term_bounds {q p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hlt : p₁ + 2 < p₂)
    (hq : q.Prime) (heq : q = 1 + p₁ + p₂) : 11 ≤ q ∧ q ≠ 13 := by
  have h2 : p₁ ≠ 2 := p1_ne_two hp₂ hlt hq heq
  have htp₁ : 2 ≤ p₁ := Nat.Prime.two_le hp₁
  have h3 : 3 ≤ p₁ := by omega
  have h7 : 7 ≤ p₂ := by
    by_contra hc
    have h6 : p₂ = 6 := by omega
    rw [h6] at hp₂
    exact not_prime_6 hp₂
  refine ⟨by omega, ?_⟩
  intro h13
  have hsum : p₁ + p₂ = 12 := by omega
  have h5 : p₁ ≤ 4 := by omega
  have h14 : p₁ ≠ 4 := by
    intro e
    rw [e] at hp₁
    exact not_prime_4 hp₁
  have h9 : p₂ = 9 := by omega
  rw [h9] at hp₂
  exact not_prime_9 hp₂

/-- The prime `5` lies strictly between `3` and `7`. -/
theorem between_3_7 : ∃ r : ℕ, r.Prime ∧ 3 < r ∧ r < 7 :=
  Exists.intro 5 (And.intro prime_5 (And.intro (by omega : (3 : ℕ) < 5) (by omega : (5 : ℕ) < 7)))

/-- `11 = 1 + 3 + 7` realises the entry with `5` strictly between `3` and `7`. -/
theorem term_11_exists : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧
    (∃ r : ℕ, r.Prime ∧ p₁ < r ∧ r < p₂) ∧ 11 = 1 + p₁ + p₂ :=
  Exists.intro 3
    (Exists.intro 7
      (And.intro prime_3
        (And.intro prime_7
          (And.intro (by omega : (3 : ℕ) + 2 < 7)
            (And.intro between_3_7 (by omega : (11 : ℕ) = 1 + 3 + 7))))))

/-- `11` is a term. -/
theorem is_11 : IsTerm 11 := And.intro prime_11 term_11_exists

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a157996.main := by
  intro h1 h2 q
  constructor
  · intro hq
    have hp := prime_of hq
    refine Exists.elim (repr_of hq) (fun p₁ k1 => Exists.elim k1 (fun p₂ k2 => ?_))
    have hp₁ : p₁.Prime := k2.1
    have hp₂ : p₂.Prime := k2.2.1
    have hlt : p₁ + 2 < p₂ := k2.2.2.1
    have heq : q = 1 + p₁ + p₂ := k2.2.2.2.2
    obtain ⟨hge, h13⟩ := term_bounds hp₁ hp₂ hlt hp heq
    by_cases h11 : q = 11
    · exact Or.inl h11
    · right
      refine ⟨hp, ?_⟩
      by_contra hc
      have hle : q ≤ 16 := by omega
      have h12 : q ≠ 12 := fun he => (by decide : ¬ (12 : ℕ).Prime) (he ▸ hp)
      have h14 : q ≠ 14 := fun he => (by decide : ¬ (14 : ℕ).Prime) (he ▸ hp)
      have h15 : q ≠ 15 := fun he => (by decide : ¬ (15 : ℕ).Prime) (he ▸ hp)
      have h16 : q ≠ 16 := fun he => (by decide : ¬ (16 : ℕ).Prime) (he ▸ hp)
      omega
  · intro hq
    rcases hq with rfl | ⟨hp, hge⟩
    · exact is_11
    · exact ⟨hp, h2 q (h1 q hp hge)⟩

end OMA.R_oeis_a157996_R1
