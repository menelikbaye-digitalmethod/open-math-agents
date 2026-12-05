import OMAStatements.S_oeis_a354074

namespace OMA.R_oeis_a354074_R1

open ArithmeticFunction

-- A prime base p for a geometric sum d divides d - 1, and
-- (p - 1) * d + 1 is a power of p. For the factors of k!, ask only
-- that every subfamily has at least as many candidate bases as factors.
-- Indexing the factors allows the same numerical factor to occur twice.
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ (r : ℕ) (d : Fin r → ℕ),
    (∀ i, 2 ≤ d i) ∧ (∏ i, d i) = k.factorial ∧
    ∀ s : Finset (Fin r), s.card ≤ (s.biUnion fun i =>
      ((d i - 1).primeFactors.filter fun p =>
        ((p - 1) * d i + 1).primeFactors = {p})).card

-- Invert the local prime-support test. A pure power on the left of
-- p ^ (a + 1) = (p - 1) * d + 1 recovers the geometric sum d.
def H2 : Prop :=
  ∀ d p : ℕ, 2 ≤ d → p ∈ (d - 1).primeFactors →
    ((p - 1) * d + 1).primeFactors = {p} →
    ∃ a : ℕ, 0 < a ∧ (∑ j ∈ Finset.range (a + 1), p ^ j) = d

lemma realize_factorial (h₁ : H1) (h₂ : H2) {k : ℕ} (hk : 3 ≤ k) :
    ∃ m : ℕ, 1 ≤ m ∧ sigma 1 m = k.factorial := by
  classical
  obtain ⟨r, d, hd, hprod, hHall⟩ := h₁ k hk
  obtain ⟨p, hinj, hmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' _).mp hHall
  have hprime (i : Fin r) : (p i).Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hmem i)).1
  have hexp (i : Fin r) := h₂ (d i) (p i) (hd i)
    (Finset.mem_filter.mp (hmem i)).1 (Finset.mem_filter.mp (hmem i)).2
  choose a _ ha using hexp
  refine ⟨∏ i, p i ^ a i, Finset.prod_pos (fun i _ => pow_pos (hprime i).pos _), ?_⟩
  calc
    sigma 1 (∏ i, p i ^ a i) = ∏ i, sigma 1 (p i ^ a i) :=
      isMultiplicative_sigma.map_prod _ _ fun i _ j _ hij =>
        Nat.coprime_pow_primes _ _ (hprime i) (hprime j) (hinj.ne hij)
    _ = ∏ i, d i := Finset.prod_congr rfl fun i _ =>
      (sigma_one_apply_prime_pow (hprime i)).trans (ha i)
    _ = k.factorial := hprod

lemma sigma_ne_two {m : ℕ} (hm : 1 ≤ m) : sigma 1 m ≠ 2 := by
  intro h
  have hle : m ≤ 2 := by
    rw [← h, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  interval_cases m
  · simp at h
  · have htwo := sigma_one_apply_prime_pow (i := 1) Nat.prime_two
    norm_num [Finset.sum_range_succ] at htwo
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a354074.main := by
  intro h₁ h₂
  ext f
  change ((∃ k : ℕ, k.factorial = f) ∧ ¬ ∃ m : ℕ, 1 ≤ m ∧ sigma 1 m = f) ↔ f = 2
  constructor
  · rintro ⟨⟨k, rfl⟩, hmiss⟩
    by_cases hk : 3 ≤ k
    · exact (hmiss (realize_factorial h₁ h₂ hk)).elim
    · interval_cases k <;> first | rfl | exact (hmiss ⟨1, by decide, by simp⟩).elim
  · rintro rfl
    exact ⟨⟨2, rfl⟩, fun ⟨m, hm, h⟩ => sigma_ne_two hm h⟩

end OMA.R_oeis_a354074_R1
