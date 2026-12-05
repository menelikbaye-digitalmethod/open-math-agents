import OMAStatements.S_oeis_a351888

-- Reduction oeis-a351888.R1 of A351888: Number of spanning trees of the graph acquired by placing a vertex in each of the n^2 cells of a triangle of size n in a triangula
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Why the largest primes appear squared: `a n` is a near-square. By the matrix-tree theorem `a n` is the
product of the nonzero Laplacian eigenvalues divided by `n²`. The rotation by 120° of the triangle
splits the Laplacian into the invariant part and two complex-conjugate parts; a reflection of the
triangle swaps the two, so their determinants are one and the same integer and their product is a
perfect square. Exact computation (matrix-tree theorem,
python-flint) shows that for every `n ≤ 30` the part of `a n` coprime to `6n` is a perfect square,
i.e. every prime `p ∤ 6n` divides `a n` to an even power. `H1` asks this only for the primes
`p > max(3, n)`. The remaining content is that `a n` eventually has at least `k` prime factors above
`n` (`H2`); those are then the `k` largest ones, hence squared.
-/

namespace OMA.R_oeis_a351888_R1

/-- The near-square structure: every prime `p > max(3, n)` divides `a n` to an even power. -/
def H1 : Prop :=
  ∀ n p : ℕ, p.Prime → 3 < p → n < p → Even ((OMA.S_oeis_a351888.a n).factorization p)

/-- For every `k`, eventually `a n` has at least `k` prime factors larger than `n`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N < n →
    k ≤ ((OMA.S_oeis_a351888.a n).primeFactors.filter (fun p => n < p)).card

/-- The `k` largest prime factors are all above `n` once at least `k` prime factors are. -/
lemma top_above (A n k : ℕ) (hT : k ≤ (A.primeFactors.filter (fun p => n < p)).card)
    (S : Finset ℕ) (hcard : S.card = k)
    (htop : ∀ p ∈ S, ∀ q ∈ A.primeFactors \ S, q < p) : ∀ p ∈ S, n < p := by
  intro p hp
  rcases Nat.lt_or_ge n p with h | hle
  · exact h
  exfalso
  set T := A.primeFactors.filter (fun p => n < p) with hTdef
  have hpT : p ∉ T := by
    rw [hTdef, Finset.mem_filter]
    omega
  obtain ⟨q, hqT, hqS⟩ : ∃ q ∈ T, q ∉ S := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    have hsub : T ⊆ S.erase p := by
      intro q hq
      exact Finset.mem_erase.2 ⟨fun h => hpT (h ▸ hq), hcon q hq⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hp, hcard] at this
    have hk : 0 < k := by
      rw [← hcard]; exact Finset.card_pos.2 ⟨p, hp⟩
    omega
  rw [hTdef, Finset.mem_filter] at hqT
  have := htop p hp q (Finset.mem_sdiff.2 ⟨hqT.1, hqS⟩)
  omega

/-- Squares of distinct primes that each divide `A` have their product dividing `A`. -/
lemma prod_sq_dvd (A : ℕ) (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime) (h : ∀ p ∈ S, p ^ 2 ∣ A) :
    ∏ p ∈ S, p ^ 2 ∣ A := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
    · apply Nat.Coprime.prod_right
      intro q hq
      exact Nat.Coprime.pow 2 2 ((Nat.coprime_primes (hp a (Finset.mem_insert_self a s))
        (hp q (Finset.mem_insert_of_mem hq))).2 (fun hq' => ha (hq' ▸ hq)))
    · exact h a (Finset.mem_insert_self a s)
    · exact ih (fun p hp' => hp p (Finset.mem_insert_of_mem hp'))
        (fun p hp' => h p (Finset.mem_insert_of_mem hp'))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a351888.main := by
  intro h1 h2 k
  obtain ⟨N, hN⟩ := h2 k
  refine ⟨max N 3, fun n hn S hS hcard htop => ?_⟩
  have hn3 : 3 < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hbig := top_above _ n k (hN n (lt_of_le_of_lt (le_max_left _ _) hn)) S hcard htop
  have hsq : ∀ p ∈ S, p ^ 2 ∣ OMA.S_oeis_a351888.a n := by
    intro p hp
    have hmem := hS hp
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hmem
    have hpdvd : p ∣ OMA.S_oeis_a351888.a n := Nat.dvd_of_mem_primeFactors hmem
    have hne : OMA.S_oeis_a351888.a n ≠ 0 := (Nat.mem_primeFactors.1 hmem).2.2
    have hpn : n < p := hbig p hp
    obtain ⟨r, hr⟩ := h1 n p hpprime (by omega) hpn
    have hpos : 0 < (OMA.S_oeis_a351888.a n).factorization p :=
      hpprime.factorization_pos_of_dvd hne hpdvd
    exact (hpprime.pow_dvd_iff_le_factorization hne).2 (by omega)
  rw [← Finset.prod_pow]
  exact prod_sq_dvd _ S (fun p hp => Nat.prime_of_mem_primeFactors (hS hp)) hsq

end OMA.R_oeis_a351888_R1
