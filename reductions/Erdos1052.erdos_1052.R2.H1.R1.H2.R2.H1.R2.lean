import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2

/-!
Consider the incidence relation given by a repeated odd prime dividing the shift
of a simple odd prime. We reduce the size of its support to the largest row and
the largest induced matching. A minimum family of rows covering the support
has a private column for each row. Choosing these columns gives a diagonal
divisibility matrix, so the matching bound controls the number of rows needed.
At each private column, the unitary divisor product determines exactly how much
of its valuation must be supplied by prime powers outside the selected rows.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R2

/-- Bound the number of distinct repeated odd primes in a single shifted simple prime. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q ≠ 1)
    4 ≤ S.card → ∀ p ∈ S, (R.filter (fun q => q ∣ p + 1)).card ≤ D

/-- Bound the number of simple primes whose shifts each have a private repeated
odd prime divisor with the indicated contribution from the other prime powers. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q ≠ 1)
    4 ≤ S.card → ∀ T ⊆ S,
      (∀ p ∈ T, ∃ q ∈ R, (∀ r ∈ T, q ∣ r + 1 ↔ r = p) ∧
        n.factorization q = (p + 1).factorization q +
          ∑ r ∈ n.primeFactors \ T, (1 + r ^ n.factorization r).factorization q) → T.card ≤ M

/-- A smallest subfamily covering a union has a private element in every member. -/
theorem private_cover {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → Finset β) :
    ∃ T ⊆ S, T.biUnion f = S.biUnion f ∧
      ∀ p ∈ T, ∃ q ∈ f p, ∀ r ∈ T, q ∈ f r → r = p := by
  classical
  let covers := S.powerset.filter (fun T => T.biUnion f = S.biUnion f)
  have hfull : S ∈ covers := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by rfl), rfl⟩
  obtain ⟨T, hT, hmin⟩ := covers.exists_min_image Finset.card ⟨S, hfull⟩
  obtain ⟨hsub, heq⟩ := Finset.mem_filter.mp hT
  have hTS : T ⊆ S := Finset.mem_powerset.mp hsub
  refine ⟨T, hTS, heq, ?_⟩
  intro p hp
  by_contra! hfail
  have hcover : (T.erase p).biUnion f = S.biUnion f := by
    rw [← heq]
    apply Finset.Subset.antisymm
    · intro q hq
      obtain ⟨r, hr, hqr⟩ := Finset.mem_biUnion.mp hq
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_of_mem_erase hr, hqr⟩
    · intro q hq
      obtain ⟨r, hr, hqr⟩ := Finset.mem_biUnion.mp hq
      by_cases h : r = p
      · subst r
        obtain ⟨s, hs, hqs, hsp⟩ := hfail q hqr
        exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_erase.mpr ⟨hsp, hs⟩, hqs⟩
      · exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_erase.mpr ⟨h, hr⟩, hqr⟩
  have he : T.erase p ∈ covers := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hTS), hcover⟩
  exact (Finset.card_erase_lt_of_mem hp).not_ge (hmin _ he)

/-- At a private column, the selected donor and the complementary prime-power
sources account for the full valuation in the unitary-perfect balance. -/
theorem private_valuation {n p q : ℕ} {T : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hT : T ⊆ n.primeFactors) (he : ∀ r ∈ T, n.factorization r = 1)
    (hp : p ∈ T) (hq : q ≠ 2) (hprivate : ∀ r ∈ T, q ∣ r + 1 → r = p) :
    n.factorization q = (p + 1).factorization q +
      ∑ r ∈ n.primeFactors \ T, (1 + r ^ n.factorization r).factorization q := by
  obtain ⟨hpos, hbalance⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hbalance
  let w := fun r : ℕ => (1 + r ^ n.factorization r).factorization q
  have hsum : ∑ r ∈ n.primeFactors, w r = n.factorization q := by
    change ∑ r ∈ n.primeFactors, (1 + r ^ n.factorization r).factorization q = _
    rw [← Nat.factorization_prod_apply (fun r _ => by positivity), hbalance,
      Nat.factorization_mul (by decide : 2 ≠ 0) hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization, Finsupp.single_eq_of_ne hq, zero_add]
  have hsingle : ∑ r ∈ T, w r = w p := by
    apply Finset.sum_eq_single_of_mem p hp
    intro r hr hrp
    dsimp only [w]
    rw [he r hr, pow_one, Nat.add_comm]
    exact Nat.factorization_eq_zero_of_not_dvd (fun hd => hrp (hprivate r hr hd))
  have hsplit := Finset.sum_sdiff hT (f := w)
  rw [hsingle, hsum] at hsplit
  have hwp : w p = (p + 1).factorization q := by simp [w, he p hp, Nat.add_comm]
  rw [hwp] at hsplit
  simpa only [Nat.add_comm] using hsplit.symm

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2.H1 := by
  classical
  rintro ⟨D, hD⟩ ⟨M, hM⟩
  refine ⟨M * D, ?_⟩
  intro n hn S R hfour
  let f := fun p : ℕ => R.filter (fun q => q ∣ p + 1)
  obtain ⟨T, hTS, hcover, hprivate⟩ := private_cover S f
  have hsize : T.card ≤ M := by
    apply hM n hn hfour T hTS
    intro p hp
    obtain ⟨q, hq, huniq⟩ := hprivate p hp
    obtain ⟨hqR, hqp⟩ := Finset.mem_filter.mp hq
    have hdiag (r : ℕ) (hr : r ∈ T) : q ∣ r + 1 → r = p :=
      fun hd => huniq r hr (Finset.mem_filter.mpr ⟨hqR, hd⟩)
    refine ⟨q, hqR, fun r hr => ⟨hdiag r hr, fun h => h ▸ hqp⟩, ?_⟩
    exact private_valuation hn (fun r hr => (Finset.mem_filter.mp (hTS hr)).1)
      (fun r hr => (Finset.mem_filter.mp (hTS hr)).2.2) hp
      (Finset.mem_filter.mp hqR).2.1 hdiag
  have hsupport : R.filter (fun q => ∃ p ∈ S, q ∣ p + 1) = S.biUnion f := by
    ext q
    simp only [f, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hq, p, hp, hd⟩
      exact ⟨p, hp, hq, hd⟩
    · rintro ⟨p, hp, hq, hd⟩
      exact ⟨hq, p, hp, hd⟩
  change (R.filter (fun q => ∃ p ∈ S, q ∣ p + 1)).card ≤ M * D
  rw [hsupport, ← hcover]
  exact (Finset.card_biUnion_le_card_mul _ _ _ (fun p hp => hD n hn hfour p (hTS hp))).trans
    (Nat.mul_le_mul_right D hsize)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R2
