import OMAStatements.S_oeis_a059044

-- Reduction oeis-a059044.R1 of A059044: Initial primes of sets of 5 consecutive primes in arithmetic progression.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a059044_R1

private lemma locallyAdmissible {L a M : ℕ}
    (hsmall : ∀ q : ℕ, q.Prime → q ≤ L → q ∣ M)
    (hmodulus : ∀ q : ℕ, q.Prime → q ∣ M → ∀ i < L, ¬ q ∣ a + i * L.factorial) :
    ∀ q : ℕ, q.Prime → ∃ t : ℕ, ∀ i < L, ¬ q ∣ a + M * t + i * L.factorial := by
  classical
  intro q hq
  by_cases hqM : q ∣ M
  · exact ⟨0, fun i hi => by simpa using hmodulus q hq hqM i hi⟩
  have hLq : L < q := by
    exact lt_of_not_ge fun h => hqM (hsmall q hq h)
  let : Fact q.Prime := ⟨hq⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  let bad (i : ℕ) : ZMod q := -((a : ZMod q) + i * (L.factorial : ZMod q)) / M
  have hcard : ((Finset.range L).image bad).card < (Finset.univ : Finset (ZMod q)).card := by
    rw [Finset.card_univ, ZMod.card]
    exact (Finset.card_image_le.trans_eq (Finset.card_range L)).trans_lt hLq
  obtain ⟨z, -, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨z.val, ?_⟩
  intro i hi hdvd
  have hM : (M : ZMod q) ≠ 0 := fun h => hqM ((ZMod.natCast_eq_zero_iff M q).mp h)
  have heq := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
  push_cast at heq
  rw [ZMod.natCast_zmod_val] at heq
  apply hz
  apply Finset.mem_image.mpr
  refine ⟨i, Finset.mem_range.mpr hi, ?_⟩
  apply (div_eq_iff hM).mpr
  linear_combination -heq

-- The prime-count argument is adapted from @rickmanelius's reduction of Erdős 141.
private lemma countStep {p q : ℕ} (hp : p.Prime) (hpq : p < q)
    (hgap : ∀ m, p < m → m < q → ¬ m.Prime) :
    Nat.count Nat.Prime q = Nat.count Nat.Prime p + 1 := by
  have h1 : Nat.count Nat.Prime (p + 1) = Nat.count Nat.Prime p + 1 := by
    rw [Nat.count_succ, if_pos hp]
  have h2 : Nat.count Nat.Prime q = Nat.count Nat.Prime (p + 1) +
      Nat.count (fun k => Nat.Prime (p + 1 + k)) (q - (p + 1)) := by
    rw [← Nat.count_add]
    congr 1
    omega
  have h3 : Nat.count (fun k => Nat.Prime (p + 1 + k)) (q - (p + 1)) = 0 := by
    rw [Nat.count_eq_card_filter_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k hk
    rw [Finset.mem_range] at hk
    exact hgap _ (by omega) (by omega)
  rw [h2, h1, h3]

private lemma indicesOfConsecutivePrimes {p d L : ℕ} (hd : 0 < d)
    (hprime : ∀ i < L, (p + i * d).Prime)
    (hgap : ∀ i, i + 1 < L → ∀ m, p + i * d < m → m < p + (i + 1) * d → ¬ m.Prime) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ i < L,
      Nat.nth Nat.Prime (k + i - 1) = Nat.nth Nat.Prime (k - 1) + i * d := by
  have hcount : ∀ i < L, Nat.count Nat.Prime (p + i * d) = Nat.count Nat.Prime p + i := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have hlt : p + i * d < p + (i + 1) * d := by
        rw [Nat.add_mul, one_mul]
        omega
      rw [countStep (hprime i (by omega)) hlt (hgap i hi), ih (by omega)]
      omega
  refine ⟨Nat.count Nat.Prime p + 1, by omega, ?_⟩
  intro i hi
  have hp : p.Prime := by simpa using hprime 0 (by omega)
  have hindex : Nat.count Nat.Prime p + 1 + i - 1 = Nat.count Nat.Prime p + i := by omega
  have hbase : Nat.count Nat.Prime p + 1 - 1 = Nat.count Nat.Prime p := by omega
  calc
    _ = p + i * d := by
      rw [hindex, ← hcount i hi, Nat.nth_count (hprime i hi)]
    _ = _ := by rw [hbase, Nat.nth_count hp]

/-- Each non-progression offset is composite in every sufficiently large translate
of the covering residue class. -/
private lemma compositeGap {L a M t : ℕ} (hM : 0 < M) (hbase : M < a + M * t)
    (hcover : ∀ j ≤ (L - 1) * L.factorial, ¬ L.factorial ∣ j →
      ∃ q : ℕ, q.Prime ∧ q ∣ M ∧ q ∣ a + j)
    (i : ℕ) (hi : i + 1 < L) (m : ℕ)
    (hl : a + M * t + i * L.factorial < m)
    (hr : m < a + M * t + (i + 1) * L.factorial) : ¬ m.Prime := by
  let j := m - (a + M * t)
  have hjl : i * L.factorial < j := by omega
  have hjr : j < (i + 1) * L.factorial := by omega
  have hjbound : j ≤ (L - 1) * L.factorial :=
    hjr.le.trans (Nat.mul_le_mul_right _ (by omega))
  have hjoff : ¬ L.factorial ∣ j := by
    rintro ⟨k, hk⟩
    rw [Nat.mul_comm] at hk
    rcases le_or_gt k i with hki | hik
    · exact (not_le_of_gt hjl) (hk ▸ Nat.mul_le_mul_right _ hki)
    · exact (not_le_of_gt hjr) (hk ▸ Nat.mul_le_mul_right _ hik)
  obtain ⟨q, hq, hqM, hqj⟩ := hcover j hjbound hjoff
  have hm : m = (a + j) + M * t := by omega
  have hqm : q ∣ m := hm.symm ▸ dvd_add hqj (dvd_mul_of_dvd_left hqM t)
  intro hprime
  have hqle : q ≤ M := Nat.le_of_dvd hM hqM
  have hlt : q < m := by omega
  exact hlt.ne ((Nat.prime_dvd_prime_iff_eq hq hprime).mp hqm)

/-- The equally spaced linear-form case of Dickson's conjecture, with spacing `L!`.
The local condition says that no prime divides the product for every parameter. -/
def H1 : Prop :=
  ∀ L a M : ℕ, 11 ≤ L → 0 < M →
    (∀ q : ℕ, q.Prime → ∃ t : ℕ, ∀ i < L,
      ¬ q ∣ a + M * t + i * L.factorial) →
    ∃ t : ℕ, M < a + M * t ∧ ∀ i < L, (a + M * t + i * L.factorial).Prime

/-- A residue class that covers every offset between prescribed terms by a prime
divisor of the modulus and leaves the prescribed terms coprime to that modulus.
Take `a` congruent to `1` modulo `L!` and to `-j` modulo distinct primes larger
than `(L - 1) * L!` for the off-progression offsets `j`. -/
def H2 : Prop :=
  ∀ L : ℕ, 11 ≤ L → ∃ a M : ℕ, 0 < M ∧
    (∀ q : ℕ, q.Prime → q ≤ L → q ∣ M) ∧
    (∀ q : ℕ, q.Prime → q ∣ M → ∀ i < L, ¬ q ∣ a + i * L.factorial) ∧
    (∀ j ≤ (L - 1) * L.factorial, ¬ L.factorial ∣ j →
      ∃ q : ℕ, q.Prime ∧ q ∣ M ∧ q ∣ a + j)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a059044.main := by
  intro hprime hcover L
  let N := max L 11
  have hN : 11 ≤ N := le_max_right _ _
  have hLN : L ≤ N := le_max_left _ _
  obtain ⟨a, M, hM, hsmall, hlocal, hgap⟩ := hcover N hN
  obtain ⟨t, hstart, hp⟩ := hprime N a M hN hM (locallyAdmissible hsmall hlocal)
  obtain ⟨k, hk, hterms⟩ := indicesOfConsecutivePrimes (Nat.factorial_pos N) hp
    (compositeGap hM hstart hgap)
  exact ⟨k, N.factorial, hk, fun i hi => hterms i (hi.trans_le hLN)⟩

end OMA.R_oeis_a059044_R1
