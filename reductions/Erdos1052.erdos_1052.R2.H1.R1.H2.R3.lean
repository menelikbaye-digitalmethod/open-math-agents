import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1

/-! Split the simple-shift bound into the size of one contribution and the
number of donors to a fixed prime of the repeated odd core. The count bound
can depend on the recipient prime; it need not be uniform in that prime. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3

/-- Bound what any single simple prime can supply to the repeated odd core. -/
def H1 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    4 ≤ S.card → ∀ p ∈ S, Nat.gcd c (p + 1) ≤ M

/-- For a fixed prime q of the core, bound the number of simple primes
congruent to -1 modulo q. This asks for no bound on their sizes. -/
def H2 : Prop :=
  ∀ q : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    4 ≤ S.card → q.Prime → q ∣ c → (S.filter (fun p => q ∣ p + 1)).card ≤ K

/-- Conversely, counting donors does not demand more than controlling the
original gcd: k donors to q force the entire power q^k into that gcd. -/
theorem donor_power {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    q ∈ R → q ^ (S.filter (fun p => q ∣ p + 1)).card ∣
      Nat.gcd (∏ p ∈ R, p ^ n.factorization p) (∏ p ∈ S, (p + 1)) := by
  classical
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  change q ∈ R → q ^ (S.filter (fun p => q ∣ p + 1)).card ∣
    Nat.gcd (∏ p ∈ R, p ^ n.factorization p) (∏ p ∈ S, (p + 1))
  intro hqR
  have hqm := Finset.mem_filter.mp hqR
  have hq := Nat.prime_of_mem_primeFactors hqm.1
  let D := S.filter (fun p => q ∣ p + 1)
  have hD : q ^ D.card ∣ ∏ p ∈ S, (p + 1) := by
    calc
      q ^ D.card = ∏ _p ∈ D, q := (Finset.prod_const _).symm
      _ ∣ ∏ p ∈ D, (p + 1) :=
        Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => (Finset.mem_filter.mp hp).2)
      _ ∣ _ := Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  obtain ⟨hnpos, hbalance⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne'] at hbalance
  have htotal : (∏ p ∈ S, (p + 1)) ∣ 2 * n := by
    rw [← hbalance]
    calc
      (∏ p ∈ S, (p + 1)) = ∏ p ∈ S, (1 + p ^ n.factorization p) := by
        apply Finset.prod_congr rfl
        intro p hp
        simp [(Finset.mem_filter.mp hp).2.2, Nat.add_comm]
      _ ∣ _ := Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  have hbound := (hq.pow_dvd_iff_le_factorization (by positivity : 2 * n ≠ 0)).mp
    (hD.trans htotal)
  rw [Nat.factorization_mul (by decide) hnpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_eq_of_ne hqm.2.1, zero_add] at hbound
  exact Nat.dvd_gcd ((pow_dvd_pow q hbound).trans
    (Finset.dvd_prod_of_mem (fun p => p ^ n.factorization p) hqR)) hD

theorem gcd_shifts_dvd (c : ℕ) (S : Finset ℕ) :
    Nat.gcd c (∏ p ∈ S, (p + 1)) ∣ ∏ p ∈ S, Nat.gcd c (p + 1) := by
  induction S using Finset.induction with
  | empty => simp
  | insert p S hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp]
    exact (gcd_mul_dvd_mul_gcd c _ _).trans (mul_dvd_mul_left _ ih)

theorem bound_from_fibers (c M : ℕ) (S : Finset ℕ) (K : ℕ → ℕ)
    (hsize : ∀ p ∈ S, Nat.gcd c (p + 1) ≤ M)
    (hcount : ∀ q : ℕ, q.Prime → q ∣ c → (S.filter (fun p => q ∣ p + 1)).card ≤ K q) :
    Nat.gcd c (∏ p ∈ S, (p + 1)) ≤ ∏ d ∈ Finset.Icc 1 M, d ^ K d.minFac := by
  classical
  let w := fun p : ℕ => Nat.gcd c (p + 1)
  have hpos (p : ℕ) : 0 < w p := Nat.gcd_pos_of_pos_right c (Nat.succ_pos p)
  have hmap : ∀ p ∈ S, w p ∈ Finset.Icc 1 M :=
    fun p hp => Finset.mem_Icc.mpr ⟨hpos p, hsize p hp⟩
  calc
    Nat.gcd c (∏ p ∈ S, (p + 1)) ≤ ∏ p ∈ S, w p :=
      Nat.le_of_dvd (Finset.prod_pos fun p _ => hpos p) (gcd_shifts_dvd c S)
    _ = ∏ d ∈ Finset.Icc 1 M, ∏ _p ∈ S.filter (fun p => w p = d), d :=
      (Finset.prod_fiberwise_of_maps_to' hmap (fun d => d)).symm
    _ ≤ _ := by
      apply Finset.prod_le_prod'
      intro d hd
      rw [Finset.prod_const]
      by_cases h1 : d = 1
      · simp [h1]
      have hdpos := (Finset.mem_Icc.mp hd).1
      apply Nat.pow_le_pow_right (by omega)
      by_cases h : (S.filter (fun p => w p = d)).Nonempty
      · obtain ⟨p, hp⟩ := h
        have he := (Finset.mem_filter.mp hp).2
        have hc : d ∣ c := he ▸ Nat.gcd_dvd_left c (p + 1)
        refine (Finset.card_le_card ?_).trans (hcount d.minFac (Nat.minFac_prime h1)
          ((Nat.minFac_dvd d).trans hc))
        intro t ht
        obtain ⟨htS, ht'⟩ := Finset.mem_filter.mp ht
        have hdvd : d ∣ t + 1 := ht' ▸ Nat.gcd_dvd_right c (t + 1)
        exact Finset.mem_filter.mpr ⟨htS, (Nat.minFac_dvd d).trans hdvd⟩
      · simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1.H2 := by
  rintro ⟨M, hM⟩ h
  unfold H2 at h
  choose K hK using h
  refine ⟨∏ d ∈ Finset.Icc 1 M, d ^ K d.minFac, fun n hn hs => ?_⟩
  exact bound_from_fibers _ M _ K (hM n hn hs) (fun q => hK q n hn hs)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3
