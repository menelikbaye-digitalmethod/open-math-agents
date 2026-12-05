import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3

/-!
Prime-forest and valuation-budget reduction for bounded-interval simple odd primes
in unitary perfect numbers.

Let P be the simple odd primes of a unitary perfect number n and R be the repeated
odd primes, with retained prefix U subset R of fixed product c. Restricting the
shift-divisibility graph q | p + 1 to P_A = P.filter (. <= A) produces a downward-closed
directed forest in which every node has at most one parent (since v_q(n) = 1).

Inside main we establish unconditionally:
1. Unique-supplier injectivity on P: each q in P divides p + 1 for at most one p in P.
2. Valuation budget for the entire retained prefix U: at most sum_{q in U} v_q(c)
   simple odd primes p in P satisfy q | p + 1 for some q in U (generalizing the
   mod-3 valuation budget to all primes of c).
3. Terminal classification: every terminal simple prime v in P_A (no q in P divides v + 1)
   either has a divisor q in U dividing v + 1 (already bounded unconditionally by c),
   or has a divisor q in R \ U dividing v + 1 (H2), or is a Mersenne prime v + 1 = 2^t (H1).
4. Forest layer bound: iterating an injective strictly-decreasing child map from non-terminals
   in P_A to terminals V_A gives |P_A| <= |V_A| * (L + 1) whenever shift chains in P_A
   starting at a terminal have length at most L (H3).

Each of H1, H2, H3 is also directly implied by the target, so this decomposition is lossless.
-/

-- Credit: @devallibus
namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H1_R4

open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_eq_prod sum_udiv_of_isUnitaryPerfect
  factorization_ppart primeFactors_ppart ppart_ne_zero)

private theorem prod_shift_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n := by
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hsum

/-- An odd simple prime q of n divides p + 1 for at most one simple prime p of n. -/
private theorem unique_simple_parent {n q p₁ p₂ : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1))
    (hp₁ : p₁ ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1))
    (hp₂ : p₂ ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1))
    (hd₁ : q ∣ p₁ + 1) (hd₂ : q ∣ p₂ + 1) : p₁ = p₂ := by
  classical
  obtain ⟨hqn, hq2, hqe⟩ := Finset.mem_filter.mp hq
  obtain ⟨hp₁n, _, hp₁e⟩ := Finset.mem_filter.mp hp₁
  obtain ⟨hp₂n, _, hp₂e⟩ := Finset.mem_filter.mp hp₂
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqn
  by_contra hne
  have hsub : ({p₁, p₂} : Finset ℕ) ⊆ n.primeFactors := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hp₁n, hp₂n⟩
  have hprod := prod_shift_eq_two_mul hn
  have hdiv : (1 + p₁ ^ n.factorization p₁) * (1 + p₂ ^ n.factorization p₂) ∣ 2 * n := by
    rw [← hprod, ← Finset.prod_pair hne (f := fun p => 1 + p ^ n.factorization p)]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hqsq : q ^ 2 ∣ 2 * n := by
    rw [pow_two]
    refine (mul_dvd_mul ?_ ?_).trans hdiv
    · simpa only [hp₁e, pow_one, Nat.add_comm 1] using hd₁
    · simpa only [hp₂e, pow_one, Nat.add_comm 1] using hd₂
  have hcop : Nat.Coprime (q ^ 2) 2 :=
    ((Nat.coprime_primes hqp Nat.prime_two).mpr hq2).pow_left 2
  have hqn2 : q ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left hqsq
  have hle := (hqp.pow_dvd_iff_le_factorization hn.2.ne').mp hqn2
  omega

/-- Each odd prime r divides p + 1 for at most v_r(n) simple odd primes p of n. -/
private theorem single_prime_shift_budget {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r.Prime) (hr2 : r ≠ 2) :
    ((n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).filter
      (fun p => r ∣ p + 1)).card ≤ n.factorization r := by
  let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let f := fun p : ℕ => 1 + p ^ n.factorization p
  have hf : ∀ p ∈ n.primeFactors, f p ≠ 0 := fun p _ => by dsimp [f]; omega
  have hprod := prod_shift_eq_two_mul hn
  have hval := congrArg (fun x : ℕ => x.factorization r) hprod
  rw [Nat.factorization_prod_apply hf] at hval
  have hr2zero : (2 : ℕ).factorization r = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun hd =>
      hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd)
  rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne',
    Finsupp.add_apply, hr2zero, zero_add] at hval
  have hsub : P.filter (fun p => r ∣ p + 1) ⊆ n.primeFactors :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  rw [← hval]
  calc (P.filter (fun p => r ∣ p + 1)).card
      = ∑ _p ∈ P.filter (fun p => r ∣ p + 1), 1 := by simp
    _ ≤ ∑ p ∈ P.filter (fun p => r ∣ p + 1), (f p).factorization r := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hpP, hd⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpn, _, hpe⟩ := Finset.mem_filter.mp hpP
        have hd' : r ∣ f p := by simpa only [f, hpe, pow_one, Nat.add_comm 1] using hd
        exact hr.factorization_pos_of_dvd (hf p hpn) hd'
    _ ≤ ∑ p ∈ n.primeFactors, (f p).factorization r :=
        Finset.sum_le_sum_of_subset hsub

/-- Unconditional valuation budget over the entire retained prefix U:
at most sum_{q in c.primeFactors} v_q(c) simple odd primes p satisfy q | p + 1 for some q in U. -/
private theorem u_touched_count_le {n c : ℕ} {U : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hU : U ⊆ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1))
    (hc : (∏ p ∈ U, p ^ n.factorization p) = c) :
    ((n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).filter
      (fun p => ∃ q ∈ U, q ∣ p + 1)).card ≤
      ∑ q ∈ c.primeFactors, c.factorization q := by
  classical
  let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  have hUn : U ⊆ n.primeFactors := hU.trans (Finset.filter_subset _ _)
  have hcp : c.primeFactors = U := by
    rw [← hc]
    exact primeFactors_ppart hUn
  have hsub : P.filter (fun p => ∃ q ∈ U, q ∣ p + 1) ⊆
      U.biUnion (fun q => P.filter (fun p => q ∣ p + 1)) := by
    intro p hp
    obtain ⟨hpP, q, hqU, hd⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_biUnion.mpr ⟨q, hqU, Finset.mem_filter.mpr ⟨hpP, hd⟩⟩
  calc (P.filter (fun p => ∃ q ∈ U, q ∣ p + 1)).card
      ≤ (U.biUnion (fun q => P.filter (fun p => q ∣ p + 1))).card := Finset.card_le_card hsub
    _ ≤ ∑ q ∈ U, (P.filter (fun p => q ∣ p + 1)).card := Finset.card_biUnion_le
    _ ≤ ∑ q ∈ U, c.factorization q := by
        apply Finset.sum_le_sum
        intro q hqU
        obtain ⟨hqn, hq2, _⟩ := Finset.mem_filter.mp (hU hqU)
        have hqp := Nat.prime_of_mem_primeFactors hqn
        have hfac : c.factorization q = n.factorization q := by
          rw [← hc, factorization_ppart hUn, if_pos hqU]
        rw [hfac]
        exact single_prime_shift_budget hn hqp hq2
    _ = ∑ q ∈ c.primeFactors, c.factorization q := by rw [hcp]

/-- Every terminal simple odd prime p of n either has a prime in U dividing p + 1,
a prime in R \ U dividing p + 1, or is a Mersenne prime p + 1 = 2 ^ t with t <= p. -/
private theorem terminal_classification {n p : ℕ} {U : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1))
    (hterm : ∀ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), ¬ q ∣ p + 1)
    (hnoU : ∀ q ∈ U, ¬ q ∣ p + 1)
    (hnoT : ∀ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) \ U,
      ¬ q ∣ p + 1) :
    ∃ t ≤ p, p + 1 = 2 ^ t := by
  obtain ⟨hpn, hp2, hpe⟩ := Finset.mem_filter.mp hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpn
  have hp1ne : p + 1 ≠ 0 := Nat.succ_ne_zero p
  have hp1dvd : p + 1 ∣ 2 * n := by
    rw [← prod_shift_eq_two_mul hn]
    simpa only [hpe, pow_one, Nat.add_comm 1] using
      Finset.dvd_prod_of_mem (fun x => 1 + x ^ n.factorization x) hpn
  have hpfsub : (p + 1).primeFactors ⊆ {2} := by
    intro q hq
    obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
    rw [Finset.mem_singleton]
    by_contra hq2
    have hqn : q ∣ n :=
      ((Nat.coprime_primes hqp Nat.prime_two).mpr hq2).dvd_of_dvd_mul_left (hqd.trans hp1dvd)
    have hqmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqn, hn.2.ne'⟩
    by_cases hqe : n.factorization q = 1
    · exact hterm q (Finset.mem_filter.mpr ⟨hqmem, hq2, hqe⟩) hqd
    · have hqR : q ∈ n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1) :=
        Finset.mem_filter.mpr ⟨hqmem, hq2, hqe⟩
      by_cases hqU : q ∈ U
      · exact hnoU q hqU hqd
      · exact hnoT q (Finset.mem_sdiff.mpr ⟨hqR, hqU⟩) hqd
  have h2dvd : 2 ∣ p + 1 := by
    obtain ⟨v, hv⟩ := hpp.odd_of_ne_two hp2
    exact ⟨v + 1, by omega⟩
  have h2mem : 2 ∈ (p + 1).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hp1ne⟩
  have hpfeq : (p + 1).primeFactors = {2} :=
    Finset.Subset.antisymm hpfsub (Finset.singleton_subset_iff.mpr h2mem)
  have hpow : p + 1 = 2 ^ (p + 1).factorization 2 := by
    have hself := OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hp1ne
    rw [hpfeq, Finset.prod_singleton] at hself
    exact hself.symm
  refine ⟨(p + 1).factorization 2, ?_, hpow⟩
  have hlt : (p + 1).factorization 2 < 2 ^ (p + 1).factorization 2 := Nat.lt_two_pow_self
  omega

/-- If g is an injective strictly-decreasing map from S \ V into S such that every
chain from V along g has length at most L, then S.card <= V.card * (L + 1). -/
private theorem forest_card_le {S V : Finset ℕ} {g : ℕ → ℕ} {L : ℕ}
    (hVS : V ⊆ S)
    (hg_mem : ∀ p ∈ S \ V, g p ∈ S)
    (hg_lt : ∀ p ∈ S \ V, g p < p)
    (hg_inj : ∀ p₁ ∈ S \ V, ∀ p₂ ∈ S \ V, g p₁ = g p₂ → p₁ = p₂)
    (hchain : ∀ (d : ℕ) (f : Fin (d + 1) → ℕ),
      f 0 ∈ V → (∀ i, f i ∈ S) →
      (∀ i : Fin d, f i.succ ∈ S \ V ∧ g (f i.succ) = f i.castSucc) → d ≤ L) :
    S.card ≤ V.card * (L + 1) := by
  classical
  let step (Y : Finset ℕ) : Finset ℕ := (S \ V).filter (fun p => g p ∈ Y)
  let X (k : ℕ) : Finset ℕ := step^[k] V
  have hX_zero : X 0 = V := rfl
  have hX_succ : ∀ k : ℕ, X (k + 1) = (S \ V).filter (fun p => g p ∈ X k) :=
    fun k => Function.iterate_succ_apply' step k V
  have hX_card : ∀ k, (X k).card ≤ V.card := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [hX_succ]
      have hle : ((S \ V).filter (fun p => g p ∈ X k)).card ≤ (X k).card :=
        Finset.card_le_card_of_injOn g
          (fun p hp => (Finset.mem_filter.mp hp).2)
          (fun p₁ hp₁ p₂ hp₂ heq =>
            hg_inj p₁ (Finset.mem_filter.mp hp₁).1 p₂ (Finset.mem_filter.mp hp₂).1 heq)
      exact hle.trans ih
  have hX_chain : ∀ k p, p ∈ X k →
      ∃ f : Fin (k + 1) → ℕ, f 0 ∈ V ∧ f (Fin.last k) = p ∧
        (∀ i, f i ∈ S) ∧
        (∀ i : Fin k, f i.succ ∈ S \ V ∧ g (f i.succ) = f i.castSucc) := by
    intro k
    induction k with
    | zero =>
      intro p hp
      rw [hX_zero] at hp
      refine ⟨fun _ => p, hp, rfl, fun _ => hVS hp, fun i => Fin.elim0 i⟩
    | succ k ih =>
      intro p hp
      rw [hX_succ] at hp
      obtain ⟨hpSV, hgp⟩ := Finset.mem_filter.mp hp
      obtain ⟨f, hf0, hflast, hfS, hfstep⟩ := ih (g p) hgp
      refine ⟨Fin.snoc f p, ?_, by simp, ?_, ?_⟩
      · have h0 : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
        rw [h0, Fin.snoc_castSucc]
        exact hf0
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa only [Fin.snoc_last] using (Finset.mem_sdiff.mp hpSV).1
        · simpa only [Fin.snoc_castSucc] using hfS j
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · have h1 : (Fin.last k).succ = Fin.last (k + 1) := rfl
          rw [h1, Fin.snoc_last, Fin.snoc_castSucc, hflast]
          exact ⟨hpSV, rfl⟩
        · have h1 : j.castSucc.succ = j.succ.castSucc := rfl
          rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hfstep j
  have hmem : ∀ p ∈ S, ∃ k, p ∈ X k := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hpS
      by_cases hpV : p ∈ V
      · exact ⟨0, hpV⟩
      · have hpSV : p ∈ S \ V := Finset.mem_sdiff.mpr ⟨hpS, hpV⟩
        obtain ⟨k, hk⟩ := ih (g p) (hg_lt p hpSV) (hg_mem p hpSV)
        exact ⟨k + 1, by rw [hX_succ]; exact Finset.mem_filter.mpr ⟨hpSV, hk⟩⟩
  have hcover : S ⊆ (Finset.range (L + 1)).biUnion X := by
    intro p hpS
    obtain ⟨k, hk⟩ := hmem p hpS
    obtain ⟨f, hf0, _, hfS, hfstep⟩ := hX_chain k p hk
    have hkL : k ≤ L := hchain k f hf0 hfS hfstep
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hkL), hk⟩
  calc S.card ≤ ((Finset.range (L + 1)).biUnion X).card := Finset.card_le_card hcover
    _ ≤ ∑ k ∈ Finset.range (L + 1), (X k).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ Finset.range (L + 1), V.card := Finset.sum_le_sum (fun k _ => hX_card k)
    _ = V.card * (L + 1) := by simp [Nat.mul_comm]

/-- Uniform eventual count bound for Mersenne primes in P up to A. -/
def H1 : Prop :=
  ∀ c : ℕ, ∃ k : ℕ, ∀ A : ℕ, ∃ B : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ P.card → ∀ U : Finset ℕ, U ⊆ R → (∏ p ∈ U, p ^ n.factorization p) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty →
      let m := (n.primeFactors \ (R \ U)).card
      B < m → (∀ p ∈ R \ U, B < p ^ n.factorization p) →
      (P.filter (fun p => p ≤ A ∧ ∃ t ≤ p, p + 1 = 2 ^ t)).card ≤ k

/-- Uniform eventual count bound for terminal simple primes up to A whose shift p + 1
avoids U and is divisible by some omitted repeated prime q in R \ U. -/
def H2 : Prop :=
  ∀ c : ℕ, ∃ k : ℕ, ∀ A : ℕ, ∃ B : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ P.card → ∀ U : Finset ℕ, U ⊆ R → (∏ p ∈ U, p ^ n.factorization p) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty →
      let m := (n.primeFactors \ (R \ U)).card
      B < m → (∀ p ∈ R \ U, B < p ^ n.factorization p) →
      (P.filter (fun p => p ≤ A ∧ (∀ q ∈ P, ¬ q ∣ p + 1) ∧
        (∀ q ∈ U, ¬ q ∣ p + 1) ∧ ∃ q ∈ R \ U, q ∣ p + 1)).card ≤ k

/-- Uniform eventual length bound for prime-shift chains f 0 | f 1 + 1, ..., f (d-1) | f d + 1
inside P up to A starting from a terminal simple prime f 0. -/
def H3 : Prop :=
  ∀ c : ℕ, ∃ L : ℕ, ∀ A : ℕ, ∃ B : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ P.card → ∀ U : Finset ℕ, U ⊆ R → (∏ p ∈ U, p ^ n.factorization p) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty →
      let m := (n.primeFactors \ (R \ U)).card
      B < m → (∀ p ∈ R \ U, B < p ^ n.factorization p) →
      ∀ (d : ℕ) (f : Fin (d + 1) → ℕ),
        (∀ i, f i ∈ P ∧ f i ≤ A) →
        (∀ q ∈ P, ¬ q ∣ f 0 + 1) →
        (∀ i : Fin d, f i.castSucc ∣ f i.succ + 1) →
        d ≤ L

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3.H1 := by
  classical
  intro hMersenne hTterm hDepth c
  obtain ⟨k1, hk1⟩ := hMersenne c
  obtain ⟨k2, hk2⟩ := hTterm c
  obtain ⟨L, hL⟩ := hDepth c
  let kU := ∑ q ∈ c.primeFactors, c.factorization q
  refine ⟨(kU + k1 + k2) * (L + 1), fun A => ?_⟩
  obtain ⟨B1, hB1⟩ := hk1 A
  obtain ⟨B2, hB2⟩ := hk2 A
  obtain ⟨B3, hB3⟩ := hL A
  refine ⟨max B1 (max B2 B3), fun n hn => ?_⟩
  dsimp only
  intro hP4 U hU hc hpre hne hBm hBR
  let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let S := P.filter (· ≤ A)
  let V := S.filter (fun p => ∀ q ∈ P, ¬ q ∣ p + 1)
  have h1 := hB1 n hn hP4 U hU hc hpre hne
    ((le_max_left _ _).trans_lt hBm)
    (fun p hp => (le_max_left _ _).trans_lt (hBR p hp))
  have h2 := hB2 n hn hP4 U hU hc hpre hne
    (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hBm)
    (fun p hp => ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (hBR p hp))
  have h3 := hB3 n hn hP4 U hU hc hpre hne
    (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hBm)
    (fun p hp => ((le_max_right _ _).trans (le_max_right _ _)).trans_lt (hBR p hp))
  have hUbd : (P.filter (fun p => ∃ q ∈ U, q ∣ p + 1)).card ≤ kU :=
    u_touched_count_le hn hU hc
  let VU := P.filter (fun p => ∃ q ∈ U, q ∣ p + 1)
  let VM := P.filter (fun p => p ≤ A ∧ ∃ t ≤ p, p + 1 = 2 ^ t)
  let VT := P.filter (fun p => p ≤ A ∧ (∀ q ∈ P, ¬ q ∣ p + 1) ∧
    (∀ q ∈ U, ¬ q ∣ p + 1) ∧ ∃ q ∈ R \ U, q ∣ p + 1)
  have hVsub : V ⊆ VU ∪ (VM ∪ VT) := by
    intro p hp
    obtain ⟨hpS, hterm⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpP, hpA⟩ := Finset.mem_filter.mp hpS
    by_cases hqU : ∃ q ∈ U, q ∣ p + 1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpP, hqU⟩)
    · push Not at hqU
      by_cases hqT : ∃ q ∈ R \ U, q ∣ p + 1
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hpP, hpA, hterm, hqU, hqT⟩))
      · push Not at hqT
        have hM := terminal_classification hn hpP hterm hqU hqT
        exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hpP, hpA, hM⟩))
  have hVcard : V.card ≤ kU + k1 + k2 := by
    calc V.card ≤ (VU ∪ (VM ∪ VT)).card := Finset.card_le_card hVsub
      _ ≤ VU.card + (VM ∪ VT).card := Finset.card_union_le _ _
      _ ≤ VU.card + (VM.card + VT.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ kU + k1 + k2 := by
        have hUcard : VU.card ≤ kU := hUbd
        have hMcard : VM.card ≤ k1 := h1
        have hTcard : VT.card ≤ k2 := h2
        omega
  have hchild : ∀ p ∈ S \ V, ∃ q ∈ P, q ∣ p + 1 := by
    intro p hp
    obtain ⟨hpS, hpnotV⟩ := Finset.mem_sdiff.mp hp
    by_contra! hnone
    exact hpnotV (Finset.mem_filter.mpr ⟨hpS, hnone⟩)
  let g : ℕ → ℕ := fun p => if h : p ∈ S \ V then (hchild p h).choose else 0
  have hg_spec : ∀ p (h : p ∈ S \ V), g p ∈ P ∧ g p ∣ p + 1 := fun p h => by
    simpa only [g, dif_pos h] using (hchild p h).choose_spec
  have hg_lt : ∀ p ∈ S \ V, g p < p := by
    intro p hp
    obtain ⟨hgP, hgdvd⟩ := hg_spec p hp
    obtain ⟨hpS, _⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpP, _⟩ := Finset.mem_filter.mp hpS
    obtain ⟨hpn, hp2, _⟩ := Finset.mem_filter.mp hpP
    obtain ⟨hqn, hq2, _⟩ := Finset.mem_filter.mp hgP
    have hpp := Nat.prime_of_mem_primeFactors hpn
    have hqp := Nat.prime_of_mem_primeFactors hqn
    have h2p : 2 ∣ p + 1 := by
      obtain ⟨v, hv⟩ := hpp.odd_of_ne_two hp2
      exact ⟨v + 1, by omega⟩
    have hcop : Nat.Coprime 2 (g p) :=
      (Nat.coprime_primes Nat.prime_two hqp).mpr (Ne.symm hq2)
    have h2q : 2 * g p ≤ p + 1 :=
      Nat.le_of_dvd (Nat.succ_pos p) (hcop.mul_dvd_of_dvd_of_dvd h2p hgdvd)
    have hq2le := hqp.two_le
    omega
  have hg_mem : ∀ p ∈ S \ V, g p ∈ S := by
    intro p hp
    obtain ⟨hpS, _⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨_, hpA⟩ := Finset.mem_filter.mp hpS
    have hlt := hg_lt p hp
    exact Finset.mem_filter.mpr ⟨(hg_spec p hp).1, by omega⟩
  have hg_inj : ∀ p₁ ∈ S \ V, ∀ p₂ ∈ S \ V, g p₁ = g p₂ → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨hqP, hd₁⟩ := hg_spec p₁ hp₁
    obtain ⟨_, hd₂⟩ := hg_spec p₂ hp₂
    exact unique_simple_parent hn hqP
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp₁).1).1
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp₂).1).1
      hd₁ (heq.symm ▸ hd₂)
  have hScard : S.card ≤ V.card * (L + 1) := by
    refine forest_card_le (Finset.filter_subset _ _) hg_mem hg_lt hg_inj ?_
    intro d f hf0 hfS hfstep
    refine h3 d f
      (fun i => Finset.mem_filter.mp (hfS i))
      (Finset.mem_filter.mp hf0).2
      (fun i => ?_)
    obtain ⟨hsuccSV, hgeq⟩ := hfstep i
    rw [← hgeq]
    exact (hg_spec (f i.succ) hsuccSV).2
  exact hScard.trans (Nat.mul_le_mul_right (L + 1) hVcard)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H1_R4
