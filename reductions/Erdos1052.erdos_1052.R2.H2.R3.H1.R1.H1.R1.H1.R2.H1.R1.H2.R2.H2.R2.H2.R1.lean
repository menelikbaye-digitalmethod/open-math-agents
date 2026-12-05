import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R2

/-!
# Splitting the walk to the Mersenne leaf by its first step

This is H2 of the walk reduction: from some fork prime p a clean walk w → x (w, x ∈ S, x ∣ D w,
D x = ordCompl₂(1 + x), above the threshold, not dividing 2^a + 1) of length ≥ 1 reaches x with
1 + x = 2^j.

Proved here: x lies in S (last step of the walk), so x is prime and j is prime
(`Nat.Prime.of_mersenne`). Then split on the first step of the walk:
* H1: the walk has one step: x itself is a Mersenne prime 2^j - 1 of S (j prime) dividing D p.
* H2: the walk has at least two steps: a clean prime factor y of D p starts a walk of length ≥ 1
  to a Mersenne prime 2^j - 1 of S (j prime).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R2_H2_R1

open scoped BigOperators Classical

/-- The walk from a fork prime has a single step: a Mersenne prime of S (j prime) divides D p. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 28 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q => q ∣ 2^(2^a.factorization 2)+1 ∧
        ∃ s o k : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ a.factorization 2 - 27 ≤ s ∧
          max 29 (max c M) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          1 ≤ k ∧ k ≤ s ∧ (∀ e : ℕ, k < e → e ≤ s+29 → 2^e*o+1 ∈ S) ∧
          ¬ (2^k*o+1).Prime ∧ Squarefree (2^k*o+1) ∧
          (∀ p ∈ (2^k*o+1).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            ∀ n : ℕ, 1 ≤ n → n ≤ s+29-k → ¬ p ∣ 2^n-1) ∧
          ∃ p ∈ (2^k*o+1).primeFactors, ∃ x j : ℕ, j.Prime ∧ 1 + x = 2^j ∧
            x ∈ S ∧ max c M < x ∧ ¬ x ∣ 2^a+1 ∧ x ∣ ordCompl[2] (1+p))).card ≤ K

/-- The walk from a fork prime has at least two steps, ending at a Mersenne prime of S (j prime). -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 28 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q => q ∣ 2^(2^a.factorization 2)+1 ∧
        ∃ s o k : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ a.factorization 2 - 27 ≤ s ∧
          max 29 (max c M) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          1 ≤ k ∧ k ≤ s ∧ (∀ e : ℕ, k < e → e ≤ s+29 → 2^e*o+1 ∈ S) ∧
          ¬ (2^k*o+1).Prime ∧ Squarefree (2^k*o+1) ∧
          (∀ p ∈ (2^k*o+1).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            ∀ n : ℕ, 1 ≤ n → n ≤ s+29-k → ¬ p ∣ 2^n-1) ∧
          ∃ p ∈ (2^k*o+1).primeFactors, ∃ y x j : ℕ, j.Prime ∧ 1 + x = 2^j ∧
            y ∈ S ∧ max c M < y ∧ ¬ y ∣ 2^a+1 ∧ y ∣ ordCompl[2] (1+p) ∧
            Relation.TransGen (fun w z => w ∈ S ∧ z ∈ S ∧ max c M < z ∧ ¬ z ∣ 2^a+1 ∧
                z ∣ ordCompl[2] (1+w)) y x)).card ≤ K

theorem mersenne_exp_prime {x j : ℕ} (hx : x.Prime) (e : 1 + x = 2^j) : j.Prime := by
  have hform : x = mersenne j := by unfold mersenne; omega
  exact Nat.Prime.of_mersenne (hform ▸ hx)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R2.H2 := by
  classical
  intro h1 h2 c hc hpow
  obtain ⟨M₁, K₁, hK₁⟩ := h1 c hc hpow
  obtain ⟨M₂, K₂, hK₂⟩ := h2 c hc hpow
  let M := max M₁ M₂
  refine ⟨M, K₁ + K₂, ?_⟩
  intro a S
  dsimp only
  intro ha ht card box hp bal
  specialize hK₁ a S ha ht card box hp bal
  specialize hK₂ a S ha ht card box hp bal
  set t := a.factorization 2 with ht_def
  let F := 2^(2^t)+1
  let A₁ := S.filter (fun q => q ∣ F ∧
        ∃ s o k : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ t - 27 ≤ s ∧
          max 29 (max c M₁) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          1 ≤ k ∧ k ≤ s ∧ (∀ e : ℕ, k < e → e ≤ s+29 → 2^e*o+1 ∈ S) ∧
          ¬ (2^k*o+1).Prime ∧ Squarefree (2^k*o+1) ∧
          (∀ p ∈ (2^k*o+1).primeFactors, max c M₁ < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            ∀ n : ℕ, 1 ≤ n → n ≤ s+29-k → ¬ p ∣ 2^n-1) ∧
          ∃ p ∈ (2^k*o+1).primeFactors, ∃ x j : ℕ, j.Prime ∧ 1 + x = 2^j ∧
            x ∈ S ∧ max c M₁ < x ∧ ¬ x ∣ 2^a+1 ∧ x ∣ ordCompl[2] (1+p))
  let A₂ := S.filter (fun q => q ∣ F ∧
        ∃ s o k : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ t - 27 ≤ s ∧
          max 29 (max c M₂) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          1 ≤ k ∧ k ≤ s ∧ (∀ e : ℕ, k < e → e ≤ s+29 → 2^e*o+1 ∈ S) ∧
          ¬ (2^k*o+1).Prime ∧ Squarefree (2^k*o+1) ∧
          (∀ p ∈ (2^k*o+1).primeFactors, max c M₂ < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            ∀ n : ℕ, 1 ≤ n → n ≤ s+29-k → ¬ p ∣ 2^n-1) ∧
          ∃ p ∈ (2^k*o+1).primeFactors, ∃ y x j : ℕ, j.Prime ∧ 1 + x = 2^j ∧
            y ∈ S ∧ max c M₂ < y ∧ ¬ y ∣ 2^a+1 ∧ y ∣ ordCompl[2] (1+p) ∧
            Relation.TransGen (fun w z => w ∈ S ∧ z ∈ S ∧ max c M₂ < z ∧ ¬ z ∣ 2^a+1 ∧
                z ∣ ordCompl[2] (1+w)) y x)
  change A₁.card ≤ K₁ at hK₁
  change A₂.card ≤ K₂ at hK₂
  have z1 : max c M₁ ≤ max c M := max_le_max_left c (le_max_left M₁ M₂)
  have z2 : max c M₂ ≤ max c M := max_le_max_left c (le_max_right M₁ M₂)
  have m1 : max 29 (max c M₁) ≤ max 29 (max c M) := max_le_max_left 29 z1
  have m2 : max 29 (max c M₂) ≤ max 29 (max c M) := max_le_max_left 29 z2
  let R := (fun w z => w ∈ S ∧ z ∈ S ∧ max c M < z ∧ ¬ z ∣ 2^a+1 ∧
                z ∣ ordCompl[2] (1+w))
  have lift (Mv : ℕ) (zv : max c Mv ≤ max c M) : ∀ x z : ℕ, Relation.TransGen R x z →
      Relation.TransGen (fun w z => w ∈ S ∧ z ∈ S ∧ max c Mv < z ∧ ¬ z ∣ 2^a+1 ∧
                z ∣ ordCompl[2] (1+w)) x z := by
    intro x z h
    induction h with
    | single h => exact Relation.TransGen.single ⟨h.1, h.2.1, zv.trans_lt h.2.2.1, h.2.2.2⟩
    | tail _ h ih => exact Relation.TransGen.tail ih ⟨h.1, h.2.1, zv.trans_lt h.2.2.1, h.2.2.2⟩
  have incl : S.filter (fun q => q ∣ F ∧
        ∃ s o k : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ t - 27 ≤ s ∧
          max 29 (max c M) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          1 ≤ k ∧ k ≤ s ∧ (∀ e : ℕ, k < e → e ≤ s+29 → 2^e*o+1 ∈ S) ∧
          ¬ (2^k*o+1).Prime ∧ Squarefree (2^k*o+1) ∧
          (∀ p ∈ (2^k*o+1).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            ∀ n : ℕ, 1 ≤ n → n ≤ s+29-k → ¬ p ∣ 2^n-1) ∧
          ∃ p ∈ (2^k*o+1).primeFactors, ∃ x j : ℕ, 1 + x = 2^j ∧ Relation.TransGen R p x) ⊆ A₁ ∪ A₂ := by
    intro q qh
    obtain ⟨qs, qf, s, o, k, oodd, qo, hs, hlt, six, k1, ks, above, np, sf, fork, p, pf, x, j, e, tg⟩ := Finset.mem_filter.mp qh
    obtain ⟨_, -, hl⟩ := Relation.TransGen.tail'_iff.mp tg
    have jp := mersenne_exp_prime (hp x hl.2.1).1 e
    obtain ⟨y, hy, hyx⟩ := Relation.TransGen.head'_iff.mp tg
    rcases Relation.ReflTransGen.cases_head hyx with hyx' | ⟨w, hw, hwx⟩
    · subst hyx'
      apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨qs, qf, s, o, k, oodd, qo, hs, m1.trans_lt hlt, six, k1, ks, above, np, sf,
          fun p pf => ⟨z1.trans_lt (fork p pf).1, (fork p pf).2⟩,
        p, pf, y, j, jp, e, hy.2.1, z1.trans_lt hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2⟩
    · apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨qs, qf, s, o, k, oodd, qo, hs, m2.trans_lt hlt, six, k1, ks, above, np, sf,
          fun p pf => ⟨z2.trans_lt (fork p pf).1, (fork p pf).2⟩,
        p, pf, y, x, j, jp, e, hy.2.1, z2.trans_lt hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2,
        lift M₂ z2 y x (Relation.TransGen.head' hw hwx)⟩
  exact (Finset.card_le_card incl).trans ((Finset.card_union_le ..).trans (Nat.add_le_add hK₁ hK₂))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R2_H2_R1
