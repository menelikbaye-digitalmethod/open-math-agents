import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1

/-!
# The fork below the run: one more generation of halves

This is H2 of R1: the clean bottom half m + 1 is composite and squarefree, and its primes p
are large primes of S. Each fork prime p is fed only by the bottom r = 2m + 1, since
v_p(c·∏S) = 1. Go one generation lower, to the odd halves ordCompl₂(1 + p).

* Exceptional (proved here): some fork prime p lies in the budget set B of the parent R2
  (`exceptional_parents`). Two seeds never share such a p: p would divide the odd halves of
  two different primes of S, which `demand_budget` forbids because p ∤ c. So there are at
  most |B| of them.
* Otherwise every fork prime has a clean half: squarefree, with large primes of S that do not
  divide 2^a + 1 (`half_support`). H1: every one of these halves is prime, so each branch of
  the fork goes on as a chain. H2: some half is not prime, a second fork or a Mersenne leaf.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H2_R1

open scoped BigOperators Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2

/-- Every fork prime has a prime clean half. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 28 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q => q ∣ 2^(2^a.factorization 2)+1 ∧
        ∃ m : ℕ, q = 2^29*m+1 ∧ 2 ^ (a.factorization 2 - 27) ∣ m ∧ max 29 (max c M) < m ∧
          (∀ j < 28, 2^(j+1)*m+1 ∈ S) ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ m) ∧
          ¬ (m+1).Prime ∧ Squarefree (m+1) ∧
          (∀ p ∈ (m+1).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            Squarefree (ordCompl[2] (1+p)) ∧
            ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, max c M < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
          ∀ p ∈ (m+1).primeFactors, (ordCompl[2] (1+p)).Prime)).card ≤ K

/-- Some fork prime has a clean half that is not prime. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 28 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q => q ∣ 2^(2^a.factorization 2)+1 ∧
        ∃ m : ℕ, q = 2^29*m+1 ∧ 2 ^ (a.factorization 2 - 27) ∣ m ∧ max 29 (max c M) < m ∧
          (∀ j < 28, 2^(j+1)*m+1 ∈ S) ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ m) ∧
          ¬ (m+1).Prime ∧ Squarefree (m+1) ∧
          (∀ p ∈ (m+1).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            Squarefree (ordCompl[2] (1+p)) ∧
            ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, max c M < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
          ∃ p ∈ (m+1).primeFactors, ¬ (ordCompl[2] (1+p)).Prime)).card ≤ K

theorem half_bottom {m : ℕ} (h : 2 ∣ m) : ordCompl[2] (1 + (2*m+1)) = m+1 := by
  have shift : 1 + (2*m+1) = 2^1*(m+1) := by ring
  rw [shift, Nat.ordCompl_self_pow_mul _ _ Nat.prime_two]
  apply (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr
  right
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1.H2 := by
  classical
  intro h1 h2 c hc hpow
  obtain ⟨M₁, K₁, hK₁⟩ := h1 c hc hpow
  obtain ⟨M₂, K₂, hK₂⟩ := h2 c hc hpow
  let M := max M₁ M₂
  let Z := max c M
  let budget := ∑ p ∈ Finset.range (Z+1), (c.factorization p+1)
  refine ⟨M, budget + (K₁ + K₂), ?_⟩
  intro a S
  dsimp only
  intro ha ht card box hp bal
  specialize hK₁ a S ha ht card box hp bal
  specialize hK₂ a S ha ht card box hp bal
  set t := a.factorization 2 with ht_def
  let F := 2^(2^t)+1
  let A₁ := S.filter (fun q => q ∣ F ∧
        ∃ m : ℕ, q = 2^29*m+1 ∧ 2 ^ (t - 27) ∣ m ∧ max 29 (max c M₁) < m ∧
          (∀ j < 28, 2^(j+1)*m+1 ∈ S) ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ m) ∧
          ¬ (m+1).Prime ∧ Squarefree (m+1) ∧
          (∀ p ∈ (m+1).primeFactors, max c M₁ < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            Squarefree (ordCompl[2] (1+p)) ∧
            ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, max c M₁ < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
          ∀ p ∈ (m+1).primeFactors, (ordCompl[2] (1+p)).Prime)
  let A₂ := S.filter (fun q => q ∣ F ∧
        ∃ m : ℕ, q = 2^29*m+1 ∧ 2 ^ (t - 27) ∣ m ∧ max 29 (max c M₂) < m ∧
          (∀ j < 28, 2^(j+1)*m+1 ∈ S) ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ m) ∧
          ¬ (m+1).Prime ∧ Squarefree (m+1) ∧
          (∀ p ∈ (m+1).primeFactors, max c M₂ < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            Squarefree (ordCompl[2] (1+p)) ∧
            ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, max c M₂ < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
          ∃ p ∈ (m+1).primeFactors, ¬ (ordCompl[2] (1+p)).Prime)
  change A₁.card ≤ K₁ at hK₁
  change A₂.card ≤ K₂ at hK₂
  have pc : c ≤ Z := le_max_left ..
  have z1 : max c M₁ ≤ Z := max_le pc ((le_max_left M₁ M₂).trans (le_max_right ..))
  have z2 : max c M₂ ≤ Z := max_le pc ((le_max_right M₁ M₂).trans (le_max_right ..))
  have m1 : max 29 (max c M₁) ≤ max 29 (max c M) :=
    max_le_max_left 29 (max_le_max_left c (le_max_left M₁ M₂))
  have m2 : max 29 (max c M₂) ≤ max 29 (max c M) :=
    max_le_max_left 29 (max_le_max_left c (le_max_right M₁ M₂))
  have prime (q) (h : q ∈ S) := (hp q h).1
  have odd (q) (h : q ∈ S) : q ≠ 2 := by
    rintro rfl
    exact (hp _ h).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
  let d := fun r : ℕ => ordCompl[2] (1+r)
  let core := ordCompl[2] (∏ p ∈ c.primeFactors, (1+p^c.factorization p))
  have ledger := odd_balance_eq (by omega : 0 < a) hc (fun p h => ⟨prime p h, odd p h⟩) bal
  change (2^a+1)*core*(∏ r ∈ S, d r) = c * ∏ p ∈ S, p at ledger
  have div : (∏ r ∈ S, d r) ∣ c * ∏ p ∈ S, p := ledger ▸ dvd_mul_left _ _
  have pos (r : ℕ) (_ : r ∈ S) : d r ≠ 0 := (Nat.ordCompl_pos 2 (by omega : 1+r ≠ 0)).ne'
  have separate (w : ℕ) (hw : w ∈ S) : (2^a+1) * d w ∣ c * ∏ p ∈ S, p := by
    rw [← ledger, mul_assoc]
    exact Nat.mul_dvd_mul_left _ ((Finset.dvd_prod_of_mem d hw).trans (dvd_mul_left _ _))
  obtain ⟨B, hB, hclean⟩ := exceptional_parents Z hc.pos.ne' prime pos div
  let rel := fun (q p : ℕ) => ∃ m : ℕ, q = 2^29*m+1 ∧ 2 ∣ m ∧ 2*m+1 ∈ S ∧ p ∣ m+1 ∧
    p.Prime ∧ Z < p
  let X := S.filter (fun q => ∃ p ∈ B, rel q p)
  have hX : X.card ≤ B.card := by
    apply Finset.card_le_card_of_forall_subsingleton rel
    · intro q hq
      obtain ⟨-, p, pB, hr⟩ := Finset.mem_filter.mp hq
      exact ⟨p, pB, hr⟩
    · intro p _ x hx y hy
      obtain ⟨-, m₁, hx1, e1, s1, d1, pp, pz⟩ := hx
      obtain ⟨-, m₂, hy1, e2, s2, d2, -, -⟩ := hy
      have nc : ¬ p ∣ c := fun h => by
        have := Nat.le_of_dvd hc.pos h
        omega
      have one := demand_budget hc.pos.ne' prime pos div pp
      rw [Nat.factorization_eq_zero_of_not_dvd nc] at one
      have le1 : (S.filter (fun r => p ∣ d r)).card ≤ 1 := by
        split at one <;> omega
      have i1 : 2*m₁+1 ∈ S.filter (fun r => p ∣ d r) :=
        Finset.mem_filter.mpr ⟨s1, by
          show p ∣ ordCompl[2] (1 + (2*m₁+1))
          rw [half_bottom e1]; exact d1⟩
      have i2 : 2*m₂+1 ∈ S.filter (fun r => p ∣ d r) :=
        Finset.mem_filter.mpr ⟨s2, by
          show p ∣ ordCompl[2] (1 + (2*m₂+1))
          rw [half_bottom e2]; exact d2⟩
      have eq := Finset.card_le_one.mp le1 _ i1 _ i2
      rw [hx1, hy1]
      have : m₁ = m₂ := by omega
      rw [this]
  have incl : S.filter (fun q => q ∣ F ∧
        ∃ m : ℕ, q = 2^29*m+1 ∧ 2 ^ (t - 27) ∣ m ∧ max 29 (max c M) < m ∧
          (∀ j < 28, 2^(j+1)*m+1 ∈ S) ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ m) ∧
          ¬ (m+1).Prime ∧ Squarefree (m+1) ∧
          ∀ p ∈ (m+1).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1) ⊆ X ∪ (A₁ ∪ A₂) := by
    intro q qh
    obtain ⟨qs, qf, m, qm, hdv, hlt, chain, six, np, sf, fork⟩ := Finset.mem_filter.mp qh
    have two : 2 ∣ m := (pow_dvd_pow 2 (by omega : 1 ≤ t - 27)).trans (by simpa using hdv)
    have h0 : 2*m+1 ∈ S := by
      have := chain 0 (by norm_num)
      simpa using this
    by_cases ex : ∃ p ∈ (m+1).primeFactors, p ∈ B
    · apply Finset.mem_union_left
      obtain ⟨p, pf, pB⟩ := ex
      exact Finset.mem_filter.mpr ⟨qs, p, pB, m, qm, two, h0, Nat.dvd_of_mem_primeFactors pf,
        Nat.prime_of_mem_primeFactors pf, (fork p pf).1⟩
    apply Finset.mem_union_right
    push Not at ex
    have clean (p : ℕ) (pf : p ∈ (m+1).primeFactors) :
        Squarefree (d p) ∧ ∀ r ∈ (d p).primeFactors, Z < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1 := by
      have ps := (fork p pf).2.1
      exact half_support (seed := 2^a+1) (h := d p) hc.pos.ne' (by positivity) (pos p ps) prime
        (separate p ps) (fun r hr => ⟨pc, hclean p ps (ex p pf) r hr⟩)
    by_cases allp : ∀ p ∈ (m+1).primeFactors, (ordCompl[2] (1+p)).Prime
    · apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨qs, qf, m, qm, hdv, m1.trans_lt hlt, chain, six, np, sf,
        fun p pf => ⟨z1.trans_lt (fork p pf).1, (fork p pf).2.1, (fork p pf).2.2, (clean p pf).1,
          fun r hr => ⟨z1.trans_lt ((clean p pf).2 r hr).1, ((clean p pf).2 r hr).2⟩⟩, allp⟩
    · apply Finset.mem_union_right
      push Not at allp
      exact Finset.mem_filter.mpr ⟨qs, qf, m, qm, hdv, m2.trans_lt hlt, chain, six, np, sf,
        fun p pf => ⟨z2.trans_lt (fork p pf).1, (fork p pf).2.1, (fork p pf).2.2, (clean p pf).1,
          fun r hr => ⟨z2.trans_lt ((clean p pf).2 r hr).1, ((clean p pf).2 r hr).2⟩⟩, allp⟩
  have bb : B.card ≤ budget := hB
  exact (Finset.card_le_card incl).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add (hX.trans bb) ((Finset.card_union_le ..).trans (Nat.add_le_add hK₁ hK₂))))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H2_R1
