import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H2_R1

/-!
# Second generation below the bottom fork: halves of the halves

This is H1 of the fork split: the bottom half m + 1 of the 29-prime run is composite and
squarefree, and every fork prime p ∣ m + 1 has a prime clean half p' = ordCompl₂(1 + p), a large
prime of S that does not divide 2^a + 1. Each p' is fed only by p, each p only by the bottom
r = 2m + 1. Go one generation lower, to ordCompl₂(1 + p').

Proved here:
* Order bound (`fork_order`): 2 has order > 29 modulo every fork prime p. If p ∣ 2^n - 1 with
  1 ≤ n ≤ 29, then p divides 2^n·(m+1) - (2^n - 1) = 2^n·m + 1, a prime of S larger than
  m + 1 ≥ p.
* Exceptional: some p' lies in the budget set B of R2 (`exceptional_parents`). Two seeds never
  share such a p': p' ∤ c, so by `demand_budget` it is the odd half of a single prime p of S,
  and p in turn divides the odd half of a single prime 2m + 1 of S, which fixes m and the seed.
  So there are at most |B| of them.
* Otherwise every p' has a clean half: squarefree, with large primes of S that do not divide
  2^a + 1 (`half_support`).

Left open:
* H1: every second-generation half is prime (each branch goes on as a chain).
* H2: some p' is a Mersenne prime 2^j - 1 (a Mersenne leaf).
* H3: some second-generation half is composite (a fork).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H2_R1_H1_R1

open scoped BigOperators Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2

/-- Every second-generation half is prime: each branch continues as a chain. -/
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
          (∀ p ∈ (m+1).primeFactors, (ordCompl[2] (1+p)).Prime) ∧
          (∀ p ∈ (m+1).primeFactors, ∀ n : ℕ, 1 ≤ n → n ≤ 29 → ¬ p ∣ 2^n-1) ∧
          (∀ p ∈ (m+1).primeFactors, Squarefree (ordCompl[2] (1+ordCompl[2] (1+p))) ∧
            ∀ r ∈ (ordCompl[2] (1+ordCompl[2] (1+p))).primeFactors,
              max c M < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
          ∀ p ∈ (m+1).primeFactors, (ordCompl[2] (1+ordCompl[2] (1+p))).Prime)).card ≤ K

/-- Some first-generation half is a Mersenne prime: a Mersenne leaf. -/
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
          (∀ p ∈ (m+1).primeFactors, (ordCompl[2] (1+p)).Prime) ∧
          (∀ p ∈ (m+1).primeFactors, ∀ n : ℕ, 1 ≤ n → n ≤ 29 → ¬ p ∣ 2^n-1) ∧
          (∀ p ∈ (m+1).primeFactors, Squarefree (ordCompl[2] (1+ordCompl[2] (1+p))) ∧
            ∀ r ∈ (ordCompl[2] (1+ordCompl[2] (1+p))).primeFactors,
              max c M < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
          ∃ p ∈ (m+1).primeFactors, ∃ j : ℕ, 1 + ordCompl[2] (1+p) = 2^j)).card ≤ K

/-- Some second-generation half is composite: a fork. -/
def H3 : Prop :=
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
          (∀ p ∈ (m+1).primeFactors, (ordCompl[2] (1+p)).Prime) ∧
          (∀ p ∈ (m+1).primeFactors, ∀ n : ℕ, 1 ≤ n → n ≤ 29 → ¬ p ∣ 2^n-1) ∧
          (∀ p ∈ (m+1).primeFactors, Squarefree (ordCompl[2] (1+ordCompl[2] (1+p))) ∧
            ∀ r ∈ (ordCompl[2] (1+ordCompl[2] (1+p))).primeFactors,
              max c M < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
          ∃ p ∈ (m+1).primeFactors, ¬ (ordCompl[2] (1+ordCompl[2] (1+p))).Prime ∧
          ordCompl[2] (1+ordCompl[2] (1+p)) ≠ 1)).card ≤ K

theorem bottom_half {m : ℕ} (h : 2 ∣ m) : ordCompl[2] (1 + (2*m+1)) = m+1 := by
  have shift : 1 + (2*m+1) = 2^1*(m+1) := by ring
  rw [shift, Nat.ordCompl_self_pow_mul _ _ Nat.prime_two]
  apply (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr
  right
  omega

theorem mersenne_of_half {p : ℕ} (h : ordCompl[2] (1+p) = 1) :
    1 + p = 2^((1+p).factorization 2) := by
  have := Nat.ordProj_mul_ordCompl_eq_self (1+p) 2
  rw [h, mul_one] at this
  exact this.symm

/-- 2 has order larger than 29 modulo every prime factor of the bottom half m + 1. -/
theorem fork_order {S : Finset ℕ} {m p n : ℕ} (hS : ∀ q ∈ S, q.Prime) (m0 : 0 < m)
    (chain : ∀ j < 28, 2^(j+1)*m+1 ∈ S) (top : 2^29*m+1 ∈ S) (hp : p ∈ (m+1).primeFactors)
    (n1 : 1 ≤ n) (n29 : n ≤ 29) : ¬ p ∣ 2^n-1 := by
  intro hd
  have ws : 2^n*m+1 ∈ S := by
    rcases n29.eq_or_lt with h | h
    · rw [h]; exact top
    · have := chain (n-1) (by omega)
      rwa [Nat.sub_add_cancel n1] at this
  have pp := Nat.prime_of_mem_primeFactors hp
  have ph := Nat.dvd_of_mem_primeFactors hp
  have hN : 1 ≤ 2^n := Nat.one_le_two_pow
  have eq : 2^n*(m+1) = (2^n*m+1) + (2^n-1) := by
    zify [hN]
    ring
  have pw : p ∣ 2^n*m+1 := by
    have := Dvd.dvd.mul_left ph (2^n)
    rw [eq] at this
    exact (Nat.dvd_add_left hd).mp this
  have peq := (Nat.prime_dvd_prime_iff_eq pp (hS _ ws)).mp pw
  have ple := Nat.le_of_dvd (by omega) ph
  have h2 : 2 ≤ 2^n := by
    calc 2 = 2^1 := rfl
      _ ≤ 2^n := Nat.pow_le_pow_right (by norm_num) n1
  have := Nat.mul_le_mul_right m h2
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H2_R1.H1 := by
  classical
  intro h1 h2 h3 c hc hpow
  obtain ⟨M₁, K₁, hK₁⟩ := h1 c hc hpow
  obtain ⟨M₂, K₂, hK₂⟩ := h2 c hc hpow
  obtain ⟨M₃, K₃, hK₃⟩ := h3 c hc hpow
  let M := max M₁ (max M₂ M₃)
  let Z := max c M
  let budget := ∑ p ∈ Finset.range (Z+1), (c.factorization p+1)
  refine ⟨M, budget + (K₁ + (K₂ + K₃)), ?_⟩
  intro a S
  dsimp only
  intro ha ht card box hp bal
  specialize hK₁ a S ha ht card box hp bal
  specialize hK₂ a S ha ht card box hp bal
  specialize hK₃ a S ha ht card box hp bal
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
          (∀ p ∈ (m+1).primeFactors, (ordCompl[2] (1+p)).Prime) ∧
          (∀ p ∈ (m+1).primeFactors, ∀ n : ℕ, 1 ≤ n → n ≤ 29 → ¬ p ∣ 2^n-1) ∧
          (∀ p ∈ (m+1).primeFactors, Squarefree (ordCompl[2] (1+ordCompl[2] (1+p))) ∧
            ∀ r ∈ (ordCompl[2] (1+ordCompl[2] (1+p))).primeFactors,
              max c M₁ < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
          ∀ p ∈ (m+1).primeFactors, (ordCompl[2] (1+ordCompl[2] (1+p))).Prime)
  let A₂ := S.filter (fun q => q ∣ F ∧
        ∃ m : ℕ, q = 2^29*m+1 ∧ 2 ^ (t - 27) ∣ m ∧ max 29 (max c M₂) < m ∧
          (∀ j < 28, 2^(j+1)*m+1 ∈ S) ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ m) ∧
          ¬ (m+1).Prime ∧ Squarefree (m+1) ∧
          (∀ p ∈ (m+1).primeFactors, max c M₂ < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            Squarefree (ordCompl[2] (1+p)) ∧
            ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, max c M₂ < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
          (∀ p ∈ (m+1).primeFactors, (ordCompl[2] (1+p)).Prime) ∧
          (∀ p ∈ (m+1).primeFactors, ∀ n : ℕ, 1 ≤ n → n ≤ 29 → ¬ p ∣ 2^n-1) ∧
          (∀ p ∈ (m+1).primeFactors, Squarefree (ordCompl[2] (1+ordCompl[2] (1+p))) ∧
            ∀ r ∈ (ordCompl[2] (1+ordCompl[2] (1+p))).primeFactors,
              max c M₂ < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
          ∃ p ∈ (m+1).primeFactors, ∃ j : ℕ, 1 + ordCompl[2] (1+p) = 2^j)
  let A₃ := S.filter (fun q => q ∣ F ∧
        ∃ m : ℕ, q = 2^29*m+1 ∧ 2 ^ (t - 27) ∣ m ∧ max 29 (max c M₃) < m ∧
          (∀ j < 28, 2^(j+1)*m+1 ∈ S) ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ m) ∧
          ¬ (m+1).Prime ∧ Squarefree (m+1) ∧
          (∀ p ∈ (m+1).primeFactors, max c M₃ < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            Squarefree (ordCompl[2] (1+p)) ∧
            ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, max c M₃ < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
          (∀ p ∈ (m+1).primeFactors, (ordCompl[2] (1+p)).Prime) ∧
          (∀ p ∈ (m+1).primeFactors, ∀ n : ℕ, 1 ≤ n → n ≤ 29 → ¬ p ∣ 2^n-1) ∧
          (∀ p ∈ (m+1).primeFactors, Squarefree (ordCompl[2] (1+ordCompl[2] (1+p))) ∧
            ∀ r ∈ (ordCompl[2] (1+ordCompl[2] (1+p))).primeFactors,
              max c M₃ < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
          ∃ p ∈ (m+1).primeFactors, ¬ (ordCompl[2] (1+ordCompl[2] (1+p))).Prime ∧
          ordCompl[2] (1+ordCompl[2] (1+p)) ≠ 1)
  change A₁.card ≤ K₁ at hK₁
  change A₂.card ≤ K₂ at hK₂
  change A₃.card ≤ K₃ at hK₃
  have pc : c ≤ Z := le_max_left ..
  have b1 : M₁ ≤ M := le_max_left ..
  have b2 : M₂ ≤ M := (le_max_left M₂ M₃).trans (le_max_right ..)
  have b3 : M₃ ≤ M := (le_max_right M₂ M₃).trans (le_max_right ..)
  have z1 : max c M₁ ≤ Z := max_le pc (b1.trans (le_max_right ..))
  have z2 : max c M₂ ≤ Z := max_le pc (b2.trans (le_max_right ..))
  have z3 : max c M₃ ≤ Z := max_le pc (b3.trans (le_max_right ..))
  have m1 : max 29 (max c M₁) ≤ max 29 (max c M) := max_le_max_left 29 (max_le_max_left c b1)
  have m2 : max 29 (max c M₂) ≤ max 29 (max c M) := max_le_max_left 29 (max_le_max_left c b2)
  have m3 : max 29 (max c M₃) ≤ max 29 (max c M) := max_le_max_left 29 (max_le_max_left c b3)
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
  let rel := fun (q x : ℕ) => ∃ p m : ℕ, p ∈ S ∧ x ∣ d p ∧ x.Prime ∧ Z < x ∧
    q = 2^29*m+1 ∧ 2 ∣ m ∧ 2*m+1 ∈ S ∧ p ∣ m+1 ∧ p.Prime ∧ Z < p
  let X := S.filter (fun q => ∃ x ∈ B, rel q x)
  have uniq (x w₁ w₂ : ℕ) (xp : x.Prime) (xz : Z < x) (s1 : w₁ ∈ S) (s2 : w₂ ∈ S)
      (d1 : x ∣ d w₁) (d2 : x ∣ d w₂) : w₁ = w₂ := by
    have nc : ¬ x ∣ c := fun h => by
      have := Nat.le_of_dvd hc.pos h
      omega
    have one := demand_budget hc.pos.ne' prime pos div xp
    rw [Nat.factorization_eq_zero_of_not_dvd nc] at one
    have le1 : (S.filter (fun r => x ∣ d r)).card ≤ 1 := by
      split at one <;> omega
    exact Finset.card_le_one.mp le1 _ (Finset.mem_filter.mpr ⟨s1, d1⟩) _
      (Finset.mem_filter.mpr ⟨s2, d2⟩)
  have hX : X.card ≤ B.card := by
    apply Finset.card_le_card_of_forall_subsingleton rel
    · intro q hq
      obtain ⟨-, x, xB, hr⟩ := Finset.mem_filter.mp hq
      exact ⟨x, xB, hr⟩
    · intro x _ y hy z hz
      obtain ⟨-, p₁, m₁, ps1, xd1, xp, xz, hy1, e1, rs1, pd1, pp1, pz1⟩ := hy
      obtain ⟨-, p₂, m₂, ps2, xd2, -, -, hz1, e2, rs2, pd2, -, -⟩ := hz
      have ep : p₁ = p₂ := uniq x p₁ p₂ xp xz ps1 ps2 xd1 xd2
      subst ep
      have er : 2*m₁+1 = 2*m₂+1 := uniq p₁ _ _ pp1 pz1 rs1 rs2
        (by show p₁ ∣ ordCompl[2] (1 + (2*m₁+1)); rw [bottom_half e1]; exact pd1)
        (by show p₁ ∣ ordCompl[2] (1 + (2*m₂+1)); rw [bottom_half e2]; exact pd2)
      rw [hy1, hz1]
      have : m₁ = m₂ := by omega
      rw [this]
  have incl : S.filter (fun q => q ∣ F ∧
        ∃ m : ℕ, q = 2^29*m+1 ∧ 2 ^ (t - 27) ∣ m ∧ max 29 (max c M) < m ∧
          (∀ j < 28, 2^(j+1)*m+1 ∈ S) ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ m) ∧
          ¬ (m+1).Prime ∧ Squarefree (m+1) ∧
          (∀ p ∈ (m+1).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            Squarefree (ordCompl[2] (1+p)) ∧
            ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, max c M < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
          ∀ p ∈ (m+1).primeFactors, (ordCompl[2] (1+p)).Prime)
        ⊆ X ∪ (A₁ ∪ (A₂ ∪ A₃)) := by
    intro q qh
    obtain ⟨qs, qf, m, qm, hdv, hlt, chain, six, np, sf, fork, hprime⟩ :=
      Finset.mem_filter.mp qh
    have two : 2 ∣ m := (pow_dvd_pow 2 (by omega : 1 ≤ t - 27)).trans (by simpa using hdv)
    have h0 : 2*m+1 ∈ S := by
      have := chain 0 (by norm_num)
      simpa using this
    have top : 2^29*m+1 ∈ S := qm ▸ qs
    have hS (p : ℕ) (pf : p ∈ (m+1).primeFactors) : d p ∈ S ∧ Z < d p := by
      have mem : d p ∈ (d p).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hprime p pf, dvd_refl _, (hprime p pf).ne_zero⟩
      have := (fork p pf).2.2.2.2 (d p) mem
      exact ⟨this.2.1, this.1⟩
    by_cases ex : ∃ p ∈ (m+1).primeFactors, d p ∈ B
    · apply Finset.mem_union_left
      obtain ⟨p, pf, pB⟩ := ex
      exact Finset.mem_filter.mpr ⟨qs, d p, pB, p, m, (fork p pf).2.1, dvd_refl _,
        hprime p pf, (hS p pf).2, qm, two, h0, Nat.dvd_of_mem_primeFactors pf,
        Nat.prime_of_mem_primeFactors pf, (fork p pf).1⟩
    apply Finset.mem_union_right
    push_neg at ex
    have clean (p : ℕ) (pf : p ∈ (m+1).primeFactors) :
        Squarefree (d (d p)) ∧ ∀ r ∈ (d (d p)).primeFactors, Z < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1 := by
      have ps := (hS p pf).1
      exact half_support (seed := 2^a+1) (h := d (d p)) hc.pos.ne' (by positivity) (pos _ ps)
        prime (separate _ ps) (fun r hr => ⟨pc, hclean _ ps (ex p pf) r hr⟩)
    have ord (p : ℕ) (pf : p ∈ (m+1).primeFactors) :
        ∀ n : ℕ, 1 ≤ n → n ≤ 29 → ¬ p ∣ 2^n-1 :=
      fun n n1 n29 => fork_order prime (by omega) chain top pf n1 n29
    by_cases allp : ∀ p ∈ (m+1).primeFactors, (ordCompl[2] (1+ordCompl[2] (1+p))).Prime
    · apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨qs, qf, m, qm, hdv, m1.trans_lt hlt, chain, six, np, sf,
        fun p pf => ⟨z1.trans_lt (fork p pf).1, (fork p pf).2.1, (fork p pf).2.2.1,
          (fork p pf).2.2.2.1,
          fun r hr => ⟨z1.trans_lt ((fork p pf).2.2.2.2 r hr).1,
            ((fork p pf).2.2.2.2 r hr).2⟩⟩, hprime, ord,
        fun p pf => ⟨(clean p pf).1,
          fun r hr => ⟨z1.trans_lt ((clean p pf).2 r hr).1, ((clean p pf).2 r hr).2⟩⟩, allp⟩
    apply Finset.mem_union_right
    push_neg at allp
    obtain ⟨p, pf, npr⟩ := allp
    by_cases one : ordCompl[2] (1+ordCompl[2] (1+p)) = 1
    · apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨qs, qf, m, qm, hdv, m2.trans_lt hlt, chain, six, np, sf,
        fun p pf => ⟨z2.trans_lt (fork p pf).1, (fork p pf).2.1, (fork p pf).2.2.1,
          (fork p pf).2.2.2.1,
          fun r hr => ⟨z2.trans_lt ((fork p pf).2.2.2.2 r hr).1,
            ((fork p pf).2.2.2.2 r hr).2⟩⟩, hprime, ord,
        fun p pf => ⟨(clean p pf).1,
          fun r hr => ⟨z2.trans_lt ((clean p pf).2 r hr).1, ((clean p pf).2 r hr).2⟩⟩,
        p, pf, _, mersenne_of_half one⟩
    · apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨qs, qf, m, qm, hdv, m3.trans_lt hlt, chain, six, np, sf,
        fun p pf => ⟨z3.trans_lt (fork p pf).1, (fork p pf).2.1, (fork p pf).2.2.1,
          (fork p pf).2.2.2.1,
          fun r hr => ⟨z3.trans_lt ((fork p pf).2.2.2.2 r hr).1,
            ((fork p pf).2.2.2.2 r hr).2⟩⟩, hprime, ord,
        fun p pf => ⟨(clean p pf).1,
          fun r hr => ⟨z3.trans_lt ((clean p pf).2 r hr).1, ((clean p pf).2 r hr).2⟩⟩,
        p, pf, npr, one⟩
  have bb : B.card ≤ budget := hB
  exact (Finset.card_le_card incl).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add (hX.trans bb) ((Finset.card_union_le ..).trans (Nat.add_le_add hK₁
      ((Finset.card_union_le ..).trans (Nat.add_le_add hK₂ hK₃))))))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H2_R1_H1_R1
