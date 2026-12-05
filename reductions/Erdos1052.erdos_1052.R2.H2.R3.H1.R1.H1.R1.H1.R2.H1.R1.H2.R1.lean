import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1

/-!
# One more half below the prime run: the bottom coefficient `m + 1`

Here t = v₂(a) ≥ 28, so `2 ^ (t - 27) ∣ m` and m is even. The bottom prime of the run is
r = 2m + 1, and the odd part of 1 + r = 2(m + 1) is m + 1. So the balance equation has to feed
`m + 1` from S and from c, just like every other half of the run.

The parent R2 handles small odd factors with a budget (`exceptional_parents`). The same budget
works one level lower: only uniformly many bottoms r can have an odd half with a prime factor
≤ max c M, because they live in a set B whose size depends only on c and M. They are absorbed
here, with no hypothesis. Every other bottom has a clean odd half: `m + 1` is squarefree, and
each of its prime factors is a large prime of S that does not divide 2^a + 1 (`half_support`).

What is left splits by whether that clean half is prime. If it is, the second-kind Cunningham
chain is one term longer (H1). If not, it is a fork into at least two clean primes (H2).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1

open scoped BigOperators Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2

/-- The clean bottom half `m + 1` is itself prime: a longer run. -/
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
          (m+1).Prime ∧ max c M < m+1 ∧ m+1 ∈ S ∧ ¬ (m+1) ∣ 2^a+1)).card ≤ K

/-- The clean bottom half `m + 1` is composite: a squarefree fork into large primes of S. -/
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
          ∀ p ∈ (m+1).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1.H2 := by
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
          (m+1).Prime ∧ max c M₁ < m+1 ∧ m+1 ∈ S ∧ ¬ (m+1) ∣ 2^a+1)
  let A₂ := S.filter (fun q => q ∣ F ∧
        ∃ m : ℕ, q = 2^29*m+1 ∧ 2 ^ (t - 27) ∣ m ∧ max 29 (max c M₂) < m ∧
          (∀ j < 28, 2^(j+1)*m+1 ∈ S) ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ m) ∧
          ¬ (m+1).Prime ∧ Squarefree (m+1) ∧
          ∀ p ∈ (m+1).primeFactors, max c M₂ < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1)
  change A₁.card ≤ K₁ at hK₁
  change A₂.card ≤ K₂ at hK₂
  have pc : c ≤ Z := le_max_left ..
  have z1 : max c M₁ ≤ Z := max_le pc ((le_max_left M₁ M₂).trans (le_max_right ..))
  have z2 : max c M₂ ≤ Z := max_le pc ((le_max_right M₁ M₂).trans (le_max_right ..))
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
  obtain ⟨B, hB, hclean⟩ := exceptional_parents Z hc.pos.ne' prime pos div
  let E := B.image (fun r : ℕ => 2^28*(r-1)+1)
  have incl : S.filter (fun q => q ∣ F ∧
        ∃ m : ℕ, q = 2^29*m+1 ∧ 2 ^ (t - 27) ∣ m ∧ max 29 (max c M) < m ∧
          (∀ j < 28, 2^(j+1)*m+1 ∈ S) ∧
          ∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ m) ⊆ E ∪ (A₁ ∪ A₂) := by
    intro q qh
    obtain ⟨qs, qf, m, qm, hdv, hlt, chain, six⟩ := Finset.mem_filter.mp qh
    have two : 2 ∣ m := (pow_dvd_pow 2 (by omega : 1 ≤ t - 27)).trans (by simpa using hdv)
    obtain ⟨n, rfl⟩ := two
    have rs : 2^(0+1+1)*n+1 ∈ S := by
      have h0 := chain 0 (by norm_num)
      have e : 2^(0+1)*(2*n)+1 = 2^(0+1+1)*n+1 := by ring
      rwa [e] at h0
    have half : d (2^(0+1+1)*n+1) = 2^(0+1)*n+1 := odd_part_next n 0
    have mid : 2^(0+1)*n+1 = 2*n+1 := by ring
    by_cases rb : 2^(0+1+1)*n+1 ∈ B
    · apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨_, rb, ?_⟩
      rw [qm]
      have e : 2^(0+1+1)*n+1-1 = 4*n := by norm_num
      rw [e]; ring
    apply Finset.mem_union_right
    have separate : (2^a+1)*d (2^(0+1+1)*n+1) ∣ c * ∏ p ∈ S, p := by
      rw [← ledger, mul_assoc]
      exact Nat.mul_dvd_mul_left _ ((Finset.dvd_prod_of_mem d rs).trans (dvd_mul_left _ _))
    have hm : d (2^(0+1+1)*n+1) = 2*n+1 := half.trans mid
    rw [hm] at separate
    obtain ⟨sf, supp⟩ := half_support (h := 2*n+1) (seed := 2^a+1) hc.pos.ne' (by positivity)
      (by omega) prime separate (fun p ph => ⟨pc, hclean _ rs rb p (hm.symm ▸ ph)⟩)
    by_cases pr : (2*n+1).Prime
    · apply Finset.mem_union_left
      have self : 2*n+1 ∈ (2*n+1).primeFactors := Nat.mem_primeFactors.mpr ⟨pr, dvd_refl _, by omega⟩
      obtain ⟨big, mem, nd⟩ := supp _ self
      exact Finset.mem_filter.mpr ⟨qs, qf, 2*n, qm, hdv,
        lt_of_le_of_lt (max_le_max_left 29 (max_le_max_left c (le_max_left M₁ M₂))) hlt,
        chain, six, pr, z1.trans_lt big, mem, nd⟩
    · apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨qs, qf, 2*n, qm, hdv,
        lt_of_le_of_lt (max_le_max_left 29 (max_le_max_left c (le_max_right M₁ M₂))) hlt,
        chain, six, pr, sf, fun p ph => ⟨z2.trans_lt (supp p ph).1, (supp p ph).2⟩⟩
  have ee : E.card ≤ budget := Finset.card_image_le.trans hB
  exact (Finset.card_le_card incl).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add ee ((Finset.card_union_le ..).trans (Nat.add_le_add hK₁ hK₂))))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1
