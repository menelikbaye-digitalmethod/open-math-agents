import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R2

/-! A largest prime with a composite odd half-shift ascends through prime half-shifts.
The ascent ends at a seed prime or immediately below a prime with a higher two-adic shift.
The two hypotheses bound the possible starting primes in these respective cases. -/

namespace Erdos1052BranchAscent

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)

private theorem parent_half {r p : ℕ} (rPrime : r.Prime) (rTwo : r ≠ 2)
    (pPrime : p.Prime) (pTwo : p ≠ 2) (divides : r ∣ p+1) : r ∣ (p+1)/2 := by
  have noTwo : ¬ r ∣ 2 := fun h => rTwo ((Nat.dvd_prime_two_le Nat.prime_two rPrime.two_le).mp h)
  obtain ⟨k, hk⟩ := pPrime.odd_of_ne_two pTwo
  have heq : p+1=2*((p+1)/2) := by omega
  rw [heq] at divides
  exact (rPrime.dvd_mul.mp divides).resolve_left noTwo

private theorem prime_source {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (hr : r∈n.primeFactors) (hrTwo : r≠2) :
    (r ∣ 1 + 2^n.factorization 2 ∨ r ∣ 1 + 3^n.factorization 3) ∨ ∃ p ∈ n.primeFactors, r < p ∧ r ∣ p+1 := by
  have hrP := Nat.prime_of_mem_primeFactors hr
  have hprod : r ∣ ∏ p ∈ n.primeFactors, (1+p^n.factorization p) := by
    rw [prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hr) 2
  obtain ⟨p, hp, hd⟩ := (hrP.prime.dvd_finsetProd_iff _).mp hprod
  by_cases h2 : p=2
  · exact Or.inl (Or.inl (h2 ▸ hd))
  by_cases h3 : p=3
  · exact Or.inl (Or.inr (h3 ▸ hd))
  have hpP := Nat.prime_of_mem_primeFactors hp
  have positive := hpP.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
  have hpow : n.factorization p=1 := by
    by_contra h
    exact h3 ((repeated p).mp ⟨hpP,h2,(hpP.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  rw [hpow,pow_one,Nat.add_comm] at hd
  have hhalf := parent_half hrP hrTwo hpP h2 hd
  have hle := Nat.le_of_dvd (by have := hpP.two_le; omega : 0 < (p+1)/2) hhalf
  exact Or.inr ⟨p,hp,by have := hrP.two_le; omega,hd⟩

private theorem advance_zero {r : ℕ} (hr : 0 < r) : (2^0 * (r-1) + 1) = r := by
  simp only [pow_zero,one_mul]
  omega

private theorem advance_splice {r p k : ℕ} (heq : p = 2*(r-1)+1) :
    (2^(k+1) * (r-1) + 1) = (2^k * (p-1) + 1) := by
  have hsub : p-1=2*(r-1) := by omega
  simp only [pow_succ,hsub,mul_assoc]

/-- If every larger low-two-adic prime has a prime half-shift, a Cunningham ascent stops
at a core seed or at a parent with a high-two-adic shift. -/
theorem stop_ascent {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (hq : q ∈ n.primeFactors) (hq3 : 3 < q)
    (larger : ∀ p ∈ n.primeFactors, q < p → ¬4 ∣ p+1 → ((p+1)/2).Prime) :
    ∃ k, (∀ i ≤ k, (2^i * (q - 1) + 1) ∈ n.primeFactors) ∧
      (((2^k * (q - 1) + 1) ∣ 1 + 2^n.factorization 2 ∨ (2^k * (q - 1) + 1) ∣ 1 + 3^n.factorization 3) ∨ (∃ parent ∈ n.primeFactors, 4 ∣ parent+1 ∧ (2^k * (q - 1) + 1) ∣ parent+1)) := by
  have loop : ∀ d r, n-r=d → q ≤ r → r∈n.primeFactors →
      ∃ k, (∀ i ≤ k, (2^i * (r - 1) + 1) ∈ n.primeFactors) ∧
        (((2^k * (r - 1) + 1) ∣ 1 + 2^n.factorization 2 ∨ (2^k * (r - 1) + 1) ∣ 1 + 3^n.factorization 3) ∨ (∃ parent ∈ n.primeFactors, 4 ∣ parent+1 ∧ (2^k * (r - 1) + 1) ∣ parent+1)) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro r heq hqr hr
      have hr2 : r ≠ 2 := by omega
      have hrpos : 0 < r := by omega
      have stop (hend : (r ∣ 1 + 2^n.factorization 2 ∨ r ∣ 1 + 3^n.factorization 3) ∨ (∃ parent ∈ n.primeFactors, 4 ∣ parent+1 ∧ r ∣ parent+1)) :
          ∃ k, (∀ i ≤ k, (2^i * (r - 1) + 1)∈n.primeFactors) ∧
            (((2^k * (r - 1) + 1) ∣ 1 + 2^n.factorization 2 ∨ (2^k * (r - 1) + 1) ∣ 1 + 3^n.factorization 3) ∨ (∃ parent ∈ n.primeFactors, 4 ∣ parent+1 ∧ (2^k * (r - 1) + 1) ∣ parent+1)) := by
        refine ⟨0, ?_, ?_⟩
        · intro i hi
          have hzero : i=0 := by omega
          simpa only [hzero,advance_zero hrpos] using hr
        · simpa only [advance_zero hrpos] using hend
      rcases prime_source hn repeated hr hr2 with hs | ⟨p,hp,hrp,hrd⟩
      · exact stop (Or.inl hs)
      by_cases hi : 4 ∣ p+1
      · exact stop (Or.inr ⟨p,hp,hi,hrd⟩)
      have pp := Nat.prime_of_mem_primeFactors hp
      have rp := Nat.prime_of_mem_primeFactors hr
      have halfP := larger p hp (by omega) hi
      have divHalf := parent_half rp hr2 pp (by omega) hrd
      have eqHalf := (Nat.dvd_prime_two_le halfP rp.two_le).mp divHalf
      obtain ⟨t, ht⟩ := pp.odd_of_ne_two (by omega : p≠2)
      have hpEq : p=2*(r-1)+1 := by omega
      have hpN := Nat.le_of_dvd hn.2 (Nat.dvd_of_mem_primeFactors hp)
      obtain ⟨k,hk,hend⟩ := ih (n-p) (by omega) p rfl (by omega) hp
      refine ⟨k+1, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => simpa only [advance_zero hrpos] using hr
        | succ i =>
          rw [advance_splice (k:=i) hpEq]
          exact hk i (by omega)
      · simpa only [advance_splice (k:=k) hpEq] using hend
  exact loop (n-q) q rfl le_rfl hq


-- The length argument is adapted from the checked proof of the sibling H3.
theorem chain_short : ∀ p k : ℕ, 3 ≤ p → p.Prime →
    (∀ i ≤ k, (2^i * (p-1) + 1).Prime) → k < p := by
  intro p k hp3 hp hall
  by_contra hk
  have h := hall (p - 1) (by omega)
  have hcop : Nat.Coprime 2 p :=
    (Nat.coprime_primes Nat.prime_two hp).2 (by omega)
  have hf := Nat.ModEq.pow_totient hcop
  rw [Nat.totient_prime hp] at hf
  have hmod : 2 ^ (p - 1) % p = 1 := by
    have h1 : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
    unfold Nat.ModEq at hf
    omega
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hdm := Nat.div_add_mod (2 ^ (q + 1 - 1)) (q + 1)
  rw [hmod] at hdm
  rw [Nat.add_sub_cancel] at hdm h
  obtain ⟨t, ht⟩ : ∃ t, 2 ^ q = (q + 1) * t + 1 := ⟨2 ^ q / (q + 1), hdm.symm⟩
  have h4 : 2 ≤ 2 ^ q := by
    have h5 : 2 ^ 1 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using h5
  have ht1 : 1 ≤ t := by
    by_contra h0
    have h00 : t = 0 := by omega
    rw [h00] at ht
    omega
  have hd : (q + 1) ∣ 2 ^ q * q + 1 := ⟨1 + t * q, by rw [ht]; ring⟩
  have heq := (Nat.prime_dvd_prime_iff_eq hp h).1 hd
  have hbig : q + 1 < 2 ^ q * q + 1 := by nlinarith
  omega

/-- A starting prime two modulo three has no prime successor in this chain. -/
theorem no_chain_two_mod_three {q k : ℕ} (hq : 3 < q) (hmod : q % 3 = 2)
    (hchain : ∀ i ≤ k, (2^i * (q-1) + 1).Prime) : k=0 := by
  by_contra hnz
  have hprime := hchain 1 (by omega)
  have hdiv : 3 ∣ 2^1 * (q-1) + 1 := by norm_num; omega
  have eql := (Nat.dvd_prime_two_le hprime (by decide : 2 ≤ 3)).mp hdiv
  norm_num at eql
  omega

end Erdos1052BranchAscent

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R2_H2_R1

open Finset Erdos1052BranchAscent

/-- Bound the largest composite odd half-shift if its ascent reaches a core seed. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n q k : ℕ, (Erdos1052.IsUnitaryPerfect n ∧
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) ∧
    800 < n.factorization 3 ∧
    n.factorization 3 % 4 ≠ 2 ∧
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) ∧
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) ∧
    (∀ d ∈ ({31, 40, 41, 43, 44, 47, 49, 53, 58, 61, 71, 73, 79, 88, 89, 92, 93, 101, 103, 104, 107, 109,
        113, 127, 128, 129, 136, 137, 139, 148, 151, 159, 161, 163, 164, 166, 167, 172, 173,
        174, 176, 178, 179, 181, 183, 184, 187, 188, 191, 193, 194, 197, 199, 200} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d)) → (q ∈ n.primeFactors ∧ ¬4 ∣ q+1 ∧ ¬((q+1)/2).Prime ∧
    ∀ p ∈ n.primeFactors, ¬4 ∣ p+1 → ¬((p+1)/2).Prime → p ≤ q) → 3 < q →
    (∀ i ≤ k, (2^i * (q - 1) + 1) ∈ n.primeFactors) →
    k < q → (q % 3 = 2 → k = 0) → ((2^k * (q - 1) + 1) ∣ 1 + 2^n.factorization 2 ∨ (2^k * (q - 1) + 1) ∣ 1 + 3^n.factorization 3) → q ≤ A

/-- Bound the largest composite odd half-shift if its ascent meets a high-two-adic supplier. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n q k : ℕ, (Erdos1052.IsUnitaryPerfect n ∧
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) ∧
    800 < n.factorization 3 ∧
    n.factorization 3 % 4 ≠ 2 ∧
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) ∧
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) ∧
    (∀ d ∈ ({31, 40, 41, 43, 44, 47, 49, 53, 58, 61, 71, 73, 79, 88, 89, 92, 93, 101, 103, 104, 107, 109,
        113, 127, 128, 129, 136, 137, 139, 148, 151, 159, 161, 163, 164, 166, 167, 172, 173,
        174, 176, 178, 179, 181, 183, 184, 187, 188, 191, 193, 194, 197, 199, 200} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d)) → (q ∈ n.primeFactors ∧ ¬4 ∣ q+1 ∧ ¬((q+1)/2).Prime ∧
    ∀ p ∈ n.primeFactors, ¬4 ∣ p+1 → ¬((p+1)/2).Prime → p ≤ q) → 3 < q →
    (∀ i ≤ k, (2^i * (q - 1) + 1) ∈ n.primeFactors) →
    k < q → (q % 3 = 2 → k = 0) → (∃ parent ∈ n.primeFactors, 4 ∣ parent+1 ∧ (2^k * (q - 1) + 1) ∣ parent+1) → q ≤ A

/-- It suffices to bound the maximal composite prime in the two terminal cases. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R2.H2 := by
  classical
  rintro ⟨A, seedBound⟩ ⟨B, highBound⟩
  refine ⟨max 3 (max A B), ?_⟩
  intro n hn hrep hexp hparity havoid₃ havoid₂₁ havoid₂₂ q hq hodd hcomp
  have hnAd : (Erdos1052.IsUnitaryPerfect n ∧
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) ∧
    800 < n.factorization 3 ∧
    n.factorization 3 % 4 ≠ 2 ∧
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) ∧
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) ∧
    (∀ d ∈ ({31, 40, 41, 43, 44, 47, 49, 53, 58, 61, 71, 73, 79, 88, 89, 92, 93, 101, 103, 104, 107, 109,
        113, 127, 128, 129, 136, 137, 139, 148, 151, 159, 161, 163, 164, 166, 167, 172, 173,
        174, 176, 178, 179, 181, 183, 184, 187, 188, 191, 193, 194, 197, 199, 200} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d)) := ⟨hn, hrep, hexp, hparity, havoid₃, havoid₂₁, havoid₂₂⟩
  let F := n.primeFactors.filter (fun p => ¬4 ∣ p+1 ∧ ¬((p+1)/2).Prime)
  have hqF : q ∈ F := Finset.mem_filter.mpr ⟨hq,hodd,hcomp⟩
  let Q := F.max' ⟨q,hqF⟩
  have hQF : Q∈F := Finset.max'_mem F ⟨q,hqF⟩
  have hqQ : q ≤ Q := Finset.le_max' F q hqF
  have hQ := Finset.mem_filter.mp hQF
  have maximal : (Q ∈ n.primeFactors ∧ ¬4 ∣ Q+1 ∧ ¬((Q+1)/2).Prime ∧
    ∀ p ∈ n.primeFactors, ¬4 ∣ p+1 → ¬((p+1)/2).Prime → p ≤ Q) := by
    refine ⟨hQ.1,hQ.2.1,hQ.2.2,?_⟩
    intro p hp hlow hcomposite
    exact Finset.le_max' F p (Finset.mem_filter.mpr ⟨hp,hlow,hcomposite⟩)
  by_cases h3 : 3 < Q
  · have bigger : ∀ p ∈ n.primeFactors, Q < p → ¬4 ∣ p+1 → ((p+1)/2).Prime := by
      intro p hp hlt hlow
      by_contra hcomposite
      exact (not_le_of_gt hlt) (maximal.2.2.2 p hp hlow hcomposite)
    obtain ⟨k, chain, stop⟩ := stop_ascent hn hrep hQ.1 h3 bigger
    have primeQ := Nat.prime_of_mem_primeFactors hQ.1
    have primesInChain := fun i hi => Nat.prime_of_mem_primeFactors (chain i hi)
    have lengthBound := chain_short Q k (by omega) primeQ primesInChain
    have noStep := fun hmod => no_chain_two_mod_three h3 hmod primesInChain
    rcases stop with core | high
    · exact hqQ.trans ((seedBound n Q k hnAd maximal h3 chain lengthBound noStep core).trans (by omega))
    · exact hqQ.trans ((highBound n Q k hnAd maximal h3 chain lengthBound noStep high).trans (by omega))
  · exact hqQ.trans (by omega)


/-- The open high-shift bound above this reduction would settle its second child. -/
theorem high_end_of_sibling : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R2.H1 → H2 := by
  rintro ⟨B, hB⟩
  refine ⟨B+1, ?_⟩
  rintro n q k ⟨hn,hrep,hexp,hparity,he,hj,hl⟩ _ hq _ _ _ ⟨parent,hp,hp4,hdiv⟩
  have hparent := hB n hn hrep hexp hparity he hj hl parent hp hp4
  have hdivle := Nat.le_of_dvd (by omega : 0 < parent+1) hdiv
  have hpow : 1 ≤ (2 : ℕ)^k := Nat.succ_le_of_lt (by positivity)
  have hmul := Nat.mul_le_mul_right (q-1) hpow
  simp only [one_mul] at hmul
  omega

/-- The original uniform estimate supplies both terminal-case estimates. -/
theorem estimates_necessary (bound : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R2.H2) : H1 ∧ H2 := by
  obtain ⟨A, hA⟩ := bound
  constructor
  · refine ⟨A, ?_⟩
    rintro n q k ⟨hn,hrep,hexp,hparity,he,hj,hl⟩ ⟨hq,hodd,hcomp,_⟩ _ _ _ _ _
    exact hA n hn hrep hexp hparity he hj hl q hq hodd hcomp
  · refine ⟨A, ?_⟩
    rintro n q k ⟨hn,hrep,hexp,hparity,he,hj,hl⟩ ⟨hq,hodd,hcomp,_⟩ _ _ _ _ _
    exact hA n hn hrep hexp hparity he hj hl q hq hodd hcomp

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R2_H2_R1
