import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2

/-!
Break an orbit of odd parts at every step that removes more than one
factor of two. Read backwards, each intervening block is a Cunningham
chain of the second kind: its entries are 1 + 2^i (r - 1). Bounds B on
the lengths of these blocks and E on the number of breaks
give a bound (E + 1)(max B 1 + 1) on the first exit time. A block of at
least two links must start at 1 modulo 3 and end before exponent r - 1.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R1

/-- Bounded length of explicit Cunningham chains contained in the support. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    (¬ (¬7 ∣ c ∧ ¬13 ∣ c ∧
      91 ∣ ∏ p ∈ c.primeFactors, (1+p^c.factorization p))) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
      ∀ r k : ℕ, 3 ≤ r → r % 3 = 1 → k < r-1 →
        (∀ i ≤ k, 2^i * (r-1) + 1 ∈ S) → k ≤ B

/-- Bounded number of non-Cunningham steps along any segment inside the support. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    (¬ (¬7 ∣ c ∧ ¬13 ∣ c ∧
      91 ∣ ∏ p ∈ c.primeFactors, (1+p^c.factorization p))) →
    ∃ E : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
      let d := fun x : ℕ => ordCompl[2] (1+x)
      ∀ p k : ℕ, (∀ i ≤ k, d^[i] p ∈ S) →
        (∑ i ∈ Finset.range k, if 1 + d^[i] p = 2 * d (d^[i] p) then 0 else 1) ≤ E

/-- Two links already force the base to be 1 modulo 3. At exponent r-1
Fermat produces a multiple of r strictly larger than r, ending the chain. -/
theorem sieve {S : Finset ℕ} {r k : ℕ} (prime : ∀ x ∈ S, Nat.Prime x)
    (hr : 3 ≤ r) (hk : 2 ≤ k) (chain : ∀ i ≤ k, 2^i * (r-1) + 1 ∈ S) :
    r % 3 = 1 ∧ k < r-1 := by
  have hrp : r.Prime := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ r)] using prime _ (chain 0 (by omega))
  have hfirst := prime _ (chain 1 (by omega))
  have hsecond := prime _ (chain 2 hk)
  norm_num at hfirst hsecond
  constructor
  · by_contra h
    by_cases h0 : r % 3 = 0
    · have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hrp).mp
        (Nat.dvd_of_mod_eq_zero h0)
      subst r
      norm_num at hsecond
    · have hd : 3 ∣ 2 * (r-1) + 1 := by omega
      have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hfirst).mp hd
      omega
  · by_contra! hj
    have finalPrime := prime _ (chain (r-1) hj)
    have hcop : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hrp).mpr (by omega)
    have fermat := Nat.ModEq.pow_card_sub_one_eq_one hrp hcop
    have hm : Nat.ModEq r (2^(r-1) * (r-1) + 1) r := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ r)] using
        (fermat.mul_right (r-1)).add_right 1
    have he := (Nat.prime_dvd_prime_iff_eq hrp finalPrime).mp
      (Nat.modEq_zero_iff_dvd.mp (hm.trans (dvd_refl r).modEq_zero_nat))
    have hlarge : 2 ≤ (2 : ℕ)^(r-1) := by
      simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ r-1))
    nlinarith [Nat.mul_le_mul_right (r-1) hlarge, Nat.sub_add_cancel (by omega : 1 ≤ r)]

/-- Keep the terminal value and length of the initial Cunningham block.
An exceptional step closes a block and costs at most B+1 in total length. -/
theorem decompose (d : ℕ → ℕ) {S : Finset ℕ} {B : ℕ}
    (large : ∀ p ∈ S, 3 ≤ p)
    (block : ∀ r k : ℕ, 3 ≤ r → (∀ i ≤ k, 2^i * (r-1) + 1 ∈ S) → k ≤ B)
    (k p : ℕ) (path : ∀ i ≤ k, d^[i] p ∈ S) :
    ∃ r t : ℕ, 3 ≤ r ∧ p = 2^t * (r-1) + 1 ∧
      (∀ i ≤ t, 2^i * (r-1) + 1 ∈ S) ∧ k ≤ (B+1) * (∑ i ∈ Finset.range k, if 1 + d^[i] p = 2 * d (d^[i] p) then 0 else 1) + t := by
  induction k generalizing p with
  | zero =>
    have hp : p ∈ S := path 0 le_rfl
    have h3 := large p hp
    refine ⟨p, 0, h3, by simp; omega, ?_, by simp⟩
    intro i hi
    have : i = 0 := by omega
    simpa [this, Nat.sub_add_cancel (by omega : 1 ≤ p)] using hp
  | succ k ih =>
    have hp : p ∈ S := path 0 (Nat.zero_le _)
    have h3 := large p hp
    have tailPath : ∀ i ≤ k, d^[i] (d p) ∈ S := by
      intro i hi
      simpa only [Function.iterate_succ_apply] using path (i+1) (by omega)
    obtain ⟨r, t, hr, ht, hchain, hlength⟩ := ih (d p) tailPath
    by_cases h : 1 + p = 2 * d p
    · have hext : p = 2^(t+1) * (r-1) + 1 := by
        rw [pow_succ, Nat.mul_right_comm]
        omega
      refine ⟨r, t+1, hr, hext, ?_, ?_⟩
      · intro i hi
        by_cases hit : i = t+1
        · simpa only [hit, ← hext] using hp
        · exact hchain i (by omega)
      · rw [Finset.sum_range_succ', Function.iterate_zero_apply, if_pos h, Nat.add_zero]
        simpa only [Function.iterate_succ_apply, Nat.add_zero] using! (Nat.succ_le_succ hlength)
    · refine ⟨p, 0, h3, by simp; omega, ?_, ?_⟩
      · intro i hi
        have : i = 0 := by omega
        simpa [this, Nat.sub_add_cancel (by omega : 1 ≤ p)] using hp
      · have hcap := block r t hr hchain
        rw [Finset.sum_range_succ', Function.iterate_zero_apply, if_neg h]
        simp only [Function.iterate_succ_apply, Nat.mul_add, Nat.mul_one, Nat.add_zero]
        exact (Nat.succ_le_succ hlength).trans (Nat.add_le_add_left (Nat.succ_le_succ hcap) _)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2.H2 := by
  intro h1 h2 c hc hpow hcard hsurvive
  obtain ⟨B, hB⟩ := h1 c hc hpow hcard hsurvive
  obtain ⟨E, hE⟩ := h2 c hc hpow hcard hsurvive
  let C := max B 1
  let L := (C+1)*E+C+1
  refine ⟨L, ?_⟩
  intro a S
  dsimp only
  intro ha hs hsub hpr heq p hp
  let d := fun x : ℕ => ordCompl[2] (1+x)
  by_contra! hstay
  have path : ∀ i ≤ L, d^[i] p ∈ S := by simpa [d] using hstay
  have block : ∀ r k : ℕ, 3 ≤ r → (∀ i ≤ k, 2^i * (r-1) + 1 ∈ S) → k ≤ C := by
    intro r k hr chain
    by_cases hk : 2 ≤ k
    · obtain ⟨hres, hlen⟩ := sieve (fun x hx => (hpr x hx).1) hr hk chain
      exact (hB a S ha hs hsub hpr heq r k hr hres hlen chain).trans (le_max_left _ _)
    · exact (show k ≤ 1 by omega).trans (le_max_right _ _)
  obtain ⟨r, t, hr, _, hchain, hlen⟩ := decompose d
    (fun x hx => (Finset.mem_Icc.mp (hsub hx)).1) block L p path
  have ht := block r t hr hchain
  have hbreak := Nat.mul_le_mul_left (C+1) (hE a S ha hs hsub hpr heq p L path)
  have impossible : L ≤ (C+1)*E+C := hlen.trans (Nat.add_le_add hbreak ht)
  dsimp [L] at impossible
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R1
