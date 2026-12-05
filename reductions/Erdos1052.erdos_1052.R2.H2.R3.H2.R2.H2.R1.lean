import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2

/-!
# Mod-3 parity lock and 2-adic divisibility upgrade for non-multiple-of-5 internal high jumps

For every internal high jump `q ∈ E` with `d(q) ∈ E` and `¬ 5 ∣ v₂(1 + q)`:
1. Both `q` and `d(q)` are primes satisfying `32 ∣ 1 + p`, hence neither is divisible by 3.
2. From `1 + q = 2 ^ v₂(1 + q) * d(q)` modulo 3, the residue `d(q) % 3 ∈ {1, 2}` uniquely locks
   the parity of `v₂(1 + q)`:
   - if `d(q) % 3 = 1`, then `v₂(1 + q)` is odd; combined with `5 ≤ v₂(1 + q)` and `¬ 5 ∣ v₂(1 + q)`,
     this forces `7 ≤ v₂(1 + q)`, upgrading `32 ∣ 1 + q` to `128 ∣ 1 + q` (`H1`);
   - if `d(q) % 3 = 2`, then `v₂(1 + q)` is even; combined with `5 ≤ v₂(1 + q)`,
     this forces `6 ≤ v₂(1 + q)`, upgrading `32 ∣ 1 + q` to `64 ∣ 1 + q` (`H2`).

Thus the target set partitions into two disjoint upgraded families, reducing `H2` to bounding
each family separately.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1

/-- Powers of 2 alternate between 1 and 2 modulo 3 according to the parity of the exponent. -/
lemma pow_two_mod_three (t : ℕ) :
    (t % 2 = 0 → 2 ^ t % 3 = 1) ∧ (t % 2 = 1 → 2 ^ t % 3 = 2) := by
  induction t with
  | zero => simp
  | succ k ih =>
    constructor <;> intro hk
    · have hk1 : k % 2 = 1 := by omega
      have h2 := ih.2 hk1
      rw [pow_succ, Nat.mul_mod, h2]
    · have hk0 : k % 2 = 0 := by omega
      have h1 := ih.1 hk0
      rw [pow_succ, Nat.mul_mod, h1]

/-- A prime `p` with `32 ∣ 1 + p` cannot be divisible by 3. -/
lemma not_mod_three_eq_zero_of_prime_dvd32 {p : ℕ} (hp : p.Prime) (h32 : 32 ∣ 1 + p) :
    p % 3 ≠ 0 := by
  intro h0
  have hdvd : 3 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr h0
  have hp3 : p = 3 := (hp.dvd_iff_eq (by decide : 3 ≠ 1)).mp hdvd
  subst hp3
  norm_num at h32

/-- From `32 ∣ 1 + q`, the 2-adic valuation of `1 + q` is at least 5. -/
lemma five_le_val2_of_dvd32 {q : ℕ} (h32 : 32 ∣ 1 + q) : 5 ≤ (1 + q).factorization 2 := by
  have h25 : 2 ^ 5 ∣ 1 + q := by simpa using h32
  exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h25

/-- Mod-3 parity lock: for a prime `q` with `32 ∣ 1 + q`, the residue of `ordCompl[2] (1 + q)`
modulo 3 forces the parity of `(1 + q).factorization 2`. -/
lemma parity_lock_mod_three {q : ℕ} (hq : q.Prime) (h32 : 32 ∣ 1 + q) :
    (ordCompl[2] (1 + q) % 3 = 1 → (1 + q).factorization 2 % 2 = 1) ∧
    (ordCompl[2] (1 + q) % 3 = 2 → (1 + q).factorization 2 % 2 = 0) := by
  have hq3 : q % 3 ≠ 0 := not_mod_three_eq_zero_of_prime_dvd32 hq h32
  have hmul : 2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q) = 1 + q :=
    Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  have hmod : (1 + q) % 3 =
      ((2 ^ (1 + q).factorization 2 % 3) * (ordCompl[2] (1 + q) % 3)) % 3 := by
    rw [← Nat.mul_mod, hmul]
  constructor
  · intro hd1
    by_contra hne
    have heven : (1 + q).factorization 2 % 2 = 0 := by omega
    have h2m : 2 ^ (1 + q).factorization 2 % 3 = 1 :=
      (pow_two_mod_three ((1 + q).factorization 2)).1 heven
    rw [h2m, hd1] at hmod
    omega
  · intro hd2
    by_contra hne
    have hodd : (1 + q).factorization 2 % 2 = 1 := by omega
    have h2m : 2 ^ (1 + q).factorization 2 % 3 = 2 :=
      (pow_two_mod_three ((1 + q).factorization 2)).2 hodd
    rw [h2m, hd2] at hmod
    omega

/-- Branch 1: `d(q) ≡ 1 (mod 3)`, which forces odd `v₂(1 + q)` and upgrades `32 ∣ 1 + q` to
`128 ∣ 1 + q`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      let d := fun q : ℕ => ordCompl[2] (1+q)
      let E := S.filter (fun q => d q ∈ S ∧ 32 ∣ 1+q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      (E.filter (fun q => d q ∈ E ∧ d q % 3 = 1 ∧
        (1+q).factorization 2 % 2 = 1 ∧ 128 ∣ 1+q ∧ ¬ 5 ∣ (1+q).factorization 2)).card ≤ K

/-- Branch 2: `d(q) ≡ 2 (mod 3)`, which forces even `v₂(1 + q)` and upgrades `32 ∣ 1 + q` to
`64 ∣ 1 + q`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      let d := fun q : ℕ => ordCompl[2] (1+q)
      let E := S.filter (fun q => d q ∈ S ∧ 32 ∣ 1+q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      (E.filter (fun q => d q ∈ E ∧ d q % 3 = 2 ∧
        (1+q).factorization 2 % 2 = 0 ∧ 64 ∣ 1+q ∧ ¬ 5 ∣ (1+q).factorization 2)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2.H2 := by
  intro h1 h2 c hc hpow
  obtain ⟨K1, hK1⟩ := h1 c hc hpow
  obtain ⟨K2, hK2⟩ := h2 c hc hpow
  refine ⟨K1 + K2, ?_⟩
  intro a S b u d E ha hsize hsub hsupp hbal
  have hb1 := hK1 a S ha hsize hsub hsupp hbal
  have hb2 := hK2 a S ha hsize hsub hsupp hbal
  let F := E.filter (fun q => d q ∈ E ∧ ¬ 5 ∣ (1+q).factorization 2)
  let F1 := E.filter (fun q => d q ∈ E ∧ d q % 3 = 1 ∧
    (1+q).factorization 2 % 2 = 1 ∧ 128 ∣ 1+q ∧ ¬ 5 ∣ (1+q).factorization 2)
  let F2 := E.filter (fun q => d q ∈ E ∧ d q % 3 = 2 ∧
    (1+q).factorization 2 % 2 = 0 ∧ 64 ∣ 1+q ∧ ¬ 5 ∣ (1+q).factorization 2)
  have hcov : F ⊆ F1 ∪ F2 := by
    intro q hq
    obtain ⟨hqE, hdqE, hnd5⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqS, _, hq32⟩ := Finset.mem_filter.mp hqE
    obtain ⟨hdqS, _, hdq32⟩ := Finset.mem_filter.mp hdqE
    have hqPrime : q.Prime := (hsupp q hqS).1
    have hdqPrime : (d q).Prime := (hsupp (d q) hdqS).1
    have hdq3 : d q % 3 ≠ 0 := not_mod_three_eq_zero_of_prime_dvd32 hdqPrime hdq32
    have hv5 : 5 ≤ (1 + q).factorization 2 := five_le_val2_of_dvd32 hq32
    have hlock := parity_lock_mod_three hqPrime hq32
    have hcases : d q % 3 = 1 ∨ d q % 3 = 2 := by omega
    rcases hcases with hd1 | hd2
    · apply Finset.mem_union_left
      have hodd : (1 + q).factorization 2 % 2 = 1 := hlock.1 hd1
      have hne5 : (1 + q).factorization 2 ≠ 5 := by
        intro h5
        exact hnd5 (by rw [h5])
      have hv7 : 7 ≤ (1 + q).factorization 2 := by omega
      have h128 : 128 ∣ 1 + q := by
        have h27 : 2 ^ 7 ∣ 1 + q :=
          (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr hv7
        simpa using h27
      exact Finset.mem_filter.mpr ⟨hqE, hdqE, hd1, hodd, h128, hnd5⟩
    · apply Finset.mem_union_right
      have heven : (1 + q).factorization 2 % 2 = 0 := hlock.2 hd2
      have hv6 : 6 ≤ (1 + q).factorization 2 := by omega
      have h64 : 64 ∣ 1 + q := by
        have h26 : 2 ^ 6 ∣ 1 + q :=
          (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr hv6
        simpa using h26
      exact Finset.mem_filter.mpr ⟨hqE, hdqE, hd2, heven, h64, hnd5⟩
  calc
    F.card ≤ (F1 ∪ F2).card := Finset.card_le_card hcov
    _ ≤ F1.card + F2.card := Finset.card_union_le F1 F2
    _ ≤ K1 + K2 := Nat.add_le_add hb1 hb2

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1
