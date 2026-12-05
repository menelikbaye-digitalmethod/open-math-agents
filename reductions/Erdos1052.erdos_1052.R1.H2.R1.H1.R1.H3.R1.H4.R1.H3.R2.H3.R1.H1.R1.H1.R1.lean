import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H3_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R2.H3.R1.H1.R1.H1.R1
-- of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R2.H3.R1.H1.R1.H1
-- Credit: @fullstackzach

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H3_R1_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq fact_pos)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1 (weight_eq factor_le_one factor_le_two take_mono list_bound)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2 (odd_mul_pow_add_one dvd_n_of_dvd_component
  mem_S_of_mod3_eq_two comp_dvd_S card_odd_even_le pow_one_add_inv_le prod_p1_no5 p1_no5_pairwise
  p1_no5_pos p1_no5_len p1_no5_complete prime_sieve_3600 c2_no5_bound two_factor_le)

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n; let v := n.factorization; let T := n.primeFactors
  Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
  3 ≤ S.card → S.card ≤ 4 → ¬ 3 ∣ n → a % 8 = 0 → 872 ≤ a → (∀ p ∈ T, p ≠ 2 → v p = 1 → p % 3 = 1) →
  (∀ r ∈ T, r % 3 = 2 → v r % 2 = 0) → T.card % 2 = 1 → (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨ ∃ r ∈ T, r ≠ 2 ∧ r ≠ z ∧ z ∣ 1 + r ^ v r) →
  (∀ t : ℕ, 2 ≤ t → 2 ^ t ∣ a → ∀ r : ℕ, r.Prime → r ∣ 2 ^ a + 1 → 2 ^ (t + 2) ∣ r - 1) →
  (∃ z ∈ S, z % 3 = 2 ∧ 257 ≤ z ∧ z % 96 = 65 ∧ Odd ((2 ^ a + 1).factorization z) ∧ ∃ r ∈ T, r ≠ 2 ∧ r ≠ z ∧ Odd ((1 + r ^ v r).factorization z)) →
  5 ∈ S → v 5 = 2 → 13 ∣ n → v 7 ≠ 1 → ((v 13 = 1 ∧ 7 ∈ S ∧ 3 ≤ v 7) ∨ (13 ∈ S ∧ 3 ≤ v 13 ∧ ((7 ∈ S ∧ 3 ≤ v 7) ∨ (¬ 7 ∣ n ∧ v 13 % 4 = 0 ∧ 4 ≤ v 13)))) →
  (∀ r ∈ T, r ≠ 2 → (r % 5 = 2 ∨ r % 5 = 3) → v r % 4 ≠ 2) → (∀ r ∈ S, r % 3 = 2 → (r % 5 = 2 ∨ r % 5 = 3) → v r % 4 = 0) →
  (∃ q ∈ T, v q = 1 ∧ q % 150 = 49 ∧ q % 750 ≠ 499 ∧ 199 ≤ q ∧ (1 + q).factorization 5 = 2 ∧
    (∀ r ∈ ((T.erase 2).erase 5).erase q, ¬ 5 ∣ 1 + r ^ v r) ∧ (∀ r ∈ T, r ≠ q → r % 5 = 4 → r ∈ S ∧ v r % 2 = 0)) → a ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n; let v := n.factorization; let T := n.primeFactors
  Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
  5 ≤ S.card → ¬ 3 ∣ n → a % 8 = 0 → 872 ≤ a → (4 ≤ v 7 → 880 ≤ a) → (∀ p ∈ T, p ≠ 2 → v p = 1 → p % 3 = 1) →
  (∀ r ∈ T, r % 3 = 2 → v r % 2 = 0) → T.card % 2 = 1 → (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨ ∃ r ∈ T, r ≠ 2 ∧ r ≠ z ∧ z ∣ 1 + r ^ v r) →
  (∀ t : ℕ, 2 ≤ t → 2 ^ t ∣ a → ∀ r : ℕ, r.Prime → r ∣ 2 ^ a + 1 → 2 ^ (t + 2) ∣ r - 1) →
  (∃ z ∈ S, z % 3 = 2 ∧ 257 ≤ z ∧ z % 96 = 65 ∧ Odd ((2 ^ a + 1).factorization z) ∧ ∃ r ∈ T, r ≠ 2 ∧ r ≠ z ∧ Odd ((1 + r ^ v r).factorization z)) →
  (a % 16 = 8 → 257 ∈ S) → (a % 32 = 16 → 65537 ∈ S) → (a % 64 = 32 → 641 ∈ S ∧ 6700417 ∣ n) → (a % 128 = 64 → 274177 ∣ n ∧ 67280421310721 ∈ S) →
  5 ∈ S → v 5 = 2 → 13 ∈ T → v 13 = 1 → 7 ∈ S → 3 ≤ v 7 → (∀ r ∈ T.erase 5, ¬ 13 ∣ 1 + r ^ v r) → (∀ r ∈ T, r % 13 = 12 → r ∈ S ∧ v r % 2 = 0) →
  ((v 7 % 6 = 3 → 43 ∣ n ∧ (11 ∈ S ∨ (43 ∈ S ∧ 4 ≤ v 43))) ∧ (v 7 % 8 = 4 → 1201 ∣ n ∧ (1201 ∈ S ∨ 601 ∈ S ∨ (43 ∈ S ∧ 4 ≤ v 43) ∨ 11 ∈ S)) ∧
    (v 7 % 10 = 5 → 11 ∈ S ∧ 191 ∈ S) ∧ (v 7 % 16 = 8 → 17 ∈ S)) →
  (∀ r ∈ T, r ≠ 2 → (r % 5 = 2 ∨ r % 5 = 3) → v r % 4 ≠ 2) → (∀ r ∈ S, r % 3 = 2 → (r % 5 = 2 ∨ r % 5 = 3) → v r % 4 = 0) →
  (∃ q ∈ T, v q = 1 ∧ q % 150 = 49 ∧ q % 750 ≠ 499 ∧ q % 13 ≠ 12 ∧ 199 ≤ q ∧ (1 + q).factorization 5 = 2 ∧
    (∀ r ∈ ((T.erase 2).erase 5).erase q, ¬ 5 ∣ 1 + r ^ v r) ∧ (∀ r ∈ T, r ≠ q → r % 5 = 4 → r ∈ S ∧ v r % 2 = 0)) → a ≤ A

def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n; let v := n.factorization; let T := n.primeFactors
  Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
  5 ≤ S.card → ¬ 3 ∣ n → a % 8 = 0 → 1080 ≤ a → (∀ p ∈ T, p ≠ 2 → v p = 1 → p % 3 = 1) →
  (∀ r ∈ T, r % 3 = 2 → v r % 2 = 0) → T.card % 2 = 1 → (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨ ∃ r ∈ T, r ≠ 2 ∧ r ≠ z ∧ z ∣ 1 + r ^ v r) →
  (∀ t : ℕ, 2 ≤ t → 2 ^ t ∣ a → ∀ r : ℕ, r.Prime → r ∣ 2 ^ a + 1 → 2 ^ (t + 2) ∣ r - 1) →
  (∃ z ∈ S, z % 3 = 2 ∧ 257 ≤ z ∧ z % 96 = 65 ∧ Odd ((2 ^ a + 1).factorization z) ∧ ∃ r ∈ T, r ≠ 2 ∧ r ≠ z ∧ Odd ((1 + r ^ v r).factorization z)) →
  (a % 16 = 8 → 257 ∈ S) → (a % 32 = 16 → 65537 ∈ S) → (a % 64 = 32 → 641 ∈ S ∧ 6700417 ∣ n) → (a % 128 = 64 → 274177 ∣ n ∧ 67280421310721 ∈ S) →
  5 ∈ S → v 5 = 2 → 13 ∈ S → 3 ≤ v 13 → 7 ∈ S → 3 ≤ v 7 →
  ((v 7 % 6 = 3 → 43 ∣ n) ∧ (v 7 % 8 = 4 → 1201 ∣ n) ∧ (v 7 % 10 = 5 → 11 ∈ S ∧ 191 ∈ S) ∧ (v 7 % 16 = 8 → 17 ∈ S)) →
  ((v 13 % 6 = 3 → 157 ∣ n) ∧ (v 13 % 8 = 4 → 14281 ∣ n) ∧ (v 13 % 10 = 5 → 11 ∈ S ∧ 2411 ∈ S)) →
  (∀ r ∈ T, r ≠ 2 → (r % 5 = 2 ∨ r % 5 = 3) → v r % 4 ≠ 2) → (∀ r ∈ S, r % 3 = 2 → (r % 5 = 2 ∨ r % 5 = 3) → v r % 4 = 0) →
  (∃ q ∈ T, v q = 1 ∧ q % 150 = 49 ∧ q % 750 ≠ 499 ∧ 199 ≤ q ∧ (1 + q).factorization 5 = 2 ∧
    (∀ r ∈ ((T.erase 2).erase 5).erase q, ¬ 5 ∣ 1 + r ^ v r) ∧ (∀ r ∈ T, r ≠ q → r % 5 = 4 → r ∈ S ∧ v r % 2 = 0)) → a ≤ A

def H4 : Prop := ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n; let v := n.factorization; let T := n.primeFactors
  Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
  5 ≤ S.card → ¬ 3 ∣ n → ¬ 7 ∣ n → a % 8 = 0 → 1088 ≤ a → (∀ p ∈ T, p ≠ 2 → v p = 1 → p % 3 = 1) →
  (∀ r ∈ T, r % 3 = 2 → v r % 2 = 0) → T.card % 2 = 1 → (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨ ∃ r ∈ T, r ≠ 2 ∧ r ≠ z ∧ z ∣ 1 + r ^ v r) →
  (∀ t : ℕ, 2 ≤ t → 2 ^ t ∣ a → ∀ r : ℕ, r.Prime → r ∣ 2 ^ a + 1 → 2 ^ (t + 2) ∣ r - 1) →
  (∃ z ∈ S, z % 3 = 2 ∧ 257 ≤ z ∧ z % 96 = 65 ∧ Odd ((2 ^ a + 1).factorization z) ∧ ∃ r ∈ T, r ≠ 2 ∧ r ≠ z ∧ Odd ((1 + r ^ v r).factorization z)) →
  (a % 16 = 8 → 257 ∈ S) → (a % 32 = 16 → 65537 ∈ S) → (a % 64 = 32 → 641 ∈ S ∧ 6700417 ∣ n) → (a % 128 = 64 → 274177 ∣ n ∧ 67280421310721 ∈ S) →
  5 ∈ S → v 5 = 2 → 13 ∈ S → v 13 % 4 = 0 → 4 ≤ v 13 → (v 13 % 8 = 4 → 14281 ∣ n) → (∀ r ∈ T, ¬ 7 ∣ 1 + r ^ v r) →
  (∀ r ∈ T, r ≠ 2 → r % 7 = 6 → r ∈ S ∧ v r % 2 = 0) → (∀ r ∈ T, r ≠ 2 → (r % 5 = 2 ∨ r % 5 = 3) → v r % 4 ≠ 2) →
  (∀ r ∈ S, r % 3 = 2 → (r % 5 = 2 ∨ r % 5 = 3) → v r % 4 = 0) →
  (∃ q ∈ T, v q = 1 ∧ q % 150 = 49 ∧ q % 750 ≠ 499 ∧ (q = 199 ∨ 1549 ≤ q) ∧ (q ≠ 199 → 1104 ≤ a) ∧ (1 + q).factorization 5 = 2 ∧
    (∀ r ∈ ((T.erase 2).erase 5).erase q, ¬ 5 ∣ 1 + r ^ v r) ∧ (∀ r ∈ T, r ≠ q → r % 5 = 4 → r ∈ S ∧ v r % 2 = 0)) → a ≤ A

theorem exp_mod4_ne_two_of_no5 {n q r : ℕ} (hq150 : q % 150 = 49) (hno5 : ∀ x ∈ ((n.primeFactors.erase 2).erase 5).erase q, ¬ 5 ∣ 1 + x ^ n.factorization x)
    (hrpf : r ∈ n.primeFactors) (hr2 : r ≠ 2) (hr5 : r % 5 = 2 ∨ r % 5 = 3) : n.factorization r % 4 ≠ 2 := fun hm2 => by
  have hrer : r ∈ ((n.primeFactors.erase 2).erase 5).erase q := Finset.mem_erase.mpr ⟨by rcases hr5 with h | h <;> omega, Finset.mem_erase.mpr ⟨by rcases hr5 with h | h <;> omega, Finset.mem_erase.mpr ⟨hr2, hrpf⟩⟩⟩
  have h5d : 5 ∣ r ^ 2 + 1 := by rcases hr5 with h | h <;> exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, Nat.pow_mod, h])
  exact hno5 r hrer (by rw [add_comm]; exact h5d.trans (odd_mul_pow_add_one (d := 2) hm2))

theorem mem_S_or_fact_one {n : ℕ} {S : Finset ℕ} (hn0 : n ≠ 0) (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n) : p ∈ S ∨ (p ∈ n.primeFactors ∧ n.factorization p = 1) := by
  have hpf := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩
  by_cases h1 : n.factorization p = 1
  · exact Or.inr ⟨hpf, h1⟩
  · have := fact_pos hpf; exact Or.inl ((hS p).mpr ⟨hp, hp2, (hp.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩)

theorem mem_S_of_pred_dvd {n m r : ℕ} {S : Finset ℕ} (hn0 : n ≠ 0) (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hrpf : r ∈ n.primeFactors) (hr2 : r ≠ 2) (hdiv : m ∣ r + 1) (hno : ¬ m ∣ 1 + r ^ n.factorization r) : r ∈ S ∧ n.factorization r % 2 = 0 := by
  have hrev : n.factorization r % 2 = 0 := by
    by_contra hodd_mod; refine hno (hdiv.trans ?_)
    rw [add_comm 1 (r ^ n.factorization r)]; simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow r 1 (Nat.odd_iff.mpr (by omega))
  have := fact_pos hrpf; have hrp := Nat.prime_of_mem_primeFactors hrpf
  exact ⟨(hS r).mpr ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩, hrev⟩

theorem card_ge_three {S : Finset ℕ} {a b c : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ S.card := by
  have hle := Finset.card_le_card (show ({a, b, c} : Finset ℕ) ⊆ S from fun x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
  rwa [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton] at hle

theorem seven_comp_props {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hEven : ∀ r ∈ n.primeFactors, r % 3 = 2 → n.factorization r % 2 = 0) (h7S : 7 ∈ S) :
    (n.factorization 7 % 6 = 3 → 43 ∣ n) ∧ (n.factorization 7 % 8 = 4 → 1201 ∣ n) ∧
    (n.factorization 7 % 10 = 5 → 11 ∈ S ∧ 191 ∈ S) ∧ (n.factorization 7 % 16 = 8 → 17 ∈ S) := by
  obtain ⟨h7p, _, h7sq⟩ := (hS 7).mp h7S; have h7pf := Nat.mem_primeFactors.mpr ⟨h7p, (dvd_pow_self 7 (by norm_num)).trans h7sq, hn.2.ne'⟩
  exact ⟨fun hm => dvd_n_of_dvd_component (q := 43) hn h7pf (by norm_num) (by norm_num) (by rw [add_comm]; exact (by norm_num : 43 ∣ 7 ^ 3 + 1).trans (odd_mul_pow_add_one (d := 3) hm)),
    fun hm => dvd_n_of_dvd_component (q := 1201) hn h7pf (by norm_num) (by norm_num) (by rw [add_comm]; exact (by norm_num : 1201 ∣ 7 ^ 4 + 1).trans (odd_mul_pow_add_one (d := 4) hm)),
    fun hm => ⟨comp_dvd_S (q := 11) (d := 5) hn hS hEven h7S (by norm_num) (by norm_num) (by norm_num) hm (by norm_num), comp_dvd_S (q := 191) (d := 5) hn hS hEven h7S (by norm_num) (by norm_num) (by norm_num) hm (by norm_num)⟩,
    fun hm => comp_dvd_S (q := 17) (d := 8) hn hS hEven h7S (by norm_num) (by norm_num) (by norm_num) hm (by norm_num)⟩

theorem thirteen_simple_props {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hEven : ∀ r ∈ n.primeFactors, r % 3 = 2 → n.factorization r % 2 = 0)
    (h5S : 5 ∈ S) (hv5 : n.factorization 5 = 2) (h13pf : 13 ∈ n.primeFactors) (hv13 : n.factorization 13 = 1)
    (hv7 : 7 ∣ n → 3 ≤ n.factorization 7) (hqpf : q ∈ n.primeFactors) (hvq : n.factorization q = 1) (hq150 : q % 150 = 49)
    (hno5 : ∀ r ∈ ((n.primeFactors.erase 2).erase 5).erase q, ¬ 5 ∣ 1 + r ^ n.factorization r) :
    7 ∈ S ∧ 3 ≤ n.factorization 7 ∧ (∀ r ∈ n.primeFactors.erase 5, ¬ 13 ∣ 1 + r ^ n.factorization r) ∧
    q % 13 ≠ 12 ∧ (∀ r ∈ n.primeFactors, r % 13 = 12 → r ∈ S ∧ n.factorization r % 2 = 0) ∧
    ((n.factorization 7 % 6 = 3 → 43 ∣ n ∧ (11 ∈ S ∨ (43 ∈ S ∧ 4 ≤ n.factorization 43))) ∧
      (n.factorization 7 % 8 = 4 → 1201 ∣ n ∧ (1201 ∈ S ∨ 601 ∈ S ∨ (43 ∈ S ∧ 4 ≤ n.factorization 43) ∨ 11 ∈ S)) ∧
      (n.factorization 7 % 10 = 5 → 11 ∈ S ∧ 191 ∈ S) ∧ (n.factorization 7 % 16 = 8 → 17 ∈ S)) := by
  have hn0 : n ≠ 0 := hn.2.ne'; obtain ⟨h5p, _, h5sq⟩ := (hS 5).mp h5S
  have h5pf := Nat.mem_primeFactors.mpr ⟨h5p, (dvd_pow_self 5 (by norm_num)).trans h5sq, hn0⟩
  have E := prod_eq_two_mul hn; rw [← Finset.mul_prod_erase _ _ h5pf] at E
  have hnz1 : 1 + 5 ^ n.factorization 5 ≠ 0 := by positivity
  have hnzP : ∏ r ∈ n.primeFactors.erase 5, (1 + r ^ n.factorization r) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hfv := congrArg (fun x => x.factorization 13) E
  rw [Nat.factorization_mul hnz1 hnzP, Finsupp.add_apply, Nat.factorization_prod_apply (fun _ _ => by positivity),
    Nat.factorization_mul (by norm_num : (2 : ℕ) ≠ 0) hn0, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (13 : ℕ) ∣ 2), hv13] at hfv
  have h13_5 := ((by norm_num : Nat.Prime 13).dvd_iff_one_le_factorization hnz1).mp (by rw [hv5]; norm_num)
  have hsum0 : ∑ x ∈ n.primeFactors.erase 5, (1 + x ^ n.factorization x).factorization 13 = 0 := by omega
  have hno13 : ∀ r ∈ n.primeFactors.erase 5, ¬ 13 ∣ 1 + r ^ n.factorization r := fun r hr hd => by
    have := ((by norm_num : Nat.Prime 13).dvd_iff_one_le_factorization (by positivity)).mp hd
    have := Finset.add_sum_erase (n.primeFactors.erase 5) (fun x => (1 + x ^ n.factorization x).factorization 13) hr; omega
  have hq13 : q % 13 ≠ 12 := fun h12 => hno13 q (Finset.mem_erase.mpr ⟨by omega, hqpf⟩) (by rw [hvq, pow_one]; exact ⟨q / 13 + 1, by omega⟩)
  have hmod13 : ∀ r ∈ n.primeFactors, r % 13 = 12 → r ∈ S ∧ n.factorization r % 2 = 0 :=
    fun r hr h12 => mem_S_of_pred_dvd hn0 hS hr (by omega) ⟨r / 13 + 1, by omega⟩ (hno13 r (Finset.mem_erase.mpr ⟨by omega, hr⟩))
  have hv7ge3 := hv7 (dvd_n_of_dvd_component (q := 7) hn h13pf (by norm_num) (by norm_num) (by rw [hv13]; norm_num))
  have h7S : 7 ∈ S := (hS 7).mpr ⟨by norm_num, by norm_num, ((by norm_num : Nat.Prime 7).pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩
  obtain ⟨hc6, hc8, hc10, hc16⟩ := seven_comp_props hn hS hEven h7S
  have h43_step : 43 ∣ n → 11 ∈ S ∨ (43 ∈ S ∧ 4 ≤ n.factorization 43) := fun h43n => by
    rcases mem_S_or_fact_one hn0 hS 43 (by norm_num) (by norm_num) h43n with h43S | ⟨h43pf, hv43⟩
    · have h43pf := Nat.mem_primeFactors.mpr ⟨by norm_num, h43n, hn0⟩
      have := ((by norm_num : Nat.Prime 43).pow_dvd_iff_le_factorization hn0).mp ((hS 43).mp h43S).2.2
      have := exp_mod4_ne_two_of_no5 hq150 hno5 h43pf (by norm_num) (Or.inr (by norm_num))
      have : n.factorization 43 ≠ 3 := fun h3 => hno13 43 (Finset.mem_erase.mpr ⟨by norm_num, h43pf⟩) (by rw [h3]; norm_num)
      exact Or.inr ⟨h43S, by omega⟩
    · exact Or.inl (mem_S_of_mod3_eq_two (q := 11) hn hS hEven (by norm_num) (by norm_num) (by norm_num) (dvd_n_of_dvd_component (q := 11) hn h43pf (by norm_num) (by norm_num) (by rw [hv43]; norm_num)))
  refine ⟨h7S, hv7ge3, hno13, hq13, hmod13, fun hm => ⟨hc6 hm, h43_step (hc6 hm)⟩, fun hm => ⟨hc8 hm, ?_⟩, hc10, hc16⟩
  rcases mem_S_or_fact_one hn0 hS 1201 (by norm_num) (by norm_num) (hc8 hm) with h1201S | ⟨h1201pf, hv1201⟩
  · exact Or.inl h1201S
  · rcases mem_S_or_fact_one hn0 hS 601 (by norm_num) (by norm_num) (dvd_n_of_dvd_component (q := 601) hn h1201pf (by norm_num) (by norm_num) (by rw [hv1201]; norm_num)) with h601S | ⟨h601pf, hv601⟩
    · exact Or.inr (Or.inl h601S)
    · rcases h43_step (dvd_n_of_dvd_component (q := 43) hn h601pf (by norm_num) (by norm_num) (by rw [hv601]; norm_num)) with h11S | h43S
      · exact Or.inr (Or.inr (Or.inr h11S))
      · exact Or.inr (Or.inr (Or.inl h43S))

theorem thirteen_rep_props {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hEven : ∀ r ∈ n.primeFactors, r % 3 = 2 → n.factorization r % 2 = 0)
    (h13S : 13 ∈ S) (hqpf : q ∈ n.primeFactors) (hvq : n.factorization q = 1) (hq150 : q % 150 = 49)
    (hq750 : q % 750 ≠ 499) (hq199 : 199 ≤ q) (hno5 : ∀ r ∈ ((n.primeFactors.erase 2).erase 5).erase q, ¬ 5 ∣ 1 + r ^ n.factorization r) :
    3 ≤ n.factorization 13 ∧ ((n.factorization 13 % 6 = 3 → 157 ∣ n) ∧ (n.factorization 13 % 8 = 4 → 14281 ∣ n) ∧
      (n.factorization 13 % 10 = 5 → 11 ∈ S ∧ 2411 ∈ S)) ∧
    (¬ 7 ∣ n → n.factorization 13 % 4 = 0 ∧ 4 ≤ n.factorization 13 ∧ (∀ r ∈ n.primeFactors, ¬ 7 ∣ 1 + r ^ n.factorization r) ∧
      (∀ r ∈ n.primeFactors, r ≠ 2 → r % 7 = 6 → r ∈ S ∧ n.factorization r % 2 = 0) ∧ (q = 199 ∨ 1549 ≤ q)) := by
  have hn0 : n ≠ 0 := hn.2.ne'; obtain ⟨h13p, _, h13sq⟩ := (hS 13).mp h13S
  have h13pf := Nat.mem_primeFactors.mpr ⟨h13p, (dvd_pow_self 13 (by norm_num)).trans h13sq, hn0⟩
  have := (h13p.pow_dvd_iff_le_factorization hn0).mp h13sq; have := exp_mod4_ne_two_of_no5 hq150 hno5 h13pf (by norm_num) (Or.inr (by norm_num))
  refine ⟨by omega, ⟨fun hm => dvd_n_of_dvd_component (q := 157) hn h13pf (by norm_num) (by norm_num) (by rw [add_comm]; exact (by norm_num : 157 ∣ 13 ^ 3 + 1).trans (odd_mul_pow_add_one (d := 3) hm)),
    fun hm => dvd_n_of_dvd_component (q := 14281) hn h13pf (by norm_num) (by norm_num) (by rw [add_comm]; exact (by norm_num : 14281 ∣ 13 ^ 4 + 1).trans (odd_mul_pow_add_one (d := 4) hm)),
    fun hm => ⟨comp_dvd_S (q := 11) (d := 5) hn hS hEven h13S (by norm_num) (by norm_num) (by norm_num) hm (by norm_num), comp_dvd_S (q := 2411) (d := 5) hn hS hEven h13S (by norm_num) (by norm_num) (by norm_num) hm (by norm_num)⟩⟩, fun h7n => ?_⟩
  have hno7 : ∀ r ∈ n.primeFactors, ¬ 7 ∣ 1 + r ^ n.factorization r := fun r hr hd => h7n (dvd_n_of_dvd_component (q := 7) hn hr (by norm_num) (by norm_num) hd)
  have hmod7 : ∀ r ∈ n.primeFactors, r ≠ 2 → r % 7 = 6 → r ∈ S ∧ n.factorization r % 2 = 0 := fun r hr hr2 h6 => mem_S_of_pred_dvd hn0 hS hr hr2 ⟨r / 7 + 1, by omega⟩ (hno7 r hr)
  have := (hmod7 13 h13pf (by norm_num) (by norm_num)).2; refine ⟨by omega, by omega, hno7, hmod7, ?_⟩
  by_contra hgap; have hqp := Nat.prime_of_mem_primeFactors hqpf
  rcases (by omega : q = 349 ∨ q = 1399 ∨ (q = 649 ∨ q = 799 ∨ q = 949 ∨ q = 1099)) with rfl | rfl | hcomp
  · exact hno7 349 hqpf (by rw [hvq]; norm_num)
  · exact hno7 1399 hqpf (by rw [hvq]; norm_num)
  · rcases hcomp with rfl | rfl | rfl | rfl <;> norm_num at hqp

theorem factor_le_pow (p : ℕ) {k e : ℕ} (hp : 1 ≤ p) (he : k ≤ e) : 1 + 1 / (p : ℚ) ^ e ≤ 1 + 1 / (p : ℚ) ^ k := by
  have hpk : (p : ℚ) ^ k ≤ (p : ℚ) ^ e := by exact_mod_cast Nat.pow_le_pow_right (by omega) he
  linarith [one_div_le_one_div_of_le (pow_pos (by exact_mod_cast hp : (0 : ℚ) < p) k) hpk]

theorem peel_factor_le {A : Finset ℕ} {f : ℕ → ℚ} (p : ℕ) {B : ℚ} (hf0 : ∀ x ∈ A, 0 ≤ f x) (hB1 : 1 ≤ B) (hpB : p ∈ A → f p ≤ B) : ∏ x ∈ A, f x ≤ B * ∏ x ∈ A.erase p, f x := by
  by_cases hp : p ∈ A
  · rw [← Finset.mul_prod_erase A f hp]; exact mul_le_mul_of_nonneg_right (hpB hp) (Finset.prod_nonneg fun x hx => hf0 x (Finset.mem_of_mem_erase hx))
  · rw [Finset.erase_eq_of_notMem hp]; exact le_mul_of_one_le_left (Finset.prod_nonneg hf0) hB1

theorem p1_no5_finset_bound (W : Finset ℕ) (hW : ∀ u ∈ W, u.Prime ∧ u % 3 = 1 ∧ u % 5 ≠ 4) {m : ℕ} (hcard : W.card ≤ 187 + m) (hm : m < 3600) :
    ∏ t ∈ W, (1 + 1 / (t : ℚ)) ≤ (2162927 / 1250000 : ℚ) * ((3600 : ℚ) / (3600 - (m : ℚ))) := by
  let L : List ℕ := [7, 13, 31, 37, 43, 61, 67, 73, 97, 103, 127, 151, 157, 163, 181, 193, 211, 223, 241, 271, 277, 283, 307, 313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487, 523, 541, 547, 571, 577, 601, 607, 613, 631, 643, 661, 673, 691, 727, 733, 751, 757, 787, 811, 823, 853, 877, 883, 907, 937, 967, 991, 997, 1021, 1033, 1051, 1063, 1087, 1093, 1117, 1123, 1153, 1171, 1201, 1213, 1231, 1237, 1291, 1297, 1303, 1321, 1327, 1381, 1423, 1447, 1453, 1471, 1483, 1531, 1543, 1567, 1597, 1621, 1627, 1657, 1663, 1693, 1723, 1741, 1747, 1753, 1777, 1783, 1801, 1831, 1861, 1867, 1873, 1933, 1951, 1987, 1993, 2011, 2017, 2053, 2083, 2113, 2131, 2137, 2143, 2161, 2203, 2221, 2251, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2437, 2467, 2473, 2503, 2521, 2551, 2557, 2593, 2617, 2647, 2671, 2677, 2683, 2707, 2713, 2731, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3037, 3061, 3067, 3121, 3163, 3181, 3187, 3217, 3253, 3271, 3301, 3307, 3313, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3511, 3517, 3541, 3547, 3571, 3583]
  have hT1 := list_bound 3600 (by norm_num) (fun u => u.Prime ∧ u % 3 = 1 ∧ u % 5 ≠ 4) L p1_no5_pairwise p1_no5_pos 0 (fun u hu _ hux => by
    have hodd : u % 2 = 1 := by rcases hu.1.eq_two_or_odd with e | e <;> omega
    have h7 : 7 ≤ u := by have := hu.1.two_le; omega
    have heq : 6 * (u / 6) + 1 = u := by omega
    have h54 : (u % 5 != 4) = true := bne_iff_ne.mpr hu.2.2
    dsimp only [L]; rw [← heq]; exact p1_no5_complete (u / 6) (by omega) (by rw [heq]; simp [h7, h54, prime_sieve_3600 hu.1])) W (fun t ht => ⟨hW t ht, Nat.zero_le t⟩)
  have hmono := take_mono L (fun x hx => (p1_no5_pos x hx).1) hcard
  have hlen : L.length = 187 := p1_no5_len; rw [List.take_of_length_le (by omega : L.length ≤ 187 + m)] at hmono
  have hexp : (1 + 1 / (3600 : ℚ)) ^ (W.card - L.length) ≤ (3600 : ℚ) / (3600 - (m : ℚ)) := by
    rw [hlen]; exact (pow_le_pow_right₀ (by norm_num) (by omega : W.card - 187 ≤ m)).trans (by simpa only [Nat.cast_ofNat] using pow_one_add_inv_le (X := 3600) (by norm_num) m hm)
  exact hT1.trans (mul_le_mul (hmono.trans prod_p1_no5) hexp (by positivity) (by norm_num))

set_option maxHeartbeats 800000 in
theorem not_a_bound {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (h3n : ¬ 3 ∣ n) (ha8 : padicValNat 2 n % 8 = 0) (ha125 : 125 ≤ padicValNat 2 n)
    (hEven : ∀ r ∈ n.primeFactors, r % 3 = 2 → n.factorization r % 2 = 0) (hcard : n.primeFactors.card % 2 = 1)
    (h5S : 5 ∈ S) (hv5 : n.factorization 5 = 2) (h13n : 13 ∣ n) (hz257 : ∃ z ∈ S, z % 3 = 2 ∧ 257 ≤ z)
    (hqpf : q ∈ n.primeFactors) (hvq : n.factorization q = 1) (hq150 : q % 150 = 49) (hq199 : 199 ≤ q)
    (hmod5_4 : ∀ r ∈ n.primeFactors, r ≠ q → r % 5 = 4 → r ∈ S ∧ n.factorization r % 2 = 0)
    {Q_fac F13 F7 : ℚ} {m : ℕ} (hF7_1 : 1 ≤ F7) (hq_le : 1 + 1 / (q : ℚ) ≤ Q_fac) (h13_le : 1 + 1 / (13 : ℚ) ^ n.factorization 13 ≤ F13)
    (h7_le : 7 ∣ n → 1 + 1 / (7 : ℚ) ^ n.factorization 7 ≤ F7) (hcard_m : (7 ∣ n ∧ padicValNat 2 n ≤ 190 + m) ∨ (¬ 7 ∣ n ∧ padicValNat 2 n ≤ 189 + m)) (hm : m < 3600)
    (hfin : (1048577 / 1048576 : ℚ) * ((26 / 25) * (Q_fac * (F13 * (F7 * (((7 / 8) * ((13 / 14) * ((2162927 / 1250000) * (3600 / (3600 - (m : ℚ)))))) * (1277079 / 1250000)))))) < 2) : False := by
  have hn : n ≠ 0 := h.2.ne'; let f : ℕ → ℚ := fun r => 1 + 1 / (r : ℚ) ^ n.factorization r
  have hf0 : ∀ s : Finset ℕ, ∀ x ∈ s, 0 ≤ f x := fun _ _ _ => by dsimp [f]; positivity
  set T := n.primeFactors.erase 2; obtain ⟨h5p, h52, h5sq⟩ := (hS 5).mp h5S
  have h5T : 5 ∈ T := Finset.mem_erase.mpr ⟨h52, Nat.mem_primeFactors.mpr ⟨h5p, (dvd_pow_self 5 (by norm_num)).trans h5sq, hn⟩⟩
  have hq5 : q ∈ T.erase 5 := Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, hqpf⟩⟩; set R0 := (T.erase 5).erase q
  have h13R0 : 13 ∈ R0 := Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by norm_num, Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_primeFactors.mpr ⟨by norm_num, h13n, hn⟩⟩⟩⟩
  set R13 := R0.erase 13; set R7 := R13.erase 7
  have hR0_pf : ∀ r ∈ R0, r.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 5 ∧ r ≠ q ∧ r ∈ n.primeFactors := by
    intro r hr; obtain ⟨hrq, hr5T⟩ := Finset.mem_erase.mp hr; obtain ⟨hr5, hrT⟩ := Finset.mem_erase.mp hr5T; obtain ⟨hr2, hrpf⟩ := Finset.mem_erase.mp hrT
    exact ⟨Nat.prime_of_mem_primeFactors hrpf, hr2, fun h3 => h3n (h3 ▸ Nat.dvd_of_mem_primeFactors hrpf), hr5, hrq, hrpf⟩
  set U1 := R7.filter (fun r => r % 3 = 1 ∧ r % 5 ≠ 4); set U2 := R7.filter (fun r => ¬ (r % 3 = 1 ∧ r % 5 ≠ 4))
  have hU2_sq : ∏ u ∈ U2, f u ≤ ∏ u ∈ U2, (1 + 1 / (u : ℚ) ^ 2) := Finset.prod_le_prod (hf0 U2) fun u hu => by
    obtain ⟨huR7, hnot⟩ := Finset.mem_filter.mp hu; obtain ⟨hup, _, hu3, _, huq, hupf⟩ := hR0_pf u (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase huR7))
    have h3ne : u % 3 ≠ 0 := fun h0 => hu3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hup).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    by_cases h1 : u % 3 = 1
    · have h54 : u % 5 = 4 := by by_contra hne; exact hnot ⟨h1, hne⟩
      exact factor_le_two hup.one_lt.le ((hup.pow_dvd_iff_le_factorization hn).mp ((hS u).mp (hmod5_4 u hupf huq h54).1).2.2)
    · have := hEven u hupf (by omega); have := fact_pos hupf; exact factor_le_two hup.one_lt.le (by omega)
  have hU2_c2 : ∏ u ∈ U2, (1 + 1 / (u : ℚ) ^ 2) ≤ 1277079 / 1250000 := (c2_no5_bound U2 fun u hu => by
    obtain ⟨huR7, hnot⟩ := Finset.mem_filter.mp hu; obtain ⟨hup, hu2, hu3, hu5, _, _⟩ := hR0_pf u (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase huR7))
    have hodd : u % 2 = 1 := by rcases hup.eq_two_or_odd with e | e <;> omega
    have h3ne : u % 3 ≠ 0 := fun h0 => hu3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hup).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    by_cases h1 : u % 3 = 1
    · have h54 : u % 5 = 4 := by by_contra hne; exact hnot ⟨h1, hne⟩
      exact ⟨hup, hu5, Or.inr (by omega)⟩
    · exact ⟨hup, hu5, Or.inl (by omega)⟩).trans (by norm_num)
  obtain ⟨z, hzS, hz3, hzle⟩ := hz257; obtain ⟨hzp, hz2, hzsq⟩ := (hS z).mp hzS
  have hzR7 : z ∈ R7 := Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨hz2, Nat.mem_primeFactors.mpr ⟨hzp, (dvd_pow_self z (by norm_num)).trans hzsq, hn⟩⟩⟩⟩⟩⟩
  have hc_U1 : U1.card ≤ (R7.erase z).card := Finset.card_le_card fun x hx => Finset.mem_erase.mpr ⟨by have := (Finset.mem_filter.mp hx).2.1; omega, (Finset.mem_filter.mp hx).1⟩
  have hc_z : (R7.erase z).card + 1 = R7.card := Finset.card_erase_add_one hzR7; have hc_13 : R13.card + 1 = R0.card := Finset.card_erase_add_one h13R0
  have hc_q : R0.card + 1 = (T.erase 5).card := Finset.card_erase_add_one hq5; have hc_5 : (T.erase 5).card + 1 = T.card := Finset.card_erase_add_one h5T
  have hc_T : T.card ≤ padicValNat 2 n := card_odd_even_le h hcard (by omega)
  have hn13 : 13 ∉ U1 := fun hm => Finset.notMem_erase 13 R0 (Finset.mem_of_mem_erase (Finset.mem_filter.mp hm).1)
  have hn7 : 7 ∉ insert 13 U1 := by
    simp only [Finset.mem_insert]; rintro (e | hm); · omega
    · exact Finset.notMem_erase 7 R13 (Finset.mem_filter.mp hm).1
  have hW_card : (insert 7 (insert 13 U1)).card ≤ 187 + m := by
    rw [Finset.card_insert_of_notMem hn7, Finset.card_insert_of_notMem hn13]
    rcases hcard_m with ⟨h7n, ha_m⟩ | ⟨_, ha_m⟩
    · have h7R13 : 7 ∈ R13 := Finset.mem_erase.mpr ⟨by norm_num, Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by norm_num, Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_primeFactors.mpr ⟨by norm_num, h7n, hn⟩⟩⟩⟩⟩
      have hc_7 : R7.card + 1 = R13.card := Finset.card_erase_add_one h7R13; omega
    · have hc_7 : R7.card ≤ R13.card := Finset.card_erase_le; omega
  have hW_prod := p1_no5_finset_bound (insert 7 (insert 13 U1)) (fun u hu => by
    simp only [Finset.mem_insert] at hu; rcases hu with rfl | rfl | hu1
    · exact ⟨by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, by norm_num, by norm_num⟩
    · obtain ⟨huR7, hu1'⟩ := Finset.mem_filter.mp hu1; exact ⟨(hR0_pf u (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase huR7))).1, hu1'⟩) hW_card hm
  rw [Finset.prod_insert hn7, Finset.prod_insert hn13, show (1 : ℚ) + 1 / ((7 : ℕ) : ℚ) = 8 / 7 by norm_num, show (1 : ℚ) + 1 / ((13 : ℕ) : ℚ) = 14 / 13 by norm_num] at hW_prod
  have hU1_1 : ∏ r ∈ U1, f r ≤ ∏ r ∈ U1, (1 + 1 / (r : ℚ)) := Finset.prod_le_prod (hf0 U1) fun r hr => by
    have hr0 := hR0_pf r (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1))
    exact factor_le_one hr0.1.one_lt.le (fact_pos hr0.2.2.2.2.2)
  have hU1_f : ∏ r ∈ U1, f r ≤ (7 / 8 : ℚ) * ((13 / 14) * ((2162927 / 1250000) * (3600 / (3600 - (m : ℚ))))) := by
    have hmul := mul_le_mul_of_nonneg_left hW_prod (by norm_num : (0 : ℚ) ≤ (7 / 8) * (13 / 14))
    have hcancel : ((7 / 8 : ℚ) * (13 / 14)) * ((8 / 7) * ((14 / 13) * ∏ r ∈ U1, (1 + 1 / (r : ℚ)))) = ∏ r ∈ U1, (1 + 1 / (r : ℚ)) := by ring
    rw [hcancel, mul_assoc] at hmul; exact hU1_1.trans hmul
  have hR7_le : ∏ r ∈ R7, f r ≤ ((7 / 8 : ℚ) * ((13 / 14) * ((2162927 / 1250000) * (3600 / (3600 - (m : ℚ)))))) * (1277079 / 1250000) := by
    rw [← Finset.prod_filter_mul_prod_filter_not R7 (fun r => r % 3 = 1 ∧ r % 5 ≠ 4)]
    exact mul_le_mul hU1_f (hU2_sq.trans hU2_c2) (Finset.prod_nonneg (hf0 U2)) ((Finset.prod_nonneg (hf0 U1)).trans hU1_f)
  have hp7 := (peel_factor_le 7 (hf0 R13) hF7_1 fun hm7 => h7_le (Nat.dvd_of_mem_primeFactors (hR0_pf 7 (Finset.mem_of_mem_erase hm7)).2.2.2.2.2)).trans
    (mul_le_mul_of_nonneg_left hR7_le ((by norm_num : (0 : ℚ) ≤ 1).trans hF7_1))
  have hT_le : ∏ r ∈ T, f r ≤ (26 / 25 : ℚ) * (Q_fac * (F13 * (F7 * (((7 / 8) * ((13 / 14) * ((2162927 / 1250000) * (3600 / (3600 - (m : ℚ)))))) * (1277079 / 1250000))))) := by
    rw [← Finset.mul_prod_erase T f h5T, ← Finset.mul_prod_erase (T.erase 5) f hq5, ← Finset.mul_prod_erase ((T.erase 5).erase q) f h13R0, show f 5 = 26 / 25 by dsimp [f]; rw [hv5]; norm_num]
    have hfq : f q ≤ Q_fac := by dsimp [f]; rw [hvq, pow_one]; exact hq_le
    exact mul_le_mul_of_nonneg_left (mul_le_mul hfq (mul_le_mul h13_le hp7 (Finset.prod_nonneg (hf0 R13)) ((by positivity : (0 : ℚ) ≤ 1 + 1 / (13 : ℚ) ^ n.factorization 13).trans h13_le))
      (mul_nonneg (hf0 R0 13 h13R0) (Finset.prod_nonneg (hf0 R13))) ((by positivity : (0 : ℚ) ≤ 1 + 1 / (q : ℚ)).trans hq_le)) (by norm_num)
  have hW := weight_eq h; rw [fact2_eq n] at hW
  exact absurd (((le_of_eq hW.symm).trans (mul_le_mul (two_factor_le ha125) hT_le (Finset.prod_nonneg (hf0 T)) (by norm_num))).trans_lt hfin) (by norm_num)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H3_R1_H1_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩; refine ⟨max (max A1 A2) (max A3 A4), ?_⟩; intro n; dsimp only
  intro hn S hS _ hNo3 ha8 ha872 _ hSimple hEven hOddCard hSupplier hOrder hOddSupply hF3 hF4 hF5 hF6 _ _ _ h5S hv5 h13n h7ne hv7 hrep4 hSimpleQ
  have hn0 : n ≠ 0 := hn.2.ne'; obtain ⟨q, hqpf, hvq, hq150, hq750, hq199, hvq5, hno5, hmod5_4⟩ := hSimpleQ; have ⟨z, hzS, hz3, hz257, _⟩ := hOddSupply
  have hmod5_exp : ∀ r ∈ n.primeFactors, r ≠ 2 → (r % 5 = 2 ∨ r % 5 = 3) → n.factorization r % 4 ≠ 2 := fun _ hr hr2 hr5 => exp_mod4_ne_two_of_no5 hq150 hno5 hr hr2 hr5
  have hqf200 : 1 + 1 / (q : ℚ) ≤ 200 / 199 := by linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 199) (by exact_mod_cast hq199 : (199 : ℚ) ≤ q)]
  rcases mem_S_or_fact_one hn0 hS 13 (by norm_num) (by norm_num) h13n with h13S | ⟨h13pf, hv13⟩
  · obtain ⟨hv13ge3, h13comp, h13_no7⟩ := thirteen_rep_props hn hS hEven h13S hqpf hvq hq150 hq750 hq199 hno5
    have hcard3 := card_ge_three h5S h13S hzS (by norm_num) (by omega) (by omega)
    by_cases h7d : 7 ∣ n
    · have hv7ge3 := hv7 h7d; have h7S : 7 ∈ S := (hS 7).mpr ⟨by norm_num, by norm_num, ((by norm_num : Nat.Prime 7).pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩
      by_cases hcard4 : S.card ≤ 4
      · exact (h1 n hn S hS hcard3 hcard4 hNo3 ha8 ha872 hSimple hEven hOddCard hSupplier hOrder hOddSupply h5S hv5 h13n h7ne (Or.inr ⟨h13S, hv13ge3, Or.inl ⟨h7S, hv7ge3⟩⟩) hmod5_exp hrep4 ⟨q, hqpf, hvq, hq150, hq750, hq199, hvq5, hno5, hmod5_4⟩).trans ((le_max_left A1 A2).trans (le_max_left _ _))
      · have ha1080 : 1080 ≤ padicValNat 2 n := by
          by_contra hlt; exact not_a_bound hn hS hNo3 ha8 (by omega) hEven hOddCard h5S hv5 h13n ⟨z, hzS, hz3, hz257⟩ hqpf hvq hq150 hq199 hmod5_4 (Q_fac := 200 / 199) (F13 := 2198 / 2197) (F7 := 344 / 343) (m := 882) (by norm_num) hqf200 ((factor_le_pow 13 (by norm_num) hv13ge3).trans (by norm_num)) (fun _ => (factor_le_pow 7 (by norm_num) hv7ge3).trans (by norm_num)) (Or.inl ⟨h7d, by omega⟩) (by norm_num) (by norm_num)
        exact (h3 n hn S hS (by omega) hNo3 ha8 ha1080 hSimple hEven hOddCard hSupplier hOrder hOddSupply hF3 hF4 hF5 hF6 h5S hv5 h13S hv13ge3 h7S hv7ge3 (seven_comp_props hn hS hEven h7S) h13comp hmod5_exp hrep4 ⟨q, hqpf, hvq, hq150, hq750, hq199, hvq5, hno5, hmod5_4⟩).trans ((le_max_left A3 A4).trans (le_max_right _ _))
    · obtain ⟨hv13_4, hv13ge4, hno7, hmod7, hq_gap⟩ := h13_no7 h7d
      by_cases hcard4 : S.card ≤ 4
      · exact (h1 n hn S hS hcard3 hcard4 hNo3 ha8 ha872 hSimple hEven hOddCard hSupplier hOrder hOddSupply h5S hv5 h13n h7ne (Or.inr ⟨h13S, hv13ge3, Or.inr ⟨h7d, hv13_4, hv13ge4⟩⟩) hmod5_exp hrep4 ⟨q, hqpf, hvq, hq150, hq750, hq199, hvq5, hno5, hmod5_4⟩).trans ((le_max_left A1 A2).trans (le_max_left _ _))
      · have h13_f4 : 1 + 1 / (13 : ℚ) ^ n.factorization 13 ≤ 28562 / 28561 := (factor_le_pow 13 (by norm_num) hv13ge4).trans (by norm_num)
        have ha1088 : 1088 ≤ padicValNat 2 n := by
          by_contra hlt; exact not_a_bound hn hS hNo3 ha8 (by omega) hEven hOddCard h5S hv5 h13n ⟨z, hzS, hz3, hz257⟩ hqpf hvq hq150 hq199 hmod5_4 (Q_fac := 200 / 199) (F13 := 28562 / 28561) (F7 := 1) (m := 891) (by norm_num) hqf200 h13_f4 (fun hd => absurd hd h7d) (Or.inr ⟨h7d, by omega⟩) (by norm_num) (by norm_num)
        have ha1104 : q ≠ 199 → 1104 ≤ padicValNat 2 n := fun hqne => by
          have hq1549 : 1549 ≤ q := hq_gap.resolve_left hqne
          have hqf1550 : 1 + 1 / (q : ℚ) ≤ 1550 / 1549 := by linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 1549) (by exact_mod_cast hq1549 : (1549 : ℚ) ≤ q)]
          by_contra hlt; exact not_a_bound hn hS hNo3 ha8 (by omega) hEven hOddCard h5S hv5 h13n ⟨z, hzS, hz3, hz257⟩ hqpf hvq hq150 hq199 hmod5_4 (Q_fac := 1550 / 1549) (F13 := 28562 / 28561) (F7 := 1) (m := 907) (by norm_num) hqf1550 h13_f4 (fun hd => absurd hd h7d) (Or.inr ⟨h7d, by omega⟩) (by norm_num) (by norm_num)
        exact (h4 n hn S hS (by omega) hNo3 h7d ha8 ha1088 hSimple hEven hOddCard hSupplier hOrder hOddSupply hF3 hF4 hF5 hF6 h5S hv5 h13S hv13_4 hv13ge4 h13comp.2.1 hno7 hmod7 hmod5_exp hrep4 ⟨q, hqpf, hvq, hq150, hq750, hq_gap, ha1104, hvq5, hno5, hmod5_4⟩).trans ((le_max_right A3 A4).trans (le_max_right _ _))
  · obtain ⟨h7S, hv7ge3, hno13, hq13, hmod13, h7chains⟩ := thirteen_simple_props hn hS hEven h5S hv5 h13pf hv13 hv7 hqpf hvq hq150 hno5
    have h7d : 7 ∣ n := (dvd_pow_self 7 (by norm_num)).trans ((hS 7).mp h7S).2.2
    have hcard3 := card_ge_three h5S h7S hzS (by norm_num) (by omega) (by omega)
    by_cases hcard4 : S.card ≤ 4
    · exact (h1 n hn S hS hcard3 hcard4 hNo3 ha8 ha872 hSimple hEven hOddCard hSupplier hOrder hOddSupply h5S hv5 h13n h7ne (Or.inl ⟨hv13, h7S, hv7ge3⟩) hmod5_exp hrep4 ⟨q, hqpf, hvq, hq150, hq750, hq199, hvq5, hno5, hmod5_4⟩).trans ((le_max_left A1 A2).trans (le_max_left _ _))
    · have ha880 : 4 ≤ n.factorization 7 → 880 ≤ padicValNat 2 n := fun hv7ge4 => by
        by_contra hlt; exact not_a_bound hn hS hNo3 ha8 (by omega) hEven hOddCard h5S hv5 h13n ⟨z, hzS, hz3, hz257⟩ hqpf hvq hq150 hq199 hmod5_4 (Q_fac := 200 / 199) (F13 := 14 / 13) (F7 := 2402 / 2401) (m := 682) (by norm_num) hqf200 (by rw [hv13]; norm_num) (fun _ => (factor_le_pow 7 (by norm_num) hv7ge4).trans (by norm_num)) (Or.inl ⟨h7d, by omega⟩) (by norm_num) (by norm_num)
      exact (h2 n hn S hS (by omega) hNo3 ha8 ha872 ha880 hSimple hEven hOddCard hSupplier hOrder hOddSupply hF3 hF4 hF5 hF6 h5S hv5 h13pf hv13 h7S hv7ge3 hno13 hmod13 h7chains hmod5_exp hrep4 ⟨q, hqpf, hvq, hq150, hq750, hq13, hq199, hvq5, hno5, hmod5_4⟩).trans ((le_max_right A1 A2).trans (le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H3_R1_H1_R1_H1_R1
