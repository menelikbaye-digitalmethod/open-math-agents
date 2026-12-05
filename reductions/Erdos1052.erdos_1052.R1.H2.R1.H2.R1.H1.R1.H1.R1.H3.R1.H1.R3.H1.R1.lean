import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3

/-! The unitary divisor sum sieves the exponents of 2 and 65537.
The thickness product bounds the least repeated odd prime other than 65537,
allowing the two remaining exponent families to use bounds local to that prime. -/

-- Credit: @GodParticle72774

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3_H1_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

theorem component_dvd {n p : ℕ} (hp : p ∈ n.primeFactors)
    (h : Erdos1052.IsUnitaryPerfect n) : p ^ n.factorization p + 1 ∣ 2 * n := by
  rw [← prod_eq_two_mul h, add_comm]
  exact dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp

theorem block_dvd {b m d q : ℕ} (hm : m = d * (2 * (m / (2 * d)) + 1))
    (hq : q ∣ b ^ d + 1) : q ∣ b ^ m + 1 := by
  have odd : Odd (2 * (m / (2 * d)) + 1) := ⟨_, rfl⟩
  have h := odd.nat_add_dvd_pow_add_pow (b ^ d) 1
  rw [one_pow, ← pow_mul, ← hm] at h
  exact hq.trans h

set_option maxHeartbeats 800000 in
theorem sieve {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∣ n) (h19 : 19 ∣ n) (hF : 65537 ^ 2 ∣ n)
    (no5sq : ¬5 ^ 2 ∣ n) (no19sq : ¬19 ^ 2 ∣ n)
    (sm : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (res : padicValNat 2 n % 32 = 16) :
    (¬3 ∣ padicValNat 2 n) ∧ (¬7 ∣ padicValNat 2 n) ∧
    (n.factorization 65537 % 32 = 16 ∨ 128 ∣ n.factorization 65537) := by
  have mem {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩
  have mF := mem (p := 65537) (by norm_num) ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hF)
  have F := component_dvd mF h
  have T := component_dvd (mem Nat.prime_two h2) h
  rw [Nat.factorization_def n Nat.prime_two] at T
  have exclude (q : ℕ) (pr : q.Prime) (odd : ¬q ∣ 2) (lt : q < 1899)
      (out : ¬(q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨
          q = 223 ∨ q = 991 ∨ q = 1783)) : ¬q ∣ 2 * n :=
    fun hd => out (sm q pr ((pr.dvd_mul.mp hd).resolve_left odd) lt)
  have no3 : ¬3 ∣ padicValNat 2 n := by
    intro hd
    apply exclude 193 (by norm_num) (by decide) (by decide) (by decide)
    exact (block_dvd (d := 48) (by clear * - res hd; omega) (by decide +kernel)).trans T
  have no7 : ¬7 ∣ padicValNat 2 n := by
    intro hd
    apply exclude 449 (by norm_num) (by decide) (by decide) (by decide)
    exact (block_dvd (d := 112) (by clear * - res hd; omega) (by decide +kernel)).trans T
  refine ⟨no3, no7, ?_⟩
  have pr19 : Nat.Prime 19 := by norm_num
  have m19 := mem pr19 h19
  have e19 : n.factorization 19 = 1 := by
    have l := (pr19.dvd_iff_one_le_factorization h.2.ne').mp h19
    have u := mt (pr19.pow_dvd_iff_le_factorization h.2.ne').mpr no19sq
    clear * - l u
    omega
  have no5 : ¬5 ∣ 65537 ^ n.factorization 65537 + 1 := by
    intro hd
    have sub : ({19, 65537} : Finset ℕ) ⊆ n.primeFactors := by
      simpa only [insert_subset_iff, singleton_subset_iff] using And.intro m19 mF
    have both := prod_dvd_prod_of_subset _ _ (fun p => 1 + p ^ n.factorization p) sub
    rw [prod_insert (by decide), prod_singleton, e19, pow_one, prod_eq_two_mul h] at both
    have h25 := (mul_dvd_mul (by decide : 5 ∣ 1 + 19) (by simpa only [add_comm] using hd)).trans both
    exact no5sq ((by decide : Nat.Coprime 25 2).dvd_of_dvd_mul_left h25)
  let e := n.factorization 65537
  have avoid (d q : ℕ) (bad : ¬q ∣ 65537 ^ e + 1)
      (cert : q ∣ 65537 ^ d + 1) : e % (2 * d) ≠ d := by
    intro eq
    apply bad
    apply block_dvd _ cert
    have hdiv := Nat.mod_add_div e (2 * d)
    rw [eq] at hdiv
    calc
      e = d + (2 * d) * (e / (2 * d)) := hdiv.symm
      _ = _ := by ring
  have absent (q : ℕ) (pr : q.Prime) (odd : ¬q ∣ 2) (lt : q < 1899)
      (out : ¬(q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨
          q = 223 ∨ q = 991 ∨ q = 1783)) : ¬q ∣ 65537 ^ e + 1 :=
    fun hd => exclude q pr odd lt out (hd.trans F)
  have b1 := avoid 1 11 (absent 11 (by norm_num) (by decide) (by decide) (by decide)) (by decide +kernel)
  have b2 := avoid 2 5 no5 (by decide +kernel)
  have b4 := avoid 4 17 (absent 17 (by norm_num) (by decide) (by decide) (by decide)) (by decide +kernel)
  have b8 := avoid 8 257 (absent 257 (by norm_num) (by decide) (by decide) (by decide)) (by decide +kernel)
  have b32 := avoid 32 1409 (absent 1409 (by norm_num) (by decide) (by decide) (by decide)) (by decide +kernel)
  have b64 := avoid 64 641 (absent 641 (by norm_num) (by decide) (by decide) (by decide)) (by decide +kernel)
  change e % 32 = 16 ∨ 128 ∣ e
  clear * - b1 b2 b4 b8 b32 b64
  omega

theorem component_branches {n e : ℕ} (component : 65537 ^ e + 1 ∣ 2 * n) :
    (e % 32 = 16 → (65537 ^ 16 + 1) / 2 ∣ n) ∧
    (128 ∣ e → ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 65537 ^ e + 1 →
      q ∣ n ∧ q % 256 = 1) := by
  constructor
  · intro low
    have block : 65537 ^ 16 + 1 ∣ 65537 ^ e + 1 :=
      block_dvd (d := 16) (by omega) dvd_rfl
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
    exact (show 2 * ((65537 ^ 16 + 1) / 2) = 65537 ^ 16 + 1 by decide +kernel) ▸
      block.trans component
  · rintro ⟨j, rfl⟩ q pr ne hd
    have no2 : ¬q ∣ 2 := fun d => ne ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp d)
    refine ⟨(pr.dvd_mul.mp (hd.trans component)).resolve_left no2, ?_⟩
    have dyadic : q ∣ (65537 ^ j) ^ (2 ^ 7) + 1 := by
      rw [← pow_mul, mul_comm j]
      exact hd
    obtain ⟨k, eq⟩ := Nat.pow_pow_add_primeFactors_one_lt pr ne dyadic
    omega

theorem least_partner {S : Finset ℕ} (hF : 65537 ∈ S) (card : S.card ≤ 10)
    (thick : 2501 / 2500 < ∏ p ∈ S, (1 + 5 / (p : ℚ))) :
    ∃ z : Fin 140000, (z : ℕ) ∈ S ∧ (z : ℕ) ≠ 65537 ∧
      ∀ p ∈ S, p ≠ 65537 → (z : ℕ) ≤ p := by
  have small : ∃ p ∈ S.erase 65537, p < 140000 := by
    by_contra! large
    let c : ℚ := 1 + 5 / 140000
    have bound : (∏ p ∈ S.erase 65537, (1 + 5 / (p : ℚ))) ≤ c ^ 9 := calc
      _ ≤ ∏ _p ∈ S.erase 65537, c := by
        apply prod_le_prod
        · intro p _; positivity
        · intro p hp
          have hp' : (140000 : ℚ) ≤ p := by exact_mod_cast large p hp
          exact add_le_add_right (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp') 1
      _ = c ^ (S.erase 65537).card := prod_const _
      _ ≤ c ^ 9 := by
        apply pow_le_pow_right₀ (by norm_num [c])
        rw [card_erase_of_mem hF]
        omega
    have eq := mul_prod_erase S (fun p => 1 + 5 / (p : ℚ)) hF
    rw [← eq] at thick
    norm_num at thick
    norm_num [c] at bound
    linarith only [thick, bound]
  obtain ⟨p, hp, small⟩ := small
  let T := S.erase 65537
  have non : T.Nonempty := ⟨p, hp⟩
  have hm := mem_erase.mp (min'_mem T non)
  exact ⟨⟨T.min' non, (min'_le T p hp).trans_lt small⟩, hm.2, hm.1,
    fun q hq hne => min'_le T q (mem_erase.mpr ⟨hne, hq⟩)⟩

def H1 : Prop :=
  ∀ z : Fin 140000, ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p) →
    ∏ p ∈ S, (((p : ℚ) + 1) / (p - 2 - S.card)) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ p ∈ N, p.Prime ∧ 128 ≤ p ∧ N.card + 3 ≤ p) →
      ∏ p ∈ N, (((p : ℚ) + 1) / (p - 2 - N.card)) ≤ 2101 / 2097 →
      (∃ p ∈ N, p ∣ 2 ^ a + 1 ∧ p % 3 = 2) ∧
      ∀ p ∈ N, p % 3 = 2 → Even (n.factorization p)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ a →
    2501 / 2500 < ∏ p ∈ S, (1 + 5 / (p : ℚ)) →
    2 ≤ S.card → a % 32 = 16 → 65537 ^ 2 ∣ n → ¬43 ∣ a →
    (S.card = 2 → ∀ p ∈ S, p ≠ 65537 → p < 8050 ∧ (p % 3 = 2 → p < 4340)) →
    (8191 ∣ n ∧ ¬8191 ^ 2 ∣ n) → S.card ≤ 10 →
    (¬(7927 ∣ n ∧ ¬7927 ^ 2 ∣ n) → S.card ≤ 7) →
    (z : ℕ) ∈ S → (z : ℕ) ≠ 65537 → (∀ p ∈ S, p ≠ 65537 → (z : ℕ) ≤ p) →
    ¬3 ∣ a → ¬7 ∣ a → n.factorization 65537 % 32 = 16 → (65537 ^ 16 + 1) / 2 ∣ n → a ≤ A

def H2 : Prop :=
  ∀ z : Fin 140000, ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p) →
    ∏ p ∈ S, (((p : ℚ) + 1) / (p - 2 - S.card)) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ p ∈ N, p.Prime ∧ 128 ≤ p ∧ N.card + 3 ≤ p) →
      ∏ p ∈ N, (((p : ℚ) + 1) / (p - 2 - N.card)) ≤ 2101 / 2097 →
      (∃ p ∈ N, p ∣ 2 ^ a + 1 ∧ p % 3 = 2) ∧
      ∀ p ∈ N, p % 3 = 2 → Even (n.factorization p)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ a →
    2501 / 2500 < ∏ p ∈ S, (1 + 5 / (p : ℚ)) →
    2 ≤ S.card → a % 32 = 16 → 65537 ^ 2 ∣ n → ¬43 ∣ a →
    (S.card = 2 → ∀ p ∈ S, p ≠ 65537 → p < 8050 ∧ (p % 3 = 2 → p < 4340)) →
    (8191 ∣ n ∧ ¬8191 ^ 2 ∣ n) → S.card ≤ 10 →
    (¬(7927 ∣ n ∧ ¬7927 ^ 2 ∣ n) → S.card ≤ 7) →
    (z : ℕ) ∈ S → (z : ℕ) ≠ 65537 → (∀ p ∈ S, p ≠ 65537 → (z : ℕ) ≤ p) →
    ¬3 ∣ a → ¬7 ∣ a → 128 ∣ n.factorization 65537 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 65537 ^ n.factorization 65537 + 1 →
      q ∣ n ∧ q % 256 = 1) → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3.H1 := by
  intro first second
  classical
  choose B hB using first
  choose C hC using second
  let cap := fun z : Fin 140000 => max (B z) (C z)
  refine ⟨univ.sup cap, ?_⟩
  intro n h sq S hS adm prod _ h3 h5 h7 h19 univCond _ _ h31 sm h223 h991 h1783 ha thick k2 res hF no43 pair m8191 k10 k7
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by decide : 1 ≤ 48) ha)
  have ferm := (hS 65537).mpr ⟨by norm_num, by decide, hF⟩
  have simple (p : ℕ) (pr : p.Prime) (ne : p ≠ 2) (lt : p < 128) : ¬p ^ 2 ∣ n :=
    fun hd => (not_le.mpr lt) (adm p ((hS p).mpr ⟨pr, ne, hd⟩)).1
  obtain ⟨no3, no7, strata⟩ := sieve h h2 h19 hF (simple 5 (by norm_num) (by decide) (by decide))
    (simple 19 (by norm_num) (by decide) (by decide)) sm res
  obtain ⟨z, hz, ne, least⟩ := least_partner ferm k10 thick
  have lim : cap z ≤ univ.sup cap := le_sup (f := cap) (mem_univ z)
  have mF : 65537 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by norm_num, (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hF, h.2.ne'⟩
  obtain ⟨fixed, orders⟩ := component_branches (component_dvd mF h)
  rcases strata with low | high
  · exact ((hB z n h sq S hS adm prod h3 h5 h7 h19 h31 univCond sm h223 h991 h1783 ha thick
      k2 res hF no43 pair m8191 k10 k7 hz ne least no3 no7 low (fixed low)).trans (le_max_left _ _)).trans lim
  · exact ((hC z n h sq S hS adm prod h3 h5 h7 h19 h31 univCond sm h223 h991 h1783 ha thick
      k2 res hF no43 pair m8191 k10 k7 hz ne least no3 no7 high (orders high)).trans (le_max_right _ _)).trans lim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3_H1_R1
