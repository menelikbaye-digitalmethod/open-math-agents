import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1

-- Derived from the merged proof of Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R1.H1:
-- only the shared header and the slice proving case 4 are copied; the step is that case.

/-! Completes the odd-exponent minimum case of PR #41991. The proof excludes every possible minimum using the unitary product and ordinary-prime successor inequalities. The finite descent and collision lemma of @Pixelstorm44 are used in the lower-prime part. -/

/-
# The three remaining least odd repeated primes in the thick 991 branch

H1 reduces the six bases of PR #41991 to 7927, 8191 and 16381. At the three
remaining bases H2, H3 and H4 ask for uniform bounds on the binary exponent.
Their maximum gives one bound for every one of the six original bases.
The structural H1 is separately proved from the physical component equations.
-/

namespace OMA.OddMinimumCompletion

def H1 : Prop :=
  ∀ z n : ℕ, z.Prime → 2622 ≤ z → z < 250100 →
    z ∈ ({7927,8191,16381,37657,131071,228223} : Finset ℕ) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q < 1899 → q ∣ z+1 →
      (q = 19 ∨ q = 991 ∨ q = 1783) ∧ ¬ q^2 ∣ z+1) →
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → 128 ∣ padicValNat 2 n →
    S.card ≤ 20 → z ∈ S → (∀ p ∈ S, z ≤ p) → Odd (n.factorization z) →
    z ∈ ({7927,8191,16381} : Finset ℕ)

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    (∀ q : ℕ, q.Prime → q ≠ 2 → q < 1899 → q ∣ 7927+1 →
      (q = 19 ∨ q = 991 ∨ q = 1783) ∧ ¬ q^2 ∣ 7927+1) →
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → 128 ∣ padicValNat 2 n →
    S.card ≤ 20 → 7927 ∈ S → (∀ p ∈ S, 7927 ≤ p) → Odd (n.factorization 7927) → padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    (∀ q : ℕ, q.Prime → q ≠ 2 → q < 1899 → q ∣ 8191+1 →
      (q = 19 ∨ q = 991 ∨ q = 1783) ∧ ¬ q^2 ∣ 8191+1) →
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → 128 ∣ padicValNat 2 n →
    S.card ≤ 20 → 8191 ∈ S → (∀ p ∈ S, 8191 ≤ p) → Odd (n.factorization 8191) → padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    (∀ q : ℕ, q.Prime → q ≠ 2 → q < 1899 → q ∣ 16381+1 →
      (q = 19 ∨ q = 991 ∨ q = 1783) ∧ ¬ q^2 ∣ 16381+1) →
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → 128 ∣ padicValNat 2 n →
    S.card ≤ 20 → 16381 ∈ S → (∀ p ∈ S, 16381 ≤ p) → Odd (n.factorization 16381) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro locate h₂ h₃ h₄
  obtain ⟨A,t₂⟩ := h₂
  obtain ⟨B,t₃⟩ := h₃
  obtain ⟨C,t₄⟩ := h₄
  intro z
  refine ⟨max A (max B C), ?_⟩
  intro n zp zl zh cand test hn sq S reps geo adm h4 d3 d5 d7 d19 ext h16 mod64 d31 small d223 d991 d1783 ha thick card h128 card20 mem low odd
  have loc := locate z n zp zl zh cand test hn sq S reps geo adm h4 d3 d5 d7 d19 ext h16 mod64 d31 small d223 d991 d1783 ha thick card h128 card20 mem low odd
  simp only [Finset.mem_insert,Finset.mem_singleton] at loc
  rcases loc with rfl|rfl|rfl
  · exact (t₂ n test hn sq S reps geo adm h4 d3 d5 d7 d19 ext h16 mod64 d31 small d223 d991 d1783 ha thick card h128 card20 mem low odd).trans (le_max_left ..)
  · exact (t₃ n test hn sq S reps geo adm h4 d3 d5 d7 d19 ext h16 mod64 d31 small d223 d991 d1783 ha thick card h128 card20 mem low odd).trans ((le_max_left ..).trans (le_max_right ..))
  · exact (t₄ n test hn sq S reps geo adm h4 d3 d5 d7 d19 ext h16 mod64 d31 small d223 d991 d1783 ha thick card h128 card20 mem low odd).trans ((le_max_right ..).trans (le_max_right ..))

end OMA.OddMinimumCompletion


/-
The least repeated prime 16381 with odd exponent supplies 8191, terminating
that Mersenne path. Its own non-Mersenne leaf fibre skips the first five
binary shifts. When 7927 occurs, the first ordinary supplier of 19 is at
least 622477. An explicit bound for the remaining smooth reciprocal mass
then contradicts the physical product equation in both cases.
The smooth-mass and predecessor arguments use the registered Erdos1052C7,
C9, C11 and C16 reductions. The small-prime descent is adapted from
@Pixelstorm44's PR 41991. This proof uses the full original H4 quantifiers.
-/

namespace OMA.Minimum16381
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem improved_nleaf {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u = 16381 then (2 / 1572574 : ℚ) else (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2))) ≤ D)
    (L : Finset ℕ) (pr : ∀q∈L,q.Prime)
    (hL : ∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 / (1 - D) := by
  have hu : ∀ q ∈ L, (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 0 ∧
      ¬ 2 ∣ (q + 1) / 2 ^ (q + 1).factorization 2 ∧ 1 ≤ (q + 1).factorization 2 ∧
      q + 1 = 2 ^ (q + 1).factorization 2 * ((q + 1) / 2 ^ (q + 1).factorization 2) :=
    fun q hq => by
      obtain ⟨h2, _, _, _⟩ := hL q hq
      have hN0 : q + 1 ≠ 0 := by omega
      exact ⟨(Nat.ordCompl_pos 2 hN0).ne', Nat.not_dvd_ordCompl Nat.prime_two hN0,
        Nat.prime_two.factorization_pos_of_dvd hN0 h2,
        (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm⟩
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun q => (q + 1) / 2 ^ (q + 1).factorization 2)
    (t := L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  obtain ⟨U, hU⟩ : ∃ U : Finset ℕ, U = L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2) :=
    ⟨_, rfl⟩
  rw [← hU]
  have h3 : ∀ u ∈ U, 3 ≤ u ∧ u % 3 ≠ 0 ∧
      (u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) := fun u hu' => by
    rw [hU] at hu'
    obtain ⟨q, hq, hqu⟩ := Finset.mem_image.mp hu'
    obtain ⟨h0, hodd, hk, he⟩ := hu q hq
    obtain ⟨h2, _, hne1, hc⟩ := hL q hq
    have hdvd : u ∣ q + 1 := hqu ▸ Nat.ordCompl_dvd (q + 1) 2
    rw [hqu] at h0 hodd hne1
    have hr : ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N := fun r hr hrd =>
      hc r hr (fun h2' => hodd (h2' ▸ hrd)) (hrd.trans hdvd)
    refine ⟨by omega, fun h30 => ?_, h0, hne1, hr⟩
    have := (hN 3 (hr 3 (by norm_num) (Nat.dvd_of_mod_eq_zero h30))).2
    omega
  have hx0 : ∀ u ∈ U, (0 : ℚ) ≤ (if u = 16381 then (2 / 1572574 : ℚ) else (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2))) := fun u hu' => by
    have huq : (3 : ℚ) ≤ u := by exact_mod_cast (h3 u hu').1
    split_ifs
    · norm_num
    · exact div_nonneg (by norm_num) (by linarith)
    · exact div_nonneg (by norm_num) (by linarith)
  refine (Finset.prod_le_prod (g := fun u : ℕ => 1 + (if u = 16381 then (2 / 1572574 : ℚ) else (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2))))
    (fun u _ => Finset.prod_nonneg fun x hx => ?_) (fun u hu' => ?_)).trans ?_
  · obtain ⟨h2, _, _, _⟩ := hL x (Finset.mem_filter.mp hx).1
    have hx1 : 1 ≤ x := by omega
    have hx1q : (1 : ℚ) ≤ x := by exact_mod_cast hx1
    exact div_nonneg (by linarith) (by linarith)
  · by_cases eq : u=16381
    · subst u
      rw [if_pos rfl]
      have shifted := fiber3 (u:=524192) (by decide) (by decide)
        (L.filter (fun q => (q+1)/2^(q+1).factorization 2=16381)) (fun q hq => by
          obtain ⟨hl,he⟩ := mem_filter.mp hq
          obtain ⟨_,_,hk,div⟩ := hu q hl
          rw [he] at div
          have k6 : 6≤(q+1).factorization 2 := by
            by_contra! bad
            generalize (q+1).factorization 2=k at hk div bad
            have prime := pr q hl
            have tab : ∀k∈Finset.range 6, 1≤k → ¬(2^k*16381-1).Prime := by
              intro i hi pos
              have lim := Finset.mem_range.mp hi
              interval_cases i <;> norm_num
            have eq' : 2^k*16381-1=q := by clear * - div; omega
            exact tab k (Finset.mem_range.mpr bad) hk (eq' ▸ prime)
          refine ⟨(hL q hl).2.1,(q+1).factorization 2-5,by omega,?_⟩
          calc q+1 = 2^((q+1).factorization 2-5+5)*16381 := by
                 simpa [Nat.sub_add_cancel (by omega : 5≤(q+1).factorization 2)] using div
               _ = 2^((q+1).factorization 2-5)*524192 := by rw [pow_add]; ring)
      exact shifted.trans (by norm_num)
    · rw [if_neg eq]
      exact fiber3 (h3 u hu').1 (h3 u hu').2.1 _ (fun q hq => by
        obtain ⟨hqL, hqu⟩ := Finset.mem_filter.mp hq
        obtain ⟨h0, hodd, hk, he⟩ := hu q hqL
        exact ⟨(hL q hqL).2.1, _, hk, by rw [← hqu]; exact he⟩)
  have hσ := hD U (fun u hu' => (h3 u hu').2.2)
  have hL1 := one_sub_sum_mul_prod_le U (fun u : ℕ => (if u = 16381 then (2 / 1572574 : ℚ) else (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)))) hx0
  have hP0 : (0 : ℚ) ≤ ∏ u ∈ U, (1 + (if u = 16381 then (2 / 1572574 : ℚ) else (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)))) :=
    Finset.prod_nonneg fun u hu' => by linarith [hx0 u hu']
  rw [le_div_iff₀ (by linarith)]
  have hcmp : (1 : ℚ) - D ≤ 1 - ∑ u ∈ U, (if u = 16381 then (2 / 1572574 : ℚ) else (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2))) := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hcmp hP0]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem mersenne_refined (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) (h8 : 1 ≤ β 8191) :
    ∏ q ∈ L, β q ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * ((1 + 4/196604))) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 8191) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 8191), β q ≤ β 3 * β 7 * β 31 * β 127 := by
    have hsub : L.filter (fun q => q < 8191) ⊆ ({3, 7, 31, 127} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small (hLp q hqL) hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2)
    have e : ∏ q ∈ ({3, 7, 31, 127} : Finset ℕ), β q = β 3 * β 7 * β 31 * β 127 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [e] at h
  have hmemT : ∀ q ∈ L.filter (fun q => ¬ q < 8191), q ∈ L ∧ 8191 ≤ q := fun q hq => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
    exact ⟨h1, by omega⟩
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (L.filter (fun q => ¬ q < 8191))
    (fun q => q < 131071) β
  have hmid : ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => q < 131071), β q ≤
      β 8191 := by
    have hsub : (L.filter (fun q => ¬ q < 8191)).filter (fun q => q < 131071) ⊆ {8191} := by
      intro q hq
      obtain ⟨hqL2, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqL, hge⟩ := hmemT q hqL2
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small7 (hLp q hqL) hk hlt
      rw [Finset.mem_singleton]
      omega
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (hmemT i (Finset.mem_filter.mp hi).1).1).1.le)
      (fun i hi _ => by rw [Finset.mem_singleton.mp hi]; exact h8)
    rwa [Finset.prod_singleton] at h
  have htail : ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071), β q ≤
      (1 + 4/196604) := by
    have hmemT2 : ∀ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071),
        q ∈ L ∧ 131071 ≤ q := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
      exact ⟨(hmemT q h1).1, by omega⟩
    have hle : ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071), β q ≤
        ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071),
          (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hmemT2 q hq).1).1.le)
        (fun q hq => (hLβ q (hmemT2 q hq).1).2)
    have htb := fiber3 (u:=65536) (by decide) (by decide) _ (fun q hq => by
      obtain ⟨hqL,hge⟩ := hmemT2 q hq
      obtain ⟨k,hk⟩ := hLm q hqL
      have prime := hLp q hqL
      have h3 : ¬3∣q+1 := by
        rw [hk]
        exact fun hd => (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow hd)
      have h3q : ¬3∣q := fun d =>
        (Nat.ne_of_lt ((by decide : 3<131071).trans_le hge)) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp d)
      have k17 : 17≤k := by
        by_contra! bad
        have small := Nat.pow_le_pow_right (by decide : 0<2) (show k≤16 by omega)
        norm_num at small
        clear * - hk hge small
        omega
      refine ⟨by clear * - h3 h3q; omega,k-16,by omega,?_⟩
      calc q+1 = 2^(k-16+16) := by rwa [Nat.sub_add_cancel (by omega : 16≤k)]
           _ = 2^(k-16)*65536 := by rw [pow_add]; norm_num)
    refine hle.trans (htb.trans ?_)
    norm_num
  have hnn1 : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => ¬ q < 8191), β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (hmemT q hq).1).1.le
  have hnnA : (0 : ℚ) ≤ ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => q < 131071), β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (hmemT q (Finset.mem_filter.mp hq).1).1).1.le
  have hnnB : (0 : ℚ) ≤ ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071), β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (hmemT q (Finset.mem_filter.mp hq).1).1).1.le
  have hM : (0 : ℚ) ≤ β 3 * β 7 * β 31 * β 127 := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    positivity
  rw [← hsplit, ← hsplit2]
  exact mul_le_mul hsmall (mul_le_mul hmid htail hnnB (by linarith))
    (mul_nonneg hnnA hnnB) hM

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem improved_master {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u = 16381 then (2 / 1572574 : ℚ) else (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2))) ≤ D)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) (h8 : 1 ≤ β 8191)
    (hfin : 1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * ((1+4/196604))) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  -- a path starts at a prime q such that every odd prime factor of q + 1 lies in N
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      1 / (1 - D) := by
    refine (Finset.prod_le_prod
      (fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le)
      (fun q hq => (hB q (hLP q (Finset.mem_filter.mp hq).1)).2)).trans ?_
    refine improved_nleaf (fun z hz => ⟨(hN z hz).1, hNb z hz⟩) D hD1 hD _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1) (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqP := hP q (hLP q hqL)
    have h2 : 2 ∣ q + 1 := by
      rcases hqP.1.eq_two_or_odd with h | h
      · exact absurd h hqP.2
      · omega
    have hn3 : ¬ 3 ∣ q + 1 := fun h3 => by
      have := T3 q (hLP q hqL) h3
      have h3N := hleaf q hqL 3 (by norm_num) (by norm_num) h3
      have := hNb 3 h3N
      omega
    have hq3 : ¬ 3 ∣ q := fun h3 => by
      have hq3' : q = 3 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hqP.1).mp h3).symm
      apply hne
      subst hq3'
      have hd : (3 + 1) / 2 ^ (3 + 1).factorization 2 ∣ 4 := Nat.ordCompl_dvd (3 + 1) 2
      have hodd : ¬ 2 ∣ (3 + 1) / 2 ^ (3 + 1).factorization 2 :=
        Nat.not_dvd_ordCompl Nat.prime_two (by norm_num)
      have hle := Nat.le_of_dvd (by norm_num) hd
      generalize (3 + 1) / 2 ^ (3 + 1).factorization 2 = d at hd hodd hle
      interval_cases d <;> omega
    exact ⟨h2, by omega, hne, hleaf q hqL⟩
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * ((1+4/196604))) := by
    refine mersenne_refined β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1 h8
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * ((1+4/196604))) := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    have h8' : (0 : ℚ) ≤ β 8191 := by linarith
    positivity
  have hNL0 : (0 : ℚ) ≤ 1 / (1 - D) := div_nonneg zero_le_one (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * ((1+4/196604)))) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hNL0
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 1048577 / 1048576 := by
    have h2 : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 20 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hA : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤ 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) :=
    mul_le_mul hT hKr hKr0 (by norm_num)
  have hC := mul_le_mul hA (hpath.trans hprodL)
    (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)
  have e2 : 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) *
      ((1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * ((1+4/196604))))) =
      1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * ((1+4/196604))) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) := by ring
  rw [hEq, e2] at hC
  linarith


end OMA.Minimum16381

namespace OMA.Minimum16381
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem mass {N : Finset ℕ} (pr : ∀z∈N,z.Prime ∧ 16381≤z)
    (geom : ∀z∈N,N.card+3≤z)
    (adm : (∏z∈N,(((z:ℚ)+1)/((z:ℚ)-2-(N.card:ℚ))))≤2101/2097)
    (inside : 16381∈N) {s : ℕ} (seed : s∈N) (res : s%3=2)
    (U : Finset ℕ) (smooth : ∀u∈U,u≠0 ∧ u≠1 ∧ ∀r,r.Prime → r∣u → r∈N) :
    ∑u∈U,(if u=16381 then (2/1572574:ℚ) else
      (if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2))) ≤ 1/4180 := by
  let C : ℚ := 4/3*(49143/49139)
  let w (u : ℕ) : ℚ := if u=16381 then 2/1572574 else (if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2))
  change (∑u∈U,w u) ≤ _
  have sl : 16381≤ s := (pr s seed).2
  have sq : (16381:ℚ)≤ s := by exact_mod_cast sl
  have sd : s≠16381 := fun eq => (by decide : (16381:ℕ)%3≠2) (eq ▸ res)
  have C0 : 0 ≤ C := by norm_num [C]
  let V := (U.erase 16381).erase s
  have vz : 16381∉V := fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl
  have vs : s∉V := notMem_erase _ _
  have sub : ∀u∈V,u∈U := fun u hu => (mem_erase.mp (mem_erase.mp hu).2).2
  have lo : ∀u∈U,16381≤u := fun u hu => by
    obtain ⟨nz,one,fac⟩ := smooth u hu
    exact (pr _ (fac _ (Nat.minFac_prime one) (Nat.minFac_dvd u))).2.trans (Nat.minFac_le (Nat.pos_of_ne_zero nz))
  have one : 1∉V := fun h => (smooth 1 (sub 1 h)).2.1 rfl
  have sOne : s≠1 := by omega
  have safe (p : ℕ) (pm : p∈N) (r : ℕ) (rp : r.Prime) (rd : r∣p) : r∈N := ((Nat.prime_dvd_prime_iff_eq rp (pr p pm).1).mp rd) ▸ pm
  have allrec := smooth_recip N (fun z hz => (pr z hz).1) (insert 1 (insert 16381 (insert s V))) (fun u hu => by
    rcases mem_insert.mp hu with rfl|hu
    · exact ⟨one_ne_zero,fun r rp rd => (rp.not_dvd_one rd).elim⟩
    rcases mem_insert.mp hu with rfl|hu
    · exact ⟨by decide,safe 16381 inside⟩
    rcases mem_insert.mp hu with heq|hu
    · subst u; exact ⟨(pr _ seed).1.ne_zero,safe s seed⟩
    · exact ⟨(smooth u (sub u hu)).1,(smooth u (sub u hu)).2.2⟩)
  have znot : 16381∉insert s V := by simp [sd.symm,vz]
  have onenot : 1∉insert 16381 (insert s V) := by simp [sOne.symm,one]
  rw [sum_insert onenot,sum_insert znot,sum_insert vs] at allrec
  norm_num only [Nat.cast_one, div_one, Nat.cast_ofNat] at allrec
  have totalSub : U ⊆ insert 16381 (insert s V) := by
    intro u hu
    by_cases ez : u=16381
    · exact mem_insert.mpr (Or.inl ez)
    by_cases es : u=s
    · exact mem_insert_of_mem (mem_insert.mpr (Or.inl es))
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨es,mem_erase.mpr ⟨ez,hu⟩⟩))
  have total := sum_le_sum_of_subset_of_nonneg (f:=w) totalSub (fun u hu _ => by
    rcases mem_insert.mp hu with rfl|hu
    · norm_num [w]
    rcases mem_insert.mp hu with heq|h
    · subst u
      rw [show w s=2/(3*(s:ℚ)-2) by simp [w,sd,res]]
      exact div_nonneg (by norm_num) (by linarith)
    · have ul : (16381:ℚ)≤u := by exact_mod_cast lo u (sub u h)
      simp only [w]
      split_ifs <;> exact div_nonneg (by norm_num) (by linarith))
  rw [sum_insert znot,sum_insert vs] at total
  have spval : w s=2/(3*(s:ℚ)-2) := by simp [w,sd,res]
  have zval : w 16381 = 2/1572574 := by norm_num [w]
  rw [spval,zval] at total
  have bound := sum_le_sum (s:=V) (fun u hu => by
    have different := (mem_erase.mp (mem_erase.mp hu).2).1
    change w u ≤ C*(1/(u:ℚ))
    have x := xw_le (c:=16381) (by decide) (lo u (sub u hu))
    rw [show w u=(if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)) by simp [w,different]]
    convert x using 1; norm_num [C])
  rw [←Finset.mul_sum] at bound
  let K := ∏z∈N,((z:ℚ)/(z-1))
  change 1+(1/(16381:ℚ)+(1/(s:ℚ)+∑u∈V,1/(u:ℚ)))≤K at allrec
  by_cases card : N.card≤4
  · have ecard : (N.erase s).card≤3 := by rw [card_erase_of_mem seed]; omega
    have prd : (∏z∈N.erase s,((z:ℚ)/(z-1)))≤(16381/16380:ℚ)^3 := by
      calc _ ≤ ∏_z∈N.erase s,(16381/16380:ℚ) := by
             apply prod_le_prod
             · intro z hz; have l : (16381:ℚ)≤z := by exact_mod_cast (pr z (mem_erase.mp hz).2).2
               exact div_nonneg (by linarith) (by linarith)
             · intro z hz; have l : (16381:ℚ)≤z := by exact_mod_cast (pr z (mem_erase.mp hz).2).2
               rw [div_le_iff₀ (by linarith)]; linarith
           _ = _ := prod_const _
           _ ≤ _ := pow_le_pow_right₀ (by norm_num) ecard
    have prd' : K≤(s:ℚ)/(s-1)*(16381/16380)^3 := by
      unfold K
      rw [←Finset.mul_prod_erase _ _ seed]
      exact mul_le_mul_of_nonneg_left prd (div_nonneg (by linarith) (by linarith))
    have ex : (s:ℚ)/(s-1)*(16381/16380)^3 ≤ (16381/16380)^3+1/s+1/40000000 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      field_simp [show (0:ℚ)<s by linarith]
      nlinarith [mul_nonneg (sub_nonneg.mpr sq) (sub_nonneg.mpr sq)]
    have ss : 2/(3*(s:ℚ)-2) ≤ 2/(3*16381-2:ℚ) := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have rr := prd'.trans ex
    dsimp [C] at bound
    linarith
  · have eight : (∏z∈N,(1+8/(z:ℚ)))≤2101/2097 := by
      refine (prod_le_prod (fun z hz => by positivity) (fun z hz => ?_)).trans adm
      have ge : (N.card:ℚ)+3≤z := by exact_mod_cast geom z hz
      have c : (5:ℚ)≤N.card := by exact_mod_cast (by omega : 5≤N.card)
      have zp : (0:ℚ)<z := by exact_mod_cast (pr z hz).1.pos
      rw [le_div_iff₀ (by linarith)]
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr c) zp.le]
    have mult := prod_one_add_mul_le N (fun z=>8/(z:ℚ)) (10001/80000) (by norm_num) (by norm_num) (fun z hz=>by positivity)
    have pre : K≤∏z∈N,(1+(10001/80000)*(8/(z:ℚ))) := by
      apply prod_le_prod
      · intro z hz; have l : (16381:ℚ)≤z := by exact_mod_cast (pr z hz).2
        exact div_nonneg (by linarith) (by linarith)
      · intro z hz; have l : (16381:ℚ)≤z := by exact_mod_cast (pr z hz).2
        rw [div_le_iff₀ (by linarith)]
        field_simp
        linarith
    have ss : 2/(3*(s:ℚ)-2) ≤ C*(1/s) := by
      calc 2/(3*(s:ℚ)-2) ≤ 1/(s:ℚ) := by
             rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
           _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num [C])
    dsimp [C] at bound ss
    linarith
end OMA.Minimum16381

namespace OMA.Minimum16381
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem bound_in {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (floor19 : ∀p∈P,19∣p+1 → 622477≤p)
    (no8191 : ∀p∈P, ¬8191∣p+1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u = 16381 then (2 / 1572574 : ℚ) else (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2))) ≤ 1/4180)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (h7927 : 7927 ∈ P) (h7927N : 7927 ∉ N)
    (hN7 : ∀ z ∈ N, 7927 ≤ z) (_h607 : 607 ∉ P) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 991 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 991 h991 hd (by norm_num)
  have T223 : ∀ p ∈ P, 223 ∣ p + 1 → p = 1783 := fun p hp hd =>
    S2 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1783 h1783 hd (by norm_num)
  have T991p : ∀ p ∈ P, 991 ∣ p + 1 → p = 7927 := fun p hp hd =>
    S2 991 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 7927 h7927 hd (by norm_num)
  have hA : ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact h223
    · exact h991
    · exact h1783
  have gap : ∀ q ∈ P, q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 19 → q ≠ 31 → q ≠ 223 → 920 ≤ q := by
    intro q hq e3 e5 e7 e19 e31 e223
    by_cases e991 : q = 991
    · omega
    by_cases e1783 : q = 1783
    · omega
    have hqA : q ∉ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have h := S_abund hP (K_pos hN hK) hKK1 E (Finset.insert_subset hq hA)
    rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
    have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ), (p + 1) = 48711975567360 := by decide
    have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ), p = 24368817447555 := by decide
    rw [e1, e2] at h
    omega
  -- an odd prime factor r of p + 1 (p ∈ P): either r ∈ N (so r ≥ 2100) or r ∈ P
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      2100 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ 920 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hNb r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3
      · exact Or.inl e3
      by_cases e5 : r = 5
      · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7
      · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19
      · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (gap r hrP e3 e5 e7 e19 e31 e223))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (622478 / 622476))) else
      if p = 5 then 6 / 5 * (20 / 19 * (622478 / 622476)) else
      if p = 19 then 20 / 19 * (622478 / 622476) else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) else
      if p = 223 then 224 / 223 * (1784 / 1783 * (228224 / 228222)) else
      if p = 1783 then 1784 / 1783 * (228224 / 228222) else
      if p = 31 then 32 / 31 * (992 / 991 * (7928 / 7927 * (1014656 / 1014654))) else
      if p = 991 then 992 / 991 * (7928 / 7927 * (1014656 / 1014654)) else
      if p = 7927 then 7928 / 7927 * (1014656 / 1014654) else
      if p = 8191 then 8192 / 8191 else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (622478 / 622476))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (622478 / 622476)) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (622478 / 622476) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * (228224 / 228222)) := by rw [hβ]; norm_num
  have b1783 : β 1783 = 1784 / 1783 * (228224 / 228222) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 991 * (7928 / 7927 * (1014656 / 1014654))) := by rw [hβ]; norm_num
  have b991 : β 991 = 992 / 991 * (7928 / 7927 * (1014656 / 1014654)) := by rw [hβ]; norm_num
  have b7927 : β 7927 = 7928 / 7927 * (1014656 / 1014654) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 31 → c ≠ 991 → c ≠ 7927 → c ≠ 8191 → c ≠ 16381 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e31, if_neg e991, if_neg e7927, if_neg e8191, if_neg e16381, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e991 : p = 991
    · subst e991; rw [b991]; norm_num
    by_cases e7927 : p = 7927
    · subst e7927; rw [b7927]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine improved_master hP hN hK hKr hNb (1/4180) (by norm_num) hD E hm T3 β hB ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge := floor19 p hp hd
      rw [b19]
      exact step_ge (t:=622477) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      obtain rfl : p = 1783 := T223 p hp hd
      rw [b223, b1783]; norm_num
    by_cases e1783 : c = 1783
    · subst e1783
      have hge : 228223 ≤ p := T1783w (hP p hp).1 hd
        (S4b 1783 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
      rw [b1783]
      exact step_ge (t := 228223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := T31 p hp hd
      rw [b31, b991]; norm_num
    by_cases e991 : c = 991
    · subst e991
      obtain rfl : p = 7927 := T991p p hp hd
      rw [b991, b7927]; norm_num
    by_cases e7927 : c = 7927
    · subst e7927
      have hge : 1014655 ≤ p := T7927w (hP p hp).1 hd
        (S4b 7927 (by norm_num) (by norm_num) h7927N p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then hN7 r hrN else hmin r hr hr2 hrN hrd)
      rw [b7927]
      exact step_ge (t := 1014655) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      exact (no8191 p hp hd).elim
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; norm_num
  · rw [b3, b7, b31, b127, b8191]; norm_num


set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem bound_out {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (no8191 : ∀p∈P, ¬8191∣p+1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u = 16381 then (2 / 1572574 : ℚ) else (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2))) ≤ 1/4180)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (h607 : 607 ∉ P) (h7927 : 7927 ∉ P) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 991 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 991 h991 hd (by norm_num)
  have T223 : ∀ p ∈ P, 223 ∣ p + 1 → p = 1783 := fun p hp hd =>
    S2 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1783 h1783 hd (by norm_num)
  have hA : ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact h223
    · exact h991
    · exact h1783
  have gap : ∀ q ∈ P, q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 19 → q ≠ 31 → q ≠ 223 → 920 ≤ q := by
    intro q hq e3 e5 e7 e19 e31 e223
    by_cases e991 : q = 991
    · omega
    by_cases e1783 : q = 1783
    · omega
    have hqA : q ∉ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have h := S_abund hP (K_pos hN hK) hKK1 E (Finset.insert_subset hq hA)
    rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
    have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ), (p + 1) = 48711975567360 := by decide
    have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ), p = 24368817447555 := by decide
    rw [e1, e2] at h
    omega
  -- an odd prime factor r of p + 1 (p ∈ P): either r ∈ N (so r ≥ 2100) or r ∈ P
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      2100 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ 920 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hNb r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3
      · exact Or.inl e3
      by_cases e5 : r = 5
      · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7
      · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19
      · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (gap r hrP e3 e5 e7 e19 e31 e223))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (34960 / 34958))) else
      if p = 5 then 6 / 5 * (20 / 19 * (34960 / 34958)) else
      if p = 19 then 20 / 19 * (34960 / 34958) else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) else
      if p = 223 then 224 / 223 * (1784 / 1783 * (228224 / 228222)) else
      if p = 1783 then 1784 / 1783 * (228224 / 228222) else
      if p = 31 then 32 / 31 * (992 / 991 * (126848 / 126846)) else
      if p = 991 then 992 / 991 * (126848 / 126846) else
      if p = 8191 then 8192 / 8191 else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (34960 / 34958))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (34960 / 34958)) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (34960 / 34958) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * (228224 / 228222)) := by rw [hβ]; norm_num
  have b1783 : β 1783 = 1784 / 1783 * (228224 / 228222) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 991 * (126848 / 126846)) := by rw [hβ]; norm_num
  have b991 : β 991 = 992 / 991 * (126848 / 126846) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 31 → c ≠ 991 → c ≠ 8191 → c ≠ 16381 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e31, if_neg e991, if_neg e8191, if_neg e16381, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e991 : p = 991
    · subst e991; rw [b991]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine improved_master hP hN hK hKr hNb (1/4180) (by norm_num) hD E hm T3 β hB ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge : 34959 ≤ p := T19a (hP p hp).1 hd
        (S4b 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have h19r := hmin r hr hr2 hrN hrd
            rcases h with h | h | h | h | h | h | h
            · omega
            · omega
            · omega
            · exact Or.inl h
            · exfalso
              subst h
              have e991 : p = 991 := T31 p hp hrd
              subst e991
              norm_num at hd
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h))
        (by
          by_contra hlt
          rcases hs p hp (by omega) with rfl | rfl | rfl | rfl | rfl <;> norm_num at hd)
        (fun h => h607 (h ▸ hp))
      rw [b19]
      exact step_ge (t := 34959) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      obtain rfl : p = 1783 := T223 p hp hd
      rw [b223, b1783]; norm_num
    by_cases e1783 : c = 1783
    · subst e1783
      have hge : 228223 ≤ p := T1783w (hP p hp).1 hd
        (S4b 1783 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
      rw [b1783]
      exact step_ge (t := 228223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := T31 p hp hd
      rw [b31, b991]; norm_num
    by_cases e991 : c = 991
    · subst e991
      have hge : 126847 ≤ p := T991c (hP p hp).1 hd
        (S4b 991 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
        (fun h => h7927 (h ▸ hp))
      rw [b991]
      exact step_ge (t := 126847) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      exact (no8191 p hp hd).elim
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; norm_num
  · rw [b3, b7, b31, b127, b8191]; norm_num



end OMA.Minimum16381

namespace OMA.Minimum16381
open Finset

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem collision {n z p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors) (hp : p ∈ n.primeFactors) (hne : z ≠ p)
    (he : n.factorization p = 1) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqs : ¬ q^2 ∣ n) (hqp : q ∣ p+1) : ¬ q ∣ z^n.factorization z+1 := by
  intro hd
  have sub : ({z,p} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hz
    · exact hp
  have hprod := Finset.prod_dvd_prod_of_subset ({z,p} : Finset ℕ) n.primeFactors
    (fun t : ℕ => 1+t^n.factorization t) sub
  rw [Finset.prod_pair hne, he, pow_one, prod_eq_two_mul hn] at hprod
  have hdiv : q^2 ∣ 2*n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul (by simpa [Nat.add_comm] using hd : q ∣ 1+z^n.factorization z)
      (by simpa [Nat.add_comm] using hqp : q ∣ 1+p)).trans hprod
  have hcop : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  exact hqs ((hcop.pow_left 2).dvd_of_dvd_mul_left hdiv)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem local_sieve {n z : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (zmem : z ∈ n.primeFactors) (zlo : 1899 ≤ z)
    (hbig : ∀ t ∈ S, 2622 ≤ t)
    (hs : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n) :
    ∀ q : ℕ, q.Prime → q ≠ 2 → q < 1899 → q ∣ z^n.factorization z+1 →
      (q = 19 ∨ q = 991 ∨ q = 1783) ∧ ¬ q^2 ∣ z^n.factorization z+1 := by
  have nz := hn.2.ne'
  have small {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (hlt : q < 2622) : ¬ q^2 ∣ n :=
    fun hd => Nat.not_le_of_gt hlt (hbig q ((hS q).mpr ⟨hq,h2,hd⟩))
  have clashes {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hlt : p < 1899) (hpdiv : p ∣ n)
      (hq : q.Prime) (hq2 : q ≠ 2) (hqlt : q < 2622) (hsuc : q ∣ p+1) :
      ¬ q ∣ z^n.factorization z+1 := by
    have he := hp.factorization_pos_of_dvd nz hpdiv
    have hne := small hp hp2 (hlt.trans (by decide : 1899 < 2622))
    rw [hp.pow_dvd_iff_le_factorization nz] at hne
    exact collision hn zmem (Nat.mem_primeFactors.mpr ⟨hp,hpdiv,nz⟩)
      (by exact ne_of_gt (hlt.trans_le zlo)) (by clear * - he hne; omega) hq hq2 (small hq hq2 hqlt) hsuc
  have component : z^n.factorization z+1 ∣ 2*n := by
    rw [← prod_eq_two_mul hn, Nat.add_comm (z^n.factorization z) 1]
    exact Finset.dvd_prod_of_mem _ zmem
  intro q hq hq2 hlt hd
  have hcop : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  have hqn := hcop.dvd_of_dvd_mul_left (hd.trans component)
  refine ⟨?_, fun h => small hq hq2 (hlt.trans (by decide : 1899<2622)) ((hcop.pow_left 2).dvd_of_dvd_mul_left (h.trans component))⟩
  rcases hs q hq hqn hlt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · contradiction
  · exact (clashes (by norm_num) (by decide) (by decide) h5 hq hq2 (by decide) (by decide) hd).elim
  · exact (clashes (by norm_num) (by decide) (by decide) h19 hq hq2 (by decide) (by decide) hd).elim
  · exact (clashes (by norm_num) (by decide) (by decide) h223 hq hq2 (by decide) (by decide) hd).elim
  · simp
  · exact (clashes (by norm_num) (by decide) (by decide) h991 hq hq2 (by decide) (by decide) hd).elim
  · exact (clashes (by norm_num) (by decide) (by decide) h1783 hq hq2 (by decide) (by decide) hd).elim
  · simp
  · simp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem odd_parts : ∀ t ∈ ({19,991,1783,7927,8191,16381,37657,131071,228223} : Finset ℕ).powerset,
    (∏ q ∈ t, q) ≤ 250100 → (∏ q ∈ t, q) ∈ ({1,19,991,1783,7927,8191,16381,18829,33877,37657,131071,150613,155629,228223} : Finset ℕ) := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem next_primes : ∀ v ∈ ({1,19,991,1783,7927,8191,16381,18829,33877,37657,131071,150613,155629,228223} : Finset ℕ), ∀ j ∈ Finset.range 18,
    let p := 2^j*v-1
    1899 ≤ p → p < 250100 → p ∈ ({7927,8191,16381,37657,131071,228223} : Finset ℕ) ∨ ∃ d ∈ ({2,3,5,7,11,13,17,19,23,71,83,167,181,317} : Finset ℕ), 1 < d ∧ d < p ∧ d ∣ p := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem closed_step {p : ℕ} (hp : p.Prime) (hlo : 1899 ≤ p) (hhi : p < 250100)
    (hodd : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ ({19,991,1783,7927,8191,16381,37657,131071,228223} : Finset ℕ) ∧ ¬ q^2 ∣ p+1) :
    p ∈ ({7927,8191,16381,37657,131071,228223} : Finset ℕ) := by
  obtain ⟨j,v,hv,hj⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero p)
  change p+1 = 2^j*v at hj
  have vdiv : v ∣ p+1 := by rw [hj]; exact dvd_mul_left .. 
  have sub : v.primeFactors ⊆ ({19,991,1783,7927,8191,16381,37657,131071,228223} : Finset ℕ) := by
    intro q hq
    obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp hq
    have q2 : q ≠ 2 := fun he => hv.not_two_dvd_nat (he ▸ qd)
    exact (hodd q qp q2 (qd.trans vdiv)).1
  have sq : Squarefree v := Nat.squarefree_iff_prime_squarefree.mpr (by
    intro q qp qsq
    have qd := (dvd_mul_right q q).trans qsq
    have q2 : q ≠ 2 := fun he => hv.not_two_dvd_nat (he ▸ qd)
    exact (hodd q qp q2 (qd.trans vdiv)).2 (by simpa [pow_two] using qsq.trans vdiv))
  have prod_eq := Nat.prod_primeFactors_of_squarefree sq
  have hvl : v ≤ 250100 := (Nat.le_of_dvd (Nat.succ_pos p) vdiv).trans hhi
  have vin := odd_parts _ (Finset.mem_powerset.mpr sub)
  rw [prod_eq] at vin
  have jlt : j < 18 := by
    by_contra! h
    have htwo := Nat.pow_le_pow_right (by decide : 0 < 2) h
    have hdiv : 2^j ∣ p+1 := by rw [hj]; exact dvd_mul_right .. 
    have hbound := Nat.le_of_dvd (Nat.succ_pos p) hdiv
    norm_num at htwo
    clear * - hbound htwo hhi
    omega
  have e : 2^j*v-1 = p := by clear * - hj; omega
  have hh := next_primes v (vin hvl) j (Finset.mem_range.mpr jlt)
  dsimp only at hh
  rw [e] at hh
  rcases hh hlo hhi with hout | ⟨d,_,h1,h2,hd⟩
  · exact hout
  · rcases (Nat.dvd_prime hp).mp hd with h | h
    · exact (Nat.ne_of_gt h1 h).elim
    · exact (Nat.ne_of_lt h2 h).elim
set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem descent {n z : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hbig : ∀ t ∈ S, 2622 ≤ t) (hmin : ∀ t ∈ S, z ≤ t) (hzb : z < 250100)
    (hs : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n) :
    ∀ p : ℕ, p.Prime → p ∣ n → 1899 ≤ p → p ≤ z → Odd (n.factorization p) →
      p ∈ ({7927,8191,16381,37657,131071,228223} : Finset ℕ) := by
  have nz := hn.2.ne'
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp hpn hlo hpz he
    have pm := Nat.mem_primeFactors.mpr ⟨hp,hpn,nz⟩
    have ls := local_sieve hn hS pm hlo hbig hs h5 h19 h223 h991 h1783
    have suc : p+1 ∣ p^n.factorization p+1 := by simpa using he.nat_add_dvd_pow_add_pow p 1
    have comp : p^n.factorization p+1 ∣ 2*n := by
      rw [← prod_eq_two_mul hn,Nat.add_comm (p^n.factorization p) 1]
      exact Finset.dvd_prod_of_mem _ pm
    apply closed_step hp hlo (hpz.trans_lt hzb)
    intro q hq h2 hd
    have cop : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr h2
    have hqn := cop.dvd_of_dvd_mul_left ((hd.trans suc).trans comp)
    have po := Nat.odd_iff.mp (hp.odd_of_ne_two (ne_of_gt (lt_of_lt_of_le (by decide : 2 < 1899) hlo)))
    have qo := Nat.odd_iff.mp (hq.odd_of_ne_two h2)
    have qle := Nat.le_of_dvd (Nat.succ_pos p) hd
    have qne : q ≠ p := by
      rintro rfl
      have h1 := (Nat.dvd_add_right (dvd_refl q)).mp hd
      exact (Nat.not_le_of_gt hq.one_lt) (Nat.le_of_dvd (by decide : 0 < 1) h1)
    have qlt : q < p := by clear * - qle po qo qne; omega
    have sq : ¬ q^2 ∣ n := fun h => (Nat.not_le_of_gt (qlt.trans_le hpz))
      (hmin q ((hS q).mpr ⟨hq,h2,h⟩))
    refine ⟨?_,fun hh => sq ((cop.pow_left 2).dvd_of_dvd_mul_left ((hh.trans suc).trans comp))⟩
    by_cases small : q < 1899
    · rcases (ls q hq h2 small (hd.trans suc)).1 with rfl | rfl | rfl <;> decide
    · have qe := hq.factorization_pos_of_dvd nz hqn
      rw [hq.pow_dvd_iff_le_factorization nz] at sq
      have one : n.factorization q = 1 := by clear * - qe sq; omega
      have mem := ih q qlt hq hqn (Nat.le_of_not_gt small) (qlt.le.trans hpz) (one ▸ odd_one)
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem mem))


set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem donor_options :
    ∀t∈({19,1783,7927}:Finset ℕ).powerset, 19∈t → (∏r∈t,r)≤622477 →
      (∏r∈t,r)∈({19,33877,150613}:Finset ℕ) := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem donor_composite : ∀v∈({19,33877,150613}:Finset ℕ), ∀k∈Finset.range 20,
    let p:=2^k*v-1
    1899≤p → p<622477 → ∃t∈({2,3,5,7,11,71,167,317}:Finset ℕ), 1<t ∧ t<p ∧ t∣p := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem donor_floor {p : ℕ} (pp : p.Prime) (pl : 1899≤p) (edge : 19∣p+1)
    (allowed : ∀r : ℕ,r.Prime → r≠2 → r<16381 → r∣p+1 →
      (r=19 ∨ r=1783 ∨ r=7927) ∧ ¬r^2∣p+1) : 622477≤p := by
  by_contra! short
  obtain ⟨k,v,vo,ke⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero p)
  change p+1=2^k*v at ke
  have vdiv : v∣p+1 := by rw [ke]; exact dvd_mul_left ..
  have two : 2∣p+1 := by
    have odd := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega)); omega
  have both : 2*19∣p+1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) two edge
  have rlow {r : ℕ} (rp : r.Prime) (r2 : r≠2) (rd : r∣p+1) : r<16381 := by
    by_cases ex : r=19
    · omega
    have cp : r.Coprime (2*19) :=
      ((Nat.coprime_primes rp Nat.prime_two).mpr r2).mul_right ((Nat.coprime_primes rp (by decide : Nat.Prime 19)).mpr ex)
    have dv := Nat.le_of_dvd (Nat.succ_pos p) (cp.mul_dvd_of_dvd_of_dvd rd both)
    clear * - dv short
    omega
  have valid (r : ℕ) (rp : r.Prime) (rd : r∣v) :=
    allowed r rp (fun e=>vo.not_two_dvd_nat (e ▸ rd))
      (rlow rp (fun e=>vo.not_two_dvd_nat (e ▸ rd)) (rd.trans vdiv)) (rd.trans vdiv)
  have sub : v.primeFactors ⊆ ({19,1783,7927}:Finset ℕ) := by
    intro r hr
    obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp hr
    simpa only [mem_insert,mem_singleton] using (valid r rp rd).1
  have square : Squarefree v := Nat.squarefree_iff_prime_squarefree.mpr (by
    intro r rp sq
    have rd := (dvd_mul_right r r).trans sq
    exact (valid r rp rd).2 (by simpa [pow_two] using sq.trans vdiv))
  have nineteen : 19∣v := by
    rw [ke] at edge
    rcases (show Nat.Prime 19 by decide).dvd_mul.mp edge with pow|vd
    · exact ((by decide : ¬19∣2) ((show Nat.Prime 19 by decide).dvd_of_dvd_pow pow)).elim
    · exact vd
  have opts := donor_options _ (mem_powerset.mpr sub)
    (Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 19),nineteen,(by obtain ⟨t,h⟩:=vo; omega)⟩)
  rw [Nat.prod_primeFactors_of_squarefree square] at opts
  have vk := opts ((Nat.le_of_dvd (Nat.succ_pos p) vdiv).trans short)
  have kl : k<20 := by
    by_contra! big
    have bound := Nat.pow_le_pow_right (by decide : 0<2) big
    have div : 2^k∣p+1 := by rw [ke]; exact dvd_mul_right ..
    have le := Nat.le_of_dvd (Nat.succ_pos p) div
    norm_num at bound
    clear * - le bound short
    omega
  have h := donor_composite _ vk _ (mem_range.mpr kl)
  dsimp only at h
  have eq : 2^k*v-1=p := by clear * - ke; omega
  rw [eq] at h
  obtain ⟨t,_,one,lt,div⟩ := h pl short
  rcases (Nat.dvd_prime pp).mp div with e|e
  · exact (Nat.ne_of_gt one e).elim
  · exact (Nat.ne_of_lt lt e).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem terminal8191 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (zm : 16381∈S) (lo : ∀p∈S,16381≤p) (odd : Odd (n.factorization 16381)) :
    n.factorization 8191=1 ∧ ∀p : ℕ,p.Prime → p∣n → n.factorization p=1 → ¬8191∣p+1 := by
  have zsq := ((hS 16381).mp zm).2.2
  have zp := ((hS 16381).mp zm).1
  have zd := (dvd_pow_self 16381 (by decide : 2≠0)).trans zsq
  have zin := Nat.mem_primeFactors.mpr ⟨zp,zd,hn.2.ne'⟩
  have base : 16381+1∣16381^n.factorization 16381+1 := by simpa using odd.nat_add_dvd_pow_add_pow 16381 1
  have edge := (show 8191∣16381+1 by decide).trans base
  have comp : 16381^n.factorization 16381+1∣2*n := by
    rw [←prod_eq_two_mul hn,Nat.add_comm (16381^n.factorization 16381) 1]
    exact Finset.dvd_prod_of_mem _ zin
  have qs : ¬8191^2∣n := fun h => (by decide : ¬16381≤8191) (lo _ ((hS 8191).mpr ⟨by norm_num,by decide,h⟩))
  have qp : Nat.Prime 8191 := by norm_num
  have qn := (show Nat.Coprime 8191 2 by decide).dvd_of_dvd_mul_left (edge.trans comp)
  have a := qp.factorization_pos_of_dvd hn.2.ne' qn
  have b := (qp.pow_dvd_iff_le_factorization hn.2.ne').not.mp qs
  refine ⟨by clear * - a b; omega,?_⟩
  intro p prime pd pe supply
  have zle := (zp.pow_dvd_iff_le_factorization hn.2.ne').mp zsq
  have diff : 16381≠p := fun eq => by rw [eq,pe] at zle; exact (by decide : ¬2≤1) zle
  exact collision hn zin (Nat.mem_primeFactors.mpr ⟨prime,pd,hn.2.ne'⟩) diff pe qp (by decide) qs supply edge

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem impossible {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (geom : ∀p∈S,S.card+3≤p)
    (adm : (∏p∈S,(((p:ℚ)+1)/((p:ℚ)-2-(S.card:ℚ))))≤2101/2097)
    (hm : 20≤padicValNat 2 n) (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n)
    (h19 : 19∣n) (h31 : 31∣n) (h223 : 223∣n) (h991 : 991∣n) (h1783 : 1783∣n)
    (small : ∀q : ℕ,q.Prime → q∣n → q<1899 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (zm : 16381∈S) (lo : ∀p∈S,16381≤p) (odd : Odd (n.factorization 16381))
    (hasSeed : ∃s∈S,s%3=2) : False := by
  obtain ⟨s,seed,res⟩ := hasSeed
  have h2 : 2∣n := dvd_of_one_le_padicValNat ((by decide : 1≤20).trans hm)
  have large (z : ℕ) (hz : z∈S) := And.intro ((hS z).mp hz).1 (lo z hz)
  have ad (z : ℕ) (hz : z∈S) : z.Prime ∧ 128≤z ∧ S.card+3≤z :=
    ⟨(large z hz).1,(by decide : 128≤16381).trans (lo z hz),geom z hz⟩
  have low (z : ℕ) (hz : z∈S) : 2100≤z := (by decide : 2100≤16381).trans (lo z hz)
  obtain ⟨K,K',P,pr,pK,kk,ratio,E,mem⟩ := setup7 hn hS h2
  have upper := ratio.trans (kk_bound subset_rfl low (adm_hY ad adm))
  have ns (q : ℕ) (lt : q<16381) : q∉S := fun h => (Nat.not_le_of_gt lt) (lo q h)
  have inside {q : ℕ} (qp : q.Prime) (d : q∣n) (lt : q<16381) (q2 : q≠2) : q∈P :=
    (mem q).mpr ⟨qp,q2,d,ns q lt⟩
  obtain ⟨s1,_,uniq,_,_,nosq,_,_⟩ := facts pr pK E
  have simple (p : ℕ) (hp : p∈P) : n.factorization p=1 := by
    obtain ⟨pp,p2,pd,notin⟩ := (mem p).mp hp
    have a := pp.factorization_pos_of_dvd hn.2.ne' pd
    have b : ¬p^2∣n := fun h => notin ((hS p).mpr ⟨pp,p2,h⟩)
    rw [pp.pow_dvd_iff_le_factorization hn.2.ne'] at b
    clear * - a b
    omega
  have ts := (terminal8191 hn hS zm lo odd).2
  have ends (p : ℕ) (hp : p∈P) := ts p (pr p hp).1 ((mem p).mp hp).2.2.1 (simple p hp)
  have fixed (q t : ℕ) (qp : q.Prime) (tp : t.Prime) (q2 : q≠2) (t2 : t≠2)
      (ql : q<16381) (tl : t<16381) (tn : t∣n) (edge : q∣t+1) :
      ∀p∈P,q∣p+1 → p=t := fun p hp h => uniq q qp q2 (ns q ql) p hp t (inside tp tn tl t2) h edge
  have t3 := fixed 3 5 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) h5 (by decide)
  have t5 := fixed 5 19 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) h19 (by decide)
  have small152 (p : ℕ) (hp : p∈P) (lt : p<152) : p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 := by
    have opts := small p (pr p hp).1 ((mem p).mp hp).2.2.1 (lt.trans (by decide))
    have ne := (pr p hp).2
    clear * - opts lt ne
    omega
  have no607 : 607∉P := fun h => by
    have opts := small 607 (pr 607 h).1 ((mem 607).mp h).2.2.1 (by decide)
    clear * - opts
    omega
  have m3 := inside (by norm_num : Nat.Prime 3) h3 (by decide) (by decide)
  have m5 := inside (by norm_num : Nat.Prime 5) h5 (by decide) (by decide)
  have m7 := inside (by norm_num : Nat.Prime 7) h7 (by decide) (by decide)
  have m19 := inside (by norm_num : Nat.Prime 19) h19 (by decide) (by decide)
  have m31 := inside (by norm_num : Nat.Prime 31) h31 (by decide) (by decide)
  have m223 := inside (by norm_num : Nat.Prime 223) h223 (by decide) (by decide)
  have m991 := inside (by norm_num : Nat.Prime 991) h991 (by decide) (by decide)
  have m1783 := inside (by norm_num : Nat.Prime 1783) h1783 (by decide) (by decide)
  have weights := mass large geom adm zm seed res
  by_cases inc : 7927∈P
  · have t7 := fixed 7 223 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) h223 (by decide)
    have t31 := fixed 31 991 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) h991 (by decide)
    have t223 := fixed 223 1783 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) h1783 (by decide)
    have t991 (p : ℕ) (hp : p∈P) (d : 991∣p+1) : p=7927 :=
      uniq 991 (by decide) (by decide) (ns _ (by decide)) p hp 7927 inc d (by decide)
    have down := descent (z:=16381) hn hS (fun x hx => (by decide : 2622≤16381).trans (lo x hx)) lo
      (by decide) small h5 h19 h223 h991 h1783
    have big (p : ℕ) (hp : p∈P) (d : 19∣p+1) : 622477≤p := by
      have pl : 1899≤p := by
        by_contra! lt
        have opts := small p (pr p hp).1 ((mem p).mp hp).2.2.1 lt
        rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at d
      apply donor_floor (pr p hp).1 pl d
      intro r rp r2 rl rd
      have rin := s1 r rp r2 (ns r rl) p hp rd
      refine ⟨?_,by simpa [pow_two] using nosq r rp r2 (ns r rl) p hp⟩
      have rn := ((mem r).mp rin).2.2.1
      by_cases tiny : r<1899
      · rcases small r rp rn tiny with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact (r2 rfl).elim
        · have eq := t3 p hp rd; rw [eq] at d; norm_num at d
        · have eq := t5 p hp rd; rw [eq] at d; norm_num at d
        · have eq := t7 p hp rd; rw [eq] at d; norm_num at d
        · exact Or.inl rfl
        · have eq := t31 p hp rd; rw [eq] at d; norm_num at d
        · have eq := t223 p hp rd; rw [eq] at d; norm_num at d
        · have eq := t991 p hp rd; rw [eq] at d; norm_num at d
        · exact Or.inr (Or.inl rfl)
      · have opts := down r rp rn (Nat.le_of_not_gt tiny) rl.le (simple r rin ▸ odd_one)
        simp only [mem_insert,mem_singleton] at opts
        rcases opts with rfl|rfl|rfl|rfl|rfl|rfl
        · exact Or.inr (Or.inr rfl)
        · exact (ends p hp rd).elim
        all_goals clear * - rl; omega
    exact bound_in pr ad pK upper kk low big ends weights E hm t3 t5 small152 m3 m5 m7 m19 m31 m223 m991 m1783 inc
      (ns 7927 (by decide)) (fun x hx => (by decide : 7927≤16381).trans (lo x hx)) no607
  · exact bound_out pr ad pK upper kk low ends weights E hm t3 t5 small152 m3 m5 m7 m19 m31 m223 m991 m1783 no607 inc

end OMA.Minimum16381

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem OMA.OddMinimumCompletion.case4 : OMA.OddMinimumCompletion.H4 := by
  refine ⟨0,?_⟩
  intro n test hn sq S reps geo adm h4 d3 d5 d7 d19 ext h16 mod64 d31 small d223 d991 d1783 ha thick card h128 card20 mem low odd
  obtain ⟨seed,sm,_,sr⟩ := (ext S subset_rfl (fun z hz => ⟨((reps z).mp hz).1,geo z hz⟩) adm).1
  exact (OMA.Minimum16381.impossible hn reps (fun z hz => (geo z hz).2) adm
    ((by decide : 20≤48).trans ha) d3 d5 d7 d19 d31 d223 d991 d1783 small mem low odd ⟨seed,sm,sr⟩).elim

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H4 :=
  OMA.OddMinimumCompletion.case4
