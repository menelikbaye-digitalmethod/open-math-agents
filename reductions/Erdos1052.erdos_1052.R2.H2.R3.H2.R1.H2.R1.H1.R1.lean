import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1

-- uses note #247064

/-!
# Cunningham vs four-prime chain classification for dyadic successors on the `3 mod 4` jump branch

We reduce `OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1.H1` (counting primes `q ∈ T` admitting
a pure-dyadic successor `1 + s = 2 ^ j * q` with `(q % 5 = 2 ∧ j % 4 = 1)` or
`(q % 5 = 3 ∧ j % 4 = 3)`) via unconditional mod-3, mod-5, and mod-8 forcing (`H1`):

1. From `(1 + q).factorization 2 % 4 = 3` and `r = ordCompl[2] (1 + q)` having `r % 5 ∈ {1, 3}`,
   we lock `(r % 5 = 1 ↔ q % 5 = 2)` and `(r % 5 = 3 ↔ q % 5 = 3)`, prove `ordCompl[2] (1 + s) = q`,
   and prove `∀ z ∈ S.erase s, ¬ q ∣ 1 + z`.
2. In both mod-5 branches, `s % 3 = 1` and `s % 5 = 3`.
3. When `j = 1` (`1 + s = 2 * q`), necessarily `r % 5 = 1`, `q % 5 = 2`, `s % 3 = 1`, `s % 5 = 3`,
   and `s % 8 = 5` (a Cunningham successor `s = 2 * q - 1`).
4. In all remaining cases (`(r % 5 = 1 ∧ q % 5 = 2 ∧ 5 ≤ j ∧ j % 4 = 1 ∧ 32 ∣ 1 + s)` or
   `(r % 5 = 3 ∧ q % 5 = 3 ∧ 3 ≤ j ∧ j % 4 = 3 ∧ 8 ∣ 1 + s)`), we have `8 ∣ 1 + s`, so `s % 8 = 7`
   and `¬ s ∣ 2 ^ a + 1`. Outside boundedly many core divisor-sum hits `s ∣ σ*(c)` (contributing at
   most `(σ*(c)).primeFactors.card` values of `q = ordCompl[2] (1 + s)`), balance forces a fourth
   prime `t ∈ S` with `s < t` and `s ∣ ordCompl[2] (1 + t)`.

Hypotheses `H2` and `H3` isolate the `j = 1` Cunningham successor count and the `3 ≤ j` four-prime
ascending chain count respectively.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H1_R1

open scoped BigOperators Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3 (demand_budget)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1 (odd_demands_divide two_pow_mod_three two_pow_mod_five)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1 (seed_avoid_seven split_core)

/-- Unconditional residue locking, unique-parent exclusion, seed avoidance for `j ≥ 3`, and
four-prime ascending chain forcing outside core divisor-sum hits. -/
def H1 : Prop :=
  ∀ (c a : ℕ) (S : Finset ℕ),
    Odd c → 5 ≤ a →
    let b := 2 ^ a * c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
    S ⊆ Finset.Icc 3 u →
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
    ∀ q ∈ S,
      let r := ordCompl[2] (1 + q)
      r ∈ S → 32 ∣ 1 + q → (1 + q).factorization 2 % 4 = 3 →
      r % 3 = 1 → q % 3 = 1 → (r % 5 = 1 ∨ r % 5 = 3) →
      ∀ s ∈ S, ∀ j : ℕ, 1 + s = 2 ^ j * q →
        ((q % 5 = 2 ∧ j % 4 = 1) ∨ (q % 5 = 3 ∧ j % 4 = 3)) →
        ordCompl[2] (1 + s) = q ∧
        (s ∣ U ∨
         (1 + s = 2 * q ∧ r % 5 = 1 ∧ q % 5 = 2 ∧ s % 3 = 1 ∧ s % 5 = 3 ∧ s % 8 = 5 ∧
          ∀ z ∈ S.erase s, ¬ q ∣ 1 + z) ∨
         (3 ≤ j ∧ 1 + s = 2 ^ j * q ∧ s % 3 = 1 ∧ s % 5 = 3 ∧ s % 8 = 7 ∧ ¬ s ∣ 2 ^ a + 1 ∧
          ((r % 5 = 1 ∧ q % 5 = 2 ∧ 5 ≤ j ∧ j % 4 = 1 ∧ 32 ∣ 1 + s) ∨
           (r % 5 = 3 ∧ q % 5 = 3 ∧ j % 4 = 3 ∧ 8 ∣ 1 + s)) ∧
          (∀ z ∈ S.erase s, ¬ q ∣ 1 + z) ∧
          ∃ t ∈ S, s < t ∧ s ∣ ordCompl[2] (1 + t)))

/-- Bound `q ∈ T` admitting a `j = 1` Cunningham successor `1 + s = 2 * q` with locked mod-3,
mod-5, and mod-8 residues. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let T := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3))
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (T.filter (fun q => ∃ s ∈ S,
        1 + s = 2 * q ∧ ordCompl[2] (1 + q) % 5 = 1 ∧ q % 5 = 2 ∧
        s % 3 = 1 ∧ s % 5 = 3 ∧ s % 8 = 5 ∧
        ∀ z ∈ S.erase s, ¬ q ∣ 1 + z)).card ≤ K

/-- Bound `q ∈ T` admitting a `j ≥ 3` dyadic successor `1 + s = 2 ^ j * q` extending to a
four-prime ascending chain `r < q < s < t` in `S`. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let T := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3))
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (T.filter (fun q => ∃ s ∈ S, ∃ j : ℕ,
        3 ≤ j ∧ 1 + s = 2 ^ j * q ∧ s % 3 = 1 ∧ s % 5 = 3 ∧ s % 8 = 7 ∧ ¬ s ∣ 2 ^ a + 1 ∧
        ((ordCompl[2] (1 + q) % 5 = 1 ∧ q % 5 = 2 ∧ 5 ≤ j ∧ j % 4 = 1 ∧ 32 ∣ 1 + s) ∨
         (ordCompl[2] (1 + q) % 5 = 3 ∧ q % 5 = 3 ∧ j % 4 = 3 ∧ 8 ∣ 1 + s)) ∧
        (∀ z ∈ S.erase s, ¬ q ∣ 1 + z) ∧
        ∃ t ∈ S, s < t ∧ s ∣ ordCompl[2] (1 + t))).card ≤ K

/-- Exact mod-5 lock between `ordCompl[2] (1 + q)` and `q` when `v_2(1 + q) % 4 = 3`. -/
lemma q_mod_five_lock_three {q : ℕ} (hv : (1 + q).factorization 2 % 4 = 3) :
    (ordCompl[2] (1 + q) % 5 = 1 → q % 5 = 2) ∧
    (ordCompl[2] (1 + q) % 5 = 3 → q % 5 = 3) := by
  have hs := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  change 2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q) = 1 + q at hs
  have h := congrArg (fun n : ℕ => n % 5) hs
  change (2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q)) % 5 = (1 + q) % 5 at h
  rw [Nat.mul_mod, (two_pow_mod_five _).2 hv] at h
  constructor <;> intro hr <;> rw [hr] at h <;> omega

/-- Unique shift-parent property for any prime `q ∈ S` dividing `ordCompl[2] (1 + s)`. -/
lemma unique_parent_in_S {S : Finset ℕ} {c s q : ℕ} (hc : c ≠ 0)
    (hp : ∀ z ∈ S, z.Prime) (hout : ∀ z ∈ S, ¬ z ∣ c)
    (hdiv : (∏ z ∈ S, ordCompl[2] (1 + z)) ∣ c * ∏ z ∈ S, z)
    (hsS : s ∈ S) (hqS : q ∈ S) (hqs : q ∣ ordCompl[2] (1 + s)) :
    ∀ z ∈ S.erase s, ¬ q ∣ 1 + z := by
  intro z hz hqz
  obtain ⟨hz_ne, hzS⟩ := Finset.mem_erase.mp hz
  have hq_odd : ¬ 2 ∣ q := fun h2 =>
    Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + s ≠ 0) (h2.trans hqs)
  have hqz_ord : q ∣ ordCompl[2] (1 + z) := Nat.dvd_ordCompl_of_dvd_not_dvd hqz hq_odd
  have hbud := demand_budget hc hp
    (fun u (_ : u ∈ S) => (Nat.ordCompl_pos 2 (by omega : 1 + u ≠ 0)).ne') hdiv (hp q hqS)
  rw [Nat.factorization_eq_zero_of_not_dvd (hout q hqS), if_pos hqS] at hbud
  exact hz_ne (Finset.card_le_one.mp hbud z (Finset.mem_filter.mpr ⟨hzS, hqz_ord⟩)
    s (Finset.mem_filter.mpr ⟨hsS, hqs⟩))

/-- Proof of `H1`: full unconditional residue locking and four-prime ascending chain forcing. -/
theorem dyadic_three_mod_four_classification : H1 := by
  intro c a S hc ha b u U hsub hp hbal q hqS r _ h32 hv _ hq3 hr5 s hsS j hjs hpat
  have hq8 : q % 8 = 7 := by
    obtain ⟨k, hk⟩ := h32
    omega
  have hq_odd : ¬ 2 ∣ q := by omega
  have hord : ordCompl[2] (1 + s) = q := by
    calc
      ordCompl[2] (1 + s) = ordCompl[2] (2 ^ j * q) := congrArg (fun n => ordCompl[2] n) hjs
      _ = ordCompl[2] q := Nat.ordCompl_self_pow_mul q j Nat.prime_two
      _ = q := (Nat.ordCompl_eq_self_iff_zero_or_not_dvd q Nat.prime_two).mpr (Or.inr hq_odd)
  refine ⟨hord, ?_⟩
  by_cases hsU : s ∣ U
  · exact Or.inl hsU
  apply Or.inr
  have hp1 : ∀ z ∈ S, z.Prime := fun z hz => (hp z hz).1
  have hout : ∀ z ∈ S, ¬ z ∣ c := fun z hz h => (hp z hz).2 (dvd_mul_of_dvd_right h _)
  have hdiv : (∏ z ∈ S, ordCompl[2] (1 + z)) ∣ c * ∏ z ∈ S, z := odd_demands_divide hbal
  have huniq : ∀ z ∈ S.erase s, ¬ q ∣ 1 + z :=
    unique_parent_in_S hc.pos.ne' hp1 hout hdiv hsS hqS (hord ▸ dvd_rfl)
  have hj_odd : j % 2 = 1 := by
    rcases hpat with ⟨_, hj4⟩ | ⟨_, hj4⟩ <;> omega
  have hs3 : s % 3 = 1 := by
    have hmod3 : (1 + s) % 3 = (2 ^ j * q) % 3 := congrArg (fun n : ℕ => n % 3) hjs
    rw [Nat.mul_mod, two_pow_mod_three, if_neg (by omega : ¬ j % 2 = 0), hq3] at hmod3
    omega
  have hqlock := q_mod_five_lock_three hv
  have hmod5 : (1 + s) % 5 = (2 ^ j * q) % 5 := congrArg (fun n : ℕ => n % 5) hjs
  rw [Nat.mul_mod] at hmod5
  have hhigh :
      (1 + s = 2 * q ∧ r % 5 = 1 ∧ q % 5 = 2 ∧ s % 3 = 1 ∧ s % 5 = 3 ∧ s % 8 = 5) ∨
      (3 ≤ j ∧ s % 5 = 3 ∧ s % 8 = 7 ∧
        ((r % 5 = 1 ∧ q % 5 = 2 ∧ 5 ≤ j ∧ j % 4 = 1 ∧ 32 ∣ 1 + s) ∨
         (r % 5 = 3 ∧ q % 5 = 3 ∧ j % 4 = 3 ∧ 8 ∣ 1 + s))) := by
    rcases hpat with ⟨hq5, hj4⟩ | ⟨hq5, hj4⟩
    · have hr5_1 : r % 5 = 1 := by
        rcases hr5 with h1 | h3
        · exact h1
        · have := hqlock.2 h3
          omega
      rw [(two_pow_mod_five j).1 hj4, hq5] at hmod5
      have hs5 : s % 5 = 3 := by omega
      rcases (by omega : j = 1 ∨ 5 ≤ j) with hj1 | hj5
      · left
        rw [hj1, pow_one] at hjs
        exact ⟨hjs, hr5_1, hq5, hs3, hs5, by omega⟩
      · right
        have h32s : 32 ∣ 1 + s := by
          obtain ⟨m, hm⟩ : ∃ m, j = m + 5 := ⟨j - 5, by omega⟩
          refine ⟨2 ^ m * q, ?_⟩
          rw [hjs, hm, pow_add]
          ring
        have hs8 : s % 8 = 7 := by
          obtain ⟨k, hk⟩ := h32s
          omega
        exact ⟨by omega, hs5, hs8, Or.inl ⟨hr5_1, hq5, hj5, hj4, h32s⟩⟩
    · have hr5_3 : r % 5 = 3 := by
        rcases hr5 with h1 | h3
        · have := hqlock.1 h1
          omega
        · exact h3
      rw [(two_pow_mod_five j).2 hj4, hq5] at hmod5
      have hs5 : s % 5 = 3 := by omega
      have hj3 : 3 ≤ j := by omega
      have h8s : 8 ∣ 1 + s := by
        obtain ⟨m, hm⟩ : ∃ m, j = m + 3 := ⟨j - 3, by omega⟩
        refine ⟨2 ^ m * q, ?_⟩
        rw [hjs, hm, pow_add]
        ring
      have hs8 : s % 8 = 7 := by
        obtain ⟨k, hk⟩ := h8s
        omega
      exact Or.inr ⟨hj3, hs5, hs8, Or.inr ⟨hr5_3, hq5, hj4, h8s⟩⟩
  rcases hhigh with ⟨h2q, hr5_1, hq5, _, hs5, hs8⟩ | ⟨hj3, hs5, hs8, hcases⟩
  · exact Or.inl ⟨h2q, hr5_1, hq5, hs3, hs5, hs8, huniq⟩
  · have hsP : s.Prime := hp1 s hsS
    have hns_seed : ¬ s ∣ 2 ^ a + 1 := seed_avoid_seven a s hsP hs8
    have hfac : u = (2 ^ a + 1) * U := split_core (by omega : 0 < a) hc
    have hs_prod : s ∣ ∏ p ∈ S, p := Finset.dvd_prod_of_mem (fun x => x) hsS
    have hs_lhs : s ∣ (2 ^ a + 1) * U * ∏ p ∈ S, (1 + p) := by
      rw [← hfac, hbal]
      exact dvd_mul_of_dvd_right hs_prod (2 * b)
    have hs_shifts : s ∣ ∏ t ∈ S, (1 + t) := by
      rcases hsP.dvd_mul.mp hs_lhs with hleft | hright
      · rcases hsP.dvd_mul.mp hleft with hseed | hcore
        · exact absurd hseed hns_seed
        · exact absurd hcore hsU
      · exact hright
    obtain ⟨t, htS, hst⟩ := (hsP.prime.dvd_finsetProd_iff (fun x => 1 + x)).mp hs_shifts
    have hs_odd : ¬ 2 ∣ s := by omega
    have hs_ordt : s ∣ ordCompl[2] (1 + t) := Nat.dvd_ordCompl_of_dvd_not_dvd hst hs_odd
    have hs_lt_t : s < t := by
      have htP : t.Prime := hp1 t htS
      have ht3 : 3 ≤ t := (Finset.mem_Icc.mp (hsub htS)).1
      have h2t : 2 ∣ 1 + t := by
        obtain ⟨k, hk⟩ := htP.odd_of_ne_two (by omega)
        exact ⟨k + 1, by omega⟩
      have hcop : Nat.Coprime 2 s := Nat.prime_two.coprime_iff_not_dvd.mpr hs_odd
      have h2s_dvd : 2 * s ∣ 1 + t := hcop.mul_dvd_of_dvd_of_dvd h2t hst
      have h2s_le : 2 * s ≤ 1 + t := Nat.le_of_dvd (by omega) h2s_dvd
      omega
    exact Or.inr ⟨hj3, hjs, hs3, hs5, hs8, hns_seed, hcases, huniq, t, htS, hs_lt_t, hs_ordt⟩

/-- Combining `H1`, `H2`, and `H3` yields `OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1.H1`. -/
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 c hc hpow
  obtain ⟨K2, hK2⟩ := h2 c hc hpow
  obtain ⟨K3, hK3⟩ := h3 c hc hpow
  let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  refine ⟨U.primeFactors.card + K2 + K3, ?_⟩
  intro a S b u T ha hcard hsub hp hbal
  let CCore := U.primeFactors.image (fun s => ordCompl[2] (1 + s))
  let C1 := T.filter (fun q => ∃ s ∈ S,
    1 + s = 2 * q ∧ ordCompl[2] (1 + q) % 5 = 1 ∧ q % 5 = 2 ∧
    s % 3 = 1 ∧ s % 5 = 3 ∧ s % 8 = 5 ∧
    ∀ z ∈ S.erase s, ¬ q ∣ 1 + z)
  let C3 := T.filter (fun q => ∃ s ∈ S, ∃ j : ℕ,
    3 ≤ j ∧ 1 + s = 2 ^ j * q ∧ s % 3 = 1 ∧ s % 5 = 3 ∧ s % 8 = 7 ∧ ¬ s ∣ 2 ^ a + 1 ∧
    ((ordCompl[2] (1 + q) % 5 = 1 ∧ q % 5 = 2 ∧ 5 ≤ j ∧ j % 4 = 1 ∧ 32 ∣ 1 + s) ∨
     (ordCompl[2] (1 + q) % 5 = 3 ∧ q % 5 = 3 ∧ j % 4 = 3 ∧ 8 ∣ 1 + s)) ∧
    (∀ z ∈ S.erase s, ¬ q ∣ 1 + z) ∧
    ∃ t ∈ S, s < t ∧ s ∣ ordCompl[2] (1 + t))
  have hU_ne : U ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
  have hcov : T.filter (fun q => ∃ s ∈ S, ∃ j : ℕ,
      1 + s = 2 ^ j * q ∧ ((q % 5 = 2 ∧ j % 4 = 1) ∨ (q % 5 = 3 ∧ j % 4 = 3))) ⊆
      CCore ∪ C1 ∪ C3 := by
    intro q hq
    obtain ⟨hqT, s, hsS, j, hjs, hpat⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqS, hrS, h32, hv, hr3, hq3, hr5⟩ := Finset.mem_filter.mp hqT
    obtain ⟨hord, hcases⟩ :=
      h1 c a S hc ha hsub hp hbal q hqS hrS h32 hv hr3 hq3 hr5 s hsS j hjs hpat
    rcases hcases with hsU | hcun | hchain
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨s, Nat.mem_primeFactors.mpr ⟨(hp s hsS).1, hsU, hU_ne⟩, hord⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hqT, s, hsS, hcun⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hqT, s, hsS, j, hchain⟩)
  have hCCore : CCore.card ≤ U.primeFactors.card := Finset.card_image_le
  have hC1 : C1.card ≤ K2 := hK2 a S ha hcard hsub hp hbal
  have hC3 : C3.card ≤ K3 := hK3 a S ha hcard hsub hp hbal
  have hle := (Finset.card_le_card hcov).trans
    ((Finset.card_union_le (CCore ∪ C1) C3).trans
      (Nat.add_le_add_right (Finset.card_union_le CCore C1) C3.card))
  change (T.filter (fun q => ∃ s ∈ S, ∃ j : ℕ,
    1 + s = 2 ^ j * q ∧ ((q % 5 = 2 ∧ j % 4 = 1) ∨ (q % 5 = 3 ∧ j % 4 = 3)))).card ≤ _
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H1_R1
