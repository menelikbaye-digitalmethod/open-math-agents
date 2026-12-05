import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1

/-!
# Cunningham vs four-prime chain classification for dyadic successors on the `1 mod 4` jump branch

We reduce `OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1.H2` (counting primes `q ∈ E` that
appear as `q = ordCompl[2] (1 + s)` for some `s ∈ S`) via unconditional mod-3, mod-5, and mod-8
residue forcing (`H1`):

1. From `(1 + q).factorization 2 % 4 = 1` and `r = ordCompl[2] (1 + q)` having `r % 5 ∈ {1, 2}`,
   we lock `(r % 5 = 1 ∧ q % 5 = 1) ∨ (r % 5 = 2 ∧ q % 5 = 3)`.
2. Writing `1 + s = 2 ^ j * q` (`j = (1 + s).factorization 2`), `32 ∣ 1 + q` forces `31 ≤ q`,
   `q % 8 = 7`, `1 ≤ j`, `61 ≤ s`, `j % 2 = 1`, and `s % 3 = 1`.
3. When `j = 1` (`1 + s = 2 * q`), `q % 5 = 3` is impossible (as `(2 * 3) % 5 = 1` would force
   `5 ∣ s`), locking `r % 5 = 1`, `q % 5 = 1`, `s % 3 = 1`, `s % 5 = 1`, and `s % 8 = 5`.
4. When `3 ≤ j`, `8 ∣ 2 ^ j` forces `8 ∣ 1 + s`, so `s % 8 = 7`. Quadratic reciprocity then gives
   `¬ s ∣ 2 ^ a + 1`. Outside boundedly many core divisor-sum hits `s ∣ σ*(c)` (which contribute
   at most `(σ*(c)).primeFactors.card` values of `q = ordCompl[2] (1 + s)`), balance forces a
   fourth prime `t ∈ S` with `s < t` and `s ∣ ordCompl[2] (1 + t)`, yielding a four-prime
   ascending chain `r < q < s < t` in `S`.

Hypotheses `H2` and `H3` isolate the `j = 1` Cunningham successor count and the `3 ≤ j`
four-prime ascending chain count respectively.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1_H2_R1

open scoped BigOperators Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1 (two_pow_mod_three two_pow_mod_five)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1 (sigma_power_two_times)

/-- Unconditional residue locking, seed avoidance for `j ≥ 3`, and four-prime chain forcing
outside core divisor-sum hits. -/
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
      r ∈ S → 32 ∣ 1 + q → (1 + q).factorization 2 % 4 = 1 →
      r % 3 = 1 → q % 3 = 1 → (r % 5 = 1 ∨ r % 5 = 2) →
      ∀ s ∈ S, ordCompl[2] (1 + s) = q →
        s ∣ U ∨
        (1 + s = 2 * q ∧ r % 5 = 1 ∧ q % 5 = 1 ∧ s % 3 = 1 ∧ s % 5 = 1 ∧ s % 8 = 5) ∨
        (∃ j : ℕ, 3 ≤ j ∧ j % 2 = 1 ∧ 1 + s = 2 ^ j * q ∧
          s % 3 = 1 ∧ s % 8 = 7 ∧ ¬ s ∣ 2 ^ a + 1 ∧
          ((r % 5 = 1 ∧ q % 5 = 1 ∧ ((j % 4 = 1 ∧ s % 5 = 1) ∨ (j % 4 = 3 ∧ s % 5 = 2))) ∨
           (r % 5 = 2 ∧ q % 5 = 3 ∧ j % 4 = 3 ∧ s % 5 = 3)) ∧
          ∃ t ∈ S, s < t ∧ s ∣ ordCompl[2] (1 + t))

/-- Bound `q ∈ E` admitting a `j = 1` Cunningham successor `1 + s = 2 * q` with locked mod-3,
mod-5, and mod-8 residues. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let E := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 1 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 2))
      (E.filter (fun q => ∃ s ∈ S,
        1 + s = 2 * q ∧ ordCompl[2] (1 + q) % 5 = 1 ∧ q % 5 = 1 ∧
        s % 3 = 1 ∧ s % 5 = 1 ∧ s % 8 = 5)).card ≤ K

/-- Bound `q ∈ E` admitting a high-dyadic (`3 ≤ j`) successor `1 + s = 2 ^ j * q` extending to a
four-prime ascending chain `r < q < s < t` in `S`. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let E := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 1 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 2))
      (E.filter (fun q => ∃ s ∈ S, ∃ j : ℕ,
        3 ≤ j ∧ j % 2 = 1 ∧ 1 + s = 2 ^ j * q ∧
        s % 3 = 1 ∧ s % 8 = 7 ∧ ¬ s ∣ 2 ^ a + 1 ∧
        ((ordCompl[2] (1 + q) % 5 = 1 ∧ q % 5 = 1 ∧
            ((j % 4 = 1 ∧ s % 5 = 1) ∨ (j % 4 = 3 ∧ s % 5 = 2))) ∨
         (ordCompl[2] (1 + q) % 5 = 2 ∧ q % 5 = 3 ∧ j % 4 = 3 ∧ s % 5 = 3)) ∧
        ∃ t ∈ S, s < t ∧ s ∣ ordCompl[2] (1 + t))).card ≤ K

/-- A prime congruent to `7` modulo `8` cannot divide `2 ^ a + 1`. -/
lemma seed_avoid_seven (a s : ℕ) (hs : s.Prime) (h8 : s % 8 = 7) :
    ¬ s ∣ 2 ^ a + 1 := by
  intro hd
  have : Fact s.Prime := ⟨hs⟩
  have hsq := (ZMod.exists_sq_eq_two_iff (p := s) (by omega)).2 (Or.inr h8)
  have hz : (2 : ZMod s) ^ a + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ s).2 hd
  have he : (2 : ZMod s) ^ a = -1 := eq_neg_of_add_eq_zero_left hz
  have h4 := (ZMod.exists_sq_eq_neg_one_iff (p := s)).1 (he ▸ hsq.pow a)
  omega

/-- Residue of `q` modulo `5` when `v_2(1 + q) % 4 = 1`. -/
lemma q_mod_five_lock {q : ℕ} (hv : (1 + q).factorization 2 % 4 = 1) :
    (ordCompl[2] (1 + q) % 5 = 1 → q % 5 = 1) ∧
    (ordCompl[2] (1 + q) % 5 = 2 → q % 5 = 3) := by
  have hs := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  change 2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q) = 1 + q at hs
  have h := congrArg (fun n : ℕ => n % 5) hs
  change (2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q)) % 5 = (1 + q) % 5 at h
  rw [Nat.mul_mod, (two_pow_mod_five _).1 hv] at h
  constructor <;> intro hr <;> rw [hr] at h <;> omega

/-- Arithmetic dichotomy on `j = (1 + s).factorization 2` for `ordCompl[2] (1 + s) = q`. -/
lemma dyadic_successor_dichotomy {q s : ℕ} (hs : s.Prime)
    (h32 : 32 ∣ 1 + q) (hv : (1 + q).factorization 2 % 4 = 1)
    (hq3 : q % 3 = 1)
    (hr5 : ordCompl[2] (1 + q) % 5 = 1 ∨ ordCompl[2] (1 + q) % 5 = 2)
    (hord : ordCompl[2] (1 + s) = q) :
    let r := ordCompl[2] (1 + q)
    (1 + s = 2 * q ∧ r % 5 = 1 ∧ q % 5 = 1 ∧ s % 3 = 1 ∧ s % 5 = 1 ∧ s % 8 = 5) ∨
    (∃ j : ℕ, 3 ≤ j ∧ j % 2 = 1 ∧ 1 + s = 2 ^ j * q ∧
      s % 3 = 1 ∧ s % 8 = 7 ∧
      ((r % 5 = 1 ∧ q % 5 = 1 ∧ ((j % 4 = 1 ∧ s % 5 = 1) ∨ (j % 4 = 3 ∧ s % 5 = 2))) ∨
       (r % 5 = 2 ∧ q % 5 = 3 ∧ j % 4 = 3 ∧ s % 5 = 3))) := by
  let j := (1 + s).factorization 2
  have hjs : 1 + s = 2 ^ j * q := by
    have h1 := Nat.ordProj_mul_ordCompl_eq_self (1 + s) 2
    change 2 ^ j * ordCompl[2] (1 + s) = 1 + s at h1
    rw [hord] at h1
    exact h1.symm
  have hq31 : 31 ≤ q := by
    have := Nat.le_of_dvd (by omega : 0 < 1 + q) h32
    omega
  have hq8 : q % 8 = 7 := by
    obtain ⟨k, hk⟩ := h32
    omega
  have hj_pos : 0 < j := by
    by_contra hj0
    have hjz : j = 0 := by omega
    rw [hjz, pow_zero, one_mul] at hjs
    have hs2 : 2 ∣ s := by omega
    have hseq2 := (hs.dvd_iff_eq (by decide : 2 ≠ 1)).mp hs2
    omega
  have h2j_ge : 2 ≤ 2 ^ j := Nat.le_pow hj_pos
  have hs61 : 61 ≤ s := by
    have : 2 * q ≤ 2 ^ j * q := Nat.mul_le_mul_right q h2j_ge
    omega
  have hs3_ne0 : s % 3 ≠ 0 := fun h => by
    have eq := (hs.dvd_iff_eq (by decide : 3 ≠ 1)).mp (Nat.dvd_iff_mod_eq_zero.mpr h)
    omega
  have hs5_ne0 : s % 5 ≠ 0 := fun h => by
    have eq := (hs.dvd_iff_eq (by decide : 5 ≠ 1)).mp (Nat.dvd_iff_mod_eq_zero.mpr h)
    omega
  have hj_odd : j % 2 = 1 := by
    have hmod3 : (1 + s) % 3 = (2 ^ j * q) % 3 := congrArg (fun n : ℕ => n % 3) hjs
    rw [Nat.mul_mod, two_pow_mod_three, hq3] at hmod3
    by_contra hje
    have hj0 : j % 2 = 0 := by omega
    rw [if_pos hj0] at hmod3
    omega
  have hs3 : s % 3 = 1 := by
    have hmod3 : (1 + s) % 3 = (2 ^ j * q) % 3 := congrArg (fun n : ℕ => n % 3) hjs
    rw [Nat.mul_mod, two_pow_mod_three, if_neg (by omega : ¬ j % 2 = 0), hq3] at hmod3
    omega
  have hqlock := q_mod_five_lock hv
  have hmod5 : (1 + s) % 5 = (2 ^ j * q) % 5 := congrArg (fun n : ℕ => n % 5) hjs
  rw [Nat.mul_mod] at hmod5
  rcases (by omega : j = 1 ∨ 3 ≤ j) with hj1 | hj3
  · left
    rw [hj1, pow_one] at hjs hmod5
    have hs8 : s % 8 = 5 := by omega
    rcases hr5 with hr5_1 | hr5_2
    · have hq5 := hqlock.1 hr5_1
      rw [hq5] at hmod5
      exact ⟨hjs, hr5_1, hq5, hs3, by omega, hs8⟩
    · exfalso
      have hq5 := hqlock.2 hr5_2
      rw [hq5] at hmod5
      omega
  · right
    have h8dvd : 8 ∣ 1 + s := by
      obtain ⟨m, hm⟩ : ∃ m, j = m + 3 := ⟨j - 3, by omega⟩
      refine ⟨2 ^ m * q, ?_⟩
      rw [hjs, hm, pow_add]
      ring
    have hs8 : s % 8 = 7 := by
      obtain ⟨k, hk⟩ := h8dvd
      omega
    refine ⟨j, hj3, hj_odd, hjs, hs3, hs8, ?_⟩
    rcases (by omega : j % 4 = 1 ∨ j % 4 = 3) with hj4_1 | hj4_3
    · rw [(two_pow_mod_five j).1 hj4_1] at hmod5
      rcases hr5 with hr5_1 | hr5_2
      · have hq5 := hqlock.1 hr5_1
        rw [hq5] at hmod5
        exact Or.inl ⟨hr5_1, hq5, Or.inl ⟨hj4_1, by omega⟩⟩
      · exfalso
        have hq5 := hqlock.2 hr5_2
        rw [hq5] at hmod5
        omega
    · rw [(two_pow_mod_five j).2 hj4_3] at hmod5
      rcases hr5 with hr5_1 | hr5_2
      · have hq5 := hqlock.1 hr5_1
        rw [hq5] at hmod5
        exact Or.inl ⟨hr5_1, hq5, Or.inr ⟨hj4_3, by omega⟩⟩
      · have hq5 := hqlock.2 hr5_2
        rw [hq5] at hmod5
        exact Or.inr ⟨hr5_2, hq5, hj4_3, by omega⟩

/-- Proof of `H1`: full unconditional classification and four-prime chain forcing. -/
theorem dyadic_chain_classification : H1 := by
  intro c a S hc ha b u U hsub hp hbal q hqS r _ h32 hv _ hq3 hr5 s hsS hord
  by_cases hsU : s ∣ U
  · exact Or.inl hsU
  apply Or.inr
  have hsP : s.Prime := (hp s hsS).1
  rcases dyadic_successor_dichotomy hsP h32 hv hq3 hr5 hord with h1 | h3
  · exact Or.inl h1
  · obtain ⟨j, hj3, hj_odd, hjs, hs3, hs8, hres⟩ := h3
    have hns_seed : ¬ s ∣ 2 ^ a + 1 := seed_avoid_seven a s hsP hs8
    have hfac : u = (2 ^ a + 1) * U := sigma_power_two_times (by omega : 0 < a) hc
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
      have htP : t.Prime := (hp t htS).1
      have ht3 : 3 ≤ t := (Finset.mem_Icc.mp (hsub htS)).1
      have h2t : 2 ∣ 1 + t := by
        obtain ⟨k, hk⟩ := htP.odd_of_ne_two (by omega)
        exact ⟨k + 1, by omega⟩
      have hcop : Nat.Coprime 2 s :=
        Nat.prime_two.coprime_iff_not_dvd.mpr hs_odd
      have h2s_dvd : 2 * s ∣ 1 + t := hcop.mul_dvd_of_dvd_of_dvd h2t hst
      have h2s_le : 2 * s ≤ 1 + t := Nat.le_of_dvd (by omega) h2s_dvd
      omega
    exact Or.inr ⟨j, hj3, hj_odd, hjs, hs3, hs8, hns_seed, hres, t, htS, hs_lt_t, hs_ordt⟩

/-- Combining `H1`, `H2`, and `H3` yields `OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1.H2`. -/
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 c hc hpow
  obtain ⟨K2, hK2⟩ := h2 c hc hpow
  obtain ⟨K3, hK3⟩ := h3 c hc hpow
  let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  refine ⟨U.primeFactors.card + K2 + K3, ?_⟩
  intro a S b u ha hcard hsub hp hbal
  let E := S.filter (fun q =>
    let r := ordCompl[2] (1 + q)
    r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 1 ∧
    r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 2))
  let CCore := U.primeFactors.image (fun s => ordCompl[2] (1 + s))
  let C1 := E.filter (fun q => ∃ s ∈ S,
    1 + s = 2 * q ∧ ordCompl[2] (1 + q) % 5 = 1 ∧ q % 5 = 1 ∧
    s % 3 = 1 ∧ s % 5 = 1 ∧ s % 8 = 5)
  let C3 := E.filter (fun q => ∃ s ∈ S, ∃ j : ℕ,
    3 ≤ j ∧ j % 2 = 1 ∧ 1 + s = 2 ^ j * q ∧
    s % 3 = 1 ∧ s % 8 = 7 ∧ ¬ s ∣ 2 ^ a + 1 ∧
    ((ordCompl[2] (1 + q) % 5 = 1 ∧ q % 5 = 1 ∧
        ((j % 4 = 1 ∧ s % 5 = 1) ∨ (j % 4 = 3 ∧ s % 5 = 2))) ∨
     (ordCompl[2] (1 + q) % 5 = 2 ∧ q % 5 = 3 ∧ j % 4 = 3 ∧ s % 5 = 3)) ∧
    ∃ t ∈ S, s < t ∧ s ∣ ordCompl[2] (1 + t))
  have hU_ne : U ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
  have hcov : E.filter (fun q => ∃ s ∈ S, ordCompl[2] (1 + s) = q) ⊆ CCore ∪ C1 ∪ C3 := by
    intro q hq
    obtain ⟨hqE, s, hsS, hord⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqS, hrS, h32, hv, hr3, hq3, hr5⟩ := Finset.mem_filter.mp hqE
    rcases h1 c a S hc ha hsub hp hbal q hqS hrS h32 hv hr3 hq3 hr5 s hsS hord with
        hsU | hcun | hchain
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨s, Nat.mem_primeFactors.mpr ⟨(hp s hsS).1, hsU, hU_ne⟩, hord⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hqE, s, hsS, hcun⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hqE, s, hsS, hchain⟩)
  have hCCore : CCore.card ≤ U.primeFactors.card := Finset.card_image_le
  have hC1 : C1.card ≤ K2 := hK2 a S ha hcard hsub hp hbal
  have hC3 : C3.card ≤ K3 := hK3 a S ha hcard hsub hp hbal
  have hle := (Finset.card_le_card hcov).trans
    ((Finset.card_union_le (CCore ∪ C1) C3).trans
      (Nat.add_le_add_right (Finset.card_union_le CCore C1) C3.card))
  change (E.filter (fun q => ∃ s ∈ S, ordCompl[2] (1 + s) = q)).card ≤ _
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1_H2_R1
