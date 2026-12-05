import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1

/-!
# Bounded-multiplier fiber elimination and core-divisor vs simple-merge dichotomy

We reduce `OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1.H3` (counting primes `q ∈ E` that
satisfy `q ∣ ordCompl[2] (1 + s)` and `q < ordCompl[2] (1 + s)` for some `s ∈ S`) by proving
unconditionally (`H1`):

1. **Bounded-multiplier fiber bound**: for any fixed multiplier `m` with `0 < m` and
   `ordCompl[2] m ≠ 1`, at most `c` primes `q ∈ S` satisfy `m * q - 1 ∈ S`. Consequently, for
   any cutoff `L`, all mixed multipliers `m ≤ L` together account for at most `(L + 1) * c`
   primes `q ∈ S`.
2. **Cofactor coprimality, parent uniqueness, and structural dichotomy**: writing
   `ordCompl[2] (1 + s) = q * k` (`1 < k`, `Odd k`) and `1 + s = 2 ^ j * k * q`, we prove
   `Nat.Coprime q k`, `∀ z ∈ S.erase s, ¬ q ∣ 1 + z`, and show that above any multiplier cutoff
   `L` either:
   - `k ∣ c` (`H2`: `1 + s = 2 ^ j * k * q` for one of the finitely many nontrivial odd divisors
     `k ∣ c`, with `L < 2 ^ j * k`), or
   - `k` shares a prime factor `w ∈ S` (`H3`: a clean branching merge `q * w ∣ ordCompl[2] (1 + s)`
     with `w ≠ q`, `L < 2 ^ j * k`, and `s` the unique shift-parent in `S` of both `q` and `w`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1_H3_R1

open scoped BigOperators Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3 (demand_budget)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1 (odd_demands_divide)

/-- Unconditional initial-range fiber bound and above-cutoff dichotomy into core-divisor cofactors
versus clean simple merges in `S`. -/
def H1 : Prop :=
  ∀ (c a L : ℕ) (S : Finset ℕ),
    Odd c → 5 ≤ a →
    let b := 2 ^ a * c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
    (((Finset.range (L + 1)).biUnion (fun m =>
        S.filter (fun q => 0 < m ∧ ordCompl[2] m ≠ 1 ∧ m * q - 1 ∈ S))).card ≤ (L + 1) * c) ∧
    (∀ q ∈ S, ∀ s ∈ S, q ∣ ordCompl[2] (1 + s) → q < ordCompl[2] (1 + s) →
      (∃ m ≤ L, 0 < m ∧ ordCompl[2] m ≠ 1 ∧ m * q - 1 = s) ∨
      (∃ j k : ℕ, 1 < k ∧ k ∣ c ∧ Nat.Coprime q k ∧ L < 2 ^ j * k ∧
        1 + s = 2 ^ j * k * q ∧ ∀ z ∈ S.erase s, ¬ q ∣ 1 + z) ∨
      (∃ m w : ℕ, L < m ∧ ordCompl[2] m ≠ 1 ∧ 1 + s = m * q ∧
        w ∈ S ∧ w ≠ q ∧ q * w ∣ ordCompl[2] (1 + s) ∧
        ∀ z ∈ S.erase s, ¬ q ∣ 1 + z ∧ ¬ w ∣ 1 + z))

/-- Bound `q ∈ E` jumping to `1 + s = 2 ^ j * k * q` with a pure-core odd cofactor `k ∣ c` (`1 < k`)
above some cutoff `L < 2 ^ j * k` depending only on `c`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let E := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 1 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 2))
      (E.filter (fun q => ∃ s ∈ S, ∃ j k : ℕ,
        1 < k ∧ k ∣ c ∧ Nat.Coprime q k ∧ L < 2 ^ j * k ∧
        1 + s = 2 ^ j * k * q ∧ ∀ z ∈ S.erase s, ¬ q ∣ 1 + z)).card ≤ K

/-- Bound `q ∈ E` merging at `s ∈ S` with a distinct simple prime `w ∈ S`
(`q * w ∣ ordCompl[2] (1 + s)`) via a multiplier `L < m` above some cutoff depending on `c`. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let E := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 1 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 2))
      (E.filter (fun q => ∃ s ∈ S, ∃ m w : ℕ,
        L < m ∧ ordCompl[2] m ≠ 1 ∧ 1 + s = m * q ∧
        w ∈ S ∧ w ≠ q ∧ q * w ∣ ordCompl[2] (1 + s) ∧
        ∀ z ∈ S.erase s, ¬ q ∣ 1 + z ∧ ¬ w ∣ 1 + z)).card ≤ K

/-- A product of distinct primes in a finite set is squarefree. -/
lemma squarefree_prod_primes {S : Finset ℕ} (hS : ∀ s ∈ S, s.Prime) :
    Squarefree (∏ s ∈ S, s) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    rw [Finset.prod_insert hxs]
    have hx : x.Prime := hS x (Finset.mem_insert_self x s)
    have hs : ∀ t ∈ s, t.Prime := fun t ht => hS t (Finset.mem_insert_of_mem ht)
    have hcop : Nat.Coprime x (∏ t ∈ s, t) :=
      Nat.coprime_prod_right_iff.mpr fun t ht =>
        hx.coprime_iff_not_dvd.mpr fun hd =>
          hxs (((hs t ht).dvd_iff_eq hx.ne_one).mp hd ▸ ht)
    exact (Nat.squarefree_mul hcop).mpr ⟨hx.squarefree, ih hs⟩

/-- Each fixed multiplier `m` with a nontrivial odd part accounts for at most `c` primes in `S`. -/
lemma mixed_fiber_bound {S : Finset ℕ} {c : ℕ} (m : ℕ) (hc : c ≠ 0)
    (hp : ∀ s ∈ S, s.Prime)
    (hdiv : (∏ s ∈ S, ordCompl[2] (1 + s)) ∣ c * ∏ s ∈ S, s) :
    (S.filter (fun q => 0 < m ∧ ordCompl[2] m ≠ 1 ∧ m * q - 1 ∈ S)).card ≤ c := by
  by_cases hm : 0 < m
  · by_cases hmix : ordCompl[2] m ≠ 1
    · let p := (ordCompl[2] m).minFac
      have hpprime : p.Prime := Nat.minFac_prime hmix
      have hpodd : ¬ 2 ∣ p := fun hd =>
        Nat.not_dvd_ordCompl Nat.prime_two hm.ne' (hd.trans (Nat.minFac_dvd _))
      have hpm : p ∣ m := (Nat.minFac_dvd _).trans (Nat.ordCompl_dvd m 2)
      let F := S.filter (fun q => 0 < m ∧ ordCompl[2] m ≠ 1 ∧ m * q - 1 ∈ S)
      let D := S.filter (fun s => p ∣ ordCompl[2] (1 + s))
      have hmap : Set.MapsTo (fun q => m * q - 1) (F : Set ℕ) (D : Set ℕ) := by
        intro q hq
        obtain ⟨hqS, _, _, hsq⟩ := Finset.mem_filter.mp hq
        have hpos := Nat.mul_pos hm (hp q hqS).pos
        have he : 1 + (m * q - 1) = m * q := by omega
        exact Finset.mem_filter.mpr ⟨hsq, Nat.dvd_ordCompl_of_dvd_not_dvd
          (he ▸ dvd_mul_of_dvd_left hpm q) hpodd⟩
      have hinj : Set.InjOn (fun q => m * q - 1) (F : Set ℕ) := by
        intro x hx y hy he
        have hxpos := Nat.mul_pos hm (hp x (Finset.mem_filter.mp hx).1).pos
        have hypos := Nat.mul_pos hm (hp y (Finset.mem_filter.mp hy).1).pos
        exact Nat.eq_of_mul_eq_mul_left hm (by dsimp at he; omega)
      have hcard : F.card ≤ D.card := Finset.card_le_card_of_injOn _ hmap hinj
      have hcap := demand_budget hc hp
        (fun s (_ : s ∈ S) => (Nat.ordCompl_pos 2 (by omega : 1 + s ≠ 0)).ne') hdiv hpprime
      change D.card ≤ _ at hcap
      have hlt := Nat.factorization_lt p hc
      change F.card ≤ c
      split_ifs at hcap <;> omega
    · simp [hmix]
  · simp [hm]

/-- Any prime in `S` dividing `ordCompl[2] (1 + s)` for `s ∈ S` divides `1 + z` for no other
`z ∈ S.erase s`. -/
lemma unique_parent_of_mem_S {S : Finset ℕ} {c s x : ℕ} (hc : c ≠ 0)
    (hp : ∀ z ∈ S, z.Prime) (hout : ∀ z ∈ S, ¬ z ∣ c)
    (hdiv : (∏ z ∈ S, ordCompl[2] (1 + z)) ∣ c * ∏ z ∈ S, z)
    (hsS : s ∈ S) (hxS : x ∈ S) (hxs : x ∣ ordCompl[2] (1 + s)) :
    ∀ z ∈ S.erase s, ¬ x ∣ 1 + z := by
  intro z hz hxz
  obtain ⟨hz_ne, hzS⟩ := Finset.mem_erase.mp hz
  have hx_odd : ¬ 2 ∣ x := fun h2 =>
    Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + s ≠ 0) (h2.trans hxs)
  have hxz_ord : x ∣ ordCompl[2] (1 + z) := Nat.dvd_ordCompl_of_dvd_not_dvd hxz hx_odd
  have hbud := demand_budget hc hp
    (fun u (_ : u ∈ S) => (Nat.ordCompl_pos 2 (by omega : 1 + u ≠ 0)).ne') hdiv (hp x hxS)
  rw [Nat.factorization_eq_zero_of_not_dvd (hout x hxS), if_pos hxS] at hbud
  exact hz_ne (Finset.card_le_one.mp hbud z (Finset.mem_filter.mpr ⟨hzS, hxz_ord⟩)
    s (Finset.mem_filter.mpr ⟨hsS, hxs⟩))

/-- Proof of `H1`: unconditional fiber bound plus cofactor dichotomy above any cutoff `L`. -/
theorem mixed_cofactor_reduction : H1 := by
  intro c a L S hc _ b u hp hbal
  have hc0 : c ≠ 0 := hc.pos.ne'
  have hp1 : ∀ z ∈ S, z.Prime := fun z hz => (hp z hz).1
  have hout : ∀ z ∈ S, ¬ z ∣ c := fun z hz h => (hp z hz).2 (dvd_mul_of_dvd_right h _)
  have hdiv : (∏ z ∈ S, ordCompl[2] (1 + z)) ∣ c * ∏ z ∈ S, z := odd_demands_divide hbal
  refine ⟨?_, ?_⟩
  · calc
      ((Finset.range (L + 1)).biUnion (fun m =>
          S.filter (fun q => 0 < m ∧ ordCompl[2] m ≠ 1 ∧ m * q - 1 ∈ S))).card
        ≤ ∑ m ∈ Finset.range (L + 1),
            (S.filter (fun q => 0 < m ∧ ordCompl[2] m ≠ 1 ∧ m * q - 1 ∈ S)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _m ∈ Finset.range (L + 1), c :=
          Finset.sum_le_sum fun m _ => mixed_fiber_bound m hc0 hp1 hdiv
      _ = (L + 1) * c := by simp
  · intro q hqS s hsS hq_dvd hq_lt
    let k := ordCompl[2] (1 + s) / q
    let j := (1 + s).factorization 2
    let m := 2 ^ j * k
    have hk_mul : q * k = ordCompl[2] (1 + s) := Nat.mul_div_cancel' hq_dvd
    have hk_gt1 : 1 < k := by
      have hqk : q < q * k := hk_mul.symm ▸ hq_lt
      nlinarith
    have hk_odd : ¬ 2 ∣ k := fun h2 =>
      Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + s ≠ 0)
        (hk_mul ▸ dvd_mul_of_dvd_right h2 q)
    have hm_eq : 1 + s = m * q := by
      have h1 := (Nat.ordProj_mul_ordCompl_eq_self (1 + s) 2).symm
      change 1 + s = 2 ^ j * ordCompl[2] (1 + s) at h1
      rw [h1, ← hk_mul]
      dsimp [m]
      ring
    have hm_pos : 0 < m := by
      dsimp [m]
      exact Nat.mul_pos (by positivity) (by omega)
    have hm_ord : ordCompl[2] m = k := by
      dsimp [m]
      calc
        ordCompl[2] (2 ^ j * k) = ordCompl[2] k := Nat.ordCompl_self_pow_mul k j Nat.prime_two
        _ = k := (Nat.ordCompl_eq_self_iff_zero_or_not_dvd k Nat.prime_two).mpr (Or.inr hk_odd)
    have hm_mix : ordCompl[2] m ≠ 1 := by omega
    by_cases hm_le : m ≤ L
    · exact Or.inl ⟨m, hm_le, hm_pos, hm_mix, by omega⟩
    have hm_gt : L < m := by omega
    apply Or.inr
    have hqP : q.Prime := hp1 q hqS
    have hdem_s : ordCompl[2] (1 + s) ∣ c * ∏ z ∈ S, z :=
      (Finset.dvd_prod_of_mem (fun z => ordCompl[2] (1 + z)) hsS).trans hdiv
    have hq_cop_k : Nat.Coprime q k := by
      apply hqP.coprime_iff_not_dvd.mpr
      intro hqk
      have hqq_ord : q * q ∣ ordCompl[2] (1 + s) := by
        rw [← hk_mul]
        exact Nat.mul_dvd_mul_left q hqk
      have hqq_rhs : q * q ∣ c * ∏ z ∈ S, z := hqq_ord.trans hdem_s
      have hcop_qc : Nat.Coprime (q * q) c :=
        (hqP.coprime_iff_not_dvd.mpr (hout q hqS)).mul_left
          (hqP.coprime_iff_not_dvd.mpr (hout q hqS))
      have hqq_prod : q * q ∣ ∏ z ∈ S, z := hcop_qc.dvd_of_dvd_mul_left hqq_rhs
      exact hqP.not_isUnit (squarefree_prod_primes hp1 q hqq_prod)
    have hq_uniq : ∀ z ∈ S.erase s, ¬ q ∣ 1 + z :=
      unique_parent_of_mem_S hc0 hp1 hout hdiv hsS hqS hq_dvd
    by_cases hcopS : Nat.Coprime k (∏ z ∈ S, z)
    · left
      have hk_dvd_rhs : k ∣ c * ∏ z ∈ S, z :=
        (show k ∣ ordCompl[2] (1 + s) from ⟨q, by rw [mul_comm, hk_mul]⟩).trans hdem_s
      have hk_dvd_c : k ∣ c := hcopS.dvd_of_dvd_mul_right hk_dvd_rhs
      exact ⟨j, k, hk_gt1, hk_dvd_c, hq_cop_k, hm_gt, hm_eq, hq_uniq⟩
    · right
      have hex : ∃ w ∈ S, ¬ Nat.Coprime k w := by
        by_contra! hall
        exact hcopS (Nat.coprime_prod_right_iff.mpr hall)
      obtain ⟨w, hwS, hnotcop⟩ := hex
      have hwP : w.Prime := hp1 w hwS
      have hwk : w ∣ k := by
        by_contra hnw
        exact hnotcop (hwP.coprime_iff_not_dvd.mpr hnw).symm
      have hw_ne_q : w ≠ q := by
        intro heq
        rw [heq] at hwk
        exact (hqP.coprime_iff_not_dvd.mp hq_cop_k) hwk
      have hqw_ord : q * w ∣ ordCompl[2] (1 + s) := by
        rw [← hk_mul]
        exact Nat.mul_dvd_mul_left q hwk
      have hw_ord : w ∣ ordCompl[2] (1 + s) := (dvd_mul_left w q).trans hqw_ord
      have hw_uniq : ∀ z ∈ S.erase s, ¬ w ∣ 1 + z :=
        unique_parent_of_mem_S hc0 hp1 hout hdiv hsS hwS hw_ord
      exact ⟨m, w, hm_gt, hm_mix, hm_eq, hwS, hw_ne_q, hqw_ord,
        fun z hz => ⟨hq_uniq z hz, hw_uniq z hz⟩⟩

/-- Combining `H1`, `H2`, and `H3` yields `OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1.H3`. -/
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1.H3 := by
  intro h1 h2 h3 c hc hpow
  obtain ⟨L2, K2, hK2⟩ := h2 c hc hpow
  obtain ⟨L3, K3, hK3⟩ := h3 c hc hpow
  let L := max L2 L3
  refine ⟨(L + 1) * c + K2 + K3, ?_⟩
  intro a S b u ha hcard hsub hp hbal
  obtain ⟨hfib, hdich⟩ := h1 c a L S hc ha hp hbal
  let E := S.filter (fun q =>
    let r := ordCompl[2] (1 + q)
    r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 1 ∧
    r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 2))
  let X := (Finset.range (L + 1)).biUnion (fun m =>
    S.filter (fun q => 0 < m ∧ ordCompl[2] m ≠ 1 ∧ m * q - 1 ∈ S))
  let C2 := E.filter (fun q => ∃ s ∈ S, ∃ j k : ℕ,
    1 < k ∧ k ∣ c ∧ Nat.Coprime q k ∧ L2 < 2 ^ j * k ∧
    1 + s = 2 ^ j * k * q ∧ ∀ z ∈ S.erase s, ¬ q ∣ 1 + z)
  let C3 := E.filter (fun q => ∃ s ∈ S, ∃ m w : ℕ,
    L3 < m ∧ ordCompl[2] m ≠ 1 ∧ 1 + s = m * q ∧
    w ∈ S ∧ w ≠ q ∧ q * w ∣ ordCompl[2] (1 + s) ∧
    ∀ z ∈ S.erase s, ¬ q ∣ 1 + z ∧ ¬ w ∣ 1 + z)
  have hcov : E.filter (fun q => ∃ s ∈ S, q ∣ ordCompl[2] (1 + s) ∧ q < ordCompl[2] (1 + s)) ⊆
      X ∪ C2 ∪ C3 := by
    intro q hq
    obtain ⟨hqE, s, hsS, hq_dvd, hq_lt⟩ := Finset.mem_filter.mp hq
    have hqS : q ∈ S := (Finset.mem_filter.mp hqE).1
    rcases hdich q hqS s hsS hq_dvd hq_lt with
        ⟨m, hmL, hmpos, hmmix, hms⟩ |
        ⟨j, k, hk1, hkc, hqcop, hLjk, heq, hquniq⟩ |
        ⟨m, w, hLm, hmmix, heq, hwS, hwne, hqword, huniq⟩
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr (by omega),
        Finset.mem_filter.mpr ⟨hqS, hmpos, hmmix, hms ▸ hsS⟩⟩
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨hqE, s, hsS, j, k, hk1, hkc, hqcop,
        (le_max_left L2 L3).trans_lt hLjk, heq, hquniq⟩
    · apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨hqE, s, hsS, m, w,
        (le_max_right L2 L3).trans_lt hLm, hmmix, heq, hwS, hwne, hqword, huniq⟩
  have hC2 : C2.card ≤ K2 := hK2 a S ha hcard hsub hp hbal
  have hC3 : C3.card ≤ K3 := hK3 a S ha hcard hsub hp hbal
  change X.card ≤ (L + 1) * c at hfib
  have hle := (Finset.card_le_card hcov).trans
    ((Finset.card_union_le (X ∪ C2) C3).trans
      (Nat.add_le_add_right (Finset.card_union_le X C2) C3.card))
  change (E.filter (fun q => ∃ s ∈ S, q ∣ ordCompl[2] (1 + s) ∧ q < ordCompl[2] (1 + s))).card ≤ _
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1_H3_R1
