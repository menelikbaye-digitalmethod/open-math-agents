import OMAStatements.S_oeis_a402275
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Reduction oeis-a402275.R1: Hardy-Littlewood prime-tuples reduction for A402275

Credit: @gawydion

We prove unconditionally in Lean that:
1. Arbitrarily large prime gaps exceeding 10 exist (via factorial runs of composites).
2. Any run of consecutive primes with all internal gaps at most 10 lying above a gap > 10
   extends to a maximal cluster `IsCluster i j` of at least the same span.
3. Any prime constellation `n + h_0 < ... < n + h_{k-1}` with consecutive gaps at most 10
   and span > 111 yields such a run of consecutive primes.

This reduces A402275 to two hypotheses:
* `H1` (provable combinatorial lemma): there exists an admissible strictly increasing tuple
  with consecutive gaps at most 10 and span > 111 (e.g. the shifts of the cluster 331..467).
* `H2` (open): Dickson / Hardy-Littlewood prime k-tuples conjecture for admissible tuples.
-/

namespace OMA.R_oeis_a402275_R1

open OMA.S_oeis_a402275

private lemma primeAt_prime (k : ℕ) : (primeAt k).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOf_prime k

private lemma primeAt_strictMono : StrictMono primeAt :=
  Nat.nth_strictMono Nat.infinite_setOf_prime

private lemma primeAt_count {p : ℕ} (hp : p.Prime) : primeAt (Nat.count Nat.Prime p) = p :=
  Nat.nth_count hp

private lemma exists_large_gap (M : ℕ) : ∃ m : ℕ, M < m ∧ 10 < gap m := by
  let P : ℕ := max (primeAt (M + 1)) 12 + 12
  let F : ℕ := P.factorial
  have hP12 : 12 ≤ P := by omega
  have hPM : primeAt (M + 1) < P := by omega
  have hPF : P ≤ F := Nat.self_le_factorial P
  have hnot_prime : ∀ d : ℕ, 2 ≤ d → d ≤ 12 → ¬ (F + d).Prime := by
    intro d hd2 hd12 hp
    have hdP : d ≤ P := le_trans hd12 hP12
    have hdvdF : d ∣ F := Nat.dvd_factorial (by omega) hdP
    have hdvd : d ∣ F + d := dvd_add hdvdF (dvd_refl d)
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h2
    · omega
    · have hFpos : 0 < F := Nat.factorial_pos P
      omega
  have hex : ∃ k : ℕ, F + 2 ≤ primeAt k := by
    obtain ⟨p, hple, hp⟩ := Nat.exists_infinite_primes (F + 2)
    exact ⟨Nat.count Nat.Prime p, by rwa [primeAt_count hp]⟩
  classical
  let k₀ : ℕ := Nat.find hex
  have hk₀_ge : F + 2 ≤ primeAt k₀ := Nat.find_spec hex
  have hk₀_gt : M + 1 < k₀ := by
    by_contra hle
    push_neg at hle
    have h1 : primeAt k₀ ≤ primeAt (M + 1) := primeAt_strictMono.monotone hle
    omega
  let m : ℕ := k₀ - 1
  have hm_succ : m + 1 = k₀ := by omega
  have hm_lt : m < k₀ := by omega
  have hm_le : primeAt m < F + 2 := lt_of_not_ge (Nat.find_min hex hm_lt)
  have hk₀_prime : (primeAt k₀).Prime := primeAt_prime k₀
  have hk₀_ge13 : F + 13 ≤ primeAt k₀ := by
    by_contra hlt
    push_neg at hlt
    have hd2 : 2 ≤ primeAt k₀ - F := by omega
    have hd12 : primeAt k₀ - F ≤ 12 := by omega
    have heq : F + (primeAt k₀ - F) = primeAt k₀ := by omega
    exact hnot_prime (primeAt k₀ - F) hd2 hd12 (by rwa [heq])
  refine ⟨m, by omega, ?_⟩
  unfold gap
  rw [hm_succ]
  omega

private lemma extend_to_cluster {m a b : ℕ} (hma : m < a) (hab : a ≤ b)
    (hm : 10 < gap m) (hrun : ∀ k ∈ Finset.Ico a b, gap k ≤ 10) :
    ∃ i j : ℕ, m < i ∧ IsCluster i j ∧ primeAt b - primeAt a ≤ primeAt j - primeAt i := by
  classical
  have hex_r : ∃ r : ℕ, b ≤ r ∧ 10 < gap r := by
    obtain ⟨r, hr, hgr⟩ := exists_large_gap b
    exact ⟨r, le_of_lt hr, hgr⟩
  let j : ℕ := Nat.find hex_r
  have hj_spec : b ≤ j ∧ 10 < gap j := Nat.find_spec hex_r
  let S : Finset ℕ := (Finset.Ico m a).filter (fun k => 10 < gap k)
  have hS_ne : S.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_refl m, hma⟩, hm⟩⟩
  let m' : ℕ := S.max' hS_ne
  have hm'_mem : m' ∈ S := Finset.max'_mem S hS_ne
  have hm'_ico : m ≤ m' ∧ m' < a := Finset.mem_Ico.mp (Finset.mem_filter.mp hm'_mem).1
  have hm'_gap : 10 < gap m' := (Finset.mem_filter.mp hm'_mem).2
  let i : ℕ := m' + 1
  have hi_le_a : i ≤ a := hm'_ico.2
  have hi_le_j : i ≤ j := le_trans hi_le_a (le_trans hab hj_spec.1)
  refine ⟨i, j, by omega, ?_, ?_⟩
  · refine ⟨hi_le_j, Or.inr ?_, ?_, hj_spec.2⟩
    · simpa [i] using hm'_gap
    · intro k hk
      rw [Finset.mem_Ico] at hk
      by_cases hka : k < a
      · by_contra hgt
        push_neg at hgt
        have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hka⟩, hgt⟩
        have hkle : k ≤ m' := Finset.le_max' S k hkS
        omega
      · by_cases hkb : k < b
        · exact hrun k (Finset.mem_Ico.mpr ⟨by omega, hkb⟩)
        · by_contra hgt
          push_neg at hgt
          have hmin := Nat.find_min hex_r hk.2
          exact hmin ⟨by omega, hgt⟩
  · have hia : primeAt i ≤ primeAt a := primeAt_strictMono.monotone hi_le_a
    have hbj : primeAt b ≤ primeAt j := primeAt_strictMono.monotone hj_spec.1
    omega

private lemma constellation_gaps {h : List ℕ} {a₀ b₀ n : ℕ}
    (hhead : h.head? = some a₀) (hlast : h.getLast? = some b₀)
    (hpw : h.Pairwise (· < ·))
    (hgap : ∀ (i : ℕ) (hi : i + 1 < h.length), h[i + 1] - h[i] ≤ 10)
    (hpr : ∀ x ∈ h, (n + x).Prime) :
    let a := Nat.count Nat.Prime (n + a₀)
    let b := Nat.count Nat.Prime (n + b₀)
    primeAt a = n + a₀ ∧ primeAt b = n + b₀ ∧ a ≤ b ∧
      ∀ k ∈ Finset.Ico a b, gap k ≤ 10 := by
  have hne : h ≠ [] := by
    intro he
    simp [he] at hhead
  have hlen : 0 < h.length := List.length_pos_of_ne_nil hne
  have ha₀_mem : a₀ ∈ h := List.mem_of_head? hhead
  have hb₀_mem : b₀ ∈ h := List.mem_of_getLast? hlast
  have h0_eq : h[0]'hlen = a₀ := by
    rw [List.head?_eq_getElem?] at hhead
    rw [List.getElem?_eq_getElem hlen] at hhead
    exact Option.some.inj hhead
  have hlast_eq : h[h.length - 1]'(by omega) = b₀ := by
    rw [List.getLast?_eq_getElem?] at hlast
    rw [List.getElem?_eq_getElem (by omega)] at hlast
    exact Option.some.inj hlast
  have ha_eq : primeAt (Nat.count Nat.Prime (n + a₀)) = n + a₀ := primeAt_count (hpr a₀ ha₀_mem)
  have hb_eq : primeAt (Nat.count Nat.Prime (n + b₀)) = n + b₀ := primeAt_count (hpr b₀ hb₀_mem)
  have ha₀_le_b₀ : a₀ ≤ b₀ := by
    by_cases h1 : h.length = 1
    · have : 0 = h.length - 1 := by omega
      rw [← h0_eq, ← hlast_eq]
      simp [this]
    · have hlt : 0 < h.length - 1 := by omega
      have := (List.pairwise_iff_getElem.mp hpw) 0 (h.length - 1) hlen (by omega) hlt
      rw [h0_eq, hlast_eq] at this
      exact le_of_lt this
  have hab : Nat.count Nat.Prime (n + a₀) ≤ Nat.count Nat.Prime (n + b₀) := by
    by_contra hlt
    push_neg at hlt
    have := primeAt_strictMono hlt
    rw [ha_eq, hb_eq] at this
    omega
  refine ⟨ha_eq, hb_eq, hab, ?_⟩
  intro k hk
  rw [Finset.mem_Ico] at hk
  have hpk_ge : n + a₀ ≤ primeAt k := by
    rw [← ha_eq]
    exact primeAt_strictMono.monotone hk.1
  have hpk_lt : primeAt k < n + b₀ := by
    rw [← hb_eq]
    exact primeAt_strictMono hk.2
  classical
  let T : Finset ℕ := (Finset.range h.length).filter (fun i =>
    if hi : i < h.length then n + h[i] ≤ primeAt k else False)
  have h0T : 0 ∈ T := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlen, ?_⟩
    simp [hlen, h0_eq, hpk_ge]
  have hT_ne : T.Nonempty := ⟨0, h0T⟩
  let r : ℕ := T.max' hT_ne
  have hrT : r ∈ T := Finset.max'_mem T hT_ne
  have hr_lt : r < h.length := Finset.mem_range.mp (Finset.mem_filter.mp hrT).1
  have hr_le : n + h[r] ≤ primeAt k := by
    have hspec := (Finset.mem_filter.mp hrT).2
    simpa [hr_lt] using hspec
  have hr1_lt : r + 1 < h.length := by
    by_contra hge
    have heq : r = h.length - 1 := by omega
    have : h[r] = b₀ := by
      rw [← hlast_eq]
      congr 1
    omega
  have hr1_gt : primeAt k < n + h[r + 1] := by
    by_contra hle
    push_neg at hle
    have hr1T : r + 1 ∈ T := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr1_lt, ?_⟩
      simp [hr1_lt, hle]
    have := Finset.le_max' T (r + 1) hr1T
    omega
  have hr1_prime : (n + h[r + 1]).Prime := hpr (h[r + 1]) (List.getElem_mem hr1_lt)
  let c : ℕ := Nat.count Nat.Prime (n + h[r + 1])
  have hc_eq : primeAt c = n + h[r + 1] := primeAt_count hr1_prime
  have hk_lt_c : k < c := by
    by_contra hle
    push_neg at hle
    have := primeAt_strictMono.monotone hle
    rw [hc_eq] at this
    omega
  have hpk1_le : primeAt (k + 1) ≤ n + h[r + 1] := by
    rw [← hc_eq]
    exact primeAt_strictMono.monotone hk_lt_c
  have hstep : h[r + 1] - h[r] ≤ 10 := hgap r hr1_lt
  unfold gap
  omega

/-- Combinatorial part (provable): there exists an admissible strictly increasing tuple
with consecutive gaps at most 10 and span greater than 111. -/
def H1 : Prop :=
  ∃ (h : List ℕ) (a b : ℕ),
    h.head? = some a ∧ h.getLast? = some b ∧
    h.Pairwise (· < ·) ∧
    (∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ∀ x ∈ h, x % p ≠ r) ∧
    (∀ (i : ℕ) (hi : i + 1 < h.length), h[i + 1] - h[i] ≤ 10) ∧
    111 < b - a

/-- Open number-theoretic part: the Hardy-Littlewood / Dickson prime k-tuples conjecture
for admissible tuples. -/
def H2 : Prop :=
  ∀ h : List ℕ, (∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ∀ x ∈ h, x % p ≠ r) →
    ∀ N : ℕ, ∃ n : ℕ, N < n ∧ ∀ x ∈ h, (n + x).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a402275.main := by
  intro h1 h2 B
  obtain ⟨h, a₀, b₀, hhead, hlast, hpw, hadm, hgap, hspan⟩ := h1
  obtain ⟨m, hBm, hgm⟩ := exists_large_gap B
  obtain ⟨n, hmn, hpr⟩ := h2 h hadm (primeAt m)
  obtain ⟨ha_eq, hb_eq, hab, hrun⟩ := constellation_gaps hhead hlast hpw hgap hpr
  let a := Nat.count Nat.Prime (n + a₀)
  let b := Nat.count Nat.Prime (n + b₀)
  have hma : m < a := by
    by_contra hle
    push_neg at hle
    have := primeAt_strictMono.monotone hle
    change primeAt a ≤ primeAt m at this
    rw [ha_eq] at this
    omega
  obtain ⟨i, j, hmi, hclust, hspan_le⟩ := extend_to_cluster hma hab hgm hrun
  refine ⟨i, j, lt_trans hBm hmi, hclust, ?_⟩
  change primeAt b - primeAt a ≤ primeAt j - primeAt i at hspan_le
  rw [ha_eq, hb_eq] at hspan_le
  omega

end OMA.R_oeis_a402275_R1
