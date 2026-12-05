import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R1
import Mathlib

/-!
# Dyadic 3-Progression Shell Packing and Prime-Cyclic Super-Polylogarithmic Bound

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R1.H2` (uniform reciprocal-start
bound `∑ p ∈ P, (p.1 : ℝ)⁻¹ ≤ D` for pairwise disjoint 3-term progressions
`T p = {p.1, p.1 + p.2, p.1 + 2 * p.2}` with `8 * p.2 < p.1`, `0 < p.2`, and 4-AP-free union)
to two self-contained hypotheses:

- `H1`: Summability of the super-polylogarithmic series `exp (-c * (log (j + 2)) ^ A)` for
  `A > 1` and `c > 0`.
- `H2`: Prime-cyclic super-polylogarithmic upper bound
  `|E| ≤ q * exp (-c * (log (log q)) ^ A)` (`A > 1`, `c > 0`) for 4-AP-free subsets `E ⊆ ZMod q`.

In `main` we establish four mathematical bridges:
1. Dyadic shell decomposition `P_j = {p ∈ P : Nat.log 2 p.1 = j}`: using `0 < p.2`, `8 * p.2 < p.1`,
   and pairwise disjointness of `T`, the union `U_j = P_j.biUnion T` has exact cardinality
   `3 * P_j.card` and translates injectively into `Finset.Icc 1 (2 ^ (j + 1))` while preserving
   4-AP-freeness, giving `3 * P_j.card ≤ r 4 (2 ^ (j + 1))` and
   `∑ p ∈ P_j, (p.1 : ℝ)⁻¹ ≤ r 4 (2 ^ (j + 1)) / (3 * 2 ^ j)`.
2. Bertrand prime selection (`2 ^ (j + 2) < q ≤ 2 ^ (j + 3)`) and wraparound-free 4-AP cyclic
   embedding `[1, 2 ^ (j + 1)] ↪ ZMod q` via midpoint linearity and progression reversal.
3. Asymptotic transfer from `q * exp (-c * (log (log q)) ^ A)` to
   `3 * exp (-c' * (log (j + 2)) ^ A)` with `c' = c / 2 ^ A` above an explicit threshold `J₀`.
4. Uniform P-independent series assembly `D = J₀ + 3 * ∑' j, exp (-c' * (log (j + 2)) ^ A)`
   splitting finite dyadic shells at `J₀`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R1_H2_R1

open Erdos142 Filter Real Finset
open OMA.R_Erdos142_erdos_142_variants_lower_R3 (apFree_iff exists_maximizer card_le_r)

/-- Super-polylogarithmic dyadic decay exp (-c * (log (j + 2)) ^ A) is summable for A > 1, c > 0. -/
def H1 : Prop :=
  ∀ A c : ℝ, 1 < A → 0 < c →
    Summable (fun j : ℕ => Real.exp (-c * Real.log ((j : ℝ) + 2) ^ A))

/-- Prime-cyclic super-polylogarithmic upper bound for 4-AP-free subsets of ZMod q. -/
def H2 : Prop :=
  ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ q : ℕ in Filter.atTop, q.Prime →
    ∀ E : Finset (ZMod q),
      (¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod q) * d ∈ E) →
      (E.card : ℝ) ≤ (q : ℝ) * Real.exp (-c * Real.log (Real.log (q : ℝ)) ^ A)

lemma triple_card {p : ℕ × ℕ} (hp2 : 0 < p.2) :
    ({p.1, p.1 + p.2, p.1 + 2 * p.2} : Finset ℕ).card = 3 := by
  have h1 : p.1 ∉ ({p.1 + p.2, p.1 + 2 * p.2} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have h2 : p.1 + p.2 ∉ ({p.1 + 2 * p.2} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    omega
  rw [Finset.card_eq_sum_ones, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  rfl

lemma nat_log2_bounds {m : ℕ} (hm : 0 < m) :
    2 ^ Nat.log 2 m ≤ m ∧ m < 2 ^ (Nat.log 2 m + 1) :=
  ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide : 1 < 2) m⟩

lemma shell_reciprocal_bound {P : Finset (ℕ × ℕ)}
    (hshort : ∀ p ∈ P, 8 * p.2 < p.1 ∧ 0 < p.2)
    (hdis : (P : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun p : ℕ × ℕ => ({p.1, p.1 + p.2, p.1 + 2 * p.2} : Finset ℕ)))
    (hfree : ((P.biUnion (fun p : ℕ × ℕ =>
      ({p.1, p.1 + p.2, p.1 + 2 * p.2} : Finset ℕ)) : Finset ℕ) : Set ℕ).IsAPOfLengthFree 4)
    (j : ℕ) :
    ∑ p ∈ P.filter (fun p => Nat.log 2 p.1 = j), (p.1 : ℝ)⁻¹ ≤
      (r 4 (2 ^ (j + 1)) : ℝ) / (3 * (2 : ℝ) ^ j) := by
  classical
  let T : ℕ × ℕ → Finset ℕ := fun p => {p.1, p.1 + p.2, p.1 + 2 * p.2}
  let Pj : Finset (ℕ × ℕ) := P.filter (fun p => Nat.log 2 p.1 = j)
  let Uj : Finset ℕ := Pj.biUnion T
  have hdis_j : (Pj : Set (ℕ × ℕ)).PairwiseDisjoint T :=
    hdis.subset (fun p hp => (Finset.mem_filter.mp hp).1)
  have hUj_card : Uj.card = 3 * Pj.card := by
    rw [Finset.card_biUnion hdis_j]
    have hthree : ∀ p ∈ Pj, (T p).card = 3 := fun p hp =>
      triple_card (hshort p (Finset.mem_filter.mp hp).1).2
    rw [Finset.sum_congr rfl hthree, Finset.sum_const, smul_eq_mul, mul_comm]
  have hpow1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
  have hpow_succ : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
  have hUj_bounds : ∀ x ∈ Uj, 2 ^ j ≤ x ∧ x - (2 ^ j - 1) ≤ 2 ^ (j + 1) := by
    intro x hx
    obtain ⟨p, hpPj, hxTp⟩ := Finset.mem_biUnion.mp hx
    have hpP : p ∈ P := (Finset.mem_filter.mp hpPj).1
    have hlog : Nat.log 2 p.1 = j := (Finset.mem_filter.mp hpPj).2
    obtain ⟨h8, hp2⟩ := hshort p hpP
    obtain ⟨hlo, hhi⟩ := nat_log2_bounds (by omega : 0 < p.1)
    rw [hlog] at hlo hhi
    have hx_range : p.1 ≤ x ∧ x ≤ p.1 + 2 * p.2 := by
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hxTp
      rcases hxTp with rfl | rfl | rfl <;> omega
    refine ⟨by omega, ?_⟩
    omega
  let Vj : Finset ℕ := Uj.image (fun x => x - (2 ^ j - 1))
  have hinj : Set.InjOn (fun x => x - (2 ^ j - 1)) (Uj : Set ℕ) := by
    intro x hx y hy hxy
    have h1 := (hUj_bounds x hx).1
    have h2 := (hUj_bounds y hy).1
    simp only at hxy
    omega
  have hVj_card : Vj.card = Uj.card := Finset.card_image_of_injOn hinj
  have hVj_sub : Vj ⊆ Finset.Icc 1 (2 ^ (j + 1)) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hlo, hhi⟩ := hUj_bounds x hx
    exact Finset.mem_Icc.mpr ⟨by omega, hhi⟩
  have hVj_free : (Vj : Set ℕ).IsAPOfLengthFree (4 : ℕ) := by
    rw [apFree_iff (by decide : 1 < 4)]
    rintro ⟨a, d, hd, hap⟩
    have hfree' : ((P.biUnion (fun p : ℕ × ℕ =>
      ({p.1, p.1 + p.2, p.1 + 2 * p.2} : Finset ℕ)) : Finset ℕ) : Set ℕ).IsAPOfLengthFree (4 : ℕ) :=
      hfree
    have hno := (apFree_iff (by decide : 1 < 4)).mp hfree'
    refine hno ⟨a + (2 ^ j - 1), d, hd, fun i hi => ?_⟩
    have hmem : a + i * d ∈ Vj := hap i hi
    obtain ⟨x, hxUj, hxe⟩ := Finset.mem_image.mp hmem
    have hlo := (hUj_bounds x hxUj).1
    have hx_eq : a + (2 ^ j - 1) + i * d = x := by omega
    rw [hx_eq]
    obtain ⟨p, hpPj, hxTp⟩ := Finset.mem_biUnion.mp hxUj
    exact Finset.mem_biUnion.mpr ⟨p, (Finset.mem_filter.mp hpPj).1, hxTp⟩
  have hPj_le : 3 * Pj.card ≤ r 4 (2 ^ (j + 1)) := by
    rw [← hUj_card, ← hVj_card]
    exact card_le_r hVj_sub hVj_free
  have hPj_real : (Pj.card : ℝ) ≤ (r 4 (2 ^ (j + 1)) : ℝ) / 3 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
    have hcast : (3 : ℝ) * (Pj.card : ℝ) ≤ (r 4 (2 ^ (j + 1)) : ℝ) := by exact_mod_cast hPj_le
    linarith
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  calc ∑ p ∈ Pj, (p.1 : ℝ)⁻¹
      ≤ ∑ _p ∈ Pj, ((2 : ℝ) ^ j)⁻¹ := by
        apply Finset.sum_le_sum
        intro p hpPj
        have hpP := (Finset.mem_filter.mp hpPj).1
        have hlog := (Finset.mem_filter.mp hpPj).2
        obtain ⟨h8, hp2⟩ := hshort p hpP
        have hlo := (nat_log2_bounds (by omega : 0 < p.1)).1
        rw [hlog] at hlo
        apply inv_anti₀ h2j_pos
        exact_mod_cast hlo
    _ = (Pj.card : ℝ) * ((2 : ℝ) ^ j)⁻¹ := by simp
    _ ≤ ((r 4 (2 ^ (j + 1)) : ℝ) / 3) * ((2 : ℝ) ^ j)⁻¹ :=
        mul_le_mul_of_nonneg_right hPj_real (by positivity)
    _ = (r 4 (2 ^ (j + 1)) : ℝ) / (3 * (2 : ℝ) ^ j) := by ring

lemma cyclic_embed_card {S : Finset ℕ} {N q : ℕ}
    (hS : S ⊆ Finset.Icc 1 N) (hNq : N < q) :
    (S.image (fun x : ℕ => (x : ZMod q))).card = S.card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  have hxq : x < q := lt_of_le_of_lt (Finset.mem_Icc.mp (hS hx)).2 hNq
  have hyq : y < q := lt_of_le_of_lt (Finset.mem_Icc.mp (hS hy)).2 hNq
  have hmod : x % q = y % q := (ZMod.natCast_eq_natCast_iff' x y q).mp hxy
  rwa [Nat.mod_eq_of_lt hxq, Nat.mod_eq_of_lt hyq] at hmod

lemma cyclic_embed_4ap_free {S : Finset ℕ} {N q : ℕ}
    (hS : S ⊆ Finset.Icc 1 N) (h2Nq : 2 * N < q)
    (hfree : (S : Set ℕ).IsAPOfLengthFree 4) :
    ¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 4 →
      a + (i : ZMod q) * d ∈ S.image (fun x : ℕ => (x : ZMod q)) := by
  rintro ⟨a, d, hd, hap⟩
  have hmem : ∀ i : ℕ, i < 4 → ∃ x ∈ S, (x : ZMod q) = a + (i : ZMod q) * d :=
    fun i hi => Finset.mem_image.mp (hap i hi)
  obtain ⟨x₀, hx₀S, hx₀⟩ := hmem 0 (by omega)
  obtain ⟨x₁, hx₁S, hx₁⟩ := hmem 1 (by omega)
  obtain ⟨x₂, hx₂S, hx₂⟩ := hmem 2 (by omega)
  obtain ⟨x₃, hx₃S, hx₃⟩ := hmem 3 (by omega)
  have hx₀N : x₀ ≤ N := (Finset.mem_Icc.mp (hS hx₀S)).2
  have hx₁N : x₁ ≤ N := (Finset.mem_Icc.mp (hS hx₁S)).2
  have hx₂N : x₂ ≤ N := (Finset.mem_Icc.mp (hS hx₂S)).2
  have hx₃N : x₃ ≤ N := (Finset.mem_Icc.mp (hS hx₃S)).2
  have hne : x₀ ≠ x₁ := by
    intro heq
    apply hd
    have h01 : (x₀ : ZMod q) = (x₁ : ZMod q) := congrArg Nat.cast heq
    rw [hx₀, hx₁] at h01
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at h01
    linear_combination -h01
  have h02 : x₀ + x₂ = 2 * x₁ := by
    have hcast : ((x₀ + x₂ : ℕ) : ZMod q) = ((2 * x₁ : ℕ) : ZMod q) := by
      push_cast; rw [hx₀, hx₁, hx₂]; ring
    have hmod := (ZMod.natCast_eq_natCast_iff' (x₀ + x₂) (2 * x₁) q).mp hcast
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
  have h13 : x₁ + x₃ = 2 * x₂ := by
    have hcast : ((x₁ + x₃ : ℕ) : ZMod q) = ((2 * x₂ : ℕ) : ZMod q) := by
      push_cast; rw [hx₁, hx₂, hx₃]; ring
    have hmod := (ZMod.natCast_eq_natCast_iff' (x₁ + x₃) (2 * x₂) q).mp hcast
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
  have hno := (apFree_iff (A := (S : Set ℕ)) (by decide : 1 < 4)).mp hfree
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · refine hno ⟨x₀, x₁ - x₀, by omega, fun i hi => ?_⟩
    match i with
    | 0 => simpa using hx₀S
    | 1 => rw [show x₀ + 1 * (x₁ - x₀) = x₁ by omega]; exact hx₁S
    | 2 => rw [show x₀ + 2 * (x₁ - x₀) = x₂ by omega]; exact hx₂S
    | 3 => rw [show x₀ + 3 * (x₁ - x₀) = x₃ by omega]; exact hx₃S
  · refine hno ⟨x₃, x₀ - x₁, by omega, fun i hi => ?_⟩
    match i with
    | 0 => simpa using hx₃S
    | 1 => rw [show x₃ + 1 * (x₀ - x₁) = x₂ by omega]; exact hx₂S
    | 2 => rw [show x₃ + 2 * (x₀ - x₁) = x₁ by omega]; exact hx₁S
    | 3 => rw [show x₃ + 3 * (x₀ - x₁) = x₀ by omega]; exact hx₀S

lemma r4_dyadic_trivial (j : ℕ) :
    (r 4 (2 ^ (j + 1)) : ℝ) / (3 * (2 : ℝ) ^ j) ≤ 1 := by
  obtain ⟨S, hS, _, hcard⟩ := exists_maximizer (k := 4) (by decide) (2 ^ (j + 1))
  have hle : r 4 (2 ^ (j + 1)) ≤ 2 ^ (j + 1) := by
    rw [hcard]
    calc S.card ≤ (Finset.Icc 1 (2 ^ (j + 1))).card := Finset.card_le_card hS
      _ = 2 ^ (j + 1) := by simp
  have hleR : (r 4 (2 ^ (j + 1)) : ℝ) ≤ 2 * (2 : ℝ) ^ j := by
    have hle' : r 4 (2 ^ (j + 1)) ≤ 2 * 2 ^ j := hle.trans_eq (by ring)
    exact_mod_cast hle'
  rw [div_le_one (by positivity : (0 : ℝ) < 3 * (2 : ℝ) ^ j)]
  linarith [pow_pos (by norm_num : (0 : ℝ) < 2) j]

lemma dyadic_r4_superpolylog (h2 : H2) :
    ∃ (A c' : ℝ) (J₀ : ℕ), 1 < A ∧ 0 < c' ∧
      ∀ j : ℕ, J₀ ≤ j →
        (r 4 (2 ^ (j + 1)) : ℝ) / (3 * (2 : ℝ) ^ j) ≤
          3 * Real.exp (-c' * Real.log ((j : ℝ) + 2) ^ A) := by
  obtain ⟨A, c, hA, hc, hev⟩ := h2
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp hev
  let c' : ℝ := c / (2 : ℝ) ^ A
  have hc' : 0 < c' := div_pos hc (Real.rpow_pos_of_pos (by norm_num) A)
  let J₀ : ℕ := max Q₀ (⌈Real.exp (-2 * Real.log (Real.log 2))⌉₊ + 2)
  refine ⟨A, c', J₀, hA, hc', ?_⟩
  intro j hj
  obtain ⟨S, hSsub, hSfree, hScard⟩ := exists_maximizer (k := 4) (by decide) (2 ^ (j + 1))
  have h2M_ne : 2 * 2 ^ (j + 1) ≠ 0 := by positivity
  obtain ⟨q, hq_prime, h2Mq, hq4M⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * 2 ^ (j + 1)) h2M_ne
  have hq_le : q ≤ 8 * 2 ^ j := by
    have : 2 * (2 * 2 ^ (j + 1)) = 8 * 2 ^ j := by ring
    omega
  have hq_gt_pow : 2 ^ (j + 2) < q := by
    have : 2 * 2 ^ (j + 1) = 2 ^ (j + 2) := by ring
    omega
  have hjQ₀ : Q₀ ≤ j := (le_max_left _ _).trans hj
  have hj_lt_pow : j < 2 ^ (j + 2) :=
    lt_of_lt_of_le (by omega : j < j + 2) (Nat.lt_two_pow_self).le
  have hQ₀_le_q : Q₀ ≤ q := by omega
  let E : Finset (ZMod q) := S.image (fun x : ℕ => (x : ZMod q))
  have hEcard : E.card = S.card := cyclic_embed_card hSsub (by omega)
  have hEfree := cyclic_embed_4ap_free hSsub h2Mq hSfree
  have hEbd := hQ₀ q hQ₀_le_q hq_prime E hEfree
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hj2_gt1 : (1 : ℝ) < (j : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hlog_j2_pos : 0 < Real.log ((j : ℝ) + 2) := Real.log_pos hj2_gt1
  have hj_ceil : ⌈Real.exp (-2 * Real.log (Real.log 2))⌉₊ + 2 ≤ j :=
    (le_max_right Q₀ _).trans hj
  have hexp_lt_j2 : Real.exp (-2 * Real.log (Real.log 2)) < (j : ℝ) + 2 := by
    have hc1 : Real.exp (-2 * Real.log (Real.log 2)) ≤
        (⌈Real.exp (-2 * Real.log (Real.log 2))⌉₊ : ℝ) := Nat.le_ceil _
    have hc2 : (⌈Real.exp (-2 * Real.log (Real.log 2))⌉₊ : ℝ) + 2 ≤ (j : ℝ) := by
      exact_mod_cast hj_ceil
    linarith
  have hneg2_le : -2 * Real.log (Real.log 2) ≤ Real.log ((j : ℝ) + 2) := by
    have := Real.log_le_log (Real.exp_pos _) hexp_lt_j2.le
    rwa [Real.log_exp] at this
  have hpow_le_q : ((2 : ℝ) ^ (j + 2)) ≤ (q : ℝ) := by
    have hnat : 2 ^ (j + 2) ≤ q := hq_gt_pow.le
    exact_mod_cast hnat
  have hlogq_ge : ((j : ℝ) + 2) * Real.log 2 ≤ Real.log (q : ℝ) := by
    have h := Real.log_le_log (by positivity) hpow_le_q
    rw [Real.log_pow] at h
    push_cast at h
    exact h
  have hllq_ge : Real.log ((j : ℝ) + 2) / 2 ≤ Real.log (Real.log (q : ℝ)) := by
    have hprod_pos : 0 < ((j : ℝ) + 2) * Real.log 2 := by positivity
    have h := Real.log_le_log hprod_pos hlogq_ge
    rw [Real.log_mul (by positivity) hlog2_pos.ne'] at h
    linarith
  have hrpow_ge : Real.log ((j : ℝ) + 2) ^ A / (2 : ℝ) ^ A ≤
      Real.log (Real.log (q : ℝ)) ^ A := by
    have h1 : (Real.log ((j : ℝ) + 2) / 2) ^ A ≤ Real.log (Real.log (q : ℝ)) ^ A :=
      Real.rpow_le_rpow (by positivity) hllq_ge (by linarith)
    rwa [Real.div_rpow hlog_j2_pos.le (by norm_num)] at h1
  have hexp_le : Real.exp (-c * Real.log (Real.log (q : ℝ)) ^ A) ≤
      Real.exp (-c' * Real.log ((j : ℝ) + 2) ^ A) := by
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left hrpow_ge hc.le
    have hid : c * (Real.log ((j : ℝ) + 2) ^ A / (2 : ℝ) ^ A) =
        c' * Real.log ((j : ℝ) + 2) ^ A := by
      dsimp [c']; ring
    linarith
  have hqR_le : (q : ℝ) ≤ 8 * (2 : ℝ) ^ j := by exact_mod_cast hq_le
  have hr4_le : (r 4 (2 ^ (j + 1)) : ℝ) ≤
      8 * (2 : ℝ) ^ j * Real.exp (-c' * Real.log ((j : ℝ) + 2) ^ A) := by
    calc (r 4 (2 ^ (j + 1)) : ℝ)
        = (E.card : ℝ) := by rw [hScard, hEcard]
      _ ≤ (q : ℝ) * Real.exp (-c * Real.log (Real.log (q : ℝ)) ^ A) := hEbd
      _ ≤ (8 * (2 : ℝ) ^ j) * Real.exp (-c' * Real.log ((j : ℝ) + 2) ^ A) :=
          mul_le_mul hqR_le hexp_le (Real.exp_pos _).le (by positivity)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (2 : ℝ) ^ j)]
  have hexp_pos : 0 < Real.exp (-c' * Real.log ((j : ℝ) + 2) ^ A) := Real.exp_pos _
  have h2j_pos : 0 < (2 : ℝ) ^ j := by positivity
  nlinarith

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R1.H2 := by
  classical
  intro h1 h2
  dsimp only [OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R1.H2]
  obtain ⟨A, c', J₀, hA, hc', htail⟩ := dyadic_r4_superpolylog h2
  let f : ℕ → ℝ := fun j => Real.exp (-c' * Real.log ((j : ℝ) + 2) ^ A)
  have hsum : Summable f := h1 A c' hA hc'
  refine ⟨(J₀ : ℝ) + 3 * ∑' j : ℕ, f j, ?_⟩
  intro P hshort hdis hfree
  let blk : ℕ × ℕ → ℕ := fun p => Nat.log 2 p.1
  let I : Finset ℕ := P.image blk
  have hmaps : ∀ p ∈ P, blk p ∈ I := fun p hp => Finset.mem_image_of_mem blk hp
  rw [← Finset.sum_fiberwise_of_maps_to (g := blk) (t := I) hmaps]
  have hshell : ∑ j ∈ I, ∑ p ∈ P.filter (fun p => blk p = j), (p.1 : ℝ)⁻¹ ≤
      ∑ j ∈ I, (r 4 (2 ^ (j + 1)) : ℝ) / (3 * (2 : ℝ) ^ j) :=
    Finset.sum_le_sum (fun j _ => shell_reciprocal_bound hshort hdis hfree j)
  let g : ℕ → ℝ := fun j => (r 4 (2 ^ (j + 1)) : ℝ) / (3 * (2 : ℝ) ^ j)
  have hsplit : ∑ j ∈ I, g j =
      ∑ j ∈ I.filter (· < J₀), g j + ∑ j ∈ I.filter (fun j => ¬ j < J₀), g j :=
    (Finset.sum_filter_add_sum_filter_not I (· < J₀) g).symm
  have hlow_part : ∑ j ∈ I.filter (· < J₀), g j ≤ (J₀ : ℝ) := by
    have hsub : I.filter (· < J₀) ⊆ Finset.range J₀ := by
      intro j hj
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    calc ∑ j ∈ I.filter (· < J₀), g j
        ≤ ∑ _j ∈ I.filter (· < J₀), (1 : ℝ) :=
          Finset.sum_le_sum (fun j _ => r4_dyadic_trivial j)
      _ ≤ ∑ _j ∈ Finset.range J₀, (1 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by norm_num)
      _ = (J₀ : ℝ) := by simp
  have hhigh_part : ∑ j ∈ I.filter (fun j => ¬ j < J₀), g j ≤ 3 * ∑' j : ℕ, f j := by
    calc ∑ j ∈ I.filter (fun j => ¬ j < J₀), g j
        ≤ ∑ j ∈ I.filter (fun j => ¬ j < J₀), 3 * f j := by
          apply Finset.sum_le_sum
          intro j hj
          have hj_ge : J₀ ≤ j := Nat.le_of_not_lt (Finset.mem_filter.mp hj).2
          exact htail j hj_ge
      _ = 3 * ∑ j ∈ I.filter (fun j => ¬ j < J₀), f j := by rw [← Finset.mul_sum]
      _ ≤ 3 * ∑' j : ℕ, f j := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact hsum.sum_le_tsum _ (fun _ _ => (Real.exp_pos _).le)
  linarith

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R1_H2_R1
