import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.ZMod.Basic

-- Reduction Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R1.H1.R1 of step Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R1.H1
-- Credit: @tsik2011-dev

/-!
# Gowers U^3 counting + structured energy reduction for prime-cyclic 4-APs (k = 4)

Reduces `OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1.H1` (polylogarithmic extremal
bound `r 4 N < N / (⌈log N⌉₊ + 1) ^ 4`) via Bertrand prime wraparound-free embedding into `ZMod p`
to two quantitative `U^3` additive-combinatorics claims on `ZMod p`:
- `H1`: Generalized von Neumann `U^3` counting inequality for 4-term arithmetic progressions.
- `H2`: Any 4-AP-free subset of size `> C * p / (log p) ^ 5` has `U^3` Gowers box norm strictly
  below `(α ^ 4 / 30) ^ 8 * p ^ 4`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H1_R1

open Erdos142 Filter Real

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x; simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]; exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]; rintro _ ⟨i, -, rfl⟩; simp
        · apply Set.singleton_subset_iff.mpr; simpa using hmem 0 (by omega)
      rw [hs] at hcard; exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma exists_maximizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N = S.card := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, (apFree_iff hk).mpr ?_, rfl⟩
    rintro ⟨a, d, -, h⟩; simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩; rintro _ ⟨S, hS, -, rfl⟩; simpa using Finset.card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he.symm⟩

lemma cyclic_embed_no_wrap {k N p : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (hpN : 2 * N < p) {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) :
    ∃ E : Finset (ZMod p), E.card = S.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let E : Finset (ZMod p) := S.image (fun x : ℕ => (x : ZMod p))
  have hinj : Set.InjOn (fun x : ℕ => (x : ZMod p)) (S : Set ℕ) := by
    intro x hx y hy hxy
    have hxN := (Finset.mem_Icc.mp (hS hx)).2
    have hyN := (Finset.mem_Icc.mp (hS hy)).2
    have hval := congrArg ZMod.val hxy
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  refine ⟨E, Finset.card_image_of_injOn hinj, ?_⟩
  rintro ⟨a, d, hd, hmem⟩
  have hmem_nat : ∀ i < k, ∃ x ∈ S, (x : ZMod p) = a + (i : ZMod p) * d := fun i hi =>
    Finset.mem_image.mp (hmem i hi)
  choose xs hxsS hxseq using hmem_nat
  have hxs_bd : ∀ i (hi : i < k), 1 ≤ xs i hi ∧ xs i hi ≤ N := fun i hi =>
    Finset.mem_Icc.mp (hS (hxsS i hi))
  have hx01_ne : xs 0 (by omega) ≠ xs 1 (by omega) := by
    intro h
    have h0 := hxseq 0 (by omega); have h1 := hxseq 1 (by omega); rw [h] at h0
    have hd0 : d = 0 := by
      have : a + 0 = a + d := by simpa using h0.symm.trans h1
      exact (add_left_cancel this).symm
    exact hd hd0
  rcases lt_or_gt_of_ne hx01_ne with hlt | hgt
  · set δ : ℕ := xs 1 (by omega) - xs 0 (by omega)
    have hδ_pos : 0 < δ := by omega
    have hδ_lt : δ < N := by
      have h0 := hxs_bd 0 (by omega); have h1 := hxs_bd 1 (by omega); omega
    have hd_eq : (δ : ZMod p) = d := by
      have hsum : (xs 0 (by omega) : ZMod p) + (δ : ZMod p) = (xs 1 (by omega) : ZMod p) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hlt.le]
      have h0 : (xs 0 (by omega) : ZMod p) = a := by simpa using hxseq 0 (by omega)
      have h1 : (xs 1 (by omega) : ZMod p) = a + d := by simpa using hxseq 1 (by omega)
      calc (δ : ZMod p) = ((xs 0 (by omega) : ZMod p) + (δ : ZMod p)) - (xs 0 (by omega) : ZMod p) := by ring
        _ = (xs 1 (by omega) : ZMod p) - (xs 0 (by omega) : ZMod p) := by rw [hsum]
        _ = (a + d) - a := by rw [h0, h1]
        _ = d := by ring
    have hstep : ∀ i (hi : i + 1 < k), xs (i + 1) hi = xs i (by omega) + δ := by
      intro i hi
      have hcast : ((xs (i + 1) hi : ℕ) : ZMod p) = ((xs i (by omega) + δ : ℕ) : ZMod p) := by
        rw [Nat.cast_add, hd_eq, hxseq (i + 1) hi, hxseq i (by omega), Nat.cast_add, Nat.cast_one]
        ring
      have hbi := hxs_bd i (by omega); have hbi1 := hxs_bd (i + 1) hi
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    have hformula : ∀ i (hi : i < k), xs i hi = xs 0 (by omega) + i * δ := by
      intro i
      induction i with
      | zero => intro hi; simp
      | succ i ih => intro hi; rw [hstep i hi, ih (by omega)]; ring
    refine hfree ⟨xs 0 (by omega), δ, hδ_pos, fun i hi => ?_⟩
    rw [← hformula i hi]; exact hxsS i hi
  · set δ : ℕ := xs 0 (by omega) - xs 1 (by omega)
    have hδ_pos : 0 < δ := by omega
    have hδ_lt : δ < N := by
      have h0 := hxs_bd 0 (by omega); have h1 := hxs_bd 1 (by omega); omega
    have hd_eq : (δ : ZMod p) = -d := by
      have hsum : (xs 1 (by omega) : ZMod p) + (δ : ZMod p) = (xs 0 (by omega) : ZMod p) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hgt.le]
      have h0 : (xs 0 (by omega) : ZMod p) = a := by simpa using hxseq 0 (by omega)
      have h1 : (xs 1 (by omega) : ZMod p) = a + d := by simpa using hxseq 1 (by omega)
      calc (δ : ZMod p) = ((xs 1 (by omega) : ZMod p) + (δ : ZMod p)) - (xs 1 (by omega) : ZMod p) := by ring
        _ = (xs 0 (by omega) : ZMod p) - (xs 1 (by omega) : ZMod p) := by rw [hsum]
        _ = a - (a + d) := by rw [h0, h1]
        _ = -d := by ring
    have hstep : ∀ i (hi : i + 1 < k), xs (i + 1) hi + δ = xs i (by omega) := by
      intro i hi
      have hcast : ((xs (i + 1) hi + δ : ℕ) : ZMod p) = ((xs i (by omega) : ℕ) : ZMod p) := by
        rw [Nat.cast_add, hd_eq, hxseq (i + 1) hi, hxseq i (by omega), Nat.cast_add, Nat.cast_one]
        ring
      have hbi := hxs_bd i (by omega); have hbi1 := hxs_bd (i + 1) hi
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    have hrev : ∀ i (hi : i < k), xs (k - 1 - i) (by omega) = xs (k - 1) (by omega) + i * δ := by
      intro i
      induction i with
      | zero => intro hi; simp
      | succ i ih =>
        intro hi
        have hs := hstep (k - 1 - (i + 1)) (by omega)
        have hprev := ih (by omega)
        have hEq : xs (k - 1 - (i + 1) + 1) (by omega) = xs (k - 1 - i) (by omega) := by
          congr 1; omega
        rw [hEq] at hs
        have : xs (k - 1 - (i + 1)) (by omega) = xs (k - 1 - i) (by omega) + δ := by omega
        rw [this, hprev]; ring
    refine hfree ⟨xs (k - 1) (by omega), δ, hδ_pos, fun i hi => ?_⟩
    rw [← hrev i hi]; exact hxsS (k - 1 - i) (by omega)

lemma ap4_sum_eq_card_of_free {p : ℕ} [Fact p.Prime] {E : Finset (ZMod p)}
    (hfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E) :
    (∑ x : ZMod p, ∑ d : ZMod p,
      (if x ∈ E then (1 : ℝ) else 0) * (if x + d ∈ E then 1 else 0) *
        (if x + 2 * d ∈ E then 1 else 0) * (if x + 3 * d ∈ E then 1 else 0)) =
      (E.card : ℝ) := by
  have hinner (x : ZMod p) :
      (∑ d : ZMod p,
        (if x ∈ E then (1 : ℝ) else 0) * (if x + d ∈ E then 1 else 0) *
          (if x + 2 * d ∈ E then 1 else 0) * (if x + 3 * d ∈ E then 1 else 0)) =
        if x ∈ E then 1 else 0 := by
    have hterm (d : ZMod p) :
        (if x ∈ E then (1 : ℝ) else 0) * (if x + d ∈ E then 1 else 0) *
          (if x + 2 * d ∈ E then 1 else 0) * (if x + 3 * d ∈ E then 1 else 0) =
          if d = 0 then (if x ∈ E then (1 : ℝ) else 0) else 0 := by
      by_cases hd : d = 0
      · subst hd
        by_cases hx : x ∈ E <;> simp [hx]
      · simp only [if_neg hd]
        by_cases hx0 : x ∈ E
        · by_cases hx1 : x + d ∈ E
          · by_cases hx2 : x + 2 * d ∈ E
            · by_cases hx3 : x + 3 * d ∈ E
              · exfalso
                refine hfree ⟨x, d, hd, fun i hi => ?_⟩
                rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
                · simpa using hx0
                · simpa using hx1
                · simpa [show ((2 : ℕ) : ZMod p) = 2 by norm_num] using hx2
                · simpa [show ((3 : ℕ) : ZMod p) = 3 by norm_num] using hx3
              · simp [hx3]
            · simp [hx2]
          · simp [hx1]
        · simp [hx0]
    simp_rw [hterm]
    simp
  simp_rw [hinner]
  have hfilt : (∑ x : ZMod p, if x ∈ E then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun x : ZMod p => x ∈ E)).card : ℝ) := by
    simp
  rw [hfilt]
  have heq : Finset.univ.filter (fun x : ZMod p => x ∈ E) = E := by
    ext x; simp
  rw [heq]

lemma log_pow12_lt_nat :
    ∀ᶠ N : ℕ in atTop, 200000 * Real.log (N : ℝ) ^ 12 < (N : ℝ) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (3 : ℕ),
    hlog.eventually (eventually_gt_atTop (200000 * (13 : ℝ) ^ 13))] with N hN3 hlogB
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let u : ℝ := Real.log (N : ℝ) / 13
  have hu_gt : 200000 * (13 : ℝ) ^ 12 < u := by dsimp [u]; linarith
  have hu_pos : 0 < u := by linarith [show (0 : ℝ) < 200000 * (13 : ℝ) ^ 12 by positivity]
  have hmul : 200000 * Real.log (N : ℝ) ^ 12 < u ^ 13 := by
    have h12 : 200000 * Real.log (N : ℝ) ^ 12 = (200000 * (13 : ℝ) ^ 12) * u ^ 12 := by
      dsimp [u]; ring
    rw [h12, show u ^ 13 = u * u ^ 12 by ring]
    exact mul_lt_mul_of_pos_right hu_gt (pow_pos hu_pos 12)
  have hu_exp : u < Real.exp u := by linarith [Real.add_one_le_exp u]
  have hpow_exp : u ^ 13 < Real.exp u ^ 13 :=
    pow_lt_pow_left₀ hu_exp hu_pos.le (by decide : 13 ≠ 0)
  have hexp_eq : Real.exp u ^ 13 = (N : ℝ) := by
    rw [← Real.exp_nat_mul]
    have hmul13 : ((13 : ℕ) : ℝ) * u = Real.log (N : ℝ) := by dsimp [u]; push_cast; ring
    rw [hmul13, Real.exp_log hNpos]
  linarith

/-- Generalized von Neumann U^3 counting inequality for 4-term progressions on ZMod p. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ E : Finset (ZMod p),
    let α : ℝ := (E.card : ℝ) / (p : ℝ)
    let ind : ZMod p → ℝ := fun x => if x ∈ E then (1 : ℝ) else 0
    let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    ((∑ x : ZMod p, ∑ d : ZMod p, ind x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d)) -
      α ^ 4 * (p : ℝ) ^ 2) ^ 8 ≤
      (15 : ℝ) ^ 8 * (p : ℝ) ^ 12 *
        (∑ x : ZMod p, ∑ u1 : ZMod p, ∑ u2 : ZMod p, ∑ u3 : ZMod p,
          f x * f (x + u1) * f (x + u2) * f (x + u3) *
            f (x + u1 + u2) * f (x + u1 + u3) * f (x + u2 + u3) * f (x + u1 + u2 + u3))

/-- Structured large-U^3 dichotomy at the (log p)^5 density threshold for 4-APs in ZMod p. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
    ∀ E : Finset (ZMod p),
      let α : ℝ := (E.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      C * (p : ℝ) / Real.log (p : ℝ) ^ 5 < (E.card : ℝ) →
      (α ^ 4 / 30) ^ 8 * (p : ℝ) ^ 4 ≤
        (∑ x : ZMod p, ∑ u1 : ZMod p, ∑ u2 : ZMod p, ∑ u3 : ZMod p,
          f x * f (x + u1) * f (x + u2) * f (x + u3) *
            f (x + u1 + u2) * f (x + u1 + u3) * f (x + u2 + u3) * f (x + u1 + u2 + u3)) →
      ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1.H1 := by
  intro hvn hinv
  obtain ⟨C, hC, hP_inv⟩ := hinv
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp hP_inv
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (max P₀ 4),
    hlog_top.eventually (eventually_gt_atTop (max 2 (64 * C))),
    log_pow12_lt_nat] with N hN hlogN hlog12
  have hNP : P₀ ≤ N := (le_max_left _ _).trans hN
  have hN4 : 4 ≤ N := (le_max_right _ _).trans hN
  have hlog2 : 2 < Real.log (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hlogN
  have hlogC : 64 * C < Real.log (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hlogN
  by_contra! hge
  obtain ⟨S, hSsub, hSfree, hScard⟩ := exists_maximizer (by decide : 1 < 4) N
  obtain ⟨p, hp, hp2N, hp4N⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨E, hEcard, hEfree⟩ := cyclic_embed_no_wrap (by decide : 2 ≤ 4) hp hp2N hSsub
    ((apFree_iff (by decide : 1 < 4)).mp hSfree)
  have hp_ge5 : 5 ≤ p := by omega
  have hp_geP₀ : P₀ ≤ p := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hNp : (N : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : N ≤ p)
  have hp4N_R : (p : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast (show p ≤ 4 * N by omega)
  have hlog_le : Real.log (N : ℝ) ≤ Real.log (p : ℝ) := Real.log_le_log hN_pos hNp
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hlogp_pos : 0 < Real.log (p : ℝ) := by linarith
  have hceil_le : ((⌈Real.log (N : ℝ)⌉₊ + 1 : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have hlt : (⌈Real.log (N : ℝ)⌉₊ : ℝ) < Real.log (N : ℝ) + 1 :=
      Nat.ceil_lt_add_one hlog_pos.le
    push_cast; linarith
  have hceil4_le : (((⌈Real.log (N : ℝ)⌉₊ + 1) ^ 4 : ℕ) : ℝ) ≤ 16 * Real.log (N : ℝ) ^ 4 := by
    have h1 : (((⌈Real.log (N : ℝ)⌉₊ + 1 : ℕ) : ℝ)) ^ 4 ≤ (2 * Real.log (N : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hceil_le 4
    have h2 : (((⌈Real.log (N : ℝ)⌉₊ + 1) ^ 4 : ℕ) : ℝ) =
        (((⌈Real.log (N : ℝ)⌉₊ + 1 : ℕ) : ℝ)) ^ 4 := by push_cast; rfl
    rw [h2]
    linarith [show (2 * Real.log (N : ℝ)) ^ 4 = 16 * Real.log (N : ℝ) ^ 4 by ring]
  have hEcard_eq : (E.card : ℝ) = (r 4 N : ℝ) := by exact_mod_cast (hEcard.trans hScard.symm)
  have hE_lb : (N : ℝ) / (16 * Real.log (N : ℝ) ^ 4) ≤ (E.card : ℝ) := by
    rw [hEcard_eq]
    have hpos4 : (0 : ℝ) < (((⌈Real.log (N : ℝ)⌉₊ + 1) ^ 4 : ℕ) : ℝ) := by positivity
    exact (div_le_div_of_nonneg_left hN_pos.le hpos4 hceil4_le).trans hge
  have hE_pos : (0 : ℝ) < (E.card : ℝ) :=
    lt_of_lt_of_le (div_pos hN_pos (by positivity)) hE_lb
  have hE_dense : C * (p : ℝ) / Real.log (p : ℝ) ^ 5 < (E.card : ℝ) := by
    have hlogp_C : 64 * C < Real.log (p : ℝ) := lt_of_lt_of_le hlogC hlog_le
    have hpow4_le : Real.log (N : ℝ) ^ 4 ≤ Real.log (p : ℝ) ^ 4 :=
      pow_le_pow_left₀ hlog_pos.le hlog_le 4
    have hstep1 : C * (p : ℝ) / Real.log (p : ℝ) ^ 5 < (p : ℝ) / (64 * Real.log (p : ℝ) ^ 4) := by
      rw [div_lt_div_iff₀ (pow_pos hlogp_pos 5) (by positivity)]
      have hmul : 64 * C * Real.log (p : ℝ) ^ 4 < Real.log (p : ℝ) ^ 5 := by
        rw [show Real.log (p : ℝ) ^ 5 = Real.log (p : ℝ) * Real.log (p : ℝ) ^ 4 by ring]
        exact mul_lt_mul_of_pos_right hlogp_C (pow_pos hlogp_pos 4)
      nlinarith
    have hstep2 : (p : ℝ) / (64 * Real.log (p : ℝ) ^ 4) ≤ (N : ℝ) / (16 * Real.log (N : ℝ) ^ 4) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hpow4_le (by linarith : (0 : ℝ) ≤ N)]
    exact lt_of_lt_of_le (lt_of_lt_of_le hstep1 hstep2) hE_lb
  let α : ℝ := (E.card : ℝ) / (p : ℝ)
  have hα_pos : 0 < α := div_pos hE_pos hp_pos
  have h_dom : 2 * (E.card : ℝ) < α ^ 4 * (p : ℝ) ^ 2 := by
    have hcube_lb : (N : ℝ) ^ 3 / (4096 * Real.log (N : ℝ) ^ 12) ≤ (E.card : ℝ) ^ 3 := by
      have hp3 := pow_le_pow_left₀ (by positivity) hE_lb 3
      have hrw : ((N : ℝ) / (16 * Real.log (N : ℝ) ^ 4)) ^ 3 =
          (N : ℝ) ^ 3 / (4096 * Real.log (N : ℝ) ^ 12) := by ring
      rwa [hrw] at hp3
    have h2p_ub : 2 * (p : ℝ) ^ 2 ≤ 32 * (N : ℝ) ^ 2 := by nlinarith
    have hsep : 32 * (N : ℝ) ^ 2 < (N : ℝ) ^ 3 / (4096 * Real.log (N : ℝ) ^ 12) := by
      rw [lt_div_iff₀ (by positivity)]
      have h131 : 131072 * Real.log (N : ℝ) ^ 12 < (N : ℝ) := by
        have hnn : 0 ≤ Real.log (N : ℝ) ^ 12 := by positivity
        linarith
      nlinarith [sq_pos_of_pos hN_pos]
    have h2p_lt_E3 : 2 * (p : ℝ) ^ 2 < (E.card : ℝ) ^ 3 := lt_of_le_of_lt h2p_ub (lt_of_lt_of_le hsep hcube_lb)
    have hmulE : 2 * (E.card : ℝ) * (p : ℝ) ^ 2 < (E.card : ℝ) ^ 4 := by nlinarith
    have hdiv := (div_lt_div_iff_of_pos_right (sq_pos_of_pos hp_pos)).mpr hmulE
    have hsimp_lhs : 2 * (E.card : ℝ) * (p : ℝ) ^ 2 / (p : ℝ) ^ 2 = 2 * (E.card : ℝ) := by
      field_simp [hp_pos.ne']
    have hsimp_rhs : (E.card : ℝ) ^ 4 / (p : ℝ) ^ 2 = α ^ 4 * (p : ℝ) ^ 2 := by
      dsimp [α]; field_simp [hp_pos.ne']
    rwa [hsimp_lhs, hsimp_rhs] at hdiv
  let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
  let U3 : ℝ := ∑ x : ZMod p, ∑ u1 : ZMod p, ∑ u2 : ZMod p, ∑ u3 : ZMod p,
    f x * f (x + u1) * f (x + u2) * f (x + u3) *
      f (x + u1 + u2) * f (x + u1 + u3) * f (x + u2 + u3) * f (x + u1 + u2 + u3)
  by_cases hU : (α ^ 4 / 30) ^ 8 * (p : ℝ) ^ 4 ≤ U3
  · exact hEfree (hP₀ p hp_geP₀ E hE_dense hU)
  · have hU_lt : U3 < (α ^ 4 / 30) ^ 8 * (p : ℝ) ^ 4 := lt_of_not_ge hU
    have hvn_p := hvn p hp_ge5 E
    change ((∑ x : ZMod p, ∑ d : ZMod p,
      (if x ∈ E then (1 : ℝ) else 0) * (if x + d ∈ E then 1 else 0) *
        (if x + 2 * d ∈ E then 1 else 0) * (if x + 3 * d ∈ E then 1 else 0)) -
      α ^ 4 * (p : ℝ) ^ 2) ^ 8 ≤ (15 : ℝ) ^ 8 * (p : ℝ) ^ 12 * U3 at hvn_p
    rw [ap4_sum_eq_card_of_free hEfree] at hvn_p
    have hpos15 : (0 : ℝ) < (15 : ℝ) ^ 8 * (p : ℝ) ^ 12 := by positivity
    have h_ub : ((E.card : ℝ) - α ^ 4 * (p : ℝ) ^ 2) ^ 8 <
        (α ^ 4 * (p : ℝ) ^ 2 / 2) ^ 8 := by
      have hlt := mul_lt_mul_of_pos_left hU_lt hpos15
      have hid : (15 : ℝ) ^ 8 * (p : ℝ) ^ 12 * ((α ^ 4 / 30) ^ 8 * (p : ℝ) ^ 4) =
          (α ^ 4 * (p : ℝ) ^ 2 / 2) ^ 8 := by ring
      linarith
    have hhalf_pos : 0 < α ^ 4 * (p : ℝ) ^ 2 / 2 := by positivity
    have hdiff_gt : α ^ 4 * (p : ℝ) ^ 2 / 2 < α ^ 4 * (p : ℝ) ^ 2 - (E.card : ℝ) := by linarith
    have h_lb : (α ^ 4 * (p : ℝ) ^ 2 / 2) ^ 8 < ((E.card : ℝ) - α ^ 4 * (p : ℝ) ^ 2) ^ 8 := by
      have hpow := pow_lt_pow_left₀ hdiff_gt hhalf_pos.le (by decide : 8 ≠ 0)
      have hev : (α ^ 4 * (p : ℝ) ^ 2 - (E.card : ℝ)) ^ 8 =
          ((E.card : ℝ) - α ^ 4 * (p : ℝ) ^ 2) ^ 8 := by ring
      linarith
    linarith

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H1_R1