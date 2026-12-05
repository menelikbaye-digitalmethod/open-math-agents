import OMAStatements.S_oeis_a309846
import Mathlib
open Finset Polynomial

open OMA.S_oeis_a309846

namespace OMA.S_oeis_a309846.Proof

private noncomputable def polyOfSet (n : ℕ) (S : Finset ℕ) : Polynomial ℤ :=
  Polynomial.X ^ n + ∑ i ∈ S, Polynomial.X ^ i

private lemma polyOfSet_coeff {n : ℕ} {S : Finset ℕ} (_hS : S ⊆ range n) {j : ℕ}
    (hj : j < n) : (polyOfSet n S).coeff j = if j ∈ S then 1 else 0 := by
  unfold polyOfSet
  rw [coeff_add, coeff_X_pow, if_neg (by omega), zero_add,
    finsetSum_coeff]
  have hterm : ∀ i ∈ S, (Polynomial.X ^ i : Polynomial ℤ).coeff j = if j = i then 1 else 0 :=
    fun i _ => by rw [coeff_X_pow]
  rw [sum_congr rfl hterm]
  by_cases hjS : j ∈ S
  · rw [if_pos hjS, sum_eq_single j]
    · simp
    · intro b _ hbj; rw [if_neg hbj.symm]
    · intro hnot; exact absurd hjS hnot
  · rw [if_neg hjS]
    refine sum_eq_zero fun b hb => ?_
    rw [if_neg]
    intro heq
    exact hjS (heq ▸ hb)

private lemma polyOfSet_injOn (n : ℕ) :
    Set.InjOn (polyOfSet n) ((range n).powerset : Set (Finset ℕ)) := by
  intro S₁ hS₁ S₂ hS₂ heq
  rw [mem_coe, mem_powerset] at hS₁ hS₂
  ext j
  by_cases hj : j < n
  · have h1 := polyOfSet_coeff hS₁ hj
    have h2 := polyOfSet_coeff hS₂ hj
    rw [heq] at h1
    rw [h1] at h2
    by_cases hj1 : j ∈ S₁ <;> by_cases hj2 : j ∈ S₂ <;> simp [hj1, hj2] at h2 ⊢
  · constructor
    · intro h; exact absurd (mem_range.mp (hS₁ h)) hj
    · intro h; exact absurd (mem_range.mp (hS₂ h)) hj

private lemma polyOfSet_eval (n : ℕ) (S : Finset ℕ) (k : ℤ) :
    (polyOfSet n S).eval k = k ^ n + ∑ i ∈ S, k ^ i := by
  unfold polyOfSet
  rw [eval_add, eval_pow, eval_X, eval_finsetSum]
  congr 1
  exact sum_congr rfl fun i _ => by rw [eval_pow, eval_X]

private lemma dvd_four_iff {n : ℕ} (hn : 1 ≤ n) {S : Finset ℕ} (hS : S ⊆ range n) :
    (∀ k : ℤ, (4 : ℤ) ∣ (polyOfSet n S).eval k) ↔
    0 ∉ S ∧ 1 ∉ S ∧
      (((S.filter (fun i => i % 2 = 0)).card + (if n % 2 = 0 then 1 else 0)) % 4 = 0 ∧
       ((S.filter (fun i => i % 2 = 1)).card + (if n % 2 = 1 then 1 else 0)) % 4 = 0 ∨
       ((S.filter (fun i => i % 2 = 0)).card + (if n % 2 = 0 then 1 else 0)) % 4 = 2 ∧
       ((S.filter (fun i => i % 2 = 1)).card + (if n % 2 = 1 then 1 else 0)) % 4 = 2) := by
  set E := (S.filter (fun i => i % 2 = 0)).card + (if n % 2 = 0 then 1 else 0)
  set O := (S.filter (fun i => i % 2 = 1)).card + (if n % 2 = 1 then 1 else 0)
  have hS_split : S = S.filter (fun i => i % 2 = 0) ∪ S.filter (fun i => i % 2 = 1) := by
    ext i; simp only [mem_union, mem_filter]
    have : i % 2 = 0 ∨ i % 2 = 1 := by omega
    tauto
  have hS_disj : Disjoint (S.filter (fun i => i % 2 = 0)) (S.filter (fun i => i % 2 = 1)) := by
    rw [disjoint_left]
    intro i h0 h1
    have := (mem_filter.mp h0).2
    have := (mem_filter.mp h1).2
    omega
  have heval1 : (polyOfSet n S).eval 1 = (E : ℤ) + (O : ℤ) := by
    rw [polyOfSet_eval]
    simp only [one_pow, sum_const, nsmul_eq_mul, mul_one]
    have hcard : S.card = (S.filter (fun i => i % 2 = 0)).card +
        (S.filter (fun i => i % 2 = 1)).card := by
      conv_lhs => rw [hS_split]
      exact card_union_of_disjoint hS_disj
    have hn_par : (1 : ℕ) = (if n % 2 = 0 then 1 else 0) + (if n % 2 = 1 then 1 else 0) := by
      split_ifs <;> omega
    have : 1 + S.card = E + O := by omega
    exact_mod_cast this
  have heval_neg1 : (polyOfSet n S).eval (-1) = (E : ℤ) - (O : ℤ) := by
    rw [polyOfSet_eval]
    have hsum : (∑ i ∈ S, (-1 : ℤ) ^ i) =
        ((S.filter (fun i => i % 2 = 0)).card : ℤ) - ((S.filter (fun i => i % 2 = 1)).card : ℤ) := by
      conv_lhs => rw [hS_split]
      rw [sum_union hS_disj]
      have h0 : ∑ i ∈ S.filter (fun i => i % 2 = 0), (-1 : ℤ) ^ i =
          ((S.filter (fun i => i % 2 = 0)).card : ℤ) := by
        have ht : ∀ i ∈ S.filter (fun i => i % 2 = 0), (-1 : ℤ) ^ i = 1 := by
          intro i hi
          have hev : Even i := Nat.even_iff.mpr (mem_filter.mp hi).2
          exact hev.neg_one_pow
        rw [sum_congr rfl ht, sum_const, nsmul_eq_mul, mul_one]
      have h1 : ∑ i ∈ S.filter (fun i => i % 2 = 1), (-1 : ℤ) ^ i =
          -((S.filter (fun i => i % 2 = 1)).card : ℤ) := by
        have ht : ∀ i ∈ S.filter (fun i => i % 2 = 1), (-1 : ℤ) ^ i = -1 := by
          intro i hi
          have hodd : Odd i := Nat.odd_iff.mpr (mem_filter.mp hi).2
          exact hodd.neg_one_pow
        rw [sum_congr rfl ht, sum_const, nsmul_eq_mul]
        ring
      rw [h0, h1]; ring
    rw [hsum]
    by_cases hn0 : n % 2 = 0
    · have hpow : (-1 : ℤ) ^ n = 1 := (Nat.even_iff.mpr hn0).neg_one_pow
      rw [hpow]; dsimp only [E, O]; rw [if_pos hn0, if_neg (by omega)]
      push_cast; ring
    · have hn1 : n % 2 = 1 := by omega
      have hpow : (-1 : ℤ) ^ n = -1 := (Nat.odd_iff.mpr hn1).neg_one_pow
      rw [hpow]; dsimp only [E, O]; rw [if_neg hn0, if_pos hn1]; push_cast; ring
  constructor
  · intro hall
    have h0_dvd := hall 0
    rw [polyOfSet_eval, zero_pow (by omega), zero_add] at h0_dvd
    have hsum0 : (∑ i ∈ S, (0 : ℤ) ^ i) = if 0 ∈ S then 1 else 0 := by
      have ht : ∀ i ∈ S, (0 : ℤ) ^ i = if i = 0 then 1 else 0 := by
        intro i _
        cases i with
        | zero => simp
        | succ m => simp
      rw [sum_congr rfl ht, sum_ite_eq']
    rw [hsum0] at h0_dvd
    have h0not : 0 ∉ S := by
      intro h0
      rw [if_pos h0] at h0_dvd
      omega
    have h2_dvd := hall 2
    rw [polyOfSet_eval] at h2_dvd
    have h1not : 1 ∉ S := by
      intro h1
      have h1lt : 1 < n := mem_range.mp (hS h1)
      have h2n : (4 : ℤ) ∣ (2 : ℤ) ^ n := by
        obtain ⟨r, rfl⟩ : ∃ r, n = r + 2 := ⟨n - 2, by omega⟩
        exact ⟨2 ^ r, by ring⟩
      have h2sum : (∑ i ∈ S, (2 : ℤ) ^ i) = 2 + ∑ i ∈ S.erase 1, (2 : ℤ) ^ i := by
        rw [← add_sum_erase S _ h1, pow_one]
      have h4er : (4 : ℤ) ∣ ∑ i ∈ S.erase 1, (2 : ℤ) ^ i := by
        refine dvd_sum fun i hi => ?_
        have hi1 : i ≠ 1 := (mem_erase.mp hi).1
        have hiS : i ∈ S := (mem_erase.mp hi).2
        have hi0 : i ≠ 0 := fun h => h0not (h ▸ hiS)
        obtain ⟨r, rfl⟩ : ∃ r, i = r + 2 := ⟨i - 2, by omega⟩
        exact ⟨2 ^ r, by ring⟩
      rw [h2sum] at h2_dvd
      obtain ⟨u, hu⟩ := h2_dvd
      obtain ⟨v, hv⟩ := h2n
      obtain ⟨w, hw⟩ := h4er
      omega
    have h1_dvd := hall 1
    have hm1_dvd := hall (-1)
    rw [heval1] at h1_dvd
    rw [heval_neg1] at hm1_dvd
    obtain ⟨u, hu⟩ := h1_dvd
    obtain ⟨v, hv⟩ := hm1_dvd
    refine ⟨h0not, h1not, ?_⟩
    omega
  · rintro ⟨h0not, h1not, hEO⟩ k
    have hpow_ge2 : ∀ i ∈ S, 2 ≤ i := by
      intro i hi
      have hi0 : i ≠ 0 := fun h => h0not (h ▸ hi)
      have hi1 : i ≠ 1 := fun h => h1not (h ▸ hi)
      omega
    have hk_mod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    have key13 : ∀ x : ℤ, (4 : ℤ) ∣ (polyOfSet n S).eval x → (4 : ℤ) ∣ k - x →
        (4 : ℤ) ∣ (polyOfSet n S).eval k := by
      intro x hx hk
      obtain ⟨u, hu⟩ := hx
      obtain ⟨v, hv⟩ := hk.trans (sub_dvd_eval_sub k x (polyOfSet n S))
      exact ⟨u + v, by linarith⟩
    have key : (2 : ℤ) ∣ k → (4 : ℤ) ∣ (polyOfSet n S).eval k := by
      intro hk2
      have h4pow : ∀ j : ℕ, 2 ≤ j → (4 : ℤ) ∣ k ^ j := by
        intro j hj
        obtain ⟨r, rfl⟩ : ∃ r, j = r + 2 := ⟨j - 2, by omega⟩
        obtain ⟨t, rfl⟩ := hk2
        exact ⟨t ^ 2 * (2 * t) ^ r, by ring⟩
      rw [polyOfSet_eval]
      have hn2 : 2 ≤ n := by
        by_contra hlt
        have hn1 : n = 1 := by omega
        subst hn1
        have hS0 : S = ∅ := by
          ext i; simp only [notMem_empty, iff_false]
          intro hi
          have := mem_range.mp (hS hi)
          have := hpow_ge2 i hi
          omega
        subst hS0
        simp [E, O] at hEO
      exact dvd_add (h4pow n hn2) (dvd_sum fun i hi => h4pow i (hpow_ge2 i hi))
    rcases hk_mod with h0 | h1 | h2 | h3
    · exact key ⟨2 * (k / 4), by omega⟩
    · refine key13 1 ?_ ⟨k / 4, by omega⟩
      rw [heval1]; rcases hEO with ⟨hE, hO⟩ | ⟨hE, hO⟩ <;> omega
    · exact key ⟨2 * (k / 4) + 1, by omega⟩
    · refine key13 (-1) ?_ ⟨k / 4 + 1, by omega⟩
      rw [heval_neg1]; rcases hEO with ⟨hE, hO⟩ | ⟨hE, hO⟩ <;> omega

/-- Number of subsets of a finset of size `m` whose cardinality is `r (mod 4)`. -/
private def cntMod4 (m r : ℕ) : ℕ :=
  ((range m).powerset.filter (fun S => S.card % 4 = r)).card

private lemma cntMod4_of_card {s : Finset ℕ} {m : ℕ} (hs : s.card = m) (r : ℕ) :
    (s.powerset.filter (fun T => T.card % 4 = r)).card = cntMod4 m r := by
  unfold cntMod4
  let e : ↥s ≃ ↥(range m) :=
    equivOfCardEq (show s.card = (range m).card by rw [hs, card_range])
  let mapSet : Finset ℕ → Finset ℕ := fun T =>
    (s.attach.filter (fun x => x.1 ∈ T)).image (fun x => (e x).1)
  let invSet : Finset ℕ → Finset ℕ := fun U =>
    ((range m).attach.filter (fun y => y.1 ∈ U)).image (fun y => (e.symm y).1)
  refine card_nbij' mapSet invSet ?_ ?_ ?_ ?_
  · intro T hT
    simp only [mem_coe, mem_filter, mem_powerset] at hT ⊢
    refine ⟨?_, ?_⟩
    · intro y hy
      rcases mem_image.mp hy with ⟨x, _, rfl⟩
      exact (e x).2
    · have hcard : (mapSet T).card = T.card := by
        unfold mapSet
        rw [card_image_of_injective]
        · have hsub : (s.attach.filter (fun x => x.1 ∈ T)).image Subtype.val = T := by
            ext z; simp only [mem_image, mem_filter, mem_attach, true_and,
              Subtype.exists, exists_and_right, exists_eq_right]
            exact ⟨fun ⟨_, hz⟩ => hz, fun hz => ⟨hT.1 hz, hz⟩⟩
          conv_rhs => rw [← hsub]
          exact (card_image_of_injective _ Subtype.val_injective).symm
        · intro x₁ x₂ heq; exact e.injective (Subtype.ext heq)
      rw [hcard]; exact hT.2
  · intro U hU
    simp only [mem_coe, mem_filter, mem_powerset] at hU ⊢
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases mem_image.mp hx with ⟨y, _, rfl⟩
      exact (e.symm y).2
    · have hcard : (invSet U).card = U.card := by
        unfold invSet
        rw [card_image_of_injective]
        · have hsub : ((range m).attach.filter (fun y => y.1 ∈ U)).image Subtype.val = U := by
            ext z; simp only [mem_image, mem_filter, mem_attach, true_and,
              Subtype.exists, exists_and_right, exists_eq_right]
            exact ⟨fun ⟨_, hz⟩ => hz, fun hz => ⟨hU.1 hz, hz⟩⟩
          conv_rhs => rw [← hsub]
          exact (card_image_of_injective _ Subtype.val_injective).symm
        · intro y₁ y₂ heq; exact e.symm.injective (Subtype.ext heq)
      rw [hcard]; exact hU.2
  · intro T hT
    simp only [mem_coe, mem_filter, mem_powerset] at hT
    ext z
    simp only [invSet, mapSet, mem_image, mem_filter, mem_attach, true_and,
      Subtype.exists]
    constructor
    · rintro ⟨y, hy, ⟨x, hx, hxT, hxy⟩, rfl⟩
      have hy_eq : (⟨y, hy⟩ : ↥(range m)) = e ⟨x, hx⟩ := Subtype.ext hxy.symm
      rw [hy_eq, Equiv.symm_apply_apply]
      exact hxT
    · intro hz
      have hzs : z ∈ s := hT.1 hz
      refine ⟨(e ⟨z, hzs⟩).1, (e ⟨z, hzs⟩).2, ⟨z, hzs, hz, rfl⟩, ?_⟩
      simp
  · intro U hU
    simp only [mem_coe, mem_filter, mem_powerset] at hU
    ext z
    simp only [invSet, mapSet, mem_image, mem_filter, mem_attach, true_and,
      Subtype.exists]
    constructor
    · rintro ⟨x, hx, ⟨y, hy, hyU, hyx⟩, rfl⟩
      have hx_eq : (⟨x, hx⟩ : ↥s) = e.symm ⟨y, hy⟩ := Subtype.ext hyx.symm
      rw [hx_eq, Equiv.apply_symm_apply]
      exact hyU
    · intro hz
      have hzm : z ∈ range m := hU.1 hz
      refine ⟨(e.symm ⟨z, hzm⟩).1, (e.symm ⟨z, hzm⟩).2, ⟨z, hzm, hz, rfl⟩, ?_⟩
      simp

private lemma cntMod4_succ (m r : ℕ) (hr : r < 4) :
    cntMod4 (m + 1) r = cntMod4 m r + cntMod4 m ((r + 3) % 4) := by
  unfold cntMod4
  set S := (range (m + 1)).powerset.filter (fun T => T.card % 4 = r)
  set S0 := S.filter (fun T => m ∉ T)
  set S1 := S.filter (fun T => m ∈ T)
  have hsplit : S.card = S0.card + S1.card := by
    rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h0 h1 => h0 h1)]
    congr 1; ext T; simp only [mem_union, mem_filter]; tauto
  rw [hsplit]
  have hS0 : S0.card = ((range m).powerset.filter (fun T => T.card % 4 = r)).card := by
    congr 1
    ext T
    simp only [S0, S, mem_filter, mem_powerset, subset_iff, mem_range]
    constructor
    · rintro ⟨⟨hsub, hcard⟩, hnot⟩
      exact ⟨fun x hx => by have := hsub hx; have hxm : x ≠ m := fun h => hnot (h ▸ hx); omega, hcard⟩
    · rintro ⟨hsub, hcard⟩
      exact ⟨⟨fun x hx => by have := hsub hx; omega, hcard⟩, fun hm => by have := hsub hm; omega⟩
  have hS1 : S1.card =
      ((range m).powerset.filter (fun T => T.card % 4 = (r + 3) % 4)).card := by
    refine card_nbij' (fun T => T.erase m) (fun U => insert m U) ?_ ?_ ?_ ?_
    · intro T hT
      simp only [mem_coe, S1, S, mem_filter, mem_powerset,
        subset_iff, mem_range] at hT ⊢
      refine ⟨fun x hx => ?_, ?_⟩
      · have hxm := (mem_erase.mp hx).1
        have hxT := (mem_erase.mp hx).2
        have := hT.1.1 hxT; omega
      · have hc := card_erase_of_mem hT.2
        have hpos : 1 ≤ T.card := card_pos.mpr ⟨m, hT.2⟩
        omega
    · intro U hU
      simp only [mem_coe, S1, S, mem_filter, mem_powerset,
        subset_iff, mem_range] at hU ⊢
      have hnot : m ∉ U := fun hm => by have := hU.1 hm; omega
      refine ⟨⟨fun x hx => ?_, ?_⟩, mem_insert_self m U⟩
      · rcases mem_insert.mp hx with rfl | hxU
        · omega
        · have := hU.1 hxU; omega
      · rw [card_insert_of_notMem hnot]; omega
    · intro T hT
      simp only [mem_coe, S1, S, mem_filter] at hT
      exact insert_erase hT.2
    · intro U hU
      simp only [mem_coe, mem_filter, mem_powerset,
        subset_iff, mem_range] at hU
      have hnot : m ∉ U := fun hm => by have := hU.1 hm; omega
      exact erase_insert hnot
  rw [hS0, hS1]

private def Aseq (m : ℕ) : ℤ := (cntMod4 m 0 : ℤ) - (cntMod4 m 2 : ℤ)
private def Bseq (m : ℕ) : ℤ := (cntMod4 m 1 : ℤ) - (cntMod4 m 3 : ℤ)

private lemma cntMod4_zero_vals :
    cntMod4 0 0 = 1 ∧ cntMod4 0 1 = 0 ∧ cntMod4 0 2 = 0 ∧ cntMod4 0 3 = 0 := by
  decide

private lemma cntMod4_sums (m : ℕ) (hm : 1 ≤ m) :
    (cntMod4 m 0 : ℤ) + (cntMod4 m 2 : ℤ) = (2 : ℤ) ^ (m - 1) ∧
    (cntMod4 m 1 : ℤ) + (cntMod4 m 3 : ℤ) = (2 : ℤ) ^ (m - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  simp only [Nat.add_sub_cancel]
  induction k with
  | zero =>
    have h1 : cntMod4 1 0 = 1 ∧ cntMod4 1 1 = 1 ∧ cntMod4 1 2 = 0 ∧ cntMod4 1 3 = 0 := by decide
    simp only [zero_add, pow_zero]
    omega
  | succ j ih =>
    have h0 := cntMod4_succ (j + 1) 0 (by decide)
    have h1 := cntMod4_succ (j + 1) 1 (by decide)
    have h2 := cntMod4_succ (j + 1) 2 (by decide)
    have h3 := cntMod4_succ (j + 1) 3 (by decide)
    simp only [Nat.reduceAdd, Nat.reduceMod] at h0 h1 h2 h3
    rw [pow_succ]
    constructor <;> omega

private lemma AB_succ (m : ℕ) :
    Aseq (m + 1) = Aseq m - Bseq m ∧ Bseq (m + 1) = Aseq m + Bseq m := by
  unfold Aseq Bseq
  have h0 := cntMod4_succ m 0 (by decide)
  have h1 := cntMod4_succ m 1 (by decide)
  have h2 := cntMod4_succ m 2 (by decide)
  have h3 := cntMod4_succ m 3 (by decide)
  simp only [Nat.reduceAdd, Nat.reduceMod] at h0 h1 h2 h3
  constructor <;> omega

private lemma AB_add_four (m : ℕ) :
    Aseq (m + 4) = -4 * Aseq m ∧ Bseq (m + 4) = -4 * Bseq m := by
  have h1 := AB_succ m
  have h2 := AB_succ (m + 1)
  have h3 := AB_succ (m + 2)
  have h4 := AB_succ (m + 3)
  constructor <;> linarith

private lemma AB_four_mul (q r : ℕ) :
    Aseq (4 * q + r) = (-4 : ℤ) ^ q * Aseq r ∧ Bseq (4 * q + r) = (-4 : ℤ) ^ q * Bseq r := by
  induction q with
  | zero => simp
  | succ j ih =>
    have hstep : 4 * (j + 1) + r = (4 * j + r) + 4 := by omega
    rw [hstep, pow_succ]
    have h4 := AB_add_four (4 * j + r)
    constructor
    · linear_combination h4.1 + (-4) * ih.1
    · linear_combination h4.2 + (-4) * ih.2

private lemma AB_base :
    Aseq 0 = 1 ∧ Bseq 0 = 0 ∧
    Aseq 1 = 1 ∧ Bseq 1 = 1 ∧
    Aseq 2 = 0 ∧ Bseq 2 = 2 ∧
    Aseq 3 = -2 ∧ Bseq 3 = 2 ∧
    Aseq 4 = -4 ∧ Bseq 4 = 0 := by
  decide

private lemma a_eq_card_subsets (n : ℕ) (hn : 2 ≤ n) :
    a n =
      if n % 2 = 0 then
        cntMod4 (n / 2 - 1) 3 * cntMod4 (n / 2 - 1) 0 +
        cntMod4 (n / 2 - 1) 1 * cntMod4 (n / 2 - 1) 2
      else
        cntMod4 (n / 2) 0 * cntMod4 (n / 2 - 1) 3 +
        cntMod4 (n / 2) 2 * cntMod4 (n / 2 - 1) 1 := by
  classical
  unfold a zeroOnePolys
  set valid := (range n).powerset.filter (fun S => ∀ k : ℤ, (4 : ℤ) ∣ (polyOfSet n S).eval k)
  have hcard_poly :
      (((range n).powerset.image (polyOfSet n)).filter
        (fun f => ∀ k : ℤ, (4 : ℤ) ∣ f.eval k)).card = valid.card := by
    rw [filter_image]
    exact card_image_of_injOn ((polyOfSet_injOn n).mono (filter_subset _ _))
  have ha_eq :
      ((image (fun S => Polynomial.X ^ n + ∑ i ∈ S, Polynomial.X ^ i)
        (range n).powerset).filter (fun f => ∀ k : ℤ, (4 : ℤ) ∣ f.eval k)).card =
      valid.card := hcard_poly
  trans valid.card
  · convert ha_eq
  set Eset := (Finset.Ico 2 n).filter (fun i => i % 2 = 0)
  set Oset := (Finset.Ico 2 n).filter (fun i => i % 2 = 1)
  have hcnt : ∀ r : ℕ, r < 2 → ∀ m : ℕ, 2 ≤ m →
      ((Finset.Ico 2 m).filter (fun i => i % 2 = r)).card = (m + 1 - r) / 2 - 1 := by
    intro r hr m hm
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk1 : k = 1
      · subst hk1; interval_cases r <;> decide
      · have hkge : 2 ≤ k := by omega
        have hsplit : Finset.Ico 2 (k + 1) = insert k (Finset.Ico 2 k) := by
          ext x; simp only [mem_Ico, mem_insert]; omega
        have hnot : k ∉ Finset.Ico 2 k := by simp
        rw [hsplit, filter_insert]
        by_cases hkr : k % 2 = r
        · rw [if_pos hkr, card_insert_of_notMem (fun hk => hnot (mem_filter.mp hk).1), ih hkge]
          interval_cases r <;> omega
        · rw [if_neg hkr, ih hkge]
          interval_cases r <;> omega
  have hEcard : Eset.card = if n % 2 = 0 then n / 2 - 1 else n / 2 := by
    rw [hcnt 0 (by decide) n hn]; split_ifs <;> omega
  have hOcard : Oset.card = n / 2 - 1 := by
    rw [hcnt 1 (by decide) n hn]; omega

  have hdisjEO : Disjoint Eset Oset := by
    rw [disjoint_left]
    intro x hxE hxO
    have := (mem_filter.mp hxE).2
    have := (mem_filter.mp hxO).2
    omega
  have hunionEO : Eset ∪ Oset = Finset.Ico 2 n := by
    ext x; simp only [Eset, Oset, mem_union, mem_filter]
    have : x % 2 = 0 ∨ x % 2 = 1 := by omega
    tauto
  set rE1 := if n % 2 = 0 then 3 else 0
  set rO1 := if n % 2 = 0 then 0 else 3
  set rE2 := if n % 2 = 0 then 1 else 2
  set rO2 := if n % 2 = 0 then 2 else 1
  set P1 := (Eset.powerset.filter (fun A => A.card % 4 = rE1)) ×ˢ
      (Oset.powerset.filter (fun B => B.card % 4 = rO1))
  set P2 := (Eset.powerset.filter (fun A => A.card % 4 = rE2)) ×ˢ
      (Oset.powerset.filter (fun B => B.card % 4 = rO2))
  have hdisjP : Disjoint P1 P2 := by
    rw [disjoint_left]
    rintro ⟨A, B⟩ h1 h2
    simp only [P1, P2, mem_product, mem_filter] at h1 h2
    dsimp only [rE1, rE2] at h1 h2
    split_ifs at h1 h2 <;> omega
  have hbij : valid.card = (P1 ∪ P2).card := by
    refine card_nbij'
      (fun S => (S.filter (fun i => i % 2 = 0), S.filter (fun i => i % 2 = 1)))
      (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [mem_coe, valid, mem_filter, mem_powerset] at hS
      have hcond := (dvd_four_iff (by omega) hS.1).mp hS.2
      have hsubIco : S ⊆ Finset.Ico 2 n := by
        intro i hi
        have hlt := mem_range.mp (hS.1 hi)
        have h0 : i ≠ 0 := fun h => hcond.1 (h ▸ hi)
        have h1 : i ≠ 1 := fun h => hcond.2.1 (h ▸ hi)
        exact mem_Ico.mpr ⟨by omega, hlt⟩
      have hsubE : S.filter (fun i => i % 2 = 0) ⊆ Eset :=
        filter_subset_filter _ hsubIco
      have hsubO : S.filter (fun i => i % 2 = 1) ⊆ Oset :=
        filter_subset_filter _ hsubIco
      simp only [mem_coe, mem_union, P1, P2, mem_product, mem_filter,
        mem_powerset]
      rcases hcond.2.2 with ⟨hE, hO⟩ | ⟨hE, hO⟩
      · left
        refine ⟨⟨hsubE, ?_⟩, ⟨hsubO, ?_⟩⟩ <;> (dsimp only [rE1, rO1]; split_ifs at hE hO ⊢ <;> omega)
      · right
        refine ⟨⟨hsubE, ?_⟩, ⟨hsubO, ?_⟩⟩ <;> (dsimp only [rE2, rO2]; split_ifs at hE hO ⊢ <;> omega)
    · rintro ⟨A, B⟩ hp
      simp only [mem_coe, mem_union, P1, P2, mem_product, mem_filter,
        mem_powerset] at hp
      have hAE : A ⊆ Eset := by rcases hp with ⟨⟨h, _⟩, _⟩ | ⟨⟨h, _⟩, _⟩ <;> exact h
      have hBO : B ⊆ Oset := by rcases hp with ⟨_, ⟨h, _⟩⟩ | ⟨_, ⟨h, _⟩⟩ <;> exact h
      have hsub : A ∪ B ⊆ range n := by
        intro i hi
        rcases mem_union.mp hi with hiA | hiB
        · exact mem_range.mpr (mem_Ico.mp (mem_filter.mp (hAE hiA)).1).2
        · exact mem_range.mpr (mem_Ico.mp (mem_filter.mp (hBO hiB)).1).2
      have h0not : 0 ∉ A ∪ B := by
        intro h0
        rcases mem_union.mp h0 with h0A | h0B
        · have := (mem_Ico.mp (mem_filter.mp (hAE h0A)).1).1; omega
        · have := (mem_Ico.mp (mem_filter.mp (hBO h0B)).1).1; omega
      have h1not : 1 ∉ A ∪ B := by
        intro h1
        rcases mem_union.mp h1 with h1A | h1B
        · have := (mem_Ico.mp (mem_filter.mp (hAE h1A)).1).1; omega
        · have := (mem_Ico.mp (mem_filter.mp (hBO h1B)).1).1; omega
      have hfiltE : (A ∪ B).filter (fun i => i % 2 = 0) = A := by
        ext i; simp only [mem_filter, mem_union]
        constructor
        · rintro ⟨hiA | hiB, hmod⟩
          · exact hiA
          · have := (mem_filter.mp (hBO hiB)).2; omega
        · intro hiA; exact ⟨Or.inl hiA, (mem_filter.mp (hAE hiA)).2⟩
      have hfiltO : (A ∪ B).filter (fun i => i % 2 = 1) = B := by
        ext i; simp only [mem_filter, mem_union]
        constructor
        · rintro ⟨hiA | hiB, hmod⟩
          · have := (mem_filter.mp (hAE hiA)).2; omega
          · exact hiB
        · intro hiB; exact ⟨Or.inr hiB, (mem_filter.mp (hBO hiB)).2⟩
      simp only [mem_coe, valid, mem_filter, mem_powerset]
      refine ⟨hsub, (dvd_four_iff (by omega) hsub).mpr ⟨h0not, h1not, ?_⟩⟩
      rw [hfiltE, hfiltO]
      rcases hp with ⟨⟨_, hA⟩, ⟨_, hB⟩⟩ | ⟨⟨_, hA⟩, ⟨_, hB⟩⟩
      · left; dsimp only [rE1, rO1] at hA hB; split_ifs at hA hB ⊢ <;> omega
      · right; dsimp only [rE2, rO2] at hA hB; split_ifs at hA hB ⊢ <;> omega
    · intro S _
      ext i; simp only [mem_union, mem_filter]
      have : i % 2 = 0 ∨ i % 2 = 1 := by omega
      tauto
    · rintro ⟨A, B⟩ hp
      simp only [mem_coe, mem_union, P1, P2, mem_product, mem_filter,
        mem_powerset] at hp
      have hAE : A ⊆ Eset := by rcases hp with ⟨⟨h, _⟩, _⟩ | ⟨⟨h, _⟩, _⟩ <;> exact h
      have hBO : B ⊆ Oset := by rcases hp with ⟨_, ⟨h, _⟩⟩ | ⟨_, ⟨h, _⟩⟩ <;> exact h
      apply Prod.ext
      · ext i; simp only [mem_filter, mem_union]
        constructor
        · rintro ⟨hiA | hiB, hmod⟩
          · exact hiA
          · have := (mem_filter.mp (hBO hiB)).2; omega
        · intro hiA; exact ⟨Or.inl hiA, (mem_filter.mp (hAE hiA)).2⟩
      · ext i; simp only [mem_filter, mem_union]
        constructor
        · rintro ⟨hiA | hiB, hmod⟩
          · have := (mem_filter.mp (hAE hiA)).2; omega
          · exact hiB
        · intro hiB; exact ⟨Or.inr hiB, (mem_filter.mp (hBO hiB)).2⟩
  rw [hbij, card_union_of_disjoint hdisjP]
  simp only [P1, P2, card_product]
  rw [cntMod4_of_card hEcard, cntMod4_of_card hEcard, cntMod4_of_card hOcard, cntMod4_of_card hOcard]
  dsimp only [rE1, rO1, rE2, rO2]
  split_ifs <;> rfl

private lemma a_small : a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0 ∧ a 4 = 0 := by
  have ha1 : a 1 = 0 := by
    classical
    unfold a zeroOnePolys
    have hfilt :
        ((range 1).powerset.image (fun S => Polynomial.X ^ 1 + ∑ i ∈ S, Polynomial.X ^ i)).filter
          (fun f => ∀ k : ℤ, (4 : ℤ) ∣ f.eval k) = ∅ := by
      ext f
      simp only [mem_filter, mem_image, mem_powerset, notMem_empty,
        iff_false, not_and]
      rintro ⟨S, hS, rfl⟩ hall
      have hcond := (dvd_four_iff le_rfl hS).mp hall
      have hS0 : S = ∅ := by
        ext i; simp only [notMem_empty, iff_false]
        intro hi
        have hlt := mem_range.mp (hS hi)
        have : i = 0 := by omega
        exact hcond.1 (this ▸ hi)
      subst hS0
      simp at hcond
    have hcard :
        ((range 1).powerset.image (fun S => Polynomial.X ^ 1 + ∑ i ∈ S, Polynomial.X ^ i) |>.filter
          (fun f => ∀ k : ℤ, (4 : ℤ) ∣ f.eval k)).card = 0 := by
      rw [hfilt, card_empty]
    convert hcard
  have ha2 : a 2 = 0 := by
    rw [a_eq_card_subsets 2 (by omega)]; decide
  have ha3 : a 3 = 0 := by
    rw [a_eq_card_subsets 3 (by omega)]; decide
  have ha4 : a 4 = 0 := by
    rw [a_eq_card_subsets 4 (by omega)]; decide
  exact ⟨ha1, ha2, ha3, ha4⟩

private lemma two_mul_a_even (t : ℕ) (ht : 2 ≤ t) :
    2 * (a (2 * t) : ℤ) = (2 : ℤ) ^ (2 * t - 4) - Aseq (t - 1) * Bseq (t - 1) := by
  have ha := a_eq_card_subsets (2 * t) (by omega)
  have hev : (2 * t) % 2 = 0 := by omega
  have hdiv : 2 * t / 2 = t := by omega
  rw [if_pos hev, hdiv] at ha
  have hs := cntMod4_sums (t - 1) (by omega)
  have hA : Aseq (t - 1) = (cntMod4 (t - 1) 0 : ℤ) - (cntMod4 (t - 1) 2 : ℤ) := rfl
  have hB : Bseq (t - 1) = (cntMod4 (t - 1) 1 : ℤ) - (cntMod4 (t - 1) 3 : ℤ) := rfl
  have hpow : ((2 : ℤ) ^ (t - 1 - 1)) ^ 2 = (2 : ℤ) ^ (2 * t - 4) := by
    rw [← pow_mul]; congr 1; omega
  have haZ : (a (2 * t) : ℤ) =
      (cntMod4 (t - 1) 3 : ℤ) * (cntMod4 (t - 1) 0 : ℤ) +
      (cntMod4 (t - 1) 1 : ℤ) * (cntMod4 (t - 1) 2 : ℤ) := by exact_mod_cast ha
  have h4 : 4 * (a (2 * t) : ℤ) = 2 * ((2 : ℤ) ^ (t - 1 - 1)) ^ 2 - 2 * (Aseq (t - 1) * Bseq (t - 1)) := by
    rw [haZ, hA, hB]
    have hs1 := hs.1
    have hs2 := hs.2
    nlinarith
  linarith

private lemma two_mul_a_odd (t : ℕ) (ht : 2 ≤ t) :
    2 * (a (2 * t + 1) : ℤ) = (2 : ℤ) ^ (2 * t - 3) - Aseq t * Bseq (t - 1) := by
  have ha := a_eq_card_subsets (2 * t + 1) (by omega)
  have hodd : ¬ ((2 * t + 1) % 2 = 0) := by omega
  have hdiv : (2 * t + 1) / 2 = t := by omega
  rw [if_neg hodd, hdiv] at ha
  have hs1 := cntMod4_sums t (by omega)
  have hs2 := cntMod4_sums (t - 1) (by omega)
  have hA : Aseq t = (cntMod4 t 0 : ℤ) - (cntMod4 t 2 : ℤ) := rfl
  have hB : Bseq (t - 1) = (cntMod4 (t - 1) 1 : ℤ) - (cntMod4 (t - 1) 3 : ℤ) := rfl
  have hpow : (2 : ℤ) ^ (t - 1) * (2 : ℤ) ^ (t - 1 - 1) = (2 : ℤ) ^ (2 * t - 3) := by
    rw [← pow_add]; congr 1; omega
  have haZ : (a (2 * t + 1) : ℤ) =
      (cntMod4 t 0 : ℤ) * (cntMod4 (t - 1) 3 : ℤ) +
      (cntMod4 t 2 : ℤ) * (cntMod4 (t - 1) 1 : ℤ) := by exact_mod_cast ha
  have h4 : 4 * (a (2 * t + 1) : ℤ) =
      2 * ((2 : ℤ) ^ (t - 1) * (2 : ℤ) ^ (t - 1 - 1)) - 2 * (Aseq t * Bseq (t - 1)) := by
    rw [haZ, hA, hB]
    have h1 := hs1.1
    have h2 := hs2.2
    nlinarith
  linarith

private lemma main_ge5 (n : ℕ) (hn : 5 ≤ n) :
    a n = 2 ^ (n - 5) ∨
    ∃ k : ℕ, k ≤ n - 5 ∧
      (a n = 2 ^ k * (2 ^ (n - k - 5) + 1) ∨
       a n = 2 ^ k * (2 ^ (n - k - 5) - 1)) := by
  set q := (n - 2) / 8
  set r := (n - 2) % 8
  have hnr : n = 8 * q + r + 2 := by omega
  have hrlt : r < 8 := by omega
  have hbase := AB_base
  have h16 : ∀ j : ℕ, ((-4 : ℤ) ^ j) * ((-4 : ℤ) ^ j) = (2 : ℤ) ^ (4 * j) := by
    intro j
    rw [← mul_pow, show (-4 : ℤ) * (-4 : ℤ) = 2 ^ 4 by norm_num, ← pow_mul]
  have hp2 : ((-4 : ℤ) ^ q * -2) * ((-4 : ℤ) ^ q * 2) = -(2 * (2 : ℤ) ^ (4 * q + 1)) := by
    have hm : ((-4 : ℤ) ^ q * -2) * ((-4 : ℤ) ^ q * 2) =
        -4 * (((-4 : ℤ) ^ q) * ((-4 : ℤ) ^ q)) := by ring
    rw [hm, h16 q]
    have : (2 : ℤ) ^ (4 * q + 1) = 2 * (2 : ℤ) ^ (4 * q) := by rw [pow_succ]; ring
    linarith
  interval_cases r
  · -- n = 8*q + 2, q >= 1
    have hq1 : 1 ≤ q := by omega
    have hn_eq : n = 2 * (4 * q + 1) := by omega
    have h := two_mul_a_even (4 * q + 1) (by omega)
    rw [← hn_eq, show 4 * q + 1 - 1 = 4 * q + 0 by omega] at h
    have hAB := AB_four_mul q 0
    rw [hAB.1, hAB.2, hbase.1, hbase.2.1] at h
    left
    have hZ : (a n : ℤ) = (2 : ℤ) ^ (n - 5) := by
      have hp : (2 : ℤ) ^ (n - 4) = 2 * (2 : ℤ) ^ (n - 5) := by
        rw [← pow_succ']; congr 1; omega
      linarith
    exact_mod_cast hZ
  · -- n = 8*q + 3, q >= 1
    have hq1 : 1 ≤ q := by omega
    have hn_eq : n = 2 * (4 * q + 1) + 1 := by omega
    have h := two_mul_a_odd (4 * q + 1) (by omega)
    rw [← hn_eq, show 4 * q + 1 - 1 = 4 * q + 0 by omega] at h
    have hAB1 := AB_four_mul q 1
    have hAB0 := AB_four_mul q 0
    rw [hAB1.1, hAB0.2, hbase.2.2.1, hbase.2.1] at h
    left
    have hZ : (a n : ℤ) = (2 : ℤ) ^ (n - 5) := by
      have hp : (2 : ℤ) ^ (2 * (4 * q + 1) - 3) = 2 * (2 : ℤ) ^ (n - 5) := by
        rw [← pow_succ']; congr 1; omega
      linarith
    exact_mod_cast hZ
  · -- n = 8*q + 4, q >= 1 -> k = 4*q - 1, minus
    have hq1 : 1 ≤ q := by omega
    have hn_eq : n = 2 * (4 * q + 2) := by omega
    have h := two_mul_a_even (4 * q + 2) (by omega)
    rw [← hn_eq, show 4 * q + 2 - 1 = 4 * q + 1 by omega] at h
    have hAB := AB_four_mul q 1
    rw [hAB.1, hAB.2, hbase.2.2.1, hbase.2.2.2.1] at h
    right
    refine ⟨4 * q - 1, by omega, Or.inr ?_⟩
    have hZ : (a n : ℤ) = (2 : ℤ) ^ (4 * q - 1) * ((2 : ℤ) ^ (n - (4 * q - 1) - 5) - 1) := by
      have hp1 : (2 : ℤ) ^ (n - 4) =
          2 * ((2 : ℤ) ^ (4 * q - 1) * (2 : ℤ) ^ (n - (4 * q - 1) - 5)) := by
        rw [← pow_add, ← pow_succ']; congr 1; omega
      have hp2 : ((-4 : ℤ) ^ q * 1) * ((-4 : ℤ) ^ q * 1) = 2 * (2 : ℤ) ^ (4 * q - 1) := by
        rw [mul_one, h16 q, ← pow_succ']; congr 1; omega
      linarith
    have hge1 : 1 ≤ 2 ^ (n - (4 * q - 1) - 5) := Nat.one_le_pow _ _ (by decide)
    zify [hge1]
    exact hZ
  · -- n = 8*q + 5
    have hn_eq : n = 2 * (4 * q + 2) + 1 := by omega
    have h := two_mul_a_odd (4 * q + 2) (by omega)
    rw [← hn_eq, show 4 * q + 2 - 1 = 4 * q + 1 by omega] at h
    have hAB2 := AB_four_mul q 2
    have hAB1 := AB_four_mul q 1
    rw [hAB2.1, hAB1.2, hbase.2.2.2.2.1, hbase.2.2.2.1] at h
    left
    have hZ : (a n : ℤ) = (2 : ℤ) ^ (n - 5) := by
      have hp : (2 : ℤ) ^ (2 * (4 * q + 2) - 3) = 2 * (2 : ℤ) ^ (n - 5) := by
        rw [← pow_succ']; congr 1; omega
      linarith
    exact_mod_cast hZ
  · -- n = 8*q + 6
    have hn_eq : n = 2 * (4 * q + 3) := by omega
    have h := two_mul_a_even (4 * q + 3) (by omega)
    rw [← hn_eq, show 4 * q + 3 - 1 = 4 * q + 2 by omega] at h
    have hAB := AB_four_mul q 2
    rw [hAB.1, hAB.2, hbase.2.2.2.2.1, hbase.2.2.2.2.2.1] at h
    left
    have hZ : (a n : ℤ) = (2 : ℤ) ^ (n - 5) := by
      have hp : (2 : ℤ) ^ (n - 4) = 2 * (2 : ℤ) ^ (n - 5) := by
        rw [← pow_succ']; congr 1; omega
      linarith
    exact_mod_cast hZ
  · -- n = 8*q + 7 -> k = 4*q + 1, plus
    have hn_eq : n = 2 * (4 * q + 3) + 1 := by omega
    have h := two_mul_a_odd (4 * q + 3) (by omega)
    rw [← hn_eq, show 4 * q + 3 - 1 = 4 * q + 2 by omega] at h
    have hAB3 := AB_four_mul q 3
    have hAB2 := AB_four_mul q 2
    rw [hAB3.1, hAB2.2, hbase.2.2.2.2.2.2.1, hbase.2.2.2.2.2.1] at h
    right
    refine ⟨4 * q + 1, by omega, Or.inl ?_⟩
    have hZ : (a n : ℤ) = (2 : ℤ) ^ (4 * q + 1) * ((2 : ℤ) ^ (n - (4 * q + 1) - 5) + 1) := by
      have hp1 : (2 : ℤ) ^ (2 * (4 * q + 3) - 3) =
          2 * ((2 : ℤ) ^ (4 * q + 1) * (2 : ℤ) ^ (n - (4 * q + 1) - 5)) := by
        rw [← pow_add, ← pow_succ']; congr 1; omega
      linarith
    exact_mod_cast hZ
  · -- n = 8*q + 8 -> k = 4*q + 1, plus
    have hn_eq : n = 2 * (4 * q + 4) := by omega
    have h := two_mul_a_even (4 * q + 4) (by omega)
    rw [← hn_eq, show 4 * q + 4 - 1 = 4 * q + 3 by omega] at h
    have hAB := AB_four_mul q 3
    rw [hAB.1, hAB.2, hbase.2.2.2.2.2.2.1, hbase.2.2.2.2.2.2.2.1] at h
    right
    refine ⟨4 * q + 1, by omega, Or.inl ?_⟩
    have hZ : (a n : ℤ) = (2 : ℤ) ^ (4 * q + 1) * ((2 : ℤ) ^ (n - (4 * q + 1) - 5) + 1) := by
      have hp1 : (2 : ℤ) ^ (n - 4) =
          2 * ((2 : ℤ) ^ (4 * q + 1) * (2 : ℤ) ^ (n - (4 * q + 1) - 5)) := by
        rw [← pow_add, ← pow_succ']; congr 1; omega
      linarith
    exact_mod_cast hZ
  · -- n = 8*q + 9 -> k = 4*q + 2, plus
    have hn_eq : n = 2 * (4 * q + 4) + 1 := by omega
    have h := two_mul_a_odd (4 * q + 4) (by omega)
    rw [← hn_eq, show 4 * q + 4 - 1 = 4 * q + 3 by omega] at h
    have hAB4 := AB_four_mul q 4
    have hAB3 := AB_four_mul q 3
    rw [hAB4.1, hAB3.2, hbase.2.2.2.2.2.2.2.2.1, hbase.2.2.2.2.2.2.2.1] at h
    right
    refine ⟨4 * q + 2, by omega, Or.inl ?_⟩
    have hZ : (a n : ℤ) = (2 : ℤ) ^ (4 * q + 2) * ((2 : ℤ) ^ (n - (4 * q + 2) - 5) + 1) := by
      have hp1 : (2 : ℤ) ^ (2 * (4 * q + 4) - 3) =
          2 * ((2 : ℤ) ^ (4 * q + 2) * (2 : ℤ) ^ (n - (4 * q + 2) - 5)) := by
        rw [← pow_add, ← pow_succ']; congr 1; omega
      have hp2 : ((-4 : ℤ) ^ q * -4) * ((-4 : ℤ) ^ q * 2) = -(2 * (2 : ℤ) ^ (4 * q + 2)) := by
        have hm : ((-4 : ℤ) ^ q * -4) * ((-4 : ℤ) ^ q * 2) =
            -8 * (((-4 : ℤ) ^ q) * ((-4 : ℤ) ^ q)) := by ring
        rw [hm, h16 q]
        have : (2 : ℤ) ^ (4 * q + 2) = 4 * (2 : ℤ) ^ (4 * q) := by rw [pow_add]; ring
        linarith
      linarith
    exact_mod_cast hZ

private lemma main_all (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℚ) = (2 : ℚ) ^ ((n : ℤ) - 5) ∨
    ∃ k : ℤ,
      (a n : ℚ) = (2 : ℚ) ^ k * ((2 : ℚ) ^ ((n : ℤ) - k - 5) + 1) ∨
      (a n : ℚ) = (2 : ℚ) ^ k * ((2 : ℚ) ^ ((n : ℤ) - k - 5) - 1) := by
  by_cases hn5 : 5 ≤ n
  · rcases main_ge5 n hn5 with h | ⟨k, hk, h | h⟩
    · left
      have heq : ((n : ℤ) - 5) = ((n - 5 : ℕ) : ℤ) := by omega
      rw [heq, zpow_natCast]
      exact_mod_cast h
    · right
      refine ⟨(k : ℤ), Or.inl ?_⟩
      have heq : ((n : ℤ) - (k : ℤ) - 5) = ((n - k - 5 : ℕ) : ℤ) := by omega
      rw [heq, zpow_natCast, zpow_natCast]
      exact_mod_cast h
    · right
      refine ⟨(k : ℤ), Or.inr ?_⟩
      have heq : ((n : ℤ) - (k : ℤ) - 5) = ((n - k - 5 : ℕ) : ℤ) := by omega
      have hge1 : 1 ≤ 2 ^ (n - k - 5) := Nat.one_le_pow _ _ (by decide)
      rw [heq, zpow_natCast, zpow_natCast]
      have hQ : (a n : ℚ) = (2 : ℚ) ^ k * ((2 ^ (n - k - 5) - 1 : ℕ) : ℚ) := by
        exact_mod_cast h
      rw [hQ, Nat.cast_sub hge1]
      push_cast
      rfl
  · right
    refine ⟨(n : ℤ) - 5, Or.inr ?_⟩
    have hsub : (n : ℤ) - ((n : ℤ) - 5) - 5 = 0 := by ring
    rw [hsub, zpow_zero, sub_self, mul_zero]
    have hs := a_small
    have h4 : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases h4 with rfl | rfl | rfl | rfl <;> simp [hs]

end OMA.S_oeis_a309846.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a309846.main :=
  ⟨OMA.S_oeis_a309846.Proof.main_ge5, OMA.S_oeis_a309846.Proof.main_all⟩
