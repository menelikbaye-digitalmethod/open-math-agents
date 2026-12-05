import OMAStatements.S_arxiv_2504_17567

open OMA.S_arxiv_2504_17567
open scoped Classical

namespace DisproofArxiv2504

-- =========================================================================
-- Part 1: Laguerre-Turan inequality for real-rooted polynomials
-- =========================================================================

private noncomputable def ltDisc (p : Polynomial ℝ) (t : ℝ) : ℝ :=
  (p.derivative.eval t) ^ 2 - p.eval t * p.derivative.derivative.eval t

private lemma ltDisc_C (a t : ℝ) : ltDisc (Polynomial.C a) t = 0 := by
  simp [ltDisc]

private lemma ltDisc_X_sub_C_mul (r : ℝ) (g : Polynomial ℝ) (t : ℝ) :
    ltDisc ((Polynomial.X - Polynomial.C r) * g) t =
      (g.eval t) ^ 2 + (t - r) ^ 2 * ltDisc g t := by
  unfold ltDisc
  have h1 : ((Polynomial.X - Polynomial.C r) * g).derivative =
      g + (Polynomial.X - Polynomial.C r) * g.derivative := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul]
  have h2 : ((Polynomial.X - Polynomial.C r) * g).derivative.derivative =
      2 * g.derivative + (Polynomial.X - Polynomial.C r) * g.derivative.derivative := by
    rw [h1, Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_X_sub_C, one_mul]
    ring
  rw [h2, h1]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat]
  ring

private lemma laguerre_turan_multiset (s : Multiset ℝ) (t : ℝ) :
    ∀ a : ℝ, 0 ≤ ltDisc (Polynomial.C a * (s.map (fun r => Polynomial.X - Polynomial.C r)).prod) t := by
  induction s using Multiset.induction_on with
  | empty =>
    intro a
    simp [ltDisc_C]
  | cons r s ih =>
    intro a
    have heq : Polynomial.C a * ((r ::ₘ s).map (fun x => Polynomial.X - Polynomial.C x)).prod =
        (Polynomial.X - Polynomial.C r) *
          (Polynomial.C a * (s.map (fun x => Polynomial.X - Polynomial.C x)).prod) := by
      simp only [Multiset.map_cons, Multiset.prod_cons]
      ring
    rw [heq, ltDisc_X_sub_C_mul]
    have hih := ih a
    positivity

private lemma laguerre_turan (f : Polynomial ℝ) (hf : f.Splits) (t : ℝ) :
    0 ≤ (f.derivative.eval t) ^ 2 - f.eval t * f.derivative.derivative.eval t := by
  have heq := hf.eq_prod_roots
  change 0 ≤ ltDisc f t
  rw [heq]
  exact laguerre_turan_multiset f.roots t f.leadingCoeff

-- =========================================================================
-- Part 2: General properties of flats, revPoly, truncHalf, RPoly, invKL
-- =========================================================================

private lemma encard_eq_coe_ncard {α : Type*} {s : Set α} (hs : s.Finite) :
    s.encard = (s.ncard : ℕ∞) := by
  rw [hs.encard_eq_coe_toFinset_card, Set.ncard_eq_toFinset_card s hs]

private lemma coeff_X_pow_mul_eq {R : Type*} [Semiring R] (n : ℕ) (p : Polynomial R) (i : ℕ) :
    (Polynomial.X ^ n * p).coeff i = if n ≤ i then p.coeff (i - n) else 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Polynomial.coeff_X_pow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with h1 h2
  · rfl
  · omega
  · omega
  · rfl

private lemma mem_flats_iff {α : Type*} {M : Matroid α} (hfin : M.Finite) (F : Set α) :
    F ∈ flats M ↔ M.IsFlat F := by
  simp only [flats, hfin, ↓reduceDIte, Finset.mem_filter, Finset.mem_image,
    Finset.mem_powerset]
  constructor
  · rintro ⟨_, hF⟩; exact hF
  · intro hF
    have hFfin : F.Finite := hfin.ground_finite.subset hF.subset_ground
    refine ⟨⟨hFfin.toFinset, ?_, by simp⟩, hF⟩
    intro x hx
    simp only [Set.Finite.mem_toFinset] at hx ⊢
    exact hF.subset_ground hx

private lemma coeff_revPoly (d : ℕ) (p : Polynomial ℤ) (i : ℕ) :
    (revPoly d p).coeff i = if i ≤ d then p.coeff (d - i) else 0 := by
  unfold revPoly
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  by_cases hi : i ≤ d
  · simp [hi, Nat.lt_succ_of_le hi]
  · simp [hi, show ¬ i < d + 1 by omega]

private lemma coeff_truncHalf (d : ℕ) (p : Polynomial ℤ) (i : ℕ) :
    (truncHalf d p).coeff i = if 2 * i < d then p.coeff i else 0 := by
  unfold truncHalf
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  by_cases hi : 2 * i < d
  · have hid : i < d := by omega
    simp [hi, hid]
  · simp [hi]

private noncomputable def RPoly {α : Type*} (M : Matroid α) : Polynomial ℤ :=
  ∑ F ∈ ((flats M).filter (fun F => F ≠ M.E)).attach,
    Polynomial.C ((-1 : ℤ) ^ (rk M - flatRk M F.1) * mobius M F.1 M.E) *
      Polynomial.X ^ (rk M - flatRk M F.1) * invKL (M.restrict F.1)

private lemma RPoly_eq_sum {α : Type*} (M : Matroid α) :
    RPoly M = ∑ F ∈ (flats M).filter (fun F => F ≠ M.E),
      Polynomial.C ((-1 : ℤ) ^ (rk M - flatRk M F) * mobius M F M.E) *
        Polynomial.X ^ (rk M - flatRk M F) * invKL (M.restrict F) := by
  unfold RPoly
  exact Finset.sum_attach _ (fun F =>
    Polynomial.C ((-1 : ℤ) ^ (rk M - flatRk M F) * mobius M F M.E) *
      Polynomial.X ^ (rk M - flatRk M F) * invKL (M.restrict F))

private lemma invKL_of_rk_zero {α : Type*} {M : Matroid α} (hfin : M.Finite) (hrk : rk M = 0) :
    invKL M = 1 := by
  rw [invKL]
  simp [hfin, hrk]

private lemma invKL_eq_truncHalf {α : Type*} {M : Matroid α} (hfin : M.Finite) (hrk : 0 < rk M) :
    invKL M = truncHalf (rk M) (revPoly (rk M) (RPoly M) - RPoly M) := by
  rw [invKL]
  simp [hfin, hrk.ne', RPoly]

private lemma invKL_coeff_ge {α : Type*} {M : Matroid α} (hfin : M.Finite) (hrk : 0 < rk M)
    {i : ℕ} (hi : rk M ≤ 2 * i) : (invKL M).coeff i = 0 := by
  rw [invKL_eq_truncHalf hfin hrk, coeff_truncHalf]
  simp [show ¬ 2 * i < rk M by omega]

private lemma flatRk_le_rk {α : Type*} {M : Matroid α} (hfin : M.Finite) {F : Set α}
    (_hF : F ⊆ M.E) : flatRk M F ≤ rk M := by
  have : M.Finite := hfin
  unfold flatRk rk
  have hle : M.eRk F ≤ M.eRank := M.eRk_le_eRank F
  have htop : M.eRank ≠ ⊤ := M.eRank_ne_top_iff.mpr inferInstance
  exact ENat.toNat_le_of_le_natCast (by simpa [ENat.natCast_toNat htop] using hle)

private lemma rk_restrict_eq {α : Type*} (M : Matroid α) (F : Set α) :
    rk (M.restrict F) = flatRk M F := by
  unfold rk flatRk
  rw [Matroid.eRank_restrict]

private lemma eRank_eq_coe_rk {α : Type*} {M : Matroid α} (hfin : M.Finite) :
    M.eRank = (rk M : ℕ∞) := by
  have : M.Finite := hfin
  unfold rk
  exact (ENat.natCast_toNat (M.eRank_ne_top_iff.mpr inferInstance)).symm

private lemma eRk_eq_coe_flatRk {α : Type*} {M : Matroid α} (hfin : M.Finite) {F : Set α} :
    M.eRk F = (flatRk M F : ℕ∞) := by
  have : M.Finite := hfin
  unfold flatRk
  have htop : M.eRk F ≠ ⊤ := (Matroid.RankFinite.isRkFinite F).eRk_lt_top.ne
  exact (ENat.natCast_toNat htop).symm

private lemma RPoly_coeff_gt {α : Type*} {M : Matroid α} (hfin : M.Finite) :
    ∀ i : ℕ, rk M < i → (RPoly M).coeff i = 0 := by
  intro i hi
  rw [RPoly_eq_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun F hF => ?_
  have hmem := Finset.mem_filter.mp hF
  have hflat : M.IsFlat F := (mem_flats_iff hfin F).mp hmem.1
  have hFfin : (M.restrict F).Finite := ⟨hfin.ground_finite.subset hflat.subset_ground⟩
  have hle : flatRk M F ≤ rk M := flatRk_le_rk hfin hflat.subset_ground
  rw [mul_assoc, Polynomial.coeff_C_mul, coeff_X_pow_mul_eq]
  split_ifs with hij
  · by_cases hrk0 : rk (M.restrict F) = 0
    · rw [invKL_of_rk_zero hFfin hrk0, Polynomial.coeff_one]
      have h0 : flatRk M F = 0 := by rw [← rk_restrict_eq]; exact hrk0
      split_ifs with hsub
      · omega
      · simp
    · have hrk_pos : 0 < rk (M.restrict F) := Nat.pos_of_ne_zero hrk0
      have h2 : rk (M.restrict F) ≤ 2 * (i - (rk M - flatRk M F)) := by
        rw [rk_restrict_eq]; omega
      rw [invKL_coeff_ge hFfin hrk_pos h2, mul_zero]
  · simp

private lemma invKL_unique {α : Type*} {M : Matroid α} (hfin : M.Finite) (hrk : 0 < rk M)
    (q : Polynomial ℤ)
    (hq_deg : ∀ i, rk M ≤ 2 * i → q.coeff i = 0)
    (hq_pal : ∀ i ≤ rk M, (q + RPoly M).coeff i = (q + RPoly M).coeff (rk M - i)) :
    invKL M = q := by
  ext i
  by_cases hi : 2 * i < rk M
  · rw [invKL_eq_truncHalf hfin hrk, coeff_truncHalf, if_pos hi,
      Polynomial.coeff_sub, coeff_revPoly, if_pos (by omega)]
    have hpal := hq_pal i (by omega)
    simp only [Polynomial.coeff_add] at hpal
    have hq_opp : q.coeff (rk M - i) = 0 := hq_deg (rk M - i) (by omega)
    rw [hq_opp, zero_add] at hpal
    omega
  · rw [invKL_eq_truncHalf hfin hrk, coeff_truncHalf, if_neg hi, hq_deg i (by omega)]

private lemma invKL_palindromic {α : Type*} {M : Matroid α} (hfin : M.Finite) (hrk : 0 < rk M) :
    ∀ i ≤ rk M, (invKL M + RPoly M).coeff i = (invKL M + RPoly M).coeff (rk M - i) := by
  intro i hi
  by_cases h1 : 2 * i < rk M
  · have h2 : rk M ≤ 2 * (rk M - i) := by omega
    rw [Polynomial.coeff_add, Polynomial.coeff_add, invKL_coeff_ge hfin hrk h2, zero_add]
    rw [invKL_eq_truncHalf hfin hrk, coeff_truncHalf, if_pos h1,
      Polynomial.coeff_sub, coeff_revPoly, if_pos hi]
    omega
  · by_cases h2 : 2 * i = rk M
    · have heq : rk M - i = i := by omega
      rw [heq]
    · have hlt : 2 * (rk M - i) < rk M := by omega
      rw [Polynomial.coeff_add, Polynomial.coeff_add, invKL_coeff_ge hfin hrk (by omega), zero_add]
      rw [invKL_eq_truncHalf hfin hrk, coeff_truncHalf, if_pos hlt,
        Polynomial.coeff_sub, coeff_revPoly, if_pos (by omega)]
      have hsub : rk M - (rk M - i) = i := by omega
      rw [hsub]
      omega

private lemma isFlat_iff_eRk_lt {α : Type*} {M : Matroid α} (hfin : M.Finite) {F : Set α} :
    M.IsFlat F ↔ F ⊆ M.E ∧ ∀ e ∈ M.E \ F, M.eRk F < M.eRk (insert e F) := by
  have : M.Finite := hfin
  constructor
  · intro hF
    refine ⟨hF.subset_ground, fun e he => ?_⟩
    have hecl : e ∈ M.E \ M.closure F := by rwa [hF.closure]
    rw [Matroid.eRk_insert_eq_add_one hecl, eRk_eq_coe_flatRk hfin]
    norm_cast
    omega
  · rintro ⟨hFE, hgt⟩
    rw [Matroid.isFlat_iff_closure_eq]
    refine subset_antisymm ?_ (M.subset_closure F)
    intro e he
    by_contra heF
    have heE : e ∈ M.E \ F := ⟨M.closure_subset_ground F he, heF⟩
    have hlt := hgt e heE
    have heq : M.eRk (insert e F) = M.eRk F := by
      rw [← M.eRk_closure_eq (insert e F), Matroid.closure_insert_eq_of_mem_closure he,
        M.eRk_closure_eq]
    rw [heq] at hlt
    exact lt_irrefl _ hlt

private lemma isFlat_iff_flatRk_lt {α : Type*} {M : Matroid α} (hfin : M.Finite) {F : Set α} :
    M.IsFlat F ↔ F ⊆ M.E ∧ ∀ e ∈ M.E \ F, flatRk M F < flatRk M (insert e F) := by
  rw [isFlat_iff_eRk_lt hfin]
  constructor
  · rintro ⟨hFE, h⟩
    refine ⟨hFE, fun e he => ?_⟩
    have h1 := h e he
    rw [eRk_eq_coe_flatRk hfin, eRk_eq_coe_flatRk hfin] at h1
    exact ENat.natCast_lt_natCast.mp h1
  · rintro ⟨hFE, h⟩
    refine ⟨hFE, fun e he => ?_⟩
    have h1 := h e he
    rw [eRk_eq_coe_flatRk hfin, eRk_eq_coe_flatRk hfin]
    exact ENat.natCast_lt_natCast.mpr h1

-- =========================================================================
-- Part 3: Combinatorial sum identities, freeOn, addColoop, circuitOn
-- =========================================================================

private lemma sum_powerset_neg_one_pow {α : Type*} (s : Finset α) :
    ∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card = if s = ∅ then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have heq : (∑ x ∈ s.powerset, (-1 : ℤ) ^ (insert a x).card) =
            - ∑ x ∈ s.powerset, (-1 : ℤ) ^ x.card := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
          rw [Finset.card_insert_of_notMem hax, pow_succ]
          ring
        rw [heq, add_neg_cancel, if_neg (Finset.insert_ne_empty a s)]
      · intro x hx y hy heq
        have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
        have hay : a ∉ y := fun h => ha (Finset.mem_powerset.mp hy h)
        ext z
        by_cases hza : z = a
        · subst hza; exact iff_of_false hax hay
        · have hz := Finset.ext_iff.mp heq z
          simpa [Finset.mem_insert, hza] using hz
    · rw [Finset.disjoint_left]
      intro t ht1 ht2
      rw [Finset.mem_image] at ht2
      obtain ⟨u, _, rfl⟩ := ht2
      exact ha (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a u))

private lemma sum_powerset_neg_one_pow_card {α : Type*} (s : Finset α) (hs : 2 ≤ s.card) :
    ∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card * (t.card : ℤ) = 0 := by
  have h1 : ∀ t : Finset α, (-1 : ℤ) ^ t.card * (t.card : ℤ) =
      ∑ a ∈ t, (-1 : ℤ) ^ t.card := by
    intro t
    simp [Finset.sum_const, mul_comm]
  simp_rw [h1]
  have hswap : (∑ t ∈ s.powerset, ∑ a ∈ t, (-1 : ℤ) ^ t.card) =
      ∑ a ∈ s, ∑ t ∈ s.powerset.filter (fun t => a ∈ t), (-1 : ℤ) ^ t.card := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [← Finset.sum_filter]
    congr 1
    ext a
    simp only [Finset.mem_filter]
    exact ⟨fun ha => ⟨Finset.mem_powerset.mp ht ha, ha⟩, fun h => h.2⟩
  rw [hswap]
  refine Finset.sum_eq_zero fun a ha => ?_
  have hbij : s.powerset.filter (fun t => a ∈ t) = (s.erase a).powerset.image (insert a) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨ht, hat⟩
      refine ⟨t.erase a, Finset.erase_subset_erase a ht, Finset.insert_erase hat⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨Finset.insert_subset_iff.mpr ⟨ha, hu.trans (Finset.erase_subset a s)⟩,
        Finset.mem_insert_self a u⟩
  rw [hbij, Finset.sum_image]
  · have hcard : (s.erase a).card = s.card - 1 := Finset.card_erase_of_mem ha
    have hne : s.erase a ≠ ∅ := by
      intro he
      rw [he, Finset.card_empty] at hcard
      omega
    have heq : (∑ u ∈ (s.erase a).powerset, (-1 : ℤ) ^ (insert a u).card) =
        - ∑ u ∈ (s.erase a).powerset, (-1 : ℤ) ^ u.card := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hau : a ∉ u := fun h => (Finset.notMem_erase a s) (Finset.mem_powerset.mp hu h)
      rw [Finset.card_insert_of_notMem hau, pow_succ]
      ring
    rw [heq, sum_powerset_neg_one_pow, if_neg hne, neg_zero]
  · intro u hu v hv heq
    have hau : a ∉ u := fun h => (Finset.notMem_erase a s) (Finset.mem_powerset.mp hu h)
    have hav : a ∉ v := fun h => (Finset.notMem_erase a s) (Finset.mem_powerset.mp hv h)
    ext x
    by_cases hxa : x = a
    · subst hxa; exact iff_of_false hau hav
    · have hx := Finset.ext_iff.mp heq x
      simpa [Finset.mem_insert, hxa] using hx

private lemma sum_powerset_neg_one_pow_pairs {α : Type*} [LinearOrder α]
    (s : Finset α) (P : α → α → Prop) [DecidableRel P] (hs : 3 ≤ s.card) :
    ∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card *
      (((t ×ˢ t).filter (fun p => p.1 < p.2 ∧ P p.1 p.2)).card : ℤ) = 0 := by
  have h1 : ∀ t : Finset α, (-1 : ℤ) ^ t.card *
      (((t ×ˢ t).filter (fun p => p.1 < p.2 ∧ P p.1 p.2)).card : ℤ) =
      ∑ p ∈ (t ×ˢ t).filter (fun p => p.1 < p.2 ∧ P p.1 p.2), (-1 : ℤ) ^ t.card := by
    intro t
    simp [Finset.sum_const, mul_comm]
  simp_rw [h1]
  let E := (s ×ˢ s).filter (fun p => p.1 < p.2 ∧ P p.1 p.2)
  have hswap : (∑ t ∈ s.powerset, ∑ p ∈ (t ×ˢ t).filter (fun p => p.1 < p.2 ∧ P p.1 p.2),
      (-1 : ℤ) ^ t.card) =
      ∑ p ∈ E, ∑ t ∈ s.powerset.filter (fun t => p.1 ∈ t ∧ p.2 ∈ t), (-1 : ℤ) ^ t.card := by
    have hsplit : ∀ t ∈ s.powerset,
        (∑ p ∈ (t ×ˢ t).filter (fun p => p.1 < p.2 ∧ P p.1 p.2), (-1 : ℤ) ^ t.card) =
        ∑ p ∈ E, if p.1 ∈ t ∧ p.2 ∈ t then (-1 : ℤ) ^ t.card else 0 := by
      intro t ht
      rw [← Finset.sum_filter]
      congr 1
      ext p
      simp only [E, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨hp1, hp2⟩, hlt, hP⟩
        have ht' := Finset.mem_powerset.mp ht
        exact ⟨⟨⟨ht' hp1, ht' hp2⟩, hlt, hP⟩, hp1, hp2⟩
      · rintro ⟨⟨_, hlt, hP⟩, hp1, hp2⟩
        exact ⟨⟨hp1, hp2⟩, hlt, hP⟩
    rw [Finset.sum_congr rfl hsplit, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_filter]
  rw [hswap]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hpE := Finset.mem_filter.mp hp
  have hp1 : p.1 ∈ s := (Finset.mem_product.mp hpE.1).1
  have hp2 : p.2 ∈ s := (Finset.mem_product.mp hpE.1).2
  have hpne : p.1 ≠ p.2 := ne_of_lt hpE.2.1
  let s' := (s.erase p.1).erase p.2
  have hbij : s.powerset.filter (fun t => p.1 ∈ t ∧ p.2 ∈ t) =
      s'.powerset.image (fun u => insert p.1 (insert p.2 u)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨ht, h1, h2⟩
      refine ⟨(t.erase p.1).erase p.2, ?_, ?_⟩
      · intro x hx
        simp only [s', Finset.mem_erase] at hx ⊢
        exact ⟨hx.1, hx.2.1, ht hx.2.2⟩
      · ext x
        simp only [Finset.mem_insert, Finset.mem_erase]
        by_cases hx1 : x = p.1
        · subst hx1; simp [h1]
        · by_cases hx2 : x = p.2
          · subst hx2; simp [h2]
          · simp [hx1, hx2]
    · rintro ⟨u, hu, rfl⟩
      refine ⟨?_, Finset.mem_insert_self p.1 _, Finset.mem_insert_of_mem (Finset.mem_insert_self p.2 _)⟩
      intro x hx
      simp only [Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hxu
      · exact hp1
      · exact hp2
      · have hxs := hu hxu
        simp only [s', Finset.mem_erase] at hxs
        exact hxs.2.2
  rw [hbij, Finset.sum_image]
  · have hc1 : (s.erase p.1).card = s.card - 1 := Finset.card_erase_of_mem hp1
    have hp2' : p.2 ∈ s.erase p.1 := Finset.mem_erase.mpr ⟨hpne.symm, hp2⟩
    have hc2 : s'.card = (s.erase p.1).card - 1 := Finset.card_erase_of_mem hp2'
    have hne : s' ≠ ∅ := by
      intro he
      rw [he, Finset.card_empty] at hc2
      omega
    have heq : (∑ u ∈ s'.powerset, (-1 : ℤ) ^ (insert p.1 (insert p.2 u)).card) =
        ∑ u ∈ s'.powerset, (-1 : ℤ) ^ u.card := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have hu' := Finset.mem_powerset.mp hu
      have h2u : p.2 ∉ u := fun h => (Finset.notMem_erase p.2 _) (hu' h)
      have h1u : p.1 ∉ insert p.2 u := by
        rw [Finset.mem_insert]
        rintro (h | h)
        · exact hpne h
        · exact (Finset.notMem_erase p.1 _) (Finset.mem_erase.mp (hu' h)).2
      rw [Finset.card_insert_of_notMem h1u, Finset.card_insert_of_notMem h2u, pow_add]
      rw [pow_succ]
      ring
    rw [heq, sum_powerset_neg_one_pow, if_neg hne]
  · intro u hu v hv heq
    have hu1 : p.1 ∉ insert p.2 u := by
      rw [Finset.mem_insert]; rintro (h | h)
      · exact hpne h
      · exact (Finset.notMem_erase p.1 _) (Finset.mem_erase.mp (Finset.mem_powerset.mp hu h)).2
    have hv1 : p.1 ∉ insert p.2 v := by
      rw [Finset.mem_insert]; rintro (h | h)
      · exact hpne h
      · exact (Finset.notMem_erase p.1 _) (Finset.mem_erase.mp (Finset.mem_powerset.mp hv h)).2
    have hu2 : p.2 ∉ u := fun h => (Finset.notMem_erase p.2 _) (Finset.mem_powerset.mp hu h)
    have hv2 : p.2 ∉ v := fun h => (Finset.notMem_erase p.2 _) (Finset.mem_powerset.mp hv h)
    ext x
    by_cases hx1 : x = p.1
    · subst hx1
      have hpu : p.1 ∉ u := fun h => hu1 (Finset.mem_insert_of_mem h)
      have hpv : p.1 ∉ v := fun h => hv1 (Finset.mem_insert_of_mem h)
      exact iff_of_false hpu hpv
    · by_cases hx2 : x = p.2
      · subst hx2; exact iff_of_false hu2 hv2
      · have hx := Finset.ext_iff.mp heq x
        simpa [Finset.mem_insert, hx1, hx2] using hx

-- Free matroid formulas

private lemma freeOn_isFlat {α : Type*} {E F : Set α} : (Matroid.freeOn E).IsFlat F ↔ F ⊆ E := by
  constructor
  · exact fun hF => hF.subset_ground
  · intro hFE
    rw [Matroid.isFlat_iff_closure_eq]
    refine subset_antisymm ?_ ((Matroid.freeOn E).subset_closure F)
    intro x hx
    by_contra hxF
    have hI : (Matroid.freeOn E).Indep F := Matroid.freeOn_indep hFE
    have hbas : (Matroid.freeOn E).IsBasis F (insert x F) :=
      (hI.insert_isBasis_iff_mem_closure).mpr hx
    have hsub : insert x F ⊆ E := Set.insert_subset ((Matroid.freeOn E).closure_subset_ground F hx) hFE
    have hi2 : (Matroid.freeOn E).Indep (insert x F) := Matroid.freeOn_indep hsub
    have heq := hi2.eq_of_isBasis hbas
    have : x ∈ F := by rw [heq]; exact Set.mem_insert x F
    exact hxF this

private lemma mobius_freeOn {α : Type*} {E : Set α} (hE : E.Finite) :
    ∀ (n : ℕ) {F G : Set α}, F ⊆ G → G ⊆ E → (G \ F).ncard = n →
      mobius (Matroid.freeOn E) F G = (-1 : ℤ) ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro F G hFG hGE hcard
    have hMfin : (Matroid.freeOn E).Finite := ⟨hE⟩
    have hFflat : (Matroid.freeOn E).IsFlat F := freeOn_isFlat.mpr (hFG.trans hGE)
    have hGflat : (Matroid.freeOn E).IsFlat G := freeOn_isFlat.mpr hGE
    by_cases heq : F = G
    · subst heq
      have hn0 : n = 0 := by simpa using hcard.symm
      subst hn0
      rw [mobius]
      simp [hMfin, hFflat]
    · have hGfin : G.Finite := hE.subset hGE
      have hGFfin : (G \ F).Finite := hGfin.sdiff
      have hdiff_ne : (G \ F).Nonempty := Set.sdiff_nonempty.mpr fun hsub =>
        heq (Set.Subset.antisymm hFG hsub)
      let s := hGFfin.toFinset
      have hs_card : s.card = n := by rw [← hcard, Set.ncard_eq_toFinset_card _ hGFfin]
      have hs_ne : s ≠ ∅ := by
        intro h
        obtain ⟨x, hx⟩ := hdiff_ne
        have : x ∈ s := hGFfin.mem_toFinset.mpr hx
        rw [h] at this
        exact Finset.notMem_empty x this
      rw [mobius]
      simp only [hMfin, hFflat, hGflat, hFG, and_self, ↓reduceDIte, heq, ↓reduceIte]
      rw [Finset.sum_attach ((flats (Matroid.freeOn E)).filter (fun H => F ⊂ H ∧ H ⊆ G))
        (fun H => mobius (Matroid.freeOn E) H G)]
      have hfilt : (flats (Matroid.freeOn E)).filter (fun H => F ⊂ H ∧ H ⊆ G) =
          (s.powerset.erase ∅).image (fun T : Finset α => F ∪ (T : Set α)) := by
        ext H
        simp only [Finset.mem_filter, mem_flats_iff hMfin, freeOn_isFlat, Finset.mem_image,
          Finset.mem_erase, Finset.mem_powerset]
        constructor
        · rintro ⟨_, hFH, hHG⟩
          have hHFfin : (H \ F).Finite := (hE.subset (hHG.trans hGE)).sdiff
          refine ⟨hHFfin.toFinset, ⟨?_, ?_⟩, ?_⟩
          · intro h0
            obtain ⟨x, hxH, hxF⟩ := Set.exists_of_ssubset hFH
            have : x ∈ hHFfin.toFinset := hHFfin.mem_toFinset.mpr ⟨hxH, hxF⟩
            rw [h0] at this
            exact Finset.notMem_empty x this
          · intro x hx
            rw [Set.Finite.mem_toFinset] at hx ⊢
            exact ⟨hHG hx.1, hx.2⟩
          · ext x
            simp only [Set.mem_union, Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_sdiff]
            have hFHsub := hFH.subset
            exact ⟨fun h => h.elim (fun hx => hFHsub hx) (fun h => h.1),
              fun hx => by by_cases hxF : x ∈ F; exact Or.inl hxF; exact Or.inr ⟨hx, hxF⟩⟩
        · rintro ⟨T, ⟨hTne, hTs⟩, rfl⟩
          have hTsub : (T : Set α) ⊆ G \ F := fun x hx =>
            (hGFfin.mem_toFinset.mp (hTs hx))
          refine ⟨Set.union_subset (hFG.trans hGE) (hTsub.trans Set.sdiff_subset |>.trans hGE), ?_,
            Set.union_subset hFG (hTsub.trans Set.sdiff_subset)⟩
          rw [Set.ssubset_iff_subset_ne]
          refine ⟨Set.subset_union_left, ?_⟩
          intro heq'
          obtain ⟨x, hxT⟩ := Finset.nonempty_iff_ne_empty.mpr hTne
          have hxGF := hTsub hxT
          have hxF : x ∈ F := by rw [heq']; exact Set.mem_union_right F hxT
          exact hxGF.2 hxF
      rw [hfilt, Finset.sum_image]
      · have hterm : ∀ T ∈ s.powerset.erase ∅,
            mobius (Matroid.freeOn E) (F ∪ (T : Set α)) G =
              (-1 : ℤ) ^ (n - T.card) := by
          intro T hT
          have hTmem := Finset.mem_erase.mp hT
          have hTs := Finset.mem_powerset.mp hTmem.2
          have hTsub : (T : Set α) ⊆ G \ F := fun x hx =>
            hGFfin.mem_toFinset.mp (hTs hx)
          have hFTG : F ∪ (T : Set α) ⊆ G := Set.union_subset hFG (hTsub.trans Set.sdiff_subset)
          have hcard_diff : (G \ (F ∪ (T : Set α))).ncard = n - T.card := by
            have hset : G \ (F ∪ (T : Set α)) = (s \ T : Finset α) := by
              ext x
              simp only [Set.mem_sdiff, Set.mem_union, Finset.mem_coe, Finset.mem_sdiff,
                s, Set.Finite.mem_toFinset]
              tauto
            rw [hset, Set.ncard_coe_finset, Finset.card_sdiff_of_subset hTs, hs_card]
          have hlt : n - T.card < n := by
            have hpos : 0 < T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hTmem.1)
            have hle : T.card ≤ n := by rw [← hs_card]; exact Finset.card_le_card hTs
            omega
          exact ih (n - T.card) hlt hFTG hGE hcard_diff
        rw [Finset.sum_congr rfl hterm]
        have hfull : (∑ T ∈ s.powerset, (-1 : ℤ) ^ (n - T.card)) = 0 := by
          have hsplit : ∀ T ∈ s.powerset,
              (-1 : ℤ) ^ (n - T.card) = (-1 : ℤ) ^ n * (-1 : ℤ) ^ T.card := by
            intro T hT
            have hle : T.card ≤ n := by
              rw [← hs_card]; exact Finset.card_le_card (Finset.mem_powerset.mp hT)
            have hadd : T.card + (n - T.card) = n := Nat.add_sub_cancel' hle
            calc (-1 : ℤ) ^ (n - T.card)
                = (-1 : ℤ) ^ (n - T.card) * ((-1 : ℤ) ^ T.card * (-1 : ℤ) ^ T.card) := by
                    rw [← pow_add, ← two_mul]; simp
              _ = ((-1 : ℤ) ^ (T.card + (n - T.card))) * (-1 : ℤ) ^ T.card := by
                    rw [pow_add]; ring
              _ = (-1 : ℤ) ^ n * (-1 : ℤ) ^ T.card := by rw [hadd]
          rw [Finset.sum_congr rfl hsplit, ← Finset.mul_sum, sum_powerset_neg_one_pow,
            if_neg hs_ne, mul_zero]
        have h0in : (∅ : Finset α) ∈ s.powerset := Finset.empty_mem_powerset s
        have hsub := Finset.add_sum_erase s.powerset (fun T => (-1 : ℤ) ^ (n - T.card)) h0in
        simp only [Finset.card_empty, Nat.sub_zero] at hsub
        omega
      · intro T1 hT1 T2 hT2 heq'
        have hT1s := Finset.mem_powerset.mp (Finset.mem_erase.mp hT1).2
        have hT2s := Finset.mem_powerset.mp (Finset.mem_erase.mp hT2).2
        ext x
        by_cases hxF : x ∈ F
        · have hx1 : x ∉ T1 := fun h => (hGFfin.mem_toFinset.mp (hT1s h)).2 hxF
          have hx2 : x ∉ T2 := fun h => (hGFfin.mem_toFinset.mp (hT2s h)).2 hxF
          exact iff_of_false hx1 hx2
        · have h := Set.ext_iff.mp heq' x
          simpa [Set.mem_union, hxF] using h

private lemma invKL_freeOn {α : Type*} :
    ∀ (n : ℕ) {E : Set α}, E.Finite → E.ncard = n → invKL (Matroid.freeOn E) = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro E hE hcard
    have hMfin : (Matroid.freeOn E).Finite := ⟨hE⟩
    have hrk : rk (Matroid.freeOn E) = n := by
      unfold rk
      rw [Matroid.eRank_freeOn, ← hcard, Set.ncard_def]
    by_cases hn0 : n = 0
    · rw [invKL_of_rk_zero hMfin (by omega)]
    · have hrk_pos : 0 < rk (Matroid.freeOn E) := by omega
      apply invKL_unique hMfin hrk_pos 1
      · intro i hi
        rw [Polynomial.coeff_one]
        split_ifs with hi0
        · omega
        · rfl
      · have hs_card : hE.toFinset.card = n := by rw [← hcard, Set.ncard_eq_toFinset_card _ hE]
        have hR : 1 + RPoly (Matroid.freeOn E) =
            ∑ S ∈ hE.toFinset.powerset, Polynomial.X ^ S.card := by
          rw [RPoly_eq_sum]
          have hfilt : (flats (Matroid.freeOn E)).filter (fun F => F ≠ (Matroid.freeOn E).E) =
              (hE.toFinset.powerset.erase hE.toFinset).image (fun F : Finset α => (F : Set α)) := by
            ext F
            rw [Finset.mem_filter, mem_flats_iff hMfin, freeOn_isFlat, Matroid.freeOn_ground]
            simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_powerset]
            constructor
            · rintro ⟨hFE, hFne⟩
              have hFfin : F.Finite := hE.subset hFE
              refine ⟨hFfin.toFinset, ⟨?_, ?_⟩, ?_⟩
              · intro heq
                apply hFne
                ext x
                have := Finset.ext_iff.mp heq x
                simpa [hE.mem_toFinset, hFfin.mem_toFinset] using this
              · intro x hx
                rw [hE.mem_toFinset]; rw [hFfin.mem_toFinset] at hx; exact hFE hx
              · simp
            · rintro ⟨S, ⟨hSne, hSE⟩, rfl⟩
              refine ⟨fun x hx => hE.mem_toFinset.mp (hSE hx), ?_⟩
              intro heq
              apply hSne
              ext x
              have := Set.ext_iff.mp heq x
              simpa [hE.mem_toFinset] using this
          rw [hfilt, Finset.sum_image]
          · have hterm : ∀ S ∈ hE.toFinset.powerset.erase hE.toFinset,
                Polynomial.C ((-1 : ℤ) ^ (rk (Matroid.freeOn E) - flatRk (Matroid.freeOn E) S) *
                  mobius (Matroid.freeOn E) S (Matroid.freeOn E).E) *
                Polynomial.X ^ (rk (Matroid.freeOn E) - flatRk (Matroid.freeOn E) S) *
                invKL ((Matroid.freeOn E).restrict S) =
                Polynomial.X ^ (hE.toFinset \ S).card := by
              intro S hS
              have hSmem := Finset.mem_erase.mp hS
              have hSE_fin : S ⊆ hE.toFinset := Finset.mem_powerset.mp hSmem.2
              have hSE : (S : Set α) ⊆ E := fun x hx => hE.mem_toFinset.mp (hSE_fin hx)
              have hflat : flatRk (Matroid.freeOn E) S = S.card := by
                unfold flatRk
                rw [Matroid.eRk_freeOn hSE, Set.encard_coe_eq_coe_finsetCard S]
                simp
              have hmob : mobius (Matroid.freeOn E) S E = (-1 : ℤ) ^ (n - S.card) := by
                refine mobius_freeOn hE (n - S.card) hSE Set.Subset.rfl ?_
                have hdiff : E \ S = (hE.toFinset \ S : Finset α) := by
                  ext x; simp
                rw [hdiff, Set.ncard_coe_finset, Finset.card_sdiff_of_subset hSE_fin, hs_card]
              have hlt : (S : Set α).ncard < n := by
                rw [Set.ncard_coe_finset, ← hs_card]
                exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSE_fin, hSmem.1⟩)
              have hinv : invKL ((Matroid.freeOn E).restrict S) = 1 := by
                rw [Matroid.freeOn_restrict hSE]
                exact ih (S : Set α).ncard hlt (Finset.finite_toSet S) rfl
              rw [Matroid.freeOn_ground, hmob, hflat, hrk, hinv, mul_one,
                Finset.card_sdiff_of_subset hSE_fin, hs_card]
              have hsq : (-1 : ℤ) ^ (n - S.card) * (-1 : ℤ) ^ (n - S.card) = 1 := by
                rw [← pow_add, ← two_mul]; simp
              rw [hsq, Polynomial.C_1, one_mul]
            rw [Finset.sum_congr rfl hterm]
            have hbij : (hE.toFinset.powerset.erase hE.toFinset).image (fun S => hE.toFinset \ S) =
                hE.toFinset.powerset.erase ∅ := by
              ext T
              simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_powerset]
              constructor
              · rintro ⟨S, ⟨hSne, hSE⟩, rfl⟩
                refine ⟨?_, Finset.sdiff_subset⟩
                intro h0
                apply hSne
                exact Finset.Subset.antisymm hSE (Finset.sdiff_eq_empty_iff_subset.mp h0)
              · rintro ⟨hTne, hTE⟩
                refine ⟨hE.toFinset \ T, ⟨?_, Finset.sdiff_subset⟩, Finset.sdiff_sdiff_eq_self hTE⟩
                intro heq
                apply hTne
                have hsub : hE.toFinset ⊆ hE.toFinset \ T := by rw [heq]
                ext x
                constructor
                · intro hx
                  have hx2 := hsub (hTE hx)
                  exact absurd hx (Finset.mem_sdiff.mp hx2).2
                · intro hx; exact absurd hx (Finset.notMem_empty x)
            have hinj : ∀ S1 ∈ hE.toFinset.powerset.erase hE.toFinset,
                ∀ S2 ∈ hE.toFinset.powerset.erase hE.toFinset,
                hE.toFinset \ S1 = hE.toFinset \ S2 → S1 = S2 := by
              intro S1 h1 S2 h2 heq
              have hs1 := Finset.mem_powerset.mp (Finset.mem_erase.mp h1).2
              have hs2 := Finset.mem_powerset.mp (Finset.mem_erase.mp h2).2
              rw [← Finset.sdiff_sdiff_eq_self hs1, heq, Finset.sdiff_sdiff_eq_self hs2]
            have hsum_eq : (∑ S ∈ hE.toFinset.powerset.erase hE.toFinset,
                (Polynomial.X : Polynomial ℤ) ^ (hE.toFinset \ S).card) =
                ∑ T ∈ hE.toFinset.powerset.erase ∅, (Polynomial.X : Polynomial ℤ) ^ T.card := by
              rw [← hbij]
              exact (Finset.sum_image (f := fun T : Finset α => (Polynomial.X : Polynomial ℤ) ^ T.card) hinj).symm
            rw [hsum_eq]
            have h0in : (∅ : Finset α) ∈ hE.toFinset.powerset := Finset.empty_mem_powerset _
            have hadd := Finset.add_sum_erase hE.toFinset.powerset
              (fun T : Finset α => (Polynomial.X : Polynomial ℤ) ^ T.card) h0in
            rw [Finset.card_empty, pow_zero] at hadd
            exact hadd
          · intro S1 _ S2 _ heq; exact Finset.coe_injective heq
        intro i hi
        rw [hR, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
        simp only [Polynomial.coeff_X_pow]
        have hcount : ∀ k : ℕ,
            (∑ S ∈ hE.toFinset.powerset, (if k = S.card then (1 : ℤ) else 0)) =
            (Nat.choose n k : ℤ) := by
          intro k
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have heq_filt : hE.toFinset.powerset.filter (fun S => k = S.card) =
              hE.toFinset.powersetCard k := by
            ext S
            simp [Finset.mem_powersetCard, eq_comm]
          rw [heq_filt, Finset.card_powersetCard, hs_card]
        rw [hcount i, hcount (rk (Matroid.freeOn E) - i), hrk, Nat.choose_symm (by omega)]

-- Adding a coloop preserves invKL

private noncomputable def addColoopIndep {α : Type*} (N : Matroid α) (e : α) (hN : N.Finite)
    (he : e ∉ N.E) : IndepMatroid α :=
  IndepMatroid.ofFinite (hN.ground_finite.insert e)
    (fun I => I ⊆ insert e N.E ∧ N.Indep (I \ {e}))
    ⟨Set.empty_subset _, by simp⟩
    (fun I J hJ hIJ => ⟨hIJ.trans hJ.1, hJ.2.subset (Set.sdiff_subset_sdiff_left hIJ)⟩)
    (fun I J hI hJ hlt => by
      by_cases heJ : e ∈ J
      · by_cases heI : e ∈ I
        · have hIfin : I.Finite := (hN.ground_finite.insert e).subset hI.1
          have hJfin : J.Finite := (hN.ground_finite.insert e).subset hJ.1
          have hlt' : (I \ {e}).ncard < (J \ {e}).ncard := by
            rw [Set.ncard_sdiff_singleton_of_mem heI, Set.ncard_sdiff_singleton_of_mem heJ]
            have hIp : 0 < I.ncard := Set.ncard_pos hIfin |>.mpr ⟨e, heI⟩
            omega
          have hlt_enc : (I \ {e}).encard < (J \ {e}).encard := by
            rw [encard_eq_coe_ncard hIfin.sdiff, encard_eq_coe_ncard hJfin.sdiff]
            exact ENat.natCast_lt_natCast.mpr hlt'
          obtain ⟨x, hxJ, hxind⟩ := hI.2.augment hJ.2 hlt_enc
          have hxe : x ≠ e := fun h => by subst h; exact hxJ.1.2 rfl
          refine ⟨x, hxJ.1.1, fun h => hxJ.2 ⟨h, hxe⟩, Set.insert_subset (hJ.1 hxJ.1.1) hI.1, ?_⟩
          rw [Set.insert_sdiff_of_notMem _ (by simpa using hxe)]
          exact hxind
        · refine ⟨e, heJ, heI, Set.insert_subset (Set.mem_insert e N.E) hI.1, ?_⟩
          rw [Set.insert_sdiff_self_of_notMem heI]
          have hI2 := hI.2
          rwa [Set.sdiff_singleton_eq_self heI] at hI2
      · have hIfin : I.Finite := (hN.ground_finite.insert e).subset hI.1
        have hJfin : J.Finite := (hN.ground_finite.insert e).subset hJ.1
        have heI_case : (I \ {e}).ncard < (J \ {e}).ncard := by
          rw [Set.sdiff_singleton_eq_self heJ]
          exact lt_of_le_of_lt (Set.ncard_le_ncard Set.sdiff_subset hIfin) hlt
        have hlt_enc : (I \ {e}).encard < (J \ {e}).encard := by
          rw [encard_eq_coe_ncard hIfin.sdiff, encard_eq_coe_ncard hJfin.sdiff]
          exact ENat.natCast_lt_natCast.mpr heI_case
        obtain ⟨x, hxJ, hxind⟩ := hI.2.augment hJ.2 hlt_enc
        have hxe : x ≠ e := fun h => by subst h; exact hxJ.1.2 rfl
        refine ⟨x, hxJ.1.1, fun h => hxJ.2 ⟨h, hxe⟩, Set.insert_subset (hJ.1 hxJ.1.1) hI.1, ?_⟩
        rw [Set.insert_sdiff_of_notMem _ (by simpa using hxe)]
        exact hxind)
    (fun I hI => hI.1)

private noncomputable def addColoop {α : Type*} (N : Matroid α) (e : α) (hN : N.Finite)
    (he : e ∉ N.E) : Matroid α :=
  (addColoopIndep N e hN he).matroid

private lemma addColoop_ground {α : Type*} (N : Matroid α) (e : α) (hN : N.Finite)
    (he : e ∉ N.E) : (addColoop N e hN he).E = insert e N.E := rfl

private lemma addColoop_indep_iff {α : Type*} (N : Matroid α) (e : α) (hN : N.Finite)
    (he : e ∉ N.E) (I : Set α) :
    (addColoop N e hN he).Indep I ↔ I ⊆ insert e N.E ∧ N.Indep (I \ {e}) := by
  simp [addColoop, addColoopIndep]

private lemma addColoop_finite {α : Type*} (N : Matroid α) (e : α) (hN : N.Finite)
    (he : e ∉ N.E) : (addColoop N e hN he).Finite :=
  ⟨hN.ground_finite.insert e⟩

private lemma addColoop_loopless {α : Type*} (N : Matroid α) (e : α) (hN : N.Finite)
    (he : e ∉ N.E) [N.Loopless] : (addColoop N e hN he).Loopless := by
  rw [Matroid.loopless_iff_forall_isNonloop]
  intro x hx
  rw [← Matroid.indep_singleton, addColoop_indep_iff]
  refine ⟨Set.singleton_subset_iff.mpr hx, ?_⟩
  by_cases hxe : x = e
  · subst hxe; simp
  · rw [Set.sdiff_singleton_eq_self (s := {x}) (a := e) (fun h => hxe (Set.mem_singleton_iff.mp h).symm)]
    have hxN : x ∈ N.E := (Set.mem_insert_iff.mp hx).resolve_left hxe
    exact Matroid.indep_singleton.mpr (N.isNonloop_of_loopless hxN)

private lemma addColoop_eRk {α : Type*} (N : Matroid α) (e : α) (hN : N.Finite)
    (he : e ∉ N.E) {X : Set α} (hX : X ⊆ insert e N.E) :
    (addColoop N e hN he).eRk X = N.eRk (X \ {e}) + if e ∈ X then 1 else 0 := by
  have : N.Finite := hN
  have hXNe : X \ {e} ⊆ N.E := fun x hx => (Set.mem_insert_iff.mp (hX hx.1)).resolve_left hx.2
  obtain ⟨I, hI⟩ := N.exists_isBasis (X \ {e})
  let I' := if e ∈ X then insert e I else I
  have hI'_ind : (addColoop N e hN he).Indep I' := by
    rw [addColoop_indep_iff]
    by_cases heX : e ∈ X
    · simp only [I', heX, ↓reduceIte]
      have heI : e ∉ I := fun h => he (hI.indep.subset_ground h)
      rw [Set.insert_sdiff_self_of_notMem heI]
      exact ⟨Set.insert_subset (Set.mem_insert e N.E)
        (hI.indep.subset_ground.trans (Set.subset_insert e N.E)), hI.indep⟩
    · simp only [I', heX, ↓reduceIte]
      have heI : e ∉ I := fun h => he (hI.indep.subset_ground h)
      rw [Set.sdiff_singleton_eq_self heI]
      exact ⟨hI.indep.subset_ground.trans (Set.subset_insert e N.E), hI.indep⟩
  have hI'_sub : I' ⊆ X := by
    by_cases heX : e ∈ X
    · simp only [I', heX, ↓reduceIte]
      exact Set.insert_subset heX (hI.subset.trans Set.sdiff_subset)
    · simp only [I', heX, ↓reduceIte]
      exact hI.subset.trans Set.sdiff_subset
  have hI'_bas : (addColoop N e hN he).IsBasis I' X := by
    rw [Matroid.isBasis_iff hX]
    refine ⟨hI'_ind, hI'_sub, fun J hJ hIJ hJX => ?_⟩
    have hJN : N.Indep (J \ {e}) := (addColoop_indep_iff N e hN he J).mp hJ |>.2
    have hJsub : J \ {e} ⊆ X \ {e} := Set.sdiff_subset_sdiff_left hJX
    have hIJ' : I ⊆ J \ {e} := by
      intro x hx
      refine ⟨hIJ ?_, fun h => by subst h; exact he (hI.indep.subset_ground hx)⟩
      by_cases heX : e ∈ X
      · simp only [I', heX, ↓reduceIte]; exact Set.mem_insert_of_mem e hx
      · simp only [I', heX, ↓reduceIte]; exact hx
    have heq : I = J \ {e} := hI.eq_of_subset_indep hJN hIJ' hJsub
    ext x
    constructor
    · intro hx; exact hIJ hx
    · intro hx
      by_cases hxe : x = e
      · have heX : e ∈ X := by rw [← hxe]; exact hJX hx
        simp [I', hxe, heX]
      · have hxJ : x ∈ J \ {e} := ⟨hx, hxe⟩
        rw [← heq] at hxJ
        by_cases heX : e ∈ X
        · simp [I', heX, hxJ]
        · simp [I', heX, hxJ]
  rw [← hI'_bas.encard_eq_eRk, ← hI.encard_eq_eRk]
  by_cases heX : e ∈ X
  · have heI : e ∉ I := fun h => he (hI.indep.subset_ground h)
    simp only [I', heX, ↓reduceIte, Set.encard_insert_of_notMem heI]
  · simp [I', heX]

private lemma addColoop_rk {α : Type*} (N : Matroid α) (e : α) (hN : N.Finite)
    (he : e ∉ N.E) : rk (addColoop N e hN he) = rk N + 1 := by
  have : N.Finite := hN
  have : (addColoop N e hN he).Finite := addColoop_finite N e hN he
  unfold rk
  rw [Matroid.eRank_def, addColoop_ground, addColoop_eRk N e hN he Set.Subset.rfl,
    Set.insert_sdiff_self_of_notMem he, if_pos (Set.mem_insert e N.E), ← Matroid.eRank_def,
    eRank_eq_coe_rk hN]
  norm_cast

private lemma addColoop_isFlat {α : Type*} (N : Matroid α) (e : α) (hN : N.Finite)
    (he : e ∉ N.E) (F : Set α) :
    (addColoop N e hN he).IsFlat F ↔ F ⊆ insert e N.E ∧ N.IsFlat (F \ {e}) := by
  have hMfin := addColoop_finite N e hN he
  rw [isFlat_iff_eRk_lt hMfin, isFlat_iff_eRk_lt hN, addColoop_ground]
  constructor
  · rintro ⟨hFE, hgt⟩
    refine ⟨hFE, fun x hx => (Set.mem_insert_iff.mp (hFE hx.1)).resolve_left
      (fun h => hx.2 h), fun x hx => ?_⟩
    have hxins : x ∈ insert e N.E \ F := by
      refine ⟨Set.mem_insert_of_mem e hx.1, fun h => hx.2 ⟨h, fun hxe => by subst hxe; exact he hx.1⟩⟩
    have hlt := hgt x hxins
    rw [addColoop_eRk N e hN he (Set.insert_subset (Set.mem_insert_of_mem e hx.1) hFE),
      addColoop_eRk N e hN he hFE] at hlt
    have hxe : x ≠ e := fun h => by subst h; exact he hx.1
    rw [Set.insert_sdiff_of_notMem F (by simpa using hxe), Set.mem_insert_iff] at hlt
    simp only [hxe.symm, false_or] at hlt
    by_cases heF : e ∈ F
    · simp only [heF, ↓reduceIte] at hlt
      exact ENat.add_lt_add_iff_right (by simp) |>.mp hlt
    · simp only [heF, ↓reduceIte, add_zero] at hlt
      exact hlt
  · rintro ⟨hFE, _, hgt⟩
    refine ⟨hFE, fun x hx => ?_⟩
    rw [addColoop_eRk N e hN he (Set.insert_subset hx.1 hFE),
      addColoop_eRk N e hN he hFE]
    by_cases hxe : x = e
    · subst hxe
      rw [Set.insert_sdiff_self_of_notMem hx.2, Set.sdiff_singleton_eq_self hx.2,
        if_pos (Set.mem_insert x F), if_neg hx.2, add_zero]
      have hne_top : N.eRk F ≠ ⊤ := by
        have : N.Finite := hN
        exact (Matroid.RankFinite.isRkFinite _).eRk_lt_top.ne
      rw [← ENat.natCast_toNat hne_top]
      exact ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self _)
    · have hxN : x ∈ N.E \ (F \ {e}) :=
        ⟨(Set.mem_insert_iff.mp hx.1).resolve_left hxe, fun h => hx.2 h.1⟩
      have hlt := hgt x hxN
      rw [Set.insert_sdiff_of_notMem F (by simpa using hxe), Set.mem_insert_iff]
      simp only [Ne.symm hxe, false_or]
      by_cases heF : e ∈ F
      · simp only [heF, ↓reduceIte]
        have : N.Finite := hN
        have htop1 : N.eRk (F \ {e}) ≠ ⊤ := (Matroid.RankFinite.isRkFinite _).eRk_lt_top.ne
        have htop2 : N.eRk (insert x (F \ {e})) ≠ ⊤ := (Matroid.RankFinite.isRkFinite _).eRk_lt_top.ne
        rw [← ENat.natCast_toNat htop1, ← ENat.natCast_toNat htop2] at hlt ⊢
        norm_cast at hlt ⊢
        omega
      · simp only [heF, ↓reduceIte, add_zero]
        exact hlt

private lemma addColoop_restrict_notMem {α : Type*} (N : Matroid α) (e : α) (hN : N.Finite)
    (he : e ∉ N.E) {F : Set α} (hF : F ⊆ N.E) :
    (addColoop N e hN he).restrict F = N.restrict F := by
  apply Matroid.ext_indep
  · rfl
  · intro I hI
    simp only [Matroid.restrict_indep_iff, addColoop_indep_iff]
    have heI : e ∉ I := fun h => he (hF (hI h))
    rw [Set.sdiff_singleton_eq_self heI]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.trans (hF.trans (Set.subset_insert e N.E)), h.1⟩, h.2⟩⟩

private lemma addColoop_restrict_mem {α : Type*} (N : Matroid α) (e : α) (hN : N.Finite)
    (he : e ∉ N.E) {F : Set α} (hFE : F ⊆ insert e N.E) (heF : e ∈ F) :
    (addColoop N e hN he).restrict F =
      addColoop (N.restrict (F \ {e})) e ⟨hN.ground_finite.subset
        (fun _x hx => (Set.mem_insert_iff.mp (hFE hx.1)).resolve_left hx.2)⟩
        (fun h => h.2 rfl) := by
  apply Matroid.ext_indep
  · rw [Matroid.restrict_ground_eq, addColoop_ground, Matroid.restrict_ground_eq,
      Set.insert_sdiff_singleton, Set.insert_eq_of_mem heF]
  · intro I _
    simp only [Matroid.restrict_indep_iff, addColoop_indep_iff, Matroid.restrict_ground_eq]
    constructor
    · rintro ⟨⟨_, hI⟩, hIF⟩
      have hsub : I ⊆ insert e (F \ {e}) := fun x hx => by
        by_cases hxe : x = e
        · subst hxe; exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ ⟨hIF hx, hxe⟩
      exact ⟨hsub, hI, fun x hx => ⟨hIF hx.1, hx.2⟩⟩
    · rintro ⟨hIsub, hI, _⟩
      refine ⟨⟨fun x hx => ?_, hI⟩, fun x hx => ?_⟩
      · rcases Set.mem_insert_iff.mp (hIsub hx) with rfl | hx'
        · exact Set.mem_insert _ _
        · exact hFE hx'.1
      · rcases Set.mem_insert_iff.mp (hIsub hx) with rfl | hx'
        · exact heF
        · exact hx'.1

private lemma mobius_addColoop {α : Type*} (N : Matroid α) (e : α) (hN : N.Finite)
    (he : e ∉ N.E) :
    ∀ (n : ℕ) {F : Set α}, (addColoop N e hN he).IsFlat F →
      ((insert e N.E) \ F).ncard = n →
      mobius (addColoop N e hN he) F (insert e N.E) =
        if e ∈ F then mobius N (F \ {e}) N.E else - mobius N F N.E := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro F hF hcard
    have hMfin := addColoop_finite N e hN he
    have htop_flat : (addColoop N e hN he).IsFlat (insert e N.E) := by
      rw [← addColoop_ground N e hN he]; exact (addColoop N e hN he).ground_isFlat
    have hFN : F ⊆ insert e N.E ∧ N.IsFlat (F \ {e}) := (addColoop_isFlat N e hN he F).mp hF
    by_cases heq : F = insert e N.E
    · subst heq
      rw [mobius]
      simp only [hMfin, hF, Set.Subset.rfl, and_self, ↓reduceDIte, ↓reduceIte,
        Set.mem_insert, Set.insert_sdiff_self_of_notMem he]
      rw [mobius]
      simp [hN, N.ground_isFlat]
    · rw [mobius]
      simp only [hMfin, hF, htop_flat, hFN.1, and_self, ↓reduceDIte, heq, ↓reduceIte]
      rw [Finset.sum_attach _ (fun H => mobius (addColoop N e hN he) H (insert e N.E))]
      have htop_N : N.IsFlat N.E := N.ground_isFlat
      by_cases heF : e ∈ F
      · rw [if_pos heF]
        have hFsub : F \ {e} ≠ N.E := by
          intro heq'
          apply heq
          ext x
          by_cases hxe : x = e
          · subst hxe; simp [heF]
          · have hx := Set.ext_iff.mp heq' x
            simpa [hxe] using hx
        have hsum_eq : (∑ H ∈ (flats (addColoop N e hN he)).filter
            (fun H => F ⊂ H ∧ H ⊆ insert e N.E),
            mobius (addColoop N e hN he) H (insert e N.E)) =
            ∑ H' ∈ (flats N).filter (fun H' => F \ {e} ⊂ H' ∧ H' ⊆ N.E), mobius N H' N.E := by
          have hbij : ((flats (addColoop N e hN he)).filter (fun H => F ⊂ H ∧ H ⊆ insert e N.E)) =
              ((flats N).filter (fun H' => F \ {e} ⊂ H' ∧ H' ⊆ N.E)).image (insert e) := by
            ext H
            simp only [Finset.mem_filter, mem_flats_iff hMfin, mem_flats_iff hN,
              addColoop_isFlat, Finset.mem_image]
            constructor
            · rintro ⟨⟨hHE, hHflat⟩, hFH, hHsub⟩
              have heH : e ∈ H := hFH.subset heF
              refine ⟨H \ {e}, ⟨hHflat, ?_, ?_⟩, Set.insert_sdiff_singleton.trans (by
                rw [Set.insert_eq_of_mem heH]) |> fun _ => by simp [heH]⟩
              · rw [Set.ssubset_iff_subset_ne]
                refine ⟨Set.sdiff_subset_sdiff_left hFH.subset, ?_⟩
                intro heq'
                apply hFH.ne
                ext x
                by_cases hxe : x = e
                · subst hxe; exact iff_of_true heF heH
                · have hx := Set.ext_iff.mp heq' x
                  simpa [hxe] using hx
              · exact fun x hx => (Set.mem_insert_iff.mp (hHsub hx.1)).resolve_left hx.2
            · rintro ⟨H', ⟨hH'flat, hFH', hH'N⟩, rfl⟩
              refine ⟨⟨Set.insert_subset (Set.mem_insert _ _) (hH'N.trans (Set.subset_insert _ _)),
                by rw [Set.insert_sdiff_self_of_notMem (fun h => he (hH'N h))]; exact hH'flat⟩, ?_,
                Set.insert_subset (Set.mem_insert _ _) (hH'N.trans (Set.subset_insert _ _))⟩
              rw [Set.ssubset_iff_subset_ne]
              refine ⟨fun x hx => by
                by_cases hxe : x = e
                · subst hxe; exact Set.mem_insert _ _
                · exact Set.mem_insert_of_mem _ (hFH'.subset ⟨hx, hxe⟩), ?_⟩
              intro heq'
              apply hFH'.ne
              rw [heq', Set.insert_sdiff_self_of_notMem (fun h => he (hH'N h))]
          rw [hbij, Finset.sum_image]
          · refine Finset.sum_congr rfl fun H' hH' => ?_
            have hmem := Finset.mem_filter.mp hH'
            have hH'flat := (mem_flats_iff hN H').mp hmem.1
            have heH' : e ∉ H' := fun h => he (hH'flat.subset_ground h)
            have hHflat : (addColoop N e hN he).IsFlat (insert e H') := by
              rw [addColoop_isFlat]
              refine ⟨Set.insert_subset (Set.mem_insert _ _)
                (hH'flat.subset_ground.trans (Set.subset_insert _ _)), ?_⟩
              rwa [Set.insert_sdiff_self_of_notMem heH']
            have hlt : ((insert e N.E) \ insert e H').ncard < n := by
              rw [← hcard]
              refine Set.ncard_lt_ncard ?_ ((hN.ground_finite.insert e).sdiff)
              rw [Set.ssubset_iff_subset_ne]
              refine ⟨Set.sdiff_subset_sdiff_right ?_, ?_⟩
              · intro x hx
                by_cases hxe : x = e
                · subst hxe; exact Set.mem_insert _ _
                · exact Set.mem_insert_of_mem _ (hmem.2.1.subset ⟨hx, hxe⟩)
              · intro heq'
                obtain ⟨x, hxH', hxF⟩ := Set.exists_of_ssubset hmem.2.1
                have hxe : x ≠ e := fun h => by subst h; exact he (hH'flat.subset_ground hxH')
                have hxmem : x ∈ insert e N.E \ F := ⟨Set.mem_insert_of_mem _ (hH'flat.subset_ground hxH'), fun h => hxF ⟨h, hxe⟩⟩
                rw [← heq'] at hxmem
                exact hxmem.2 (Set.mem_insert_of_mem _ hxH')
            have hrec := ih _ hlt hHflat rfl
            rw [hrec, if_pos (Set.mem_insert _ _), Set.insert_sdiff_self_of_notMem heH']
          · intro A hA B hB heq'
            have hAflat := (mem_flats_iff hN A).mp (Finset.mem_filter.mp hA).1
            have hBflat := (mem_flats_iff hN B).mp (Finset.mem_filter.mp hB).1
            have heA : e ∉ A := fun h => he (hAflat.subset_ground h)
            have heB : e ∉ B := fun h => he (hBflat.subset_ground h)
            have := congrArg (fun S => S \ {e}) heq'
            simpa [Set.insert_sdiff_self_of_notMem heA, Set.insert_sdiff_self_of_notMem heB] using this
        rw [hsum_eq]
        conv_rhs => rw [mobius]
        simp [hN, hFN.2, htop_N, hFN.2.subset_ground, hFsub]
        symm
        exact Finset.sum_attach _ (fun H => mobius N H N.E)
      · rw [if_neg heF]
        have hF_N : F ⊆ N.E := fun x hx => (Set.mem_insert_iff.mp (hFN.1 hx)).resolve_left
          (fun h => by subst h; exact heF hx)
        have hFN_flat : N.IsFlat F := by
          have := hFN.2
          rwa [Set.sdiff_singleton_eq_self heF] at this
        -- Split H into e ∈ H and e ∉ H
        let S_in := (flats (addColoop N e hN he)).filter (fun H => (F ⊂ H ∧ H ⊆ insert e N.E) ∧ e ∈ H)
        let S_out := (flats (addColoop N e hN he)).filter (fun H => (F ⊂ H ∧ H ⊆ insert e N.E) ∧ e ∉ H)
        have hpart : (flats (addColoop N e hN he)).filter (fun H => F ⊂ H ∧ H ⊆ insert e N.E) = S_in ∪ S_out := by
          ext H; simp [S_in, S_out]; tauto
        have hdisj : Disjoint S_in S_out := by
          rw [Finset.disjoint_left]; intro H h1 h2
          exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
        rw [hpart, Finset.sum_union hdisj]
        have h_out : (∑ H ∈ S_out, mobius (addColoop N e hN he) H (insert e N.E)) =
            ∑ H ∈ (flats N).filter (fun H => F ⊂ H ∧ H ⊆ N.E), - mobius N H N.E := by
          have hS_out : S_out = (flats N).filter (fun H => F ⊂ H ∧ H ⊆ N.E) := by
            ext H
            simp only [S_out, Finset.mem_filter, mem_flats_iff hMfin, mem_flats_iff hN,
              addColoop_isFlat]
            constructor
            · rintro ⟨⟨hHE, hHflat⟩, ⟨hFH, _⟩, heH⟩
              rw [Set.sdiff_singleton_eq_self heH] at hHflat
              exact ⟨hHflat, hFH, hHflat.subset_ground⟩
            · rintro ⟨hHflat, hFH, hHN⟩
              have heH : e ∉ H := fun h => he (hHN h)
              refine ⟨⟨hHN.trans (Set.subset_insert _ _), by rwa [Set.sdiff_singleton_eq_self heH]⟩,
                ⟨hFH, hHN.trans (Set.subset_insert _ _)⟩, heH⟩
          rw [hS_out]
          refine Finset.sum_congr rfl fun H hH => ?_
          have hmem := Finset.mem_filter.mp hH
          have hHflat := (mem_flats_iff hN H).mp hmem.1
          have heH : e ∉ H := fun h => he (hHflat.subset_ground h)
          have hHMflat : (addColoop N e hN he).IsFlat H := by
            rw [addColoop_isFlat]; exact ⟨hHflat.subset_ground.trans (Set.subset_insert _ _), by rwa [Set.sdiff_singleton_eq_self heH]⟩
          have hlt : ((insert e N.E) \ H).ncard < n := by
            rw [← hcard]
            refine Set.ncard_lt_ncard ?_ ((hN.ground_finite.insert e).sdiff)
            rw [Set.ssubset_iff_subset_ne]
            refine ⟨Set.sdiff_subset_sdiff_right hmem.2.1.subset, ?_⟩
            intro heq'
            obtain ⟨x, hxH, hxF⟩ := Set.exists_of_ssubset hmem.2.1
            have hxmem : x ∈ insert e N.E \ F := ⟨Set.mem_insert_of_mem _ (hHflat.subset_ground hxH), hxF⟩
            rw [← heq'] at hxmem
            exact hxmem.2 hxH
          have hrec := ih _ hlt hHMflat rfl
          rw [hrec, if_neg heH]
        have h_in : (∑ H ∈ S_in, mobius (addColoop N e hN he) H (insert e N.E)) =
            mobius N F N.E + ∑ H ∈ (flats N).filter (fun H => F ⊂ H ∧ H ⊆ N.E), mobius N H N.E := by
          have hS_in : S_in = insert (insert e F)
              (((flats N).filter (fun H => F ⊂ H ∧ H ⊆ N.E)).image (insert e)) := by
            ext H
            simp only [S_in, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
              mem_flats_iff hMfin, mem_flats_iff hN, addColoop_isFlat]
            constructor
            · rintro ⟨⟨hHE, hHflat⟩, ⟨hFH, hHN⟩, heH⟩
              by_cases hHFeq : H \ {e} = F
              · left
                ext x
                by_cases hxe : x = e
                · subst hxe; simp [heH]
                · have hx := Set.ext_iff.mp hHFeq x
                  simpa [hxe] using hx
              · right
                refine ⟨H \ {e}, ⟨hHflat, ?_, fun x hx => (Set.mem_insert_iff.mp (hHN hx.1)).resolve_left hx.2⟩, ?_⟩
                · rw [Set.ssubset_iff_subset_ne]
                  refine ⟨fun x hx => ⟨hFH.subset hx, fun h => by subst h; exact heF hx⟩, Ne.symm hHFeq⟩
                · ext x
                  by_cases hxe : x = e
                  · subst hxe; simp [heH]
                  · simp [hxe]
            · rintro (rfl | ⟨H', ⟨hH'flat, hFH', hH'N⟩, rfl⟩)
              · refine ⟨⟨Set.insert_subset (Set.mem_insert _ _) (hF_N.trans (Set.subset_insert _ _)),
                  by rwa [Set.insert_sdiff_self_of_notMem heF]⟩,
                  ⟨Set.ssubset_insert heF, Set.insert_subset (Set.mem_insert _ _) (hF_N.trans (Set.subset_insert _ _))⟩,
                  Set.mem_insert _ _⟩
              · have heH' : e ∉ H' := fun h => he (hH'N h)
                refine ⟨⟨Set.insert_subset (Set.mem_insert _ _) (hH'N.trans (Set.subset_insert _ _)),
                  by rwa [Set.insert_sdiff_self_of_notMem heH']⟩,
                  ⟨Set.ssubset_of_subset_of_ssubset hFH'.subset (Set.ssubset_insert heH'),
                   Set.insert_subset (Set.mem_insert _ _) (hH'N.trans (Set.subset_insert _ _))⟩,
                  Set.mem_insert _ _⟩
          have hnotmem : insert e F ∉ ((flats N).filter (fun H => F ⊂ H ∧ H ⊆ N.E)).image (insert e) := by
            rw [Finset.mem_image]
            rintro ⟨H', hH', heq'⟩
            have hH'N := (Finset.mem_filter.mp hH').2.2
            have heH' : e ∉ H' := fun h => he (hH'N h)
            have heqF : H' = F := by
              have := congrArg (fun S => S \ {e}) heq'
              simpa [Set.insert_sdiff_self_of_notMem heH', Set.insert_sdiff_self_of_notMem heF] using this
            exact (Finset.mem_filter.mp hH').2.1.ne heqF.symm
          rw [hS_in, Finset.sum_insert hnotmem, Finset.sum_image]
          · congr 1
            · have hFe_flat : (addColoop N e hN he).IsFlat (insert e F) := by
                rw [addColoop_isFlat]
                refine ⟨Set.insert_subset (Set.mem_insert _ _) (hF_N.trans (Set.subset_insert _ _)), ?_⟩
                rwa [Set.insert_sdiff_self_of_notMem heF]
              have hlt : ((insert e N.E) \ insert e F).ncard < n := by
                rw [← hcard]
                refine Set.ncard_lt_ncard ?_ ((hN.ground_finite.insert e).sdiff)
                rw [Set.ssubset_iff_subset_ne]
                refine ⟨Set.sdiff_subset_sdiff_right (Set.subset_insert _ _), ?_⟩
                intro heq'
                have hemem : e ∈ insert e N.E \ F := ⟨Set.mem_insert _ _, heF⟩
                rw [← heq'] at hemem
                exact hemem.2 (Set.mem_insert _ _)
              have hrec := ih _ hlt hFe_flat rfl
              rw [hrec, if_pos (Set.mem_insert _ _), Set.insert_sdiff_self_of_notMem heF]
            · refine Finset.sum_congr rfl fun H' hH' => ?_
              have hmem := Finset.mem_filter.mp hH'
              have hH'flat := (mem_flats_iff hN H').mp hmem.1
              have heH' : e ∉ H' := fun h => he (hH'flat.subset_ground h)
              have hHe_flat : (addColoop N e hN he).IsFlat (insert e H') := by
                rw [addColoop_isFlat]
                refine ⟨Set.insert_subset (Set.mem_insert _ _) (hH'flat.subset_ground.trans (Set.subset_insert _ _)), ?_⟩
                rwa [Set.insert_sdiff_self_of_notMem heH']
              have hlt : ((insert e N.E) \ insert e H').ncard < n := by
                rw [← hcard]
                refine Set.ncard_lt_ncard ?_ ((hN.ground_finite.insert e).sdiff)
                rw [Set.ssubset_iff_subset_ne]
                refine ⟨Set.sdiff_subset_sdiff_right (fun x hx => Set.mem_insert_of_mem _ (hmem.2.1.subset hx)), ?_⟩
                intro heq'
                have hemem : e ∈ insert e N.E \ F := ⟨Set.mem_insert _ _, heF⟩
                rw [← heq'] at hemem
                exact hemem.2 (Set.mem_insert _ _)
              have hrec := ih _ hlt hHe_flat rfl
              rw [hrec, if_pos (Set.mem_insert _ _), Set.insert_sdiff_self_of_notMem heH']
          · intro A hA B hB heq'
            have hAN := (Finset.mem_filter.mp hA).2.2
            have hBN := (Finset.mem_filter.mp hB).2.2
            have := congrArg (fun S => S \ {e}) heq'
            simpa [Set.insert_sdiff_self_of_notMem (fun h => he (hAN h)),
              Set.insert_sdiff_self_of_notMem (fun h => he (hBN h))] using this
        rw [h_in, h_out, Finset.sum_neg_distrib]
        ring

private lemma invKL_addColoop {α : Type*} :
    ∀ (n : ℕ) (N : Matroid α) (e : α) (hN : N.Finite) (he : e ∉ N.E),
      N.Loopless → N.E.ncard = n → invKL (addColoop N e hN he) = invKL N := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro N e hN he hloop hcard
    have hMfin := addColoop_finite N e hN he
    have hrk : rk (addColoop N e hN he) = rk N + 1 := addColoop_rk N e hN he
    by_cases hrk0 : rk N = 0
    · have hNE : N.E = ∅ := by
        by_contra hne
        obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
        have h1 : N.eRank = 0 := by
          rw [eRank_eq_coe_rk hN, hrk0]; rfl
        have hloopy : N = Matroid.loopyOn N.E := Matroid.eRank_eq_zero_iff.mp h1
        have hle : N.E = ∅ := Matroid.loopyOn_isLoopless_iff.mp (hloopy ▸ hloop)
        exact hne hle
      have hMfree : addColoop N e hN he = Matroid.freeOn {e} := by
        apply Matroid.ext_indep
        · rw [addColoop_ground, hNE, Matroid.freeOn_ground]; ext x; simp
        · intro I _
          have hpair : insert e (∅ : Set α) = ({e} : Set α) := by ext y; simp
          rw [addColoop_indep_iff, Matroid.freeOn_indep_iff, hNE, hpair]
          constructor
          · exact fun h => h.1
          · intro hIe
            refine ⟨hIe, ?_⟩
            have hdiff : I \ {e} = ∅ := by
              ext x
              simp only [Set.mem_sdiff, Set.mem_singleton_iff]
              exact ⟨fun hx => absurd (hIe hx.1) hx.2, fun h => False.elim h⟩
            rw [hdiff]
            exact N.empty_indep
      rw [invKL_of_rk_zero hN hrk0, hMfree]
      exact invKL_freeOn 1 (Set.finite_singleton e) (Set.ncard_singleton e)
    · have hrk_pos : 0 < rk N := Nat.pos_of_ne_zero hrk0
      have hrkM_pos : 0 < rk (addColoop N e hN he) := by omega
      apply invKL_unique hMfin hrkM_pos (invKL N)
      · intro i hi
        exact invKL_coeff_ge hN hrk_pos (by omega)
      · -- Compute RPoly (addColoop N e hN he) = (1 + X) * RPoly N + X * invKL N
        have hR : RPoly (addColoop N e hN he) =
            (1 + Polynomial.X) * RPoly N + Polynomial.X * invKL N := by
          rw [RPoly_eq_sum]
          let S_in := (flats (addColoop N e hN he)).filter (fun F => F ≠ (addColoop N e hN he).E ∧ e ∈ F)
          let S_out := (flats (addColoop N e hN he)).filter (fun F => F ≠ (addColoop N e hN he).E ∧ e ∉ F)
          have hpart : (flats (addColoop N e hN he)).filter (fun F => F ≠ (addColoop N e hN he).E) =
              S_in ∪ S_out := by
            ext F; simp [S_in, S_out]; tauto
          have hdisj : Disjoint S_in S_out := by
            rw [Finset.disjoint_left]; intro F h1 h2
            exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
          rw [hpart, Finset.sum_union hdisj]
          -- Sum over S_in equals RPoly N
          have hS_in : S_in = ((flats N).filter (fun F => F ≠ N.E)).image (insert e) := by
            ext F
            dsimp only [S_in]
            rw [Finset.mem_filter, mem_flats_iff hMfin, addColoop_isFlat,
              addColoop_ground, Finset.mem_image]
            simp only [Finset.mem_filter, mem_flats_iff hN]
            constructor
            · rintro ⟨⟨_, hFflat⟩, hFne, heF⟩
              refine ⟨F \ {e}, ⟨hFflat, ?_⟩, ?_⟩
              · intro heq
                apply hFne
                ext x
                by_cases hxe : x = e
                · subst hxe; simp [heF]
                · have := Set.ext_iff.mp heq x; simpa [hxe] using this
              · ext x; by_cases hxe : x = e <;> simp [hxe, heF]
            · rintro ⟨F', ⟨hF'flat, hF'ne⟩, rfl⟩
              have heF' : e ∉ F' := fun h => he (hF'flat.subset_ground h)
              refine ⟨⟨Set.insert_subset (Set.mem_insert _ _)
                (hF'flat.subset_ground.trans (Set.subset_insert _ _)),
                by rwa [Set.insert_sdiff_self_of_notMem heF']⟩, ?_, Set.mem_insert _ _⟩
              intro heq
              apply hF'ne
              have := congrArg (fun S => S \ {e}) heq
              simpa [Set.insert_sdiff_self_of_notMem heF', Set.insert_sdiff_self_of_notMem he] using this
          have hsum_in : (∑ F ∈ S_in,
              Polynomial.C ((-1 : ℤ) ^ (rk (addColoop N e hN he) - flatRk (addColoop N e hN he) F) *
                mobius (addColoop N e hN he) F (addColoop N e hN he).E) *
              Polynomial.X ^ (rk (addColoop N e hN he) - flatRk (addColoop N e hN he) F) *
              invKL ((addColoop N e hN he).restrict F)) = RPoly N := by
            rw [hS_in, Finset.sum_image, RPoly_eq_sum]
            · refine Finset.sum_congr rfl fun F hF => ?_
              have hmem := Finset.mem_filter.mp hF
              have hFflat := (mem_flats_iff hN F).mp hmem.1
              have heF : e ∉ F := fun h => he (hFflat.subset_ground h)
              have hFe_flat : (addColoop N e hN he).IsFlat (insert e F) := by
                rw [addColoop_isFlat]
                refine ⟨Set.insert_subset (Set.mem_insert _ _)
                  (hFflat.subset_ground.trans (Set.subset_insert _ _)), ?_⟩
                rwa [Set.insert_sdiff_self_of_notMem heF]
              have hflat_rk : flatRk (addColoop N e hN he) (insert e F) = flatRk N F + 1 := by
                unfold flatRk
                rw [addColoop_eRk N e hN he (Set.insert_subset (Set.mem_insert _ _)
                  (hFflat.subset_ground.trans (Set.subset_insert _ _))),
                  Set.insert_sdiff_self_of_notMem heF, if_pos (Set.mem_insert _ _)]
                have : N.Finite := hN
                have htop : N.eRk F ≠ ⊤ := (Matroid.RankFinite.isRkFinite F).eRk_lt_top.ne
                rw [← ENat.natCast_toNat htop]
                rfl
              have hmob := mobius_addColoop N e hN he _ hFe_flat rfl
              rw [addColoop_ground, hmob, if_pos (Set.mem_insert _ _),
                Set.insert_sdiff_self_of_notMem heF, hrk, hflat_rk]
              have hsub_eq : rk N + 1 - (flatRk N F + 1) = rk N - flatRk N F := by omega
              rw [hsub_eq]
              have hrest : (addColoop N e hN he).restrict (insert e F) =
                  addColoop (N.restrict F) e ⟨hN.ground_finite.subset hFflat.subset_ground⟩ heF := by
                have := addColoop_restrict_mem N e hN he
                  (Set.insert_subset (Set.mem_insert _ _)
                    (hFflat.subset_ground.trans (Set.subset_insert _ _)))
                  (Set.mem_insert _ _)
                have hdiff : insert e F \ {e} = F := Set.insert_sdiff_self_of_notMem heF
                convert this using 2; simp [hdiff]
              have hlt : F.ncard < n := by
                rw [← hcard]
                exact Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr
                  ⟨hFflat.subset_ground, hmem.2⟩) hN.ground_finite
              have hF_loop : (N.restrict F).Loopless :=
                (Matroid.restrict_isRestriction N F hFflat.subset_ground).loopless
              have hinv := ih F.ncard hlt (N.restrict F) e
                ⟨hN.ground_finite.subset hFflat.subset_ground⟩ heF hF_loop rfl
              rw [hrest, hinv]
            · intro A hA B hB heq'
              have hAN := (mem_flats_iff hN A).mp (Finset.mem_filter.mp hA).1 |>.subset_ground
              have hBN := (mem_flats_iff hN B).mp (Finset.mem_filter.mp hB).1 |>.subset_ground
              have := congrArg (fun S => S \ {e}) heq'
              simpa [Set.insert_sdiff_self_of_notMem (fun h => he (hAN h)),
                Set.insert_sdiff_self_of_notMem (fun h => he (hBN h))] using this
          -- Split S_out into N.E and proper subflats of N
          have hS_out2 : S_out = insert N.E ((flats N).filter (fun F => F ≠ N.E)) := by
            ext F
            rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_filter,
              mem_flats_iff hMfin, addColoop_isFlat, addColoop_ground, mem_flats_iff hN]
            constructor
            · rintro ⟨⟨_, hFflat⟩, _, heF⟩
              rw [Set.sdiff_singleton_eq_self heF] at hFflat
              tauto
            · rintro (rfl | ⟨hFflat, _⟩)
              · exact ⟨⟨Set.subset_insert _ _, by rw [Set.sdiff_singleton_eq_self he]; exact N.ground_isFlat⟩,
                  fun heq => he (by rw [heq]; exact Set.mem_insert _ _), he⟩
              · have heF : e ∉ F := fun h => he (hFflat.subset_ground h)
                exact ⟨⟨hFflat.subset_ground.trans (Set.subset_insert _ _),
                  by rwa [Set.sdiff_singleton_eq_self heF]⟩,
                  fun heq => heF (by rw [heq]; exact Set.mem_insert _ _), heF⟩
          have hnotmem_out : N.E ∉ (flats N).filter (fun F => F ≠ N.E) := by
            simp
          have hsum_out : (∑ F ∈ S_out,
              Polynomial.C ((-1 : ℤ) ^ (rk (addColoop N e hN he) - flatRk (addColoop N e hN he) F) *
                mobius (addColoop N e hN he) F (addColoop N e hN he).E) *
              Polynomial.X ^ (rk (addColoop N e hN he) - flatRk (addColoop N e hN he) F) *
              invKL ((addColoop N e hN he).restrict F)) =
              Polynomial.X * invKL N + Polynomial.X * RPoly N := by
            rw [hS_out2, Finset.sum_insert hnotmem_out]
            have hNE_term :
                Polynomial.C ((-1 : ℤ) ^ (rk (addColoop N e hN he) - flatRk (addColoop N e hN he) N.E) *
                  mobius (addColoop N e hN he) N.E (addColoop N e hN he).E) *
                Polynomial.X ^ (rk (addColoop N e hN he) - flatRk (addColoop N e hN he) N.E) *
                invKL ((addColoop N e hN he).restrict N.E) =
                Polynomial.X * invKL N := by
              have hNE_flat : (addColoop N e hN he).IsFlat N.E := by
                rw [addColoop_isFlat]
                exact ⟨Set.subset_insert _ _, by rw [Set.sdiff_singleton_eq_self he]; exact N.ground_isFlat⟩
              have hflat_NE : flatRk (addColoop N e hN he) N.E = rk N := by
                unfold flatRk rk
                rw [addColoop_eRk N e hN he (Set.subset_insert _ _),
                  Set.sdiff_singleton_eq_self he, if_neg he, add_zero, Matroid.eRank_def]
              have hmob_NE : mobius (addColoop N e hN he) N.E (insert e N.E) = -1 := by
                rw [mobius_addColoop N e hN he _ hNE_flat rfl, if_neg he, mobius]
                simp [hN, N.ground_isFlat]
              have hrest_NE : (addColoop N e hN he).restrict N.E = N := by
                rw [addColoop_restrict_notMem N e hN he Set.Subset.rfl, Matroid.restrict_ground_eq_self]
              rw [addColoop_ground, hmob_NE, hflat_NE, hrk, hrest_NE]
              simp
            have hrest_out : (∑ F ∈ (flats N).filter (fun F => F ≠ N.E),
                Polynomial.C ((-1 : ℤ) ^ (rk (addColoop N e hN he) - flatRk (addColoop N e hN he) F) *
                  mobius (addColoop N e hN he) F (addColoop N e hN he).E) *
                Polynomial.X ^ (rk (addColoop N e hN he) - flatRk (addColoop N e hN he) F) *
                invKL ((addColoop N e hN he).restrict F)) =
                Polynomial.X * RPoly N := by
              rw [RPoly_eq_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun F hF => ?_
              have hmem := Finset.mem_filter.mp hF
              have hFflat := (mem_flats_iff hN F).mp hmem.1
              have heF : e ∉ F := fun h => he (hFflat.subset_ground h)
              have hFMflat : (addColoop N e hN he).IsFlat F := by
                rw [addColoop_isFlat]
                exact ⟨hFflat.subset_ground.trans (Set.subset_insert _ _),
                  by rwa [Set.sdiff_singleton_eq_self heF]⟩
              have hflat_F : flatRk (addColoop N e hN he) F = flatRk N F := by
                unfold flatRk
                rw [addColoop_eRk N e hN he (hFflat.subset_ground.trans (Set.subset_insert _ _)),
                  Set.sdiff_singleton_eq_self heF, if_neg heF, add_zero]
              have hmob_F : mobius (addColoop N e hN he) F (insert e N.E) = - mobius N F N.E := by
                rw [mobius_addColoop N e hN he _ hFMflat rfl, if_neg heF]
              have hle : flatRk N F ≤ rk N := flatRk_le_rk hN hFflat.subset_ground
              have hsub_eq : rk N + 1 - flatRk N F = (rk N - flatRk N F) + 1 := by omega
              rw [addColoop_ground, hmob_F, hflat_F, hrk, hsub_eq,
                addColoop_restrict_notMem N e hN he hFflat.subset_ground]
              have hsign : (-1 : ℤ) ^ ((rk N - flatRk N F) + 1) * (- mobius N F N.E) =
                  (-1 : ℤ) ^ (rk N - flatRk N F) * mobius N F N.E := by
                rw [pow_succ]; ring
              rw [hsign, pow_succ]
              ring
            rw [hNE_term, hrest_out]
          rw [hsum_in, hsum_out]
          ring
        rw [hR]
        have hY : invKL N + ((1 + Polynomial.X) * RPoly N + Polynomial.X * invKL N) =
            (1 + Polynomial.X) * (invKL N + RPoly N) := by ring
        rw [hY]
        intro i hi
        have hmul : ∀ j : ℕ, ((1 + Polynomial.X) * (invKL N + RPoly N)).coeff j =
            (invKL N + RPoly N).coeff j +
              if j = 0 then 0 else (invKL N + RPoly N).coeff (j - 1) := by
          intro j
          have hex : (1 + Polynomial.X) * (invKL N + RPoly N) =
              (invKL N + RPoly N) + Polynomial.X ^ 1 * (invKL N + RPoly N) := by ring
          rw [hex, Polynomial.coeff_add, coeff_X_pow_mul_eq]
          split_ifs <;> simp_all
        rw [hrk] at hi ⊢
        rw [hmul i, hmul (rk N + 1 - i)]
        have htop0 : (invKL N + RPoly N).coeff (rk N + 1) = 0 := by
          rw [Polynomial.coeff_add, invKL_coeff_ge hN hrk_pos (by omega),
            RPoly_coeff_gt hN (rk N + 1) (by omega), add_zero]
        have hpal := invKL_palindromic hN hrk_pos
        by_cases hi0 : i = 0
        · subst hi0
          simp only [Nat.sub_zero, ↓reduceIte, add_zero]
          have hsub : rk N + 1 ≠ 0 := by omega
          rw [if_neg hsub, htop0, zero_add]
          simpa using hpal 0 (Nat.zero_le _)
        · by_cases hi_top : i = rk N + 1
          · subst hi_top
            simp only [Nat.sub_self, ↓reduceIte, add_zero]
            have hne0 : rk N + 1 ≠ 0 := by omega
            rw [if_neg hne0, htop0, zero_add]
            simpa using (hpal 0 (Nat.zero_le _)).symm
          · rw [if_neg hi0, if_neg (by omega)]
            have h1 := hpal i (by omega)
            have h2 := hpal (i - 1) (by omega)
            have hsub : rk N + 1 - i - 1 = rk N - i := by omega
            have hsub2 : rk N - (i - 1) = rk N + 1 - i := by omega
            rw [hsub, ← hsub2]
            omega

-- Uniform circuit matroid U_{k-1, k}

private noncomputable def circuitOnIndep {α : Type*} (C : Set α) (hC : C.Finite)
    (hC2 : 2 ≤ C.ncard) : IndepMatroid α :=
  IndepMatroid.ofFinite hC
    (fun I => I ⊆ C ∧ I ≠ C)
    ⟨Set.empty_subset _, fun h => by rw [← h, Set.ncard_empty] at hC2; omega⟩
    (fun I J hJ hIJ => ⟨hIJ.trans hJ.1, fun h => by
      subst h; exact hJ.2 (Set.Subset.antisymm hJ.1 hIJ)⟩)
    (fun I J hI hJ hlt => by
      have hJfin : J.Finite := hC.subset hJ.1
      have hIfin : I.Finite := hC.subset hI.1
      have hJlt : J.ncard < C.ncard := by
        have hle := Set.ncard_le_ncard hJ.1 hC
        by_contra hge
        have heq : J.ncard = C.ncard := by omega
        exact hJ.2 (Set.eq_of_subset_of_ncard_le hJ.1 (by omega) hC)
      have hIdiff : (J \ I).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
        have hle := Set.ncard_le_ncard hemp hIfin
        omega
      obtain ⟨e, heJ, heI⟩ := hIdiff
      refine ⟨e, heJ, heI, Set.insert_subset (hJ.1 heJ) hI.1, ?_⟩
      intro heq
      have hcard_ins : (insert e I).ncard = I.ncard + 1 := Set.ncard_insert_of_notMem heI hIfin
      rw [heq] at hcard_ins
      omega)
    (fun I hI => hI.1)

private noncomputable def circuitOn {α : Type*} (C : Set α) (hC : C.Finite)
    (hC2 : 2 ≤ C.ncard) : Matroid α :=
  (circuitOnIndep C hC hC2).matroid

private lemma circuitOn_ground {α : Type*} (C : Set α) (hC : C.Finite) (hC2 : 2 ≤ C.ncard) :
    (circuitOn C hC hC2).E = C := rfl

private lemma circuitOn_indep_iff {α : Type*} (C : Set α) (hC : C.Finite) (hC2 : 2 ≤ C.ncard)
    (I : Set α) : (circuitOn C hC hC2).Indep I ↔ I ⊆ C ∧ I ≠ C := by
  simp [circuitOn, circuitOnIndep]

private lemma circuitOn_finite {α : Type*} (C : Set α) (hC : C.Finite) (hC2 : 2 ≤ C.ncard) :
    (circuitOn C hC hC2).Finite := ⟨hC⟩

private lemma circuitOn_loopless {α : Type*} (C : Set α) (hC : C.Finite) (hC2 : 2 ≤ C.ncard) :
    (circuitOn C hC hC2).Loopless := by
  rw [Matroid.loopless_iff_forall_isNonloop]
  intro e he
  rw [← Matroid.indep_singleton, circuitOn_indep_iff]
  refine ⟨Set.singleton_subset_iff.mpr he, ?_⟩
  intro heq
  rw [← heq, Set.ncard_singleton] at hC2
  omega

private lemma circuitOn_eRk {α : Type*} (C : Set α) (hC : C.Finite) (hC2 : 2 ≤ C.ncard)
    {X : Set α} (hXC : X ⊆ C) :
    (circuitOn C hC hC2).eRk X = if X = C then ((C.ncard - 1 : ℕ) : ℕ∞) else (X.ncard : ℕ∞) := by
  by_cases hX : X = C
  · subst X
    rw [if_pos rfl]
    obtain ⟨e, he⟩ : Set.Nonempty C := Set.nonempty_of_ncard_ne_zero (by omega)
    have hI : (circuitOn C hC hC2).Indep (C \ {e}) := by
      rw [circuitOn_indep_iff]
      refine ⟨Set.sdiff_subset, fun h => by
        have := Set.mem_sdiff_singleton.mp (by rw [← h] at he; exact he : e ∈ C \ {e})
        exact this.2 rfl⟩
    have hbas : (circuitOn C hC hC2).IsBasis (C \ {e}) C := by
      rw [Matroid.isBasis_iff (by rw [circuitOn_ground])]
      refine ⟨hI, Set.sdiff_subset, fun J hJ hIJ hJC => ?_⟩
      have hJne : J ≠ C := (circuitOn_indep_iff C hC hC2 J).mp hJ |>.2
      by_contra hne
      have heJ : e ∈ J := by
        by_contra heJ'
        apply hne
        exact Set.Subset.antisymm hIJ (fun x hx => ⟨hJC hx, fun h => by subst h; exact heJ' hx⟩)
      apply hJne
      exact Set.Subset.antisymm hJC (fun x hx => by
        by_cases hxe : x = e
        · subst hxe; exact heJ
        · exact hIJ ⟨hx, hxe⟩)
    rw [← hbas.encard_eq_eRk, encard_eq_coe_ncard hC.sdiff, Set.ncard_sdiff_singleton_of_mem he]
  · rw [if_neg hX]
    have hI : (circuitOn C hC hC2).Indep X := by
      rw [circuitOn_indep_iff]; exact ⟨hXC, hX⟩
    rw [hI.eRk_eq_encard, encard_eq_coe_ncard (hC.subset hXC)]

private lemma circuitOn_rk {α : Type*} (C : Set α) (hC : C.Finite) (hC2 : 2 ≤ C.ncard) :
    rk (circuitOn C hC hC2) = C.ncard - 1 := by
  unfold rk
  rw [Matroid.eRank_def, circuitOn_ground, circuitOn_eRk C hC hC2 Set.Subset.rfl, if_pos rfl]
  exact ENat.toNat_natCast _

private lemma circuitOn_isFlat {α : Type*} (C : Set α) (hC : C.Finite) (hC2 : 2 ≤ C.ncard)
    (F : Set α) :
    (circuitOn C hC hC2).IsFlat F ↔ F = C ∨ (F ⊆ C ∧ F.ncard ≤ C.ncard - 2) := by
  have hMfin := circuitOn_finite C hC hC2
  rw [isFlat_iff_eRk_lt hMfin, circuitOn_ground]
  constructor
  · rintro ⟨hFC, hgt⟩
    by_cases hF : F = C
    · exact Or.inl hF
    · right
      refine ⟨hFC, ?_⟩
      by_contra hge
      have hcard : F.ncard = C.ncard - 1 := by
        have hlt := Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨hFC, hF⟩) hC
        omega
      have hdiff : (C \ F).ncard = 1 := by
        rw [Set.ncard_sdiff hFC (hC.subset hFC)]; omega
      obtain ⟨e, heC, heF⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (C \ F).ncard ≠ 0)
      have hlt := hgt e ⟨heC, heF⟩
      have hins : insert e F = C := by
        have hsub := Set.insert_subset heC hFC
        have hcard_ins : (insert e F).ncard = C.ncard := by
          rw [Set.ncard_insert_of_notMem heF (hC.subset hFC)]; omega
        exact Set.eq_of_subset_of_ncard_le hsub (by omega) hC
      rw [hins, circuitOn_eRk C hC hC2 Set.Subset.rfl, if_pos rfl,
        circuitOn_eRk C hC hC2 hFC, if_neg hF, hcard] at hlt
      exact lt_irrefl _ hlt
  · rintro (rfl | ⟨hFC, hFcard⟩)
    · exact ⟨Set.Subset.rfl, fun _ he => False.elim (he.2 he.1)⟩
    · have hFne : F ≠ C := fun h => by subst h; omega
      refine ⟨hFC, fun e he => ?_⟩
      have hsub := Set.insert_subset he.1 hFC
      have hins_ne : insert e F ≠ C := by
        intro heq
        have hcard_ins : (insert e F).ncard = F.ncard + 1 :=
          Set.ncard_insert_of_notMem he.2 (hC.subset hFC)
        rw [heq] at hcard_ins
        omega
      rw [circuitOn_eRk C hC hC2 hsub, if_neg hins_ne,
        circuitOn_eRk C hC hC2 hFC, if_neg hFne,
        Set.ncard_insert_of_notMem he.2 (hC.subset hFC)]
      norm_cast
      omega

private lemma circuitOn_restrict_proper {α : Type*} (C : Set α) (hC : C.Finite)
    (hC2 : 2 ≤ C.ncard) {F : Set α} (hFC : F ⊆ C) (hFne : F ≠ C) :
    (circuitOn C hC hC2).restrict F = Matroid.freeOn F := by
  apply Matroid.ext_indep
  · rfl
  · intro I _
    simp only [Matroid.restrict_indep_iff, circuitOn_indep_iff, Matroid.freeOn_indep_iff]
    constructor
    · exact fun h => h.2
    · intro hIF
      exact ⟨⟨hIF.trans hFC, fun heq => hFne (Set.Subset.antisymm hFC (heq ▸ hIF))⟩, hIF⟩

private lemma mobius_circuitOn {α : Type*} (C : Set α) (hC : C.Finite) (hC2 : 2 ≤ C.ncard) :
    ∀ (n : ℕ) {F : Set α}, F ⊆ C → F.ncard ≤ C.ncard - 2 → (C \ F).ncard = n →
      mobius (circuitOn C hC hC2) F C =
        (-1 : ℤ) ^ (n - 1) * ((n : ℤ) - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro F hFC hFle hcard
    have hMfin := circuitOn_finite C hC hC2
    have hFflat : (circuitOn C hC hC2).IsFlat F :=
      (circuitOn_isFlat C hC hC2 F).mpr (Or.inr ⟨hFC, hFle⟩)
    have hCflat : (circuitOn C hC hC2).IsFlat C :=
      (circuitOn_isFlat C hC hC2 C).mpr (Or.inl rfl)
    have hFleC : F.ncard ≤ C.ncard := Set.ncard_le_ncard hFC hC
    have hn_eq : n = C.ncard - F.ncard := by
      rw [← hcard, Set.ncard_sdiff hFC (hC.subset hFC)]
    have hn2 : 2 ≤ n := by omega
    have hFne : F ≠ C := fun h => by subst h; simp at hcard; omega
    rw [mobius]
    simp only [hMfin, hFflat, hCflat, hFC, and_self, ↓reduceDIte, hFne, ↓reduceIte]
    rw [Finset.sum_attach _ (fun H => mobius (circuitOn C hC hC2) H C)]
    have hCFfin : (C \ F).Finite := hC.sdiff
    let s := hCFfin.toFinset
    have hs_card : s.card = n := by rw [← hcard, Set.ncard_eq_toFinset_card _ hCFfin]
    have hs_ge2 : 2 ≤ s.card := by omega
    have hfilt : (flats (circuitOn C hC hC2)).filter (fun H => F ⊂ H ∧ H ⊆ C) =
        (s.powerset.filter (fun T => T ≠ ∅ ∧ T.card ≠ n - 1)).image
          (fun T : Finset α => F ∪ (T : Set α)) := by
      ext H
      simp only [Finset.mem_filter, mem_flats_iff hMfin, circuitOn_isFlat, Finset.mem_image,
        Finset.mem_powerset]
      constructor
      · rintro ⟨hHflat, hFH, hHC⟩
        have hHFfin : (H \ F).Finite := (hC.subset hHC).sdiff
        refine ⟨hHFfin.toFinset, ⟨?_, ?_, ?_⟩, ?_⟩
        · intro x hx
          rw [hCFfin.mem_toFinset]; rw [hHFfin.mem_toFinset] at hx
          exact ⟨hHC hx.1, hx.2⟩
        · intro h0
          obtain ⟨x, hxH, hxF⟩ := Set.exists_of_ssubset hFH
          have : x ∈ hHFfin.toFinset := hHFfin.mem_toFinset.mpr ⟨hxH, hxF⟩
          rw [h0] at this; exact Finset.notMem_empty x this
        · have hcard_H : hHFfin.toFinset.card = H.ncard - F.ncard := by
            rw [← Set.ncard_eq_toFinset_card _ hHFfin,
              Set.ncard_sdiff hFH.subset (hC.subset (hFH.subset.trans hHC))]
          have hFleH : F.ncard ≤ H.ncard := Set.ncard_le_ncard hFH.subset (hC.subset hHC)
          rw [hcard_H]
          rcases hHflat with rfl | ⟨_, hHle⟩
          · omega
          · omega
        · ext x
          simp only [Set.mem_union, Finset.mem_coe, hHFfin.mem_toFinset, Set.mem_sdiff]
          have := hFH.subset
          tauto
      · rintro ⟨T, ⟨hTs, hTne, hTc⟩, rfl⟩
        have hTsub : (T : Set α) ⊆ C \ F := fun x hx => hCFfin.mem_toFinset.mp (hTs hx)
        have hsubC : F ∪ (T : Set α) ⊆ C := Set.union_subset hFC (hTsub.trans Set.sdiff_subset)
        have hdisj : Disjoint F (T : Set α) := by
          rw [Set.disjoint_left]; intro x hxF hxT; exact (hTsub hxT).2 hxF
        have hcard_FT : (F ∪ (T : Set α)).ncard = F.ncard + T.card := by
          rw [Set.ncard_union_eq hdisj (hC.subset hFC) (Finset.finite_toSet T), Set.ncard_coe_finset]
        have hTle : T.card ≤ n := by rw [← hs_card]; exact Finset.card_le_card hTs
        refine ⟨?_, ?_, hsubC⟩
        · by_cases hTm : T.card = n
          · left
            have hTeq : T = s := Finset.eq_of_subset_of_card_le hTs (by omega)
            subst hTeq
            ext x
            simp only [Set.mem_union, Finset.mem_coe, s, hCFfin.mem_toFinset, Set.mem_sdiff]
            constructor
            · rintro (hx | hx); exact hFC hx; exact hx.1
            · intro hx; by_cases hxF : x ∈ F; exact Or.inl hxF; exact Or.inr ⟨hx, hxF⟩
          · right
            refine ⟨hsubC, ?_⟩
            omega
        · rw [Set.ssubset_iff_subset_ne]
          refine ⟨Set.subset_union_left, ?_⟩
          intro heq'
          obtain ⟨x, hxT⟩ := Finset.nonempty_iff_ne_empty.mpr hTne
          have hxF : x ∈ F := by rw [heq']; exact Set.mem_union_right F hxT
          exact (hTsub hxT).2 hxF
    rw [hfilt, Finset.sum_image]
    · have hterm : ∀ T ∈ s.powerset.filter (fun T => T ≠ ∅ ∧ T.card ≠ n - 1),
          mobius (circuitOn C hC hC2) (F ∪ (T : Set α)) C =
            - ((-1 : ℤ) ^ (n - T.card) * ((n : ℤ) - 1 - (T.card : ℤ))) := by
        intro T hT
        have hmem := Finset.mem_filter.mp hT
        have hTs := Finset.mem_powerset.mp hmem.1
        have hTsub : (T : Set α) ⊆ C \ F := fun x hx => hCFfin.mem_toFinset.mp (hTs hx)
        have hsubC : F ∪ (T : Set α) ⊆ C := Set.union_subset hFC (hTsub.trans Set.sdiff_subset)
        have hTle : T.card ≤ n := by rw [← hs_card]; exact Finset.card_le_card hTs
        by_cases hTm : T.card = n
        · have hTeq : T = s := Finset.eq_of_subset_of_card_le hTs (by omega)
          subst hTeq
          have hFeq : F ∪ (s : Set α) = C := by
            ext x; simp only [Set.mem_union, Finset.mem_coe, s, hCFfin.mem_toFinset, Set.mem_sdiff]
            constructor
            · rintro (hx | hx); exact hFC hx; exact hx.1
            · intro hx; by_cases hxF : x ∈ F; exact Or.inl hxF; exact Or.inr ⟨hx, hxF⟩
          rw [hFeq, mobius]
          simp only [hMfin, hCflat, Set.Subset.rfl, and_self, ↓reduceDIte, ↓reduceIte, hs_card]
          simp
        · have hTpos : 0 < T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hmem.2.1)
          have hdisj : Disjoint F (T : Set α) := by
            rw [Set.disjoint_left]; intro x hxF hxT; exact (hTsub hxT).2 hxF
          have hcard_FT : (F ∪ (T : Set α)).ncard = F.ncard + T.card := by
            rw [Set.ncard_union_eq hdisj (hC.subset hFC) (Finset.finite_toSet T), Set.ncard_coe_finset]
          have hCF_eq : C \ (F ∪ (T : Set α)) = (s \ T : Finset α) := by
            ext x; simp only [Set.mem_sdiff, Set.mem_union, Finset.mem_coe, Finset.mem_sdiff,
              s, hCFfin.mem_toFinset]
            tauto
          have hcard_rem : (C \ (F ∪ (T : Set α))).ncard = n - T.card := by
            rw [hCF_eq, Set.ncard_coe_finset, Finset.card_sdiff_of_subset hTs, hs_card]
          have hFTle : (F ∪ (T : Set α)).ncard ≤ C.ncard - 2 := by omega
          have hlt : n - T.card < n := by omega
          have hrec := ih (n - T.card) hlt hsubC hFTle hcard_rem
          rw [hrec]
          have hpow : (-1 : ℤ) ^ (n - T.card) = - (-1 : ℤ) ^ (n - T.card - 1) := by
            have h1 : n - T.card = (n - T.card - 1) + 1 := by omega
            conv_lhs => rw [h1, pow_succ]
            ring
          rw [hpow]
          have hcast : ((n - T.card : ℕ) : ℤ) - 1 = (n : ℤ) - 1 - (T.card : ℤ) := by omega
          rw [hcast]
          ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
      let g : Finset α → ℤ := fun T => (-1 : ℤ) ^ (n - T.card) * ((n : ℤ) - 1 - (T.card : ℤ))
      have hg_zero_at : ∀ T ∈ s.powerset, T.card = n - 1 → g T = 0 := by
        intro T _ hTc
        simp only [g, hTc]
        have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
        rw [hcast]
        ring
      have hfull : (∑ T ∈ s.powerset, g T) = 0 := by
        have hsplit : ∀ T ∈ s.powerset, g T =
            (-1 : ℤ) ^ n * ((n : ℤ) - 1) * (-1 : ℤ) ^ T.card -
            (-1 : ℤ) ^ n * ((-1 : ℤ) ^ T.card * (T.card : ℤ)) := by
          intro T hT
          have hle : T.card ≤ n := by rw [← hs_card]; exact Finset.card_le_card (Finset.mem_powerset.mp hT)
          have hpow : (-1 : ℤ) ^ (n - T.card) = (-1 : ℤ) ^ n * (-1 : ℤ) ^ T.card := by
            have hadd : T.card + (n - T.card) = n := Nat.add_sub_cancel' hle
            calc (-1 : ℤ) ^ (n - T.card)
                = (-1 : ℤ) ^ (n - T.card) * ((-1 : ℤ) ^ T.card * (-1 : ℤ) ^ T.card) := by
                    rw [← pow_add, ← two_mul]; simp
              _ = (-1 : ℤ) ^ (T.card + (n - T.card)) * (-1 : ℤ) ^ T.card := by rw [pow_add]; ring
              _ = (-1 : ℤ) ^ n * (-1 : ℤ) ^ T.card := by rw [hadd]
          simp only [g, hpow]
          ring
        rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, sum_powerset_neg_one_pow,
          sum_powerset_neg_one_pow_card s hs_ge2]
        have hsne : s ≠ ∅ := by intro h; rw [h, Finset.card_empty] at hs_ge2; omega
        rw [if_neg hsne, mul_zero, mul_zero, sub_zero]
      have hsub_empty : (∑ T ∈ s.powerset.filter (fun T => T ≠ ∅ ∧ T.card ≠ n - 1), g T) =
          (∑ T ∈ s.powerset, g T) - g ∅ -
          ∑ T ∈ s.powerset.filter (fun T => T.card = n - 1), g T := by
        have hdisj1 : Disjoint (s.powerset.filter (fun T => T ≠ ∅ ∧ T.card ≠ n - 1))
            (insert ∅ (s.powerset.filter (fun T => T.card = n - 1))) := by
          rw [Finset.disjoint_left]
          intro T hT1 hT2
          have h1 := (Finset.mem_filter.mp hT1).2
          rw [Finset.mem_insert, Finset.mem_filter] at hT2
          rcases hT2 with rfl | h2
          · exact h1.1 rfl
          · exact h1.2 h2.2
        have hunion : s.powerset.filter (fun T => T ≠ ∅ ∧ T.card ≠ n - 1) ∪
            insert ∅ (s.powerset.filter (fun T => T.card = n - 1)) = s.powerset := by
          ext T
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_powerset]
          constructor
          · rintro (h | (rfl | h))
            · exact h.1
            · exact Finset.empty_subset s
            · exact h.1
          · intro hT
            by_cases h0 : T = ∅
            · right; left; exact h0
            · by_cases hc : T.card = n - 1
              · right; right; exact ⟨hT, hc⟩
              · left; exact ⟨hT, h0, hc⟩
        have h0not : (∅ : Finset α) ∉ s.powerset.filter (fun T => T.card = n - 1) := by
          rw [Finset.mem_filter, Finset.card_empty]
          intro h; omega
        have hsum_all := Finset.sum_union hdisj1 (f := g)
        rw [hunion, Finset.sum_insert h0not] at hsum_all
        omega
      rw [hsub_empty, hfull, Finset.sum_eq_zero (fun T hT => hg_zero_at T
        (Finset.mem_filter.mp hT).1 (Finset.mem_filter.mp hT).2)]
      have hg0 : g ∅ = (-1 : ℤ) ^ n * ((n : ℤ) - 1) := by simp [g]
      rw [hg0]
      have hpow : (-1 : ℤ) ^ n = - (-1 : ℤ) ^ (n - 1) := by
        have h1 : n = (n - 1) + 1 := by omega
        conv_lhs => rw [h1, pow_succ]
        ring
      rw [hpow]
      ring
    · intro T1 hT1 T2 hT2 heq'
      have hT1s := Finset.mem_powerset.mp (Finset.mem_filter.mp hT1).1
      have hT2s := Finset.mem_powerset.mp (Finset.mem_filter.mp hT2).1
      ext x
      by_cases hxF : x ∈ F
      · have hx1 : x ∉ T1 := fun h => (hCFfin.mem_toFinset.mp (hT1s h)).2 hxF
        have hx2 : x ∉ T2 := fun h => (hCFfin.mem_toFinset.mp (hT2s h)).2 hxF
        exact iff_of_false hx1 hx2
      · have h := Set.ext_iff.mp heq' x
        simpa [Set.mem_union, hxF] using h

private lemma RPoly_circuitOn {α : Type*} (C : Set α) (hC : C.Finite) (hC2 : 2 ≤ C.ncard) :
    RPoly (circuitOn C hC hC2) =
      ∑ a ∈ Finset.range (C.ncard - 1),
        Polynomial.C ((Nat.choose C.ncard a : ℤ) * ((C.ncard : ℤ) - 1 - a)) *
          Polynomial.X ^ (C.ncard - 1 - a) := by
  have hMfin := circuitOn_finite C hC hC2
  have hrk := circuitOn_rk C hC hC2
  rw [RPoly_eq_sum]
  let s := hC.toFinset
  have hs_card : s.card = C.ncard := by rw [Set.ncard_eq_toFinset_card _ hC]
  have hfilt : (flats (circuitOn C hC hC2)).filter (fun F => F ≠ (circuitOn C hC hC2).E) =
      (s.powerset.filter (fun T => T.card ≤ C.ncard - 2)).image (fun T : Finset α => (T : Set α)) := by
    ext F
    rw [Finset.mem_filter, mem_flats_iff hMfin, circuitOn_isFlat, circuitOn_ground]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨(rfl | ⟨hFC, hFle⟩), hFne⟩
      · exact absurd rfl hFne
      · have hFfin : F.Finite := hC.subset hFC
        refine ⟨hFfin.toFinset, ⟨fun x hx => hC.mem_toFinset.mpr (hFC (hFfin.mem_toFinset.mp hx)),
          by rwa [← Set.ncard_eq_toFinset_card _ hFfin]⟩, by simp⟩
    · rintro ⟨T, ⟨hTs, hTle⟩, rfl⟩
      have hTC : (T : Set α) ⊆ C := fun x hx => hC.mem_toFinset.mp (hTs hx)
      have hTcard : (T : Set α).ncard ≤ C.ncard - 2 := by rwa [Set.ncard_coe_finset]
      refine ⟨Or.inr ⟨hTC, hTcard⟩, fun heq => by
        rw [heq] at hTcard; omega⟩
  rw [hfilt, Finset.sum_image (fun A _ B _ h => Finset.coe_injective h)]
  have hterm : ∀ T ∈ s.powerset.filter (fun T => T.card ≤ C.ncard - 2),
      Polynomial.C ((-1 : ℤ) ^ (rk (circuitOn C hC hC2) - flatRk (circuitOn C hC hC2) T) *
        mobius (circuitOn C hC hC2) T (circuitOn C hC hC2).E) *
      Polynomial.X ^ (rk (circuitOn C hC hC2) - flatRk (circuitOn C hC hC2) T) *
      invKL ((circuitOn C hC hC2).restrict T) =
      Polynomial.C (((C.ncard : ℤ) - 1 - (T.card : ℤ))) *
        Polynomial.X ^ (C.ncard - 1 - T.card) := by
    intro T hT
    have hmem := Finset.mem_filter.mp hT
    have hTC : (T : Set α) ⊆ C := fun x hx => hC.mem_toFinset.mp ((Finset.mem_powerset.mp hmem.1) hx)
    have hTne : (T : Set α) ≠ C := fun h => by
      have : (T : Set α).ncard = C.ncard := congrArg Set.ncard h
      rw [Set.ncard_coe_finset] at this
      omega
    have hflat : flatRk (circuitOn C hC hC2) T = T.card := by
      unfold flatRk
      rw [circuitOn_eRk C hC hC2 hTC, if_neg hTne, Set.ncard_coe_finset]
      simp
    have hmob := mobius_circuitOn C hC hC2 (C.ncard - T.card) hTC (by rw [Set.ncard_coe_finset]; exact hmem.2)
      (by rw [Set.ncard_sdiff hTC (Finset.finite_toSet T), Set.ncard_coe_finset])
    have hrest := circuitOn_restrict_proper C hC hC2 hTC hTne
    have hinv : invKL ((circuitOn C hC hC2).restrict T) = 1 := by
      rw [hrest]
      exact invKL_freeOn T.card (Finset.finite_toSet T) (Set.ncard_coe_finset T)
    rw [circuitOn_ground, hmob, hflat, hrk, hinv, mul_one]
    have hsub1 : C.ncard - T.card - 1 = C.ncard - 1 - T.card := by omega
    have hcast : ((C.ncard - T.card : ℕ) : ℤ) - 1 = (C.ncard : ℤ) - 1 - (T.card : ℤ) := by
      have : T.card ≤ C.ncard := by rw [← hs_card]; exact Finset.card_le_card (Finset.mem_powerset.mp hmem.1)
      omega
    rw [hsub1, hcast]
    have hsq : (-1 : ℤ) ^ (C.ncard - 1 - T.card) * ((-1 : ℤ) ^ (C.ncard - 1 - T.card) *
        ((C.ncard : ℤ) - 1 - (T.card : ℤ))) = (C.ncard : ℤ) - 1 - (T.card : ℤ) := by
      rw [← mul_assoc, ← pow_add, ← two_mul]
      simp
    rw [hsq]
  rw [Finset.sum_congr rfl hterm]
  have hgroup : (∑ T ∈ s.powerset.filter (fun T => T.card ≤ C.ncard - 2),
      Polynomial.C ((C.ncard : ℤ) - 1 - (T.card : ℤ)) * Polynomial.X ^ (C.ncard - 1 - T.card)) =
      ∑ a ∈ Finset.range (C.ncard - 1),
        ∑ T ∈ s.powersetCard a,
          Polynomial.C ((C.ncard : ℤ) - 1 - (a : ℤ)) * Polynomial.X ^ (C.ncard - 1 - a) := by
    have hbiU : (Finset.range (C.ncard - 1)).biUnion (s.powersetCard) =
        s.powerset.filter (fun T => T.card ≤ C.ncard - 2) := by
      ext T
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
        Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨a, ha, hTs, rfl⟩
        exact ⟨hTs, by omega⟩
      · rintro ⟨hTs, hTle⟩
        exact ⟨T.card, by omega, hTs, rfl⟩
    rw [← hbiU, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun T hT => ?_
      rw [(Finset.mem_powersetCard.mp hT).2]
    · intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro T hTa hTb
      exact hab ((Finset.mem_powersetCard.mp hTa).2.symm.trans (Finset.mem_powersetCard.mp hTb).2)
  rw [hgroup]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_const, Finset.card_powersetCard, hs_card, nsmul_eq_mul, ← mul_assoc,
    ← map_natCast Polynomial.C, ← Polynomial.C_mul]

private noncomputable def polyFromList (coeffs : List ℤ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range coeffs.length, Polynomial.C (coeffs.getD i 0) * Polynomial.X ^ i

private lemma coeff_polyFromList (coeffs : List ℤ) (i : ℕ) :
    (polyFromList coeffs).coeff i = coeffs.getD i 0 := by
  unfold polyFromList
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  by_cases h : i < coeffs.length
  · simp [h, Finset.sum_ite_eq]
  · simp [h, Finset.sum_ite_eq, List.getD_eq_getElem?_getD]

private def unifQ17List : List ℤ :=
  [16, 119, 544, 1700, 3808, 6188, 7072, 4862]

private def unifQ18List : List ℤ :=
  [17, 135, 663, 2244, 5508, 9996, 13260, 11934, 4862]

private noncomputable def unifCircR (k : ℕ) : Polynomial ℤ :=
  ∑ a ∈ Finset.range (k - 1),
    Polynomial.C ((Nat.choose k a : ℤ) * ((k : ℤ) - 1 - a)) * Polynomial.X ^ (k - 1 - a)

private lemma coeff_unifCircR (k i : ℕ) :
    (unifCircR k).coeff i =
      ∑ a ∈ Finset.range (k - 1),
        if i = k - 1 - a then (Nat.choose k a : ℤ) * ((k : ℤ) - 1 - a) else 0 := by
  unfold unifCircR
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]

private lemma invKL_circuitOn_17 {α : Type*} (C : Set α) (hC : C.Finite) (hC17 : C.ncard = 17) :
    invKL (circuitOn C hC (by omega)) = polyFromList unifQ17List := by
  have hMfin := circuitOn_finite C hC (by omega)
  have hrk : rk (circuitOn C hC (by omega)) = 16 := by
    rw [circuitOn_rk, hC17]
  have hR : RPoly (circuitOn C hC (by omega)) = unifCircR 17 := by
    rw [RPoly_circuitOn]
    change unifCircR C.ncard = unifCircR 17
    rw [hC17]
  apply invKL_unique hMfin (by omega) (polyFromList unifQ17List)
  · intro i hi
    rw [coeff_polyFromList]
    have h8 : 8 ≤ i := by omega
    simp only [unifQ17List]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
    rfl
  · intro i hi
    rw [hR, hrk]
    simp only [Polynomial.coeff_add, coeff_polyFromList, coeff_unifCircR]
    have hdec : ∀ j : ℕ, j ≤ 16 →
        unifQ17List.getD j 0 + (∑ a ∈ Finset.range 16,
          if j = 16 - a then (Nat.choose 17 a : ℤ) * (16 - a) else 0) =
        unifQ17List.getD (16 - j) 0 + (∑ a ∈ Finset.range 16,
          if 16 - j = 16 - a then (Nat.choose 17 a : ℤ) * (16 - a) else 0) := by
      decide
    exact hdec i (by omega)

private lemma invKL_circuitOn_18 {α : Type*} (C : Set α) (hC : C.Finite) (hC18 : C.ncard = 18) :
    invKL (circuitOn C hC (by omega)) = polyFromList unifQ18List := by
  have hMfin := circuitOn_finite C hC (by omega)
  have hrk : rk (circuitOn C hC (by omega)) = 17 := by
    rw [circuitOn_rk, hC18]
  have hR : RPoly (circuitOn C hC (by omega)) = unifCircR 18 := by
    rw [RPoly_circuitOn]
    change unifCircR C.ncard = unifCircR 18
    rw [hC18]
  apply invKL_unique hMfin (by omega) (polyFromList unifQ18List)
  · intro i hi
    rw [coeff_polyFromList]
    have h9 : 9 ≤ i := by omega
    simp only [unifQ18List]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
    rfl
  · intro i hi
    rw [hR, hrk]
    simp only [Polynomial.coeff_add, coeff_polyFromList, coeff_unifCircR]
    have hdec : ∀ j : ℕ, j ≤ 17 →
        unifQ18List.getD j 0 + (∑ a ∈ Finset.range 17,
          if j = 17 - a then (Nat.choose 18 a : ℤ) * (17 - a) else 0) =
        unifQ18List.getD (17 - j) 0 + (∑ a ∈ Finset.range 17,
          if 17 - j = 17 - a then (Nat.choose 18 a : ℤ) * (17 - a) else 0) := by
      decide
    exact hdec i (by omega)

private lemma invKL_circuitPlusFree {α : Type*} :
    ∀ (t : ℕ) (N : Matroid α) (C T : Set α) (hC : C.Finite) (hC2 : 2 ≤ C.ncard),
      N.Finite → N.E = C ∪ T → Disjoint C T → T.ncard = t →
      (∀ I, N.Indep I ↔ I ⊆ C ∪ T ∧ ¬ C ⊆ I) →
      invKL N = invKL (circuitOn C hC hC2) := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro N C T hC hC2 hN hNE hdisj hTcard hInd
    by_cases ht0 : t = 0
    · have hTe : T = ∅ := Set.ncard_eq_zero (hN.ground_finite.subset (by rw [hNE]; exact Set.subset_union_right)) |>.mp (by rw [hTcard, ht0])
      subst hTe
      have heq : N = circuitOn C hC hC2 := by
        apply Matroid.ext_indep
        · rw [hNE, Set.union_empty, circuitOn_ground]
        · intro I _
          rw [hInd, Set.union_empty, circuitOn_indep_iff]
          constructor
          · rintro ⟨hIC, hnot⟩
            exact ⟨hIC, fun heq => hnot (by rw [heq])⟩
          · rintro ⟨hIC, hne⟩
            exact ⟨hIC, fun hsub => hne (Set.Subset.antisymm hIC hsub)⟩
      rw [heq]
    · have hTfin : T.Finite := hN.ground_finite.subset (by rw [hNE]; exact Set.subset_union_right)
      obtain ⟨e, heT⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hTcard]; exact ht0)
      let T' := T \ {e}
      have hT'fin : T'.Finite := hTfin.sdiff
      have hN'fin : (N.restrict (C ∪ T')).Finite :=
        ⟨hN.ground_finite.subset (by rw [hNE]; exact Set.union_subset Set.subset_union_left (Set.sdiff_subset.trans Set.subset_union_right))⟩
      have heN' : e ∉ (N.restrict (C ∪ T')).E := by
        rw [Matroid.restrict_ground_eq]
        rintro (heC | heT')
        · exact Set.disjoint_left.mp hdisj heC heT
        · exact heT'.2 rfl
      have hNeq : N = addColoop (N.restrict (C ∪ T')) e hN'fin heN' := by
        apply Matroid.ext_indep
        · rw [hNE, addColoop_ground, Matroid.restrict_ground_eq]
          ext x; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, T']
          constructor
          · rintro (hx | hx)
            · right; left; exact hx
            · by_cases hxe : x = e
              · left; exact hxe
              · right; right; exact ⟨hx, hxe⟩
          · rintro (rfl | hx | hx)
            · right; exact heT
            · left; exact hx
            · right; exact hx.1
        · intro I _
          rw [hInd, addColoop_indep_iff, Matroid.restrict_ground_eq, Matroid.restrict_indep_iff, hInd]
          have hset : insert e (C ∪ T') = C ∪ T := by
            ext x; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, T']
            constructor
            · rintro (rfl | hx | hx); exact Or.inr heT; exact Or.inl hx; exact Or.inr hx.1
            · rintro (hx | hx); exact Or.inr (Or.inl hx); by_cases hxe : x = e; exact Or.inl hxe; exact Or.inr (Or.inr ⟨hx, hxe⟩)
          rw [hset]
          constructor
          · rintro ⟨hICT, hnotC⟩
            refine ⟨hICT, ⟨⟨fun x hx => by
              have hx' := hICT hx.1
              rcases hx' with hxC | hxT
              · exact Or.inl hxC
              · exact Or.inr hxT,
              fun hCsub => hnotC (hCsub.trans Set.sdiff_subset)⟩,
              fun x hx => by
                have hx' := hICT hx.1
                rcases hx' with hxC | hxT
                · exact Or.inl hxC
                · exact Or.inr (show x ∈ T' from ⟨hxT, hx.2⟩)⟩⟩
          · rintro ⟨hICT, ⟨⟨_, hnotC⟩, _⟩⟩
            refine ⟨hICT, fun hCsub => hnotC (fun x hxC => ?_)⟩
            refine ⟨hCsub hxC, fun hxe => ?_⟩
            subst hxe
            exact Set.disjoint_left.mp hdisj hxC heT
      have hN'loop : (N.restrict (C ∪ T')).Loopless := by
        rw [Matroid.loopless_iff_forall_isNonloop]
        intro x hx
        rw [← Matroid.indep_singleton, Matroid.restrict_indep_iff, hInd]
        rw [Matroid.restrict_ground_eq] at hx
        refine ⟨⟨Set.singleton_subset_iff.mpr (by rcases hx with h | h; exact Or.inl h; exact Or.inr h.1),
          fun hCsub => by
            have := Set.ncard_le_ncard hCsub (Set.finite_singleton x)
            rw [Set.ncard_singleton] at this
            omega⟩, Set.singleton_subset_iff.mpr hx⟩
      have hN'inv := invKL_addColoop (C ∪ T').ncard (N.restrict (C ∪ T')) e hN'fin heN' hN'loop rfl
      have hT'card : T'.ncard = t - 1 := by
        rw [Set.ncard_sdiff_singleton_of_mem heT, hTcard]
      have hih := ih (t - 1) (by omega) (N.restrict (C ∪ T')) C T' hC hC2 hN'fin
        Matroid.restrict_ground_eq (hdisj.mono_right Set.sdiff_subset) hT'card
        (fun I => by
          rw [Matroid.restrict_indep_iff, hInd]
          constructor
          · rintro ⟨⟨_, hnot⟩, hIsub⟩; exact ⟨hIsub, hnot⟩
          · rintro ⟨hIsub, hnot⟩
            exact ⟨⟨hIsub.trans (Set.union_subset Set.subset_union_left
              (Set.sdiff_subset.trans Set.subset_union_right)), hnot⟩, hIsub⟩)
      rw [hNeq, hN'inv, hih]

-- =========================================================================
-- Part 4: The Ferroni-Matherne-Nepal rank-19 counterexample on Fin 21
-- =========================================================================

private def blk (x : Fin 21) : Fin 6 :=
  if x.1 < 4 then 0
  else if x.1 < 8 then 1
  else if x.1 < 12 then 2
  else if x.1 < 15 then 3
  else if x.1 < 18 then 4
  else 5

private def blockSet (i : Fin 6) : Finset (Fin 21) :=
  Finset.univ.filter (fun x => blk x = i)

private lemma blockSet_card (i : Fin 6) :
    (blockSet i).card = if i.1 < 3 then 4 else 3 := by
  fin_cases i <;> decide

private noncomputable def ceM0Indep : IndepMatroid (Fin 21) :=
  IndepMatroid.ofFinite Set.finite_univ
    (fun I => I.encard ≤ 2 ∧ Set.InjOn blk I)
    ⟨by simp, Set.injOn_empty _⟩
    (fun I J hJ hIJ => ⟨(Set.encard_le_encard hIJ).trans hJ.1, hJ.2.mono hIJ⟩)
    (fun I J hI hJ hlt => by
      have hIfin : I.Finite := Set.toFinite I
      have hJfin : J.Finite := Set.toFinite J
      have hJcard : J.ncard ≤ 2 := by
        rw [← ENat.natCast_le_natCast, ← encard_eq_coe_ncard hJfin]; exact hJ.1
      have hIcard : I.ncard < 2 := by omega
      by_cases hI0 : I = ∅
      · subst hI0
        obtain ⟨e, heJ⟩ := Set.nonempty_of_ncard_ne_zero (by omega : J.ncard ≠ 0)
        refine ⟨e, heJ, Set.notMem_empty e, ?_, ?_⟩
        · simp
        · simp [Set.injOn_singleton]
      · have hI1 : I.ncard = 1 := by
          have := Set.ncard_pos hIfin |>.mpr (Set.nonempty_iff_ne_empty.mpr hI0)
          omega
        have hJ2 : J.ncard = 2 := by omega
        obtain ⟨a, rfl⟩ := Set.ncard_eq_one.mp hI1
        obtain ⟨b, c, hbc, rfl⟩ := Set.ncard_eq_two.mp hJ2
        have hblk_bc : blk b ≠ blk c := fun h => hbc (hJ.2 (by simp) (by simp) h)
        by_cases hba : blk b = blk a
        · have hca : blk c ≠ blk a := by rw [← hba]; exact hblk_bc.symm
          have hcna : c ∉ ({a} : Set (Fin 21)) := by
            intro h; rw [Set.mem_singleton_iff] at h; subst h; exact hca rfl
          refine ⟨c, by simp, hcna, ?_, ?_⟩
          · rw [Set.encard_insert_of_notMem hcna, Set.encard_singleton]; norm_num
          · intro x hx y hy hxy
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · rfl
            · exact absurd hxy hca
            · exact absurd hxy.symm hca
            · rfl
        · have hbna : b ∉ ({a} : Set (Fin 21)) := by
            intro h; rw [Set.mem_singleton_iff] at h; subst h; exact hba rfl
          refine ⟨b, by simp, hbna, ?_, ?_⟩
          · rw [Set.encard_insert_of_notMem hbna, Set.encard_singleton]; norm_num
          · intro x hx y hy hxy
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · rfl
            · exact absurd hxy hba
            · exact absurd hxy.symm hba
            · rfl)
    (fun I _ => Set.subset_univ I)

private noncomputable def ceM0 : Matroid (Fin 21) := ceM0Indep.matroid

private noncomputable def ceM : Matroid (Fin 21) := ceM0.dual

private lemma ceM0_ground : ceM0.E = Set.univ := rfl
private lemma ceM_ground : ceM.E = Set.univ := rfl

private lemma ceM0_indep_iff (I : Set (Fin 21)) :
    ceM0.Indep I ↔ I.encard ≤ 2 ∧ Set.InjOn blk I := by
  simp [ceM0, ceM0Indep]

private lemma ceM0_eRk (U : Set (Fin 21)) :
    ceM0.eRk U = if U = ∅ then 0 else if ∃ x ∈ U, ∃ y ∈ U, blk x ≠ blk y then 2 else 1 := by
  have : ceM0.Finite := ⟨Set.finite_univ⟩
  by_cases hU0 : U = ∅
  · subst hU0; simp
  · rw [if_neg hU0]
    by_cases h2 : ∃ x ∈ U, ∃ y ∈ U, blk x ≠ blk y
    · rw [if_pos h2]
      obtain ⟨x, hxU, y, hyU, hxy⟩ := h2
      have hne : x ≠ y := fun h => hxy (congrArg blk h)
      have hind : ceM0.Indep ({x, y} : Set (Fin 21)) := by
        rw [ceM0_indep_iff]
        refine ⟨by rw [Set.encard_pair hne], ?_⟩
        intro a ha b hb hab
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · rfl
        · exact absurd hab hxy
        · exact absurd hab.symm hxy
        · rfl
      have hbas : ceM0.IsBasis {x, y} U := by
        rw [Matroid.isBasis_iff (Set.subset_univ U)]
        refine ⟨hind, Set.pair_subset hxU hyU, fun J hJ hxyJ hJU => ?_⟩
        have hJfin : J.Finite := Set.toFinite J
        have hJle : J.ncard ≤ 2 := by
          rw [← ENat.natCast_le_natCast, ← encard_eq_coe_ncard hJfin]
          exact (ceM0_indep_iff J).mp hJ |>.1
        have hcard2 : ({x, y} : Set (Fin 21)).ncard = 2 := Set.ncard_pair hne
        exact Set.eq_of_subset_of_ncard_le hxyJ (by omega) hJfin
      rw [← hbas.encard_eq_eRk, Set.encard_pair hne]
    · rw [if_neg h2]
      push Not at h2
      obtain ⟨x, hxU⟩ := Set.nonempty_iff_ne_empty.mpr hU0
      have hind : ceM0.Indep ({x} : Set (Fin 21)) := by
        rw [ceM0_indep_iff]
        exact ⟨by simp, Set.injOn_singleton _ _⟩
      have hbas : ceM0.IsBasis {x} U := by
        rw [Matroid.isBasis_iff (Set.subset_univ U)]
        refine ⟨hind, Set.singleton_subset_iff.mpr hxU, fun J hJ hxJ hJU => ?_⟩
        have hJinj := (ceM0_indep_iff J).mp hJ |>.2
        ext y
        constructor
        · intro hy; exact hxJ hy
        · intro hy
          rw [Set.mem_singleton_iff]
          exact hJinj hy (hxJ rfl) (h2 y (hJU hy) x hxU)
      rw [← hbas.encard_eq_eRk, Set.encard_singleton]

private lemma ceM0_eRank : ceM0.eRank = 2 := by
  rw [Matroid.eRank_def, ceM0_ground, ceM0_eRk]
  have hne : (Set.univ : Set (Fin 21)) ≠ ∅ := Set.univ_nonempty.ne_empty
  have h2 : ∃ x ∈ (Set.univ : Set (Fin 21)), ∃ y ∈ (Set.univ : Set (Fin 21)), blk x ≠ blk y :=
    ⟨0, trivial, 4, trivial, by decide⟩
  rw [if_neg hne, if_pos h2]

private lemma ceM_finite : ceM.Finite := ⟨Set.finite_univ⟩

private lemma ceM_eRank : ceM.eRank = 19 := by
  have h := Matroid.eRank_add_eRank_dual ceM0
  change ceM0.eRank + ceM.eRank = ceM0.E.encard at h
  rw [ceM0_eRank, ceM0_ground] at h
  have h21 : (Set.univ : Set (Fin 21)).encard = 21 := by simp
  rw [h21] at h
  have htop : ceM.eRank ≠ ⊤ := by
    have : ceM.Finite := ceM_finite
    exact ceM.eRank_ne_top_iff.mpr inferInstance
  rw [← ENat.natCast_toNat htop] at h ⊢
  norm_cast at h ⊢
  omega

private lemma ceM_rk : rk ceM = 19 := by
  unfold rk; rw [ceM_eRank]; rfl

private lemma ceM_eRk (A : Set (Fin 21)) :
    ceM.eRk A + 2 = ceM0.eRk Aᶜ + A.encard := by
  have h := Matroid.eRk_dual_add_eRank ceM0 A (Set.subset_univ A)
  change ceM.eRk A + ceM0.eRank = ceM0.eRk (ceM0.E \ A) + A.encard at h
  rw [ceM0_eRank, ceM0_ground, ← Set.compl_eq_univ_sdiff] at h
  exact h

private lemma ceM_isSimple : IsSimple ceM := by
  have : ceM.Finite := ceM_finite
  have hloop : ceM.Loopless := by
    rw [Matroid.loopless_iff_forall_isNonloop]
    intro e _
    rw [← Matroid.indep_singleton, Matroid.indep_iff_eRk_eq_encard_of_finite (Set.finite_singleton e)]
    have h := ceM_eRk ({e} : Set (Fin 21))
    have h2 : ∃ x ∈ ({e} : Set (Fin 21))ᶜ, ∃ y ∈ ({e} : Set (Fin 21))ᶜ, blk x ≠ blk y := by
      by_cases h0 : (0 : Fin 21) = e
      · exact ⟨4, by simp [← h0], 8, by simp [← h0], by decide⟩
      · by_cases h4 : (4 : Fin 21) = e
        · exact ⟨0, by simp [h0], 8, by simp [← h4], by decide⟩
        · exact ⟨0, by simp [h0], 4, by simp [h4], by decide⟩
    have hne : ({e} : Set (Fin 21))ᶜ ≠ ∅ := by
      obtain ⟨x, hx, _⟩ := h2
      exact Set.nonempty_iff_ne_empty.mp ⟨x, hx⟩
    rw [ceM0_eRk, if_neg hne, if_pos h2, Set.encard_singleton] at h
    have htop : ceM.eRk {e} ≠ ⊤ := (Matroid.RankFinite.isRkFinite {e}).eRk_lt_top.ne
    rw [← ENat.natCast_toNat htop] at h ⊢
    rw [Set.encard_singleton]
    norm_cast at h ⊢
    omega
  refine ⟨hloop, fun e _ f _ hef => ?_⟩
  rw [Matroid.indep_iff_eRk_eq_encard_of_finite (Set.toFinite {e, f})]
  have h := ceM_eRk ({e, f} : Set (Fin 21))
  have h2 : ∃ x ∈ ({e, f} : Set (Fin 21))ᶜ, ∃ y ∈ ({e, f} : Set (Fin 21))ᶜ, blk x ≠ blk y := by
    have hsub : ∃ x ∈ (blockSet 0 : Set (Fin 21)), x ∉ ({e, f} : Set (Fin 21)) := by
      have hc : ((blockSet 0 \ {e, f} : Finset (Fin 21))).card ≥ 2 := by
        have h0 := blockSet_card 0
        simp at h0
        have hle2 : (({e, f} : Finset (Fin 21))).card ≤ 2 := Finset.card_le_two
        have hs := Finset.card_sdiff_add_card_inter (blockSet 0) {e, f}
        have hinter : (blockSet 0 ∩ {e, f}).card ≤ 2 :=
          (Finset.card_le_card Finset.inter_subset_right).trans hle2
        omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (blockSet 0 \ {e, f}).card)
      have hx' := Finset.mem_sdiff.mp hx
      exact ⟨x, hx'.1, by simpa using hx'.2⟩
    have hsub1 : ∃ y ∈ (blockSet 1 : Set (Fin 21)), y ∉ ({e, f} : Set (Fin 21)) := by
      have hc : ((blockSet 1 \ {e, f} : Finset (Fin 21))).card ≥ 2 := by
        have h1 := blockSet_card 1
        simp at h1
        have hle2 : (({e, f} : Finset (Fin 21))).card ≤ 2 := Finset.card_le_two
        have hs := Finset.card_sdiff_add_card_inter (blockSet 1) {e, f}
        have hinter : (blockSet 1 ∩ {e, f}).card ≤ 2 :=
          (Finset.card_le_card Finset.inter_subset_right).trans hle2
        omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (blockSet 1 \ {e, f}).card)
      have hy' := Finset.mem_sdiff.mp hy
      exact ⟨y, hy'.1, by simpa using hy'.2⟩
    obtain ⟨x, hx0, hxn⟩ := hsub
    obtain ⟨y, hy1, hyn⟩ := hsub1
    have hbx : blk x = 0 := (Finset.mem_filter.mp hx0).2
    have hby : blk y = 1 := (Finset.mem_filter.mp hy1).2
    refine ⟨x, hxn, y, hyn, by rw [hbx, hby]; decide⟩
  have hne : ({e, f} : Set (Fin 21))ᶜ ≠ ∅ := by
    obtain ⟨x, hx, _⟩ := h2
    exact Set.nonempty_iff_ne_empty.mp ⟨x, hx⟩
  rw [ceM0_eRk, if_neg hne, if_pos h2, Set.encard_pair hef] at h
  have htop : ceM.eRk {e, f} ≠ ⊤ := (Matroid.RankFinite.isRkFinite {e, f}).eRk_lt_top.ne
  rw [← ENat.natCast_toNat htop] at h ⊢
  rw [Set.encard_pair hef]
  norm_cast at h ⊢
  omega

-- Complement of a set in Fin 21 as Finset and its block properties

private def isFlatU (U : Finset (Fin 21)) : Prop :=
  U = ∅ ∨
  ((U.image blk).card = 1 ∧ 2 ≤ U.card) ∨
  (2 ≤ (U.image blk).card ∧ ∀ j : Fin 6, (U.filter (fun x => blk x ≠ j)).card ≠ 1)

private lemma ceM_flatRk_of_compl (U : Finset (Fin 21)) :
    flatRk ceM ((U : Set (Fin 21))ᶜ) =
      if U = ∅ then 19
      else if (U.image blk).card = 1 then 20 - U.card
      else 21 - U.card := by
  have : ceM.Finite := ceM_finite
  have h := ceM_eRk ((U : Set (Fin 21))ᶜ)
  rw [compl_compl] at h
  have hcard_c : ((U : Set (Fin 21))ᶜ).encard = ((21 - U.card : ℕ) : ℕ∞) := by
    have hset : ((U : Set (Fin 21))ᶜ) = ((Finset.univ \ U : Finset (Fin 21)) : Set (Fin 21)) := by
      ext x; simp
    rw [hset, Set.encard_coe_eq_coe_finsetCard _,
      Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
  have htop : ceM.eRk ((U : Set (Fin 21))ᶜ) ≠ ⊤ :=
    (Matroid.RankFinite.isRkFinite _).eRk_lt_top.ne
  have hUle : U.card ≤ 21 := by
    have := Finset.card_le_univ U; simpa using this
  rw [hcard_c, eRk_eq_coe_flatRk ceM_finite, ceM0_eRk] at h
  by_cases hU0 : U = ∅
  · subst hU0
    simp only [Finset.coe_empty, ↓reduceIte, Finset.card_empty, Nat.sub_zero] at h ⊢
    norm_cast at h
    omega
  · have hUne : (U : Set (Fin 21)) ≠ ∅ := by simpa using hU0
    rw [if_neg hU0]
    rw [if_neg hUne] at h
    by_cases himg : (U.image blk).card = 1
    · rw [if_pos himg]
      have hno2 : ¬ ∃ x ∈ (U : Set (Fin 21)), ∃ y ∈ (U : Set (Fin 21)), blk x ≠ blk y := by
        rintro ⟨x, hx, y, hy, hxy⟩
        have h1 : blk x ∈ U.image blk := Finset.mem_image_of_mem blk hx
        have h2 : blk y ∈ U.image blk := Finset.mem_image_of_mem blk hy
        obtain ⟨b, hb⟩ := Finset.card_eq_one.mp himg
        rw [hb, Finset.mem_singleton] at h1 h2
        exact hxy (h1.trans h2.symm)
      rw [if_neg hno2] at h
      have hUpos : 1 ≤ U.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hU0)
      have h' : flatRk ceM (U : Set (Fin 21))ᶜ + 2 = 1 + (21 - U.card) := by exact_mod_cast h
      omega
    · rw [if_neg himg]
      have himg_gt1 : 1 < (U.image blk).card := by
        have hpos : 0 < (U.image blk).card :=
          Finset.card_pos.mpr (Finset.image_nonempty.mpr (Finset.nonempty_iff_ne_empty.mpr hU0))
        omega
      have hyes2 : ∃ x ∈ (U : Set (Fin 21)), ∃ y ∈ (U : Set (Fin 21)), blk x ≠ blk y := by
        rw [Finset.one_lt_card_iff] at himg_gt1
        obtain ⟨b1, b2, hb1, hb2, hne⟩ := himg_gt1
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb1
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb2
        exact ⟨x, hx, y, hy, hne⟩
      rw [if_pos hyes2] at h
      have h' : flatRk ceM (U : Set (Fin 21))ᶜ + 2 = 2 + (21 - U.card) := by exact_mod_cast h
      omega

private lemma ceM_isFlat_iff_compl (U : Finset (Fin 21)) :
    ceM.IsFlat ((U : Set (Fin 21))ᶜ) ↔ isFlatU U := by
  rw [isFlat_iff_flatRk_lt ceM_finite, ceM_ground]
  simp only [Set.subset_univ, true_and]
  have hins : ∀ e ∈ (Set.univ : Set (Fin 21)) \ (U : Set (Fin 21))ᶜ,
      insert e ((U : Set (Fin 21))ᶜ) = (((U.erase e : Finset (Fin 21)) : Set (Fin 21))ᶜ) := by
    intro e he
    ext x
    simp only [Set.mem_insert_iff, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_erase]
    by_cases hxe : x = e
    · subst hxe; simp
    · simp [hxe]
  constructor
  · intro hgt
    by_cases hU0 : U = ∅
    · exact Or.inl hU0
    · right
      by_cases himg : (U.image blk).card = 1
      · left
        refine ⟨himg, ?_⟩
        by_contra hlt2
        have hU1 : U.card = 1 := by
          have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hU0)
          omega
        obtain ⟨e, he⟩ := Finset.card_eq_one.mp hU1
        have hemem : e ∈ (Set.univ : Set (Fin 21)) \ (U : Set (Fin 21))ᶜ := by
          simp [he]
        have hrk := hgt e hemem
        rw [hins e hemem, ceM_flatRk_of_compl, ceM_flatRk_of_compl] at hrk
        have hUe : U.erase e = ∅ := by rw [he]; simp
        rw [hUe, if_pos rfl, if_neg hU0, if_pos himg, hU1] at hrk
        omega
      · right
        have himg_ge2 : 2 ≤ (U.image blk).card := by
          have := Finset.card_pos.mpr (Finset.Nonempty.image (Finset.nonempty_iff_ne_empty.mpr hU0) blk)
          omega
        refine ⟨himg_ge2, fun j heq1 => ?_⟩
        obtain ⟨e, he_filt⟩ := Finset.card_eq_one.mp heq1
        have heU : e ∈ U := by
          have : e ∈ U.filter (fun x => blk x ≠ j) := by rw [he_filt]; simp
          exact (Finset.mem_filter.mp this).1
        have hemem : e ∈ (Set.univ : Set (Fin 21)) \ (U : Set (Fin 21))ᶜ := by
          simp [heU]
        have hrk := hgt e hemem
        rw [hins e hemem, ceM_flatRk_of_compl, ceM_flatRk_of_compl] at hrk
        have hUe0 : U.erase e ≠ ∅ := by
          intro h
          have h1 : U.card ≤ 1 := by
            have := Finset.card_erase_of_mem heU
            rw [h, Finset.card_empty] at this
            omega
          have : (U.image blk).card ≤ 1 := (Finset.card_image_le).trans h1
          omega
        have hUe_img : ((U.erase e).image blk).card = 1 := by
          have hsub : (U.erase e).image blk ⊆ {j} := by
            intro b hb
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
            have hx' := Finset.mem_erase.mp hx
            by_contra hxj
            have hmemf : x ∈ U.filter (fun y => blk y ≠ j) :=
              Finset.mem_filter.mpr ⟨hx'.2, fun h => hxj (by simp [h])⟩
            rw [he_filt, Finset.mem_singleton] at hmemf
            exact hx'.1 hmemf
          have hpos : 0 < ((U.erase e).image blk).card :=
            Finset.card_pos.mpr (Finset.Nonempty.image (Finset.nonempty_iff_ne_empty.mpr hUe0) blk)
          have hle1 : ((U.erase e).image blk).card ≤ 1 :=
            (Finset.card_le_card hsub).trans (by simp)
          omega
        rw [if_neg hUe0, if_pos hUe_img, if_neg hU0, if_neg himg,
          Finset.card_erase_of_mem heU] at hrk
        have hUpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨e, heU⟩
        omega
  · intro hflat e he
    have heU : e ∈ U := by simpa using he
    rw [hins e he, ceM_flatRk_of_compl, ceM_flatRk_of_compl]
    have hUpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨e, heU⟩
    have hUle21 : U.card ≤ 21 := by have := Finset.card_le_univ U; simpa using this
    rcases hflat with rfl | ⟨himg, hU2⟩ | ⟨himg2, hno1⟩
    · simp at heU
    · rw [if_neg (Finset.nonempty_iff_ne_empty.mp ⟨e, heU⟩), if_pos himg]
      have hUe_ne : U.erase e ≠ ∅ := by
        intro h
        have := Finset.card_erase_of_mem heU
        rw [h, Finset.card_empty] at this
        omega
      have hUe_img : ((U.erase e).image blk).card = 1 := by
        have hle : ((U.erase e).image blk).card ≤ (U.image blk).card :=
          Finset.card_le_card (Finset.image_subset_image (Finset.erase_subset e U))
        have hpos : 0 < ((U.erase e).image blk).card :=
          Finset.card_pos.mpr (Finset.Nonempty.image (Finset.nonempty_iff_ne_empty.mpr hUe_ne) blk)
        omega
      have hUle4 : U.card ≤ 4 := by
        obtain ⟨i, hi⟩ := Finset.card_eq_one.mp himg
        have hsub : U ⊆ blockSet i := fun x hx =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have := Finset.mem_image_of_mem blk hx
            rwa [hi, Finset.mem_singleton] at this⟩
        have := Finset.card_le_card hsub
        rw [blockSet_card] at this
        split_ifs at this <;> omega
      rw [if_neg hUe_ne, if_pos hUe_img, Finset.card_erase_of_mem heU]
      omega
    · have hUe_ne : U.erase e ≠ ∅ := by
        intro h
        have hc := Finset.card_erase_of_mem heU
        rw [h, Finset.card_empty] at hc
        have : (U.image blk).card ≤ 1 := Finset.card_image_le.trans (by omega)
        omega
      have himg_ne1 : (U.image blk).card ≠ 1 := by omega
      have hUe_ne1 : ((U.erase e).image blk).card ≠ 1 := by
        intro h1
        obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
        have hfilt_eq : U.filter (fun x => blk x ≠ j) = {e} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hxU, hxj⟩
            by_contra hxe
            have hmem : blk x ∈ (U.erase e).image blk :=
              Finset.mem_image_of_mem blk (Finset.mem_erase.mpr ⟨hxe, hxU⟩)
            rw [hj, Finset.mem_singleton] at hmem
            exact hxj hmem
          · intro hxe0
            rw [hxe0]
            refine ⟨heU, fun h => ?_⟩
            have hsub : U.image blk ⊆ {j} := by
              intro b hb
              obtain ⟨x, hxU, rfl⟩ := Finset.mem_image.mp hb
              by_cases hxe : x = e
              · rw [hxe, h]; simp
              · have hmem : blk x ∈ (U.erase e).image blk :=
                  Finset.mem_image_of_mem blk (Finset.mem_erase.mpr ⟨hxe, hxU⟩)
                rwa [hj] at hmem
            have : (U.image blk).card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
            omega
        apply hno1 j
        rw [hfilt_eq, Finset.card_singleton]
      rw [if_neg hUe_ne, if_neg hUe_ne1, if_neg (Finset.nonempty_iff_ne_empty.mp ⟨e, heU⟩),
        if_neg himg_ne1, Finset.card_erase_of_mem heU]
      omega

-- Restricting ceM to proper flats

private lemma ceM_restrict_multi_block (U : Finset (Fin 21)) (hge2 : 2 ≤ (U.image blk).card) :
    ceM.restrict ((U : Set (Fin 21))ᶜ) = Matroid.freeOn ((U : Set (Fin 21))ᶜ) := by
  apply Matroid.ext_indep
  · rfl
  · intro I _
    rw [Matroid.restrict_indep_iff, Matroid.freeOn_indep_iff]
    have : ceM.Finite := ceM_finite
    rw [Matroid.indep_iff_eRk_eq_encard_of_finite (Set.toFinite I)]
    constructor
    · exact fun h => h.2
    · intro hIU
      refine ⟨?_, hIU⟩
      have hsub : (U : Set (Fin 21)) ⊆ Iᶜ := fun x hx hxI => absurd hx (by simpa using hIU hxI)
      have h2 : ∃ x ∈ Iᶜ, ∃ y ∈ Iᶜ, blk x ≠ blk y := by
        have hgt1 : 1 < (U.image blk).card := by omega
        rw [Finset.one_lt_card_iff] at hgt1
        obtain ⟨b1, b2, hb1, hb2, hne⟩ := hgt1
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb1
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb2
        exact ⟨x, hsub hx, y, hsub hy, hne⟩
      have hne : Iᶜ ≠ ∅ := by
        obtain ⟨x, hx, _⟩ := h2; exact Set.nonempty_iff_ne_empty.mp ⟨x, hx⟩
      have h := ceM_eRk I
      rw [ceM0_eRk, if_neg hne, if_pos h2] at h
      have htop : ceM.eRk I ≠ ⊤ := (Matroid.RankFinite.isRkFinite I).eRk_lt_top.ne
      have hItop : I.encard ≠ ⊤ := (Set.toFinite I).encard_lt_top.ne
      rw [← ENat.natCast_toNat htop, ← ENat.natCast_toNat hItop] at h ⊢
      norm_cast at h ⊢
      omega

private lemma ceM_restrict_single_block (U : Finset (Fin 21)) (i : Fin 6)
    (hUsub : ∀ x ∈ U, blk x = i) (hUne : U.Nonempty) :
    invKL (ceM.restrict ((U : Set (Fin 21))ᶜ)) =
      if i.1 < 3 then polyFromList unifQ17List else polyFromList unifQ18List := by
  let C : Set (Fin 21) := ((blockSet i : Set (Fin 21))ᶜ)
  let T : Set (Fin 21) := (((blockSet i \ U : Finset (Fin 21)) : Set (Fin 21)))
  have hCfin : C.Finite := Set.toFinite C
  have hCcard : C.ncard = if i.1 < 3 then 17 else 18 := by
    have hset : C = ((Finset.univ \ blockSet i : Finset (Fin 21)) : Set (Fin 21)) := by
      ext x; simp [C]
    rw [hset, Set.ncard_coe_finset, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, blockSet_card]
    split_ifs <;> omega
  have hC2 : 2 ≤ C.ncard := by rw [hCcard]; split_ifs <;> omega
  have hRfin : (ceM.restrict ((U : Set (Fin 21))ᶜ)).Finite := ⟨Set.toFinite _⟩
  have hRE : (ceM.restrict ((U : Set (Fin 21))ᶜ)).E = C ∪ T := by
    rw [Matroid.restrict_ground_eq]
    ext x
    simp only [C, T, Set.mem_compl_iff, Finset.mem_coe, Set.mem_union, Finset.mem_sdiff,
      blockSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hxU
      by_cases hbx : blk x = i
      · exact Or.inr ⟨hbx, hxU⟩
      · exact Or.inl hbx
    · rintro (hbx | ⟨_, hxU⟩)
      · exact fun hxU => hbx (hUsub x hxU)
      · exact hxU
  have hdisj : Disjoint C T := by
    rw [Set.disjoint_left]
    intro x hxC hxT
    exact hxC (Finset.mem_sdiff.mp hxT).1
  have hInd : ∀ I, (ceM.restrict ((U : Set (Fin 21))ᶜ)).Indep I ↔ I ⊆ C ∪ T ∧ ¬ C ⊆ I := by
    intro I
    rw [Matroid.restrict_indep_iff, ← hRE, Matroid.restrict_ground_eq]
    have : ceM.Finite := ceM_finite
    rw [Matroid.indep_iff_eRk_eq_encard_of_finite (Set.toFinite I)]
    have heq : ∀ hIU : I ⊆ (U : Set (Fin 21))ᶜ,
        (ceM.eRk I = I.encard ↔ ¬ C ⊆ I) := by
      intro hIU
      have h := ceM_eRk I
      have hUsubI : (U : Set (Fin 21)) ⊆ Iᶜ := fun x hx hxI => absurd hx (by simpa using hIU hxI)
      have hIne : Iᶜ ≠ ∅ := by
        obtain ⟨u, hu⟩ := hUne
        exact Set.nonempty_iff_ne_empty.mp ⟨u, hUsubI hu⟩
      have htop : ceM.eRk I ≠ ⊤ := (Matroid.RankFinite.isRkFinite I).eRk_lt_top.ne
      have hItop : I.encard ≠ ⊤ := (Set.toFinite I).encard_lt_top.ne
      rw [ceM0_eRk, if_neg hIne] at h
      by_cases hCI : C ⊆ I
      · have hno2 : ¬ ∃ x ∈ Iᶜ, ∃ y ∈ Iᶜ, blk x ≠ blk y := by
          rintro ⟨x, hx, y, hy, hxy⟩
          have hx' : x ∈ blockSet i := by
            by_contra hxn
            exact hx (hCI (by simpa [C] using hxn))
          have hy' : y ∈ blockSet i := by
            by_contra hyn
            exact hy (hCI (by simpa [C] using hyn))
          exact hxy ((Finset.mem_filter.mp hx').2.trans (Finset.mem_filter.mp hy').2.symm)
        rw [if_neg hno2] at h
        refine iff_of_false ?_ (fun hn => hn hCI)
        intro heq'
        rw [heq', ← ENat.natCast_toNat hItop] at h
        norm_cast at h
        omega
      · have hyes2 : ∃ x ∈ Iᶜ, ∃ y ∈ Iᶜ, blk x ≠ blk y := by
          rw [Set.not_subset] at hCI
          obtain ⟨x, hxC, hxI⟩ := hCI
          obtain ⟨u, hu⟩ := hUne
          refine ⟨x, hxI, u, hUsubI hu, ?_⟩
          have hbx : blk x ≠ i := by simpa [C, blockSet] using hxC
          rw [hUsub u hu]
          exact hbx
        rw [if_pos hyes2] at h
        refine iff_of_true ?_ hCI
        rw [← ENat.natCast_toNat htop, ← ENat.natCast_toNat hItop] at h ⊢
        norm_cast at h ⊢
        omega
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, (heq h2).mp h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨(heq h1).mpr h2, h1⟩
  have hinv := invKL_circuitPlusFree T.ncard (ceM.restrict ((U : Set (Fin 21))ᶜ)) C T
    hCfin hC2 hRfin hRE hdisj rfl hInd
  rw [hinv]
  by_cases hi3 : i.1 < 3
  · rw [if_pos hi3]
    rw [if_pos hi3] at hCcard
    exact invKL_circuitOn_17 C hCfin hCcard
  · rw [if_neg hi3]
    rw [if_neg hi3] at hCcard
    exact invKL_circuitOn_18 C hCfin hCcard

-- Mobius invariant for ceM

private def crossPairs (U : Finset (Fin 21)) : ℕ :=
  ((U ×ˢ U).filter (fun p => p.1 < p.2 ∧ blk p.1 ≠ blk p.2)).card

private def pAbs (U : Finset (Fin 21)) : ℤ :=
  (-1 : ℤ) ^ U.card * (1 - (U.card : ℤ) + (crossPairs U : ℤ))

private lemma pAbs_empty : pAbs ∅ = 1 := by
  simp [pAbs, crossPairs]

private lemma pAbs_singleton (e : Fin 21) : pAbs {e} = 0 := by
  simp [pAbs, crossPairs]

private lemma pAbs_single_block (U : Finset (Fin 21)) (i : Fin 6) (hU : ∀ x ∈ U, blk x = i) :
    pAbs U = (-1 : ℤ) ^ U.card * (1 - (U.card : ℤ)) := by
  have hcp : crossPairs U = 0 := by
    rw [crossPairs, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp
    have hp' := Finset.mem_product.mp hp
    simp [(hU p.1 hp'.1).trans (hU p.2 hp'.2).symm]
  simp [pAbs, hcp]

private lemma pAbs_nonflat_zero (U : Finset (Fin 21)) (_ : 2 ≤ (U.image blk).card)
    (j : Fin 6) (heq1 : (U.filter (fun x => blk x ≠ j)).card = 1) :
    pAbs U = 0 := by
  obtain ⟨e, he_filt⟩ := Finset.card_eq_one.mp heq1
  have heU : e ∈ U := by
    have : e ∈ U.filter (fun x => blk x ≠ j) := by rw [he_filt]; simp
    exact (Finset.mem_filter.mp this).1
  have hej : blk e ≠ j := by
    have : e ∈ U.filter (fun x => blk x ≠ j) := by rw [he_filt]; simp
    exact (Finset.mem_filter.mp this).2
  have hother : ∀ x ∈ U.erase e, blk x = j := by
    intro x hx
    have hx' := Finset.mem_erase.mp hx
    by_contra hxj
    have hmem : x ∈ U.filter (fun y => blk y ≠ j) := Finset.mem_filter.mpr ⟨hx'.2, hxj⟩
    rw [he_filt, Finset.mem_singleton] at hmem
    exact hx'.1 hmem
  have hcp_eq : (U ×ˢ U).filter (fun p => p.1 < p.2 ∧ blk p.1 ≠ blk p.2) =
      (U.erase e).image (fun x => if x < e then (x, e) else (e, x)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hp1, hp2⟩, hlt, hblk⟩
      by_cases h1e : p.1 = e
      · refine ⟨p.2, ⟨ne_of_gt (h1e ▸ hlt), hp2⟩, ?_⟩
        have hnot : ¬ p.2 < e := by omega
        simp [hnot, h1e, Prod.ext_iff]
      · by_cases h2e : p.2 = e
        · refine ⟨p.1, ⟨h1e, hp1⟩, ?_⟩
          have hlt' : p.1 < e := by omega
          simp [hlt', h2e, Prod.ext_iff]
        · exact absurd ((hother p.1 (Finset.mem_erase.mpr ⟨h1e, hp1⟩)).trans
            (hother p.2 (Finset.mem_erase.mpr ⟨h2e, hp2⟩)).symm) hblk
    · rintro ⟨x, ⟨hxe, hxU⟩, rfl⟩
      have hxj : blk x = j := hother x (Finset.mem_erase.mpr ⟨hxe, hxU⟩)
      split_ifs with hlt
      · exact ⟨⟨hxU, heU⟩, hlt, by rw [hxj]; exact hej.symm⟩
      · exact ⟨⟨heU, hxU⟩, lt_of_le_of_ne (not_lt.mp hlt) hxe.symm, by rw [hxj]; exact hej⟩
  have hcp_card : crossPairs U = U.card - 1 := by
    rw [crossPairs, hcp_eq, Finset.card_image_of_injOn, Finset.card_erase_of_mem heU]
    intro x hx y hy heq
    have hx' := Finset.mem_erase.mp hx
    have hy' := Finset.mem_erase.mp hy
    dsimp only at heq
    split_ifs at heq with h1 h2
    · exact (Prod.ext_iff.mp heq).1
    · exact absurd ((Prod.ext_iff.mp heq).1) hx'.1
    · exact absurd ((Prod.ext_iff.mp heq).1.symm) hy'.1
    · exact (Prod.ext_iff.mp heq).2
  have hpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨e, heU⟩
  simp only [pAbs, hcp_card]
  have hcast : ((U.card - 1 : ℕ) : ℤ) = (U.card : ℤ) - 1 := by omega
  rw [hcast]
  ring

private lemma sum_powerset_pAbs (U : Finset (Fin 21)) (hflat : isFlatU U) (hUne : U.Nonempty) :
    ∑ V ∈ U.powerset, pAbs V = 0 := by
  have hUpos : 1 ≤ U.card := Finset.card_pos.mpr hUne
  have hsingle : ∀ himg : (U.image blk).card = 1,
      ∑ V ∈ U.powerset, pAbs V = 0 := by
    intro himg
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp himg
    have hUsub : ∀ x ∈ U, blk x = i := fun x hx => by
      have : blk x ∈ U.image blk := Finset.mem_image_of_mem blk hx
      rwa [hi, Finset.mem_singleton] at this
    have hV : ∀ V ∈ U.powerset, pAbs V =
        (-1 : ℤ) ^ V.card - (-1 : ℤ) ^ V.card * (V.card : ℤ) := by
      intro V hV
      have hVs := Finset.mem_powerset.mp hV
      rw [pAbs_single_block V i (fun x hx => hUsub x (hVs hx))]
      ring
    rw [Finset.sum_congr rfl hV, Finset.sum_sub_distrib, sum_powerset_neg_one_pow,
      if_neg (Finset.nonempty_iff_ne_empty.mp hUne), zero_sub]
    rcases hflat with h0 | ⟨_, hU2⟩ | ⟨himg2, _⟩
    · exact absurd h0 (Finset.nonempty_iff_ne_empty.mp hUne)
    · rw [sum_powerset_neg_one_pow_card U hU2, neg_zero]
    · omega
  rcases hflat with h0 | ⟨himg, _⟩ | ⟨himg2, hno1⟩
  · exact absurd h0 (Finset.nonempty_iff_ne_empty.mp hUne)
  · exact hsingle himg
  · have hU3 : 3 ≤ U.card := by
      by_contra hlt
      have hU2 : U.card = 2 := by
        have := (Finset.card_image_le (f := blk) (s := U))
        omega
      have hc : (U.image blk).card ≤ 2 := Finset.card_image_le.trans (by omega)
      have heq2 : (U.image blk).card = 2 := by omega
      obtain ⟨b1, b2, hne, himg_eq⟩ := Finset.card_eq_two.mp heq2
      obtain ⟨e1, he1, rfl⟩ := Finset.mem_image.mp (by rw [himg_eq]; simp : b1 ∈ U.image blk)
      obtain ⟨e2, he2, rfl⟩ := Finset.mem_image.mp (by rw [himg_eq]; simp : b2 ∈ U.image blk)
      have h12 : e1 ≠ e2 := fun h => hne (congrArg blk h)
      have hUeq : U = {e1, e2} := (Finset.eq_of_subset_of_card_le (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption) (by rw [Finset.card_pair h12]; omega)).symm
      have h1 : (U.filter (fun x => blk x ≠ blk e1)).card = 1 := by
        rw [hUeq]
        have hf : ({e1, e2} : Finset (Fin 21)).filter (fun x => blk x ≠ blk e1) = {e2} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hx⟩
            · exact absurd rfl hx
            · rfl
          · rintro rfl
            exact ⟨Or.inr rfl, hne.symm⟩
        rw [hf, Finset.card_singleton]
      exact hno1 (blk e1) h1
    have hsplit : ∀ V ∈ U.powerset, pAbs V =
        (-1 : ℤ) ^ V.card - (-1 : ℤ) ^ V.card * (V.card : ℤ) +
        (-1 : ℤ) ^ V.card * ((V ×ˢ V).filter (fun p => p.1 < p.2 ∧ blk p.1 ≠ blk p.2)).card := by
      intro V _
      simp only [pAbs, crossPairs]
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      sum_powerset_neg_one_pow, if_neg (Finset.nonempty_iff_ne_empty.mp hUne),
      sum_powerset_neg_one_pow_card U (by omega),
      sum_powerset_neg_one_pow_pairs U (fun a b => blk a ≠ blk b) hU3]
    simp

private lemma ceM_mobius_eq_pAbs :
    ∀ (n : ℕ) (U : Finset (Fin 21)), isFlatU U → U.card = n →
      mobius ceM ((U : Set (Fin 21))ᶜ) Set.univ = pAbs U := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hflat hcard
    have hMfin := ceM_finite
    have hFflat : ceM.IsFlat ((U : Set (Fin 21))ᶜ) := (ceM_isFlat_iff_compl U).mpr hflat
    have htop_flat : ceM.IsFlat (Set.univ : Set (Fin 21)) := by
      rw [← ceM_ground]; exact ceM.ground_isFlat
    by_cases hU0 : U = ∅
    · subst hU0
      rw [pAbs_empty, mobius]
      simp [hMfin, htop_flat]
    · have hFne : ((U : Set (Fin 21))ᶜ) ≠ Set.univ := by
        intro heq
        apply hU0
        ext x
        have := Set.ext_iff.mp heq x
        simpa using this
      rw [mobius]
      simp only [hMfin, hFflat, htop_flat, Set.subset_univ, and_self, ↓reduceDIte, hFne, ↓reduceIte]
      rw [Finset.sum_attach _ (fun H => mobius ceM H Set.univ)]
      have hfilt : (flats ceM).filter (fun H => ((U : Set (Fin 21))ᶜ) ⊂ H ∧ H ⊆ Set.univ) =
          (U.powerset.filter (fun V => V ≠ U ∧ isFlatU V)).image (fun V : Finset (Fin 21) => ((V : Set (Fin 21))ᶜ)) := by
        ext H
        simp only [Finset.mem_filter, mem_flats_iff hMfin, Finset.mem_image, Finset.mem_powerset]
        constructor
        · rintro ⟨hHflat, hUH, _⟩
          have hHfin : (Hᶜ : Set (Fin 21)).Finite := Set.toFinite _
          refine ⟨hHfin.toFinset, ⟨?_, ?_, ?_⟩, ?_⟩
          · intro x hx
            rw [Set.Finite.mem_toFinset] at hx
            by_contra hxU
            exact hx (hUH.subset hxU)
          · intro heq
            apply hUH.ne
            rw [← compl_compl H]
            congr 1
            ext x
            simpa using (Finset.ext_iff.mp heq x).symm
          · rw [← ceM_isFlat_iff_compl]
            convert hHflat using 1
            ext x; simp
          · ext x; simp
        · rintro ⟨V, ⟨hVU, hVne, hVflat⟩, rfl⟩
          refine ⟨(ceM_isFlat_iff_compl V).mpr hVflat, ⟨?_, Set.subset_univ _⟩⟩
          rw [Set.ssubset_iff_subset_ne]
          refine ⟨fun x hx hV => hx (hVU hV), ?_⟩
          intro heq
          apply hVne
          ext x
          have := Set.ext_iff.mp heq x
          exact not_iff_not.mp (by simpa using this.symm)
      rw [hfilt, Finset.sum_image]
      · have hterm : ∀ V ∈ U.powerset.filter (fun V => V ≠ U ∧ isFlatU V),
            mobius ceM ((V : Set (Fin 21))ᶜ) Set.univ = pAbs V := by
          intro V hV
          have hmem := Finset.mem_filter.mp hV
          have hVU := Finset.mem_powerset.mp hmem.1
          have hlt : V.card < n := by
            rw [← hcard]
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hVU, hmem.2.1⟩)
          exact ih V.card hlt V hmem.2.2 rfl
        rw [Finset.sum_congr rfl hterm]
        -- Note pAbs V = 0 on all non-flat V in U.powerset!
        have hzero : ∀ V ∈ U.powerset, ¬ isFlatU V → pAbs V = 0 := by
          intro V _ hVnf
          simp only [isFlatU, not_or, not_and, not_forall, not_not] at hVnf
          rcases hVnf with ⟨hVne, h1, h2⟩
          by_cases himg : (V.image blk).card = 1
          · have hVlt2 : V.card < 2 := Nat.lt_of_not_ge (h1 himg)
            have hV1 : V.card = 1 := by
              have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hVne)
              omega
            obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hV1
            exact pAbs_singleton e
          · have himg2 : 2 ≤ (V.image blk).card := by
              have := Finset.card_pos.mpr (Finset.Nonempty.image (Finset.nonempty_iff_ne_empty.mpr hVne) blk)
              omega
            obtain ⟨j, hj⟩ := h2 himg2
            exact pAbs_nonflat_zero V himg2 j hj
        have hfull := sum_powerset_pAbs U hflat (Finset.nonempty_iff_ne_empty.mpr hU0)
        have hsplit_sum : (∑ V ∈ U.powerset.filter (fun V => V ≠ U ∧ isFlatU V), pAbs V) + pAbs U =
            ∑ V ∈ U.powerset, pAbs V := by
          have hsub : U.powerset.filter (fun V => V ≠ U ∧ isFlatU V) =
              (U.powerset.filter isFlatU).erase U := by
            ext V; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset]; tauto
          rw [hsub]
          have hUin : U ∈ U.powerset.filter isFlatU :=
            Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hflat⟩
          rw [Finset.sum_erase_eq_sub hUin]
          have hfilt_eq : (∑ V ∈ U.powerset.filter isFlatU, pAbs V) = ∑ V ∈ U.powerset, pAbs V := by
            rw [← Finset.sum_filter_add_sum_filter_not U.powerset isFlatU]
            have hz : (∑ V ∈ U.powerset.filter (fun V => ¬ isFlatU V), pAbs V) = 0 :=
              Finset.sum_eq_zero fun V hV =>
                hzero V (Finset.mem_filter.mp hV).1 (Finset.mem_filter.mp hV).2
            rw [hz, add_zero]
          rw [hfilt_eq]
          ring
        have hzero_sum : (∑ V ∈ U.powerset.filter (fun V => V ≠ U ∧ isFlatU V), pAbs V) + pAbs U = 0 :=
          hsplit_sum.trans hfull
        rw [neg_eq_iff_add_eq_zero]
        exact hzero_sum
      · intro A _ B _ heq
        ext x
        have := Set.ext_iff.mp heq x
        exact not_iff_not.mp (by simpa using this)

-- Global algebraic collapse of X^2 * RPoly ceM

private lemma sum_powerset_univ_X_pow (s : Finset (Fin 21)) :
    (∑ U ∈ s.powerset, (Polynomial.X : Polynomial ℤ) ^ U.card) = (1 + Polynomial.X) ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
    · have heq : (∑ x ∈ s.powerset, (Polynomial.X : Polynomial ℤ) ^ (insert a x).card) =
          Polynomial.X * ∑ x ∈ s.powerset, (Polynomial.X : Polynomial ℤ) ^ x.card := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.card_insert_of_notMem (fun h => ha (Finset.mem_powerset.mp hx h)), pow_succ']
      rw [heq, ih, Finset.card_insert_of_notMem ha, pow_succ']
      ring
    · intro x hx y hy heq
      have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
      have hay : a ∉ y := fun h => ha (Finset.mem_powerset.mp hy h)
      ext z; by_cases hza : z = a
      · subst hza; exact iff_of_false hax hay
      · simpa [hza] using Finset.ext_iff.mp heq z
    · rw [Finset.disjoint_left]; intro t ht1 ht2
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht2
      exact ha (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a u))

private lemma sum_powerset_univ_card_X_pow :
    (∑ U ∈ (Finset.univ : Finset (Fin 21)).powerset,
      Polynomial.C (U.card : ℤ) * Polynomial.X ^ U.card) =
    21 * Polynomial.X * (1 + Polynomial.X) ^ 20 := by
  have h1 : ∀ U : Finset (Fin 21),
      Polynomial.C (U.card : ℤ) * Polynomial.X ^ U.card =
      ∑ a ∈ U, Polynomial.X ^ U.card := by
    intro U
    simp [Finset.sum_const, nsmul_eq_mul, map_natCast]
  simp_rw [h1]
  have hswap : (∑ U ∈ (Finset.univ : Finset (Fin 21)).powerset, ∑ a ∈ U, (Polynomial.X : Polynomial ℤ) ^ U.card) =
      ∑ a ∈ (Finset.univ : Finset (Fin 21)),
        ∑ U ∈ (Finset.univ : Finset (Fin 21)).powerset.filter (fun U => a ∈ U),
          (Polynomial.X : Polynomial ℤ) ^ U.card := by
    have hsplit : ∀ U ∈ (Finset.univ : Finset (Fin 21)).powerset,
        (∑ a ∈ U, (Polynomial.X : Polynomial ℤ) ^ U.card) =
        ∑ a ∈ (Finset.univ : Finset (Fin 21)),
          if a ∈ U then (Polynomial.X : Polynomial ℤ) ^ U.card else 0 := by
      intro U _
      rw [← Finset.sum_filter]
      congr 1; ext a; simp
    rw [Finset.sum_congr rfl hsplit, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_filter]
  rw [hswap]
  have hterm : ∀ a : Fin 21,
      (∑ U ∈ (Finset.univ : Finset (Fin 21)).powerset.filter (fun U => a ∈ U),
        (Polynomial.X : Polynomial ℤ) ^ U.card) =
      Polynomial.X * (1 + Polynomial.X) ^ 20 := by
    intro a
    have hbij : (Finset.univ : Finset (Fin 21)).powerset.filter (fun U => a ∈ U) =
        ((Finset.univ : Finset (Fin 21)).erase a).powerset.image (insert a) := by
      ext U; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
      constructor
      · rintro ⟨_, ha⟩; exact ⟨U.erase a, Finset.erase_subset_erase a (Finset.subset_univ _), Finset.insert_erase ha⟩
      · rintro ⟨V, _, rfl⟩; exact ⟨Finset.subset_univ _, Finset.mem_insert_self a V⟩
    rw [hbij, Finset.sum_image]
    · have heq : (∑ V ∈ ((Finset.univ : Finset (Fin 21)).erase a).powerset,
          (Polynomial.X : Polynomial ℤ) ^ (insert a V).card) =
          Polynomial.X * ∑ V ∈ ((Finset.univ : Finset (Fin 21)).erase a).powerset,
            (Polynomial.X : Polynomial ℤ) ^ V.card := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun V hV => ?_
        have haV : a ∉ V := fun h => (Finset.notMem_erase a _) (Finset.mem_powerset.mp hV h)
        rw [Finset.card_insert_of_notMem haV, pow_succ']
      have hcard20 : ((Finset.univ : Finset (Fin 21)).erase a).card = 20 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
      rw [heq, sum_powerset_univ_X_pow, hcard20]
    · intro u hu v hv heq
      have hau : a ∉ u := fun h => (Finset.notMem_erase a _) (Finset.mem_powerset.mp hu h)
      have hav : a ∉ v := fun h => (Finset.notMem_erase a _) (Finset.mem_powerset.mp hv h)
      ext x; by_cases hxa : x = a
      · subst hxa; exact iff_of_false hau hav
      · simpa [hxa] using Finset.ext_iff.mp heq x
  rw [Finset.sum_congr rfl (fun a _ => hterm a), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma crossPairs_univ_eq :
    crossPairs (Finset.univ : Finset (Fin 21)) = 183 := by
  unfold crossPairs
  have hpart : ((Finset.univ : Finset (Fin 21)) ×ˢ (Finset.univ : Finset (Fin 21))).filter
      (fun p => p.1 < p.2 ∧ blk p.1 ≠ blk p.2) =
      (Finset.univ : Finset (Fin 21)).biUnion (fun x =>
        ((Finset.univ : Finset (Fin 21)).filter (fun y => x < y ∧ blk x ≠ blk y)).map
          ⟨fun y => (x, y), fun _ _ h => (Prod.ext_iff.mp h).2⟩) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_map]
    constructor
    · intro h; exact ⟨x, y, h, rfl⟩
    · rintro ⟨a, b, hb, h⟩; rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; exact hb
  rw [hpart, Finset.card_biUnion]
  · simp only [Finset.card_map]
    decide
  · intro x _ y _ hxy
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ ha hb
    simp only [Finset.mem_map, Finset.mem_filter] at ha hb
    obtain ⟨_, _, heqa⟩ := ha
    obtain ⟨_, _, heqb⟩ := hb
    have hxa : x = a := congrArg Prod.fst heqa
    have hyb : y = a := congrArg Prod.fst heqb
    exact hxy (hxa.trans hyb.symm)

private lemma sum_powerset_univ_crossPairs_X_pow :
    (∑ U ∈ (Finset.univ : Finset (Fin 21)).powerset,
      Polynomial.C (crossPairs U : ℤ) * Polynomial.X ^ U.card) =
    183 * Polynomial.X ^ 2 * (1 + Polynomial.X) ^ 19 := by
  have h1 : ∀ U : Finset (Fin 21),
      Polynomial.C (crossPairs U : ℤ) * Polynomial.X ^ U.card =
      ∑ p ∈ (U ×ˢ U).filter (fun p => p.1 < p.2 ∧ blk p.1 ≠ blk p.2),
        (Polynomial.X : Polynomial ℤ) ^ U.card := by
    intro U
    simp [crossPairs, Finset.sum_const, nsmul_eq_mul, map_natCast]
  simp_rw [h1]
  let E := ((Finset.univ : Finset (Fin 21)) ×ˢ (Finset.univ : Finset (Fin 21))).filter
    (fun p => p.1 < p.2 ∧ blk p.1 ≠ blk p.2)
  have hswap : (∑ U ∈ (Finset.univ : Finset (Fin 21)).powerset,
      ∑ p ∈ (U ×ˢ U).filter (fun p => p.1 < p.2 ∧ blk p.1 ≠ blk p.2),
        (Polynomial.X : Polynomial ℤ) ^ U.card) =
      ∑ p ∈ E, ∑ U ∈ (Finset.univ : Finset (Fin 21)).powerset.filter (fun U => p.1 ∈ U ∧ p.2 ∈ U),
        (Polynomial.X : Polynomial ℤ) ^ U.card := by
    have hsplit : ∀ U ∈ (Finset.univ : Finset (Fin 21)).powerset,
        (∑ p ∈ (U ×ˢ U).filter (fun p => p.1 < p.2 ∧ blk p.1 ≠ blk p.2),
          (Polynomial.X : Polynomial ℤ) ^ U.card) =
        ∑ p ∈ E, if p.1 ∈ U ∧ p.2 ∈ U then (Polynomial.X : Polynomial ℤ) ^ U.card else 0 := by
      intro U _
      rw [← Finset.sum_filter]
      congr 1; ext p; simp only [E, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]; tauto
    rw [Finset.sum_congr rfl hsplit, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_filter]
  rw [hswap]
  have hterm : ∀ p ∈ E,
      (∑ U ∈ (Finset.univ : Finset (Fin 21)).powerset.filter (fun U => p.1 ∈ U ∧ p.2 ∈ U),
        (Polynomial.X : Polynomial ℤ) ^ U.card) =
      Polynomial.X ^ 2 * (1 + Polynomial.X) ^ 19 := by
    intro p hp
    have hpE := Finset.mem_filter.mp hp
    have hpne : p.1 ≠ p.2 := ne_of_lt hpE.2.1
    let s' := ((Finset.univ : Finset (Fin 21)).erase p.1).erase p.2
    have hbij : (Finset.univ : Finset (Fin 21)).powerset.filter (fun U => p.1 ∈ U ∧ p.2 ∈ U) =
        s'.powerset.image (fun V => insert p.1 (insert p.2 V)) := by
      ext U; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
      constructor
      · rintro ⟨_, h1, h2⟩
        refine ⟨(U.erase p.1).erase p.2, fun x hx => by
          simp only [s', Finset.mem_erase] at hx ⊢; exact ⟨hx.1, hx.2.1, Finset.mem_univ _⟩, ?_⟩
        ext x; simp only [Finset.mem_insert, Finset.mem_erase]
        by_cases hx1 : x = p.1
        · subst hx1; simp [h1]
        · by_cases hx2 : x = p.2
          · subst hx2; simp [h2]
          · simp [hx1, hx2]
      · rintro ⟨V, _, rfl⟩
        exact ⟨Finset.subset_univ _, Finset.mem_insert_self _ _,
          Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
    rw [hbij, Finset.sum_image]
    · have heq : (∑ V ∈ s'.powerset, (Polynomial.X : Polynomial ℤ) ^ (insert p.1 (insert p.2 V)).card) =
          Polynomial.X ^ 2 * ∑ V ∈ s'.powerset, (Polynomial.X : Polynomial ℤ) ^ V.card := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun V hV => ?_
        have h2V : p.2 ∉ V := fun h => (Finset.notMem_erase p.2 _) (Finset.mem_powerset.mp hV h)
        have h1V : p.1 ∉ insert p.2 V := by
          rw [Finset.mem_insert]; rintro (h | h)
          · exact hpne h
          · exact (Finset.notMem_erase p.1 _) (Finset.mem_erase.mp (Finset.mem_powerset.mp hV h)).2
        rw [Finset.card_insert_of_notMem h1V, Finset.card_insert_of_notMem h2V]
        ring
      have hcard19 : s'.card = 19 := by
        have h1 : ((Finset.univ : Finset (Fin 21)).erase p.1).card = 20 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        have hp2' : p.2 ∈ (Finset.univ : Finset (Fin 21)).erase p.1 :=
          Finset.mem_erase.mpr ⟨hpne.symm, Finset.mem_univ _⟩
        rw [show s' = ((Finset.univ : Finset (Fin 21)).erase p.1).erase p.2 from rfl,
          Finset.card_erase_of_mem hp2', h1]
      rw [heq, sum_powerset_univ_X_pow, hcard19]
    · intro u hu v hv heq
      have hu2 : p.2 ∉ u := fun h => (Finset.notMem_erase p.2 _) (Finset.mem_powerset.mp hu h)
      have hv2 : p.2 ∉ v := fun h => (Finset.notMem_erase p.2 _) (Finset.mem_powerset.mp hv h)
      have hu1 : p.1 ∉ insert p.2 u := by
        rw [Finset.mem_insert]; rintro (h | h); exact hpne h
        exact (Finset.notMem_erase p.1 _) (Finset.mem_erase.mp (Finset.mem_powerset.mp hu h)).2
      have hv1 : p.1 ∉ insert p.2 v := by
        rw [Finset.mem_insert]; rintro (h | h); exact hpne h
        exact (Finset.notMem_erase p.1 _) (Finset.mem_erase.mp (Finset.mem_powerset.mp hv h)).2
      ext x; by_cases hx1 : x = p.1
      · subst hx1
        exact iff_of_false (fun h => hu1 (Finset.mem_insert_of_mem h))
          (fun h => hv1 (Finset.mem_insert_of_mem h))
      · by_cases hx2 : x = p.2
        · subst hx2; exact iff_of_false hu2 hv2
        · simpa [Finset.mem_insert, hx1, hx2] using Finset.ext_iff.mp heq x
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hEcard : E.card = 183 := crossPairs_univ_eq
  rw [hEcard]
  ring

private noncomputable def ceCollapsedX2R : Polynomial ℤ :=
  ((1 + Polynomial.X) ^ 19 * (1 - 19 * Polynomial.X + 163 * Polynomial.X ^ 2) - 1) +
    3 * ((6 * Polynomial.X ^ 2 + 8 * Polynomial.X ^ 3 + 3 * Polynomial.X ^ 4) *
      (1 + Polynomial.X * polyFromList unifQ17List)) +
    3 * ((3 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3) *
      (1 + Polynomial.X * polyFromList unifQ18List))

private noncomputable def ceSAll : Finset (Finset (Fin 21)) :=
  (Finset.univ : Finset (Fin 21)).powerset.filter (fun U => U ≠ ∅ ∧ isFlatU U)

private noncomputable def ceS1 : Finset (Finset (Fin 21)) :=
  ceSAll.filter (fun U => (U.image blk).card = 1)

private noncomputable def ceS2 : Finset (Finset (Fin 21)) :=
  ceSAll.filter (fun U => (U.image blk).card ≠ 1)

private lemma mem_ceSAll (U : Finset (Fin 21)) : U ∈ ceSAll ↔ U ≠ ∅ ∧ isFlatU U := by
  rw [ceSAll, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨Finset.subset_univ _, h⟩⟩

private lemma mem_ceS1 (U : Finset (Fin 21)) :
    U ∈ ceS1 ↔ (U ≠ ∅ ∧ isFlatU U) ∧ (U.image blk).card = 1 := by
  rw [ceS1, Finset.mem_filter, mem_ceSAll]

private lemma mem_ceS2 (U : Finset (Fin 21)) :
    U ∈ ceS2 ↔ (U ≠ ∅ ∧ isFlatU U) ∧ (U.image blk).card ≠ 1 := by
  rw [ceS2, Finset.mem_filter, mem_ceSAll]

private noncomputable def ceSRem : Finset (Finset (Fin 21)) :=
  (Finset.univ : Finset (Fin 21)).powerset.filter (fun U => U ≠ ∅ ∧ U ∉ ceSAll)

private lemma mem_ceSRem (U : Finset (Fin 21)) : U ∈ ceSRem ↔ U ≠ ∅ ∧ U ∉ ceSAll := by
  rw [ceSRem, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨Finset.subset_univ _, h⟩⟩

private lemma ce_sum_decomp (P : Finset (Finset (Fin 21))) :
    (∑ U ∈ P, Polynomial.C ((-1 : ℤ) ^ U.card * pAbs U) * Polynomial.X ^ U.card) =
      (∑ U ∈ P, (Polynomial.X : Polynomial ℤ) ^ U.card) -
      (∑ U ∈ P, Polynomial.C (U.card : ℤ) * Polynomial.X ^ U.card) +
      (∑ U ∈ P, Polynomial.C (crossPairs U : ℤ) * Polynomial.X ^ U.card) := by
  have hterm : ∀ U : Finset (Fin 21),
      Polynomial.C ((-1 : ℤ) ^ U.card * pAbs U) * Polynomial.X ^ U.card =
      Polynomial.X ^ U.card - Polynomial.C (U.card : ℤ) * Polynomial.X ^ U.card +
        Polynomial.C (crossPairs U : ℤ) * Polynomial.X ^ U.card := by
    intro U
    have hsq : (-1 : ℤ) ^ U.card * pAbs U = 1 - (U.card : ℤ) + (crossPairs U : ℤ) := by
      simp only [pAbs]
      calc (-1 : ℤ) ^ U.card * ((-1 : ℤ) ^ U.card * (1 - (U.card : ℤ) + (crossPairs U : ℤ)))
          = ((-1 : ℤ) ^ U.card * (-1 : ℤ) ^ U.card) * (1 - (U.card : ℤ) + (crossPairs U : ℤ)) := by ring
        _ = 1 - (U.card : ℤ) + (crossPairs U : ℤ) := by
          rw [← pow_add, ← two_mul]; simp
    rw [hsq, map_add, map_sub, map_one, add_mul, sub_mul, one_mul]
  rw [Finset.sum_congr rfl (fun U _ => hterm U), Finset.sum_add_distrib, Finset.sum_sub_distrib]

private lemma ce_global_sum :
    (∑ U ∈ (Finset.univ : Finset (Fin 21)).powerset,
      Polynomial.C ((-1 : ℤ) ^ U.card * pAbs U) * Polynomial.X ^ U.card) =
      (1 + Polynomial.X) ^ 19 * (1 - 19 * Polynomial.X + 163 * Polynomial.X ^ 2) := by
  rw [ce_sum_decomp, sum_powerset_univ_X_pow, sum_powerset_univ_card_X_pow,
    sum_powerset_univ_crossPairs_X_pow]
  have hc21 : (Finset.univ : Finset (Fin 21)).card = 21 := Fintype.card_fin 21
  rw [hc21]
  ring

private lemma ce_nonflat_term_zero (U : Finset (Fin 21)) (hU : U ∉ ceSAll) :
    Polynomial.C ((-1 : ℤ) ^ U.card * pAbs U) * Polynomial.X ^ U.card =
      if U = ∅ then 1 else 0 := by
  by_cases hU0 : U = ∅
  · subst hU0; simp [pAbs_empty]
  · rw [if_neg hU0]
    have hU_nf : ¬ isFlatU U := fun h => hU ((mem_ceSAll U).mpr ⟨hU0, h⟩)
    simp only [isFlatU, not_or, not_and, not_forall, not_not] at hU_nf
    rcases hU_nf with ⟨_, h1, h2⟩
    by_cases himg : (U.image blk).card = 1
    · have hlt2 : U.card < 2 := Nat.lt_of_not_ge (h1 himg)
      have hpos : 0 < U.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hU0)
      have hU1 : U.card = 1 := by omega
      obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hU1
      simp [pAbs_singleton]
    · have hge2 : 2 ≤ (U.image blk).card := by
        have := Finset.card_pos.mpr (Finset.Nonempty.image (Finset.nonempty_iff_ne_empty.mpr hU0) blk)
        omega
      obtain ⟨j, hj⟩ := h2 hge2
      simp [pAbs_nonflat_zero U hge2 j hj]

private lemma ceS2_sum_eq :
    (∑ U ∈ ceS2, Polynomial.C ((-1 : ℤ) ^ U.card * pAbs U) * Polynomial.X ^ U.card) =
      ((1 + Polynomial.X) ^ 19 * (1 - 19 * Polynomial.X + 163 * Polynomial.X ^ 2) - 1) -
      ∑ U ∈ ceS1, Polynomial.C ((-1 : ℤ) ^ U.card * pAbs U) * Polynomial.X ^ U.card := by
  have hpart : ceSAll = ceS1 ∪ ceS2 := by
    ext U; rw [Finset.mem_union, mem_ceSAll, mem_ceS1, mem_ceS2]; tauto
  have hdisj : Disjoint ceS1 ceS2 := by
    rw [Finset.disjoint_left]; intro U h1 h2
    rw [mem_ceS1] at h1; rw [mem_ceS2] at h2
    exact h2.2 h1.2
  have hsplit : (∑ U ∈ (Finset.univ : Finset (Fin 21)).powerset,
      Polynomial.C ((-1 : ℤ) ^ U.card * pAbs U) * Polynomial.X ^ U.card) =
      1 + ((∑ U ∈ ceS1, Polynomial.C ((-1 : ℤ) ^ U.card * pAbs U) * Polynomial.X ^ U.card) +
      (∑ U ∈ ceS2, Polynomial.C ((-1 : ℤ) ^ U.card * pAbs U) * Polynomial.X ^ U.card)) := by
    have hpart_all : (Finset.univ : Finset (Fin 21)).powerset =
        insert ∅ (ceSAll ∪ ceSRem) := by
      ext U
      rw [Finset.mem_insert, Finset.mem_union, Finset.mem_powerset, mem_ceSRem]
      constructor
      · intro hU
        by_cases h0 : U = ∅; exact Or.inl h0
        by_cases ha : U ∈ ceSAll; exact Or.inr (Or.inl ha)
        exact Or.inr (Or.inr ⟨h0, ha⟩)
      · rintro (rfl | _ | _) <;> exact Finset.subset_univ _
    have h0not : (∅ : Finset (Fin 21)) ∉ ceSAll ∪ ceSRem := by
      rw [Finset.mem_union, mem_ceSAll, mem_ceSRem]
      rintro (⟨h0, _⟩ | ⟨h0, _⟩) <;> exact h0 rfl
    have hdisj_all : Disjoint ceSAll ceSRem := by
      rw [Finset.disjoint_left]; intro U h1 h2
      rw [mem_ceSRem] at h2
      exact h2.2 h1
    have h0val : Polynomial.C ((-1 : ℤ) ^ (∅ : Finset (Fin 21)).card * pAbs ∅) *
        Polynomial.X ^ (∅ : Finset (Fin 21)).card = 1 := by
      simp [pAbs_empty]
    have hrest0 : (∑ U ∈ ceSRem,
        Polynomial.C ((-1 : ℤ) ^ U.card * pAbs U) * Polynomial.X ^ U.card) = 0 := by
      refine Finset.sum_eq_zero fun U hU => ?_
      have hm := (mem_ceSRem U).mp hU
      rw [ce_nonflat_term_zero U hm.2, if_neg hm.1]
    rw [hpart_all, Finset.sum_insert h0not, Finset.sum_union hdisj_all, h0val, hrest0, add_zero,
      hpart, Finset.sum_union hdisj]
  rw [ce_global_sum] at hsplit
  exact eq_sub_of_add_eq' (eq_sub_of_add_eq' hsplit.symm)

private lemma ceS1_sum_eq :
    (∑ U ∈ ceS1,
      (Polynomial.X ^ 2 * (Polynomial.C ((-1 : ℤ) ^ (rk ceM - flatRk ceM ((U : Set (Fin 21))ᶜ)) *
        mobius ceM ((U : Set (Fin 21))ᶜ) ceM.E) *
      Polynomial.X ^ (rk ceM - flatRk ceM ((U : Set (Fin 21))ᶜ)) *
      invKL (ceM.restrict ((U : Set (Fin 21))ᶜ))) -
      Polynomial.C ((-1 : ℤ) ^ U.card * pAbs U) * Polynomial.X ^ U.card)) =
      3 * ((6 * Polynomial.X ^ 2 + 8 * Polynomial.X ^ 3 + 3 * Polynomial.X ^ 4) *
        (1 + Polynomial.X * polyFromList unifQ17List)) +
      3 * ((3 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3) *
        (1 + Polynomial.X * polyFromList unifQ18List)) := by
  have hS1_bij : ceS1 = Finset.univ.biUnion (fun i : Fin 6 =>
      (blockSet i).powerset.filter (fun U => 2 ≤ U.card)) := by
    ext U
    rw [mem_ceS1, Finset.mem_biUnion]
    simp only [Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_powerset,
      isFlatU, blockSet]
    constructor
    · rintro ⟨⟨hUne, rfl | ⟨himg, hU2⟩ | ⟨himg2, _⟩⟩, himg1⟩
      · exact absurd rfl hUne
      · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp himg
        refine ⟨i, fun x hx => ?_, hU2⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have : blk x ∈ U.image blk := Finset.mem_image_of_mem blk hx
        rwa [hi, Finset.mem_singleton] at this
      · omega
    · rintro ⟨i, hUi, hU2⟩
      have hUne : U ≠ ∅ := by intro h; rw [h, Finset.card_empty] at hU2; omega
      have himg1 : (U.image blk).card = 1 := by
        have hsub : U.image blk ⊆ {i} := by
          intro b hb
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
          exact Finset.mem_singleton.mpr (Finset.mem_filter.mp (hUi hx)).2
        have hpos : 0 < (U.image blk).card :=
          Finset.card_pos.mpr (Finset.Nonempty.image (Finset.nonempty_iff_ne_empty.mpr hUne) blk)
        have hle : (U.image blk).card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
        omega
      exact ⟨⟨hUne, Or.inr (Or.inl ⟨himg1, hU2⟩)⟩, himg1⟩
  have hS1_disj : (↑(Finset.univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint
      (fun i : Fin 6 => (blockSet i).powerset.filter (fun U => 2 ≤ U.card)) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro U h1 h2
    have hU2 := (Finset.mem_filter.mp h1).2
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
    have hb1 := (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1) hx)).2
    have hb2 := (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1) hx)).2
    exact hij (hb1.symm.trans hb2)
  rw [hS1_bij, Finset.sum_biUnion hS1_disj]
  have hblock : ∀ i : Fin 6,
      (∑ U ∈ (blockSet i).powerset.filter (fun U => 2 ≤ U.card),
        (Polynomial.X ^ 2 * (Polynomial.C ((-1 : ℤ) ^ (rk ceM - flatRk ceM ((U : Set (Fin 21))ᶜ)) *
          mobius ceM ((U : Set (Fin 21))ᶜ) ceM.E) *
        Polynomial.X ^ (rk ceM - flatRk ceM ((U : Set (Fin 21))ᶜ)) *
        invKL (ceM.restrict ((U : Set (Fin 21))ᶜ))) -
        Polynomial.C ((-1 : ℤ) ^ U.card * pAbs U) * Polynomial.X ^ U.card)) =
      if i.1 < 3 then
        (6 * Polynomial.X ^ 2 + 8 * Polynomial.X ^ 3 + 3 * Polynomial.X ^ 4) *
          (1 + Polynomial.X * polyFromList unifQ17List)
      else
        (3 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3) *
          (1 + Polynomial.X * polyFromList unifQ18List) := by
    intro i
    have hterm : ∀ U ∈ (blockSet i).powerset.filter (fun U => 2 ≤ U.card),
        (Polynomial.X ^ 2 * (Polynomial.C ((-1 : ℤ) ^ (rk ceM - flatRk ceM ((U : Set (Fin 21))ᶜ)) *
          mobius ceM ((U : Set (Fin 21))ᶜ) ceM.E) *
        Polynomial.X ^ (rk ceM - flatRk ceM ((U : Set (Fin 21))ᶜ)) *
        invKL (ceM.restrict ((U : Set (Fin 21))ᶜ))) -
        Polynomial.C ((-1 : ℤ) ^ U.card * pAbs U) * Polynomial.X ^ U.card) =
        Polynomial.C ((U.card : ℤ) - 1) * Polynomial.X ^ U.card *
          (1 + Polynomial.X * (if i.1 < 3 then polyFromList unifQ17List else polyFromList unifQ18List)) := by
      intro U hU
      have hmem := Finset.mem_filter.mp hU
      have hUi := Finset.mem_powerset.mp hmem.1
      have hU2 := hmem.2
      have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
      have hUne0 : U ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hUne
      have hUblk : ∀ x ∈ U, blk x = i := fun x hx => (Finset.mem_filter.mp (hUi hx)).2
      have himg1 : (U.image blk).card = 1 := by
        have hsub : U.image blk ⊆ {i} := fun b hb => by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
          exact Finset.mem_singleton.mpr (hUblk x hx)
        have hpos : 0 < (U.image blk).card :=
          Finset.card_pos.mpr (Finset.Nonempty.image hUne blk)
        have hle : (U.image blk).card ≤ 1 :=
          (Finset.card_le_card hsub).trans (by simp only [Finset.card_singleton, le_refl])
        omega
      have hUflat : isFlatU U := Or.inr (Or.inl ⟨himg1, hU2⟩)
      have hfrk : flatRk ceM ((U : Set (Fin 21))ᶜ) = 20 - U.card := by
        rw [ceM_flatRk_of_compl, if_neg hUne0, if_pos himg1]
      have hmob : mobius ceM ((U : Set (Fin 21))ᶜ) ceM.E = pAbs U := by
        rw [ceM_ground]; exact ceM_mobius_eq_pAbs U.card U hUflat rfl
      have hpabs : pAbs U = (-1 : ℤ) ^ U.card * (1 - (U.card : ℤ)) :=
        pAbs_single_block U i hUblk
      have hinv := ceM_restrict_single_block U i hUblk hUne
      have hUle4 : U.card ≤ 4 := by
        have := Finset.card_le_card hUi
        rw [blockSet_card] at this
        split_ifs at this <;> omega
      rw [hfrk, hmob, hpabs, hinv, ceM_rk]
      have hsub : 19 - (20 - U.card) = U.card - 1 := by omega
      rw [hsub]
      have hpow1 : (-1 : ℤ) ^ (U.card - 1) * ((-1 : ℤ) ^ U.card * (1 - (U.card : ℤ))) =
          (U.card : ℤ) - 1 := by
        have h1 : U.card = (U.card - 1) + 1 := by omega
        conv_rhs => rw [← mul_one ((U.card : ℤ) - 1)]
        calc (-1 : ℤ) ^ (U.card - 1) * ((-1 : ℤ) ^ U.card * (1 - (U.card : ℤ)))
            = ((-1 : ℤ) ^ (U.card - 1) * (-1 : ℤ) ^ ((U.card - 1) + 1)) * (1 - (U.card : ℤ)) := by
                rw [← h1, mul_assoc]
          _ = (-1 : ℤ) ^ (2 * (U.card - 1) + 1) * (1 - (U.card : ℤ)) := by
                rw [pow_add]; ring
          _ = (-1 : ℤ) * (1 - (U.card : ℤ)) := by
                rw [pow_add, pow_mul]; norm_num
          _ = ((U.card : ℤ) - 1) * 1 := by ring
      have hpow2 : (-1 : ℤ) ^ U.card * ((-1 : ℤ) ^ U.card * (1 - (U.card : ℤ))) =
          1 - (U.card : ℤ) := by
        calc (-1 : ℤ) ^ U.card * ((-1 : ℤ) ^ U.card * (1 - (U.card : ℤ)))
            = ((-1 : ℤ) ^ U.card * (-1 : ℤ) ^ U.card) * (1 - (U.card : ℤ)) := by ring
          _ = 1 - (U.card : ℤ) := by rw [← pow_add, ← two_mul]; simp
      rw [hpow1, hpow2]
      have hXeq : (Polynomial.X : Polynomial ℤ) ^ (U.card : ℕ) =
          Polynomial.X * Polynomial.X ^ (U.card - 1) := by
        have h1 : U.card = (U.card - 1) + 1 := by omega
        conv_lhs => rw [h1, pow_succ']
      have hX2 : (Polynomial.X : Polynomial ℤ) ^ 2 * Polynomial.X ^ (U.card - 1) =
          Polynomial.X * Polynomial.X ^ U.card := by
        rw [hXeq]; ring
      calc Polynomial.X ^ 2 * (Polynomial.C ((U.card : ℤ) - 1) * Polynomial.X ^ (U.card - 1) *
            (if i.1 < 3 then polyFromList unifQ17List else polyFromList unifQ18List)) -
            Polynomial.C (1 - (U.card : ℤ)) * Polynomial.X ^ U.card
          = Polynomial.C ((U.card : ℤ) - 1) * (Polynomial.X ^ 2 * Polynomial.X ^ (U.card - 1)) *
              (if i.1 < 3 then polyFromList unifQ17List else polyFromList unifQ18List) +
              Polynomial.C ((U.card : ℤ) - 1) * Polynomial.X ^ U.card := by
            simp only [map_sub, map_one]; ring
        _ = Polynomial.C ((U.card : ℤ) - 1) * Polynomial.X ^ U.card *
              (1 + Polynomial.X * (if i.1 < 3 then polyFromList unifQ17List else polyFromList unifQ18List)) := by
            rw [hX2]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hgroup : (∑ U ∈ (blockSet i).powerset.filter (fun U => 2 ≤ U.card),
        Polynomial.C ((U.card : ℤ) - 1) * Polynomial.X ^ U.card) =
        ∑ m ∈ Finset.Icc 2 (blockSet i).card,
          Polynomial.C ((Nat.choose (blockSet i).card m : ℤ) * ((m : ℤ) - 1)) * Polynomial.X ^ m := by
      have hbiU : (Finset.Icc 2 (blockSet i).card).biUnion ((blockSet i).powersetCard) =
          (blockSet i).powerset.filter (fun U => 2 ≤ U.card) := by
        ext U
        simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard,
          Finset.mem_filter, Finset.mem_powerset]
        constructor
        · rintro ⟨m, ⟨hm2, _⟩, hUi, rfl⟩; exact ⟨hUi, hm2⟩
        · rintro ⟨hUi, hU2⟩
          exact ⟨U.card, ⟨hU2, Finset.card_le_card hUi⟩, hUi, rfl⟩
      rw [← hbiU, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun m _ => ?_
        have hsum_c : (∑ U ∈ (blockSet i).powersetCard m,
            Polynomial.C ((U.card : ℤ) - 1) * Polynomial.X ^ U.card) =
            ∑ _U ∈ (blockSet i).powersetCard m,
              Polynomial.C ((m : ℤ) - 1) * Polynomial.X ^ m := by
          refine Finset.sum_congr rfl fun U hU => ?_
          rw [(Finset.mem_powersetCard.mp hU).2]
        rw [hsum_c, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, ← mul_assoc,
          ← map_natCast Polynomial.C, ← Polynomial.C_mul]
      · intro a _ b _ hab
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro U ha hb
        exact hab ((Finset.mem_powersetCard.mp ha).2.symm.trans (Finset.mem_powersetCard.mp hb).2)
    rw [hgroup, blockSet_card i]
    split_ifs
    · have h3 : Finset.Icc 2 4 = {2, 3, 4} := by decide
      have hc4 : Nat.choose 4 2 = 6 ∧ Nat.choose 4 3 = 4 ∧ Nat.choose 4 4 = 1 := by decide
      rw [h3, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        hc4.1, hc4.2.1, hc4.2.2]
      simp only [Nat.cast_ofNat, Nat.cast_one, map_mul, map_sub, map_one, map_ofNat]
      ring
    · have h2 : Finset.Icc 2 3 = {2, 3} := by decide
      have hc3 : Nat.choose 3 2 = 3 ∧ Nat.choose 3 3 = 1 := by decide
      rw [h2, Finset.sum_insert (by decide), Finset.sum_singleton, hc3.1, hc3.2]
      simp only [Nat.cast_ofNat, Nat.cast_one, map_mul, map_sub, map_one, map_ofNat]
      ring
  rw [Finset.sum_congr rfl (fun i _ => hblock i), Fin.sum_univ_six]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  have hlt0 : (0 : ℕ) < 3 := by omega
  have hlt1 : (1 : ℕ) < 3 := by omega
  have hlt2 : (2 : ℕ) < 3 := by omega
  have hge3 : ¬ ((3 : Fin 6).1 < 3) := by decide
  have hge4 : ¬ ((4 : Fin 6).1 < 3) := by decide
  have hge5 : ¬ ((5 : Fin 6).1 < 3) := by decide
  simp only [hlt0, hlt1, hlt2, hge3, hge4, hge5, ↓reduceIte]
  ring

private lemma ceM_X2_RPoly :
    Polynomial.X ^ 2 * RPoly ceM = ceCollapsedX2R := by
  rw [RPoly_eq_sum, Finset.mul_sum]
  have hfilt : (flats ceM).filter (fun F => F ≠ ceM.E) =
      ceSAll.image (fun U : Finset (Fin 21) => ((U : Set (Fin 21))ᶜ)) := by
    ext F
    rw [Finset.mem_filter, mem_flats_iff ceM_finite, ceM_ground, Finset.mem_image]
    simp only [mem_ceSAll]
    constructor
    · rintro ⟨hFflat, hFne⟩
      refine ⟨(Fᶜ : Set (Fin 21)).toFinset, ⟨?_, ?_⟩, ?_⟩
      · intro h0
        have hFc : (Fᶜ : Set (Fin 21)) = ∅ := by
          ext x
          have hx := Finset.ext_iff.mp h0 x
          simpa using hx
        apply hFne
        rw [← compl_compl F, hFc, Set.compl_empty]
      · rw [← ceM_isFlat_iff_compl]
        convert hFflat using 1
        ext x; simp
      · ext x; simp
    · rintro ⟨U, ⟨hUne, hUflat⟩, rfl⟩
      refine ⟨(ceM_isFlat_iff_compl U).mpr hUflat, fun heq => hUne ?_⟩
      ext x
      have := Set.ext_iff.mp heq x
      exact not_iff_not.mp (by simpa using this.symm)
  rw [hfilt, Finset.sum_image (fun A _ B _ h => by
    ext x; have := Set.ext_iff.mp h x; exact not_iff_not.mp (by simpa using this))]
  have hpart : ceSAll = ceS1 ∪ ceS2 := by
    ext U; rw [Finset.mem_union, mem_ceSAll, mem_ceS1, mem_ceS2]; tauto
  have hdisj : Disjoint ceS1 ceS2 := by
    rw [Finset.disjoint_left]; intro U h1 h2
    rw [mem_ceS1] at h1; rw [mem_ceS2] at h2
    exact h2.2 h1.2
  rw [hpart, Finset.sum_union hdisj]
  have hS2_term : ∀ U ∈ ceS2,
      Polynomial.X ^ 2 * (Polynomial.C ((-1 : ℤ) ^ (rk ceM - flatRk ceM ((U : Set (Fin 21))ᶜ)) *
        mobius ceM ((U : Set (Fin 21))ᶜ) ceM.E) *
      Polynomial.X ^ (rk ceM - flatRk ceM ((U : Set (Fin 21))ᶜ)) *
      invKL (ceM.restrict ((U : Set (Fin 21))ᶜ))) =
      Polynomial.C ((-1 : ℤ) ^ U.card * pAbs U) * Polynomial.X ^ U.card := by
    intro U hU
    obtain ⟨⟨hUne, hUflat⟩, himg1⟩ := (mem_ceS2 U).mp hU
    have himg2 : 2 ≤ (U.image blk).card := by
      rcases hUflat with h0 | ⟨h1, _⟩ | ⟨h2, _⟩
      · exact absurd h0 hUne
      · exact absurd h1 himg1
      · exact h2
    have hfrk : flatRk ceM ((U : Set (Fin 21))ᶜ) = 21 - U.card := by
      rw [ceM_flatRk_of_compl, if_neg hUne, if_neg himg1]
    have hmob : mobius ceM ((U : Set (Fin 21))ᶜ) ceM.E = pAbs U := by
      rw [ceM_ground]; exact ceM_mobius_eq_pAbs U.card U hUflat rfl
    have hrest : ceM.restrict ((U : Set (Fin 21))ᶜ) = Matroid.freeOn ((U : Set (Fin 21))ᶜ) :=
      ceM_restrict_multi_block U himg2
    have hinv : invKL (ceM.restrict ((U : Set (Fin 21))ᶜ)) = 1 := by
      rw [hrest]; exact invKL_freeOn _ (Set.toFinite _) rfl
    have hU2 : 2 ≤ U.card := himg2.trans Finset.card_image_le
    have hUle21 : U.card ≤ 21 := by have := Finset.card_le_univ U; simpa using this
    rw [hfrk, hmob, hinv, ceM_rk, mul_one]
    have hsub : 19 - (21 - U.card) = U.card - 2 := by omega
    rw [hsub]
    have hpow : (-1 : ℤ) ^ (U.card - 2) = (-1 : ℤ) ^ U.card := by
      have : U.card = (U.card - 2) + 2 := by omega
      conv_rhs => rw [this, pow_add]; norm_num
    rw [hpow]
    have hmulX : Polynomial.X ^ 2 * (Polynomial.C ((-1 : ℤ) ^ U.card * pAbs U) *
        Polynomial.X ^ (U.card - 2)) =
        Polynomial.C ((-1 : ℤ) ^ U.card * pAbs U) * Polynomial.X ^ (2 + (U.card - 2)) := by
      rw [pow_add]; ring
    rw [hmulX, show 2 + (U.card - 2) = U.card by omega]
  rw [Finset.sum_congr rfl hS2_term, ceS2_sum_eq]
  have hS1_split : (∑ U ∈ ceS1,
      Polynomial.X ^ 2 * (Polynomial.C ((-1 : ℤ) ^ (rk ceM - flatRk ceM ((U : Set (Fin 21))ᶜ)) *
        mobius ceM ((U : Set (Fin 21))ᶜ) ceM.E) *
      Polynomial.X ^ (rk ceM - flatRk ceM ((U : Set (Fin 21))ᶜ)) *
      invKL (ceM.restrict ((U : Set (Fin 21))ᶜ)))) =
      (∑ U ∈ ceS1,
        (Polynomial.X ^ 2 * (Polynomial.C ((-1 : ℤ) ^ (rk ceM - flatRk ceM ((U : Set (Fin 21))ᶜ)) *
          mobius ceM ((U : Set (Fin 21))ᶜ) ceM.E) *
        Polynomial.X ^ (rk ceM - flatRk ceM ((U : Set (Fin 21))ᶜ)) *
        invKL (ceM.restrict ((U : Set (Fin 21))ᶜ))) -
        Polynomial.C ((-1 : ℤ) ^ U.card * pAbs U) * Polynomial.X ^ U.card)) +
      ∑ U ∈ ceS1, Polynomial.C ((-1 : ℤ) ^ U.card * pAbs U) * Polynomial.X ^ U.card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun U _ => ?_
    ring
  rw [hS1_split, ceS1_sum_eq]
  unfold ceCollapsedX2R
  ring

private def ceCollapsedCoeff (k : ℕ) : ℤ :=
  let c19 (m : ℕ) : ℤ := if m ≤ 19 then (Nat.choose 19 m : ℤ) else 0
  let t1 := c19 k - 19 * (if k ≥ 1 then c19 (k - 1) else 0) +
    163 * (if k ≥ 2 then c19 (k - 2) else 0) - (if k = 0 then 1 else 0)
  let q17 (m : ℕ) : ℤ := if m = 0 then 1 else unifQ17List.getD (m - 1) 0
  let q18 (m : ℕ) : ℤ := if m = 0 then 1 else unifQ18List.getD (m - 1) 0
  let s17 := 6 * (if k ≥ 2 then q17 (k - 2) else 0) +
    8 * (if k ≥ 3 then q17 (k - 3) else 0) +
    3 * (if k ≥ 4 then q17 (k - 4) else 0)
  let s18 := 3 * (if k ≥ 2 then q18 (k - 2) else 0) +
    2 * (if k ≥ 3 then q18 (k - 3) else 0)
  t1 + 3 * s17 + 3 * s18

private lemma coeff_one_add_X_pow (n k : ℕ) :
    ((1 + Polynomial.X : Polynomial ℤ) ^ n).coeff k =
      if k ≤ n then (Nat.choose n k : ℤ) else 0 := by
  rw [add_comm, Polynomial.coeff_X_add_one_pow]
  by_cases hk : k ≤ n
  · simp [hk]
  · simp [hk, Nat.choose_eq_zero_of_lt (by omega : n < k)]

private lemma coeff_ceCollapsedX2R (k : ℕ) :
    ceCollapsedX2R.coeff k = ceCollapsedCoeff k := by
  unfold ceCollapsedX2R ceCollapsedCoeff
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
    Polynomial.coeff_ofNat_mul]
  have h19 : ((1 + Polynomial.X : Polynomial ℤ) ^ 19 * (1 - 19 * Polynomial.X + 163 * Polynomial.X ^ 2)).coeff k =
      ((1 + Polynomial.X : Polynomial ℤ) ^ 19).coeff k -
      19 * (if k ≥ 1 then ((1 + Polynomial.X : Polynomial ℤ) ^ 19).coeff (k - 1) else 0) +
      163 * (if k ≥ 2 then ((1 + Polynomial.X : Polynomial ℤ) ^ 19).coeff (k - 2) else 0) := by
    have hex : (1 + Polynomial.X : Polynomial ℤ) ^ 19 * (1 - 19 * Polynomial.X + 163 * Polynomial.X ^ 2) =
        (1 + Polynomial.X) ^ 19 - 19 * (Polynomial.X ^ 1 * (1 + Polynomial.X) ^ 19) +
        163 * (Polynomial.X ^ 2 * (1 + Polynomial.X) ^ 19) := by ring
    rw [hex, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_ofNat_mul, Polynomial.coeff_ofNat_mul,
      coeff_X_pow_mul_eq, coeff_X_pow_mul_eq]
  have hq : ∀ (l : List ℤ) (m : ℕ), (1 + Polynomial.X * polyFromList l).coeff m =
      if m = 0 then 1 else l.getD (m - 1) 0 := by
    intro l m
    have hex : 1 + Polynomial.X * polyFromList l = 1 + Polynomial.X ^ 1 * polyFromList l := by ring
    rw [hex, Polynomial.coeff_add, Polynomial.coeff_one, coeff_X_pow_mul_eq, coeff_polyFromList]
    split_ifs with h1 h2 <;> simp_all
  have h17 : ((6 * Polynomial.X ^ 2 + 8 * Polynomial.X ^ 3 + 3 * Polynomial.X ^ 4) *
      (1 + Polynomial.X * polyFromList unifQ17List)).coeff k =
      6 * (if k ≥ 2 then if k - 2 = 0 then 1 else unifQ17List.getD (k - 2 - 1) 0 else 0) +
      8 * (if k ≥ 3 then if k - 3 = 0 then 1 else unifQ17List.getD (k - 3 - 1) 0 else 0) +
      3 * (if k ≥ 4 then if k - 4 = 0 then 1 else unifQ17List.getD (k - 4 - 1) 0 else 0) := by
    have hex : (6 * Polynomial.X ^ 2 + 8 * Polynomial.X ^ 3 + 3 * Polynomial.X ^ 4) *
        (1 + Polynomial.X * polyFromList unifQ17List) =
        6 * (Polynomial.X ^ 2 * (1 + Polynomial.X * polyFromList unifQ17List)) +
        8 * (Polynomial.X ^ 3 * (1 + Polynomial.X * polyFromList unifQ17List)) +
        3 * (Polynomial.X ^ 4 * (1 + Polynomial.X * polyFromList unifQ17List)) := by ring
    rw [hex, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_ofNat_mul, Polynomial.coeff_ofNat_mul, Polynomial.coeff_ofNat_mul,
      coeff_X_pow_mul_eq, coeff_X_pow_mul_eq, coeff_X_pow_mul_eq, hq, hq, hq]
  have h18 : ((3 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3) *
      (1 + Polynomial.X * polyFromList unifQ18List)).coeff k =
      3 * (if k ≥ 2 then if k - 2 = 0 then 1 else unifQ18List.getD (k - 2 - 1) 0 else 0) +
      2 * (if k ≥ 3 then if k - 3 = 0 then 1 else unifQ18List.getD (k - 3 - 1) 0 else 0) := by
    have hex : (3 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3) *
        (1 + Polynomial.X * polyFromList unifQ18List) =
        3 * (Polynomial.X ^ 2 * (1 + Polynomial.X * polyFromList unifQ18List)) +
        2 * (Polynomial.X ^ 3 * (1 + Polynomial.X * polyFromList unifQ18List)) := by ring
    rw [hex, Polynomial.coeff_add,
      Polynomial.coeff_ofNat_mul, Polynomial.coeff_ofNat_mul,
      coeff_X_pow_mul_eq, coeff_X_pow_mul_eq, hq, hq]
  rw [h19, h17, h18, coeff_one_add_X_pow, coeff_one_add_X_pow, coeff_one_add_X_pow]

private def ceQList : List ℤ :=
  [163, 1790, 10323, 39217, 106659, 215169, 323646, 350404, 232662, 71162]

private def ceBList : List ℤ :=
  [163, 16110, 371628, 3294228, 13439034, 27111294, 27186264, 12614544, 2093958, 71162]

private lemma ceM_invKL : invKL ceM = polyFromList ceQList := by
  apply invKL_unique ceM_finite (by rw [ceM_rk]; omega) (polyFromList ceQList)
  · intro i hi
    rw [coeff_polyFromList, ceM_rk] at *
    have h10 : 10 ≤ i := by omega
    simp only [ceQList]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
    rfl
  · intro i hi
    rw [ceM_rk] at hi ⊢
    have hRcoeff : ∀ j : ℕ, (RPoly ceM).coeff j = ceCollapsedCoeff (j + 2) := by
      intro j
      have h1 : (RPoly ceM).coeff j = (Polynomial.X ^ 2 * RPoly ceM).coeff (j + 2) := by
        rw [coeff_X_pow_mul_eq, if_pos (by omega)]
        simp
      rw [h1, ceM_X2_RPoly, coeff_ceCollapsedX2R]
    simp only [Polynomial.coeff_add, coeff_polyFromList, hRcoeff]
    have hdec : ∀ j : ℕ, j ≤ 19 →
        ceQList.getD j 0 + ceCollapsedCoeff (j + 2) =
        ceQList.getD (19 - j) 0 + ceCollapsedCoeff (19 - j + 2) := by
      decide
    exact hdec i hi

private lemma ceQ_natDegree : (polyFromList ceQList).natDegree = 9 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_polyFromList]
    simp only [ceQList]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
    rfl
  · rw [coeff_polyFromList]
    decide

private lemma ceM_hadamardBinom : hadamardBinom (invKL ceM) = polyFromList ceBList := by
  rw [ceM_invKL]
  unfold hadamardBinom
  rw [ceQ_natDegree]
  ext i
  rw [Polynomial.finsetSum_coeff, coeff_polyFromList]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range, coeff_polyFromList]
  have hdec : ∀ j : ℕ, j < 10 →
      (Nat.choose 9 j : ℤ) * ceQList.getD j 0 = ceBList.getD j 0 := by
    decide
  by_cases hi : i < 10
  · rw [if_pos hi]
    exact hdec i hi
  · rw [if_neg hi]
    symm
    simp only [ceBList]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
    rfl

end DisproofArxiv2504

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2504_17567.main) := by
  intro hmain
  have hsplits := hmain DisproofArxiv2504.ceM DisproofArxiv2504.ceM_finite
    DisproofArxiv2504.ceM_isSimple
  rw [DisproofArxiv2504.ceM_hadamardBinom] at hsplits
  let p : Polynomial ℤ := DisproofArxiv2504.polyFromList DisproofArxiv2504.ceBList
  have hlt := DisproofArxiv2504.laguerre_turan _ hsplits (-1 : ℝ)
  have hp : p =
      Polynomial.C 163 + Polynomial.C 16110 * Polynomial.X + Polynomial.C 371628 * Polynomial.X ^ 2 +
      Polynomial.C 3294228 * Polynomial.X ^ 3 + Polynomial.C 13439034 * Polynomial.X ^ 4 +
      Polynomial.C 27111294 * Polynomial.X ^ 5 + Polynomial.C 27186264 * Polynomial.X ^ 6 +
      Polynomial.C 12614544 * Polynomial.X ^ 7 + Polynomial.C 2093958 * Polynomial.X ^ 8 +
      Polynomial.C 71162 * Polynomial.X ^ 9 := by
    dsimp only [p]
    unfold DisproofArxiv2504.polyFromList DisproofArxiv2504.ceBList
    rw [List.length_cons]
    simp [Finset.sum_range_succ]
  have hp0 : p.eval (-1 : ℤ) = -16291 := by
    rw [hp]; simp
  have hp1 : p.derivative.eval (-1 : ℤ) = 28890 := by
    rw [hp]; simp [Polynomial.derivative_add]
  have hp2 : p.derivative.derivative.eval (-1 : ℤ) = -2064528 := by
    rw [hp]; simp [Polynomial.derivative_add]
  have hev_map : ∀ q : Polynomial ℤ,
      (q.map (Int.castRingHom ℝ)).eval (-1 : ℝ) = ((q.eval (-1 : ℤ) : ℤ) : ℝ) := by
    intro q
    rw [Polynomial.eval_map, show (-1 : ℝ) = (Int.castRingHom ℝ) (-1 : ℤ) by simp]
    simpa [Polynomial.eval_eq_sum_range] using
      (Polynomial.hom_eval₂ q (RingHom.id ℤ) (Int.castRingHom ℝ) (-1 : ℤ)).symm
  have hd1 : (p.map (Int.castRingHom ℝ)).derivative = p.derivative.map (Int.castRingHom ℝ) :=
    Polynomial.derivative_map p (Int.castRingHom ℝ)
  have hd2 : (p.map (Int.castRingHom ℝ)).derivative.derivative =
      p.derivative.derivative.map (Int.castRingHom ℝ) := by
    rw [hd1, Polynomial.derivative_map]
  change 0 ≤ ((p.map (Int.castRingHom ℝ)).derivative.eval (-1 : ℝ)) ^ 2 -
    (p.map (Int.castRingHom ℝ)).eval (-1 : ℝ) *
      (p.map (Int.castRingHom ℝ)).derivative.derivative.eval (-1 : ℝ) at hlt
  rw [hd2, hd1, hev_map p, hev_map p.derivative, hev_map p.derivative.derivative,
    hp0, hp1, hp2] at hlt
  norm_num at hlt
