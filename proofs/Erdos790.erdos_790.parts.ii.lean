import FormalConjectures.ErdosProblems.«790»

/-! Shorter proof of `Erdos790.erdos_790.parts.ii`:
works directly with `Erdos790.DistinctSubsetSumFree` and `Erdos790.l` (removing the duplicate
`sSup` definition and bridge), replaces the two-stage averaging + pigeonhole coloring with a
single fixed-color random subset bound, and inlines auxiliary modules. -/

namespace Erdos790Short

open Filter Finset
open scoped Classical

private noncomputable def elem (A : Finset ℤ) (s : ℕ) : ℤ :=
  if h : s < A.card then A.orderEmbOfFin rfl ⟨s, h⟩ else 0

private def rank (A : Finset ℤ) (a : ℤ) : ℕ := (A.filter (· < a)).card
private def splitPt (h i : ℕ) : ℕ := i / 2 ^ (h + 1) * 2 ^ (h + 1) + 2 ^ h

private noncomputable def Dset (A : Finset ℤ) (a : ℤ) : Finset ℤ :=
  ((range (Nat.clog 2 A.card)).filter fun h => splitPt h (rank A a) < A.card).image fun h =>
    |elem A (splitPt h (rank A a)) - a|

private noncomputable def Dplus (A : Finset ℤ) (a : ℤ) : Finset ℤ := insert a (Dset A a)
private def dyIdx (a : ℤ) : ℕ := Nat.log 2 a.toNat
private def topIdx (A : Finset ℤ) : ℕ := A.sup dyIdx

private def window (N : ℕ) (δ : ℤ) (M : ℕ) : Finset ℕ :=
  (range (M + 1)).filter fun j => δ ≤ 2 * (N : ℤ) * 2 ^ (j + 1) ∧ (2 : ℤ) ^ j ≤ 2 * δ

private noncomputable def Fset (A : Finset ℤ) (a : ℤ) : Finset ℕ :=
  ((Dplus A a).biUnion fun δ => window A.card δ (topIdx A)).erase (dyIdx a)

private def K (N : ℕ) : ℕ := (Nat.clog 2 N + 1) * (Nat.clog 2 N + 4)
private def idx (A : Finset ℤ) (j : ℕ) : Fin (topIdx A + 1) := Fin.ofNat (topIdx A + 1) j

private lemma bit_split (L i k : ℕ) (hik : i < k) (hk : k < 2 ^ L) :
    ∃ h < L, splitPt h i = splitPt h k ∧ i < splitPt h i ∧ splitPt h k ≤ k := by
  have hex : ∃ m, i / 2 ^ m = k / 2 ^ m :=
    ⟨L, by rw [Nat.div_eq_of_lt hk, Nat.div_eq_of_lt (hik.trans hk)]⟩
  have hmL : Nat.find hex ≤ L := Nat.find_min' hex (by rw [Nat.div_eq_of_lt hk, Nat.div_eq_of_lt (hik.trans hk)])
  have hmspec : i / 2 ^ Nat.find hex = k / 2 ^ Nat.find hex := Nat.find_spec hex
  have hm0 : Nat.find hex ≠ 0 := fun h0 => by rw [h0] at hmspec; simp at hmspec; omega
  obtain ⟨h, hh⟩ : ∃ h, Nat.find hex = h + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hne : i / 2 ^ h ≠ k / 2 ^ h := Nat.find_min hex (by omega)
  rw [hh] at hmL hmspec
  have hpos : 0 < 2 ^ h := by positivity
  set q := i / 2 ^ (h + 1) with hq
  have hi2 : i / 2 ^ h / 2 = q := by rw [Nat.div_div_eq_div_mul, ← pow_succ]
  have hk2 : k / 2 ^ h / 2 = q := by rw [Nat.div_div_eq_div_mul, ← pow_succ, ← hmspec]
  have hle : i / 2 ^ h ≤ k / 2 ^ h := Nat.div_le_div_right hik.le
  have hsp : splitPt h i = (2 * q + 1) * 2 ^ h := by unfold splitPt; rw [← hq, pow_succ]; ring
  have hspk : splitPt h k = splitPt h i := by unfold splitPt; rw [← hmspec]
  refine ⟨h, by omega, hspk.symm, ?_, ?_⟩
  · rw [hsp]; exact (Nat.div_lt_iff_lt_mul hpos).1 (by omega)
  · rw [hspk, hsp]; exact (Nat.le_div_iff_mul_le hpos).1 (by omega)

private lemma rank_orderEmb (A : Finset ℤ) (i : Fin A.card) :
    rank A (A.orderEmbOfFin rfl i) = i := by
  unfold rank
  have h : A.filter (· < A.orderEmbOfFin rfl i) = (Iio i).map (A.orderEmbOfFin rfl).toEmbedding := by
    ext x; simp only [mem_filter, Finset.mem_map, mem_Iio, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hx, hlt⟩
      obtain ⟨j, rfl⟩ : ∃ j, A.orderEmbOfFin rfl j = x := by rw [← Set.mem_range, range_orderEmbOfFin]; exact hx
      exact ⟨j, (A.orderEmbOfFin rfl).lt_iff_lt.1 hlt, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨orderEmbOfFin_mem A rfl j, (A.orderEmbOfFin rfl).lt_iff_lt.2 hj⟩
  rw [h, card_map, Fin.card_Iio]

private lemma distance_lists (A : Finset ℤ) {a b : ℤ} (ha : a ∈ A) (hb : b ∈ A) (hab : a < b) :
    ∃ δ, (δ ∈ Dset A a ∨ δ ∈ Dset A b) ∧ b - a ≤ 2 * δ ∧ δ ≤ b - a := by
  obtain ⟨ia, rfl⟩ : ∃ i, A.orderEmbOfFin rfl i = a := by rw [← Set.mem_range, range_orderEmbOfFin]; exact ha
  obtain ⟨ib, rfl⟩ : ∃ i, A.orderEmbOfFin rfl i = b := by rw [← Set.mem_range, range_orderEmbOfFin]; exact hb
  have hlt : ia.val < ib.val := (A.orderEmbOfFin rfl).lt_iff_lt.1 hab
  have hk : ib.val < 2 ^ Nat.clog 2 A.card := ib.2.trans_le (Nat.le_pow_clog (by decide) _)
  obtain ⟨h, hL, heq, his, hsk⟩ := bit_split _ _ _ hlt hk
  have hsn : splitPt h ib.val < A.card := hsk.trans_lt ib.2
  set e := elem A (splitPt h ib.val)
  have he_eq : e = A.orderEmbOfFin rfl ⟨splitPt h ib.val, hsn⟩ := by simp [e, elem, hsn]
  have hae : A.orderEmbOfFin rfl ia < e := by
    rw [he_eq]; exact (A.orderEmbOfFin rfl).lt_iff_lt.2 (show ia.val < splitPt h ib.val by omega)
  have heb : e ≤ A.orderEmbOfFin rfl ib := by rw [he_eq]; exact (A.orderEmbOfFin rfl).le_iff_le.2 hsk
  have hDa : |e - A.orderEmbOfFin rfl ia| ∈ Dset A (A.orderEmbOfFin rfl ia) := by
    unfold Dset; rw [rank_orderEmb]
    exact mem_image.2 ⟨h, mem_filter.2 ⟨mem_range.2 hL, by omega⟩, by rw [heq]⟩
  have hDb : |e - A.orderEmbOfFin rfl ib| ∈ Dset A (A.orderEmbOfFin rfl ib) := by
    unfold Dset; rw [rank_orderEmb]
    exact mem_image.2 ⟨h, mem_filter.2 ⟨mem_range.2 hL, hsn⟩, rfl⟩
  rw [abs_of_pos (by linarith)] at hDa; rw [abs_of_nonpos (by linarith)] at hDb
  by_cases hc : A.orderEmbOfFin rfl ib - A.orderEmbOfFin rfl ia ≤ 2 * (e - A.orderEmbOfFin rfl ia)
  · exact ⟨e - A.orderEmbOfFin rfl ia, Or.inl hDa, hc, by linarith⟩
  · exact ⟨-(e - A.orderEmbOfFin rfl ib), Or.inr hDb, by linarith, by linarith⟩

private lemma two_pow_dyIdx_le {z : ℤ} (hz : 0 < z) : (2 : ℤ) ^ dyIdx z ≤ z := by
  have h := Nat.pow_log_le_self 2 (show z.toNat ≠ 0 by omega)
  have h' : ((2 ^ dyIdx z : ℕ) : ℤ) ≤ z.toNat := by exact_mod_cast h
  rw [Int.toNat_of_nonneg hz.le] at h'; simpa using h'

private lemma lt_two_pow_dyIdx_succ {z : ℤ} (hz : 0 < z) : z < (2 : ℤ) ^ (dyIdx z + 1) := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) z.toNat
  have h' : (z.toNat : ℤ) < (2 ^ (dyIdx z + 1) : ℕ) := by exact_mod_cast h
  rw [Int.toNat_of_nonneg hz.le] at h'; simpa using h'

private lemma card_Fset_le (A : Finset ℤ) (a : ℤ) : (Fset A a).card ≤ K A.card := by
  have hw : ∀ δ, (window A.card δ (topIdx A)).card ≤ Nat.clog 2 A.card + 4 := fun δ => by
    rcases (window A.card δ (topIdx A)).eq_empty_or_nonempty with h | hne
    · simp [h]
    set j₀ := (window A.card δ (topIdx A)).min' hne
    have hj₀ : j₀ ∈ window A.card δ (topIdx A) := min'_mem _ hne
    have hsub : window A.card δ (topIdx A) ⊆ Ico j₀ (j₀ + (Nat.clog 2 A.card + 4)) := fun j hj => by
      have hle := min'_le _ _ hj
      simp only [window, mem_filter] at hj hj₀
      have hN : (A.card : ℤ) ≤ 2 ^ Nat.clog 2 A.card := by exact_mod_cast Nat.le_pow_clog (by decide) A.card
      have h1 : (2 : ℤ) ^ j ≤ 2 ^ (j₀ + Nat.clog 2 A.card + 3) := by
        calc (2 : ℤ) ^ j ≤ 2 * δ := hj.2.2
          _ ≤ 2 * (2 * A.card * 2 ^ (j₀ + 1)) := by linarith [hj₀.2.1]
          _ = 8 * A.card * 2 ^ j₀ := by ring
          _ ≤ 8 * 2 ^ Nat.clog 2 A.card * 2 ^ j₀ := by gcongr
          _ = 2 ^ (j₀ + Nat.clog 2 A.card + 3) := by ring
      have := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℤ) < 2)).1 h1
      exact mem_Ico.2 ⟨hle, by omega⟩
    exact (card_le_card hsub).trans (by simp)
  have hD : (Dplus A a).card ≤ Nat.clog 2 A.card + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans ((card_filter_le _ _).trans (by simp))) 1)
  unfold Fset K
  calc _ ≤ ((Dplus A a).biUnion fun δ => window A.card δ (topIdx A)).card := card_erase_le
    _ ≤ ∑ δ ∈ Dplus A a, (window A.card δ (topIdx A)).card := card_biUnion_le
    _ ≤ ∑ _δ ∈ Dplus A a, (Nat.clog 2 A.card + 4) := sum_le_sum fun δ _ => hw δ
    _ = (Dplus A a).card * (Nat.clog 2 A.card + 4) := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hD

private lemma obstruction (A : Finset ℤ) (hpos : ∀ a ∈ A, 0 < a) {x : ℤ} (hx : x ∈ A)
    {S : Finset ℤ} (hS : S ⊆ A.erase x) (h2 : 2 ≤ S.card) (hsum : ∑ s ∈ S, s = x) :
    ∃ z ∈ S, ∃ a, (a = x ∨ a ∈ S) ∧ dyIdx z ∈ Fset A a := by
  have hSA : S ⊆ A := hS.trans (erase_subset _ _)
  have hSne : S.Nonempty := card_pos.1 (by omega)
  set b₁ := S.max' hSne; have hb₁ : b₁ ∈ S := max'_mem _ hSne
  set T := S.erase b₁; have hTne : T.Nonempty := card_pos.1 (by rw [card_erase_of_mem hb₁]; omega)
  set z := T.max' hTne; have hzT : z ∈ T := max'_mem _ hTne
  have hzS : z ∈ S := mem_of_mem_erase hzT
  have hzb : z < b₁ := lt_of_le_of_ne (le_max' S z hzS) (ne_of_mem_erase hzT)
  have hz : 0 < z := hpos z (hSA hzS); have hb0 : 0 < b₁ := hz.trans hzb
  have hsplit : b₁ + ∑ s ∈ T, s = x := by rw [add_sum_erase S (fun s => s) hb₁]; exact hsum
  have hTle : ∑ s ∈ T, s ≤ (T.card : ℤ) * z := by
    simpa [nsmul_eq_mul] using sum_le_card_nsmul T id z fun s hs => le_max' T s hs
  have hTge : z ≤ ∑ s ∈ T, s := single_le_sum (fun s hs => (hpos s (hSA (mem_of_mem_erase hs))).le) hzT
  have hSle : ∑ s ∈ S, s ≤ (S.card : ℤ) * b₁ := by
    simpa [nsmul_eq_mul] using sum_le_card_nsmul S id b₁ fun s hs => le_max' S s hs
  have hcard : (S.card : ℤ) ≤ A.card := by exact_mod_cast card_le_card hSA
  have hcardT : (T.card : ℤ) ≤ A.card := by exact_mod_cast (card_erase_le.trans (card_le_card hSA))
  have hzx : 2 * z < x := by linarith
  have hdx : dyIdx z ≠ dyIdx x := by
    have h1 : (2 : ℤ) ^ (dyIdx z + 1) ≤ x := by rw [pow_succ]; linarith [two_pow_dyIdx_le hz]
    have h2' : 2 ^ (dyIdx z + 1) ≤ x.toNat := by
      have : ((2 ^ (dyIdx z + 1) : ℕ) : ℤ) ≤ x.toNat := by rw [Int.toNat_of_nonneg (by linarith)]; simpa using h1
      exact_mod_cast this
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) h2'
    unfold dyIdx at *; omega
  have memF : ∀ {a δ : ℤ}, δ ∈ Dplus A a → δ ≤ 2 * (A.card : ℤ) * z → z ≤ 2 * δ → dyIdx z ≠ dyIdx a →
      dyIdx z ∈ Fset A a := fun {a δ} hδ h1 h2 hne => by
    refine mem_erase.2 ⟨hne, mem_biUnion.2 ⟨δ, hδ, mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le (le_sup (f := dyIdx) (hSA hzS))), ?_, ?_⟩⟩⟩
    · have := mul_le_mul_of_nonneg_left (lt_two_pow_dyIdx_succ hz).le (by positivity : (0 : ℤ) ≤ 2 * A.card)
      linarith
    · linarith [two_pow_dyIdx_le hz]
  refine ⟨z, hzS, ?_⟩
  by_cases hcase : dyIdx b₁ = dyIdx z
  · have hb2 : b₁ < 2 * z := by
      have h1 := lt_two_pow_dyIdx_succ hb0; rw [hcase, pow_succ] at h1
      linarith [two_pow_dyIdx_le hz]
    have : (S.card : ℤ) * b₁ ≤ (A.card : ℤ) * (2 * z) := mul_le_mul hcard hb2.le hb0.le (by positivity)
    exact ⟨x, Or.inl rfl, memF (mem_insert_self _ _) (by linarith) (by linarith) hdx⟩
  · obtain ⟨δ, hδ, hd1, hd2⟩ := distance_lists A (hSA hb₁) hx (by linarith)
    have hw1 : δ ≤ 2 * (A.card : ℤ) * z := by nlinarith [mul_le_mul_of_nonneg_right hcardT hz.le]
    rcases hδ with hδ | hδ
    · exact ⟨b₁, Or.inr hb₁, memF (mem_insert_of_mem hδ) hw1 (by linarith) (Ne.symm hcase)⟩
    · exact ⟨x, Or.inl rfl, memF (mem_insert_of_mem hδ) hw1 (by linarith) hdx⟩

private lemma card_eq_zero {ι : Type*} [Fintype ι] (m : ℕ) [NeZero m] (k : ι) :
    m * (univ.filter fun χ : ι → Fin m => χ k = 0).card = Fintype.card (ι → Fin m) := by
  set e := Equiv.funSplitAt k (Fin m)
  have h1 : (univ.filter fun χ : ι → Fin m => χ k = 0).card = Fintype.card ({i // i ≠ k} → Fin m) := by
    rw [card_filter, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hterm : ∀ b : Fin m, ∀ f : {i // i ≠ k} → Fin m,
        (if e.symm (b, f) k = 0 then 1 else 0 : ℕ) = if b = 0 then 1 else 0 := fun b f => by
      simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
    simp only [hterm, sum_const, card_univ, smul_eq_mul]
    rw [← mul_sum, sum_ite_eq']; simp
  rw [h1, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]

private lemma card_eq_zero_two {ι : Type*} [Fintype ι] (m : ℕ) [NeZero m] {j k : ι} (hjk : j ≠ k) :
    m ^ 2 * (univ.filter fun χ : ι → Fin m => χ k = 0 ∧ χ j = 0).card = Fintype.card (ι → Fin m) := by
  set e := Equiv.funSplitAt k (Fin m)
  have h1 : (univ.filter fun χ : ι → Fin m => χ k = 0 ∧ χ j = 0).card =
      (univ.filter fun f : {i // i ≠ k} → Fin m => f ⟨j, hjk⟩ = 0).card := by
    rw [card_filter, card_filter, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun f _ => ?_
    have hterm : ∀ b : Fin m,
        (if e.symm (b, f) k = 0 ∧ e.symm (b, f) j = 0 then 1 else 0 : ℕ) =
          if b = 0 then (if f ⟨j, hjk⟩ = 0 then 1 else 0) else 0 := fun b => by
      simp only [e, Equiv.funSplitAt, Equiv.piSplitAt, Equiv.coe_fn_symm_mk, dite_true, hjk, dite_false]
      by_cases hb : b = 0 <;> simp [hb]
    simp only [hterm, sum_ite_eq', mem_univ, ite_true]
  have h2 : m * (univ.filter fun f : {i // i ≠ k} → Fin m => f ⟨j, hjk⟩ = 0).card =
      Fintype.card ({i // i ≠ k} → Fin m) := by convert card_eq_zero m (⟨j, hjk⟩ : {i // i ≠ k})
  rw [h1, sq, mul_assoc, h2, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]

private lemma exists_color_subset {α ι : Type*} [Fintype ι] (A : Finset α) (g : α → ι)
    (G : α → Finset ι) (M : ℕ) (hM : 0 < M) (hg : ∀ a ∈ A, g a ∉ G a) (hG : ∀ a ∈ A, (G a).card ≤ M) :
    ∃ χ : ι → Fin (2 * M),
      A.card ≤ 4 * M * (A.filter fun a => χ (g a) = ⟨0, by omega⟩ ∧ ∀ j ∈ G a, χ j ≠ ⟨0, by omega⟩).card := by
  set m := 2 * M
  have : NeZero m := ⟨by omega⟩
  set N := Fintype.card (ι → Fin m)
  let sel (χ : ι → Fin m) (a : α) : Prop := χ (g a) = 0 ∧ ∀ j ∈ G a, χ j ≠ 0
  have hpt : ∀ a ∈ A, N ≤ 4 * M * (univ.filter fun χ : ι → Fin m => sel χ a).card := fun a ha => by
    let U := univ.filter fun χ : ι → Fin m => χ (g a) = 0
    let Bad (j : ι) := univ.filter fun χ : ι → Fin m => χ (g a) = 0 ∧ χ j = 0
    have hcov : U ⊆ (univ.filter fun χ => sel χ a) ∪ (G a).biUnion Bad := fun χ hχ => by
      simp only [U, mem_filter, mem_univ, true_and] at hχ
      by_cases hs : ∀ j ∈ G a, χ j ≠ 0
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hχ, hs⟩)
      · push Not at hs; obtain ⟨j, hj, hj0⟩ := hs
        exact mem_union_right _ (mem_biUnion.2 ⟨j, hj, mem_filter.2 ⟨mem_univ _, hχ, hj0⟩⟩)
    have hle : U.card ≤ (univ.filter fun χ => sel χ a).card + ∑ j ∈ G a, (Bad j).card :=
      (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
    have hmul := Nat.mul_le_mul_left (m ^ 2) hle
    rw [Nat.mul_add, mul_sum] at hmul
    have hU : m ^ 2 * U.card = m * N := by rw [sq, mul_assoc, card_eq_zero m (g a)]
    have hB : ∑ j ∈ G a, m ^ 2 * (Bad j).card = (G a).card * N := by
      rw [sum_congr rfl fun j hj => card_eq_zero_two m (k := g a) (j := j) (fun h => hg a ha (h ▸ hj)),
        sum_const, smul_eq_mul]
    rw [hU, hB] at hmul
    have hGM : (G a).card * N ≤ M * N := Nat.mul_le_mul_right N (hG a ha)
    have h1 : M * N ≤ M * (4 * M * (univ.filter fun χ => sel χ a).card) := by
      have hm2 : m ^ 2 = M * (4 * M) := by dsimp [m]; ring
      have hmN : m * N = 2 * (M * N) := by dsimp [m]; ring
      nlinarith
    exact Nat.le_of_mul_le_mul_left h1 hM
  have hsum : A.card * N ≤ 4 * M * ∑ χ : ι → Fin m, (A.filter fun a => sel χ a).card := by
    calc A.card * N = ∑ _a ∈ A, N := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ a ∈ A, 4 * M * (univ.filter fun χ : ι → Fin m => sel χ a).card := sum_le_sum hpt
      _ = 4 * M * ∑ a ∈ A, ∑ χ : ι → Fin m, (if sel χ a then 1 else 0) := by simp_rw [← mul_sum, card_filter]
      _ = 4 * M * ∑ χ : ι → Fin m, (A.filter fun a => sel χ a).card := by rw [sum_comm]; simp_rw [card_filter]
  by_contra hcon; push Not at hcon
  have hlt : ∑ χ : ι → Fin m, 4 * M * (A.filter fun a => sel χ a).card < ∑ _χ : ι → Fin m, A.card :=
    sum_lt_sum_of_nonempty ⟨fun _ => 0, mem_univ _⟩ fun χ _ => hcon χ
  rw [← mul_sum, sum_const, card_univ, smul_eq_mul, mul_comm (Fintype.card _)] at hlt
  change 4 * M * ∑ χ : ι → Fin m, (A.filter fun a => sel χ a).card < A.card * N at hlt
  omega

private lemma positive_case (A : Finset ℤ) (hpos : ∀ a ∈ A, 0 < a) :
    ∃ B ⊆ A, Erdos790.DistinctSubsetSumFree B ∧ A.card ≤ 4 * K A.card * B.card := by
  have hK : 0 < K A.card := by unfold K; positivity
  have hni : ∀ a ∈ A, idx A (dyIdx a) ∉ (Fset A a).image (idx A) := fun a ha h => by
    obtain ⟨j, hj, heq⟩ := mem_image.1 h
    obtain ⟨hne, hbi⟩ := mem_erase.1 hj
    obtain ⟨δ, _, hw⟩ := mem_biUnion.1 hbi
    have hv := congrArg Fin.val heq
    simp only [idx, Fin.val_ofNat] at hv
    have hda : dyIdx a < topIdx A + 1 := Nat.lt_succ_of_le (le_sup (f := dyIdx) ha)
    rw [Nat.mod_eq_of_lt (mem_range.1 (mem_filter.1 hw).1), Nat.mod_eq_of_lt hda] at hv
    exact hne hv
  obtain ⟨χ, hχ⟩ := exists_color_subset A (fun a => idx A (dyIdx a))
    (fun a => (Fset A a).image (idx A)) (K A.card) hK hni fun a _ => card_image_le.trans (card_Fset_le A a)
  let B := A.filter fun a => χ (idx A (dyIdx a)) = ⟨0, by omega⟩ ∧ ∀ j ∈ (Fset A a).image (idx A), χ j ≠ ⟨0, by omega⟩
  refine ⟨B, filter_subset _ _, fun x hx S hS h2 hsum => ?_, by convert hχ⟩
  have hSA : S ⊆ A.erase x := hS.trans (erase_subset_erase x (filter_subset _ _))
  obtain ⟨z, hzS, a, ha, hmem⟩ := obstruction A hpos (mem_filter.1 hx).1 hSA h2 hsum
  have haB : a ∈ B := by rcases ha with rfl | ha; exacts [hx, mem_of_mem_erase (hS ha)]
  exact (mem_filter.1 haB).2.2 _ (mem_image_of_mem _ hmem) (mem_filter.1 (mem_of_mem_erase (hS hzS))).2.1

private lemma l_lower_log_sq (n : ℕ) (hn : 2 ≤ n) :
    (1 / 1024 : ℝ) * n / Real.log n ^ 2 ≤ Erdos790.l n := by
  have hgen : ∀ A : Finset ℤ, A.card = n → ∃ B ⊆ A, Erdos790.DistinctSubsetSumFree B ∧ n ≤ 16 * K n * B.card := by
    intro A hA
    have hsplit : A.card ≤ 4 * (A.filter (0 < ·)).card ∨ A.card ≤ 4 * (A.filter (· < 0)).card := by
      have hsub : A ⊆ insert 0 (A.filter (0 < ·) ∪ A.filter (· < 0)) := fun x hx => by
        rcases lt_trichotomy x 0 with h | h | h <;> simp [hx, h]
      have := (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) 1))
      omega
    have hKm : ∀ {M N}, M ≤ N → K M ≤ K N := fun h => by
      unfold K; have := Nat.clog_mono_right 2 h; exact Nat.mul_le_mul (by omega) (by omega)
    rcases hsplit with h | h
    · obtain ⟨B, hBP, hB, hc⟩ := positive_case (A.filter (0 < ·)) fun _ ha => (mem_filter.1 ha).2
      have := Nat.mul_le_mul_right B.card (hKm (card_le_card (filter_subset (0 < ·) A)))
      exact ⟨B, hBP.trans (filter_subset _ _), hB, by rw [← hA]; nlinarith⟩
    · let P := (A.filter (· < 0)).image Neg.neg
      obtain ⟨B, hBP, hB, hc⟩ := positive_case P fun a ha => by
        obtain ⟨y, hy, rfl⟩ := mem_image.1 ha; have := (mem_filter.1 hy).2; omega
      refine ⟨B.image Neg.neg, fun y hy => ?_, fun x hx S hS h2 hsum => ?_, ?_⟩
      · obtain ⟨w, hw, rfl⟩ := mem_image.1 hy
        obtain ⟨v, hv, rfl⟩ := mem_image.1 (hBP hw); simpa using (mem_filter.1 hv).1
      · obtain ⟨w, hw, rfl⟩ := mem_image.1 hx
        refine hB w hw (S.image Neg.neg) (fun y hy => ?_) (by rwa [card_image_of_injective _ neg_injective]) ?_
        · obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
          obtain ⟨hzw, hzB⟩ := mem_erase.1 (hS hz)
          obtain ⟨u, hu, rfl⟩ := mem_image.1 hzB
          exact mem_erase.2 ⟨fun h => hzw (by linarith), by simpa using hu⟩
        · rw [sum_image fun _ _ _ _ h => neg_injective h, sum_neg_distrib, hsum, neg_neg]
      · have hPc : P.card = (A.filter (· < 0)).card := card_image_of_injective _ neg_injective
        rw [card_image_of_injective _ neg_injective]
        have := Nat.mul_le_mul_right B.card (hKm (show P.card ≤ A.card by rw [hPc]; exact card_le_card (filter_subset _ _)))
        rw [← hA]; nlinarith
  set M := 16 * K n
  have hM : 0 < M := by dsimp [M, K]; positivity
  set k₀ := (n + M - 1) / M
  have hk₀_le : k₀ ≤ n := Nat.div_le_of_le_mul (by
    have : 1 ≤ M := hM; have : n + M ≤ M * n + 1 := by nlinarith
    omega)
  have hG : Erdos790.Guarantees n k₀ := fun A hA => by
    obtain ⟨B, hBA, hB, hc⟩ := hgen A hA
    exact ⟨B, hBA, hB, (Nat.div_le_iff_le_mul_add_pred hM).2 (by omega)⟩
  have hle : k₀ ≤ Erdos790.l n := by unfold Erdos790.l; exact Nat.le_findGreatest hk₀_le hG
  have hlow : n ≤ M * Erdos790.l n := by
    have h1 := Nat.div_add_mod (n + M - 1) M
    have h2 := Nat.mod_lt (n + M - 1) hM
    have h3 : M * k₀ ≤ M * Erdos790.l n := Nat.mul_le_mul_left M hle
    change M * k₀ + (n + M - 1) % M = n + M - 1 at h1; omega
  have hKlog : (K n : ℝ) ≤ 64 * Real.log n ^ 2 := by
    unfold K
    have hpow : 2 ^ (Nat.clog 2 n - 1) < n := by
      simpa [Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega)
    set c := Nat.clog 2 n; set p := c - 1
    have hl2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hL2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have hpl : (p : ℝ) * Real.log 2 < Real.log n := by
      have h1 : (2 : ℝ) ^ p < n := by exact_mod_cast hpow
      simpa [Real.log_pow] using Real.log_lt_log (by positivity) h1
    have hcR : (c : ℝ) ≤ p + 1 := by exact_mod_cast (show c ≤ p + 1 by omega)
    have hpL : (p : ℝ) * 0.69 ≤ Real.log n := by nlinarith
    push_cast; nlinarith [mul_le_mul hcR hcR (by positivity) (by positivity)]
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have h1 : (n : ℝ) ≤ 16 * K n * Erdos790.l n := by exact_mod_cast hlow
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hKlog (Nat.cast_nonneg (α := ℝ) (Erdos790.l n))]

end Erdos790Short

theorem OMA.solution : type_of% @Erdos790.erdos_790.parts.ii := by
  open Erdos790Short Filter in
  refine tendsto_atTop_mono' atTop ?_
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop)
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).bound
    (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 1 / 1024))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop 2] with n hn h2n
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [Real.norm_of_nonneg hl.le, Real.norm_of_nonneg (by positivity)] at hn
  have hsq : Real.log (n : ℝ) ^ 2 ≤ (1 / 1024 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
    calc Real.log (n : ℝ) ^ 2 ≤ (Real.sqrt (1 / 1024) * (n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := pow_le_pow_left₀ hl.le hn 2
      _ = (1 / 1024 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]; norm_num
  have h75 : (n : ℝ) ^ (3 / 4 : ℝ) ≤ Erdos790.l n := by
    refine le_trans ?_ (l_lower_log_sq n h2n)
    rw [le_div_iff₀ (by positivity)]
    calc (n : ℝ) ^ (3 / 4 : ℝ) * Real.log (n : ℝ) ^ 2
        ≤ (n : ℝ) ^ (3 / 4 : ℝ) * ((1 / 1024) * (n : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
      _ = (1 / 1024) * ((n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ = (1 / 1024) * n := by rw [← Real.rpow_add hnpos]; norm_num
  simp only [Function.comp]
  rw [le_div_iff₀ (Real.sqrt_pos.2 hnpos), Real.sqrt_eq_rpow, ← Real.rpow_add hnpos]
  norm_num; exact h75
