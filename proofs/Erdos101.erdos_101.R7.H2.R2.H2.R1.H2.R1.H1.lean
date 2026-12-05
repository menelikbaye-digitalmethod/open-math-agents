import OMAReductions.R_Erdos101_erdos_101_R7_H2_R2_H2_R1_H2_R1

/-!
# Ordered four-strip localization for Erdős Problem 101

The degree-four line traces come from the registered graph-point equation and
the no-five-collinear hypothesis. The accepted ancestor's `graph_collinear`
and `fiber_bound` give the trace bound.

Following the block method in the registered H1, we charge every line with
a repeated block to a distinct ordered pair within a block. A pigeonhole
argument selects common boundaries from the other lines.
-/

namespace OMA.Erdos101OrderedStrips

private noncomputable def cutRank (X : Finset ℝ) (x : ℝ) : ℕ :=
  if hx : x ∈ X then ((X.orderIsoOfFin rfl).symm ⟨x, hx⟩).val else 0

private noncomputable def cutPoint (X : Finset ℝ) (i : ℕ) : ℝ :=
  if hi : i < X.card then ((X.orderIsoOfFin rfl) ⟨i, hi⟩).val else 0

private theorem cutRank_lt {X : Finset ℝ} {x : ℝ} (hx : x ∈ X) : cutRank X x < X.card := by
  simpa only [cutRank, dif_pos hx] using ((X.orderIsoOfFin rfl).symm ⟨x, hx⟩).isLt

private theorem cutPoint_rank {X : Finset ℝ} {x : ℝ} (hx : x ∈ X) :
    cutPoint X (cutRank X x) = x := by
  simp [cutRank, cutPoint, hx]

private theorem cutRank_strict {X : Finset ℝ} {x y : ℝ} (hx : x ∈ X) (hy : y ∈ X)
    (hxy : x < y) : cutRank X x < cutRank X y := by
  simp only [cutRank, dif_pos hx, dif_pos hy]
  exact (X.orderIsoOfFin rfl).symm.strictMono (show (⟨x, hx⟩ : X) < ⟨y, hy⟩ from hxy)

private theorem cutPoint_strict {X : Finset ℝ} {i j : ℕ} (hj : j < X.card) (hij : i < j) :
    cutPoint X i < cutPoint X j := by
  have hi := hij.trans hj
  simp only [cutPoint, dif_pos hi, dif_pos hj]
  exact (X.orderIsoOfFin rfl).strictMono (show (⟨i, hi⟩ : Fin X.card) < ⟨j, hj⟩ from hij)

private theorem blockStart_le {X : Finset ℝ} {x : ℝ} (hx : x ∈ X) (B : ℕ) :
    cutPoint X (cutRank X x / B * B) ≤ x := by
  have h := Nat.div_mul_le_self (cutRank X x) B
  rcases h.lt_or_eq with h | h
  · exact (cutPoint_strict (cutRank_lt hx) h).le.trans_eq (cutPoint_rank hx)
  · rw [h, cutPoint_rank hx]

private theorem lt_blockStart {X : Finset ℝ} {x y : ℝ} (hx : x ∈ X) (hy : y ∈ X)
    {B : ℕ} (hB : 0 < B) (hxy : cutRank X x / B < cutRank X y / B) :
    x < cutPoint X (cutRank X y / B * B) := by
  have h := (Nat.div_lt_iff_lt_mul hB).mp hxy
  have h' := (Nat.div_mul_le_self (cutRank X y) B).trans_lt (cutRank_lt hy)
  exact (cutPoint_rank hx) ▸ cutPoint_strict h' h

private def repeatedBlock (X : Finset ℝ) (B : ℕ) (S : Finset ℝ) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ cutRank X x / B = cutRank X y / B

open scoped Classical in
private theorem repeatedBlock_card {κ : Type*} [DecidableEq κ]
    {n B : ℕ} (hB : 0 < B) (X : Finset ℝ) (hX : X.card ≤ n)
    (L : Finset κ) (T : κ → Finset ℝ) (hT : ∀ l ∈ L, T l ⊆ X)
    (huni : ∀ l ∈ L, ∀ l' ∈ L, ∀ x ∈ T l, ∀ y ∈ T l,
      x ≠ y → x ∈ T l' → y ∈ T l' → l = l') :
    (L.filter (fun l => repeatedBlock X B (T l))).card ≤ n * B := by
  classical
  let bad := L.filter fun l => repeatedBlock X B (T l)
  have hmem (l : bad) : l.val ∈ L := (Finset.mem_filter.mp l.property).1
  have hrep (l : bad) : ∃ x ∈ T l.val, ∃ y ∈ T l.val,
      x ≠ y ∧ cutRank X x / B = cutRank X y / B :=
    (Finset.mem_filter.mp l.property).2
  choose x hx y hy hne hsame using hrep
  have hxX (l : bad) := hT l.val (hmem l) (hx l)
  have hyX (l : bad) := hT l.val (hmem l) (hy l)
  let charge (l : bad) : Fin n × Fin B :=
    (⟨cutRank X (x l), (cutRank_lt (hxX l)).trans_le hX⟩,
     ⟨cutRank X (y l) % B, Nat.mod_lt _ hB⟩)
  have hinj : Function.Injective charge := by
    intro l l' he
    have he₁ : cutRank X (x l) = cutRank X (x l') :=
      congrArg (fun p : Fin n × Fin B => p.1.val) he
    have he₂ : cutRank X (y l) % B = cutRank X (y l') % B :=
      congrArg (fun p : Fin n × Fin B => p.2.val) he
    have he₃ : cutRank X (y l) / B = cutRank X (y l') / B := by
      rw [← hsame l, ← hsame l', he₁]
    have hry : cutRank X (y l) = cutRank X (y l') := by
      calc
        _ = cutRank X (y l) % B + B * (cutRank X (y l) / B) := (Nat.mod_add_div _ _).symm
        _ = cutRank X (y l') % B + B * (cutRank X (y l') / B) := by rw [he₂, he₃]
        _ = _ := Nat.mod_add_div _ _
    have ex : x l = x l' := by
      simpa only [cutPoint_rank (hxX l), cutPoint_rank (hxX l')] using congrArg (cutPoint X) he₁
    have ey : y l = y l' := by
      simpa only [cutPoint_rank (hyX l), cutPoint_rank (hyX l')] using congrArg (cutPoint X) hry
    exact Subtype.ext (huni _ (hmem l) _ (hmem l') _ (hx l) _ (hy l) (hne l)
      (ex ▸ hx l') (ey ▸ hy l'))
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, bad] using
    Fintype.card_le_of_injective charge hinj

theorem orderedFourCuts {κ : Type*} [DecidableEq κ] (n K : ℕ) (hK : 0 < K) (hn : K ≤ n)
    (X : Finset ℝ) (hX : X.card ≤ n) (L : Finset κ) (T : κ → Finset ℝ)
    (hT : ∀ l ∈ L, T l ⊆ X ∧ (T l).card = 4)
    (huni : ∀ l ∈ L, ∀ l' ∈ L, ∀ x ∈ T l, ∀ y ∈ T l,
      x ≠ y → x ∈ T l' → y ∈ T l' → l = l')
    (δ : ℝ) (hδ : 0 < δ) (hKδ : 4 < δ * (K : ℝ)) (hd : δ * (n : ℝ)^2 ≤ (L.card : ℝ)) :
    ∃ a b c : ℝ, a < b ∧ b < c ∧ δ / (2 * (K : ℝ)^3) * (n : ℝ)^2 ≤
      ((L.filter (fun l => ∃ p ∈ T l, ∃ y ∈ T l, ∃ z ∈ T l, ∃ q ∈ T l,
         p < a ∧ a ≤ y ∧ y < b ∧ b ≤ z ∧ z < c ∧ c ≤ q)).card : ℝ) := by
  classical
  let B := n / K + 1
  have hB : 0 < B := Nat.succ_pos _
  have hcover : n < K * B := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hK).mp (Nat.lt_succ_self _)
  have hsize : K * B ≤ 2 * n := by
    dsimp [B]
    rw [Nat.mul_add_one, Nat.mul_comm K (n / K)]
    have := Nat.div_mul_le_self n K
    omega
  let bad := L.filter (fun l => repeatedBlock X B (T l))
  let good := L.filter (fun l => ¬ repeatedBlock X B (T l))
  have hbad : bad.card ≤ n * B := repeatedBlock_card hB X hX L T (fun l hl => (hT l hl).1) huni
  have hkR : (0 : ℝ) < K := by exact_mod_cast hK
  have hnR : (0 : ℝ) < n := by exact_mod_cast (hK.trans_le hn)
  have hbadK : bad.card * K ≤ 2 * n^2 := by
    calc
      _ ≤ n * B * K := Nat.mul_le_mul_right K hbad
      _ = n * (K * B) := by ring
      _ ≤ n * (2 * n) := Nat.mul_le_mul_left n hsize
      _ = _ := by ring
  have hbadR : (bad.card : ℝ) ≤ δ / 2 * (n : ℝ)^2 := by
    calc
      _ ≤ (2 / (K : ℝ)) * (n : ℝ)^2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hkR]
        exact_mod_cast hbadK
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        apply (div_le_iff₀ hkR).mpr
        linarith only [hKδ]
  have hsplit : bad.card + good.card = L.card :=
    Finset.card_filter_add_card_filter_not (s := L) _
  have hgood : δ / 2 * (n : ℝ)^2 ≤ good.card := by
    have h := (show (bad.card : ℝ) + (good.card : ℝ) = L.card by exact_mod_cast hsplit)
    linarith only [hbadR, hd, h]
  let pt (l : κ) (i : Fin 4) : ℝ :=
    if h : (T l).card = 4 then (T l).orderEmbOfFin h i else 0
  have pt_mem {l : κ} (hl : l ∈ L) (i : Fin 4) : pt l i ∈ T l := by
    simpa only [pt, dif_pos (hT l hl).2] using (T l).orderEmbOfFin_mem (hT l hl).2 i
  have pt_X {l : κ} (hl : l ∈ L) (i : Fin 4) : pt l i ∈ X := (hT l hl).1 (pt_mem hl i)
  let block (x : ℝ) := cutRank X x / B
  have block_lt {x : ℝ} (hx : x ∈ X) : block x < K :=
    (Nat.div_lt_iff_lt_mul hB).mpr (((cutRank_lt hx).trans_le hX).trans hcover)
  have block_strict {l : κ} (hl : l ∈ good) {i j : Fin 4} (hij : i < j) :
      block (pt l i) < block (pt l j) := by
    obtain ⟨hlL, hnrep⟩ := Finset.mem_filter.mp hl
    have hpt : pt l i < pt l j := by
      simpa only [pt, dif_pos (hT l hlL).2] using ((T l).orderEmbOfFin (hT l hlL).2).strictMono hij
    apply lt_of_le_of_ne (Nat.div_le_div_right (cutRank_strict (pt_X hlL _) (pt_X hlL _) hpt).le)
    exact fun he => hnrep ⟨_, pt_mem hlL i, _, pt_mem hlL j, hpt.ne, he⟩
  let color (l : κ) := (block (pt l 1), block (pt l 2), block (pt l 3))
  let U := (Finset.range K) ×ˢ ((Finset.range K) ×ˢ (Finset.range K))
  have hmap : (good : Set κ).MapsTo color U := by
    intro l hl
    have hlL := (Finset.mem_filter.mp hl).1
    simpa only [U, color, Finset.mem_coe, Finset.mem_product, Finset.mem_range] using
      And.intro (block_lt (pt_X hlL 1)) ⟨block_lt (pt_X hlL 2), block_lt (pt_X hlL 3)⟩
  let fiber (v : ℕ × ℕ × ℕ) := good.filter (fun l => color l = v)
  have hsum : (good.card : ℝ) = ∑ v ∈ U, ((fiber v).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise hmap
  let mass := δ / (2 * (K : ℝ)^3) * (n : ℝ)^2
  have hmass : 0 < mass := by dsimp [mass]; positivity
  have hUcard : U.card = K^3 := by simp [U, pow_succ, mul_assoc]
  have htotal : ∑ _v ∈ U, mass ≤ ∑ v ∈ U, ((fiber v).card : ℝ) := by
    rw [← hsum, Finset.sum_const, nsmul_eq_mul, hUcard, Nat.cast_pow]
    calc
      _ = δ / 2 * (n : ℝ)^2 := by dsimp [mass]; field_simp
      _ ≤ _ := hgood
  have hU : U.Nonempty := ⟨(0,0,0), by simp [U, hK]⟩
  obtain ⟨v, _, hv⟩ := Finset.exists_le_of_sum_le hU htotal
  let start (d : ℕ) := cutPoint X (d * B)
  have strips {l : κ} (hl : l ∈ fiber v) :
      ∃ p ∈ T l, ∃ y ∈ T l, ∃ z ∈ T l, ∃ q ∈ T l,
        p < start v.1 ∧ start v.1 ≤ y ∧ y < start v.2.1 ∧ start v.2.1 ≤ z ∧
        z < start v.2.2 ∧ start v.2.2 ≤ q := by
    obtain ⟨hg, hc⟩ := Finset.mem_filter.mp hl
    have hlL := (Finset.mem_filter.mp hg).1
    have h₁ : block (pt l 1) = v.1 := congrArg Prod.fst hc
    have h₂ : block (pt l 2) = v.2.1 := congrArg (fun w : ℕ × ℕ × ℕ => w.2.1) hc
    have h₃ : block (pt l 3) = v.2.2 := congrArg (fun w : ℕ × ℕ × ℕ => w.2.2) hc
    rw [← h₁, ← h₂, ← h₃]
    refine ⟨_, pt_mem hlL 0, _, pt_mem hlL 1, _, pt_mem hlL 2, _, pt_mem hlL 3, ?_,
      blockStart_le (pt_X hlL 1) B, ?_, blockStart_le (pt_X hlL 2) B, ?_,
      blockStart_le (pt_X hlL 3) B⟩
    · exact lt_blockStart (pt_X hlL 0) (pt_X hlL 1) hB (block_strict hg (by decide : (0 : Fin 4) < 1))
    · exact lt_blockStart (pt_X hlL 1) (pt_X hlL 2) hB (block_strict hg (by decide : (1 : Fin 4) < 2))
    · exact lt_blockStart (pt_X hlL 2) (pt_X hlL 3) hB (block_strict hg (by decide : (2 : Fin 4) < 3))
  have hf : 0 < (fiber v).card := by exact_mod_cast hmass.trans_le hv
  obtain ⟨l, hl⟩ := Finset.card_pos.mp hf
  obtain ⟨_, _, _, _, _, _, _, _, _, h₁, h₂, h₃, h₄, _⟩ := strips hl
  refine ⟨start v.1, start v.2.1, start v.2.2, h₁.trans_lt h₂, h₃.trans_lt h₄, hv.trans ?_⟩
  exact_mod_cast Finset.card_le_card (fun l hl =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).1, strips hl⟩)

open Finset EuclideanGeometry
open scoped Classical Finset

private noncomputable def secantKey (f : ℝ → ℝ) (ab : ℝ × ℝ) : ℝ × ℝ :=
  let m := (f ab.2 - f ab.1) / (ab.2 - ab.1)
  (m, f ab.1 - m * ab.1)

private lemma secantEquation (f : ℝ → ℝ) {ab : ℝ × ℝ} (hne : ab.1 ≠ ab.2) (t : ℝ) :
    (ab.2 - ab.1) * (f t - f ab.1) = (f ab.2 - f ab.1) * (t - ab.1) ↔
      f t = (secantKey f ab).1 * t + (secantKey f ab).2 := by
  let m := (secantKey f ab).1
  have hdx : ab.2 - ab.1 ≠ 0 := sub_ne_zero.mpr hne.symm
  have hm : m * (ab.2 - ab.1) = f ab.2 - f ab.1 :=
    div_mul_cancel₀ _ hdx
  change _ ↔ f t = m * t + (f ab.1 - m * ab.1)
  rw [← hm]
  constructor
  · intro h
    have hz : (ab.2 - ab.1) * (f t - (m * t + (f ab.1 - m * ab.1))) = 0 := by
      linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hdx)
  · intro h
    rw [h]
    ring

private lemma secantKey_eq {f : ℝ → ℝ} {ab l : ℝ × ℝ} (hne : ab.1 ≠ ab.2)
    (ha : f ab.1 = l.1 * ab.1 + l.2) (hb : f ab.2 = l.1 * ab.2 + l.2) :
    secantKey f ab = l := by
  have hm : (secantKey f ab).1 = l.1 :=
    (div_eq_iff (sub_ne_zero.mpr hne.symm)).mpr (by linear_combination hb - ha)
  apply Prod.ext hm
  change f ab.1 - (secantKey f ab).1 * ab.1 = l.2
  rw [hm, ha]
  ring

private noncomputable def trace (X : Finset ℝ) (f : ℝ → ℝ) (l : ℝ × ℝ) : Finset ℝ :=
  X.filter (fun t => f t = l.1 * t + l.2)

private lemma trace_subset (X : Finset ℝ) (f : ℝ → ℝ) (l : ℝ × ℝ) : trace X f l ⊆ X :=
  filter_subset _ _

private lemma trace_card_le {U W : Finset ℝ²} (hWU : W ⊆ U)
    (hnc : NonCollinearFor 5 (U : Set ℝ²)) {X : Finset ℝ} {f : ℝ → ℝ}
    (hf : ∀ x ∈ X, !₂[x, f x] ∈ W) (l : ℝ × ℝ) : (trace X f l).card ≤ 4 := by
  let g (p : ℝ²) := p 1 - l.1 * p 0
  have hg : Collinear ℝ {p : ℝ² | g p = l.2} := by
    have heq : {p : ℝ² | g p = l.2} = {p : ℝ² | p 1 = l.1 * p 0 + l.2} := by
      ext p
      change p 1 - l.1 * p 0 = l.2 ↔ p 1 = l.1 * p 0 + l.2
      constructor <;> intro h <;> linarith
    rw [heq]
    exact OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R1.graph_collinear l.1 l.2
  apply le_trans _ (OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R1.fiber_bound hWU hnc g l.2 hg)
  apply card_le_card_of_injOn (fun x => !₂[x, f x])
  · intro x hx
    obtain ⟨hxX, hxline⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hf x hxX, ?_⟩
    change (!₂[x, f x] : ℝ²) 1 - l.1 * (!₂[x, f x] : ℝ²) 0 = l.2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  · intro x _ y _ h
    simpa using congrArg (fun p : ℝ² => p 0) h

private noncomputable def richPairs (X : Finset ℝ) (f : ℝ → ℝ) : Finset (ℝ × ℝ) :=
  (X ×ˢ X).filter (fun ab => ab.1 ≠ ab.2 ∧
    4 ≤ (X.filter (fun t => (ab.2 - ab.1) * (f t - f ab.1) =
      (f ab.2 - f ab.1) * (t - ab.1))).card)

private noncomputable def richLines (X : Finset ℝ) (f : ℝ → ℝ) : Finset (ℝ × ℝ) :=
  (richPairs X f).image (secantKey f)

private lemma trace_card_ge {X : Finset ℝ} {f : ℝ → ℝ} {l : ℝ × ℝ}
    (hl : l ∈ richLines X f) : 4 ≤ (trace X f l).card := by
  obtain ⟨ab, hp, rfl⟩ := mem_image.mp hl
  obtain ⟨_, hne, hcard⟩ := mem_filter.mp hp
  have heq : X.filter (fun t => (ab.2 - ab.1) * (f t - f ab.1) =
      (f ab.2 - f ab.1) * (t - ab.1)) = trace X f (secantKey f ab) := by
    ext t
    simp [trace, secantEquation f hne t]
  rwa [← heq]

private lemma trace_pair_unique {X : Finset ℝ} {f : ℝ → ℝ} {l l' : ℝ × ℝ} {x y : ℝ}
    (hx : x ∈ trace X f l) (hy : y ∈ trace X f l) (hne : x ≠ y)
    (hx' : x ∈ trace X f l') (hy' : y ∈ trace X f l') : l = l' := by
  have h₁ : secantKey f (x, y) = l :=
    secantKey_eq hne (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have h₂ : secantKey f (x, y) = l' :=
    secantKey_eq hne (mem_filter.mp hx').2 (mem_filter.mp hy').2
  exact h₁.symm.trans h₂

private lemma rich_pairs_card_le {X : Finset ℝ} {f : ℝ → ℝ}
    (htrace : ∀ l ∈ richLines X f, (trace X f l).card ≤ 4) :
    (richPairs X f).card ≤ 16 * (richLines X f).card := by
  rw [card_eq_sum_card_image (secantKey f) (richPairs X f)]
  calc
    _ ≤ ∑ _l ∈ richLines X f, 16 := by
      apply sum_le_sum
      intro l hl
      have hsub : (richPairs X f).filter (fun ab => secantKey f ab = l) ⊆
          trace X f l ×ˢ trace X f l := by
        intro ab hab
        obtain ⟨habP, hkey⟩ := mem_filter.mp hab
        obtain ⟨habX, hne, _⟩ := mem_filter.mp habP
        obtain ⟨ha, hb⟩ := mem_product.mp habX
        exact mem_product.mpr
          ⟨mem_filter.mpr ⟨ha, hkey ▸ (secantEquation f hne ab.1).mp (by simp)⟩,
           mem_filter.mpr ⟨hb, hkey ▸ (secantEquation f hne ab.2).mp (mul_comm _ _)⟩⟩
      refine (card_le_card hsub).trans ?_
      rw [card_product]
      exact Nat.mul_le_mul (htrace l hl) (htrace l hl)
    _ = 16 * (richLines X f).card := by simp [mul_comm]

private noncomputable def crossingPairs (X : Finset ℝ) (f : ℝ → ℝ) (a b c : ℝ) :
    Finset (ℝ × ℝ) :=
  (X ×ˢ X).filter (fun ab => ab.1 < a ∧ c ≤ ab.2 ∧
    ∃ y ∈ X, a ≤ y ∧ y < b ∧ ∃ z ∈ X, b ≤ z ∧ z < c ∧
      ∀ t ∈ ({y, z} : Finset ℝ), (ab.2 - ab.1) * (f t - f ab.1) =
        (f ab.2 - f ab.1) * (t - ab.1))

private lemma crossing_card_le (X : Finset ℝ) (f : ℝ → ℝ) (L : Finset (ℝ × ℝ))
    {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    (L.filter (fun l => ∃ p ∈ trace X f l, ∃ y ∈ trace X f l, ∃ z ∈ trace X f l,
      ∃ q ∈ trace X f l, p < a ∧ a ≤ y ∧ y < b ∧ b ≤ z ∧ z < c ∧ c ≤ q)).card
        ≤ (crossingPairs X f a b c).card := by
  apply le_trans _ (card_image_le (f := secantKey f) (s := crossingPairs X f a b c))
  apply card_le_card
  intro l hl
  obtain ⟨_, p, hp, y, hy, z, hz, q, hq, hpa, hay, hyb, hbz, hzc, hcq⟩ :=
    mem_filter.mp hl
  obtain ⟨hpX, hpLine⟩ := mem_filter.mp hp
  obtain ⟨hqX, hqLine⟩ := mem_filter.mp hq
  have hne : p ≠ q := ne_of_lt (hpa.trans (hab.trans (hbc.trans_le hcq)))
  have hkey : secantKey f (p, q) = l := secantKey_eq hne hpLine hqLine
  refine mem_image.mpr ⟨(p, q), mem_filter.mpr ?_, hkey⟩
  refine ⟨mem_product.mpr ⟨hpX, hqX⟩, hpa, hcq,
    y, trace_subset X f l hy, hay, hyb,
    z, trace_subset X f l hz, hbz, hzc, ?_⟩
  intro t ht
  apply (secantEquation f hne t).mpr
  rw [hkey]
  have ht' : t ∈ trace X f l := by
    rcases mem_insert.mp ht with hty | htz
    · rwa [hty]
    · rw [mem_singleton.mp htz]
      exact hz
  exact (mem_filter.mp ht').2

end OMA.Erdos101OrderedStrips

open Finset EuclideanGeometry OMA.Erdos101OrderedStrips
open scoped Classical Finset

/-- The registered ordered four-strip localization step. -/
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R1_H2_R1.H1 := by
  intro ε hε
  let δ : ℝ := ε / 16
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨K, hK⟩ := exists_nat_gt (max (1 : ℝ) (4 / δ))
  have hKpos : 0 < K := by
    have h : (1 : ℝ) < K := (le_max_left _ _).trans_lt hK
    exact Nat.pos_of_ne_zero (by rintro rfl; norm_num at h)
  have hKδ : 4 < δ * (K : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt hK)
  refine ⟨δ / (2 * (K : ℝ) ^ 3), by positivity, K, ?_⟩
  intro U W X f hn hWU hnc hgraph hdensity
  have hsize : X.card ≤ W.card := by
    apply card_le_card_of_injOn (fun x => !₂[x, f x]) hgraph
    intro x _ y _ heq
    simpa using congrArg (fun p : ℝ² => p 0) heq
  have htrace (l : ℝ × ℝ) : (trace X f l).card ≤ 4 :=
    trace_card_le hWU hnc hgraph l
  have hbound : ((richPairs X f).card : ℝ) ≤ 16 * (richLines X f).card := by
    exact_mod_cast rich_pairs_card_le (fun l _ => htrace l)
  change ε * (W.card : ℝ) ^ 2 ≤ ((richPairs X f).card : ℝ) at hdensity
  have hlines : δ * (W.card : ℝ) ^ 2 ≤ ((richLines X f).card : ℝ) := calc
    _ = (ε * (W.card : ℝ) ^ 2) / 16 := by dsimp [δ]; ring
    _ ≤ (16 * ((richLines X f).card : ℝ)) / 16 :=
      div_le_div_of_nonneg_right (hdensity.trans hbound) (by norm_num)
    _ = _ := by ring
  obtain ⟨a, b, c, hab, hbc, hmany⟩ := orderedFourCuts W.card K hKpos hn X hsize
    (richLines X f) (trace X f)
    (fun l hl => ⟨trace_subset X f l, (htrace l).antisymm (trace_card_ge hl)⟩)
    (fun _ _ _ _ _ hx _ hy hne hx' hy' => trace_pair_unique hx hy hne hx' hy')
    δ hδ hKδ hlines
  refine ⟨a, b, c, hab, hbc, hmany.trans ?_⟩
  change _ ≤ ((crossingPairs X f a b c).card : ℝ)
  exact_mod_cast crossing_card_le X f (richLines X f) hab hbc
