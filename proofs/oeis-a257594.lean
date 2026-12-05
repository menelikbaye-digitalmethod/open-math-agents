import OMAStatements.S_oeis_a257594

/-!
The three axial widths in `x`, `y`, and `x + y` sum to at most the length of a closed chain.
The embedding hexagon of these widths, as in the triangular-grid isoperimetric problem,
contains every enclosed lattice point strictly inside its six supporting lines. Counting
those points reduces to subtracting two triangular corners from a rectangle. Six explicit
choices of widths and cuts attain the bound, and the same count is the number of partitions
into at most three parts by a recurrence of step six.
-/

open OMA.S_oeis_a257594

namespace OMA.A257594Proof

open Finset
open scoped BigOperators

noncomputable section

private lemma rotate_val (n : ℕ) (i : Fin n) :
    (finRotate n i).val = if i.val + 1 = n then 0 else i.val + 1 := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    rw [coe_finRotate]
    congr 1
    simp [Fin.ext_iff]

/-- Any displacement along a cycle costs at least twice its size in total variation. -/
private lemma cyclic_width (n : ℕ) (f : Fin n → ℤ) (i j : Fin n) :
    2 * (f j - f i) ≤ ∑ t : Fin n, |f (finRotate n t) - f t| := by
  let g (t : Fin n) := f (finRotate n t) - f t
  have hsum : ∑ t : Fin n, g t = 0 := by
    simp only [g, sum_sub_distrib, Equiv.sum_comp (finRotate n) f, sub_self]
  let F (t : ℕ) : ℤ := if h : t < n then f ⟨t, h⟩ else 0
  let W := ∑ t : Fin n, |g t|
  have arc (u v : Fin n) (huv : u.val ≤ v.val) (e : ℤ) (he : e = 1 ∨ e = -1) :
      2 * (e * (f v - f u)) ≤ W := by
    have H (t : ℕ) (ht : t ∈ Ico u.val v.val) : t < n := by
      have := (mem_Ico.mp ht).2
      omega
    let emb : ↥(Ico u.val v.val) → Fin n := fun t => ⟨t.1, H _ t.2⟩
    have hemb : Function.Injective emb := by
      intro x y h
      exact Subtype.ext (congrArg Fin.val h)
    let T := (Ico u.val v.val).attach.map ⟨emb, hemb⟩
    have hT : (∑ t ∈ T, g t) = f v - f u := by
      calc
        (∑ t ∈ T, g t) = ∑ t ∈ (Ico u.val v.val).attach, (F (t.val+1) - F t.val) := by
          rw [sum_map]
          apply sum_congr rfl
          intro t _
          have hs : t.val + 1 < n := by have := (mem_Ico.mp t.2).2; omega
          have ht := H t.val t.2
          simp only [emb, g, Function.Embedding.coeFn_mk, F, dif_pos ht, dif_pos hs]
          congr 2
          apply Fin.ext
          rw [rotate_val]
          change (if t.val + 1 = n then 0 else t.val + 1) = t.val + 1
          rw [if_neg (by omega)]
        _ = F v.val - F u.val := by
          rw [sum_attach _ (fun t : ℕ => F (t+1) - F t), sum_Ico_eq_sub _ huv,
            sum_range_sub, sum_range_sub]
          ring
        _ = f v - f u := by simp [F, u.isLt, v.isLt]
    calc
      2 * (e * (f v - f u)) = ∑ t ∈ T, 2 * (e * g t) := by
        rw [← hT, mul_sum, mul_sum]
      _ ≤ ∑ t ∈ T, (|g t| + e * g t) := by
        apply sum_le_sum
        intro t _
        rcases he with rfl | rfl
        · linarith [le_abs_self (g t)]
        · linarith [neg_le_abs (g t)]
      _ ≤ ∑ t : Fin n, (|g t| + e * g t) := by
        refine sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_
        intro t _ _
        rcases he with rfl | rfl
        · linarith [neg_le_abs (g t)]
        · linarith [le_abs_self (g t)]
      _ = W := by rw [sum_add_distrib, ← mul_sum, hsum, mul_zero, add_zero]
  rcases le_total i.val j.val with h | h
  · simpa [g, W] using arc i j h 1 (Or.inl rfl)
  · simpa [g, W, neg_sub] using arc j i h (-1) (Or.inr rfl)

private def latticeAxis (d : Fin 3) (p : ℤ × ℤ) : ℤ :=
  ![p.1, p.2, p.1 + p.2] d

private lemma touch_variation (p q : ℤ × ℤ) (h : Touch p q) :
    ∑ d : Fin 3, |latticeAxis d q - latticeAxis d p| = 2 := by
  simp only [Touch, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨px, py⟩ := p
  obtain ⟨qx, qy⟩ := q
  simp only [Prod.mk_sub_mk, Prod.mk.injEq] at h
  rw [Fin.sum_univ_three]
  change |qx - px| + |qy - py| + |qx + qy - (px + py)| = 2
  rcases h with h | h | h | h | h | h <;>
    obtain ⟨hx, hy⟩ := h <;> rw [hx, hy, show qx + qy - (px + py) =
      (qx - px) + (qy - py) by ring, hx, hy] <;> decide

private noncomputable def axisY : (ℝ × ℝ) →L[ℝ] ℝ :=
  (Real.sqrt 3 / 2)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ

private noncomputable def axisX : (ℝ × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ℝ - (1 / 2 : ℝ) • axisY

private noncomputable def planeAxis (d : Fin 3) : (ℝ × ℝ) →L[ℝ] ℝ :=
  ![axisX, axisY, axisX + axisY] d

private lemma axisY_center (p : ℤ × ℤ) : axisY (center p) = (p.2 : ℝ) := by
  have hr : Real.sqrt 3 / 2 ≠ 0 := by positivity
  change (Real.sqrt 3 / 2)⁻¹ * ((p.2 : ℝ) * (Real.sqrt 3 / 2)) = (p.2 : ℝ)
  field_simp [hr]

private lemma axisX_center (p : ℤ × ℤ) : axisX (center p) = (p.1 : ℝ) := by
  change (center p).1 - (1 / 2 : ℝ) * axisY (center p) = (p.1 : ℝ)
  rw [axisY_center]
  simp [center]
  ring

@[simp] private lemma planeAxis_center (d : Fin 3) (p : ℤ × ℤ) :
    planeAxis d (center p) = (latticeAxis d p : ℝ) := by
  fin_cases d <;> simp [planeAxis, latticeAxis, axisX_center, axisY_center]

/-- A point on or beyond a supporting line can escape along an outward ray. -/
private lemma bounded_component_lt {K : Set (ℝ × ℝ)} {x : ℝ × ℝ}
    (hx : x ∉ K) (hb : Bornology.IsBounded (connectedComponentIn Kᶜ x))
    (f : (ℝ × ℝ) →L[ℝ] ℝ) (v : ℝ × ℝ) (hv : 0 < f v) {M : ℝ}
    (hK : ∀ z ∈ K, f z ≤ M) : f x < M := by
  by_contra! h
  let R : Set (ℝ × ℝ) := (fun t : ℝ => x + t • v) '' Set.Ici 0
  have hR : IsPreconnected R :=
    (convex_Ici (0 : ℝ)).isPreconnected.image _ (by fun_prop)
  have hxR : x ∈ R := ⟨0, Set.mem_Ici.mpr le_rfl, by simp⟩
  have hRK : R ⊆ Kᶜ := by
    rintro z ⟨t, ht, rfl⟩
    change 0 ≤ t at ht
    intro hz
    by_cases h0 : t = 0
    · exact hx (by simpa [h0] using hz)
    · have hM := hK _ hz
      simp only [map_add, map_smul, smul_eq_mul] at hM
      linarith [mul_pos (lt_of_le_of_ne ht (Ne.symm h0)) hv]
  have hBR := hb.subset (hR.subset_connectedComponentIn hxR hRK)
  have hBF := f.lipschitz.isBounded_image hBR
  have hI : Set.Ici (f x) ⊆ f '' R := by
    intro y hy
    change f x ≤ y at hy
    let t := (y - f x) / f v
    refine ⟨x + t • v, ⟨t, div_nonneg (sub_nonneg.mpr hy) hv.le, rfl⟩, ?_⟩
    simp only [map_add, map_smul, smul_eq_mul, t]
    field_simp [hv.ne']
    ring
  exact not_bddAbove_Ici (f x) (hBF.subset hI).bddAbove

private lemma axis_bounds {n : ℕ} {c : Fin n → ℤ × ℤ} {p : ℤ × ℤ}
    (hp : IsEnclosed n c p) (d : Fin 3) {L U : ℤ}
    (hL : ∀ i, L ≤ latticeAxis d (c i)) (hU : ∀ i, latticeAxis d (c i) ≤ U) :
    L < latticeAxis d p ∧ latticeAxis d p < U := by
  let f := planeAxis d
  let w : ℤ × ℤ := if d = 1 then (0, 1) else (1, 0)
  have hw : f (center w) = 1 := by
    fin_cases d <;> norm_num [f, w, latticeAxis]
  have hseg (i : Fin n) {z : ℝ × ℝ}
      (hz : z ∈ segment ℝ (center (c i)) (center (c (finRotate n i)))) :
      (L : ℝ) ≤ f z ∧ f z ≤ (U : ℝ) := by
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    have hLi : (L : ℝ) ≤ f (center (c i)) := by simpa [f] using hL i
    have hUi : f (center (c i)) ≤ (U : ℝ) := by simpa [f] using hU i
    have hLj : (L : ℝ) ≤ f (center (c (finRotate n i))) := by simpa [f] using hL _
    have hUj : f (center (c (finRotate n i))) ≤ (U : ℝ) := by simpa [f] using hU _
    simp only [map_add, map_smul, smul_eq_mul]
    constructor
    · calc
        (L : ℝ) = a * L + b * L := by linear_combination -(L : ℝ) * hab
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hLi ha) (mul_le_mul_of_nonneg_left hLj hb)
    · calc
        _ ≤ a * U + b * U :=
          add_le_add (mul_le_mul_of_nonneg_left hUi ha) (mul_le_mul_of_nonneg_left hUj hb)
        _ = (U : ℝ) := by linear_combination (U : ℝ) * hab
  have hK (z : ℝ × ℝ) (hz : z ∈ curve n c) : (L : ℝ) ≤ f z ∧ f z ≤ U := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    exact hseg i hi
  have hu := bounded_component_lt hp.1 hp.2 f (center w) (by rw [hw]; norm_num)
    (fun z hz => (hK z hz).2)
  have hl := bounded_component_lt hp.1 hp.2 (-f) (-center w)
    (by simp [hw]) (M := -(L : ℝ)) (fun z hz => by simpa using (hK z hz).1)
  exact ⟨by simpa [f] using hl, by simpa [f] using hu⟩

private lemma no_enclosed_zero (c : Fin 0 → ℤ × ℤ) (p : ℤ × ℤ) :
    ¬ IsEnclosed 0 c p := by
  intro hp
  have h := axis_bounds hp 0 (L := 0) (U := 0) (by intro i; exact i.elim0)
    (by intro i; exact i.elim0)
  omega

private def rectangle (A B : ℤ) : Finset (ℤ × ℤ) := Ioo 0 A ×ˢ Ioo 0 B

private def triangle (k : ℤ) : Finset (ℤ × ℤ) :=
  (rectangle k k).filter (fun p => p.1 + p.2 ≤ k)

private def hexInterior (A B k l : ℤ) : Finset (ℤ × ℤ) :=
  (rectangle A B).filter (fun p => k < p.1 + p.2 ∧ p.1 + p.2 < A + B - l)

@[simp] private lemma rectangle_mem (p : ℤ × ℤ) (A B : ℤ) :
    p ∈ rectangle A B ↔ (0 < p.1 ∧ p.1 < A) ∧ (0 < p.2 ∧ p.2 < B) := by
  simp [rectangle]

@[simp] private lemma triangle_mem (p : ℤ × ℤ) (k : ℤ) :
    p ∈ triangle k ↔ 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 ≤ k := by
  simp only [triangle, mem_filter, rectangle_mem]
  omega

@[simp] private lemma hexInterior_mem (p : ℤ × ℤ) (A B k l : ℤ) :
    p ∈ hexInterior A B k l ↔ (0 < p.1 ∧ p.1 < A) ∧ (0 < p.2 ∧ p.2 < B) ∧
      k < p.1 + p.2 ∧ p.1 + p.2 < A + B - l := by
  simp [hexInterior, and_assoc]

private lemma triangle_card_aux (m : ℕ) :
    2 * ((triangle (m : ℤ)).card : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
  induction m with
  | zero =>
    have h : triangle 0 = ∅ := by
      ext p
      simp only [triangle_mem, notMem_empty, iff_false]
      omega
    simp [h]
  | succ m ih =>
    let D : Finset (ℤ × ℤ) := (Icc 1 (m : ℤ)).map
      ⟨fun x => (x, (m : ℤ) + 1 - x), fun _ _ h => congrArg Prod.fst h⟩
    have memD (p : ℤ × ℤ) : p ∈ D ↔ 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 = (m : ℤ) + 1 := by
      rcases p with ⟨x, y⟩
      simp only [D, mem_map, mem_Icc]
      constructor
      · rintro ⟨z, ⟨hz, hz'⟩, rfl, rfl⟩
        omega
      · intro hp
        refine ⟨x, ⟨by omega, by omega⟩, ?_⟩
        change (x, (m : ℤ) + 1 - x) = (x, y)
        exact Prod.ext rfl (by omega)
    have hsplit : triangle ((m : ℤ) + 1) = triangle (m : ℤ) ∪ D := by
      ext p
      simp only [triangle_mem, mem_union, memD]
      omega
    have hd : Disjoint (triangle (m : ℤ)) D := by
      rw [Finset.disjoint_left]
      intro p hp hq
      rw [triangle_mem] at hp
      rw [memD] at hq
      omega
    have hcard : (D.card : ℤ) = m := by
      simp only [D, card_map]
      rw [Int.card_Icc_of_le 1 (m : ℤ) (by omega)]
      omega
    push_cast
    rw [hsplit, card_union_of_disjoint hd]
    push_cast
    rw [hcard]
    nlinarith only [ih]

private lemma triangle_card {k : ℤ} (h : 0 ≤ k) :
    2 * ((triangle k).card : ℤ) = k * (k - 1) := by
  simpa [Int.toNat_of_nonneg h] using triangle_card_aux k.toNat

/-- Count a strict rectangle with two opposite triangular corners removed. -/
private lemma hex_card {A B k l : ℤ} (hA : 0 < A) (hB : 0 < B)
    (hk : 0 ≤ k ∧ k ≤ A ∧ k ≤ B) (hl : 0 ≤ l ∧ l ≤ A ∧ l ≤ B)
    (hgap : k + l < A + B) :
    2 * ((hexInterior A B k l).card : ℤ) =
      2 * (A - 1) * (B - 1) - k * (k - 1) - l * (l - 1) := by
  let r (p : ℤ × ℤ) : ℤ × ℤ := (A - p.1, B - p.2)
  have rinv (p : ℤ × ℤ) : r (r p) = p := by simp [r]
  let U := (triangle l).map ⟨r, Function.LeftInverse.injective rinv⟩
  have memU (p : ℤ × ℤ) : p ∈ U ↔ r p ∈ triangle l := by
    simp only [U, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨q, hq, rfl⟩
      simpa only [rinv] using hq
    · exact fun h => ⟨r p, h, rinv p⟩
  have hsub : triangle k ∪ U ⊆ rectangle A B := by
    intro p hp
    simp only [mem_union, triangle_mem, memU, rectangle_mem, r] at hp ⊢
    omega
  have hd : Disjoint (triangle k) U := by
    rw [Finset.disjoint_left]
    intro p hp hu
    simp only [triangle_mem, memU, r] at hp hu
    omega
  have hhe : hexInterior A B k l = rectangle A B \ (triangle k ∪ U) := by
    ext p
    simp only [hexInterior_mem, mem_sdiff, rectangle_mem, mem_union, memU, triangle_mem, r]
    omega
  have hr : ((rectangle A B).card : ℤ) = (A - 1) * (B - 1) := by
    simp only [rectangle, card_product, Nat.cast_mul, Int.card_Ioo_of_lt 0 A hA, Int.card_Ioo_of_lt 0 B hB, sub_zero]
  have hcount : (hexInterior A B k l).card + ((triangle k).card + (triangle l).card) =
      (rectangle A B).card := by
    rw [hhe, card_sdiff_of_subset hsub, card_union_of_disjoint hd]
    have hs := card_le_card hsub
    rw [card_union_of_disjoint hd] at hs
    simp only [U, card_map] at hs ⊢
    omega
  have hcount' := congrArg (fun x : ℕ => (x : ℤ)) hcount
  push_cast at hcount'
  linarith only [hcount', hr, triangle_card hk.1, triangle_card hl.1]

private def enclosureBound (n : ℕ) : ℕ := if n < 6 then 0 else ((n - 3)^2 + 3) / 12

private lemma hex_card_bound {A B k l : ℤ} {n : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hk : 0 ≤ k ∧ k ≤ A ∧ k ≤ B) (hl : 0 ≤ l ∧ l ≤ A ∧ l ≤ B)
    (hgap : 2 ≤ A + B - k - l) (hp : 2 * (A + B) - k - l ≤ (n : ℤ))
    (hp0 : 6 ≤ 2 * (A + B) - k - l) : (hexInterior A B k l).card ≤ enclosureBound n := by
  let P : ℤ := 2 * (A + B) - k - l
  have hn : 6 ≤ n := by omega
  have hcard := hex_card hA hB hk hl (by omega : k + l < A + B)
  have hidentity :
      (P - 3)^2 + 3 - 12 * ((hexInterior A B k l).card : ℤ) =
        (3 * (A + B) - 2 * P)^2 + 3 * (A - B)^2 + 3 * (k - l)^2 := by
    dsimp [P]
    linear_combination -6 * hcard
  have hp' : P ≤ (n : ℤ) := hp
  have hP : 6 ≤ P := hp0
  have hmono : (P - 3)^2 ≤ ((n : ℤ) - 3)^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ (n : ℤ) - P by omega)
      (show 0 ≤ (n : ℤ) + P - 6 by omega)]
  have hle : 12 * ((hexInterior A B k l).card : ℤ) ≤ ((n : ℤ) - 3)^2 + 3 := by
    nlinarith only [hidentity, hmono, sq_nonneg (3 * (A + B) - 2 * P), sq_nonneg (A - B),
      sq_nonneg (k - l)]
  have hcast : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
  rw [← hcast] at hle
  have hle' : 12 * (hexInterior A B k l).card ≤ (n - 3)^2 + 3 := by exact_mod_cast hle
  simp only [enclosureBound, if_neg (by omega : ¬ n < 6)]
  omega

private lemma chain_card_bound {n : ℕ} {c : Fin n → ℤ × ℤ} (hc : IsClosedChain n c) :
    Nat.card {p : ℤ × ℤ // IsEnclosed n c p} ≤ enclosureBound n := by
  classical
  by_cases hempty : IsEmpty {p : ℤ × ℤ // IsEnclosed n c p}
  · exact (Nat.card_eq_zero.mpr (Or.inl hempty)).symm ▸ Nat.zero_le _
  have ⟨p, hp⟩ := (not_isEmpty_iff.mp hempty).some
  have hn : 0 < n := by
    by_contra! h
    have hn0 : n = 0 := by omega
    subst n
    exact no_enclosed_zero _ p hp
  let i₀ : Fin n := ⟨0, hn⟩
  have hnonempty : (univ : Finset (Fin n)).Nonempty := ⟨i₀, mem_univ _⟩
  have hmin (d : Fin 3) : ∃ i : Fin n, ∀ j, latticeAxis d (c i) ≤ latticeAxis d (c j) := by
    obtain ⟨i, _, hi⟩ := exists_min_image univ (fun j => latticeAxis d (c j)) hnonempty
    exact ⟨i, fun j => hi j (mem_univ _)⟩
  have hmax (d : Fin 3) : ∃ i : Fin n, ∀ j, latticeAxis d (c j) ≤ latticeAxis d (c i) := by
    obtain ⟨i, _, hi⟩ := exists_max_image univ (fun j => latticeAxis d (c j)) hnonempty
    exact ⟨i, fun j => hi j (mem_univ _)⟩
  choose iMin hMin using hmin
  choose iMax hMax using hmax
  let L (d : Fin 3) := latticeAxis d (c (iMin d))
  let U (d : Fin 3) := latticeAxis d (c (iMax d))
  have hL (d : Fin 3) (i : Fin n) : L d ≤ latticeAxis d (c i) := hMin d i
  have hU (d : Fin 3) (i : Fin n) : latticeAxis d (c i) ≤ U d := hMax d i
  have hW : (∑ d : Fin 3, (U d - L d)) ≤ (n : ℤ) := by
    have hb (d : Fin 3) := cyclic_width n (fun i => latticeAxis d (c i)) (iMin d) (iMax d)
    have hb' : (∑ d : Fin 3, 2 * (U d - L d)) ≤
        ∑ d : Fin 3, ∑ i : Fin n, |latticeAxis d (c (finRotate n i)) - latticeAxis d (c i)| :=
      sum_le_sum fun d _ => hb d
    rw [← mul_sum, sum_comm] at hb'
    simp only [touch_variation _ _ (hc.2 _), sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hb'
    omega
  let A := U 0 - L 0
  let B := U 1 - L 1
  let k := L 2 - L 0 - L 1
  let l := U 0 + U 1 - U 2
  have hsum : 2 * (A+B) - k - l ≤ (n : ℤ) := by
    rw [Fin.sum_univ_three] at hW
    dsimp [A, B, k, l]
    omega
  have hstrip (z : ℤ × ℤ) (hz : IsEnclosed n c z) :
      z.1 - L 0 > 0 ∧ z.1 - L 0 < A ∧ z.2 - L 1 > 0 ∧ z.2 - L 1 < B ∧
      k < (z.1 - L 0) + (z.2 - L 1) ∧ (z.1 - L 0) + (z.2 - L 1) < A+B-l := by
    have h0 := axis_bounds hz 0 (hL 0) (hU 0)
    have h1 := axis_bounds hz 1 (hL 1) (hU 1)
    have h2 := axis_bounds hz 2 (hL 2) (hU 2)
    change L 0 < z.1 ∧ z.1 < U 0 at h0
    change L 1 < z.2 ∧ z.2 < U 1 at h1
    change L 2 < z.1 + z.2 ∧ z.1 + z.2 < U 2 at h2
    dsimp [A, B, k, l]
    omega
  have hloX (i : Fin n) : L 0 ≤ (c i).1 := hL 0 i
  have hloY (i : Fin n) : L 1 ≤ (c i).2 := hL 1 i
  have hloS (i : Fin n) : L 2 ≤ (c i).1 + (c i).2 := hL 2 i
  have hhiX (i : Fin n) : (c i).1 ≤ U 0 := hU 0 i
  have hhiY (i : Fin n) : (c i).2 ≤ U 1 := hU 1 i
  have hhiS (i : Fin n) : (c i).1 + (c i).2 ≤ U 2 := hU 2 i
  have hk : 0 ≤ k ∧ k ≤ A ∧ k ≤ B := by
    have h0 : L 2 = (c (iMin 2)).1 + (c (iMin 2)).2 := rfl
    have h1 : L 0 = (c (iMin 0)).1 := rfl
    have h2 : L 1 = (c (iMin 1)).2 := rfl
    dsimp [k, A, B]
    have := hloX (iMin 2)
    have := hloY (iMin 2)
    have := hloS (iMin 0)
    have := hloS (iMin 1)
    have := hhiX (iMin 1)
    have := hhiY (iMin 0)
    omega
  have hl : 0 ≤ l ∧ l ≤ A ∧ l ≤ B := by
    have h0 : U 2 = (c (iMax 2)).1 + (c (iMax 2)).2 := rfl
    have h1 : U 0 = (c (iMax 0)).1 := rfl
    have h2 : U 1 = (c (iMax 1)).2 := rfl
    dsimp [l, A, B]
    have := hhiX (iMax 2)
    have := hhiY (iMax 2)
    have := hhiS (iMax 0)
    have := hhiS (iMax 1)
    have := hloX (iMax 1)
    have := hloY (iMax 0)
    omega
  have hspec := hstrip p hp
  have hgap : 2 ≤ A+B-k-l := by omega
  have hp0 : 6 ≤ 2 * (A+B) - k - l := by omega
  let emb : {z : ℤ × ℤ // IsEnclosed n c z} → ↥(hexInterior A B k l) := fun z =>
    ⟨(z.1.1 - L 0, z.1.2 - L 1), by
      rw [hexInterior_mem]
      have := hstrip z.1 z.2
      dsimp
      tauto⟩
  have hinj : Function.Injective emb := by
    intro x y he
    apply Subtype.ext
    have hxy := congrArg Subtype.val he
    change (x.1.1 - L 0, x.1.2 - L 1) = (y.1.1 - L 0, y.1.2 - L 1) at hxy
    rw [Prod.mk.injEq] at hxy
    apply Prod.ext <;> omega
  have hle := Nat.card_le_card_of_injective emb hinj
  rw [Nat.card_eq_fintype_card (α := ↥(hexInterior A B k l)), Fintype.card_coe] at hle
  exact hle.trans (hex_card_bound (by omega) (by omega) hk hl hgap hsum hp0)

private lemma a_le_enclosureBound (n : ℕ) : a n ≤ enclosureBound n := by
  apply csSup_le'
  rintro m ⟨c, hc, rfl⟩
  exact chain_card_bound hc

private def Weighted (m : ℕ) := {p : ℕ × ℕ × ℕ // p.1 + 2 * p.2.1 + 3 * p.2.2 = m}

private instance (m : ℕ) : Finite (Weighted m) := by
  let f (p : Weighted m) : Fin (m+1) × Fin (m+1) × Fin (m+1) :=
    (⟨p.1.1, by have := p.2; omega⟩, ⟨p.1.2.1, by have := p.2; omega⟩,
      ⟨p.1.2.2, by have := p.2; omega⟩)
  apply Finite.of_injective f
  intro x y h
  apply Subtype.ext
  have h1 := congrArg (fun q => q.1.val) h
  have h2 := congrArg (fun q => q.2.1.val) h
  have h3 := congrArg (fun q => q.2.2.val) h
  exact Prod.ext h1 (Prod.ext h2 h3)

private def entries {m : ℕ} (p : Weighted m) : List ℕ :=
  [p.1.2.2, p.1.2.1 + p.1.2.2, p.1.1 + p.1.2.1 + p.1.2.2]

private def weightedPart {m : ℕ} (p : Weighted m) : {π : Nat.Partition m // π.parts.card ≤ 3} := by
  let s : Multiset ℕ := entries p
  have hs : s.sum = m := by
    have hp := p.2
    simp [s, entries]
    omega
  refine ⟨Nat.Partition.ofSums m s hs, ?_⟩
  exact (Multiset.card_le_card (Multiset.filter_le (· ≠ 0) s)).trans (by simp [s, entries])

private lemma multiset_of_filter_and_card {s t : Multiset ℕ} (hc : s.card = t.card)
    (hf : s.filter (· ≠ 0) = t.filter (· ≠ 0)) : s = t := by
  let s₀ := s.filter (fun x => ¬ x ≠ 0)
  let t₀ := t.filter (fun x => ¬ x ≠ 0)
  have hs : s.filter (· ≠ 0) + s₀ = s := Multiset.filter_add_not _ _
  have ht : t.filter (· ≠ 0) + t₀ = t := Multiset.filter_add_not _ _
  have hsc := congrArg Multiset.card hs
  have htc := congrArg Multiset.card ht
  rw [Multiset.card_add, hf] at hsc
  rw [Multiset.card_add] at htc
  have h0 : s₀.card = t₀.card := by omega
  have he (z : Multiset ℕ) : (z.filter (fun x => ¬ x ≠ 0)) =
      Multiset.replicate (z.filter (fun x => ¬ x ≠ 0)).card 0 := by
    apply Multiset.eq_replicate_card.mpr
    intro j hj
    exact not_ne_iff.mp (Multiset.mem_filter.mp hj).2
  rw [← hs, ← ht, hf]
  change _ + s.filter (fun x => ¬ x ≠ 0) = _ + t.filter (fun x => ¬ x ≠ 0)
  rw [he s, he t, show (s.filter (fun x => ¬ x ≠ 0)).card = _ from h0]

private lemma weightedPart_bijective (m : ℕ) : Function.Bijective (@weightedPart m) := by
  constructor
  · intro p q hpq
    have hf := congrArg (fun x : {π : Nat.Partition m // π.parts.card ≤ 3} => x.1.parts) hpq
    change (↑(entries p) : Multiset ℕ).filter (· ≠ 0) =
      (↑(entries q) : Multiset ℕ).filter (· ≠ 0) at hf
    have hperm := Multiset.coe_eq_coe.mp (multiset_of_filter_and_card (by simp [entries]) hf)
    have hsorted (x : Weighted m) : (entries x).Pairwise (· ≤ ·) := by
      simp [entries, List.pairwise_cons]
    have he := List.Perm.eq_of_pairwise' (hsorted p) (hsorted q) hperm
    simp only [entries, List.cons.injEq, and_true] at he
    apply Subtype.ext
    exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
  · intro π
    let s := π.1.parts + Multiset.replicate (3 - π.1.parts.card) 0
    have hcard : s.card = 3 := by
      simpa [s] using (Nat.add_sub_of_le π.2)
    have hsum : s.sum = m := by simp [s, π.1.parts_sum]
    have hf : s.filter (· ≠ 0) = π.1.parts := by
      have h₁ : π.1.parts.filter (· ≠ 0) = π.1.parts :=
        Multiset.filter_eq_self.mpr fun _ h => (π.1.parts_pos h).ne'
      have h₂ : (Multiset.replicate (3 - π.1.parts.card) 0).filter (· ≠ 0) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro a ha
        exact not_not_intro (Multiset.eq_of_mem_replicate ha)
      dsimp only [s]
      rw [Multiset.filter_add, h₁, h₂, add_zero]
    have hlen : (s.sort (· ≤ ·)).length = 3 := by simpa using hcard
    obtain ⟨x, y, z, hs⟩ := List.length_eq_three.mp hlen
    have horder := Multiset.pairwise_sort s (· ≤ ·)
    rw [hs] at horder
    simp [List.pairwise_cons] at horder
    have hcoe := Multiset.sort_eq s (· ≤ ·)
    rw [hs] at hcoe
    have hs' := congrArg Multiset.sum hcoe
    simp [hsum] at hs'
    let p : Weighted m := ⟨(z-y, y-x, x), by change z-y + 2*(y-x) + 3*x = m; omega⟩
    refine ⟨p, Subtype.ext (Nat.Partition.ext ?_)⟩
    change (↑(entries p) : Multiset ℕ).filter (· ≠ 0) = π.1.parts
    rw [← hf, ← hcoe]
    congr 2
    simp only [entries, p, List.cons.injEq, and_true, true_and]
    omega

private lemma partition_card (m : ℕ) : A001399 m = Nat.card (Weighted m) := by
  let e : ↥(univ.filter (fun π : Nat.Partition m => π.parts.card ≤ 3)) ≃
      {π : Nat.Partition m // π.parts.card ≤ 3} :=
    Equiv.subtypeEquivRight (by simp)
  calc
    A001399 m = Nat.card ↥(univ.filter (fun π : Nat.Partition m => π.parts.card ≤ 3)) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, A001399]
    _ = Nat.card _ := Nat.card_congr (e.trans (Equiv.ofBijective _ (weightedPart_bijective m)).symm)

/-- Increase the smallest padded part by two, then count the two leftover slices. -/
private lemma weighted_step (m : ℕ) :
    Nat.card (Weighted (m+6)) = Nat.card (Weighted m) + (m+6) := by
  let f : Weighted m ⊕ (Fin ((m+6)/2+1) ⊕ Fin ((m+3)/2+1)) → Weighted (m+6)
    | .inl p => ⟨(p.1.1, p.1.2.1, p.1.2.2 + 2), by
        have := p.2
        change p.1.1 + 2 * p.1.2.1 + 3 * (p.1.2.2 + 2) = m + 6
        omega⟩
    | .inr (.inl j) => ⟨(m+6-2*j.val, j.val, 0), by
        have := j.isLt
        change m + 6 - 2 * j.val + 2 * j.val + 3 * 0 = m + 6
        omega⟩
    | .inr (.inr j) => ⟨(m+3-2*j.val, j.val, 1), by
        have := j.isLt
        change m + 3 - 2 * j.val + 2 * j.val + 3 * 1 = m + 6
        omega⟩
  let g (p : Weighted (m+6)) : Weighted m ⊕ (Fin ((m+6)/2+1) ⊕ Fin ((m+3)/2+1)) :=
    if h0 : p.1.2.2 = 0 then .inr (.inl ⟨p.1.2.1, by have := p.2; omega⟩)
    else if h1 : p.1.2.2 = 1 then .inr (.inr ⟨p.1.2.1, by have := p.2; omega⟩)
    else .inl ⟨(p.1.1, p.1.2.1, p.1.2.2 - 2), by
      have := p.2
      change p.1.1 + 2 * p.1.2.1 + 3 * (p.1.2.2 - 2) = m
      omega⟩
  let e : Weighted m ⊕ (Fin ((m+6)/2+1) ⊕ Fin ((m+3)/2+1)) ≃ Weighted (m+6) :=
    { toFun := f, invFun := g, left_inv := by
        rintro (p | j | j)
        · simp [f, g]
          rfl
        · simp [f, g]
        · simp [f, g]
      right_inv := by
        intro p
        have hp := p.2
        dsimp [g]
        split_ifs with h0 h1 <;> apply Subtype.ext <;> dsimp [f]
        all_goals
          apply Prod.ext
          · dsimp <;> omega
          · apply Prod.ext
            · rfl
            · dsimp; omega }
  rw [← Nat.card_congr e, Nat.card_sum, Nat.card_sum, Nat.card_fin, Nat.card_fin]
  omega

private def weightedFinset (m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((range (m+1)) ×ˢ ((range (m+1)) ×ˢ (range (m+1)))).filter
    (fun p => p.1 + 2 * p.2.1 + 3 * p.2.2 = m)

private lemma weightedFinset_card (m : ℕ) : Nat.card (Weighted m) = (weightedFinset m).card := by
  let e : ↥(weightedFinset m) ≃ Weighted m := Equiv.subtypeEquivRight (by
    intro p
    simp only [weightedFinset, mem_filter, mem_product, mem_range]
    omega)
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma partition_formula (m : ℕ) : A001399 m = ((m + 3)^2 + 3) / 12 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m < 6
    · rw [partition_card, weightedFinset_card]
      interval_cases m <;> decide
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 6 := ⟨m - 6, by omega⟩
      have step : A001399 (k+6) = A001399 k + (k+6) := by
        simp only [partition_card, weighted_step]
      rw [step, ih k (by omega)]
      have eq : (k + 6 + 3)^2 + 3 = ((k + 3)^2 + 3) + (k + 6) * 12 := by ring
      rw [eq, Nat.add_mul_div_right _ _ (by decide : 0 < 12)]

private lemma enclosureBound_formula (n : ℕ) : enclosureBound n = if n < 6 then 0 else A001399 (n-6) := by
  unfold enclosureBound
  split_ifs with h
  · rfl
  · rw [partition_formula, show n - 6 + 3 = n - 3 by omega]

/-- The box `[0,A] × [0,B]` with two corners cut off by diagonal lines. -/
private structure Hexagon where
  A : ℤ
  B : ℤ
  k : ℤ
  l : ℤ
  hA : 0 < A
  hB : 0 < B
  hk : 0 ≤ k ∧ k < A ∧ k < B
  hl : 0 ≤ l ∧ l < A ∧ l < B

namespace Hexagon

variable (H : Hexagon)

private def perimeter : ℤ := 2 * (H.A + H.B) - H.k - H.l

private def start (s : Fin 6) : ℤ :=
  ![0, H.A-H.k, H.A-H.k+H.B-H.l, H.A-H.k+H.B,
    2*H.A+H.B-H.k-H.l, H.perimeter-H.k] s

private def length (s : Fin 6) : ℤ :=
  ![H.A-H.k, H.B-H.l, H.l, H.A-H.l, H.B-H.k, H.k] s

private def origin (s : Fin 6) : ℤ × ℤ :=
  ![(H.k, 0), (H.A, 0), (H.A, H.B-H.l), (H.A-H.l, H.B), (0, H.B), (0, H.k)] s

private def direction (s : Fin 6) : ℤ × ℤ :=
  ![(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)] s

private def walkAt (t : ℤ) : ℤ × ℤ :=
  if t < H.start 1 then (H.k+t, 0)
  else if t < H.start 2 then (H.A, t-H.start 1)
  else if t < H.start 3 then (H.A-(t-H.start 2), H.B-H.l+(t-H.start 2))
  else if t < H.start 4 then (H.A-H.l-(t-H.start 3), H.B)
  else if t < H.start 5 then (0, H.B-(t-H.start 4))
  else (t-H.start 5, H.k-(t-H.start 5))

private lemma perimeter_pos : 0 < H.perimeter := by
  have := H.hk
  have := H.hl
  unfold perimeter
  omega

private lemma side_bounds (s : Fin 6) :
    0 ≤ H.start s ∧ 0 ≤ H.length s ∧ H.start s + H.length s ≤ H.perimeter := by
  have := H.hk
  have := H.hl
  fin_cases s <;> dsimp [start, length, perimeter] <;> omega

private lemma side_cover (t : ℤ) (ht : 0 ≤ t) (ht' : t < H.perimeter) :
    ∃ s : Fin 6, H.start s ≤ t ∧ t < H.start s + H.length s := by
  have h₀ : H.start 0 ≤ t := ht
  by_contra! h
  have h0 := h 0 h₀
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  dsimp [start, length, perimeter] at h0 h1 h2 h3 h4 h5 ht'
  omega

private lemma walkAt_side (s : Fin 6) (j : ℤ) (hj : 0 ≤ j) (hj' : j ≤ H.length s) :
    H.walkAt (H.start s + j) = H.origin s + j • direction s := by
  have := H.hk
  have := H.hl
  unfold walkAt
  split_ifs <;> fin_cases s <;>
    dsimp [start, length, perimeter, origin, direction] at * <;>
    apply Prod.ext <;> (try dsimp) <;> omega

private lemma walkAt_period : H.walkAt H.perimeter = H.walkAt 0 := by
  have h₀ := H.walkAt_side 0 0 le_rfl (H.side_bounds 0).2.1
  have h₁ := H.walkAt_side 5 H.k H.hk.1 (by rfl)
  dsimp [start, origin, direction, length] at h₀ h₁
  rw [show H.perimeter - H.k + H.k = H.perimeter by omega] at h₁
  rw [h₀, h₁]
  apply Prod.ext <;> dsimp <;> omega

private lemma walkAt_inj {t u : ℤ} (ht : 0 ≤ t) (ht' : t < H.perimeter)
    (hu : 0 ≤ u) (hu' : u < H.perimeter) (he : H.walkAt t = H.walkAt u) : t = u := by
  have := H.hk
  have := H.hl
  obtain ⟨s, hs, hs'⟩ := H.side_cover t ht ht'
  obtain ⟨v, hv, hv'⟩ := H.side_cover u hu hu'
  have et := H.walkAt_side s (t-H.start s) (by omega) (by omega)
  have eu := H.walkAt_side v (u-H.start v) (by omega) (by omega)
  rw [show H.start s + (t-H.start s) = t by omega] at et
  rw [show H.start v + (u-H.start v) = u by omega] at eu
  rw [et, eu] at he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  clear he et eu
  fin_cases s <;> fin_cases v <;>
    dsimp [start, length, perimeter, origin, direction] at hx hy hs hs' hv hv' <;> omega

private def walk (n : ℕ) (i : Fin n) : ℤ × ℤ := H.walkAt i.val

private lemma walk_next {n : ℕ} (hn : (n : ℤ) = H.perimeter) (i : Fin n) :
    H.walk n (finRotate n i) = H.walkAt ((i.val : ℤ) + 1) := by
  unfold walk
  rw [rotate_val]
  split_ifs with h
  · have h' : (i.val : ℤ) + 1 = H.perimeter := by omega
    rw [h']
    exact H.walkAt_period.symm
  · push_cast
    rfl

private lemma touch_dir (p q : ℤ × ℤ) (s : Fin 6) (h : q - p = direction s) : Touch p q := by
  rw [Touch, h]
  fin_cases s <;> simp [direction]

private lemma walk_chain {n : ℕ} (hn : (n : ℤ) = H.perimeter) :
    IsClosedChain n (H.walk n) := by
  constructor
  · intro i j h
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    have he := H.walkAt_inj (t := (i.val : ℤ)) (u := (j.val : ℤ))
      (by omega) (by omega) (by omega) (by omega) h
    exact_mod_cast he
  · intro i
    rw [H.walk_next hn]
    have hi := i.isLt
    obtain ⟨s, hs, hs'⟩ := H.side_cover i.val (by omega) (by omega)
    let j : ℤ := (i.val : ℤ) - H.start s
    have he : (i.val : ℤ) = H.start s + j := by dsimp [j]; omega
    have he' : (i.val : ℤ) + 1 = H.start s + (j + 1) := by omega
    unfold walk
    rw [he', he, H.walkAt_side s j (by dsimp [j]; omega) (by dsimp [j]; omega),
      H.walkAt_side s (j+1) (by dsimp [j]; omega) (by dsimp [j]; omega)]
    apply touch_dir _ _ s
    rw [add_smul, one_smul]
    abel

end Hexagon

private lemma axisY_mul (z : ℝ × ℝ) :
    axisY z * (Real.sqrt 3 / 2) = z.2 := by
  have hr : Real.sqrt 3 / 2 ≠ 0 := by positivity
  change ((Real.sqrt 3 / 2)⁻¹ * z.2) * (Real.sqrt 3 / 2) = z.2
  field_simp [hr]

private lemma axisX_add (z : ℝ × ℝ) : axisX z + axisY z / 2 = z.1 := by
  change (z.1 - (1 / 2 : ℝ) * axisY z) + axisY z / 2 = z.1
  ring

private def flat : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := axisX.prod axisY

private lemma flat_inj : Function.Injective flat := by
  intro z w h
  have hx : axisX z = axisX w := congrArg Prod.fst h
  have hy : axisY z = axisY w := congrArg Prod.snd h
  apply Prod.ext
  · rw [← axisX_add z, ← axisX_add w, hx, hy]
  · rw [← axisY_mul z, ← axisY_mul w, hy]

@[simp] private lemma flat_center (p : ℤ × ℤ) : flat (center p) = ((p.1 : ℝ), (p.2 : ℝ)) :=
  Prod.ext (axisX_center p) (axisY_center p)

namespace Hexagon

variable (H : Hexagon)

private def weak (xy : ℝ × ℝ) : Prop :=
  0 ≤ xy.1 ∧ xy.1 ≤ H.A ∧ 0 ≤ xy.2 ∧ xy.2 ≤ H.B ∧
    (H.k : ℝ) ≤ xy.1 + xy.2 ∧ xy.1 + xy.2 ≤ (H.A : ℝ) + H.B - H.l

private def strict (xy : ℝ × ℝ) : Prop :=
  0 < xy.1 ∧ xy.1 < H.A ∧ 0 < xy.2 ∧ xy.2 < H.B ∧
    (H.k : ℝ) < xy.1 + xy.2 ∧ xy.1 + xy.2 < (H.A : ℝ) + H.B - H.l

private def flatSide (s : Fin 6) (t : ℝ) : ℝ × ℝ :=
  ((H.origin s).1 + t * (direction s).1, (H.origin s).2 + t * (direction s).2)

private lemma flatSide_boundary (s : Fin 6) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ H.length s) :
    H.weak (H.flatSide s t) ∧ ¬ H.strict (H.flatSide s t) := by
  obtain ⟨hk0, hkA, hkB⟩ := H.hk
  obtain ⟨hl0, hlA, hlB⟩ := H.hl
  have hk0' : (0 : ℝ) ≤ H.k := by exact_mod_cast hk0
  have hkA' : (H.k : ℝ) < H.A := by exact_mod_cast hkA
  have hkB' : (H.k : ℝ) < H.B := by exact_mod_cast hkB
  have hl0' : (0 : ℝ) ≤ H.l := by exact_mod_cast hl0
  have hlA' : (H.l : ℝ) < H.A := by exact_mod_cast hlA
  have hlB' : (H.l : ℝ) < H.B := by exact_mod_cast hlB
  fin_cases s <;> dsimp [flatSide, origin, direction, length, weak, strict] at ht' ⊢ <;>
    push_cast at ht' ⊢ <;> constructor
  all_goals first | (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith) |
    (rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩; linarith)

private lemma boundary_flatSide {xy : ℝ × ℝ} (hw : H.weak xy) (hs : ¬ H.strict xy) :
    ∃ (s : Fin 6) (t : ℝ), 0 ≤ t ∧ t ≤ H.length s ∧ xy = H.flatSide s t := by
  rcases hw with ⟨hx0, hxA, hy0, hyB, hsum₀, hsum₁⟩
  have he : xy.2 = 0 ∨ xy.1 = H.A ∨ xy.1 + xy.2 = (H.A : ℝ) + H.B - H.l ∨
      xy.2 = H.B ∨ xy.1 = 0 ∨ xy.1 + xy.2 = H.k := by
    by_contra! h
    apply hs
    exact ⟨lt_of_le_of_ne hx0 h.2.2.2.2.1.symm, lt_of_le_of_ne hxA h.2.1,
      lt_of_le_of_ne hy0 h.1.symm, lt_of_le_of_ne hyB h.2.2.2.1,
      lt_of_le_of_ne hsum₀ h.2.2.2.2.2.symm, lt_of_le_of_ne hsum₁ h.2.2.1⟩
  rcases he with h | h | h | h | h | h
  · refine ⟨0, xy.1 - H.k, by linarith, ?_, ?_⟩
    · dsimp [length]; push_cast; linarith
    · apply Prod.ext <;> (dsimp [flatSide, origin, direction]; push_cast; linarith)
  · refine ⟨1, xy.2, hy0, ?_, ?_⟩
    · dsimp [length]; push_cast; linarith
    · apply Prod.ext <;> (dsimp [flatSide, origin, direction]; push_cast; linarith)
  · refine ⟨2, H.A - xy.1, by linarith, ?_, ?_⟩
    · dsimp [length]; linarith
    · apply Prod.ext <;> (dsimp [flatSide, origin, direction]; push_cast; linarith)
  · refine ⟨3, H.A - H.l - xy.1, by linarith, ?_, ?_⟩
    · dsimp [length]; push_cast; linarith
    · apply Prod.ext <;> (dsimp [flatSide, origin, direction]; push_cast; linarith)
  · refine ⟨4, H.B - xy.2, by linarith, ?_, ?_⟩
    · dsimp [length]; push_cast; linarith
    · apply Prod.ext <;> (dsimp [flatSide, origin, direction]; push_cast; linarith)
  · refine ⟨5, xy.1, hx0, ?_, ?_⟩
    · dsimp [length]; linarith
    · apply Prod.ext <;> (dsimp [flatSide, origin, direction]; push_cast; linarith)

private lemma center_walkAt_side (s : Fin 6) (j : ℤ) (hj : 0 ≤ j) (hj' : j ≤ H.length s) :
    flat (center (H.walkAt (H.start s + j))) = H.flatSide s j := by
  rw [H.walkAt_side s j hj hj', flat_center]
  apply Prod.ext
  · change (((H.origin s).1 + j * (direction s).1 : ℤ) : ℝ) = _
    push_cast
    rfl
  · change (((H.origin s).2 + j * (direction s).2 : ℤ) : ℝ) = _
    push_cast
    rfl

private lemma flatSide_interp (s : Fin 6) (u v t : ℝ) :
    (1 - t) • H.flatSide s u + t • H.flatSide s v = H.flatSide s ((1 - t) * u + t * v) := by
  apply Prod.ext
  · change (1-t) * (H.flatSide s u).1 + t * (H.flatSide s v).1 = _
    dsimp [flatSide]
    ring
  · change (1-t) * (H.flatSide s u).2 + t * (H.flatSide s v).2 = _
    dsimp [flatSide]
    ring

private lemma center_walkAt_mem_curve {n : ℕ} (hn : (n : ℤ) = H.perimeter)
    (j : ℤ) (hj : 0 ≤ j) (hj' : j ≤ H.perimeter) : center (H.walkAt j) ∈ curve n (H.walk n) := by
  have h (u : ℤ) (hu : 0 ≤ u) (hu' : u < H.perimeter) :
      center (H.walkAt u) ∈ curve n (H.walk n) := by
    let i : Fin n := ⟨u.toNat, by omega⟩
    have he : (i.val : ℤ) = u := by dsimp [i]; omega
    have hmem : center (H.walk n i) ∈ curve n (H.walk n) :=
      Set.mem_iUnion.mpr ⟨i, left_mem_segment ℝ _ _⟩
    simpa only [walk, he] using hmem
  by_cases hh : j = H.perimeter
  · rw [hh, H.walkAt_period]
    exact h 0 (by omega) H.perimeter_pos
  · exact h j hj (by omega)

private lemma flatSide_mem_curve {n : ℕ} (hn : (n : ℤ) = H.perimeter) (s : Fin 6)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ H.length s) {z : ℝ × ℝ} (hz : flat z = H.flatSide s t) :
    z ∈ curve n (H.walk n) := by
  obtain ⟨hs0, hs1, hs2⟩ := H.side_bounds s
  rcases lt_or_eq_of_le ht' with hlt | he
  · let j : ℤ := ⌊t⌋
    have hj0 : 0 ≤ j := Int.le_floor.mpr (by simpa using ht)
    have hjlt : j < H.length s := by
      exact_mod_cast (Int.floor_le t).trans_lt hlt
    have hjle : j + 1 ≤ H.length s := by omega
    let i : Fin n := ⟨(H.start s + j).toNat, by omega⟩
    have hi : (i.val : ℤ) = H.start s + j := by dsimp [i]; omega
    let r : ℝ := t - j
    have hr : r ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le t), by change t - (⌊t⌋ : ℝ) ≤ 1; linarith [Int.lt_floor_add_one t]⟩
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    rw [segment_eq_image]
    refine ⟨r, hr, flat_inj ?_⟩
    rw [map_add, map_smul, map_smul, H.walk_next hn, walk, hi, add_assoc,
      H.center_walkAt_side s j hj0 (by omega), H.center_walkAt_side s (j+1) (by omega) hjle,
      H.flatSide_interp, hz]
    congr 1
    push_cast
    dsimp [r]
    ring
  · have h := H.center_walkAt_side s (H.length s) hs1 le_rfl
    rw [he, ← h] at hz
    rw [flat_inj hz]
    exact H.center_walkAt_mem_curve hn _ (by omega) hs2

/-- Subdividing each side at lattice points sweeps out the full polygon boundary. -/
private lemma curve_boundary {n : ℕ} (hn : (n : ℤ) = H.perimeter) (z : ℝ × ℝ) :
    z ∈ curve n (H.walk n) ↔ H.weak (flat z) ∧ ¬ H.strict (flat z) := by
  constructor
  · intro hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    rw [segment_eq_image] at hi
    obtain ⟨r, hr, rfl⟩ := hi
    have hi' := i.isLt
    obtain ⟨s, hs₀, hs₁⟩ := H.side_cover i.val (by omega) (by omega)
    let j : ℤ := (i.val : ℤ) - H.start s
    have he : (i.val : ℤ) = H.start s + j := by dsimp [j]; omega
    have he' : (i.val : ℤ) + 1 = H.start s + (j + 1) := by omega
    have hj₀ : 0 ≤ j := by dsimp [j]; omega
    have hj₁ : j + 1 ≤ H.length s := by dsimp [j]; omega
    rw [map_add, map_smul, map_smul, H.walk_next hn, walk, he', he,
      H.center_walkAt_side s j hj₀ (by omega), H.center_walkAt_side s (j+1) (by omega) hj₁,
      H.flatSide_interp]
    have hr₀ := hr.1
    have hr₁ := hr.2
    have ht₀ : (0 : ℝ) ≤ j := by exact_mod_cast hj₀
    have ht₁ : (j : ℝ) + 1 ≤ H.length s := by exact_mod_cast hj₁
    apply H.flatSide_boundary s
    · push_cast
      linarith
    · push_cast
      linarith
  · rintro ⟨hw, hs⟩
    obtain ⟨s, t, ht, ht', h⟩ := H.boundary_flatSide hw hs
    exact H.flatSide_mem_curve hn s ht ht' h

end Hexagon

namespace Hexagon

variable (H : Hexagon)

private lemma strict_enclosed {n : ℕ} (hn : (n : ℤ) = H.perimeter) (p : ℤ × ℤ)
    (hp : H.strict (flat (center p))) : IsEnclosed n (H.walk n) p := by
  let U : Set (ℝ × ℝ) := {z | H.strict (flat z)}
  let V : Set (ℝ × ℝ) := {z | H.weak (flat z)}
  have hX : Continuous (fun z => axisX z) := axisX.continuous
  have hY : Continuous (fun z => axisY z) := axisY.continuous
  have hS : Continuous (fun z => axisX z + axisY z) := hX.add hY
  have hU : IsOpen U :=
    (isOpen_lt continuous_const hX).inter ((isOpen_lt hX continuous_const).inter
      ((isOpen_lt continuous_const hY).inter ((isOpen_lt hY continuous_const).inter
        ((isOpen_lt continuous_const hS).inter (isOpen_lt hS continuous_const)))))
  have hV : IsClosed V :=
    (isClosed_le continuous_const hX).inter ((isClosed_le hX continuous_const).inter
      ((isClosed_le continuous_const hY).inter ((isClosed_le hY continuous_const).inter
        ((isClosed_le continuous_const hS).inter (isClosed_le hS continuous_const)))))
  have hUV : U ⊆ V := by
    rintro z ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
    exact ⟨h₁.le, h₂.le, h₃.le, h₄.le, h₅.le, h₆.le⟩
  have hB : Bornology.IsBounded V := by
    have hs : V ⊆ Set.Icc (0 : ℝ) ((H.A : ℝ) + H.B / 2) ×ˢ
        Set.Icc (0 : ℝ) ((H.B : ℝ) * (Real.sqrt 3 / 2)) := by
      rintro z ⟨hx0, hx1, hy0, hy1, _, _⟩
      change 0 ≤ axisX z at hx0
      change axisX z ≤ (H.A : ℝ) at hx1
      change 0 ≤ axisY z at hy0
      change axisY z ≤ (H.B : ℝ) at hy1
      rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc, ← axisX_add z, ← axisY_mul z]
      have hr : 0 ≤ Real.sqrt 3 / 2 := by positivity
      exact ⟨⟨by linarith, by linarith⟩,
        ⟨mul_nonneg hy0 hr, mul_le_mul_of_nonneg_right hy1 hr⟩⟩
    exact ((Metric.isBounded_Icc _ _).prod (Metric.isBounded_Icc _ _)).subset hs
  have hoff : center p ∉ curve n (H.walk n) := fun h => ((H.curve_boundary hn _).mp h).2 hp
  refine ⟨hoff, hB.subset (Set.Subset.trans ?_ hUV)⟩
  apply IsPreconnected.subset_left_of_subset_union hU hV.isOpen_compl
  · exact Set.disjoint_left.mpr fun _ hz hzc => hzc (hUV hz)
  · intro z hz
    have hzc := connectedComponentIn_subset _ _ hz
    by_cases hzU : z ∈ U
    · exact Or.inl hzU
    · exact Or.inr fun hzV => hzc ((H.curve_boundary hn z).mpr ⟨hzV, hzU⟩)
  · exact ⟨center p, mem_connectedComponentIn hoff, hp⟩
  · exact isPreconnected_connectedComponentIn

private lemma walk_card {n : ℕ} (hn : (n : ℤ) = H.perimeter) :
    Nat.card {p : ℤ × ℤ // IsEnclosed n (H.walk n) p} = (hexInterior H.A H.B H.k H.l).card := by
  have hverts (i : Fin n) : H.weak (flat (center (H.walk n i))) :=
    ((H.curve_boundary hn _).mp (Set.mem_iUnion.mpr ⟨i, left_mem_segment ℝ _ _⟩)).1
  have hv (i : Fin n) :
      0 ≤ (H.walk n i).1 ∧ (H.walk n i).1 ≤ H.A ∧ 0 ≤ (H.walk n i).2 ∧
      (H.walk n i).2 ≤ H.B ∧ H.k ≤ (H.walk n i).1 + (H.walk n i).2 ∧
      (H.walk n i).1 + (H.walk n i).2 ≤ H.A + H.B - H.l := by
    have h := hverts i
    rw [flat_center] at h
    dsimp only [weak, Prod.fst, Prod.snd] at h
    exact_mod_cast h
  have hiff (p : ℤ × ℤ) : IsEnclosed n (H.walk n) p ↔ p ∈ hexInterior H.A H.B H.k H.l := by
    constructor
    · intro hp
      have hx := axis_bounds hp 0 (L := 0) (U := H.A) (fun i => (hv i).1)
        (fun i => (hv i).2.1)
      have hy := axis_bounds hp 1 (L := 0) (U := H.B) (fun i => (hv i).2.2.1)
        (fun i => (hv i).2.2.2.1)
      have hs := axis_bounds hp 2 (L := H.k) (U := H.A+H.B-H.l) (fun i => (hv i).2.2.2.2.1)
        (fun i => (hv i).2.2.2.2.2)
      exact (hexInterior_mem _ _ _ _ _).mpr ⟨hx, hy, hs⟩
    · intro hp
      apply H.strict_enclosed hn
      rw [hexInterior_mem] at hp
      rw [flat_center]
      unfold strict
      push_cast
      exact_mod_cast (show 0 < p.1 ∧ p.1 < H.A ∧ 0 < p.2 ∧ p.2 < H.B ∧
        H.k < p.1 + p.2 ∧ p.1 + p.2 < H.A + H.B - H.l from
          ⟨hp.1.1, hp.1.2, hp.2.1.1, hp.2.1.2, hp.2.2⟩)
  let e : {p : ℤ × ℤ // IsEnclosed n (H.walk n) p} ≃ ↥(hexInterior H.A H.B H.k H.l) :=
    Equiv.subtypeEquivRight hiff
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

end Hexagon

/-- The six choices of corner cuts and side widths for the six perimeter residues. -/
private def optimalHex (q : ℤ) (hq : 1 ≤ q) (r : Fin 6) : Hexagon := by
  let A := ![2*q, 2*q, 2*q, 2*q+1, 2*q+1, 2*q+1] r
  let B := ![2*q, 2*q, 2*q+1, 2*q+1, 2*q+1, 2*q+2] r
  let k := ![q, q-1, q, q, q, q] r
  let l := ![q, q, q, q+1, q, q+1] r
  refine ⟨A, B, k, l, ?_, ?_, ?_, ?_⟩ <;> fin_cases r <;> dsimp [A, B, k, l] <;> omega

private lemma optimal_perimeter (q : ℤ) (hq : 1 ≤ q) (r : Fin 6) :
    (optimalHex q hq r).perimeter = 6*q + (r.val : ℤ) := by
  fin_cases r <;> dsimp [optimalHex, Hexagon.perimeter] <;> omega

private lemma optimal_defect (q : ℤ) (hq : 1 ≤ q) (r : Fin 6) :
    let H := optimalHex q hq r
    (3*(H.A+H.B) - 2*H.perimeter)^2 + 3*(H.A-H.B)^2 + 3*(H.k-H.l)^2 < 12 := by
  fin_cases r <;> dsimp [optimalHex, Hexagon.perimeter] <;> ring_nf <;> norm_num

private lemma enclosureBound_le_a (n : ℕ) : enclosureBound n ≤ a n := by
  by_cases hn : n < 6
  · simp [enclosureBound, hn]
  let q : ℤ := (n / 6 : ℕ)
  have hq : 1 ≤ q := by dsimp [q]; omega
  let r : Fin 6 := ⟨n % 6, Nat.mod_lt n (by decide)⟩
  let H := optimalHex q hq r
  have hnP : (n : ℤ) = H.perimeter := by
    rw [optimal_perimeter]
    dsimp [q, r]
    omega
  let F := hexInterior H.A H.B H.k H.l
  have hc : 2 * (F.card : ℤ) = 2 * (H.A - 1) * (H.B - 1) - H.k * (H.k - 1) -
      H.l * (H.l - 1) := hex_card H.hA H.hB ⟨H.hk.1, H.hk.2.1.le, H.hk.2.2.le⟩
        ⟨H.hl.1, H.hl.2.1.le, H.hl.2.2.le⟩ (by have := H.hk; have := H.hl; omega)
  let D := (3*(H.A+H.B) - 2*H.perimeter)^2 + 3*(H.A-H.B)^2 + 3*(H.k-H.l)^2
  have hD₀ : 0 ≤ D := by dsimp [D]; positivity
  have hD₁ : D < 12 := optimal_defect q hq r
  have he : ((n : ℤ) - 3)^2 + 3 = 12 * (F.card : ℤ) + D := by
    rw [hnP]
    dsimp only [D, Hexagon.perimeter]
    linear_combination -6 * hc
  have hf : enclosureBound n = F.card := by
    rw [enclosureBound, if_neg hn]
    have he' : (n - 3)^2 + 3 = 12 * F.card + D.toNat := by
      have hcast : ((n-3 : ℕ) : ℤ) = (n : ℤ)-3 := by omega
      rw [← hcast, ← Int.toNat_of_nonneg hD₀] at he
      exact_mod_cast he
    omega
  have hub : BddAbove {m : ℕ | ∃ c : Fin n → ℤ × ℤ, IsClosedChain n c ∧
      Nat.card {p : ℤ × ℤ // IsEnclosed n c p} = m} := by
    refine ⟨enclosureBound n, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    exact chain_card_bound hc
  exact le_csSup hub ⟨H.walk n, H.walk_chain hnP, (H.walk_card hnP).trans hf.symm⟩

private lemma a_eq_enclosureBound (n : ℕ) : a n = enclosureBound n :=
  le_antisymm (a_le_enclosureBound n) (enclosureBound_le_a n)

end

end OMA.A257594Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a257594.main := by
  intro n
  rw [OMA.A257594Proof.a_eq_enclosureBound, OMA.A257594Proof.enclosureBound_formula]
