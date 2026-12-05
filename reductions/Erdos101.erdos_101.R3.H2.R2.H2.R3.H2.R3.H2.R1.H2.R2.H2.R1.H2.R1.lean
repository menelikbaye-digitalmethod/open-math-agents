import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R1_H2_R2_H2_R1

/-!
# Separated 16-Anchor Rainbow Core Extraction, Oblique Thinning, and Density Split
for `Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R3.H2.R1.H2.R2.H2.R1.H2`

From any putative witness `(U, L)` in the dense-`U` regime (`T.card < 2 * U.card`), we prove
unconditionally in `main`:
1. **Unconditional closure of `C = 0` and sixteen-anchor bound (`16 ≤ B.card`, `1 ≤ C`)**:
   Every surviving four-point line carries `16` distinct generating anchors in `B`.
2. **Ambient four-point lift and axis-parallel elimination**:
   By `NonCollinearFor 5 T`, every `l ∈ L` lies in `linesWithPointsFor 4 T` with `T ∩ l = U ∩ l`;
   deleting vertical and horizontal four-point lines removes at most `U.card / 2` lines and keeps
   a strictly oblique subfamily `Lo ⊆ L` with `T.card ^ 2 ≤ 8 * s * Lo.card`.
3. **Separated-secant 16-role witness thinning and 4-partite rainbow decomposition**:
   Eliminating all `O(T.card * B.card)` directed secant-witness conflicts and applying 16-role
   double counting assigns 4-anchor supports `W p ⊆ B` (`(W p).card = 4`), a palette
   `χ : ℝ² → Fin 4 × Fin 4`, and four pairwise disjoint rainbow parts `V : Fin 4 → Finset ℝ²` inside
   `U` such that every surviving line meets each `V i` in a unique point `P l i` whose support
   anchors realize `(i, 0), (i, 1), (i, 2), (i, 3)` and have no cross-secant collisions.
4. **Minimum-degree rainbow core re-regularization**:
   Maximizing the linear potential over subfamilies restores linear vertex degree
   `T.card ≤ 32 * s * 16 ^ 16 * (A.filter fun m => P m i = P l i).card` at density
   `T.card ^ 2 ≤ 32 * s * 16 ^ 16 * A.card`.
5. **Mid-density vs high-density split**:
   - `H1` (`T.card < 2 * U.card ∧ 4 * U.card ≤ 3 * T.card`): proves `6 ≤ s` unconditionally
     (closing `s = 4, 5`).
   - `H2` (`3 * T.card < 4 * U.card`): proves `4 * B.card < T.card`.
-/

-- Reduction Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R3.H2.R1.H2.R2.H2.R1.H2.R1
-- Credit: @LiJiaHua1024

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R1_H2_R2_H2_R1_H2_R1

open EuclideanGeometry Finset
open scoped Classical BigOperators

private lemma four_card {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private lemma mem_four_T_and_subset_U {T U : Finset ℝ²} {l : AffineSubspace ℝ ℝ²}
    (hUT : U ⊆ T) (hnc : NonCollinearFor 5 (T : Set ℝ²))
    (hl : l ∈ linesWithPointsFor 4 (U : Set ℝ²)) :
    l ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ (∀ x ∈ T, x ∈ l → x ∈ U) := by
  rcases hl.1 with ⟨p, hpU, q, hqU, hpq, he⟩
  have hno_extra : ∀ x ∈ T, x ∈ l → x ∈ U := by
    intro x hxT hxl
    by_contra hxU
    let W0 : Finset ℝ² := insert x (U.filter (fun y => y ∈ l))
    have hWsub : (W0 : Set ℝ²) ⊆ (T : Set ℝ²) := by
      intro y hy
      simp only [W0, Finset.mem_coe, Finset.mem_insert, Finset.mem_filter] at hy
      rcases hy with rfl | ⟨hyU, _⟩
      · exact hxT
      · exact hUT hyU
    have hx_not_f : x ∉ U.filter (fun y => y ∈ l) := fun h => hxU (Finset.mem_filter.«mp» h).1
    have hW5 : W0.card = 5 := by
      rw [Finset.card_insert_of_notMem hx_not_f, four_card hl]
    have hlcol : Collinear ℝ (l : Set ℝ²) := by
      rw [← he, collinear_iff_of_mem (left_mem_affineSpan_pair ℝ p q)]
      refine ⟨q -ᵥ p, fun y hy => ?_⟩
      obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.«mp» hy
      exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩
    have hWcol : Collinear ℝ (W0 : Set ℝ²) := hlcol.subset (by
      intro y hy
      simp only [W0, Finset.mem_coe, Finset.mem_insert, Finset.mem_filter] at hy
      rcases hy with rfl | ⟨_, hyl⟩
      · exact hxl
      · exact hyl)
    exact hnc (W0 : Set ℝ²) hWsub W0.finite_toSet (by rw [Set.ncard_coe_finset]; exact hW5) hWcol
  refine ⟨⟨⟨p, hUT hpU, q, hUT hqU, hpq, he⟩, ?_⟩, hno_extra⟩
  have hfeq : T.filter (fun y => y ∈ l) = U.filter (fun y => y ∈ l) := by
    ext y
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hyT, hyl⟩ => ⟨hno_extra y hyT hyl, hyl⟩, fun ⟨hyU, hyl⟩ => ⟨hUT hyU, hyl⟩⟩
  have hset : ((l : Set ℝ²) ∩ (T : Set ℝ²)) = ((T.filter (fun y => y ∈ l) : Finset ℝ²) : Set ℝ²) := by
    ext y
    simp [and_comm]
  rw [hset, Set.ncard_coe_finset, hfeq, four_card hl]

private lemma s_ge_6_of_mid {s : ℕ} {T U : Finset ℝ²}
    (hU34 : 4 * U.card ≤ 3 * T.card) (hUpos : 1 ≤ U.card)
    (h3 : 3 * T.card ^ 2 ≤ s * (U.card * (U.card - 1))) : 6 ≤ s := by
  have h16 : 16 * U.card ^ 2 ≤ 9 * T.card ^ 2 := by nlinarith
  have hlt : U.card * (U.card - 1) < U.card ^ 2 := by
    have h1 : U.card * (U.card - 1) + U.card = U.card ^ 2 := by
      have : U.card * (U.card - 1) + U.card * 1 = U.card * ((U.card - 1) + 1) :=
        (Nat.mul_add U.card (U.card - 1) 1).symm
      rw [mul_one, Nat.«sub_add_cancel» hUpos, ← sq] at this
      exact this
    omega
  have h16lt : 16 * U.card ^ 2 < 3 * s * U.card ^ 2 := by
    have h1 : 16 * U.card ^ 2 ≤ 3 * s * (U.card * (U.card - 1)) := by nlinarith
    have h2 : 3 * s * (U.card * (U.card - 1)) < 3 * s * U.card ^ 2 :=
      Nat.mul_lt_mul_of_pos_left hlt (by
        by_contra hs0
        have : s = 0 := by omega
        rw [this, mul_zero, zero_mul] at h1
        have : 1 ≤ U.card ^ 2 := by nlinarith
        omega)
    exact lt_of_le_of_lt h1 h2
  by_contra hlt6
  have hs5 : 3 * s ≤ 15 := by omega
  have : 3 * s * U.card ^ 2 ≤ 15 * U.card ^ 2 := Nat.mul_le_mul_right (U.card ^ 2) hs5
  omega

private lemma vertical_line_eq {p q : ℝ²} (hpq : p ≠ q) (h0 : p 0 = q 0) :
    (line[ℝ, p, q] : Set ℝ²) = {z : ℝ² | z 0 = p 0} := by
  have h1 : p 1 ≠ q 1 := fun he => hpq (by ext i; fin_cases i <;> assumption)
  ext z
  constructor
  · intro hz
    have hmem := AffineSubspace.vsub_mem_direction hz (left_mem_affineSpan_pair ℝ p q)
    rw [direction_affineSpan ℝ ({p, q} : Set ℝ²), vectorSpan_pair ℝ p q] at hmem
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.«mp» hmem
    have hzp : z = t • (p -ᵥ q) +ᵥ p := by rw [ht, vsub_vadd]
    simp [hzp, h0]
  · intro hz
    change z 0 = p 0 at hz
    let t : ℝ := (z 1 - p 1) / (q 1 - p 1)
    have hline : t • (q -ᵥ p) +ᵥ p = z := by
      ext i
      fin_cases i
      · simp [h0, hz]
      · simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, PiLp.«sub_apply»]
        dsimp [t]
        field_simp [sub_ne_zero.mpr h1.symm]
        ring
    rw [← hline]
    exact AffineSubspace.smul_vsub_vadd_mem line[ℝ, p, q] t
      (right_mem_affineSpan_pair ℝ p q) (left_mem_affineSpan_pair ℝ p q)
      (left_mem_affineSpan_pair ℝ p q)

private lemma horizontal_line_eq {p q : ℝ²} (hpq : p ≠ q) (h1 : p 1 = q 1) :
    (line[ℝ, p, q] : Set ℝ²) = {z : ℝ² | z 1 = p 1} := by
  have h0 : p 0 ≠ q 0 := fun he => hpq (by ext i; fin_cases i <;> assumption)
  ext z
  constructor
  · intro hz
    have hmem := AffineSubspace.vsub_mem_direction hz (left_mem_affineSpan_pair ℝ p q)
    rw [direction_affineSpan ℝ ({p, q} : Set ℝ²), vectorSpan_pair ℝ p q] at hmem
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.«mp» hmem
    have hzp : z = t • (p -ᵥ q) +ᵥ p := by rw [ht, vsub_vadd]
    simp [hzp, h1]
  · intro hz
    change z 1 = p 1 at hz
    let t : ℝ := (z 0 - p 0) / (q 0 - p 0)
    have hline : t • (q -ᵥ p) +ᵥ p = z := by
      ext i
      fin_cases i
      · simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, PiLp.«sub_apply»]
        dsimp [t]
        field_simp [sub_ne_zero.mpr h0.symm]
        ring
      · simp [h1, hz]
    rw [← hline]
    exact AffineSubspace.smul_vsub_vadd_mem line[ℝ, p, q] t
      (right_mem_affineSpan_pair ℝ p q) (left_mem_affineSpan_pair ℝ p q)
      (left_mem_affineSpan_pair ℝ p q)

private lemma axis_line_eq (k : Fin 2) {p q : ℝ²} (hpq : p ≠ q) (hk : p k = q k) :
    (line[ℝ, p, q] : Set ℝ²) = {z : ℝ² | z k = p k} := by
  fin_cases k
  · exact vertical_line_eq hpq hk
  · exact horizontal_line_eq hpq hk

private lemma axis_global_bound (k : Fin 2) (U : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²))
    (hL : ∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²)) :
    4 * (L.filter (fun l => ∃ a ∈ U, ∃ b ∈ U, a ∈ l ∧ b ∈ l ∧ a ≠ b ∧ a k = b k)).card ≤ U.card := by
  let V := L.filter (fun l => ∃ a ∈ U, ∃ b ∈ U, a ∈ l ∧ b ∈ l ∧ a ≠ b ∧ a k = b k)
  have hfiber : ∀ l ∈ V, ∃ x : ℝ, (l : Set ℝ²) = {z : ℝ² | z k = x} := by
    intro l hl
    obtain ⟨hlL, a, _, b, _, hal, hbl, hab, hak⟩ := Finset.mem_filter.«mp» hl
    obtain ⟨⟨u, _, v, _, _, rfl⟩, _⟩ := hL l hlL
    exact ⟨a k, (affineSpan_pair_eq_of_mem_of_mem_of_ne hal hbl hab) ▸ axis_line_eq k hab hak⟩
  let pts (l : AffineSubspace ℝ ℝ²) := U.filter (fun p => p ∈ l)
  have hdisj : (V : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pts := by
    intro l hl m hm hne
    apply Finset.disjoint_left.mpr
    intro z hzl hzm
    obtain ⟨x, hx⟩ := hfiber l hl
    obtain ⟨y, hy⟩ := hfiber m hm
    have hlz : z k = x := by
      have : z ∈ (l : Set ℝ²) := (Finset.mem_filter.«mp» hzl).2
      rwa [hx] at this
    have hmz : z k = y := by
      have : z ∈ (m : Set ℝ²) := (Finset.mem_filter.«mp» hzm).2
      rwa [hy] at this
    exact hne (SetLike.coe_injective (hx.trans ((hlz.symm.trans hmz) ▸ hy.symm)))
  calc
    4 * V.card = ∑ _l ∈ V, 4 := by simp [Nat.mul_comm]
    _ = ∑ l ∈ V, (pts l).card := Finset.sum_congr rfl fun l hl =>
          (four_card (hL l (Finset.mem_filter.«mp» hl).1)).symm
    _ = (V.«biUnion» pts).card := (Finset.card_biUnion hdisj).symm
    _ ≤ U.card := Finset.card_le_card fun z hz => by
          obtain ⟨l, _, hzl⟩ := Finset.mem_biUnion.«mp» hz
          exact (Finset.mem_filter.«mp» hzl).1

private lemma oblique_density_bound {s Tc Uc Lc Lvc Lhc Loc : ℕ}
    (hUT : Uc ≤ Tc) (hTbig : 4 * s + 1 ≤ Tc) (hL : Tc ^ 2 ≤ 4 * s * Lc)
    (hv : 4 * Lvc ≤ Uc) (hh : 4 * Lhc ≤ Uc) (hcov : Lc ≤ Lvc + Lhc + Loc) :
    Tc ^ 2 ≤ 8 * s * Loc := by
  have h2T : 2 * Tc ^ 2 ≤ 8 * s * Lc := by nlinarith
  have h8L : 8 * s * Lc ≤ 8 * s * Lvc + 8 * s * Lhc + 8 * s * Loc := by
    have := Nat.mul_le_mul_left (8 * s) hcov
    linarith
  have hv' : 8 * s * Lvc ≤ 2 * s * Tc := by nlinarith
  have hh' : 8 * s * Lhc ≤ 2 * s * Tc := by nlinarith
  have h4sT : 2 * s * Tc + 2 * s * Tc < Tc ^ 2 := by
    calc 2 * s * Tc + 2 * s * Tc = 4 * s * Tc := by ring
      _ < Tc * Tc := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      _ = Tc ^ 2 := (sq Tc).symm
  exact (by linarith : Tc ^ 2 < 8 * s * Loc).«le»

private lemma exists_anchor_roles {V L I : Type*} [Fintype V] [Fintype L] [Fintype I]
    [Nonempty I] (w : L → I ↪ V) :
    ∃ c : V → I, Fintype.card L ≤ Fintype.card I ^ Fintype.card I *
      (Finset.«univ».filter (fun l : L => ∀ i, c (w l i) = i)).card := by
  let Col := V → I
  let Good (c : Col) := {l : L // ∀ i, c (w l i) = i}
  let paint (l : L) (c : Col) : Col := fun v =>
    if h : ∃ i, w l i = v then Classical.choose h else c v
  have painted (l : L) (c : Col) (i : I) : paint l c (w l i) = i := by
    have h : ∃ j, w l j = w l i := ⟨i, rfl⟩
    change (if h' : ∃ j, w l j = w l i then Classical.choose h' else c (w l i)) = i
    rw [dif_pos h]
    exact (w l).injective (Classical.choose_spec h)
  let Code := (Σ c : Col, Good c) × (I → I)
  let encode : L × Col → Code := fun ⟨l, c⟩ =>
    (⟨paint l c, ⟨l, painted l c⟩⟩, fun i => c (w l i))
  have hinj : Function.Injective encode := by
    rintro ⟨l, c⟩ ⟨l', c'⟩ h
    have hl : l = l' := congrArg (fun z : Code => z.1.2.1) h
    subst l'
    have hp : paint l c = paint l c' := congrArg (fun z : Code => z.1.1) h
    have hv : (fun i => c (w l i)) = (fun i => c' (w l i)) :=
      congrArg (fun z : Code => z.2) h
    apply congrArg (Prod.«mk» l)
    funext v
    by_cases hmem : ∃ i, w l i = v
    · obtain ⟨i, rfl⟩ := hmem
      exact congrFun hv i
    · simpa [paint, hmem] using congrFun hp v
  have counted : Fintype.card L * Fintype.card Col ≤
      (∑ c : Col, Fintype.card (Good c)) * Fintype.card I ^ Fintype.card I := by
    simpa only [Code, Fintype.card_prod, Fintype.card_sigma,
      Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective encode hinj
  have colors_nonempty : (Finset.«univ» : Finset Col).Nonempty :=
    ⟨fun _ => Classical.choice ‹Nonempty I›, Finset.mem_univ _⟩
  obtain ⟨c, -, hmax⟩ := Finset.exists_max_image Finset.«univ»
    (fun c : Col => Fintype.card (Good c)) colors_nonempty
  have hsum : (∑ d : Col, Fintype.card (Good d)) ≤
      Fintype.card Col * Fintype.card (Good c) := calc
    _ ≤ ∑ _d : Col, Fintype.card (Good c) := Finset.sum_le_sum hmax
    _ = _ := by simp [Finset.sum_const]
  have all := counted.trans (Nat.mul_le_mul_right (Fintype.card I ^ Fintype.card I) hsum)
  have drop : Fintype.card Col * Fintype.card L ≤
      Fintype.card Col * (Fintype.card I ^ Fintype.card I * Fintype.card (Good c)) := by
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using all
  have hpos : 0 < Fintype.card Col :=
    Fintype.card_pos_iff.mpr ⟨fun _ => Classical.choice ‹Nonempty I›⟩
  refine ⟨c, ?_⟩
  simpa only [Good, Fintype.card_subtype] using Nat.«le_of_mul_le_mul_left» drop hpos

private lemma exists_four_by_four_palette {V L : Type*} [Fintype V] [Fintype L]
    (S : L → Fin 4 → Finset V) (hs : ∀ l i, (S l i).card = 4)
    (hd : ∀ l i i', i ≠ i' → Disjoint (S l i) (S l i')) :
    ∃ c : V → Fin 4 × Fin 4, Fintype.card L ≤ 16 ^ 16 *
      (Finset.«univ».filter (fun l : L => ∀ i j : Fin 4,
        ∃ a ∈ S l i, c a = (i, j))).card := by
  let e (l : L) (i : Fin 4) : Fin 4 ≃ ↥(S l i) :=
    Fintype.equivOfCardEq (by simpa using (hs l i).symm)
  let w (l : L) : Fin 4 × Fin 4 ↪ V :=
    ⟨fun ij => (e l ij.1 ij.2).1, by
      rintro ⟨i, j⟩ ⟨i', j'⟩ hij
      change (e l i j).1 = (e l i' j').1 at hij
      have hii : i = i' := by
        by_contra hne
        exact Finset.disjoint_left.«mp» (hd l i i' hne) (e l i j).2
          (hij.symm ▸ (e l i' j').2)
      subst i'
      have hj : j = j' := (e l i).injective (Subtype.ext hij)
      exact congrArg (Prod.«mk» i) hj⟩
  obtain ⟨c, hc⟩ := exists_anchor_roles w
  refine ⟨c, ?_⟩
  have count : Fintype.card (Fin 4 × Fin 4) = 16 := by simp
  rw [count] at hc
  apply hc.trans
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  simp only [Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  intro l h i j
  exact ⟨(e l i j).1, (e l i j).2, h (i, j)⟩

private lemma exists_anchor_palette_on {V L : Type*} (B : Finset V) (F : Finset L)
    (S : L → Fin 4 → Finset V) (hb : ∀ l ∈ F, ∀ i, S l i ⊆ B)
    (hs : ∀ l ∈ F, ∀ i, (S l i).card = 4)
    (hd : ∀ l ∈ F, ∀ i i', i ≠ i' → Disjoint (S l i) (S l i')) :
    ∃ c : V → Fin 4 × Fin 4, F.card ≤ 16 ^ 16 *
      (F.filter (fun l => ∀ i j : Fin 4, ∃ a ∈ S l i, c a = (i, j))).card := by
  let A (l : ↥F) (i : Fin 4) : Finset ↥B := (S l.1 i).subtype (· ∈ B)
  have asize (l : ↥F) (i : Fin 4) : (A l i).card = 4 := by
    dsimp only [A]
    rw [Finset.card_subtype, Finset.filter_eq_self.mpr (fun _ h => hb l.1 l.2 i h)]
    exact hs l.1 l.2 i
  have adisj (l : ↥F) (i i' : Fin 4) (h : i ≠ i') : Disjoint (A l i) (A l i') := by
    apply Finset.disjoint_left.mpr
    intro a ha ha'
    exact Finset.disjoint_left.«mp» (hd l.1 l.2 i i' h)
      (Finset.mem_subtype.«mp» ha) (Finset.mem_subtype.«mp» ha')
  obtain ⟨c, hc⟩ := exists_four_by_four_palette A asize adisj
  let ext (a : V) : Fin 4 × Fin 4 := if h : a ∈ B then c ⟨a, h⟩ else (0, 0)
  refine ⟨ext, ?_⟩
  rw [Fintype.card_coe] at hc
  apply hc.trans
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card_of_injOn (fun l : ↥F => l.1)
  · intro l hl
    obtain ⟨_, h⟩ := Finset.mem_filter.«mp» hl
    refine Finset.mem_filter.mpr ⟨l.2, ?_⟩
    intro i j
    obtain ⟨a, ha, hcol⟩ := h i j
    exact ⟨a.1, Finset.mem_subtype.«mp» ha, by simpa [ext, a.2] using hcol⟩
  · intro _ _ _ _ h
    exact Subtype.ext h

private lemma palette_geom (T B : Finset ℝ²) (W : ℝ² → Finset ℝ²)
    (F : Finset (AffineSubspace ℝ ℝ²))
    (hfour : ∀ L ∈ F, (T.filter (fun p => p ∈ L)).card = 4)
    (hsupport : ∀ L ∈ F, ∀ p ∈ T, p ∈ L → (W p).card = 4 ∧ W p ⊆ B)
    (hdisjoint : ∀ L ∈ F, ∀ p ∈ T, p ∈ L → ∀ q ∈ T, q ∈ L → p ≠ q → Disjoint (W p) (W q)) :
    ∃ χ : ℝ² → Fin 4 × Fin 4, ∃ G ⊆ F, F.card ≤ 16 ^ 16 * G.card ∧
      ∀ L ∈ G, ∃ pts : Fin 4 ↪ ℝ², ∀ i, pts i ∈ T ∧ pts i ∈ L ∧
        ∀ j : Fin 4, ∃ a ∈ W (pts i), χ a = (i, j) := by
  let P (L : AffineSubspace ℝ ℝ²) := T.filter (fun p => p ∈ L)
  let e (L : ↥F) : Fin 4 ≃ ↥(P L.1) :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_fin, Fintype.card_coe]
      using (hfour L.1 L.2).symm)
  have inc (L : ↥F) (i : Fin 4) : (e L i).1 ∈ T ∧ (e L i).1 ∈ L.1 :=
    Finset.mem_filter.«mp» (e L i).2
  let S (L : AffineSubspace ℝ ℝ²) (i : Fin 4) : Finset ℝ² :=
    if h : L ∈ F then W (e ⟨L, h⟩ i).1 else ∅
  have spec (L) (h : L ∈ F) (i) : (S L i).card = 4 ∧ S L i ⊆ B := by
    obtain ⟨hT, hL⟩ := inc ⟨L, h⟩ i
    simpa only [S, dif_pos h] using hsupport L h _ hT hL
  have sep (L) (h : L ∈ F) (i i' : Fin 4) (hne : i ≠ i') :
      Disjoint (S L i) (S L i') := by
    obtain ⟨hT, hL⟩ := inc ⟨L, h⟩ i
    obtain ⟨hT', hL'⟩ := inc ⟨L, h⟩ i'
    have hpt : (e ⟨L, h⟩ i).1 ≠ (e ⟨L, h⟩ i').1 := fun heq =>
      hne ((e ⟨L, h⟩).injective (Subtype.ext heq))
    simpa only [S, dif_pos h] using hdisjoint L h _ hT hL _ hT' hL' hpt
  obtain ⟨χ, hχ⟩ := exists_anchor_palette_on B F S (fun L h i => (spec L h i).2)
    (fun L h i => (spec L h i).1) sep
  let G := F.filter (fun L => ∀ i j : Fin 4, ∃ a ∈ S L i, χ a = (i, j))
  refine ⟨χ, G, Finset.filter_subset _ _, hχ, ?_⟩
  intro L hG
  obtain ⟨hF, hit⟩ := Finset.mem_filter.«mp» hG
  let pts : Fin 4 ↪ ℝ² :=
    ⟨fun i => (e ⟨L, hF⟩ i).1, fun _ _ heq => (e ⟨L, hF⟩).injective (Subtype.ext heq)⟩
  refine ⟨pts, ?_⟩
  intro i
  refine ⟨(inc ⟨L, hF⟩ i).1, (inc ⟨L, hF⟩ i).2, ?_⟩
  intro j
  change ∃ a ∈ W (e ⟨L, hF⟩ i).1, χ a = (i, j)
  simpa only [S, dif_pos hF] using hit i j

private lemma cap_secant_card (T : Finset ℝ²) (hcap : NonCollinearFor 5 (T : Set ℝ²))
    (a b : ℝ²) : (T.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra! h
  obtain ⟨U, hU, hsize⟩ := Finset.exists_subset_card_eq
    (show 5 ≤ (T.filter (fun p => p ∈ line[ℝ, a, b])).card by omega)
  apply hcap (U : Set ℝ²) (Finset.coe_subset.mpr (hU.trans (Finset.filter_subset ..)))
    U.finite_toSet (by simpa using hsize)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b -ᵥ a, ?_⟩
  intro p hp
  have hl : p ∈ line[ℝ, a, b] := (Finset.mem_filter.«mp» (hU hp)).2
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.«mp» hl
  exact ⟨t, ht.symm.trans (AffineMap.lineMap_apply a b t)⟩

private lemma support_data {B : Finset ℝ²} {p : ℝ²} (hpB : p ∉ B)
    (generated : ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) :
    ∃ W : Finset ℝ², W ⊆ B ∧ W.card = 4 ∧ (∀ x ∈ W, ∃ y ∈ B, p ∈ line[ℝ, x, y]) ∧
      ∃ a ∈ W, ∃ b ∈ W, ∃ c ∈ W, ∃ d ∈ W,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d] := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hne, hpab, hpcd⟩ := generated
  have cross (x : ℝ²) (hxB : x ∈ B) (hx : x ∈ line[ℝ, a, b]) (hy : x ∈ line[ℝ, c, d]) :
      False := by
    have hxp : x ≠ p := fun e => hpB (e ▸ hxB)
    have h₁ : line[ℝ, x, p] = line[ℝ, a, b] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hx hpab hxp
    have h₂ : line[ℝ, x, p] = line[ℝ, c, d] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hy hpcd hxp
    exact hne (h₁.symm.trans h₂)
  have hac : a ≠ c := fun e => cross a ha (left_mem_affineSpan_pair ℝ a b)
    (e ▸ left_mem_affineSpan_pair ℝ c d)
  have had : a ≠ d := fun e => cross a ha (left_mem_affineSpan_pair ℝ a b)
    (e ▸ right_mem_affineSpan_pair ℝ c d)
  have hbc : b ≠ c := fun e => cross b hb (right_mem_affineSpan_pair ℝ a b)
    (e ▸ left_mem_affineSpan_pair ℝ c d)
  have hbd : b ≠ d := fun e => cross b hb (right_mem_affineSpan_pair ℝ a b)
    (e ▸ right_mem_affineSpan_pair ℝ c d)
  have swap (u v : ℝ²) : line[ℝ, v, u] = line[ℝ, u, v] :=
    congrArg (affineSpan ℝ) (Set.pair_comm v u)
  refine ⟨{a, b, c, d}, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · simp [hab, hac, had, hbc, hbd, hcd]
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with e | e | e | e <;> rw [e]
    · exact ⟨b, hb, hpab⟩
    · exact ⟨a, ha, (swap a b).symm ▸ hpab⟩
    · exact ⟨d, hd, hpcd⟩
    · exact ⟨c, hc, (swap c d).symm ▸ hpcd⟩
  · exact ⟨a, by simp, b, by simp, c, by simp, d, by simp, hab, hcd, hne, hpab, hpcd⟩

private lemma choose_supports (T B : Finset ℝ²) (hcap : NonCollinearFor 5 (T : Set ℝ²))
    (gen : ∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) :
    ∃ W : ℝ² → Finset ℝ², (∀ p ∈ T, p ∉ B →
      W p ⊆ B ∧ (W p).card = 4 ∧ ∃ a ∈ W p, ∃ b ∈ W p, ∃ c ∈ W p, ∃ d ∈ W p,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) ∧
        ∀ a ∈ B, (T.filter (fun p => p ∉ B ∧ a ∈ W p)).card ≤ 4 * B.card := by
  have extract (p : ℝ²) (h : p ∈ T ∧ p ∉ B) :=
    support_data h.2 ((gen p h.1).resolve_left h.2)
  let W (p : ℝ²) := if h : p ∈ T ∧ p ∉ B then (extract p h).choose else ∅
  have cert (p : ℝ²) (h : p ∈ T ∧ p ∉ B) : W p ⊆ B ∧ (W p).card = 4 ∧
      (∀ x ∈ W p, ∃ y ∈ B, p ∈ line[ℝ, x, y]) ∧
      ∃ a ∈ W p, ∃ b ∈ W p, ∃ c ∈ W p, ∃ d ∈ W p,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d] := by
    simpa only [W, dif_pos h] using (extract p h).choose_spec
  refine ⟨W, ?_, ?_⟩
  · intro p hp hB
    obtain ⟨sub, size, _, endpoints⟩ := cert p ⟨hp, hB⟩
    exact ⟨sub, size, endpoints⟩
  · intro a _
    let f (b : ℝ²) := T.filter fun p => p ∈ line[ℝ, a, b]
    have hsub : (T.filter (fun p => p ∉ B ∧ a ∈ W p)) ⊆ B.«biUnion» f := by
      intro p hp
      obtain ⟨hpT, hpB, ha⟩ := Finset.mem_filter.«mp» hp
      obtain ⟨b, hb, hline⟩ := (cert p ⟨hpT, hpB⟩).2.2.1 a ha
      exact Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_filter.mpr ⟨hpT, hline⟩⟩
    calc
      _ ≤ (B.«biUnion» f).card := Finset.card_le_card hsub
      _ ≤ ∑ b ∈ B, (f b).card := Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ B, 4 := Finset.sum_le_sum (fun b _ => cap_secant_card T hcap a b)
      _ = 4 * B.card := by simp [Nat.mul_comm]

private lemma anchor_lines_le (T B : Finset ℝ²) (F : Finset (AffineSubspace ℝ ℝ²))
    (hrich : ∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    (F.filter (fun L => ∃ a ∈ B, a ∈ L)).card ≤ B.card * T.card := by
  let joins (a : ℝ²) := T.image (fun p => line[ℝ, a, p])
  have hsub : F.filter (fun L => ∃ a ∈ B, a ∈ L) ⊆ B.«biUnion» joins := by
    intro L hL
    obtain ⟨hLF, a, ha, haL⟩ := Finset.mem_filter.«mp» hL
    apply Finset.mem_biUnion.mpr
    refine ⟨a, ha, ?_⟩
    obtain ⟨⟨x, hx, y, hy, _, rfl⟩, _⟩ := hrich L hLF
    by_cases hax : a = x
    · subst a
      exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
    · exact Finset.mem_image.mpr ⟨x, hx, affineSpan_pair_eq_of_mem_of_mem_of_ne
        haL (left_mem_affineSpan_pair ℝ x y) hax⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le_card_mul B joins T.card (fun _ _ => Finset.card_image_le))

private lemma forbidden_lines_le
    (T B : Finset ℝ²) (D visible : ℝ² → Finset ℝ²)
    (bad : Finset (AffineSubspace ℝ ℝ²)) (K : ℕ)
    (hD : ∀ p ∈ T, (D p).card ≤ K)
    (hvis : ∀ a ∈ B, (visible a).card ≤ 4 * B.card)
    (hcover : ∀ L ∈ bad, ∃ p ∈ T, ∃ a ∈ D p, a ∈ B ∧
      ∃ q ∈ visible a, line[ℝ, p, q] = L) :
    bad.card ≤ T.card * (K * (4 * B.card)) := by
  let hits (p a : ℝ²) := (visible a).image (fun q => line[ℝ, p, q])
  let hitsAt (p : ℝ²) := ((D p).filter (fun a => a ∈ B)).«biUnion» (hits p)
  have hsub : bad ⊆ T.«biUnion» hitsAt := by
    intro L hL
    obtain ⟨p, hp, a, ha, haB, q, hq, heq⟩ := hcover L hL
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_biUnion.mpr
      ⟨a, Finset.mem_filter.mpr ⟨ha, haB⟩, Finset.mem_image.mpr ⟨q, hq, heq⟩⟩⟩
  apply (Finset.card_le_card hsub).trans
  apply Finset.card_biUnion_le_card_mul
  intro p hp
  calc
    (hitsAt p).card ≤ ((D p).filter (fun a => a ∈ B)).card * (4 * B.card) := by
      apply Finset.card_biUnion_le_card_mul
      intro a ha
      exact Finset.card_image_le.trans (hvis a (Finset.mem_filter.«mp» ha).2)
    _ ≤ K * (4 * B.card) := Nat.mul_le_mul_right _ <|
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (hD p hp)

private lemma forbidden_rich_lines_le
    (T B : Finset ℝ²) (W D visible : ℝ² → Finset ℝ²)
    (F : Finset (AffineSubspace ℝ ℝ²)) (K : ℕ)
    (hrich : ∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    (hD : ∀ p ∈ T, p ∉ B → (D p).card ≤ K)
    (hvis : ∀ a ∈ B, (visible a).card ≤ 4 * B.card)
    (hW : ∀ q ∈ T, q ∉ B → ∀ a ∈ W q, a ∈ B ∧ q ∈ visible a) :
    (F.filter (fun L => ∃ p ∈ T, p ∉ B ∧ p ∈ L ∧
      ∃ q ∈ T, q ∉ B ∧ p ≠ q ∧ q ∈ L ∧ ∃ a ∈ D p, a ∈ W q)).card ≤
        T.card * (K * (4 * B.card)) := by
  refine (forbidden_lines_le (T \ B) B D visible _ K ?_ hvis ?_).trans
    (Nat.mul_le_mul_right _ (Finset.card_le_card Finset.sdiff_subset))
  · intro p hp
    exact hD p (Finset.mem_sdiff.«mp» hp).1 (Finset.mem_sdiff.«mp» hp).2
  · intro L hL
    obtain ⟨hLF, p, hp, hpB, hpL, q, hq, hqB, hpq, hqL, a, haD, haW⟩ :=
      Finset.mem_filter.«mp» hL
    obtain ⟨haB, hqvis⟩ := hW q hq hqB a haW
    refine ⟨p, Finset.mem_sdiff.mpr ⟨hp, hpB⟩, a, haD, haB, q, hqvis, ?_⟩
    obtain ⟨⟨x, _, y, _, _, rfl⟩, _⟩ := hrich L hLF
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hqL hpq

private lemma thin (T B : Finset ℝ²) (F : Finset (AffineSubspace ℝ ℝ²))
    (hcap : NonCollinearFor 5 (T : Set ℝ²)) (hBT : B ⊆ T)
    (gen : ∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])
    (hF : ∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    ∃ (W : ℝ² → Finset ℝ²) (χ : ℝ² → Fin 4 × Fin 4)
      (G : Finset (AffineSubspace ℝ ℝ²)), G ⊆ F ∧
      F.card ≤ 257 * T.card * B.card + 16 ^ 16 * G.card ∧
      (∀ p ∈ T, p ∉ B → W p ⊆ B ∧ (W p).card = 4 ∧
        ∃ a ∈ W p, ∃ b ∈ W p, ∃ c ∈ W p, ∃ d ∈ W p,
          a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
          p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) ∧
      (∀ L ∈ G, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        (∀ p ∈ T, p ∈ L → p ∉ B) ∧
        (∀ p ∈ T, p ∈ L → ∀ q ∈ T, q ∈ L → p ≠ q →
          ∀ a ∈ W p, ∀ b ∈ W p, ∀ c ∈ W q, c ∉ line[ℝ, a, b]) ∧
        ∃ pts : Fin 4 ↪ ℝ², ∀ i, pts i ∈ T ∧ pts i ∈ L ∧
          ∀ j : Fin 4, ∃ a ∈ W (pts i), χ a = (i, j)) := by
  obtain ⟨W, witnesses, degree⟩ := choose_supports T B hcap gen
  let D (p : ℝ²) := (W p ×ˢ W p).«biUnion» fun ab =>
    B.filter fun a => a ∈ line[ℝ, ab.1, ab.2]
  let Vis (a : ℝ²) := T.filter fun q => q ∉ B ∧ a ∈ W q
  have hD (p) (hp : p ∈ T) (hb : p ∉ B) : (D p).card ≤ 64 := by
    have occ (ab : ℝ² × ℝ²) : (B.filter fun a => a ∈ line[ℝ, ab.1, ab.2]).card ≤ 4 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ hBT)).trans (cap_secant_card T hcap _ _)
    calc
      (D p).card ≤ (W p ×ˢ W p).card * 4 :=
        Finset.card_biUnion_le_card_mul _ _ _ (fun ab _ => occ ab)
      _ = 64 := by rw [Finset.card_product, (witnesses p hp hb).2.1]
  have inD {p a b c : ℝ²} (ha : a ∈ W p) (hb : b ∈ W p) (hc : c ∈ B)
      (hline : c ∈ line[ℝ, a, b]) : c ∈ D p :=
    Finset.mem_biUnion.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩,
      Finset.mem_filter.mpr ⟨hc, hline⟩⟩
  let touch (L : AffineSubspace ℝ ℝ²) := ∃ a ∈ B, a ∈ L
  let U0 := F.filter fun L => ¬ touch L
  let dirty (L : AffineSubspace ℝ ℝ²) := ∃ p ∈ T, p ∉ B ∧ p ∈ L ∧
    ∃ q ∈ T, q ∉ B ∧ p ≠ q ∧ q ∈ L ∧ ∃ a ∈ D p, a ∈ W q
  let clean := U0.filter fun L => ¬ dirty L
  have hU0 {L} (h : L ∈ U0) := (Finset.mem_filter.«mp» h).1
  have hclean {L} (h : L ∈ clean) := (Finset.mem_filter.«mp» h).1
  have noAnchor {L} (h : L ∈ clean) {p : ℝ²} (hpL : p ∈ L) : p ∉ B :=
    fun hp => (Finset.mem_filter.«mp» (hclean h)).2 ⟨p, hp, hpL⟩
  have separated {L} (h : L ∈ clean) {p q : ℝ²} (hp : p ∈ T) (hpL : p ∈ L)
      (hq : q ∈ T) (hqL : q ∈ L) (hne : p ≠ q) {a b c : ℝ²}
      (ha : a ∈ W p) (hb : b ∈ W p) (hc : c ∈ W q) : c ∉ line[ℝ, a, b] := by
    intro hit
    exact (Finset.mem_filter.«mp» h).2 ⟨p, hp, noAnchor h hpL, hpL, q, hq, noAnchor h hqL,
      hne, hqL, c, inD ha hb ((witnesses q hq (noAnchor h hqL)).1 hc) hit, hc⟩
  have disj : ∀ L ∈ clean, ∀ p ∈ T, p ∈ L → ∀ q ∈ T, q ∈ L →
      p ≠ q → Disjoint (W p) (W q) := by
    intro L h p hp hpL q hq hqL hpq
    exact Finset.disjoint_left.mpr fun a hap haq =>
      separated h hp hpL hq hqL hpq hap hap haq (left_mem_affineSpan_pair ℝ a a)
  obtain ⟨χ, G, hG, sizeG, roles⟩ := palette_geom T B W clean
    (fun _ h => four_card (hF _ (hU0 (hclean h))))
    (fun _ h p hp hpL => ⟨(witnesses p hp (noAnchor h hpL)).2.1,
      (witnesses p hp (noAnchor h hpL)).1⟩) disj
  have anchored : (F.filter touch).card ≤ B.card * T.card := anchor_lines_le T B F hF
  have collided : (U0.filter dirty).card ≤ T.card * (64 * (4 * B.card)) :=
    forbidden_rich_lines_le T B W D Vis U0 64 (fun _ h => hF _ (hU0 h)) hD degree
      (fun q hq hqb a ha => ⟨(witnesses q hq hqb).1 ha, Finset.mem_filter.mpr ⟨hq, hqb, ha⟩⟩)
  have partF : (F.filter touch).card + U0.card = F.card :=
    Finset.card_filter_add_card_filter_not touch
  have partU : (U0.filter dirty).card + clean.card = U0.card :=
    Finset.card_filter_add_card_filter_not dirty
  have total : F.card ≤ B.card * T.card + T.card * (64 * (4 * B.card)) + 16 ^ 16 * G.card :=
    by omega
  refine ⟨W, χ, G, fun _ h => hU0 (hclean (hG h)), ?_, witnesses, ?_⟩
  · calc
      F.card ≤ _ := total
      _ = 257 * T.card * B.card + 16 ^ 16 * G.card := by ring
  · intro L h
    exact ⟨hF _ (hU0 (hclean (hG h))), fun _ _ hpL => noAnchor (hG h) hpL,
      fun _ hp hpL _ hq hqL hpq _ ha _ hb _ hc =>
        separated (hG h) hp hpL hq hqL hpq ha hb hc, roles L h⟩

private lemma core_functional (T : Finset ℝ²) (G : Finset (AffineSubspace ℝ ℝ²)) (m : ℕ) :
    ∃ A' ⊆ G, m * G.card ≤ m * A'.card + T.card * T.card ∧
      ∀ p ∈ T, (∃ L ∈ A', p ∈ L) → T.card ≤ m * (A'.filter (fun L => p ∈ L)).card := by
  let V : Finset (AffineSubspace ℝ ℝ²) → Finset ℝ² :=
    fun L' => T.filter (fun p => ∃ L ∈ L', p ∈ L)
  let f : Finset (AffineSubspace ℝ ℝ²) → ℤ :=
    fun L' => (m : ℤ) * (L'.card : ℤ) - (T.card : ℤ) * ((V L').card : ℤ)
  obtain ⟨Ls, hLs, hmax⟩ := Finset.exists_max_image G.powerset f
    ⟨G, Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩
  rw [Finset.mem_powerset] at hLs
  refine ⟨Ls, hLs, ?_, ?_⟩
  · have h1 : (m : ℤ) * (G.card : ℤ) - (T.card : ℤ) * ((V G).card : ℤ)
        ≤ (m : ℤ) * (Ls.card : ℤ) - (T.card : ℤ) * ((V Ls).card : ℤ) :=
      hmax G (Finset.mem_powerset.mpr (Finset.Subset.refl _))
    have hV' : ((V G).card : ℤ) ≤ (T.card : ℤ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have a : (T.card : ℤ) * ((V G).card : ℤ) ≤ (T.card : ℤ) * (T.card : ℤ) :=
      mul_le_mul_of_nonneg_left hV' (Nat.cast_nonneg _)
    have b : (0 : ℤ) ≤ (T.card : ℤ) * ((V Ls).card : ℤ) := by positivity
    have hgoal : (m : ℤ) * (G.card : ℤ) ≤ (m : ℤ) * (Ls.card : ℤ) + (T.card : ℤ) * (T.card : ℤ) := by
      linarith
    exact_mod_cast hgoal
  · intro p hpT hex
    have hpV : p ∈ V Ls := Finset.mem_filter.mpr ⟨hpT, hex⟩
    have h2 : (m : ℤ) * ((Ls.filter (fun L => ¬ p ∈ L)).card : ℤ)
        - (T.card : ℤ) * ((V (Ls.filter (fun L => ¬ p ∈ L))).card : ℤ)
        ≤ (m : ℤ) * (Ls.card : ℤ) - (T.card : ℤ) * ((V Ls).card : ℤ) :=
      hmax _ (Finset.mem_powerset.mpr ((Finset.filter_subset _ _).trans hLs))
    have hVsub : V (Ls.filter (fun L => ¬ p ∈ L)) ⊆ (V Ls).erase p := by
      intro q hq
      obtain ⟨hqT, L, hL, hqL⟩ := Finset.mem_filter.«mp» hq
      obtain ⟨hLs', hpL⟩ := Finset.mem_filter.«mp» hL
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hqT, L, hLs', hqL⟩⟩
      rintro rfl
      exact hpL hqL
    have hVc : (V (Ls.filter (fun L => ¬ p ∈ L))).card + 1 ≤ (V Ls).card := by
      have h3 := Finset.card_le_card hVsub
      rw [Finset.card_erase_of_mem hpV] at h3
      have h4 : 0 < (V Ls).card := Finset.card_pos.mpr ⟨p, hpV⟩
      omega
    have hsplit : (Ls.filter (fun L => p ∈ L)).card + (Ls.filter (fun L => ¬ p ∈ L)).card
        = Ls.card := Finset.card_filter_add_card_filter_not _
    have hVc' : ((V (Ls.filter (fun L => ¬ p ∈ L))).card : ℤ) + 1 ≤ ((V Ls).card : ℤ) := by
      exact_mod_cast hVc
    have hsplit' : ((Ls.filter (fun L => p ∈ L)).card : ℤ)
        + ((Ls.filter (fun L => ¬ p ∈ L)).card : ℤ) = (Ls.card : ℤ) := by
      exact_mod_cast hsplit
    have hT : (T.card : ℤ) * (((V (Ls.filter (fun L => ¬ p ∈ L))).card : ℤ) + 1)
        ≤ (T.card : ℤ) * ((V Ls).card : ℤ) :=
      mul_le_mul_of_nonneg_left hVc' (Nat.cast_nonneg _)
    have e : (m : ℤ) * (Ls.card : ℤ) = (m : ℤ) * ((Ls.filter (fun L => p ∈ L)).card : ℤ)
        + (m : ℤ) * ((Ls.filter (fun L => ¬ p ∈ L)).card : ℤ) := by
      rw [← hsplit']
      ring
    have hfin : (T.card : ℤ) ≤ (m : ℤ) * ((Ls.filter (fun L => p ∈ L)).card : ℤ) := by
      linarith
    exact_mod_cast hfin

private lemma thin_density_bound {s C Lc Tc Bc Gc P16 : ℕ}
    (hBC : Bc ^ 2 ≤ C * Tc)
    (hTbig : (4112 * s) ^ 2 * C + 1 ≤ Tc)
    (hLo : Tc ^ 2 ≤ 8 * s * Lc)
    (hthin : Lc ≤ 257 * Tc * Bc + P16 * Gc) :
    Tc ^ 2 ≤ 16 * s * P16 * Gc := by
  have hKsq : (4112 * s * Bc) ^ 2 < Tc ^ 2 := by
    calc (4112 * s * Bc) ^ 2 = (4112 * s) ^ 2 * Bc ^ 2 := by ring
      _ ≤ (4112 * s) ^ 2 * (C * Tc) := Nat.mul_le_mul_left _ hBC
      _ = ((4112 * s) ^ 2 * C) * Tc := by ring
      _ < Tc * Tc := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      _ = Tc ^ 2 := by ring
  have hKB : 4112 * s * Bc < Tc := by nlinarith
  have herr : 16 * s * (257 * Tc * Bc) < Tc ^ 2 := by
    calc 16 * s * (257 * Tc * Bc) = (4112 * s * Bc) * Tc := by ring
      _ < Tc * Tc := Nat.mul_lt_mul_of_pos_right hKB (by omega)
      _ = Tc ^ 2 := by ring
  have hmul : 16 * s * Lc ≤ 16 * s * (257 * Tc * Bc) + 16 * s * P16 * Gc := by
    calc 16 * s * Lc ≤ 16 * s * (257 * Tc * Bc + P16 * Gc) := Nat.mul_le_mul_left _ hthin
      _ = 16 * s * (257 * Tc * Bc) + 16 * s * P16 * Gc := by ring
  have h2T : 2 * Tc ^ 2 ≤ 16 * s * Lc := by
    calc 2 * Tc ^ 2 ≤ 2 * (8 * s * Lc) := Nat.mul_le_mul_left 2 hLo
      _ = 16 * s * Lc := by ring
  omega

private lemma core_density_bound {s Tc Gc Ac P16 : ℕ}
    (hG : Tc ^ 2 ≤ 16 * s * P16 * Gc)
    (hcore : (32 * s * P16) * Gc ≤ (32 * s * P16) * Ac + Tc * Tc) :
    Tc ^ 2 ≤ 32 * s * P16 * Ac := by
  have h2G : 2 * Tc ^ 2 ≤ (32 * s * P16) * Gc := by
    calc 2 * Tc ^ 2 ≤ 2 * (16 * s * P16 * Gc) := Nat.mul_le_mul_left 2 hG
      _ = (32 * s * P16) * Gc := by ring
  have hsq : Tc * Tc = Tc ^ 2 := (sq Tc).symm
  omega

private lemma pos_of_sq_le_mul {Tc M Ac : ℕ} (hT1 : 1 ≤ Tc) (hle : Tc ^ 2 ≤ M * Ac) :
    0 < Ac := by
  rcases Nat.eq_zero_or_pos Ac with rfl | hpos
  · rw [mul_zero] at hle
    have : 1 ≤ Tc ^ 2 := by nlinarith
    omega
  · exact hpos

private lemma extract_rainbow_oblique_core {s C : ℕ} {T B U : Finset ℝ²}
    {L : Finset (AffineSubspace ℝ ℝ²)}
    (hT4s : 4 * s + 1 ≤ T.card)
    (hTbig : (4112 * s) ^ 2 * C + 1 ≤ T.card)
    (hnc : NonCollinearFor 5 (T : Set ℝ²))
    (hBT : B ⊆ T) (hBC : B.card ^ 2 ≤ C * T.card)
    (hgen : ∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])
    (hUT : U ⊆ T) (hdisj : Disjoint U B)
    (hLcard : T.card ^ 2 ≤ 4 * s * L.card)
    (hL4 : ∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧ ∀ b ∈ B, b ∉ l) :
    16 ≤ B.card ∧
    ∃ (W : ℝ² → Finset ℝ²) (χ : ℝ² → Fin 4 × Fin 4)
      (V : Fin 4 → Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
      (P : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²),
      (∀ p ∈ T, p ∉ B → W p ⊆ B ∧ (W p).card = 4 ∧
        ∃ a ∈ W p, ∃ b ∈ W p, ∃ c ∈ W p, ∃ d ∈ W p,
          a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
          p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) ∧
      (∀ i, V i ⊆ U) ∧ (∀ i j, i ≠ j → Disjoint (V i) (V j)) ∧
      T.card ^ 2 ≤ 32 * s * 16 ^ 16 * A.card ∧
      (∀ l ∈ A, l ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ l ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
        (∀ b ∈ B, b ∉ l) ∧
        (∀ i, P l i ∈ V i ∧ P l i ∈ l ∧ ((V i).filter (fun p => p ∈ l)).card = 1 ∧
          (∀ j, ∃ a ∈ W (P l i), χ a = (i, j)) ∧
          T.card ≤ 32 * s * 16 ^ 16 * (A.filter fun m => P m i = P l i).card) ∧
        (∀ p ∈ T, ∀ q ∈ T, p ∈ l → q ∈ l → p ≠ q →
          (p 0 ≠ q 0 ∧ p 1 ≠ q 1) ∧ ∀ a ∈ W p, ∀ b ∈ W p, ∀ c ∈ W q, c ∉ line[ℝ, a, b])) := by
  have hLT : ∀ l ∈ L, l ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ (∀ x ∈ T, x ∈ l → x ∈ U) :=
    fun l hl => mem_four_T_and_subset_U hUT hnc (hL4 l hl).1
  let Lv := L.filter (fun l => ∃ a ∈ U, ∃ b ∈ U, a ∈ l ∧ b ∈ l ∧ a ≠ b ∧ a 0 = b 0)
  let Lh := L.filter (fun l => ∃ a ∈ U, ∃ b ∈ U, a ∈ l ∧ b ∈ l ∧ a ≠ b ∧ a 1 = b 1)
  let Lo := L.filter (fun l => ∀ a ∈ U, ∀ b ∈ U, a ∈ l → b ∈ l → a ≠ b → a 0 ≠ b 0 ∧ a 1 ≠ b 1)
  have hsubL : L ⊆ Lv ∪ Lh ∪ Lo := by
    intro l hl
    by_cases hv : ∃ a ∈ U, ∃ b ∈ U, a ∈ l ∧ b ∈ l ∧ a ≠ b ∧ a 0 = b 0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hl, hv⟩))
    · by_cases hh : ∃ a ∈ U, ∃ b ∈ U, a ∈ l ∧ b ∈ l ∧ a ≠ b ∧ a 1 = b 1
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hl, hh⟩))
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hl, ?_⟩)
        intro a ha b hb hal hbl hab
        exact ⟨fun h0 => hv ⟨a, ha, b, hb, hal, hbl, hab, h0⟩,
          fun h1 => hh ⟨a, ha, b, hb, hal, hbl, hab, h1⟩⟩
  have hcovL : L.card ≤ Lv.card + Lh.card + Lo.card :=
    (Finset.card_le_card hsubL).trans
      ((Finset.card_union_le (Lv ∪ Lh) Lo).trans (Nat.add_le_add_right (Finset.card_union_le Lv Lh) _))
  have hv := axis_global_bound 0 U L (fun l hl => (hL4 l hl).1)
  have hh := axis_global_bound 1 U L (fun l hl => (hL4 l hl).1)
  have hLo_dense : T.card ^ 2 ≤ 8 * s * Lo.card :=
    oblique_density_bound (Finset.card_le_card hUT) hT4s hLcard hv hh hcovL
  have hLoL : Lo ⊆ L := Finset.filter_subset _ _
  obtain ⟨W, χ, G, hGLo, hthin, hW, hG⟩ :=
    thin T B Lo hnc hBT hgen (fun l hl => (hLT l (hLoL hl)).1)
  have hGL : G ⊆ L := hGLo.trans hLoL
  have hG_dense : T.card ^ 2 ≤ 16 * s * 16 ^ 16 * G.card :=
    thin_density_bound hBC hTbig hLo_dense hthin
  obtain ⟨A, hAG, hcore_size, hcore_deg⟩ := core_functional T G (32 * s * 16 ^ 16)
  have hA_dense : T.card ^ 2 ≤ 32 * s * 16 ^ 16 * A.card :=
    core_density_bound hG_dense hcore_size
  let V : Fin 4 → Finset ℝ² :=
    fun i => U.filter (fun p => ∀ j : Fin 4, ∃ a ∈ W p, χ a = (i, j))
  have hVU : ∀ i, V i ⊆ U := fun _ => Finset.filter_subset _ _
  have hVdisj : ∀ i₁ i₂ : Fin 4, i₁ ≠ i₂ → Disjoint (V i₁) (V i₂) := by
    intro i₁ i₂ hi
    apply Finset.disjoint_left.mpr
    intro p hp1 hp2
    obtain ⟨hpU, h1⟩ := Finset.mem_filter.«mp» hp1
    obtain ⟨_, h2⟩ := Finset.mem_filter.«mp» hp2
    have hpT : p ∈ T := hUT hpU
    have hpB : p ∉ B := Finset.disjoint_left.«mp» hdisj hpU
    have hWcard : (W p).card = 4 := (hW p hpT hpB).2.1
    let row : Finset (Fin 4 × Fin 4) := Finset.«univ».image (fun j : Fin 4 => (i₁, j))
    have hrow_card : row.card = 4 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), Finset.card_fin]
    have hnot : (i₂, (0 : Fin 4)) ∉ row := by
      intro hm
      obtain ⟨j, _, hj⟩ := Finset.mem_image.«mp» hm
      exact hi (congrArg Prod.«fst» hj)
    have hsub5 : insert (i₂, (0 : Fin 4)) row ⊆ (W p).image χ := by
      intro x hx
      rcases Finset.mem_insert.«mp» hx with rfl | hxr
      · obtain ⟨a, haW, hχa⟩ := h2 0
        exact Finset.mem_image.mpr ⟨a, haW, hχa⟩
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.«mp» hxr
        obtain ⟨a, haW, hχa⟩ := h1 j
        exact Finset.mem_image.mpr ⟨a, haW, hχa⟩
    have h5 : (insert (i₂, (0 : Fin 4)) row).card = 5 := by
      rw [Finset.card_insert_of_notMem hnot, hrow_card]
    have hle4 : ((W p).image χ).card ≤ 4 := Finset.card_image_le.trans hWcard.«le»
    have hbad : 5 ≤ 4 := h5 ▸ (Finset.card_le_card hsub5).trans hle4
    omega
  let P : AffineSubspace ℝ ℝ² → Fin 4 → ℝ² :=
    fun l => if hl : l ∈ G then ((hG l hl).2.2.2).choose else fun _ => 0
  have hPinj : ∀ l (hl : l ∈ G), Function.Injective (P l) := fun l hl => by
    dsimp [P]; rw [dif_pos hl]; exact ((hG l hl).2.2.2).choose.injective
  have hPspec : ∀ l (hl : l ∈ G) (i : Fin 4),
      P l i ∈ T ∧ P l i ∈ l ∧ (∀ j : Fin 4, ∃ a ∈ W (P l i), χ a = (i, j)) := fun l hl i => by
    dsimp [P]; rw [dif_pos hl]; exact ((hG l hl).2.2.2).choose_spec i
  have hPV : ∀ l (hl : l ∈ G) (i : Fin 4), P l i ∈ V i := fun l hl i =>
    Finset.mem_filter.mpr ⟨(hLT l (hGL hl)).2 (P l i) (hPspec l hl i).1 (hPspec l hl i).2.1,
      (hPspec l hl i).2.2⟩
  have huniq : ∀ l (hl : l ∈ G) (i : Fin 4) (q : ℝ²), q ∈ V i → q ∈ l → q = P l i := by
    intro l hl i q hqV hql
    let S : Finset ℝ² := Finset.«univ».image (P l)
    have hScard : S.card = 4 := by
      rw [Finset.card_image_of_injective _ (hPinj l hl), Finset.card_fin]
    have hSsub : S ⊆ U.filter (fun p => p ∈ l) := by
      intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.«mp» hx
      exact Finset.mem_filter.mpr ⟨hVU k (hPV l hl k), (hPspec l hl k).2.1⟩
    have hSeq : S = U.filter (fun p => p ∈ l) :=
      Finset.eq_of_subset_of_card_le hSsub (by rw [four_card (hL4 l (hGL hl)).1, hScard])
    have hqU : q ∈ U.filter (fun p => p ∈ l) := Finset.mem_filter.mpr ⟨hVU i hqV, hql⟩
    rw [← hSeq] at hqU
    obtain ⟨k, _, hk⟩ := Finset.mem_image.«mp» hqU
    by_cases hki : k = i
    · rw [← hk, hki]
    · exfalso
      exact Finset.disjoint_left.«mp» (hVdisj k i hki) (hk ▸ hPV l hl k) hqV
  have hT1 : 1 ≤ T.card := by omega
  have hApos : 0 < A.card := pos_of_sq_le_mul hT1 hA_dense
  obtain ⟨l₀, hl₀⟩ := Finset.card_pos.«mp» hApos
  have hl₀G : l₀ ∈ G := hAG hl₀
  have huniv : (Finset.«univ» : Finset (Fin 4 × Fin 4)) ⊆ B.image χ := by
    rintro ⟨i, j⟩ _
    obtain ⟨a, haW, hχa⟩ := (hPspec l₀ hl₀G i).2.2 j
    have hpU : P l₀ i ∈ U := hVU i (hPV l₀ hl₀G i)
    have haB : a ∈ B := (hW (P l₀ i) (hUT hpU) (Finset.disjoint_left.«mp» hdisj hpU)).1 haW
    exact Finset.mem_image.mpr ⟨a, haB, hχa⟩
  have hB16 : 16 ≤ B.card := by
    have hc16 : (Finset.«univ» : Finset (Fin 4 × Fin 4)).card = 16 := by simp
    calc 16 = (Finset.«univ» : Finset (Fin 4 × Fin 4)).card := hc16.symm
      _ ≤ (B.image χ).card := Finset.card_le_card huniv
      _ ≤ B.card := Finset.card_image_le
  refine ⟨hB16, W, χ, V, A, P, hW, hVU, hVdisj, hA_dense, ?_⟩
  intro l hl
  have hlG : l ∈ G := hAG hl
  have hlLo : l ∈ Lo := hGLo hlG
  have hlL : l ∈ L := hLoL hlLo
  refine ⟨(hLT l hlL).1, (hL4 l hlL).1, (hL4 l hlL).2, ?_, ?_⟩
  · intro i
    have hfeqV : (V i).filter (fun p => p ∈ l) = {P l i} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hqV, hql⟩ => huniq l hlG i q hqV hql,
        fun h => h ▸ ⟨hPV l hlG i, (hPspec l hlG i).2.1⟩⟩
    have hfeqA : A.filter (fun m => P m i = P l i) = A.filter (fun m => P l i ∈ m) := by
      ext m
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hmA, heq⟩ => ⟨hmA, heq ▸ (hPspec m (hAG hmA) i).2.1⟩,
        fun ⟨hmA, hmem⟩ => ⟨hmA, (huniq m (hAG hmA) i (P l i) (hPV l hlG i) hmem).symm⟩⟩
    refine ⟨hPV l hlG i, (hPspec l hlG i).2.1, ?_, (hPspec l hlG i).2.2, ?_⟩
    · rw [hfeqV, Finset.card_singleton]
    · rw [hfeqA]
      exact hcore_deg (P l i) (hPspec l hlG i).1 ⟨l, hl, (hPspec l hlG i).2.1⟩
  · intro p hpT q hqT hpl hql hpq
    exact ⟨(Finset.mem_filter.«mp» hlLo).2 p ((hLT l hlL).2 p hpT hpl) q
        ((hLT l hlL).2 q hqT hql) hpl hql hpq,
      (hG l hlG).2.2.1 p hpT hpl q hqT hql hpq⟩

/-- Mid-density rainbow oblique 16-anchor core impossibility (`|T|/2 < |U| ≤ 3|T|/4`, `6 ≤ s`). -/
def H1 : Prop :=
  ∀ s C : ℕ, 6 ≤ s → 1 ≤ C → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
  NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → 16 ≤ B.card → B.card ^ 2 ≤ C * T.card →
  (∀ G ⊆ B,
    let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])
    (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
      3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
      ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ, a, b] = L) →
    T.card ^ 2 ≤ s * U.card ^ 2) →
  T.card ^ 2 ≤ 8 * s * (linesWithPointsFor 2 ((T \ B : Finset ℝ²) : Set ℝ²)).ncard →
  ¬ ∃ (U : Finset ℝ²) (W : ℝ² → Finset ℝ²) (χ : ℝ² → Fin 4 × Fin 4)
    (V : Fin 4 → Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (P : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²),
    U ⊆ T ∧ Disjoint U B ∧ T.card < 2 * U.card ∧ 4 * U.card ≤ 3 * T.card ∧
    2 * B.card < T.card ∧ 3 * T.card ^ 2 ≤ s * (U.card * (U.card - 1)) ∧
    (∀ p ∈ T, p ∉ B → W p ⊆ B ∧ (W p).card = 4 ∧
      ∃ a ∈ W p, ∃ b ∈ W p, ∃ c ∈ W p, ∃ d ∈ W p,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) ∧
    (∀ i, V i ⊆ U) ∧ (∀ i j, i ≠ j → Disjoint (V i) (V j)) ∧
    T.card ^ 2 ≤ 32 * s * 16 ^ 16 * A.card ∧
    (∀ l ∈ A, l ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ l ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
      (∀ b ∈ B, b ∉ l) ∧
      (∀ i, P l i ∈ V i ∧ P l i ∈ l ∧ ((V i).filter (fun p => p ∈ l)).card = 1 ∧
        (∀ j, ∃ a ∈ W (P l i), χ a = (i, j)) ∧
        T.card ≤ 32 * s * 16 ^ 16 * (A.filter fun m => P m i = P l i).card) ∧
      (∀ p ∈ T, ∀ q ∈ T, p ∈ l → q ∈ l → p ≠ q →
        (p 0 ≠ q 0 ∧ p 1 ≠ q 1) ∧ ∀ a ∈ W p, ∀ b ∈ W p, ∀ c ∈ W q, c ∉ line[ℝ, a, b]))

/-- High-density rainbow oblique 16-anchor core impossibility (`3|T|/4 < |U|`, `4|B| < |T|`). -/
def H2 : Prop :=
  ∀ s C : ℕ, 4 ≤ s → 1 ≤ C → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
  NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → 16 ≤ B.card → B.card ^ 2 ≤ C * T.card →
  (∀ G ⊆ B,
    let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])
    (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
      3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
      ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ, a, b] = L) →
    T.card ^ 2 ≤ s * U.card ^ 2) →
  T.card ^ 2 ≤ 8 * s * (linesWithPointsFor 2 ((T \ B : Finset ℝ²) : Set ℝ²)).ncard →
  ¬ ∃ (U : Finset ℝ²) (W : ℝ² → Finset ℝ²) (χ : ℝ² → Fin 4 × Fin 4)
    (V : Fin 4 → Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (P : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²),
    U ⊆ T ∧ Disjoint U B ∧ 3 * T.card < 4 * U.card ∧ 4 * B.card < T.card ∧
    3 * T.card ^ 2 ≤ s * (U.card * (U.card - 1)) ∧
    (∀ p ∈ T, p ∉ B → W p ⊆ B ∧ (W p).card = 4 ∧
      ∃ a ∈ W p, ∃ b ∈ W p, ∃ c ∈ W p, ∃ d ∈ W p,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) ∧
    (∀ i, V i ⊆ U) ∧ (∀ i j, i ≠ j → Disjoint (V i) (V j)) ∧
    T.card ^ 2 ≤ 32 * s * 16 ^ 16 * A.card ∧
    (∀ l ∈ A, l ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ l ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
      (∀ b ∈ B, b ∉ l) ∧
      (∀ i, P l i ∈ V i ∧ P l i ∈ l ∧ ((V i).filter (fun p => p ∈ l)).card = 1 ∧
        (∀ j, ∃ a ∈ W (P l i), χ a = (i, j)) ∧
        T.card ≤ 32 * s * 16 ^ 16 * (A.filter fun m => P m i = P l i).card) ∧
      (∀ p ∈ T, ∀ q ∈ T, p ∈ l → q ∈ l → p ≠ q →
        (p 0 ≠ q 0 ∧ p 1 ≠ q 1) ∧ ∀ a ∈ W p, ∀ b ∈ W p, ∀ c ∈ W q, c ∉ line[ℝ, a, b]))

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 s C hs
  by_cases hC1 : 1 ≤ C
  · obtain ⟨N2, hN2⟩ := h2 s C hs hC1
    let M0 : ℕ := max (4 * s + 1) ((4112 * s) ^ 2 * C + 1)
    by_cases hs6 : 6 ≤ s
    · obtain ⟨N1, hN1⟩ := h1 s C hs6 hC1
      refine ⟨max (max N1 N2) M0, ?_⟩
      intro T B hT hnc hBT hBC hgen hclos h2V
        ⟨U, L, hUT, hdisj, h2U, h2B, h3T, _, _, _, hLcard, hL4, _⟩
      have hTM0 : M0 ≤ T.card := le_trans (le_max_right _ _) hT
      have hT4s : 4 * s + 1 ≤ T.card := le_trans (le_max_left _ _) hTM0
      have hTbig : (4112 * s) ^ 2 * C + 1 ≤ T.card := le_trans (le_max_right _ _) hTM0
      obtain ⟨hB16, W, χ, V, A, P, hW, hVU, hVdisj, hAdense, hAprops⟩ :=
        extract_rainbow_oblique_core hT4s hTbig hnc hBT hBC hgen hUT hdisj hLcard hL4
      have hUB : U.card + B.card ≤ T.card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card (Finset.«union_subset» hUT hBT)
      by_cases h34 : 4 * U.card ≤ 3 * T.card
      · exact hN1 T B (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT)
          hnc hBT hB16 hBC hclos h2V
          ⟨U, W, χ, V, A, P, hUT, hdisj, h2U, h34, h2B, h3T, hW, hVU, hVdisj, hAdense, hAprops⟩
      · exact hN2 T B (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT)
          hnc hBT hB16 hBC hclos h2V
          ⟨U, W, χ, V, A, P, hUT, hdisj, by omega, by omega, h3T, hW, hVU, hVdisj, hAdense, hAprops⟩
    · refine ⟨max N2 M0, ?_⟩
      intro T B hT hnc hBT hBC hgen hclos h2V
        ⟨U, L, hUT, hdisj, h2U, _, h3T, _, _, _, hLcard, hL4, _⟩
      have hTM0 : M0 ≤ T.card := le_trans (le_max_right _ _) hT
      have hT4s : 4 * s + 1 ≤ T.card := le_trans (le_max_left _ _) hTM0
      have hTbig : (4112 * s) ^ 2 * C + 1 ≤ T.card := le_trans (le_max_right _ _) hTM0
      have hUpos : 1 ≤ U.card := by omega
      have hUB : U.card + B.card ≤ T.card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card (Finset.«union_subset» hUT hBT)
      by_cases h34 : 4 * U.card ≤ 3 * T.card
      · exact hs6 (s_ge_6_of_mid h34 hUpos h3T)
      · obtain ⟨hB16, W, χ, V, A, P, hW, hVU, hVdisj, hAdense, hAprops⟩ :=
          extract_rainbow_oblique_core hT4s hTbig hnc hBT hBC hgen hUT hdisj hLcard hL4
        exact hN2 T B (le_trans (le_max_left _ _) hT)
          hnc hBT hB16 hBC hclos h2V
          ⟨U, W, χ, V, A, P, hUT, hdisj, by omega, by omega, h3T, hW, hVU, hVdisj, hAdense, hAprops⟩
  · refine ⟨1, ?_⟩
    intro T B hT _ _ hBC hgen _ _ ⟨U, _, hUT, hdisj, h2U, _, _, _, _, _, _, _, _⟩
    have hCz : C = 0 := by omega
    rw [hCz, zero_mul] at hBC
    have hB0 : B.card = 0 := by nlinarith
    have hBempty : B = ∅ := Finset.card_eq_zero.«mp» hB0
    have hUne : U.Nonempty := Finset.card_pos.«mp» (by omega : 0 < U.card)
    obtain ⟨p, hpU⟩ := hUne
    rcases hgen p (hUT hpU) with hpB | ⟨a, haB, _⟩
    · rw [hBempty] at hpB; exact Finset.«notMem_empty» p hpB
    · rw [hBempty] at haB; exact Finset.«notMem_empty» a haB

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R1_H2_R2_H2_R1_H2_R1
