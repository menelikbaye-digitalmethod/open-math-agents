import OMAStatements.S_mo_52825

namespace Proof_S_mo_52825

open OMA.S_mo_52825 (l1Dist)

/-!
For colour i, place a seam at residues 6i + 1 and 6i + 2 modulo 24 in each
coordinate. A point outside the seams of colour i can normally use that colour.
If every colour has a seam through the point, the four seams must use distinct
coordinates. Around each such intersection, use a four-colour table on a box of
side four, including the two seam layers and their neighbours. The table and
the spacing of the boxes ensure that a monochromatic step of length at most
two preserves every block coordinate of its colour.
-/

private abbrev Axis := Fin 4
private abbrev Point := Axis → ℤ
private abbrev PatchPoint := Axis → Fin 4

/-- The colours on a patch, with coordinates ordered by the colours of the intersecting bands. -/
private def patchTable : Array Axis :=
  #[
    1, 1, 3, 1, 1, 1, 1, 1, 3, 3, 2, 2, 2, 0, 0, 2,
    2, 2, 1, 1, 0, 2, 1, 3, 3, 0, 0, 3, 2, 0, 2, 2,
    2, 2, 2, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 1, 1,
    1, 1, 2, 3, 1, 1, 3, 1, 1, 2, 1, 1, 1, 1, 1, 1,
    3, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 0, 2, 2,
    2, 2, 1, 3, 3, 0, 0, 3, 3, 3, 2, 2, 2, 2, 2, 2,
    1, 2, 2, 2, 2, 2, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 3, 1, 1, 1, 1, 1, 1, 3, 2, 1, 1, 1, 1, 1,
    0, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0,
    0, 2, 1, 0, 1, 1, 1, 1, 0, 3, 2, 0, 0, 2, 0, 0,
    0, 0, 0, 0, 0, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0,
    0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
  ]

private def patchColor (x : PatchPoint) : Axis :=
  patchTable.getD (64 * (x 0).val + 16 * (x 1).val + 4 * (x 2).val + (x 3).val) 0


private def digitDist (a b : Fin 4) : ℕ := ((a.val : ℤ) - b.val).natAbs

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private lemma tableCheck : ∀ x : PatchPoint,
    let i := patchColor x
    (x i).val ≤ 1 →
    ∀ a : Fin 4, 2 ≤ a.val → ∀ j : Axis, j ≠ i →
    ∀ b : Fin 4, digitDist (x i) a + digitDist (x j) b ≤ 2 →
      patchColor (Function.update (Function.update x i a) j b) ≠ i := by
  decide


private lemma summand_le {s : Finset Axis} {d : Axis → ℕ} {i : Axis} (hi : i ∈ s) :
    d i ≤ ∑ j ∈ s, d j :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi

private lemma coord_le (x y : Point) (i : Axis) :
    (x i - y i).natAbs ≤ l1Dist x y :=
  summand_le (d := fun j => (x j - y j).natAbs) (Finset.mem_univ i)

private lemma other_coords_eq {x y : Point} {i j : Axis} (hij : j ≠ i)
    (hd : l1Dist x y ≤ 2) (hi : 2 ≤ (x i - y i).natAbs) : x j = y j := by
  let d : Axis → ℕ := fun k => (x k - y k).natAbs
  change (∑ k, d k) ≤ 2 at hd
  change 2 ≤ d i at hi
  have he := Finset.sum_erase_add Finset.univ d (Finset.mem_univ i)
  have hj := summand_le (d := d) (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩)
  have hz : d j = 0 := by omega
  exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp hz)

private lemma dist_comm (x y : Point) : l1Dist x y = l1Dist y x := by
  unfold l1Dist
  apply Finset.sum_congr rfl
  intro j _
  exact Int.natAbs_eq_natAbs_iff.mpr (Or.inr (by ring))

/-- A monochromatic step inside a patch cannot cross the cut for its colour. -/
private lemma patch_no_cross {x y : PatchPoint} {i : Axis}
    (hx : patchColor x = i) (hy : patchColor y = i)
    (hxl : (x i).val ≤ 1) (hyr : 2 ≤ (y i).val)
    (hd : (∑ k, digitDist (x k) (y k)) ≤ 2) : False := by
  let d : Axis → ℕ := fun k => digitDist (x k) (y k)
  change (∑ k, d k) ≤ 2 at hd
  have hi : 1 ≤ d i := by
    dsimp [d, digitDist]
    omega
  have he := Finset.sum_erase_add Finset.univ d (Finset.mem_univ i)
  have heq_of_zero : ∀ j, d j = 0 → x j = y j := by
    intro j hj
    apply Fin.ext
    have hz := Int.natAbs_eq_zero.mp hj
    change ((x j).val : ℤ) - (y j).val = 0 at hz
    omega
  have ⟨j, hji, hj⟩ : ∃ j : Axis, j ≠ i ∧ ∀ k, k ≠ i → k ≠ j → x k = y k := by
    by_cases hex : ∃ j, j ≠ i ∧ x j ≠ y j
    · obtain ⟨j, hji, hne⟩ := hex
      have hjm : j ∈ (Finset.univ : Finset Axis).erase i := by simp [hji]
      have hp : 1 ≤ d j := by
        by_contra! h
        exact hne (heq_of_zero j (by omega))
      have he' := Finset.sum_erase_add (Finset.univ.erase i) d hjm
      refine ⟨j, hji, fun k hki hkj => heq_of_zero k ?_⟩
      have hk := summand_le (d := d)
        (show k ∈ ((Finset.univ : Finset Axis).erase i).erase j by simp [hki, hkj])
      omega
    · push Not at hex
      obtain ⟨j, hj⟩ := exists_ne i
      exact ⟨j, hj, fun k hk _ => hex k hk⟩
  have hjm : j ∈ (Finset.univ : Finset Axis).erase i := by simp [hji]
  have hbudget : digitDist (x i) (y i) + digitDist (x j) (y j) ≤ 2 := by
    change d i + d j ≤ 2
    have hjle := summand_le (d := d) hjm
    omega
  have hy_update : Function.update (Function.update x i (y i)) j (y j) = y := by
    funext k
    by_cases hkj : k = j
    · subst k
      simp
    by_cases hki : k = i
    · subst k
      simp [Function.update_of_ne hkj]
    rw [Function.update_of_ne hkj, Function.update_of_ne hki, hj k hki hkj]
  have hc := tableCheck x
  dsimp only at hc
  rw [hx] at hc
  apply hc hxl (y i) hyr j hji (y j) hbudget
  exact (congrArg patchColor hy_update).trans hy

private def bandStart (i : Axis) : ℤ := 6 * (i.val : ℤ)

private def InBand (i : Axis) (z : ℤ) : Prop :=
  bandStart i ≤ z % 24 ∧ z % 24 ≤ bandStart i + 3

private def InSeam (i : Axis) (z : ℤ) : Prop :=
  z % 24 = bandStart i + 1 ∨ z % 24 = bandStart i + 2

private def block (i : Axis) (z : ℤ) : ℤ := (z - bandStart i - 2) / 24

private def Fits (σ : Axis ≃ Axis) (x : Point) : Prop :=
  ∀ i, InBand i (x (σ i))

private def digits {σ : Axis ≃ Axis} {x : Point} (h : Fits σ x) : PatchPoint :=
  fun i => ⟨(x (σ i) % 24 - bandStart i).toNat, by
    have hi := h i
    unfold InBand at hi
    omega⟩

private lemma digit_val {σ : Axis ≃ Axis} {x : Point} (h : Fits σ x) (i : Axis) :
    ((digits h i).val : ℤ) = x (σ i) % 24 - bandStart i := by
  change (↑(x (σ i) % 24 - bandStart i).toNat : ℤ) = _
  have hi := (h i).1
  omega

private lemma band_residue_range {i : Axis} {z : ℤ} (h : InBand i z) :
    0 ≤ z % 24 ∧ z % 24 ≤ 21 := by
  have hi := i.isLt
  unfold InBand bandStart at h
  omega

private lemma close_residue_eq {z w : ℤ} (hz : 0 ≤ z % 24 ∧ z % 24 ≤ 21)
    (hw : 0 ≤ w % 24 ∧ w % 24 ≤ 21) (hd : (z - w).natAbs ≤ 2) :
    z % 24 - w % 24 = z - w := by
  have hz' := Int.emod_add_mul_ediv z 24
  have hw' := Int.emod_add_mul_ediv w 24
  omega

private lemma close_bands {i j : Axis} {z w : ℤ} (hz : InBand i z) (hw : InBand j w)
    (hd : (z - w).natAbs ≤ 2) : i = j := by
  have he := close_residue_eq (band_residue_range hz) (band_residue_range hw) hd
  unfold InBand bandStart at hz hw
  apply Fin.ext
  omega

private lemma fits_unique_close {σ τ : Axis ≃ Axis} {x y : Point}
    (hx : Fits σ x) (hy : Fits τ y) (hd : l1Dist x y ≤ 2) : σ = τ := by
  apply Equiv.ext
  intro i
  obtain ⟨j, hj⟩ := τ.surjective (σ i)
  have hyj := hy j
  rw [hj] at hyj
  have h := close_bands (hx i) hyj ((coord_le x y (σ i)).trans hd)
  simpa [h] using hj.symm

private lemma dist_digits {σ : Axis ≃ Axis} {x y : Point}
    (hx : Fits σ x) (hy : Fits σ y) (hd : l1Dist x y ≤ 2) :
    (∑ i, digitDist (digits hx i) (digits hy i)) = l1Dist x y := by
  unfold l1Dist
  apply Fintype.sum_equiv σ
  intro i
  unfold digitDist
  rw [digit_val, digit_val]
  have he := close_residue_eq (band_residue_range (hx i)) (band_residue_range (hy i))
    ((coord_le x y (σ i)).trans hd)
  congr 1
  omega

private lemma crossing_window {i : Axis} {z w : ℤ} (hd : (z - w).natAbs ≤ 2)
    (hlt : block i z < block i w) :
    (bandStart i ≤ z % 24 ∧ z % 24 ≤ bandStart i + 1) ∧
    (bandStart i + 2 ≤ w % 24 ∧ w % 24 ≤ bandStart i + 3) := by
  have hzi := Int.emod_add_mul_ediv (z - bandStart i - 2) 24
  have hwi := Int.emod_add_mul_ediv (w - bandStart i - 2) 24
  change block i z < block i w at hlt
  let cut := 24 * block i w + bandStart i + 2
  have hz : cut - 2 ≤ z ∧ z < cut := by
    dsimp [cut, block] at *
    omega
  have hw : cut ≤ w ∧ w ≤ cut + 1 := by
    dsimp [cut, block] at *
    omega
  have hi := i.isLt
  have hs : 0 ≤ bandStart i ∧ bandStart i ≤ 18 := by
    unfold bandStart
    omega
  have hz' : z % 24 = z - cut + bandStart i + 2 := by
    have h := Int.emod_add_mul_ediv z 24
    dsimp [cut]
    omega
  have hw' : w % 24 = w - cut + bandStart i + 2 := by
    have h := Int.emod_add_mul_ediv w 24
    dsimp [cut]
    omega
  rw [hz', hw']
  omega


private def Safe (i : Axis) (x : Point) : Prop :=
  ∀ j, ¬ InSeam i (x j)

private def Uses (x : Point) (i : Axis) : Prop :=
  (∃ σ : Axis ≃ Axis, ∃ h : Fits σ x, patchColor (digits h) = i) ∨
  ((¬ ∃ σ : Axis ≃ Axis, Fits σ x) ∧ Safe i x)

private lemma seam_in_band {i : Axis} {z : ℤ} (h : InSeam i z) : InBand i z := by
  unfold InSeam InBand at *
  omega

/-- If every colour is blocked by a seam, the four seams occur in distinct coordinates. -/
private lemma fits_of_blocked {x : Point} (h : ∀ i, ∃ j, InSeam i (x j)) :
    ∃ σ : Axis ≃ Axis, Fits σ x := by
  classical
  choose axis haxis using h
  have hi : Function.Injective axis := by
    intro a b hab
    have ha := seam_in_band (haxis a)
    rw [hab] at ha
    exact close_bands ha (seam_in_band (haxis b)) (by simp)
  exact ⟨Equiv.ofBijective axis ⟨hi, Finite.injective_iff_surjective.mp hi⟩,
    fun i => seam_in_band (haxis i)⟩

private lemma exists_uses (x : Point) : ∃ i, Uses x i := by
  classical
  by_cases h : ∃ σ : Axis ≃ Axis, Fits σ x
  · obtain ⟨σ, hσ⟩ := h
    exact ⟨patchColor (digits hσ), Or.inl ⟨σ, hσ, rfl⟩⟩
  · have hs : ∃ i, Safe i x := by
      by_contra! hb
      have hblocked : ∀ i, ∃ j, InSeam i (x j) := by simpa [Safe] using hb
      exact h (fits_of_blocked hblocked)
    obtain ⟨i, hi⟩ := hs
    exact ⟨i, Or.inr ⟨h, hi⟩⟩

private noncomputable def latticeColor (x : Point) : Axis :=
  (exists_uses x).choose

private lemma latticeColor_uses (x : Point) : Uses x (latticeColor x) :=
  (exists_uses x).choose_spec

private lemma band_axis {σ : Axis ≃ Axis} {x : Point} {i j : Axis}
    (hx : Fits σ x) (h : InBand i (x j)) : σ i = j := by
  obtain ⟨a, ha⟩ := σ.surjective j
  have hb := hx a
  rw [ha] at hb
  have hia := close_bands h hb (by simp)
  simpa [hia] using ha

private lemma fits_transfer {σ : Axis ≃ Axis} {x y : Point} {i j : Axis} (hx : Fits σ x)
    (hxb : InBand i (x j)) (hyb : InBand i (y j)) (heq : ∀ k, k ≠ j → x k = y k) :
    Fits σ y := by
  have hj := band_axis hx hxb
  intro k
  by_cases hk : k = i
  · subst k
    simpa [hj] using hyb
  · have hkj : σ k ≠ j := by
      rw [← hj]
      exact fun h => hk (σ.injective h)
    rw [← heq (σ k) hkj]
    exact hx k

/-- Points of one colour at distance at most two remain in the same block in every axis. -/
private lemma no_forward_cross {x y : Point} {i j : Axis} (hx : Uses x i) (hy : Uses y i)
    (hd : l1Dist x y ≤ 2) : ¬ block i (x j) < block i (y j) := by
  intro hlt
  have hnear := (coord_le x y j).trans hd
  obtain ⟨hl, hr⟩ := crossing_window hnear hlt
  have hxb : InBand i (x j) := ⟨hl.1, by have := hl.2; omega⟩
  have hyb : InBand i (y j) := ⟨by have := hr.1; omega, hr.2⟩
  have hdiff := close_residue_eq (band_residue_range hxb) (band_residue_range hyb) hnear
  have hfar (hs : Safe i x ∨ Safe i y) : 2 ≤ (x j - y j).natAbs := by
    rcases hs with hs | hs
    · have hs' := hs j
      unfold InSeam at hs'
      omega
    · have hs' := hs j
      unfold InSeam at hs'
      omega
  have hsame (hs : Safe i x ∨ Safe i y) : ∀ k, k ≠ j → x k = y k :=
    fun _ hk => other_coords_eq hk hd (hfar hs)
  rcases hx with ⟨σ, hσ, hcσ⟩ | ⟨hnx, hsx⟩
  · rcases hy with ⟨τ, hτ, hcτ⟩ | ⟨hny, hsy⟩
    · have he := fits_unique_close hσ hτ hd
      subst τ
      have hj := band_axis hσ hxb
      have hdx := digit_val hσ i
      have hdy := digit_val hτ i
      rw [hj] at hdx hdy
      exact patch_no_cross hcσ hcτ (by omega) (by omega)
        (by rwa [dist_digits hσ hτ hd])
    · exact hny ⟨σ, fits_transfer hσ hxb hyb (hsame (Or.inr hsy))⟩
  · rcases hy with ⟨τ, hτ, _⟩ | ⟨_, hsy⟩
    · exact hnx ⟨τ, fits_transfer hτ hyb hxb (fun k hk => (hsame (Or.inl hsx) k hk).symm)⟩
    · have hs := hsx j
      have hs' := hsy j
      unfold InSeam at hs hs'
      omega

private lemma block_step {x y : Point} {i : Axis} (hx : latticeColor x = i)
    (hy : latticeColor y = i) (hd : l1Dist x y ≤ 2) (j : Axis) :
    block i (x j) = block i (y j) := by
  have hux := hx ▸ latticeColor_uses x
  have huy := hy ▸ latticeColor_uses y
  exact le_antisymm
    (not_lt.mp (no_forward_cross (j := j) huy hux (by rwa [dist_comm y x])))
    (not_lt.mp (no_forward_cross (j := j) hux huy hd))

private def blockResidue (i : Axis) (z : ℤ) : Fin 24 :=
  ⟨((z - bandStart i - 2) % 24).toNat, by omega⟩

private lemma eq_of_block_residue {i : Axis} {x y : ℤ} (hb : block i x = block i y)
    (hr : blockResidue i x = blockResidue i y) : x = y := by
  have hr' := congrArg Fin.val hr
  change ((x - bandStart i - 2) % 24).toNat = ((y - bandStart i - 2) % 24).toNat at hr'
  have he : (x - bandStart i - 2) % 24 = (y - bandStart i - 2) % 24 := by omega
  have he' := Int.ext_ediv_emod hb he
  omega

private lemma path_bound (N : ℕ) (p : Fin N → Point) (hinj : Function.Injective p)
    (hstep : ∀ (q : ℕ) (hq : q + 1 < N),
      l1Dist (p ⟨q, by omega⟩) (p ⟨q + 1, hq⟩) ≤ 2)
    (hmono : ∀ q r, latticeColor (p q) = latticeColor (p r)) : N ≤ 24 ^ 4 := by
  cases N with
  | zero => exact Nat.zero_le _
  | succ n =>
    let i := latticeColor (p 0)
    have hc (q : Fin (n + 1)) : latticeColor (p q) = i := hmono q 0
    have hb (q : Fin (n + 1)) (j : Axis) : block i (p q j) = block i (p 0 j) := by
      induction q using Fin.induction with
      | zero => rfl
      | succ r ih =>
        have hr : r.val + 1 < n + 1 := by have := r.isLt; omega
        have hstep' : l1Dist (p r.castSucc) (p r.succ) ≤ 2 := hstep r.val hr
        exact (block_step (hc r.castSucc) (hc r.succ) hstep' j).symm.trans ih
    let f (q : Fin (n + 1)) (j : Axis) : Fin 24 := blockResidue i (p q j)
    have hf : Function.Injective f := by
      intro a b hab
      apply hinj
      funext j
      exact eq_of_block_residue ((hb a j).trans (hb b j).symm) (congrFun hab j)
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective f hf

end Proof_S_mo_52825

theorem OMA.solution : type_of% @OMA.S_mo_52825.main := by
  exact ⟨4, by decide, Proof_S_mo_52825.latticeColor, 24 ^ 4, Proof_S_mo_52825.path_bound⟩
