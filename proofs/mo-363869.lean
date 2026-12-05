import OMAStatements.S_mo_363869
import Mathlib

namespace OMA.S_mo_363869

private def matA : Matrix (Fin 3) (Fin 4) ℝ :=
  !![1, 0, 0, -1; 0, 1, 0, -1; 0, 0, 1, -1]

private noncomputable def decodeA (y : Fin 3 → ℝ) : Fin 4 → Fin 2 :=
  if y 2 = 0 ∨ y 0 = y 1 then ![0, 1, 0, 1] else ![0, 0, 1, 1]

private lemma support_ncard_eq_card {d : ℕ} (x : Fin d → ℝ) :
    (Function.support x).ncard =
      ((Finset.univ : Finset (Fin d)).filter (fun i => x i ≠ 0)).card := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext i
  simp [Function.mem_support]

private lemma support_ncard_fin4 (x : Fin 4 → ℝ) :
    (Function.support x).ncard =
      (if x 0 ≠ 0 then 1 else 0) + (if x 1 ≠ 0 then 1 else 0) +
      (if x 2 ≠ 0 then 1 else 0) + (if x 3 ≠ 0 then 1 else 0) := by
  rw [support_ncard_eq_card, Finset.card_filter, Fin.sum_univ_four]

private lemma matA_mulVec (x : Fin 4 → ℝ) :
    matA.mulVec x 0 = x 0 - x 3 ∧
    matA.mulVec x 1 = x 1 - x 3 ∧
    matA.mulVec x 2 = x 2 - x 3 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp [matA, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring

private lemma unique_color_of_pair (x : Fin 4 → ℝ) (f : Fin 4 → Fin 2)
    (i0 i1 : Fin 4)
    (hi0 : x i0 ≠ 0) (hi1 : x i1 ≠ 0)
    (hother : ∀ i : Fin 4, i ≠ i0 → i ≠ i1 → x i = 0)
    (hf0 : f i0 = 0) (hf1 : f i1 = 1) :
    ∀ c : Fin 2, ∃! i : Fin 4, x i ≠ 0 ∧ f i = c := by
  intro c
  fin_cases c
  · refine ⟨i0, ⟨hi0, hf0⟩, ?_⟩
    intro i ⟨hxi, hfi⟩
    by_contra hne
    have hne1 : i ≠ i1 := by
      intro h
      subst h
      rw [hf1] at hfi
      exact absurd hfi (by decide)
    exact hxi (hother i hne hne1)
  · refine ⟨i1, ⟨hi1, hf1⟩, ?_⟩
    intro i ⟨hxi, hfi⟩
    by_contra hne
    have hne0 : i ≠ i0 := by
      intro h
      subst h
      rw [hf0] at hfi
      exact absurd hfi (by decide)
    exact hxi (hother i hne0 hne)

private lemma allowsPartition_matA : AllowsPartition 2 matA := by
  refine ⟨decodeA, ?_⟩
  intro x hx
  rw [ExactlySparse, support_ncard_fin4] at hx
  obtain ⟨hy0, hy1, hy2⟩ := matA_mulVec x
  by_cases h0 : x 0 = 0 <;> by_cases h1 : x 1 = 0 <;>
  by_cases h2 : x 2 = 0 <;> by_cases h3 : x 3 = 0
  · simp [h0, h1, h2, h3] at hx
  · simp [h0, h1, h2, h3] at hx
  · simp [h0, h1, h2, h3] at hx
  · have hdec : decodeA (matA.mulVec x) = ![0, 1, 0, 1] := by
      simp [decodeA, hy0, hy1, h0, h1]
    rw [hdec]
    refine unique_color_of_pair x ![0, 1, 0, 1] 2 3 h2 h3 ?_ (by decide) (by decide)
    intro i hi2 hi3
    fin_cases i <;> simp_all
  · simp [h0, h1, h2, h3] at hx
  · have hdec : decodeA (matA.mulVec x) = ![0, 0, 1, 1] := by
      have hcond : ¬ (matA.mulVec x 2 = 0 ∨ matA.mulVec x 0 = matA.mulVec x 1) := by
        rw [hy0, hy1, hy2, h0, h2]
        exact not_or.mpr ⟨fun h => h3 (by linarith), fun h => h1 (by linarith)⟩
      simp [decodeA, hcond]
    rw [hdec]
    refine unique_color_of_pair x ![0, 0, 1, 1] 1 3 h1 h3 ?_ (by decide) (by decide)
    intro i hi1 hi3
    fin_cases i <;> simp_all
  · have hdec : decodeA (matA.mulVec x) = ![0, 0, 1, 1] := by
      have hcond : ¬ (matA.mulVec x 2 = 0 ∨ matA.mulVec x 0 = matA.mulVec x 1) := by
        rw [hy0, hy1, hy2, h0, h3]
        exact not_or.mpr ⟨fun h => h2 (by linarith), fun h => h1 (by linarith)⟩
      simp [decodeA, hcond]
    rw [hdec]
    refine unique_color_of_pair x ![0, 0, 1, 1] 1 2 h1 h2 ?_ (by decide) (by decide)
    intro i hi1 hi2
    fin_cases i <;> simp_all
  · simp [h0, h1, h2, h3] at hx
  · simp [h0, h1, h2, h3] at hx
  · have hdec : decodeA (matA.mulVec x) = ![0, 0, 1, 1] := by
      have hcond : ¬ (matA.mulVec x 2 = 0 ∨ matA.mulVec x 0 = matA.mulVec x 1) := by
        rw [hy0, hy1, hy2, h1, h2]
        exact not_or.mpr ⟨fun h => h3 (by linarith), fun h => h0 (by linarith)⟩
      simp [decodeA, hcond]
    rw [hdec]
    refine unique_color_of_pair x ![0, 0, 1, 1] 0 3 h0 h3 ?_ (by decide) (by decide)
    intro i hi0 hi3
    fin_cases i <;> simp_all
  · have hdec : decodeA (matA.mulVec x) = ![0, 0, 1, 1] := by
      have hcond : ¬ (matA.mulVec x 2 = 0 ∨ matA.mulVec x 0 = matA.mulVec x 1) := by
        rw [hy0, hy1, hy2, h1, h3]
        exact not_or.mpr ⟨fun h => h2 (by linarith), fun h => h0 (by linarith)⟩
      simp [decodeA, hcond]
    rw [hdec]
    refine unique_color_of_pair x ![0, 0, 1, 1] 0 2 h0 h2 ?_ (by decide) (by decide)
    intro i hi0 hi2
    fin_cases i <;> simp_all
  · simp [h0, h1, h2, h3] at hx
  · have hdec : decodeA (matA.mulVec x) = ![0, 1, 0, 1] := by
      simp [decodeA, hy2, h2, h3]
    rw [hdec]
    refine unique_color_of_pair x ![0, 1, 0, 1] 0 1 h0 h1 ?_ (by decide) (by decide)
    intro i hi0 hi1
    fin_cases i <;> simp_all
  · simp [h0, h1, h2, h3] at hx
  · simp [h0, h1, h2, h3] at hx
  · simp [h0, h1, h2, h3] at hx

private lemma pair_sparse (x : Fin 4 → ℝ) (i j : Fin 4) (hij : i ≠ j)
    (hi : x i ≠ 0) (hj : x j ≠ 0) (hother : ∀ k : Fin 4, k ≠ i → k ≠ j → x k = 0) :
    ExactlySparse 2 x := by
  rw [ExactlySparse, support_ncard_eq_card]
  have hfilt : (Finset.univ.filter (fun k : Fin 4 => x k ≠ 0)) = {i, j} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hxk
      by_contra h
      have h' := not_or.mp h
      exact hxk (hother k h'.1 h'.2)
    · rintro (rfl | rfl) <;> assumption
  rw [hfilt, Finset.card_pair hij]

private lemma exists_sparse_diff (v : Fin 4 → ℝ) (hv : v ≠ 0) :
    ∃ x y : Fin 4 → ℝ, ExactlySparse 2 x ∧ ExactlySparse 2 y ∧ x ≠ y ∧ x - y = v := by
  set s : Finset (Fin 4) := Finset.univ.filter (fun i => v i ≠ 0)
  have hs_ne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hv
    ext i
    have hi : i ∉ s := by rw [h]; exact Finset.notMem_empty i
    simp [s] at hi
    exact hi
  have hs_pos : 1 ≤ s.card := Finset.one_le_card.mpr hs_ne
  have hs_le : s.card ≤ 4 := by
    simpa using s.card_le_univ
  have hcard : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 := by omega
  rcases hcard with hc1 | hc2 | hc3 | hc4
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
    have hva : v a ≠ 0 := by
      have : a ∈ s := by rw [ha]; simp
      exact (Finset.mem_filter.mp this).2
    let b : Fin 4 := if a = 0 then 1 else 0
    have hab : a ≠ b := by
      dsimp [b]
      split_ifs with h <;> simp [h]
    let t : ℝ := if v a = -1 then 2 else 1
    have ht0 : t ≠ 0 := by
      dsimp [t]
      split_ifs <;> norm_num
    have hvt0 : v a + t ≠ 0 := by
      dsimp [t]
      split_ifs with h
      · linarith
      · intro heq; exact h (by linarith)
    let x : Fin 4 → ℝ := fun i => if i = a then v a + t else if i = b then 1 else 0
    let y : Fin 4 → ℝ := fun i => if i = a then t else if i = b then 1 else 0
    refine ⟨x, y, ?_, ?_, ?_, ?_⟩
    · refine pair_sparse x a b hab ?_ ?_ ?_
      · simp [x, hvt0]
      · simp [x, hab.symm]
      · intro k hka hkb; simp [x, hka, hkb]
    · refine pair_sparse y a b hab ?_ ?_ ?_
      · simp [y, ht0]
      · simp [y, hab.symm]
      · intro k hka hkb; simp [y, hka, hkb]
    · intro hxy
      have h1 : x a = y a := congrFun hxy a
      simp [x, y] at h1
      exact hva h1
    · ext i
      by_cases hia : i = a
      · subst hia; simp [x, y]
      · have hvi : v i = 0 := by
          have : i ∉ s := by rw [ha]; simp [hia]
          simpa [s] using this
        by_cases hib : i = b
        · subst hib; simp [x, y, hia, hvi]
        · simp [x, y, hia, hib, hvi]
  · obtain ⟨a, b, hab, hsab⟩ := Finset.card_eq_two.mp hc2
    have hva : v a ≠ 0 := by
      have : a ∈ s := by rw [hsab]; simp
      exact (Finset.mem_filter.mp this).2
    have hvb : v b ≠ 0 := by
      have : b ∈ s := by rw [hsab]; simp
      exact (Finset.mem_filter.mp this).2
    have hlt : s.card < (Finset.univ : Finset (Fin 4)).card := by simp [hc2]
    obtain ⟨c, -, hcs⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hca : c ≠ a := by
      intro h; subst h; exact hcs (by rw [hsab]; simp)
    have hcb : c ≠ b := by
      intro h; subst h; exact hcs (by rw [hsab]; simp)
    let x : Fin 4 → ℝ := fun i => if i = a then v a else if i = c then 1 else 0
    let y : Fin 4 → ℝ := fun i => if i = b then -v b else if i = c then 1 else 0
    refine ⟨x, y, ?_, ?_, ?_, ?_⟩
    · refine pair_sparse x a c hca.symm ?_ ?_ ?_
      · simp [x, hva]
      · simp [x, hca]
      · intro k hka hkc; simp [x, hka, hkc]
    · refine pair_sparse y b c hcb.symm ?_ ?_ ?_
      · simp [y, hvb]
      · simp [y, hcb]
      · intro k hkb hkc; simp [y, hkb, hkc]
    · intro hxy
      have h1 : x a = y a := congrFun hxy a
      simp [x, y, hab, hca.symm] at h1
      exact hva h1
    · ext i
      by_cases hia : i = a
      · subst hia; simp [x, y, hab, hca.symm]
      · by_cases hib : i = b
        · subst hib; simp [x, y, hia, hcb.symm]
        · have hvi : v i = 0 := by
            have : i ∉ s := by rw [hsab]; simp [hia, hib]
            simpa [s] using this
          by_cases hic : i = c
          · subst hic; simp [x, y, hia, hib, hvi]
          · simp [x, y, hia, hib, hic, hvi]
  · obtain ⟨a, b, c, hab, hac, hbc, hsabc⟩ := Finset.card_eq_three.mp hc3
    have hva : v a ≠ 0 := by
      have : a ∈ s := by rw [hsabc]; simp
      exact (Finset.mem_filter.mp this).2
    have hvc : v c ≠ 0 := by
      have : c ∈ s := by rw [hsabc]; simp
      exact (Finset.mem_filter.mp this).2
    let t : ℝ := if v b = -1 then 2 else 1
    have ht0 : t ≠ 0 := by
      dsimp [t]
      split_ifs <;> norm_num
    have hvt0 : v b + t ≠ 0 := by
      dsimp [t]
      split_ifs with h
      · linarith
      · intro heq; exact h (by linarith)
    let x : Fin 4 → ℝ := fun i => if i = a then v a else if i = b then v b + t else 0
    let y : Fin 4 → ℝ := fun i => if i = b then t else if i = c then -v c else 0
    refine ⟨x, y, ?_, ?_, ?_, ?_⟩
    · refine pair_sparse x a b hab ?_ ?_ ?_
      · simp [x, hva]
      · simp [x, hab.symm, hvt0]
      · intro k hka hkb; simp [x, hka, hkb]
    · refine pair_sparse y b c hbc ?_ ?_ ?_
      · simp [y, ht0]
      · simp [y, hbc.symm, hvc]
      · intro k hkb hkc; simp [y, hkb, hkc]
    · intro hxy
      have h1 : x a = y a := congrFun hxy a
      simp [x, y, hab, hac] at h1
      exact hva h1
    · ext i
      by_cases hia : i = a
      · subst hia; simp [x, y, hab, hac]
      · by_cases hib : i = b
        · subst hib; simp [x, y, hia]
        · by_cases hic : i = c
          · subst hic; simp [x, y, hia, hib]
          · have hvi : v i = 0 := by
              have : i ∉ s := by rw [hsabc]; simp [hia, hib, hic]
              simpa [s] using this
            simp [x, y, hia, hib, hic, hvi]
  · have hs_univ : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hc4)
    have hvall : ∀ i : Fin 4, v i ≠ 0 := by
      intro i
      have : i ∈ s := by rw [hs_univ]; exact Finset.mem_univ i
      exact (Finset.mem_filter.mp this).2
    let x : Fin 4 → ℝ := ![v 0, v 1, 0, 0]
    let y : Fin 4 → ℝ := ![0, 0, -v 2, -v 3]
    refine ⟨x, y, ?_, ?_, ?_, ?_⟩
    · refine pair_sparse x 0 1 (by decide) ?_ ?_ ?_
      · simp [x, hvall 0]
      · simp [x, hvall 1]
      · intro k hk0 hk1; fin_cases k <;> simp_all [x]
    · refine pair_sparse y 2 3 (by decide) ?_ ?_ ?_
      · simp [y, hvall 2]
      · simp [y, hvall 3]
      · intro k hk2 hk3; fin_cases k <;> simp_all [y]
    · intro hxy
      have h1 : x 0 = y 0 := congrFun hxy 0
      simp [x, y] at h1
      exact hvall 0 h1
    · ext i
      fin_cases i <;> simp [x, y]

private lemma not_allowsRecovery (r : ℕ) (hr : r ≤ 3) (B : Matrix (Fin r) (Fin 4) ℝ) :
    ¬ AllowsRecovery 2 B := by
  intro hrec
  have hnotinj : ¬ Function.Injective B.mulVecLin := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hle
    omega
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨u, w, hBuw, hne⟩ := hnotinj
  have hv0 : u - w ≠ 0 := sub_ne_zero.mpr hne
  have hBv : B.mulVec (u - w) = 0 := by
    calc
      B.mulVec (u - w) = B.mulVecLin (u - w) := rfl
      _ = B.mulVecLin u - B.mulVecLin w := map_sub B.mulVecLin u w
      _ = 0 := sub_eq_zero.mpr hBuw
  obtain ⟨x, y, hx, hy, hxy, hdiff⟩ := exists_sparse_diff (u - w) hv0
  have hBxy : B.mulVec x = B.mulVec y := by
    apply sub_eq_zero.mp
    calc
      B.mulVec x - B.mulVec y = B.mulVecLin x - B.mulVecLin y := rfl
      _ = B.mulVecLin (x - y) := (map_sub B.mulVecLin x y).symm
      _ = B.mulVec (u - w) := by rw [hdiff]; rfl
      _ = 0 := hBv
  exact hxy (hrec hx hy hBxy)

end OMA.S_mo_363869

theorem OMA.solution : type_of% @OMA.S_mo_363869.main := by
  refine ⟨2, 4, 3, by omega, by omega, by omega,
    ⟨OMA.S_mo_363869.matA, OMA.S_mo_363869.allowsPartition_matA⟩,
    OMA.S_mo_363869.not_allowsRecovery⟩
