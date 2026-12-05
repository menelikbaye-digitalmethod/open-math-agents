import OMAStatements.S_oeis_a026836
import Mathlib

open OMA.S_oeis_a026836

namespace OMA.S_oeis_a026836.Proof

/-- Distinct partitions of `n` represented as finsets of positive integers summing to `n`. -/
private def D (n : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 n).powerset.filter (fun S => S.sum id = n)

private lemma T_eq_card_D (n k : ℕ) :
    T n k = ((D n).filter (fun S => S.sup id = k)).card := by
  unfold T D
  refine Finset.card_nbij'
    (fun P => P.parts.toFinset)
    (fun S =>
      if h : S ⊆ Finset.Icc 1 n ∧ S.sum id = n then
        ⟨S.val,
          fun hi => (Finset.mem_Icc.mp (h.1 hi)).1,
          by
            have h2 : (S.val.map id).sum = n := h.2
            rwa [Multiset.map_id] at h2⟩
      else Nat.Partition.indiscrete n)
    ?_ ?_ ?_ ?_
  · intro P hP
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset] at hP ⊢
    refine ⟨⟨?_, ?_⟩, hP.2⟩
    · intro x hx
      rw [Multiset.mem_toFinset] at hx
      exact Finset.mem_Icc.mpr ⟨P.parts_pos hx, P.le_of_mem_parts hx⟩
    · have heq : P.parts.toFinset.val = P.parts := Multiset.dedup_eq_self.mpr hP.1
      change (P.parts.toFinset.val.map id).sum = n
      rw [heq, Multiset.map_id, P.parts_sum]
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset] at hS ⊢
    rw [dif_pos hS.1]
    have hto : (S.val).toFinset = S := by
      ext x; simp
    exact ⟨S.nodup, by rw [hto]; exact hS.2⟩
  · intro P hP
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hP
    dsimp only
    have hcond : P.parts.toFinset ⊆ Finset.Icc 1 n ∧ P.parts.toFinset.sum id = n := by
      refine ⟨fun x hx => ?_, ?_⟩
      · rw [Multiset.mem_toFinset] at hx
        exact Finset.mem_Icc.mpr ⟨P.parts_pos hx, P.le_of_mem_parts hx⟩
      · have heq : P.parts.toFinset.val = P.parts := Multiset.dedup_eq_self.mpr hP.1
        change (P.parts.toFinset.val.map id).sum = n
        rw [heq, Multiset.map_id, P.parts_sum]
    rw [dif_pos hcond]
    apply Nat.Partition.ext
    exact Multiset.dedup_eq_self.mpr hP.1
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS
    dsimp only
    rw [dif_pos hS.1]
    ext x; simp

private lemma sum_T_eq_sum_D {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (n - k) * (T n k : ℤ)) =
    ∑ S ∈ D n, (-1 : ℤ) ^ (n - S.sup id) := by
  have hmaps : ∀ S ∈ D n, S.sup id ∈ Finset.Icc 1 n := by
    intro S hS
    simp only [D, Finset.mem_filter, Finset.mem_powerset] at hS
    have hne : S.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.sum_empty] at hS
      omega
    obtain ⟨x, hx, hsup⟩ := Finset.exists_mem_eq_sup S hne id
    rw [hsup]
    exact hS.1 hx
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hconst : ∀ S ∈ (D n).filter (fun S => S.sup id = k),
      (-1 : ℤ) ^ (n - S.sup id) = (-1 : ℤ) ^ (n - k) :=
    fun S hS => by rw [(Finset.mem_filter.mp hS).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm, T_eq_card_D]

/-- Length of the top consecutive run ending at `m` inside `S`. -/
private def slopeAux (S : Finset ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if k + 1 ∈ S then 1 + slopeAux S k else 0

private lemma slopeAux_le (S : Finset ℕ) (m : ℕ) : slopeAux S m ≤ m := by
  induction m with
  | zero => simp [slopeAux]
  | succ k ih =>
    unfold slopeAux
    split_ifs <;> omega

private lemma slopeAux_pos {S : Finset ℕ} {m : ℕ} (hm : 1 ≤ m) (hmem : m ∈ S) :
    1 ≤ slopeAux S m := by
  cases m with
  | zero => omega
  | succ k => simp [slopeAux, hmem]

private lemma mem_of_slopeAux {S : Finset ℕ} {m : ℕ} :
    ∀ x : ℕ, m + 1 - slopeAux S m ≤ x → x ≤ m → x ∈ S := by
  induction m with
  | zero => intro x h1 h2; simp [slopeAux] at h1; omega
  | succ k ih =>
    intro x h1 h2
    unfold slopeAux at h1
    split_ifs at h1 with hk
    · by_cases hx : x = k + 1
      · subst hx; exact hk
      · exact ih x (by omega) (by omega)
    · omega

private lemma notMem_sub_slopeAux {S : Finset ℕ} (h0 : 0 ∉ S) (m : ℕ) :
    m - slopeAux S m ∉ S := by
  induction m with
  | zero => simp [slopeAux, h0]
  | succ k ih =>
    unfold slopeAux
    split_ifs with hk
    · have heq : k + 1 - (1 + slopeAux S k) = k - slopeAux S k := by omega
      rw [heq]; exact ih
    · simp [hk]

private lemma slopeAux_eq_of_run {S : Finset ℕ} {m t : ℕ} (ht : t ≤ m)
    (hrun : ∀ x, m + 1 - t ≤ x → x ≤ m → x ∈ S) (hgap : m - t ∉ S) :
    slopeAux S m = t := by
  induction t generalizing m with
  | zero =>
    cases m with
    | zero => rfl
    | succ k =>
      simp only [Nat.sub_zero] at hgap
      simp [slopeAux, hgap]
  | succ r ih =>
    cases m with
    | zero => omega
    | succ k =>
      have hk : k + 1 ∈ S := hrun (k + 1) (by omega) le_rfl
      unfold slopeAux
      rw [if_pos hk]
      have hih := ih (m := k) (by omega) (fun x hx1 hx2 => hrun x (by omega) (by omega))
        (by simpa [show k + 1 - (r + 1) = k - r by omega] using hgap)
      omega

private lemma sum_Icc_eq (a b : ℕ) (hab : a ≤ b) :
    2 * (Finset.Icc a b).sum id = (b + 1 - a) * (a + b) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; simp
  | succ k ih =>
    by_cases hak : a = k + 1
    · subst hak; simp; ring
    · have hle : a ≤ k := by omega
      have hsplit : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc a k := by simp
      rw [hsplit, Finset.sum_insert hnot, mul_add, ih hle]
      have hsub : k + 1 + 1 - a = (k + 1 - a) + 1 := by omega
      rw [hsub]
      dsimp only [id]
      zify [hle, show a ≤ k + 1 by omega]
      ring

private def isFixed (S : Finset ℕ) : Prop :=
  (∃ t : ℕ, 1 ≤ t ∧ S = Finset.Icc t (2 * t - 1)) ∨
  (∃ t : ℕ, 1 ≤ t ∧ S = Finset.Icc (t + 1) (2 * t))

private lemma isFixed_iff_params {S : Finset ℕ} (hne : S.Nonempty) (hpos : ∀ x ∈ S, 1 ≤ x) :
    let s := S.min' hne
    let M := S.max' hne
    let t := slopeAux S M
    isFixed S ↔ (s = t ∧ M = 2 * t - 1) ∨ (s = t + 1 ∧ M = 2 * t) := by
  intro s M t
  have h0not : 0 ∉ S := fun h0 => by have := hpos 0 h0; omega
  have hM_mem : M ∈ S := Finset.max'_mem S hne
  have hs_mem : s ∈ S := Finset.min'_mem S hne
  have hs_pos : 1 ≤ s := hpos s hs_mem
  have hM_pos : 1 ≤ M := hpos M hM_mem
  have ht_pos : 1 ≤ t := slopeAux_pos hM_pos hM_mem
  have ht_le : t ≤ M := slopeAux_le S M
  have hrun : ∀ x, M + 1 - t ≤ x → x ≤ M → x ∈ S := mem_of_slopeAux
  have hgap : M - t ∉ S := notMem_sub_slopeAux h0not M
  have hs_le : s ≤ M + 1 - t := Finset.min'_le S _ (hrun (M + 1 - t) le_rfl (by omega))
  constructor
  · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    · have hMeq : M = 2 * r - 1 := by
        apply le_antisymm
        · exact Finset.max'_le _ _ _ fun x hx => (Finset.mem_Icc.mp hx).2
        · exact Finset.le_max' _ _ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      have hseq : s = r := by
        apply le_antisymm
        · exact Finset.min'_le _ _ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
        · exact Finset.le_min' _ _ _ fun x hx => (Finset.mem_Icc.mp hx).1
      have hteq : t = r := by
        dsimp only [t]; rw [hMeq]
        refine slopeAux_eq_of_run (by omega) ?_ ?_
        · intro x hx1 hx2; exact Finset.mem_Icc.mpr ⟨by omega, hx2⟩
        · simp [Finset.mem_Icc]; omega
      left; exact ⟨by omega, by omega⟩
    · have hMeq : M = 2 * r := by
        apply le_antisymm
        · exact Finset.max'_le _ _ _ fun x hx => (Finset.mem_Icc.mp hx).2
        · exact Finset.le_max' _ _ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      have hseq : s = r + 1 := by
        apply le_antisymm
        · exact Finset.min'_le _ _ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
        · exact Finset.le_min' _ _ _ fun x hx => (Finset.mem_Icc.mp hx).1
      have hteq : t = r := by
        dsimp only [t]; rw [hMeq]
        refine slopeAux_eq_of_run (by omega) ?_ ?_
        · intro x hx1 hx2; exact Finset.mem_Icc.mpr ⟨by omega, hx2⟩
        · simp [Finset.mem_Icc]; omega
      right; exact ⟨by omega, by omega⟩
  · rintro (⟨hst, hMt⟩ | ⟨hst, hMt⟩)
    · left
      refine ⟨t, ht_pos, ?_⟩
      ext x
      simp only [Finset.mem_Icc]
      constructor
      · intro hx
        have h1 : s ≤ x := Finset.min'_le S x hx
        have h2 : x ≤ M := Finset.le_max' S x hx
        omega
      · intro ⟨h1, h2⟩
        exact hrun x (by omega) (by omega)
    · right
      refine ⟨t, ht_pos, ?_⟩
      ext x
      simp only [Finset.mem_Icc]
      constructor
      · intro hx
        have h1 : s ≤ x := Finset.min'_le S x hx
        have h2 : x ≤ M := Finset.le_max' S x hx
        omega
      · intro ⟨h1, h2⟩
        exact hrun x (by omega) (by omega)

/-- Franklin's involution on nonempty finsets of positive integers. -/
private def franklin (S : Finset ℕ) : Finset ℕ :=
  if hne : S.Nonempty then
    let s := S.min' hne
    let M := S.max' hne
    let t := slopeAux S M
    if (s = t ∧ M = 2 * t - 1) ∨ (s = t + 1 ∧ M = 2 * t) then S
    else if s ≤ t then
      (S.erase s).image (fun x => if M + 1 - s ≤ x then x + 1 else x)
    else
      insert t (S.image (fun x => if M + 1 - t ≤ x then x - 1 else x))
  else S

private lemma franklin_of_fixed {S : Finset ℕ} (hne : S.Nonempty)
    (hfix : (S.min' hne = slopeAux S (S.max' hne) ∧ S.max' hne = 2 * slopeAux S (S.max' hne) - 1) ∨
            (S.min' hne = slopeAux S (S.max' hne) + 1 ∧ S.max' hne = 2 * slopeAux S (S.max' hne))) :
    franklin S = S := by
  unfold franklin; rw [dif_pos hne]; dsimp only; rw [if_pos hfix]

private lemma franklin_of_gt {S : Finset ℕ} (hne : S.Nonempty)
    (hfix : ¬ ((S.min' hne = slopeAux S (S.max' hne) ∧ S.max' hne = 2 * slopeAux S (S.max' hne) - 1) ∨
               (S.min' hne = slopeAux S (S.max' hne) + 1 ∧ S.max' hne = 2 * slopeAux S (S.max' hne))))
    (hgt : ¬ S.min' hne ≤ slopeAux S (S.max' hne)) :
    franklin S = insert (slopeAux S (S.max' hne))
      (S.image (fun x => if S.max' hne + 1 - slopeAux S (S.max' hne) ≤ x then x - 1 else x)) := by
  unfold franklin; rw [dif_pos hne]; dsimp only; rw [if_neg hfix, if_neg hgt]

private lemma franklin_case2 {n : ℕ} (hn : 1 ≤ n) {S : Finset ℕ} (hS : S ∈ D n)
    (hne : S.Nonempty)
    (hfix : ¬ ((S.min' hne = slopeAux S (S.max' hne) ∧ S.max' hne = 2 * slopeAux S (S.max' hne) - 1) ∨
               (S.min' hne = slopeAux S (S.max' hne) + 1 ∧ S.max' hne = 2 * slopeAux S (S.max' hne))))
    (hst : ¬ S.min' hne ≤ slopeAux S (S.max' hne)) :
    franklin S ∈ D n ∧
    franklin (franklin S) = S ∧
    (¬ isFixed S → (-1 : ℤ) ^ (n - (franklin S).sup id) = -((-1 : ℤ) ^ (n - S.sup id))) := by
  have hS_sub : S ⊆ Finset.Icc 1 n := (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
  have hS_sum : S.sum id = n := (Finset.mem_filter.mp hS).2
  have hpos : ∀ x ∈ S, 1 ≤ x := fun x hx => (Finset.mem_Icc.mp (hS_sub hx)).1
  have h0not : 0 ∉ S := fun h0 => by have := hpos 0 h0; omega
  set s := S.min' hne
  set M := S.max' hne
  set t := slopeAux S M
  have hs_mem : s ∈ S := Finset.min'_mem S hne
  have hM_mem : M ∈ S := Finset.max'_mem S hne
  have hs_pos : 1 ≤ s := hpos s hs_mem
  have hM_pos : 1 ≤ M := hpos M hM_mem
  have ht_pos : 1 ≤ t := slopeAux_pos hM_pos hM_mem
  have ht_le : t ≤ M := slopeAux_le S M
  have hrun : ∀ x, M + 1 - t ≤ x → x ≤ M → x ∈ S := mem_of_slopeAux
  have hgap : M - t ∉ S := notMem_sub_slopeAux h0not M
  have hs_le_run : s ≤ M + 1 - t := Finset.min'_le S _ (hrun (M + 1 - t) le_rfl (by omega))
  have hsup_eq : S.sup id = M := by
    apply le_antisymm
    · exact Finset.sup_le fun x hx => Finset.le_max' S x hx
    · exact Finset.le_sup (f := id) hM_mem
  have hnotB : ¬ (s = t + 1 ∧ M = 2 * t) := fun h => hfix (Or.inr h)
  have hlt_cut : t + 1 < M + 1 - t := by
    by_contra hge
    have h1 : s = t + 1 := by omega
    have h2 : M = 2 * t := by omega
    exact hnotB ⟨h1, h2⟩
  set f2 : ℕ → ℕ := fun x => if M + 1 - t ≤ x then x - 1 else x
  have hf2_inj : Set.InjOn f2 (S : Set ℕ) := by
    intro x hx y hy hxy
    have hxS : x ∈ S := Finset.mem_coe.mp hx
    have hyS : y ∈ S := Finset.mem_coe.mp hy
    have hxne : x ≠ M - t := fun h => hgap (h ▸ hxS)
    have hyne : y ≠ M - t := fun h => hgap (h ▸ hyS)
    dsimp only [f2] at hxy
    split_ifs at hxy <;> omega
  set S' := insert t (S.image f2)
  have hfS : franklin S = S' := franklin_of_gt hne hfix hst
  have ht_not_im : t ∉ S.image f2 := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨x, hxS, hfx⟩
    have hxge : s ≤ x := Finset.min'_le S x hxS
    dsimp only [f2] at hfx
    split_ifs at hfx <;> omega
  have hne' : S'.Nonempty := ⟨t, Finset.mem_insert_self t _⟩
  have hS'_sum : S'.sum id = n := by
    rw [Finset.sum_insert ht_not_im, Finset.sum_image hf2_inj]
    have hrew : ∀ x ∈ S, id (f2 x) + (if M + 1 - t ≤ x then 1 else 0) = id x := by
      intro x hxS; dsimp only [id, f2]; have := hpos x hxS; split_ifs <;> omega
    have hsum_add : (∑ x ∈ S, id (f2 x)) + (∑ x ∈ S, if M + 1 - t ≤ x then 1 else 0) = n := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hrew, hS_sum]
    have hfilt : S.filter (fun x => M + 1 - t ≤ x) = Finset.Icc (M + 1 - t) M := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hxS, hge⟩; exact ⟨hge, Finset.le_max' S x hxS⟩
      · rintro ⟨h1, h2⟩; exact ⟨hrun x h1 h2, h1⟩
    rw [Finset.sum_boole, Nat.cast_id, hfilt, Nat.card_Icc] at hsum_add
    dsimp only [id] at hsum_add ⊢
    omega
  have hS'_sub : S' ⊆ Finset.Icc 1 n := by
    intro y hy
    have h1 : 1 ≤ y := by
      rcases Finset.mem_insert.mp hy with rfl | him
      · exact ht_pos
      · rcases Finset.mem_image.mp him with ⟨x, hxS, rfl⟩
        have := hpos x hxS
        dsimp only [f2]; split_ifs <;> omega
    have h2 : y ≤ n := by
      rw [← hS'_sum]
      exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hy
    exact Finset.mem_Icc.mpr ⟨h1, h2⟩
  have hS'_mem : S' ∈ D n := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS'_sub, hS'_sum⟩
  have hM' : S'.max' hne' = M - 1 := by
    apply le_antisymm
    · refine Finset.max'_le _ _ _ fun y hy => ?_
      rcases Finset.mem_insert.mp hy with rfl | him
      · omega
      · rcases Finset.mem_image.mp him with ⟨x, hxS, rfl⟩
        have hxle : x ≤ M := Finset.le_max' S x hxS
        have hxne : x ≠ M - t := fun h => hgap (h ▸ hxS)
        dsimp only [f2]; split_ifs <;> omega
    · have hfM : f2 M = M - 1 := by dsimp only [f2]; rw [if_pos (by omega)]
      exact hfM ▸ Finset.le_max' S' (f2 M) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f2 hM_mem))
  have hsup' : S'.sup id = M - 1 := by
    apply le_antisymm
    · exact Finset.sup_le fun y hy => (Finset.le_max' S' y hy).trans_eq hM'
    · exact hM' ▸ Finset.le_sup (f := id) (Finset.max'_mem S' hne')
  have hs' : S'.min' hne' = t := by
    apply le_antisymm
    · exact Finset.min'_le S' t (Finset.mem_insert_self t _)
    · refine Finset.le_min' S' hne' _ fun y hy => ?_
      rcases Finset.mem_insert.mp hy with rfl | him
      · exact le_rfl
      · rcases Finset.mem_image.mp him with ⟨x, hxS, rfl⟩
        have hxge : s ≤ x := Finset.min'_le S x hxS
        dsimp only [f2]; split_ifs <;> omega
  have ht'_ge : t ≤ slopeAux S' (M - 1) := by
    have hrun' : ∀ j : ℕ, j ≤ t → j ≤ slopeAux S' (M - 1) := by
      intro j hj
      have hmem_run : ∀ x, M - 1 + 1 - t ≤ x → x ≤ M - 1 → x ∈ S' := by
        intro x hx1 hx2
        have hx1S : x + 1 ∈ S := hrun (x + 1) (by omega) (by omega)
        have hfx : f2 (x + 1) = x := by dsimp only [f2]; rw [if_pos (by omega)]; omega
        exact Finset.mem_insert_of_mem (hfx ▸ Finset.mem_image_of_mem f2 hx1S)
      by_contra hlt
      have h0' : 0 ∉ S' := fun h0 => by have := (Finset.mem_Icc.mp (hS'_sub h0)).1; omega
      have hgap' : (M - 1) - slopeAux S' (M - 1) ∉ S' := notMem_sub_slopeAux h0' (M - 1)
      exact hgap' (hmem_run ((M - 1) - slopeAux S' (M - 1)) (by omega) (by omega))
    exact hrun' t le_rfl
  have hnotfix' : ¬ ((S'.min' hne' = slopeAux S' (S'.max' hne') ∧
      S'.max' hne' = 2 * slopeAux S' (S'.max' hne') - 1) ∨
      (S'.min' hne' = slopeAux S' (S'.max' hne') + 1 ∧
      S'.max' hne' = 2 * slopeAux S' (S'.max' hne'))) := by
    rw [hM', hs']
    rintro (⟨h1, h2⟩ | ⟨h1, _⟩) <;> omega
  have hinv : franklin S' = S := by
    unfold franklin
    rw [dif_pos hne']; dsimp only
    rw [if_neg hnotfix', hM', hs', if_pos ht'_ge]
    have her : S'.erase t = S.image f2 := Finset.erase_insert ht_not_im
    rw [her]
    ext z
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨x, hxS, rfl⟩, rfl⟩
      have hxne : x ≠ M - t := fun h => hgap (h ▸ hxS)
      have hcancel : (if M - 1 + 1 - t ≤ f2 x then f2 x + 1 else f2 x) = x := by
        dsimp only [f2]; have := hpos x hxS; split_ifs <;> omega
      rw [hcancel]; exact hxS
    · intro hzS
      have hzne : z ≠ M - t := fun h => hgap (h ▸ hzS)
      refine ⟨f2 z, ⟨z, hzS, rfl⟩, ?_⟩
      dsimp only [f2]; have := hpos z hzS; split_ifs <;> omega
  refine ⟨hfS ▸ hS'_mem, by rw [hfS, hinv], fun _ => ?_⟩
  rw [hfS, hsup', hsup_eq]
  have hMle : M ≤ n := (Finset.mem_Icc.mp (hS_sub hM_mem)).2
  have hsub : n - (M - 1) = (n - M) + 1 := by omega
  rw [hsub, pow_succ]
  ring

private lemma franklin_props {n : ℕ} (hn : 1 ≤ n) {S : Finset ℕ} (hS : S ∈ D n) :
    franklin S ∈ D n ∧
    franklin (franklin S) = S ∧
    (¬ isFixed S → (-1 : ℤ) ^ (n - (franklin S).sup id) = -((-1 : ℤ) ^ (n - S.sup id))) := by
  have hS_sub : S ⊆ Finset.Icc 1 n := (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
  have hS_sum : S.sum id = n := (Finset.mem_filter.mp hS).2
  have hpos : ∀ x ∈ S, 1 ≤ x := fun x hx => (Finset.mem_Icc.mp (hS_sub hx)).1
  have h0not : 0 ∉ S := fun h0 => by have := hpos 0 h0; omega
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hS_sum; omega
  set s := S.min' hne
  set M := S.max' hne
  set t := slopeAux S M
  have hs_mem : s ∈ S := Finset.min'_mem S hne
  have hM_mem : M ∈ S := Finset.max'_mem S hne
  have hs_pos : 1 ≤ s := hpos s hs_mem
  have hM_pos : 1 ≤ M := hpos M hM_mem
  have ht_pos : 1 ≤ t := slopeAux_pos hM_pos hM_mem
  have ht_le : t ≤ M := slopeAux_le S M
  have hrun : ∀ x, M + 1 - t ≤ x → x ≤ M → x ∈ S := mem_of_slopeAux
  have hgap : M - t ∉ S := notMem_sub_slopeAux h0not M
  have hs_le_run : s ≤ M + 1 - t := Finset.min'_le S _ (hrun (M + 1 - t) le_rfl (by omega))
  have hsup_eq : S.sup id = M := by
    apply le_antisymm
    · exact Finset.sup_le fun x hx => Finset.le_max' S x hx
    · exact Finset.le_sup (f := id) hM_mem
  have hfix_iff := isFixed_iff_params hne hpos
  by_cases hfix : (s = t ∧ M = 2 * t - 1) ∨ (s = t + 1 ∧ M = 2 * t)
  · have hfS : franklin S = S := by
      unfold franklin; rw [dif_pos hne]; dsimp only; rw [if_pos hfix]
    refine ⟨by rw [hfS]; exact hS, by rw [hfS, hfS], fun hnf => absurd (hfix_iff.mpr hfix) hnf⟩
  · -- Non-fixed case
    have hnotA : ¬ (s = t ∧ M = 2 * t - 1) := fun h => hfix (Or.inl h)
    have hnotB : ¬ (s = t + 1 ∧ M = 2 * t) := fun h => hfix (Or.inr h)
    by_cases hst : s ≤ t
    · -- Case 1: s ≤ t
      have hs_lt_cut : s < M + 1 - s := by
        by_contra hge
        have h1 : s = t := by omega
        have h2 : M = 2 * t - 1 := by omega
        exact hnotA ⟨h1, h2⟩
      set f1 : ℕ → ℕ := fun x => if M + 1 - s ≤ x then x + 1 else x
      have hf1_strict : StrictMono f1 := by
        intro x y hxy; dsimp only [f1]; split_ifs <;> omega
      set S' := (S.erase s).image f1
      have hfS : franklin S = S' := by
        unfold franklin; rw [dif_pos hne]; dsimp only; rw [if_neg hfix, if_pos hst]
      have htop_mem : ∀ x, M + 1 - s ≤ x → x ≤ M → x ∈ S.erase s := by
        intro x hx1 hx2
        exact Finset.mem_erase.mpr ⟨by omega, hrun x (by omega) hx2⟩
      have hM_er : M ∈ S.erase s := htop_mem M (by omega) le_rfl
      have hne' : S'.Nonempty := ⟨f1 M, Finset.mem_image_of_mem f1 hM_er⟩
      have hS'_sum : S'.sum id = n := by
        rw [Finset.sum_image (fun a _ b _ h => hf1_strict.injective h)]
        have hrew : ∀ x ∈ S.erase s, id (f1 x) = id x + if M + 1 - s ≤ x then 1 else 0 := by
          intro x _; dsimp only [id, f1]; split_ifs <;> omega
        rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib]
        have hfilt : (S.erase s).filter (fun x => M + 1 - s ≤ x) = Finset.Icc (M + 1 - s) M := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨_, hxS⟩, hge⟩; exact ⟨hge, Finset.le_max' S x hxS⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨by omega, hrun x (by omega) h2⟩, h1⟩
        rw [Finset.sum_boole, Nat.cast_id, hfilt, Nat.card_Icc]
        have her_sum : s + (S.erase s).sum id = n := by
          have := Finset.add_sum_erase S id hs_mem
          rw [hS_sum] at this
          exact this
        change (S.erase s).sum id + (M + 1 - (M + 1 - s)) = n
        omega
      have hS'_sub : S' ⊆ Finset.Icc 1 n := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        have hxS : x ∈ S := Finset.mem_of_mem_erase hx
        have h1 : 1 ≤ f1 x := by dsimp only [f1]; have := hpos x hxS; split_ifs <;> omega
        have h2 : f1 x ≤ n := by
          rw [← hS'_sum]
          exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _)
            (Finset.mem_image_of_mem f1 hx)
        exact Finset.mem_Icc.mpr ⟨h1, h2⟩
      have hS'_mem : S' ∈ D n := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS'_sub, hS'_sum⟩
      have hM' : S'.max' hne' = M + 1 := by
        apply le_antisymm
        · refine Finset.max'_le _ _ _ fun y hy => ?_
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          have hxle : x ≤ M := Finset.le_max' S x (Finset.mem_of_mem_erase hx)
          dsimp only [f1]; split_ifs <;> omega
        · have hfM : f1 M = M + 1 := by dsimp only [f1]; rw [if_pos (by omega)]
          exact hfM ▸ Finset.le_max' S' (f1 M) (Finset.mem_image_of_mem f1 hM_er)
      have hsup' : S'.sup id = M + 1 := by
        apply le_antisymm
        · exact Finset.sup_le fun y hy => (Finset.le_max' S' y hy).trans_eq hM'
        · exact hM' ▸ Finset.le_sup (f := id) (Finset.max'_mem S' hne')
      have hs'_gt : s < S'.min' hne' := by
        have hle : s + 1 ≤ S'.min' hne' := by
          refine Finset.le_min' S' hne' (s + 1) fun y hy => ?_
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          have hxne : x ≠ s := (Finset.mem_erase.mp hx).1
          have hxge : s ≤ x := Finset.min'_le S x (Finset.mem_of_mem_erase hx)
          dsimp only [f1]; split_ifs <;> omega
        omega
      have ht' : slopeAux S' (M + 1) = s := by
        refine slopeAux_eq_of_run (by omega) ?_ ?_
        · intro y hy1 hy2
          have hx : y - 1 ∈ S.erase s := htop_mem (y - 1) (by omega) (by omega)
          have hfx : f1 (y - 1) = y := by dsimp only [f1]; rw [if_pos (by omega)]; omega
          exact hfx ▸ Finset.mem_image_of_mem f1 hx
        · intro hmem
          rcases Finset.mem_image.mp hmem with ⟨x, _, hfx⟩
          dsimp only [f1] at hfx
          split_ifs at hfx <;> omega
      have hnotfix' : ¬ ((S'.min' hne' = slopeAux S' (S'.max' hne') ∧
          S'.max' hne' = 2 * slopeAux S' (S'.max' hne') - 1) ∨
          (S'.min' hne' = slopeAux S' (S'.max' hne') + 1 ∧
          S'.max' hne' = 2 * slopeAux S' (S'.max' hne'))) := by
        rw [hM', ht']
        rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
        · omega
        · -- If M + 1 = 2 * s, then every x ∈ S.erase s has x ≥ s + 1 = M + 2 - s, so f1 x ≥ s + 2
          have hge2 : s + 2 ≤ S'.min' hne' := by
            refine Finset.le_min' S' hne' _ fun y hy => ?_
            rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
            have hxne : x ≠ s := (Finset.mem_erase.mp hx).1
            have hxge : s ≤ x := Finset.min'_le S x (Finset.mem_of_mem_erase hx)
            dsimp only [f1]; rw [if_pos (by omega)]; omega
          omega
      have hinv : franklin S' = S := by
        unfold franklin
        rw [dif_pos hne']; dsimp only
        rw [if_neg hnotfix', hM', ht', if_neg (by omega)]
        ext z
        simp only [S', Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨y, ⟨x, ⟨hxne, hxS⟩, rfl⟩, rfl⟩)
          · exact hs_mem
          · have hcancel : (if M + 1 + 1 - s ≤ f1 x then f1 x - 1 else f1 x) = x := by
              dsimp only [f1]; split_ifs <;> omega
            rw [hcancel]; exact hxS
        · intro hz
          by_cases hzs : z = s
          · exact Or.inl hzs
          · right
            refine ⟨f1 z, ⟨z, ⟨hzs, hz⟩, rfl⟩, ?_⟩
            dsimp only [f1]; split_ifs <;> omega
      refine ⟨hfS ▸ hS'_mem, by rw [hfS, hinv], fun _ => ?_⟩
      rw [hfS, hsup', hsup_eq]
      have hMlt : M + 1 ≤ n := by
        have := Finset.mem_Icc.mp (hS'_sub (hM' ▸ Finset.max'_mem S' hne'))
        exact this.2
      have hsub : n - M = (n - (M + 1)) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    · -- Case 2: t < s
      exact franklin_case2 hn hS hne hfix hst

private lemma fixed_sum_A (t : ℕ) (ht : 1 ≤ t) :
    (Finset.Icc t (2 * t - 1)).sum id = t * (3 * t - 1) / 2 ∧
    24 * (Finset.Icc t (2 * t - 1)).sum id + 1 = (6 * t - 1) ^ 2 := by
  have h1 := sum_Icc_eq t (2 * t - 1) (by omega)
  have hsub1 : 2 * t - 1 + 1 - t = t := by omega
  have hsub2 : t + (2 * t - 1) = 3 * t - 1 := by omega
  rw [hsub1, hsub2] at h1
  have h2 : (Finset.Icc t (2 * t - 1)).sum id = t * (3 * t - 1) / 2 := by omega
  refine ⟨h2, ?_⟩
  zify [ht, show 1 ≤ 3 * t by omega, show 1 ≤ 6 * t by omega] at h1 ⊢
  nlinarith

private lemma fixed_sum_B (t : ℕ) (ht : 1 ≤ t) :
    (Finset.Icc (t + 1) (2 * t)).sum id = t * (3 * t + 1) / 2 ∧
    24 * (Finset.Icc (t + 1) (2 * t)).sum id + 1 = (6 * t + 1) ^ 2 := by
  have h1 := sum_Icc_eq (t + 1) (2 * t) (by omega)
  have hsub1 : 2 * t + 1 - (t + 1) = t := by omega
  have hsub2 : t + 1 + 2 * t = 3 * t + 1 := by omega
  rw [hsub1, hsub2] at h1
  have h2 : (Finset.Icc (t + 1) (2 * t)).sum id = t * (3 * t + 1) / 2 := by omega
  refine ⟨h2, ?_⟩
  zify at h1 ⊢
  nlinarith

private lemma fixed_sign_A (t : ℕ) (ht : 1 ≤ t) :
    (-1 : ℤ) ^ (t * (3 * t - 1) / 2 - (2 * t - 1)) = kroneckerNeg24 (6 * t - 1) := by
  have h1 : 2 * (t * (3 * t - 1) / 2) = t * (3 * t - 1) := by
    have hev : 2 ∣ t * (3 * t - 1) := by
      rcases Nat.even_or_odd t with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (3 * t - 1), by rw [hk]; ring⟩
      · exact ⟨t * (3 * k + 1), by
          have : 3 * t - 1 = 2 * (3 * k + 1) := by omega
          rw [this]; ring⟩
    exact Nat.mul_div_cancel' hev
  set q := t / 4
  set r := t % 4
  have htq : t = 4 * q + r := by omega
  have hmod24 : (6 * t - 1) % 24 = (if r = 0 then 23 else 6 * r - 1) := by
    split_ifs <;> omega
  have hpar : (t * (3 * t - 1) / 2 - (2 * t - 1)) % 2 = if r = 1 ∨ r = 2 then 0 else 1 := by
    have hge2 : 2 * (2 * t - 1) ≤ t * (3 * t - 1) := by
      zify [ht, show 1 ≤ 3 * t by omega, show 1 ≤ 2 * t by omega]; nlinarith
    have hge : 2 * t - 1 ≤ t * (3 * t - 1) / 2 := by omega
    have h4 : (t * (3 * t - 1) - 2 * (2 * t - 1)) % 4 = if r = 1 ∨ r = 2 then 0 else 2 := by
      have hlt : r < 4 := by omega
      have hq48 : 48 * q ^ 2 = 4 * (12 * q ^ 2) := by ring
      interval_cases hr : r
      · have hq1 : 1 ≤ q := by omega
        have ht4 : t = 4 * q := by omega
        have heq : t * (3 * t - 1) - 2 * (2 * t - 1) = 48 * q ^ 2 - 20 * q + 2 := by
          zify [ht, show 1 ≤ 3 * t by omega, show 1 ≤ 2 * t by omega, hge2,
            show 20 * q ≤ 48 * q ^ 2 by nlinarith]
          rw [ht4]; push_cast; ring
        rw [heq]; norm_num; omega
      · have ht4 : t = 4 * q + 1 := by omega
        have heq : t * (3 * t - 1) - 2 * (2 * t - 1) = 48 * q ^ 2 + 4 * q := by
          zify [ht, show 1 ≤ 3 * t by omega, show 1 ≤ 2 * t by omega, hge2]
          rw [ht4]; push_cast; ring
        rw [heq]; norm_num; omega
      · have ht4 : t = 4 * q + 2 := by omega
        have heq : t * (3 * t - 1) - 2 * (2 * t - 1) = 48 * q ^ 2 + 28 * q + 4 := by
          zify [ht, show 1 ≤ 3 * t by omega, show 1 ≤ 2 * t by omega, hge2]
          rw [ht4]; push_cast; ring
        rw [heq]; norm_num; omega
      · have ht4 : t = 4 * q + 3 := by omega
        have heq : t * (3 * t - 1) - 2 * (2 * t - 1) = 48 * q ^ 2 + 52 * q + 14 := by
          zify [ht, show 1 ≤ 3 * t by omega, show 1 ≤ 2 * t by omega, hge2]
          rw [ht4]; push_cast; ring
        rw [heq]; norm_num; omega
    split_ifs at h4 ⊢ <;> omega
  unfold kroneckerNeg24
  have hrlt : r < 4 := by omega
  interval_cases hr : r
  · have hm : (6 * t - 1) % 24 = 23 := by omega
    have hp : (t * (3 * t - 1) / 2 - (2 * t - 1)) % 2 = 1 := by simpa [hr] using hpar
    rw [hm]; norm_num; exact (Nat.odd_iff.mpr hp).neg_one_pow
  · have hm : (6 * t - 1) % 24 = 5 := by omega
    have hp : (t * (3 * t - 1) / 2 - (2 * t - 1)) % 2 = 0 := by simpa [hr] using hpar
    rw [hm]; norm_num; exact (Nat.even_iff.mpr hp).neg_one_pow
  · have hm : (6 * t - 1) % 24 = 11 := by omega
    have hp : (t * (3 * t - 1) / 2 - (2 * t - 1)) % 2 = 0 := by simpa [hr] using hpar
    rw [hm]; norm_num; exact (Nat.even_iff.mpr hp).neg_one_pow
  · have hm : (6 * t - 1) % 24 = 17 := by omega
    have hp : (t * (3 * t - 1) / 2 - (2 * t - 1)) % 2 = 1 := by simpa [hr] using hpar
    rw [hm]; norm_num; exact (Nat.odd_iff.mpr hp).neg_one_pow

private lemma fixed_sign_B (t : ℕ) (ht : 1 ≤ t) :
    (-1 : ℤ) ^ (t * (3 * t + 1) / 2 - 2 * t) = kroneckerNeg24 (6 * t + 1) := by
  have h1 : 2 * (t * (3 * t + 1) / 2) = t * (3 * t + 1) := by
    have hev : 2 ∣ t * (3 * t + 1) := by
      rcases Nat.even_or_odd t with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (3 * t + 1), by rw [hk]; ring⟩
      · exact ⟨t * (3 * k + 2), by
          have : 3 * t + 1 = 2 * (3 * k + 2) := by omega
          rw [this]; ring⟩
    exact Nat.mul_div_cancel' hev
  set q := t / 4
  set r := t % 4
  have htq : t = 4 * q + r := by omega
  have hpar : (t * (3 * t + 1) / 2 - 2 * t) % 2 = if r = 0 ∨ r = 1 then 0 else 1 := by
    have hge2 : 4 * t ≤ t * (3 * t + 1) := by nlinarith
    have hge : 2 * t ≤ t * (3 * t + 1) / 2 := by omega
    have h4 : (t * (3 * t + 1) - 4 * t) % 4 = if r = 0 ∨ r = 1 then 0 else 2 := by
      have hlt : r < 4 := by omega
      have hq48 : 48 * q ^ 2 = 4 * (12 * q ^ 2) := by ring
      interval_cases hr : r
      · have hq1 : 1 ≤ q := by omega
        have ht4 : t = 4 * q := by omega
        have heq : t * (3 * t + 1) - 4 * t = 48 * q ^ 2 - 12 * q := by
          zify [hge2, show 12 * q ≤ 48 * q ^ 2 by nlinarith]; rw [ht4]; push_cast; ring
        rw [heq]; norm_num; omega
      · have ht4 : t = 4 * q + 1 := by omega
        have heq : t * (3 * t + 1) - 4 * t = 48 * q ^ 2 + 12 * q := by
          zify [hge2]; rw [ht4]; push_cast; ring
        rw [heq]; norm_num; omega
      · have ht4 : t = 4 * q + 2 := by omega
        have heq : t * (3 * t + 1) - 4 * t = 48 * q ^ 2 + 36 * q + 6 := by
          zify [hge2]; rw [ht4]; push_cast; ring
        rw [heq]; norm_num; omega
      · have ht4 : t = 4 * q + 3 := by omega
        have heq : t * (3 * t + 1) - 4 * t = 48 * q ^ 2 + 60 * q + 18 := by
          zify [hge2]; rw [ht4]; push_cast; ring
        rw [heq]; norm_num; omega
    split_ifs at h4 ⊢ <;> omega
  unfold kroneckerNeg24
  have hrlt : r < 4 := by omega
  interval_cases hr : r
  · have hm : (6 * t + 1) % 24 = 1 := by omega
    have hp : (t * (3 * t + 1) / 2 - 2 * t) % 2 = 0 := by simpa [hr] using hpar
    rw [hm]; norm_num; exact (Nat.even_iff.mpr hp).neg_one_pow
  · have hm : (6 * t + 1) % 24 = 7 := by omega
    have hp : (t * (3 * t + 1) / 2 - 2 * t) % 2 = 0 := by simpa [hr] using hpar
    rw [hm]; norm_num; exact (Nat.even_iff.mpr hp).neg_one_pow
  · have hm : (6 * t + 1) % 24 = 13 := by omega
    have hp : (t * (3 * t + 1) / 2 - 2 * t) % 2 = 1 := by simpa [hr] using hpar
    rw [hm]; norm_num; exact (Nat.odd_iff.mpr hp).neg_one_pow
  · have hm : (6 * t + 1) % 24 = 19 := by omega
    have hp : (t * (3 * t + 1) / 2 - 2 * t) % 2 = 1 := by simpa [hr] using hpar
    rw [hm]; norm_num; exact (Nat.odd_iff.mpr hp).neg_one_pow

private lemma main_proof (n : ℕ) (hn : 1 ≤ n) :
    a199918 n = ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (n - k) * (T n k : ℤ) := by
  classical
  rw [sum_T_eq_sum_D hn]
  set F := (D n).filter isFixed
  set NF := (D n).filter (fun S => ¬ isFixed S)
  have hsplit : (∑ S ∈ D n, (-1 : ℤ) ^ (n - S.sup id)) =
      (∑ S ∈ F, (-1 : ℤ) ^ (n - S.sup id)) + (∑ S ∈ NF, (-1 : ℤ) ^ (n - S.sup id)) := by
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    congr 1; ext S; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hNF_zero : ∑ S ∈ NF, (-1 : ℤ) ^ (n - S.sup id) = 0 := by
    refine Finset.sum_involution (fun S _ => franklin S) ?_ ?_ ?_ ?_
    · intro S hS
      have hS_D : S ∈ D n := (Finset.mem_filter.mp hS).1
      have hS_nf : ¬ isFixed S := (Finset.mem_filter.mp hS).2
      have hp := (franklin_props hn hS_D).2.2 hS_nf
      linarith
    · intro S hS _
      have hS_D : S ∈ D n := (Finset.mem_filter.mp hS).1
      have hS_nf : ¬ isFixed S := (Finset.mem_filter.mp hS).2
      intro heq
      have hp := (franklin_props hn hS_D).2.2 hS_nf
      rw [heq] at hp
      have hpow : (-1 : ℤ) ^ (n - S.sup id) = 1 ∨ (-1 : ℤ) ^ (n - S.sup id) = -1 :=
        neg_one_pow_eq_or ℤ (n - S.sup id)
      rcases hpow with h | h <;> linarith
    · intro S hS
      have hS_D : S ∈ D n := (Finset.mem_filter.mp hS).1
      have hS_nf : ¬ isFixed S := (Finset.mem_filter.mp hS).2
      have hfp := franklin_props hn hS_D
      refine Finset.mem_filter.mpr ⟨hfp.1, fun hfix' => ?_⟩
      have hp := hfp.2.2 hS_nf
      have hinv := hfp.2.1
      -- If franklin S were fixed, franklin (franklin S) = franklin S, contradicting S ≠ franklin S
      have hS'_D := hfp.1
      have hS'_sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hS'_D).1
      have hS'_sum := (Finset.mem_filter.mp hS'_D).2
      have hne' : (franklin S).Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, Finset.sum_empty] at hS'_sum; omega
      have hpos' : ∀ x ∈ franklin S, 1 ≤ x := fun x hx => (Finset.mem_Icc.mp (hS'_sub hx)).1
      have hpar' := (isFixed_iff_params hne' hpos').mp hfix'
      have hff : franklin (franklin S) = franklin S := franklin_of_fixed hne' hpar'
      rw [hinv] at hff
      rw [← hff] at hp
      have hpow : (-1 : ℤ) ^ (n - S.sup id) = 1 ∨ (-1 : ℤ) ^ (n - S.sup id) = -1 :=
        neg_one_pow_eq_or ℤ (n - S.sup id)
      rcases hpow with h | h <;> linarith
    · intro S hS
      exact (franklin_props hn (Finset.mem_filter.mp hS).1).2.1
  rw [hsplit, hNF_zero, add_zero]
  -- Evaluate the sum over fixed points F and match a199918 n
  unfold a199918
  set m := Nat.sqrt (24 * n + 1)
  by_cases hsq : m * m = 24 * n + 1
  · rw [if_pos hsq]
    have hm_ge5 : 5 ≤ m := by nlinarith
    have hm_mod6 : m % 6 = 1 ∨ m % 6 = 5 := by
      have hmod : (m * m) % 6 = 1 := by omega
      have hmul : (m * m) % 6 = ((m % 6) * (m % 6)) % 6 := Nat.mul_mod m m 6
      have hr : m % 6 < 6 := Nat.mod_lt m (by decide)
      interval_cases (m % 6) <;> omega
    rcases hm_mod6 with h1 | h5
    · -- m = 6 * t + 1 (Type B fixed point)
      set t := m / 6
      have ht1 : 1 ≤ t := by omega
      have hm_eq : m = 6 * t + 1 := by omega
      have hn_eq : n = t * (3 * t + 1) / 2 := by
        have hB := fixed_sum_B t ht1
        have h24 : 24 * (Finset.Icc (t + 1) (2 * t)).sum id + 1 = 24 * n + 1 := by
          rw [hB.2, ← hm_eq, sq, hsq]
        omega
      have hF_eq : F = {Finset.Icc (t + 1) (2 * t)} := by
        ext S
        simp only [F, D, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨_, hSsum⟩, (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)⟩
          · have hA := (fixed_sum_A r hr).2
            rw [hSsum] at hA
            have heq : (6 * r - 1) ^ 2 = (6 * t + 1) ^ 2 := by rw [← hA, ← hsq, ← sq, hm_eq]
            have : 6 * r - 1 = 6 * t + 1 := by nlinarith
            omega
          · have hB := (fixed_sum_B r hr).2
            rw [hSsum] at hB
            have heq : (6 * r + 1) ^ 2 = (6 * t + 1) ^ 2 := by rw [← hB, ← hsq, ← sq, hm_eq]
            have hr_eq : r = t := by nlinarith
            rw [hr_eq]
        · rintro rfl
          have hB := (fixed_sum_B t ht1).1
          refine ⟨⟨fun x hx => Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hx).1; omega, ?_⟩,
            by rw [hB, hn_eq]⟩, Or.inr ⟨t, ht1, rfl⟩⟩
          have hxle := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
          exact hxle.trans (by rw [hB, hn_eq])
      rw [hF_eq, Finset.sum_singleton]
      have hsup : (Finset.Icc (t + 1) (2 * t)).sup id = 2 * t := by
        apply le_antisymm
        · exact Finset.sup_le fun x hx => (Finset.mem_Icc.mp hx).2
        · exact Finset.le_sup (f := id) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      rw [hsup, hn_eq, hm_eq]
      exact (fixed_sign_B t ht1).symm
    · -- m = 6 * t - 1 (Type A fixed point)
      set t := m / 6 + 1
      have ht1 : 1 ≤ t := by omega
      have hm_eq : m = 6 * t - 1 := by omega
      have hn_eq : n = t * (3 * t - 1) / 2 := by
        have hA := fixed_sum_A t ht1
        have h24 : 24 * (Finset.Icc t (2 * t - 1)).sum id + 1 = 24 * n + 1 := by
          rw [hA.2, ← hm_eq, sq, hsq]
        omega
      have hF_eq : F = {Finset.Icc t (2 * t - 1)} := by
        ext S
        simp only [F, D, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨_, hSsum⟩, (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)⟩
          · have hA := (fixed_sum_A r hr).2
            rw [hSsum] at hA
            have heq : (6 * r - 1) ^ 2 = (6 * t - 1) ^ 2 := by rw [← hA, ← hsq, ← sq, hm_eq]
            have h6 : 6 * r - 1 = 6 * t - 1 := by nlinarith
            have hr_eq : r = t := by omega
            rw [hr_eq]
          · have hB := (fixed_sum_B r hr).2
            rw [hSsum] at hB
            have heq : (6 * r + 1) ^ 2 = (6 * t - 1) ^ 2 := by rw [← hB, ← hsq, ← sq, hm_eq]
            have : 6 * r + 1 = 6 * t - 1 := by nlinarith
            omega
        · rintro rfl
          have hA := (fixed_sum_A t ht1).1
          refine ⟨⟨fun x hx => Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hx).1; omega, ?_⟩,
            by rw [hA, hn_eq]⟩, Or.inl ⟨t, ht1, rfl⟩⟩
          have hxle := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
          exact hxle.trans (by rw [hA, hn_eq])
      rw [hF_eq, Finset.sum_singleton]
      have hsup : (Finset.Icc t (2 * t - 1)).sup id = 2 * t - 1 := by
        apply le_antisymm
        · exact Finset.sup_le fun x hx => (Finset.mem_Icc.mp hx).2
        · exact Finset.le_sup (f := id) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      rw [hsup, hn_eq, hm_eq]
      exact (fixed_sign_A t ht1).symm
  · rw [if_neg hsq]
    have hF_empty : F = ∅ := by
      ext S
      simp only [F, D, Finset.mem_filter, Finset.mem_powerset, Finset.notMem_empty, iff_false]
      rintro ⟨⟨_, hSsum⟩, (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)⟩
      · have hA := (fixed_sum_A r hr).2
        rw [hSsum] at hA
        have hm_eq : m = 6 * r - 1 := by
          dsimp only [m]; rw [hA, sq, Nat.sqrt_eq]
        rw [hm_eq, ← sq] at hsq
        exact hsq hA.symm
      · have hB := (fixed_sum_B r hr).2
        rw [hSsum] at hB
        have hm_eq : m = 6 * r + 1 := by
          dsimp only [m]; rw [hB, sq, Nat.sqrt_eq]
        rw [hm_eq, ← sq] at hsq
        exact hsq hB.symm
    rw [hF_empty, Finset.sum_empty]

end OMA.S_oeis_a026836.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a026836.main :=
  OMA.S_oeis_a026836.Proof.main_proof
