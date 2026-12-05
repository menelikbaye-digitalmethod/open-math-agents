import OMAStatements.S_mo_390748

/-!
# Proof of MathOverflow 390748

We prove that if `s₀ : Equiv.Perm (Fin (M + 1))` avoids the pattern `3412` and the fixed-value
slice `[e, s₀]_i^j = {s ≤ s₀ | s i = j}` is nonempty, then its flattening in `S_M` is a Bruhat
interval `[e, t]`.

## Proof outline
1. Flattening at `(i, j)` is a Bruhat-order isomorphism between `{s ∈ S_{M+1} | s i = j}` and
   `S_M`, so it suffices to show `[e, s₀]_i^j` has a maximum element `s_max`.
2. Avoiding `3412` implies that whenever `s₀ i ≠ j`, either `s₀` is strictly decreasing on the
   SW quadrant `A = {a ≤ i | j ≤ s₀ a}`, or its reverse-complement `revConj s₀` has the same
   property at `(Fin.rev i, Fin.rev j)`. Since `revConj` is a Bruhat automorphism, we reduce to
   the SW-decreasing case.
3. In the SW-decreasing case, we construct `s_max` in two greedy chain-rotation passes (`slideRight`
   from `a* = max A` to `i`, then dual `slideRight` via `revConj` from `p = w⁻¹ j` to `i`). Each
   pass drops the rank matrix by at most `1` at cells where every `s ∈ [e, s₀]_i^j` is forced to
   drop by at least `1`, proving `s ≤ s_max` for all `s ∈ [e, s₀]_i^j`.
-/

namespace OMA_mo_390748_Proof

/-- The Bruhat rank matrix `R_s(i, j) = #{a ≤ i | j ≤ s a}`. -/
def rankMat {N : ℕ} (s : Equiv.Perm (Fin N)) (i j : Fin N) : ℕ :=
  (Finset.univ.filter (fun a : Fin N => a ≤ i ∧ j ≤ s a)).card

private lemma bruhat_iff {N : ℕ} (s t : Equiv.Perm (Fin N)) :
    OMA.S_mo_390748.Bruhat s t ↔ ∀ i j : Fin N, rankMat s i j ≤ rankMat t i j :=
  Iff.rfl

private lemma bruhat_refl {N : ℕ} (s : Equiv.Perm (Fin N)) :
    OMA.S_mo_390748.Bruhat s s := fun _ _ => le_refl _

private lemma bruhat_trans {N : ℕ} {s t u : Equiv.Perm (Fin N)}
    (hst : OMA.S_mo_390748.Bruhat s t) (htu : OMA.S_mo_390748.Bruhat t u) :
    OMA.S_mo_390748.Bruhat s u := fun i j => le_trans (hst i j) (htu i j)

/-- Reverse-complement conjugation `a ↦ rev (s (rev a))`. -/
def revConj {N : ℕ} (s : Equiv.Perm (Fin N)) : Equiv.Perm (Fin N) :=
  Fin.revPerm.trans (s.trans Fin.revPerm)

private lemma revConj_apply {N : ℕ} (s : Equiv.Perm (Fin N)) (a : Fin N) :
    revConj s a = Fin.rev (s (Fin.rev a)) := rfl

private lemma revConj_revConj {N : ℕ} (s : Equiv.Perm (Fin N)) :
    revConj (revConj s) = s := by
  ext a
  simp [revConj_apply]

private lemma card_filter_lt {N : ℕ} (x : Fin N) :
    (Finset.univ.filter (fun a : Fin N => a < x)).card = x.val := by
  have h : Finset.univ.filter (fun a : Fin N => a < x) = Finset.Iio x := by
    ext a; simp
  rw [h, Fin.card_Iio]

private lemma card_filter_le {N : ℕ} (x : Fin N) :
    (Finset.univ.filter (fun a : Fin N => a ≤ x)).card = x.val + 1 := by
  have h : Finset.univ.filter (fun a : Fin N => a ≤ x) = Finset.Iic x := by
    ext a; simp
  rw [h, Fin.card_Iic]

private lemma card_filter_perm_le {N : ℕ} (s : Equiv.Perm (Fin N)) (y : Fin N) :
    (Finset.univ.filter (fun a : Fin N => s a ≤ y)).card = y.val + 1 := by
  have hcard :
      (Finset.univ.filter (fun a : Fin N => s a ≤ y)).card =
        (Finset.univ.filter (fun b : Fin N => b ≤ y)).card := by
    refine Finset.card_bij (fun a _ => s a) ?_ ?_ ?_
    · intro a ha; simp_all
    · intro a1 _ a2 _ h; exact s.injective h
    · intro b hb; exact ⟨s.symm b, by simp_all, by simp⟩
  rw [hcard, card_filter_le]

private lemma card_filter_perm_ge {N : ℕ} (s : Equiv.Perm (Fin N)) (y : Fin N) :
    (Finset.univ.filter (fun a : Fin N => y ≤ s a)).card = N - y.val := by
  have hcard :
      (Finset.univ.filter (fun a : Fin N => y ≤ s a)).card =
        (Finset.univ.filter (fun b : Fin N => y ≤ b)).card := by
    refine Finset.card_bij (fun a _ => s a) ?_ ?_ ?_
    · intro a ha; simp_all
    · intro a1 _ a2 _ h; exact s.injective h
    · intro b hb; exact ⟨s.symm b, by simp_all, by simp⟩
  rw [hcard]
  have h : Finset.univ.filter (fun b : Fin N => y ≤ b) = Finset.Ici y := by
    ext b; simp
  rw [h, Fin.card_Ici]

private lemma rankMat_revConj {N : ℕ} (s : Equiv.Perm (Fin N)) (x y : Fin N) :
    rankMat (revConj s) (Fin.rev x) (Fin.rev y) =
      (Finset.univ.filter (fun a : Fin N => x ≤ a ∧ s a ≤ y)).card := by
  unfold rankMat
  refine Finset.card_bij (fun a _ => Fin.rev a) ?_ ?_ ?_
  · intro a ha
    have ha' : a ≤ Fin.rev x ∧ Fin.rev y ≤ revConj s a := (Finset.mem_filter.mp ha).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · exact Fin.rev_le_rev.mp (by simpa using ha'.1)
    · exact Fin.rev_le_rev.mp ha'.2
  · intro a1 _ a2 _ h
    exact Fin.rev_injective h
  · intro a ha
    have ha' : x ≤ a ∧ s a ≤ y := (Finset.mem_filter.mp ha).2
    refine ⟨Fin.rev a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, Fin.rev_rev a⟩
    · exact Fin.rev_le_rev.mpr ha'.1
    · simpa [revConj_apply] using Fin.rev_le_rev.mpr ha'.2

private lemma quadrant_identity {N : ℕ} (s : Equiv.Perm (Fin N)) (x y : Fin N) :
    rankMat (revConj s) (Fin.rev x) (Fin.rev y) + x.val =
      (Finset.univ.filter (fun a : Fin N => a < x ∧ y < s a)).card + (y.val + 1) := by
  rw [rankMat_revConj]
  have h1 :
      (Finset.univ.filter (fun a : Fin N => x ≤ a ∧ s a ≤ y)).card +
        (Finset.univ.filter (fun a : Fin N => a < x ∧ s a ≤ y)).card = y.val + 1 := by
    have hdisj :
        Disjoint (Finset.univ.filter (fun a : Fin N => x ≤ a ∧ s a ≤ y))
          (Finset.univ.filter (fun a : Fin N => a < x ∧ s a ≤ y)) := by
      rw [Finset.disjoint_filter]
      intro a _ h1 h2
      exact not_lt.mpr h1.1 h2.1
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion :
        (Finset.univ.filter (fun a : Fin N => x ≤ a ∧ s a ≤ y)) ∪
          (Finset.univ.filter (fun a : Fin N => a < x ∧ s a ≤ y)) =
        Finset.univ.filter (fun a : Fin N => s a ≤ y) := by
      ext a
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro h
        rcases lt_or_ge a x with hlt | hge
        · exact Or.inr ⟨hlt, h⟩
        · exact Or.inl ⟨hge, h⟩
    rw [hunion, card_filter_perm_le]
  have h2 :
      (Finset.univ.filter (fun a : Fin N => a < x ∧ s a ≤ y)).card +
        (Finset.univ.filter (fun a : Fin N => a < x ∧ y < s a)).card = x.val := by
    have hdisj :
        Disjoint (Finset.univ.filter (fun a : Fin N => a < x ∧ s a ≤ y))
          (Finset.univ.filter (fun a : Fin N => a < x ∧ y < s a)) := by
      rw [Finset.disjoint_filter]
      intro a _ h1 h2
      exact not_lt.mpr h1.2 h2.2
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion :
        (Finset.univ.filter (fun a : Fin N => a < x ∧ s a ≤ y)) ∪
          (Finset.univ.filter (fun a : Fin N => a < x ∧ y < s a)) =
        Finset.univ.filter (fun a : Fin N => a < x) := by
      ext a
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        rcases le_or_gt (s a) y with hle | hgt
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr ⟨h, hgt⟩
    rw [hunion, card_filter_lt]
  omega

private lemma rankMat_rel_revConj {N : ℕ} (s t : Equiv.Perm (Fin N)) (x' y' : Fin N)
    (hx : x'.val + 1 < N) (hy : 0 < y'.val) :
    let x : Fin N := ⟨x'.val + 1, hx⟩
    let y : Fin N := ⟨y'.val - 1, by omega⟩
    rankMat s x' y' + rankMat (revConj t) (Fin.rev x) (Fin.rev y) =
      rankMat t x' y' + rankMat (revConj s) (Fin.rev x) (Fin.rev y) := by
  intro x y
  have hfilt : ∀ u : Equiv.Perm (Fin N),
      Finset.univ.filter (fun a : Fin N => a < x ∧ y < u a) =
        Finset.univ.filter (fun a : Fin N => a ≤ x' ∧ y' ≤ u a) := by
    intro u
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def, x, y]
    omega
  have hs : rankMat (revConj s) (Fin.rev x) (Fin.rev y) + x.val =
      rankMat s x' y' + (y.val + 1) := by
    have h := quadrant_identity s x y
    rw [hfilt s] at h
    exact h
  have ht : rankMat (revConj t) (Fin.rev x) (Fin.rev y) + x.val =
      rankMat t x' y' + (y.val + 1) := by
    have h := quadrant_identity t x y
    rw [hfilt t] at h
    exact h
  omega

private lemma rankMat_of_last {N : ℕ} (s : Equiv.Perm (Fin N)) (x y : Fin N) (hx : x.val + 1 = N) :
    rankMat s x y = N - y.val := by
  unfold rankMat
  have h : Finset.univ.filter (fun a : Fin N => a ≤ x ∧ y ≤ s a) =
      Finset.univ.filter (fun a : Fin N => y ≤ s a) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
    have ha := a.isLt
    omega
  rw [h, card_filter_perm_ge]

private lemma rankMat_of_zero {N : ℕ} (s : Equiv.Perm (Fin N)) (x y : Fin N) (hy : y.val = 0) :
    rankMat s x y = x.val + 1 := by
  unfold rankMat
  have h : Finset.univ.filter (fun a : Fin N => a ≤ x ∧ y ≤ s a) =
      Finset.univ.filter (fun a : Fin N => a ≤ x) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
    omega
  rw [h, card_filter_le]

private lemma bruhat_of_revConj {N : ℕ} {s t : Equiv.Perm (Fin N)}
    (h : OMA.S_mo_390748.Bruhat (revConj s) (revConj t)) :
    OMA.S_mo_390748.Bruhat s t := by
  intro x' y'
  by_cases hx : x'.val + 1 < N
  · by_cases hy : 0 < y'.val
    · have hrel := rankMat_rel_revConj s t x' y' hx hy
      have hle := h (Fin.rev ⟨x'.val + 1, hx⟩) (Fin.rev ⟨y'.val - 1, by omega⟩)
      change rankMat (revConj s) _ _ ≤ rankMat (revConj t) _ _ at hle
      change rankMat s x' y' ≤ rankMat t x' y'
      omega
    · have hy0 : y'.val = 0 := by omega
      change rankMat s x' y' ≤ rankMat t x' y'
      rw [rankMat_of_zero s x' y' hy0, rankMat_of_zero t x' y' hy0]
  · have hxN : x'.val + 1 = N := by have := x'.isLt; omega
    change rankMat s x' y' ≤ rankMat t x' y'
    rw [rankMat_of_last s x' y' hxN, rankMat_of_last t x' y' hxN]

private lemma bruhat_revConj_iff {N : ℕ} (s t : Equiv.Perm (Fin N)) :
    OMA.S_mo_390748.Bruhat (revConj s) (revConj t) ↔ OMA.S_mo_390748.Bruhat s t :=
  ⟨bruhat_of_revConj, fun h => by
    apply bruhat_of_revConj
    rwa [revConj_revConj, revConj_revConj]⟩

/-- One-swap rank matrix identity for a Bruhat-decreasing transposition `u < m`, `w m < w u`. -/
private lemma rankMat_swap {N : ℕ} (w : Equiv.Perm (Fin N)) (u m x y : Fin N)
    (hum : u < m) (hw : w m < w u) :
    let w' := (Equiv.swap u m).trans w
    if u ≤ x ∧ x < m ∧ w m < y ∧ y ≤ w u then
      rankMat w' x y + 1 = rankMat w x y
    else
      rankMat w' x y = rankMat w x y := by
  intro w'
  have hw'_u : w' u = w m := by simp [w']
  have hw'_m : w' m = w u := by simp [w']
  have hw'_ne : ∀ a : Fin N, a ≠ u → a ≠ m → w' a = w a := by
    intro a hau ham
    simp [w', Equiv.swap_apply_of_ne_of_ne hau ham]
  by_cases hcond : u ≤ x ∧ x < m ∧ w m < y ∧ y ≤ w u
  · rw [if_pos hcond]
    rcases hcond with ⟨hux, hxm, hmy, hyu⟩
    have hsub :
        Finset.univ.filter (fun a : Fin N => a ≤ x ∧ y ≤ w a) =
          insert u (Finset.univ.filter (fun a : Fin N => a ≤ x ∧ y ≤ w' a)) := by
      ext a
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hau : a = u
      · subst hau
        simp [hux, hyu, hw'_u, not_le.mpr hmy]
      · by_cases ham : a = m
        · subst ham
          simp [hau, not_le.mpr hxm]
        · simp [hau, hw'_ne a hau ham]
    have hu_not_mem : u ∉ Finset.univ.filter (fun a : Fin N => a ≤ x ∧ y ≤ w' a) := by
      simp [hw'_u, not_le.mpr hmy]
    unfold rankMat
    rw [hsub, Finset.card_insert_of_notMem hu_not_mem]
  · rw [if_neg hcond]
    by_cases hxm : m ≤ x
    · unfold rankMat
      refine Finset.card_bij (fun a _ => Equiv.swap u m a) ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        refine ⟨?_, ?_⟩
        · by_cases hau : a = u
          · subst hau; simpa using hxm
          · by_cases ham : a = m
            · subst ham; simpa using le_trans (le_of_lt hum) hxm
            · simpa [Equiv.swap_apply_of_ne_of_ne hau ham] using ha.1
        · simpa [w'] using ha.2
      · intro a1 _ a2 _ h
        exact (Equiv.swap u m).injective h
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        refine ⟨Equiv.swap u m b, ?_, Equiv.swap_apply_self u m b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · by_cases hbu : b = u
          · subst hbu; simpa using hxm
          · by_cases hbm : b = m
            · subst hbm; simpa using le_trans (le_of_lt hum) hxm
            · simpa [Equiv.swap_apply_of_ne_of_ne hbu hbm] using hb.1
        · simpa [w'] using hb.2
    · push Not at hxm
      unfold rankMat
      congr 1
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hau : a = u
      · subst a
        by_cases hux : u ≤ x
        · have hycond : ¬ (w m < y ∧ y ≤ w u) := fun h => hcond ⟨hux, hxm, h.1, h.2⟩
          simp only [hux, true_and, hw'_u]
          rcases le_or_gt y (w m) with h1 | h1
          · exact iff_of_true h1 (le_trans h1 (le_of_lt hw))
          · have h2 : w u < y := by
              by_contra hle
              push Not at hle
              exact hycond ⟨h1, hle⟩
            exact iff_of_false (not_le.mpr h1) (not_le.mpr h2)
        · simp [hux]
      · by_cases ham : a = m
        · subst a
          simp [not_le.mpr hxm]
        · simp [hw'_ne a hau ham]

/-- Greedy right-sliding of `w u` to position `v` via right-to-left maxima strictly below `w u`. -/
noncomputable def slideRight {N : ℕ} (w : Equiv.Perm (Fin N)) (u v : Fin N) :
    Equiv.Perm (Fin N) :=
  if h : u < v ∧ w v < w u then
    let S := Finset.univ.filter fun z : Fin N => u < z ∧ z ≤ v ∧ w z < w u
    have hS : S.Nonempty :=
      ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, le_refl v, h.2⟩⟩
    let ex := Finset.exists_max_image S (fun z => w z) hS
    slideRight ((Equiv.swap u ex.choose).trans w) ex.choose v
  else
    w
termination_by v.val - u.val
decreasing_by
  have hm := (Finset.mem_filter.mp ex.choose_spec.1).2
  have _ : u.val < ex.choose.val := hm.1
  have _ : ex.choose.val ≤ v.val := hm.2.1
  omega

private lemma slideRight_spec {N : ℕ} (k : ℕ) :
    ∀ (w : Equiv.Perm (Fin N)) (u v : Fin N),
      v.val - u.val = k → u ≤ v → w v ≤ w u →
      let w' := slideRight w u v
      w' v = w u ∧
      (∀ z : Fin N, z < u ∨ v < z → w' z = w z) ∧
      OMA.S_mo_390748.Bruhat w' w ∧
      (∀ x y : Fin N, x < u ∨ v ≤ x → rankMat w' x y = rankMat w x y) ∧
      (∀ x y : Fin N,
        rankMat w' x y = rankMat w x y ∨
        (rankMat w' x y + 1 = rankMat w x y ∧
          u ≤ x ∧ x < v ∧ y ≤ w u ∧
          ∀ z : Fin N, x < z → z ≤ v → w z < w u → w z < y)) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro w u v hk huv hwu
    by_cases h : u < v ∧ w v < w u
    · set S := Finset.univ.filter fun z : Fin N => u < z ∧ z ≤ v ∧ w z < w u
      have hS : S.Nonempty :=
        ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, le_refl v, h.2⟩⟩
      set ex := Finset.exists_max_image S (fun z => w z) hS
      set m := ex.choose
      have hm_mem : m ∈ S := ex.choose_spec.1
      have hm_max : ∀ z ∈ S, w z ≤ w m := ex.choose_spec.2
      have hm_props := (Finset.mem_filter.mp hm_mem).2
      have hum : u < m := hm_props.1
      have hmv : m ≤ v := hm_props.2.1
      have hwm : w m < w u := hm_props.2.2
      set w1 := (Equiv.swap u m).trans w
      have hw1_m : w1 m = w u := by simp [w1]
      have hw1_v_le : w1 v ≤ w1 m := by
        rw [hw1_m]
        by_cases hmv_eq : m = v
        · rw [← hmv_eq, hw1_m]
        · have hvu : v ≠ u := ne_of_gt h.1
          have hvm : v ≠ m := Ne.symm hmv_eq
          simp [w1, Equiv.swap_apply_of_ne_of_ne hvu hvm, le_of_lt h.2]
      have hlt_k : v.val - m.val < k := by
        have h1 : u.val < m.val := hum
        have h2 : m.val ≤ v.val := hmv
        omega
      have hrec := ih (v.val - m.val) hlt_k w1 m v rfl hmv hw1_v_le
      have hfold : slideRight w u v = slideRight w1 m v := by
        rw [slideRight, dif_pos h]
      dsimp only at hrec ⊢
      rw [hfold]
      rcases hrec with ⟨hrec_v, hrec_out, hrec_bruhat, hrec_rank_out, hrec_rank_spec⟩
      have hswap_bruhat : OMA.S_mo_390748.Bruhat w1 w := by
        intro x y
        have hs := rankMat_swap w u m x y hum hwm
        change (if u ≤ x ∧ x < m ∧ w m < y ∧ y ≤ w u then
            rankMat w1 x y + 1 = rankMat w x y
          else rankMat w1 x y = rankMat w x y) at hs
        change rankMat w1 x y ≤ rankMat w x y
        split_ifs at hs <;> omega
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hrec_v, hw1_m]
      · intro z hz
        have hz' : z < m ∨ v < z := hz.imp (fun hzu => lt_trans hzu hum) id
        rw [hrec_out z hz']
        have hzu : z ≠ u := by
          rcases hz with h1 | h1
          · exact ne_of_lt h1
          · exact ne_of_gt (lt_trans h.1 h1)
        have hzm : z ≠ m := by
          rcases hz' with h1 | h1
          · exact ne_of_lt h1
          · exact ne_of_gt (lt_of_le_of_lt hmv h1)
        simp [w1, Equiv.swap_apply_of_ne_of_ne hzu hzm]
      · exact bruhat_trans hrec_bruhat hswap_bruhat
      · intro x y hx
        have hx' : x < m ∨ v ≤ x := hx.imp (fun hxu => lt_trans hxu hum) id
        rw [hrec_rank_out x y hx']
        have hs := rankMat_swap w u m x y hum hwm
        dsimp only at hs
        have hneg : ¬ (u ≤ x ∧ x < m ∧ w m < y ∧ y ≤ w u) := by
          rintro ⟨h1, h2, _, _⟩
          rcases hx with hxu | hvx
          · exact not_lt.mpr h1 hxu
          · exact not_lt.mpr (le_trans hmv hvx) h2
        rwa [if_neg hneg] at hs
      · intro x y
        rcases lt_or_ge x m with hxm | hmx
        · rw [hrec_rank_out x y (Or.inl hxm)]
          have hs := rankMat_swap w u m x y hum hwm
          dsimp only at hs
          by_cases hcond : u ≤ x ∧ x < m ∧ w m < y ∧ y ≤ w u
          · rw [if_pos hcond] at hs
            refine Or.inr ⟨hs, hcond.1, lt_of_lt_of_le hxm hmv, hcond.2.2.2, ?_⟩
            intro z hxz hzv hwz
            have hzS : z ∈ S :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt hcond.1 hxz, hzv, hwz⟩
            exact lt_of_le_of_lt (hm_max z hzS) hcond.2.2.1
          · rw [if_neg hcond] at hs
            exact Or.inl hs
        · have hs := rankMat_swap w u m x y hum hwm
          change (if u ≤ x ∧ x < m ∧ w m < y ∧ y ≤ w u then
              rankMat w1 x y + 1 = rankMat w x y
            else rankMat w1 x y = rankMat w x y) at hs
          have hneg : ¬ (u ≤ x ∧ x < m ∧ w m < y ∧ y ≤ w u) := fun hc => not_lt.mpr hmx hc.2.1
          rw [if_neg hneg] at hs
          rcases hrec_rank_spec x y with heq | ⟨hdrop, hmx', hxv, hyw1, hfor⟩
          · exact Or.inl (heq.trans hs)
          · refine Or.inr ⟨hdrop.trans hs, le_trans (le_of_lt hum) hmx', hxv,
              by rwa [hw1_m] at hyw1, ?_⟩
            intro z hxz hzv hwz
            have hzm : z ≠ m := ne_of_gt (lt_of_le_of_lt hmx hxz)
            have hzu : z ≠ u := ne_of_gt (lt_trans hum (lt_of_le_of_lt hmx hxz))
            have hw1z : w1 z = w z := by simp [w1, Equiv.swap_apply_of_ne_of_ne hzu hzm]
            have := hfor z hxz hzv (by rw [hw1z, hw1_m]; exact hwz)
            rwa [hw1z] at this
    · have huv_eq : u = v := by
        by_contra hne
        have hlt : u < v := lt_of_le_of_ne huv hne
        have hwne : w v ≠ w u := fun heq => hne (w.injective heq).symm
        exact h ⟨hlt, lt_of_le_of_ne hwu hwne⟩
      subst huv_eq
      have hfold : slideRight w u u = w := by rw [slideRight, dif_neg h]
      dsimp only
      rw [hfold]
      exact ⟨rfl, fun _ _ => rfl, bruhat_refl w, fun _ _ _ => rfl, fun _ _ => Or.inl rfl⟩

/-- `s₀` is strictly decreasing on the SW quadrant `{a ≤ i | j ≤ s₀ a}`. -/
def DecOnA {N : ℕ} (s₀ : Equiv.Perm (Fin N)) (i j : Fin N) : Prop :=
  ∀ a b : Fin N, a < b → b ≤ i → j ≤ s₀ a → j ≤ s₀ b → s₀ b < s₀ a

private lemma avoids3412_imp_decOnA_or_rev {N : ℕ} (s₀ : Equiv.Perm (Fin N))
    (hav : OMA.S_mo_390748.Avoids3412 s₀) (i j : Fin N) (hne : s₀ i ≠ j) :
    DecOnA s₀ i j ∨ DecOnA (revConj s₀) (Fin.rev i) (Fin.rev j) := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨h1, h2⟩
  unfold DecOnA at h1 h2
  push Not at h1 h2
  rcases h1 with ⟨a, b, hab, hbi, hja, hjb, hba_le⟩
  rcases h2 with ⟨a', b', ha'b', hb'i, hj'a', hj'b', hb'a'_le⟩
  have hsab : s₀ a < s₀ b := lt_of_le_of_ne hba_le (fun heq => ne_of_lt hab (s₀.injective heq))
  set c := Fin.rev b'
  set d := Fin.rev a'
  have hcd : c < d := Fin.rev_lt_rev.mpr ha'b'
  have hic : i ≤ c := Fin.rev_le_rev.mp (by simpa [c] using hb'i)
  have hsc : s₀ c ≤ j := by
    have := Fin.rev_le_rev.mp hj'b'
    simpa [revConj_apply, c] using this
  have hsd : s₀ d ≤ j := by
    have := Fin.rev_le_rev.mp hj'a'
    simpa [revConj_apply, d] using this
  have hscd_le : s₀ c ≤ s₀ d := by
    have := Fin.rev_le_rev.mp hb'a'_le
    simpa [revConj_apply, c, d] using this
  have hscd : s₀ c < s₀ d := lt_of_le_of_ne hscd_le (fun heq => ne_of_lt hcd (s₀.injective heq))
  have hbc : b < c := by
    refine lt_of_le_of_ne (le_trans hbi hic) ?_
    intro hbc_eq
    have hbi_eq : b = i := le_antisymm hbi (hbc_eq ▸ hic)
    have hci_eq : c = i := hbc_eq.symm.trans hbi_eq
    rw [hbi_eq] at hjb
    rw [hci_eq] at hsc
    exact hne (le_antisymm hsc hjb)
  have hsda : s₀ d < s₀ a := by
    refine lt_of_le_of_ne (le_trans hsd hja) ?_
    intro hda_eq
    have hda : d = a := s₀.injective hda_eq
    have had : a < d := lt_trans hab (lt_trans hbc hcd)
    exact ne_of_lt had hda.symm
  exact hav ⟨a, b, c, d, hab, hbc, hcd, hscd, hsda, hsab⟩

/-- Existence of a unique Bruhat maximum in `[e, s₀]_i^j` when `DecOnA s₀ i j` holds. -/
private lemma exists_max_of_decOnA {N : ℕ} (s₀ : Equiv.Perm (Fin N)) (i j : Fin N)
    (hdec : DecOnA s₀ i j) (hne : s₀ i ≠ j)
    (hnonempty : ∃ s : Equiv.Perm (Fin N), OMA.S_mo_390748.Bruhat s s₀ ∧ s i = j) :
    ∃ s_max : Equiv.Perm (Fin N),
      OMA.S_mo_390748.Bruhat s_max s₀ ∧ s_max i = j ∧
      ∀ s : Equiv.Perm (Fin N), OMA.S_mo_390748.Bruhat s s₀ → s i = j →
        OMA.S_mo_390748.Bruhat s s_max := by
  set A := Finset.univ.filter fun a : Fin N => a ≤ i ∧ j ≤ s₀ a
  have hA : A.Nonempty := by
    rcases hnonempty with ⟨s, hs_le, hs_i⟩
    have h1 : 1 ≤ rankMat s i j := by
      have hi_mem : i ∈ Finset.univ.filter fun a : Fin N => a ≤ i ∧ j ≤ s a :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl i, by rw [hs_i]⟩
      exact Finset.card_pos.mpr ⟨i, hi_mem⟩
    have h2 : 1 ≤ A.card := le_trans h1 (hs_le i j)
    exact Finset.card_pos.mp h2
  set astar := A.max' hA
  set bstar := s₀ astar
  have hastar_mem : astar ∈ A := Finset.max'_mem A hA
  have hastar_props := (Finset.mem_filter.mp hastar_mem).2
  have hastar_le_i : astar ≤ i := hastar_props.1
  have hj_le_bstar : j ≤ bstar := hastar_props.2
  have hA_le_astar : ∀ a ∈ A, a ≤ astar := fun a ha => Finset.le_max' A a ha
  have hA_bstar_le : ∀ a ∈ A, bstar ≤ s₀ a := by
    intro a ha
    have hale := hA_le_astar a ha
    rcases eq_or_lt_of_le hale with rfl | hlt
    · exact le_refl _
    · exact le_of_lt (hdec a astar hlt hastar_le_i (Finset.mem_filter.mp ha).2.2 hj_le_bstar)
  have hgt_astar_lt_j : ∀ z : Fin N, astar < z → z ≤ i → s₀ z < j := by
    intro z h1 h2
    by_contra hge
    push Not at hge
    have hzA : z ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, hge⟩
    exact not_lt.mpr (hA_le_astar z hzA) h1
  have hs0_i_le_bstar : s₀ i ≤ bstar := by
    rcases eq_or_lt_of_le hastar_le_i with heq | hlt
    · rw [← heq]
    · exact le_trans (le_of_lt (hgt_astar_lt_j i hlt (le_refl i))) hj_le_bstar
  -- Step 1: slide astar right to i
  set w := slideRight s₀ astar i
  have hw_spec := slideRight_spec (i.val - astar.val) s₀ astar i rfl hastar_le_i hs0_i_le_bstar
  dsimp only at hw_spec
  rcases hw_spec with ⟨hw_i, hw_out, hw_bruhat, hw_rank_out, hw_rank_spec⟩
  -- Locate p = w⁻¹ j and show i ≤ p
  set p := w.symm j
  have hwp : w p = j := w.apply_symm_apply j
  have hi_le_p : i ≤ p := by
    by_cases hp0 : s₀.symm j ≤ i
    · have hmem : s₀.symm j ∈ A :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp0, by simp⟩
      have hge := hA_bstar_le (s₀.symm j) hmem
      simp only [Equiv.apply_symm_apply] at hge
      have hbj : bstar = j := le_antisymm hge hj_le_bstar
      have hwi_j : w i = j := hw_i.trans hbj
      have hpi : p = i := w.injective (hwp.trans hwi_j.symm)
      rw [hpi]
    · push Not at hp0
      have hws : w (s₀.symm j) = j := by
        rw [hw_out (s₀.symm j) (Or.inr hp0), Equiv.apply_symm_apply]
      have hps : p = s₀.symm j := w.injective (hwp.trans hws.symm)
      rw [hps]
      exact le_of_lt hp0
  have hrev_p_le_i : Fin.rev p ≤ Fin.rev i := Fin.rev_le_rev.mpr hi_le_p
  have hrev_w_le : revConj w (Fin.rev i) ≤ revConj w (Fin.rev p) := by
    rw [revConj_apply, revConj_apply, Fin.rev_rev, Fin.rev_rev, hw_i, hwp]
    exact Fin.rev_le_rev.mpr hj_le_bstar
  -- Step 2: dual slideLeft via revConj
  set u_rev := slideRight (revConj w) (Fin.rev p) (Fin.rev i)
  have hu_spec :=
    slideRight_spec ((Fin.rev i).val - (Fin.rev p).val) (revConj w) (Fin.rev p) (Fin.rev i)
      rfl hrev_p_le_i hrev_w_le
  dsimp only at hu_spec
  rcases hu_spec with ⟨hu_i, _, hu_bruhat, hu_rank_out, hu_rank_spec⟩
  set s_max := revConj u_rev
  have hsmax_rev : revConj s_max = u_rev := revConj_revConj u_rev
  have hsmax_i : s_max i = j := by
    change Fin.rev (u_rev (Fin.rev i)) = j
    rw [hu_i, revConj_apply, Fin.rev_rev, Fin.rev_rev, hwp]
  have hsmax_bruhat_w : OMA.S_mo_390748.Bruhat s_max w := by
    rw [← bruhat_revConj_iff, hsmax_rev]
    exact hu_bruhat
  have hsmax_bruhat_s0 : OMA.S_mo_390748.Bruhat s_max s₀ :=
    bruhat_trans hsmax_bruhat_w hw_bruhat
  refine ⟨s_max, hsmax_bruhat_s0, hsmax_i, ?_⟩
  intro s hs_le hs_i x y
  change rankMat s x y ≤ rankMat s_max x y
  rcases lt_or_ge x i with hxi | hix
  · -- Region x < i: Step 2 preserves rankMat here
    have hstep2_eq : rankMat s_max x y = rankMat w x y := by
      have hx_lt : x.val + 1 < N := by
        have h1 : x.val < i.val := hxi
        have h2 : i.val < N := i.isLt
        omega
      by_cases hy : 0 < y.val
      · set x1 : Fin N := ⟨x.val + 1, hx_lt⟩
        set y1 : Fin N := ⟨y.val - 1, by omega⟩
        have hx1_le_i : x1 ≤ i := by
          change x.val + 1 ≤ i.val
          have : x.val < i.val := hxi
          omega
        have hrev_i_le : Fin.rev i ≤ Fin.rev x1 := Fin.rev_le_rev.mpr hx1_le_i
        have hreq :
            rankMat u_rev (Fin.rev x1) (Fin.rev y1) =
              rankMat (revConj w) (Fin.rev x1) (Fin.rev y1) :=
          hu_rank_out (Fin.rev x1) (Fin.rev y1) (Or.inr hrev_i_le)
        have hrel :
            rankMat s_max x y + rankMat (revConj w) (Fin.rev x1) (Fin.rev y1) =
              rankMat w x y + rankMat u_rev (Fin.rev x1) (Fin.rev y1) := by
          have h := rankMat_rel_revConj s_max w x y hx_lt hy
          dsimp only at h
          rw [hsmax_rev] at h
          exact h
        omega
      · have hy0 : y.val = 0 := by omega
        rw [rankMat_of_zero s_max x y hy0, rankMat_of_zero w x y hy0]
    rw [hstep2_eq]
    rcases hw_rank_spec x y with heq | ⟨hdrop, hax, _, hyb, hfor⟩
    · change rankMat w x y = rankMat s₀ x y at heq
      rw [heq]; exact hs_le x y
    · change rankMat w x y + 1 = rankMat s₀ x y at hdrop
      by_cases hyj : y ≤ j
      · -- Subcase 1a: y ≤ j
        have hs0_eq : rankMat s₀ x y = rankMat s₀ i y := by
          unfold rankMat
          congr 1
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · exact fun ⟨h1, h2⟩ => ⟨le_trans h1 (le_of_lt hxi), h2⟩
          · rintro ⟨hai, hya⟩
            refine ⟨?_, hya⟩
            by_contra hxa
            push Not at hxa
            have haz : astar < a := lt_of_le_of_lt hax hxa
            have hs0a_lt_j : s₀ a < j := hgt_astar_lt_j a haz hai
            have hs0a_lt_y : s₀ a < y :=
              hfor a hxa hai (lt_of_lt_of_le hs0a_lt_j hj_le_bstar)
            exact not_lt.mpr hya hs0a_lt_y
        have hs_lt : rankMat s x y + 1 ≤ rankMat s i y := by
          unfold rankMat
          have hsub :
              insert i (Finset.univ.filter fun a : Fin N => a ≤ x ∧ y ≤ s a) ⊆
                Finset.univ.filter fun a : Fin N => a ≤ i ∧ y ≤ s a := by
            intro a ha
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
            rcases ha with rfl | ⟨h1, h2⟩
            · exact ⟨le_refl _, by rw [hs_i]; exact hyj⟩
            · exact ⟨le_trans h1 (le_of_lt hxi), h2⟩
          have hi_not : i ∉ Finset.univ.filter fun a : Fin N => a ≤ x ∧ y ≤ s a := by
            simp [not_le.mpr hxi]
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hi_not] at hcard
          exact hcard
        have hle_iy := hs_le i y
        change rankMat s i y ≤ rankMat s₀ i y at hle_iy
        omega
      · -- Subcase 1b: j < y ≤ bstar
        push Not at hyj
        have hs0_eq : rankMat s₀ x y = rankMat s₀ i j := by
          unfold rankMat
          congr 1
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · exact fun ⟨h1, h2⟩ => ⟨le_trans h1 (le_of_lt hxi), le_trans (le_of_lt hyj) h2⟩
          · intro ha
            have haA : a ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
            exact ⟨le_trans (hA_le_astar a haA) hax, le_trans hyb (hA_bstar_le a haA)⟩
        have hs_lt : rankMat s x y + 1 ≤ rankMat s i j := by
          unfold rankMat
          have hsub :
              insert i (Finset.univ.filter fun a : Fin N => a ≤ x ∧ y ≤ s a) ⊆
                Finset.univ.filter fun a : Fin N => a ≤ i ∧ j ≤ s a := by
            intro a ha
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
            rcases ha with rfl | ⟨h1, h2⟩
            · exact ⟨le_refl _, by rw [hs_i]⟩
            · exact ⟨le_trans h1 (le_of_lt hxi), le_trans (le_of_lt hyj) h2⟩
          have hi_not : i ∉ Finset.univ.filter fun a : Fin N => a ≤ x ∧ y ≤ s a := by
            simp [not_le.mpr hxi]
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hi_not] at hcard
          exact hcard
        have hle_ij := hs_le i j
        change rankMat s i j ≤ rankMat s₀ i j at hle_ij
        omega
  · -- Region i ≤ x: Step 1 preserves rankMat here
    have hstep1_eq : rankMat w x y = rankMat s₀ x y := hw_rank_out x y (Or.inr hix)
    by_cases hx_lt : x.val + 1 < N
    · by_cases hy : 0 < y.val
      · set x1 : Fin N := ⟨x.val + 1, hx_lt⟩
        set y1 : Fin N := ⟨y.val - 1, by omega⟩
        have hrel :
            rankMat s_max x y + rankMat (revConj w) (Fin.rev x1) (Fin.rev y1) =
              rankMat w x y + rankMat u_rev (Fin.rev x1) (Fin.rev y1) := by
          have h := rankMat_rel_revConj s_max w x y hx_lt hy
          dsimp only at h
          rw [hsmax_rev] at h
          exact h
        rcases hu_rank_spec (Fin.rev x1) (Fin.rev y1) with heq | ⟨hdrop, hpx1, hx1i, hy1p, hfor⟩
        · change rankMat u_rev (Fin.rev x1) (Fin.rev y1) =
            rankMat (revConj w) (Fin.rev x1) (Fin.rev y1) at heq
          have hsmax_eq : rankMat s_max x y = rankMat s₀ x y := by omega
          rw [hsmax_eq]; exact hs_le x y
        · change rankMat u_rev (Fin.rev x1) (Fin.rev y1) + 1 =
            rankMat (revConj w) (Fin.rev x1) (Fin.rev y1) at hdrop
          have hsmax_drop : rankMat s_max x y + 1 = rankMat s₀ x y := by omega
          have hxp : x < p := by
            have hx1p : x1 ≤ p := Fin.rev_le_rev.mp hpx1
            change x.val < p.val
            have : x.val + 1 ≤ p.val := hx1p
            omega
          have hjy : j < y := by
            have hy1j : j ≤ y1 := by
              have := Fin.rev_le_rev.mp (by simpa [revConj_apply, hwp] using hy1p)
              exact this
            change j.val < y.val
            have : j.val ≤ y.val - 1 := hy1j
            omega
          have hwu_ge_y : ∀ u : Fin N, i ≤ u → u ≤ x → j < w u → y ≤ w u := by
            intro u hiu hux hju
            have hrev_x1_u : Fin.rev x1 < Fin.rev u := by
              refine Fin.rev_lt_rev.mpr ?_
              change u.val < x.val + 1
              have : u.val ≤ x.val := hux
              omega
            have hrev_u_i : Fin.rev u ≤ Fin.rev i := Fin.rev_le_rev.mpr hiu
            have hrev_wu : revConj w (Fin.rev u) < revConj w (Fin.rev p) := by
              simp only [revConj_apply, Fin.rev_rev, hwp]
              exact Fin.rev_lt_rev.mpr hju
            have hlt := hfor (Fin.rev u) hrev_x1_u hrev_u_i hrev_wu
            simp only [revConj_apply, Fin.rev_rev] at hlt
            have hy1_lt : y1 < w u := Fin.rev_lt_rev.mp hlt
            change y.val ≤ (w u).val
            have : y.val - 1 < (w u).val := hy1_lt
            omega
          have hwb_ge_y : y ≤ bstar := by
            have hbj_lt : j < bstar := by
              by_contra hle
              push Not at hle
              have hbj : bstar = j := le_antisymm hle hj_le_bstar
              have hwi_j : w i = j := hw_i.trans hbj
              have hpi : p = i := w.injective (hwp.trans hwi_j.symm)
              exact not_lt.mpr (hpi ▸ hix) hxp
            have := hwu_ge_y i (le_refl i) hix (by rw [hw_i]; exact hbj_lt)
            rwa [hw_i] at this
          have hs0_eq : rankMat s₀ x y = rankMat s₀ x j := by
            unfold rankMat
            congr 1
            ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · exact fun ⟨h1, h2⟩ => ⟨h1, le_trans (le_of_lt hjy) h2⟩
            · rintro ⟨hax, hja⟩
              refine ⟨hax, ?_⟩
              rcases le_or_gt a i with hai | hia
              · have haA : a ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hai, hja⟩
                exact le_trans hwb_ge_y (hA_bstar_le a haA)
              · have hwa : w a = s₀ a := hw_out a (Or.inr hia)
                have hne_ap : a ≠ p := ne_of_lt (lt_of_le_of_lt hax hxp)
                have hwa_ne : w a ≠ j := fun heq => hne_ap (w.injective (heq.trans hwp.symm))
                have hwa_gt : j < w a := lt_of_le_of_ne (hwa.symm ▸ hja) hwa_ne.symm
                have := hwu_ge_y a (le_of_lt hia) hax hwa_gt
                rwa [hwa] at this
          have hs_lt : rankMat s x y + 1 ≤ rankMat s x j := by
            unfold rankMat
            have hsub :
                insert i (Finset.univ.filter fun a : Fin N => a ≤ x ∧ y ≤ s a) ⊆
                  Finset.univ.filter fun a : Fin N => a ≤ x ∧ j ≤ s a := by
              intro a ha
              simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
              rcases ha with rfl | ⟨h1, h2⟩
              · exact ⟨hix, by rw [hs_i]⟩
              · exact ⟨h1, le_trans (le_of_lt hjy) h2⟩
            have hi_not : i ∉ Finset.univ.filter fun a : Fin N => a ≤ x ∧ y ≤ s a := by
              simp [hs_i, not_le.mpr hjy]
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hi_not] at hcard
            exact hcard
          have hle_xj := hs_le x j
          change rankMat s x j ≤ rankMat s₀ x j at hle_xj
          omega
      · have hy0 : y.val = 0 := by omega
        rw [rankMat_of_zero s x y hy0, rankMat_of_zero s_max x y hy0]
    · have hxN : x.val + 1 = N := by have := x.isLt; omega
      rw [rankMat_of_last s x y hxN, rankMat_of_last s_max x y hxN]

/-- Existence of a Bruhat maximum in `[e, s₀]_i^j` whenever `s₀` avoids `3412`. -/
private lemma exists_max_of_avoids3412 {N : ℕ} (s₀ : Equiv.Perm (Fin N))
    (hav : OMA.S_mo_390748.Avoids3412 s₀) (i j : Fin N)
    (hnonempty : ∃ s : Equiv.Perm (Fin N), OMA.S_mo_390748.Bruhat s s₀ ∧ s i = j) :
    ∃ s_max : Equiv.Perm (Fin N),
      OMA.S_mo_390748.Bruhat s_max s₀ ∧ s_max i = j ∧
      ∀ s : Equiv.Perm (Fin N), OMA.S_mo_390748.Bruhat s s₀ → s i = j →
        OMA.S_mo_390748.Bruhat s s_max := by
  by_cases hfix : s₀ i = j
  · exact ⟨s₀, bruhat_refl s₀, hfix, fun _ hs _ => hs⟩
  · rcases avoids3412_imp_decOnA_or_rev s₀ hav i j hfix with hdecA | hdecB
    · exact exists_max_of_decOnA s₀ i j hdecA hfix hnonempty
    · have hne_rev : revConj s₀ (Fin.rev i) ≠ Fin.rev j := by
        simp only [revConj_apply, Fin.rev_rev]
        intro heq
        exact hfix (Fin.rev_injective heq)
      have hne_nonempty :
          ∃ s' : Equiv.Perm (Fin N),
            OMA.S_mo_390748.Bruhat s' (revConj s₀) ∧ s' (Fin.rev i) = Fin.rev j := by
        rcases hnonempty with ⟨s, hs_le, hs_i⟩
        refine ⟨revConj s, (bruhat_revConj_iff s s₀).mpr hs_le, ?_⟩
        simp [revConj_apply, hs_i]
      rcases exists_max_of_decOnA (revConj s₀) (Fin.rev i) (Fin.rev j) hdecB hne_rev hne_nonempty
        with ⟨u_max, hu_le, hu_i, hu_max⟩
      refine ⟨revConj u_max, ?_, ?_, ?_⟩
      · rw [← bruhat_revConj_iff, revConj_revConj]
        exact hu_le
      · simp [revConj_apply, hu_i]
      · intro s hs_le hs_i
        rw [← bruhat_revConj_iff, revConj_revConj]
        refine hu_max (revConj s) ((bruhat_revConj_iff s s₀).mpr hs_le) ?_
        simp [revConj_apply, hs_i]

/-- Unflatten a permutation `r ∈ S_M` by inserting the entry `(i, j)`. -/
def unflatPerm {M : ℕ} (i j : Fin (M + 1)) (r : Equiv.Perm (Fin M)) :
    Equiv.Perm (Fin (M + 1)) :=
  (finSuccEquiv' i).trans ((Equiv.optionCongr r).trans (finSuccEquiv' j).symm)

private lemma unflatPerm_at_i {M : ℕ} (i j : Fin (M + 1)) (r : Equiv.Perm (Fin M)) :
    unflatPerm i j r i = j := by
  simp [unflatPerm]

private lemma unflatPerm_succAbove {M : ℕ} (i j : Fin (M + 1)) (r : Equiv.Perm (Fin M))
    (k : Fin M) :
    unflatPerm i j r (i.succAbove k) = j.succAbove (r k) := by
  simp [unflatPerm]

private lemma flat_unflatPerm {M : ℕ} (i j : Fin (M + 1)) (r : Equiv.Perm (Fin M)) :
    OMA.S_mo_390748.flat i j (unflatPerm i j r) = fun k => (r k : ℕ) := by
  funext k
  simp only [OMA.S_mo_390748.flat, unflatPerm_succAbove]
  set m := r k
  by_cases h : m.castSucc < j
  · have h1 : j.succAbove m = m.castSucc := Fin.succAbove_of_castSucc_lt j m h
    rw [h1]
    have hnot : ¬ j < m.castSucc := not_lt.mpr (le_of_lt h)
    simp [hnot]
  · push Not at h
    have h1 : j.succAbove m = m.succ := Fin.succAbove_of_le_castSucc j m h
    rw [h1]
    have hlt : j < m.succ := lt_of_le_of_lt h Fin.castSucc_lt_succ
    simp [hlt]

/-- Flatten a permutation `s ∈ S_{M+1}` satisfying `s i = j` to `S_M`. -/
private lemma exists_unflatPerm {M : ℕ} (i j : Fin (M + 1)) (s : Equiv.Perm (Fin (M + 1)))
    (hs : s i = j) :
    ∃ r : Equiv.Perm (Fin M), unflatPerm i j r = s := by
  set e : Equiv.Perm (Option (Fin M)) :=
    (finSuccEquiv' i).symm.trans (s.trans (finSuccEquiv' j))
  have he_none : e none = none := by
    simp [e, hs]
  have he_some : ∀ k : Fin M, (e (some k)).isSome := by
    intro k
    cases hk : e (some k) with
    | none =>
      have : some k = none := e.injective (hk.trans he_none.symm)
      cases this
    | some m => rfl
  have he_symm_none : e.symm none = none := by
    exact e.injective (by simp [he_none])
  have he_symm_some : ∀ m : Fin M, (e.symm (some m)).isSome := by
    intro m
    cases hm : e.symm (some m) with
    | none =>
      have : some m = none := e.symm.injective (hm.trans he_symm_none.symm)
      cases this
    | some k => rfl
  let r : Equiv.Perm (Fin M) :=
    { toFun := fun k => (e (some k)).get (he_some k)
      invFun := fun m => (e.symm (some m)).get (he_symm_some m)
      left_inv := fun k => by
        have h1 : some ((e (some k)).get (he_some k)) = e (some k) := Option.some_get _
        have h2 : e.symm (some ((e (some k)).get (he_some k))) = some k := by
          rw [h1]; exact e.symm_apply_apply (some k)
        exact Option.some.inj (by rw [Option.some_get, h2])
      right_inv := fun m => by
        have h1 : some ((e.symm (some m)).get (he_symm_some m)) = e.symm (some m) :=
          Option.some_get _
        have h2 : e (some ((e.symm (some m)).get (he_symm_some m))) = some m := by
          rw [h1]; exact e.apply_symm_apply (some m)
        exact Option.some.inj (by rw [Option.some_get, h2]) }
  refine ⟨r, ?_⟩
  refine Equiv.ext fun a => ?_
  by_cases ha : a = i
  · subst ha; rw [unflatPerm_at_i, hs]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq ha
    rw [unflatPerm_succAbove]
    have h1 : some (r k) = e (some k) := Option.some_get (he_some k)
    have h2 : (finSuccEquiv' j).symm (some (r k)) =
        (finSuccEquiv' j).symm (e (some k)) := congrArg _ h1
    simpa [e] using h2

private lemma rankMat_unflatPerm {M : ℕ} (i j : Fin (M + 1)) (r : Equiv.Perm (Fin M))
    (x y : Fin (M + 1)) :
    rankMat (unflatPerm i j r) x y =
      (if i ≤ x ∧ y ≤ j then 1 else 0) +
        (Finset.univ.filter fun k : Fin M => i.succAbove k ≤ x ∧ y ≤ j.succAbove (r k)).card := by
  unfold rankMat
  have hdisj :
      Disjoint
        (Finset.univ.filter fun a : Fin (M + 1) => a = i ∧ a ≤ x ∧ y ≤ unflatPerm i j r a)
        (Finset.univ.filter fun a : Fin (M + 1) => a ≠ i ∧ a ≤ x ∧ y ≤ unflatPerm i j r a) := by
    rw [Finset.disjoint_filter]
    intro a _ h1 h2
    exact h2.1 h1.1
  have hunion :
      (Finset.univ.filter fun a : Fin (M + 1) => a ≤ x ∧ y ≤ unflatPerm i j r a) =
        (Finset.univ.filter fun a : Fin (M + 1) => a = i ∧ a ≤ x ∧ y ≤ unflatPerm i j r a) ∪
          (Finset.univ.filter fun a : Fin (M + 1) => a ≠ i ∧ a ≤ x ∧ y ≤ unflatPerm i j r a) := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases ha : a = i <;> simp [ha]
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  congr 1
  · by_cases h : i ≤ x ∧ y ≤ j
    · rw [if_pos h]
      have heq :
          (Finset.univ.filter fun a : Fin (M + 1) => a = i ∧ a ≤ x ∧ y ≤ unflatPerm i j r a) =
            {i} := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · exact fun ha => ha.1
        · rintro rfl; exact ⟨rfl, h.1, by rw [unflatPerm_at_i]; exact h.2⟩
      rw [heq, Finset.card_singleton]
    · rw [if_neg h]
      have heq :
          (Finset.univ.filter fun a : Fin (M + 1) => a = i ∧ a ≤ x ∧ y ≤ unflatPerm i j r a) =
            ∅ := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, h1, h2⟩
        rw [unflatPerm_at_i] at h2
        exact h ⟨h1, h2⟩
      rw [heq, Finset.card_empty]
  · refine Finset.card_bij (fun a ha => (finSuccEquiv' i a).get ?_) ?_ ?_ ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq ha.1
      simp
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq ha.1
      simpa [unflatPerm_succAbove] using ha.2
    · intro a1 ha1 a2 ha2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2
      obtain ⟨k1, rfl⟩ := Fin.exists_succAbove_eq ha1.1
      obtain ⟨k2, rfl⟩ := Fin.exists_succAbove_eq ha2.1
      simp only [finSuccEquiv'_succAbove, Option.get_some] at heq
      rw [heq]
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨i.succAbove k, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, unflatPerm_succAbove]
      exact ⟨Fin.succAbove_ne i k, hk⟩

private lemma bruhat_unflatPerm_iff {M : ℕ} (i j : Fin (M + 1)) (r1 r2 : Equiv.Perm (Fin M)) :
    OMA.S_mo_390748.Bruhat (unflatPerm i j r1) (unflatPerm i j r2) ↔
      OMA.S_mo_390748.Bruhat r1 r2 := by
  constructor
  · intro h x' y'
    have hxy := h (i.succAbove x') (j.succAbove y')
    change rankMat (unflatPerm i j r1) _ _ ≤ rankMat (unflatPerm i j r2) _ _ at hxy
    rw [rankMat_unflatPerm, rankMat_unflatPerm] at hxy
    have hfilt : ∀ r : Equiv.Perm (Fin M),
        (Finset.univ.filter fun k : Fin M =>
          i.succAbove k ≤ i.succAbove x' ∧ j.succAbove y' ≤ j.succAbove (r k)) =
        (Finset.univ.filter fun k : Fin M => k ≤ x' ∧ y' ≤ r k) := by
      intro r
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        (Fin.strictMono_succAbove i).le_iff_le, (Fin.strictMono_succAbove j).le_iff_le]
    rw [hfilt r1, hfilt r2] at hxy
    change rankMat r1 x' y' ≤ rankMat r2 x' y'
    unfold rankMat
    omega
  · intro h x y
    change rankMat (unflatPerm i j r1) x y ≤ rankMat (unflatPerm i j r2) x y
    rw [rankMat_unflatPerm, rankMat_unflatPerm]
    -- Check if either the x-range or y-range in Fin M is empty
    by_cases hx_empty : ∀ k : Fin M, ¬ (i.succAbove k ≤ x)
    · have h0 : ∀ r : Equiv.Perm (Fin M),
          (Finset.univ.filter fun k : Fin M => i.succAbove k ≤ x ∧ y ≤ j.succAbove (r k)).card =
            0 := by
        intro r
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k _ hc
        exact hx_empty k hc.1
      rw [h0 r1, h0 r2]
    · by_cases hy_empty : ∀ m : Fin M, ¬ (y ≤ j.succAbove m)
      · have h0 : ∀ r : Equiv.Perm (Fin M),
            (Finset.univ.filter fun k : Fin M =>
              i.succAbove k ≤ x ∧ y ≤ j.succAbove (r k)).card = 0 := by
          intro r
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro k _ hc
          exact hy_empty (r k) hc.2
        rw [h0 r1, h0 r2]
      · push Not at hx_empty hy_empty
        set Sx := Finset.univ.filter fun k : Fin M => i.succAbove k ≤ x
        set Sy := Finset.univ.filter fun m : Fin M => y ≤ j.succAbove m
        have hSx : Sx.Nonempty := by
          rcases hx_empty with ⟨k, hk⟩
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
        have hSy : Sy.Nonempty := by
          rcases hy_empty with ⟨m, hm⟩
          exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
        set x' := Sx.max' hSx
        set y' := Sy.min' hSy
        have hx'_iff : ∀ k : Fin M, i.succAbove k ≤ x ↔ k ≤ x' := by
          intro k
          constructor
          · intro hk
            exact Finset.le_max' Sx k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
          · intro hk
            exact le_trans ((Fin.strictMono_succAbove i).monotone hk)
              (Finset.mem_filter.mp (Finset.max'_mem Sx hSx)).2
        have hy'_iff : ∀ m : Fin M, y ≤ j.succAbove m ↔ y' ≤ m := by
          intro m
          constructor
          · intro hm
            exact Finset.min'_le Sy m (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
          · intro hm
            exact le_trans (Finset.mem_filter.mp (Finset.min'_mem Sy hSy)).2
              ((Fin.strictMono_succAbove j).monotone hm)
        have hfilt : ∀ r : Equiv.Perm (Fin M),
            (Finset.univ.filter fun k : Fin M => i.succAbove k ≤ x ∧ y ≤ j.succAbove (r k)) =
            (Finset.univ.filter fun k : Fin M => k ≤ x' ∧ y' ≤ r k) := by
          intro r
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hx'_iff, hy'_iff]
        rw [hfilt r1, hfilt r2]
        have hle := h x' y'
        change rankMat r1 x' y' ≤ rankMat r2 x' y' at hle
        unfold rankMat at hle
        omega

end OMA_mo_390748_Proof

theorem OMA.solution : type_of% @OMA.S_mo_390748.main := by
  intro M s₀ hav i j hnonempty
  obtain ⟨s_max, hsmax_le, hsmax_i, hsmax_max⟩ :=
    OMA_mo_390748_Proof.exists_max_of_avoids3412 s₀ hav i j hnonempty
  obtain ⟨t, ht_eq⟩ := OMA_mo_390748_Proof.exists_unflatPerm i j s_max hsmax_i
  refine ⟨t, ?_⟩
  ext g
  constructor
  · rintro ⟨s, hs_le, hs_i, rfl⟩
    obtain ⟨r, hr_eq⟩ := OMA_mo_390748_Proof.exists_unflatPerm i j s hs_i
    refine ⟨r, ?_, ?_⟩
    · rw [← OMA_mo_390748_Proof.bruhat_unflatPerm_iff i j r t, hr_eq, ht_eq]
      exact hsmax_max s hs_le hs_i
    · rw [← hr_eq, OMA_mo_390748_Proof.flat_unflatPerm]
  · rintro ⟨r, hr_le, rfl⟩
    refine ⟨OMA_mo_390748_Proof.unflatPerm i j r, ?_,
      OMA_mo_390748_Proof.unflatPerm_at_i i j r,
      (OMA_mo_390748_Proof.flat_unflatPerm i j r).symm⟩
    have hle_max : OMA.S_mo_390748.Bruhat (OMA_mo_390748_Proof.unflatPerm i j r) s_max := by
      rw [← ht_eq, OMA_mo_390748_Proof.bruhat_unflatPerm_iff]
      exact hr_le
    exact OMA_mo_390748_Proof.bruhat_trans hle_max hsmax_le
