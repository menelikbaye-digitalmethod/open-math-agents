import OMAReductions.R_arxiv_2605_20131_R1

open scoped BigOperators Classical
open OMA.S_arxiv_2605_20131

namespace OMA.Proof_arxiv_2605_20131_R1_H1

section Bruhat

variable {n : ℕ}

lemma adj_lt {i j : Fin n} (hij : j.val = i.val + 1) : i < j :=
  Fin.lt_def.mpr (by omega)

lemma adj_ne {i j : Fin n} (hij : j.val = i.val + 1) : i ≠ j :=
  ne_of_lt (adj_lt hij)

lemma swap_preserves_lt {i j a b : Fin n} (hij : j.val = i.val + 1)
    (hab : a < b) (hne : (a, b) ≠ (i, j)) :
    Equiv.swap i j a < Equiv.swap i j b := by
  have ha : a.val < b.val := hab
  by_cases hai : a = i
  · rcases hai with rfl
    have hbj : b ≠ j := fun h => hne (by simp [h])
    have hb_gt : j.val < b.val := by
      have : b.val ≠ j.val := fun h => hbj (Fin.ext h)
      omega
    have hbi : b ≠ a := ne_of_gt hab
    simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hbi hbj]
    exact hb_gt
  · by_cases haj : a = j
    · rcases haj with rfl
      have hbi : b ≠ i := fun h => by subst h; omega
      have hbj : b ≠ a := ne_of_gt hab
      simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hbi hbj]
      exact Fin.lt_def.mpr (by omega)
    · by_cases hbi : b = i
      · subst hbi
        simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hai haj]
        exact Fin.lt_def.mpr (by omega)
      · by_cases hbj : b = j
        · subst hbj
          have ha_lt : a.val < i.val := by
            have : a.val ≠ i.val := fun h => hai (Fin.ext h)
            omega
          simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hai haj]
          exact ha_lt
        · simp [Equiv.swap_apply_of_ne_of_ne hai haj, Equiv.swap_apply_of_ne_of_ne hbi hbj]
          exact hab

lemma inversionCount_erase_swap {i j : Fin n} (hij : j.val = i.val + 1) (w : Perm n) :
    ((Finset.univ.filter fun pq : Fin n × Fin n => pq.1 < pq.2 ∧ w pq.2 < w pq.1).erase (i, j)).card =
    ((Finset.univ.filter fun pq : Fin n × Fin n => pq.1 < pq.2 ∧ (w * Equiv.swap i j) pq.2 < (w * Equiv.swap i j) pq.1).erase (i, j)).card := by
  let s := Equiv.swap i j
  refine Finset.card_bij (fun pq _ => (s pq.1, s pq.2)) ?_ ?_ ?_
  · intro pq hpq
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hpq ⊢
    rcases hpq with ⟨hne, hlt, hinv⟩
    refine ⟨?_, swap_preserves_lt hij hlt hne, ?_⟩
    · intro heq
      have h1 : s pq.1 = i := congrArg Prod.fst heq
      have h2 : s pq.2 = j := congrArg Prod.snd heq
      have hp1 : pq.1 = j := by simpa [s] using congrArg s h1
      have hp2 : pq.2 = i := by simpa [s] using congrArg s h2
      have : j < i := by simpa [hp1, hp2] using hlt
      exact not_lt.mpr (le_of_lt (adj_lt hij)) this
    · simpa [s, Equiv.Perm.mul_apply] using hinv
  · intro pq1 _ pq2 _ heq
    have h1 := congrArg (fun x => s x.1) heq
    have h2 := congrArg (fun x => s x.2) heq
    simp only [s, Equiv.swap_apply_self] at h1 h2
    exact Prod.ext h1 h2
  · intro pq hpq
    refine ⟨(s pq.1, s pq.2), ?_, by simp [s]⟩
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hpq ⊢
    rcases hpq with ⟨hne, hlt, hinv⟩
    refine ⟨?_, swap_preserves_lt hij hlt hne, ?_⟩
    · intro heq
      have h1 : s pq.1 = i := congrArg Prod.fst heq
      have h2 : s pq.2 = j := congrArg Prod.snd heq
      have hp1 : pq.1 = j := by simpa [s] using congrArg s h1
      have hp2 : pq.2 = i := by simpa [s] using congrArg s h2
      have : j < i := by simpa [hp1, hp2] using hlt
      exact not_lt.mpr (le_of_lt (adj_lt hij)) this
    · simpa [s, Equiv.Perm.mul_apply] using hinv

lemma inversionCount_swap_of_lt {i j : Fin n} (hij : j.val = i.val + 1) (w : Perm n)
    (hw : w i < w j) :
    inversionCount (w * Equiv.swap i j) = inversionCount w + 1 := by
  have h1 := inversionCount_erase_swap hij w
  set S1 := Finset.univ.filter fun pq : Fin n × Fin n => pq.1 < pq.2 ∧ w pq.2 < w pq.1
  set S2 := Finset.univ.filter fun pq : Fin n × Fin n =>
    pq.1 < pq.2 ∧ (w * Equiv.swap i j) pq.2 < (w * Equiv.swap i j) pq.1
  have hnot : (i, j) ∉ S1 := by
    simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
    intro h; exact not_lt.mpr (le_of_lt hw) h.2
  have hmem : (i, j) ∈ S2 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, adj_lt hij, by simpa [Equiv.Perm.mul_apply] using hw⟩
  rw [Finset.erase_eq_of_notMem hnot] at h1
  have h2 := Finset.card_erase_add_one hmem
  change S2.card = S1.card + 1
  omega

lemma inversionCount_swap_of_gt {i j : Fin n} (hij : j.val = i.val + 1) (w : Perm n)
    (hw : w j < w i) :
    inversionCount (w * Equiv.swap i j) + 1 = inversionCount w := by
  have h := inversionCount_swap_of_lt hij (w * Equiv.swap i j) (by
    simpa [Equiv.Perm.mul_apply] using hw)
  have hmul : w * Equiv.swap i j * Equiv.swap i j = w := by
    ext x; simp [Equiv.Perm.mul_apply]
  rw [hmul] at h
  exact h.symm

lemma inversionCount_swap_lt_iff {i j : Fin n} (hij : j.val = i.val + 1) (w : Perm n) :
    inversionCount (w * Equiv.swap i j) < inversionCount w ↔ w j < w i := by
  have hne : w i ≠ w j := fun h => adj_ne hij (w.injective h)
  rcases lt_or_gt_of_ne hne with h | h
  · have := inversionCount_swap_of_lt hij w h
    constructor <;> intro hc <;> omega
  · have := inversionCount_swap_of_gt hij w h
    constructor <;> intro hc <;> omega

lemma inversionCount_zero_iff (w : Perm n) : inversionCount w = 0 ↔ w = 1 := by
  constructor
  · intro h
    have hmono : ∀ a b : Fin n, a < b → w a < w b := by
      intro a b hab
      have hne : w a ≠ w b := fun heq => ne_of_lt hab (w.injective heq)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hlt
      · exfalso
        have hmem : (a, b) ∈ Finset.univ.filter (fun pq : Fin n × Fin n => pq.1 < pq.2 ∧ w pq.2 < w pq.1) := by
          simp [hab, hgt]
        have hpos := Finset.card_pos.mpr ⟨(a, b), hmem⟩
        exact (ne_of_gt hpos) h
    have hge : ∀ k : Fin n, k.val ≤ (w k).val := by
      intro k
      induction hk : k.val generalizing k with
      | zero => exact Nat.zero_le _
      | succ m ih =>
        let k' : Fin n := ⟨m, by omega⟩
        have hlt : k' < k := Fin.lt_def.mpr (by simp [k']; omega)
        have h1 : m ≤ (w k').val := ih k' rfl
        have h2 : (w k').val < (w k).val := hmono k' k hlt
        omega
    have heq : ∀ k : Fin n, w k = k := by
      intro k
      by_contra hne
      have hlt : k.val < (w k).val := lt_of_le_of_ne (hge k) (fun he => hne (Fin.ext he.symm))
      have hsum1 : ∑ x : Fin n, (w x).val = ∑ x : Fin n, x.val :=
        Equiv.sum_comp w (fun x : Fin n => x.val)
      have hsum2 : ∑ x : Fin n, x.val < ∑ x : Fin n, (w x).val :=
        Finset.sum_lt_sum (fun x _ => hge x) ⟨k, Finset.mem_univ k, hlt⟩
      omega
    ext k; exact congrArg Fin.val (heq k)
  · rintro rfl
    simp only [inversionCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro pq _ h
    exact not_lt.mpr (le_of_lt h.1) h.2

lemma exists_descent_of_ne_one {w : Perm n} (hw : w ≠ 1) :
    ∃ i j : Fin n, j.val = i.val + 1 ∧ w j < w i := by
  by_contra h
  push_neg at h
  have hle : ∀ a b : Fin n, a.val ≤ b.val → w a ≤ w b := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    induction d generalizing a b with
    | zero =>
      have : a = b := Fin.ext (by omega)
      subst this; exact le_rfl
    | succ d ih =>
      have ha1 : a.val + 1 < n := by omega
      let a' : Fin n := ⟨a.val + 1, ha1⟩
      have h1 : w a ≤ w a' := h a a' rfl
      have h2 : w a' ≤ w b := ih a' b (by simp [a']; omega) (by simp [a']; omega)
      exact le_trans h1 h2
  have h0 : inversionCount w = 0 := by
    simp only [inversionCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro pq _ hpq
    exact not_lt.mpr (hle pq.1 pq.2 (le_of_lt hpq.1)) hpq.2
  exact hw ((inversionCount_zero_iff w).mp h0)

lemma bruhatLE_refl (u : Perm n) : BruhatLE u u := fun _ _ => le_rfl

lemma bruhatLE_trans {u v w : Perm n} (huv : BruhatLE u v) (hvw : BruhatLE v w) : BruhatLE u w :=
  fun i j => le_trans (huv i j) (hvw i j)

lemma upperPrefixCount_swap_ne {i j a b : Fin n} (hij : j.val = i.val + 1) (ha : a ≠ i) (w : Perm n) :
    upperPrefixCount (w * Equiv.swap i j) a b = upperPrefixCount w a b := by
  let s := Equiv.swap i j
  refine Finset.card_bij (fun k _ => s k) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    refine ⟨?_, by simpa [s, Equiv.Perm.mul_apply] using hk.2⟩
    have hka : k.val ≤ a.val := hk.1
    have hai : a.val ≠ i.val := fun h => ha (Fin.ext h)
    by_cases hki : k = i
    · subst hki; simp [s, Equiv.swap_apply_left]; exact Fin.le_def.mpr (by omega)
    · by_cases hkj : k = j
      · subst hkj; simp [s, Equiv.swap_apply_right]; exact Fin.le_def.mpr (by omega)
      · simp [s, Equiv.swap_apply_of_ne_of_ne hki hkj]; exact hk.1
  · intro k1 _ k2 _ heq; exact s.injective heq
  · intro k hk
    refine ⟨s k, ?_, by simp [s]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    refine ⟨?_, by simpa [s, Equiv.Perm.mul_apply] using hk.2⟩
    have hka : k.val ≤ a.val := hk.1
    have hai : a.val ≠ i.val := fun h => ha (Fin.ext h)
    by_cases hki : k = i
    · subst hki; simp [s, Equiv.swap_apply_left]; exact Fin.le_def.mpr (by omega)
    · by_cases hkj : k = j
      · subst hkj; simp [s, Equiv.swap_apply_right]; exact Fin.le_def.mpr (by omega)
      · simp [s, Equiv.swap_apply_of_ne_of_ne hki hkj]; exact hk.1

lemma upperPrefixCount_succ {i j b : Fin n} (hij : j.val = i.val + 1) (w : Perm n) :
    upperPrefixCount w j b = upperPrefixCount w i b + (if b ≤ w j then 1 else 0) := by
  have hsplit : (Finset.univ.filter fun k : Fin n => k ≤ j ∧ b ≤ w k) =
      (Finset.univ.filter fun k : Fin n => k ≤ i ∧ b ≤ w k) ∪
      (if b ≤ w j then {j} else ∅) := by
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h
    · simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨hkj, hbk⟩
        have : k.val ≤ i.val ∨ k.val = j.val := by
          have : k.val ≤ j.val := hkj; omega
        rcases this with h1 | h2
        · left; exact ⟨h1, hbk⟩
        · right; exact Fin.ext h2
      · rintro (⟨hki, hbk⟩ | rfl)
        · exact ⟨le_trans hki (le_of_lt (adj_lt hij)), hbk⟩
        · exact ⟨le_rfl, h⟩
    · simp only [Finset.notMem_empty, or_false]
      constructor
      · rintro ⟨hkj, hbk⟩
        have : k ≠ j := fun heq => h (heq ▸ hbk)
        have : k.val ≠ j.val := fun heq => this (Fin.ext heq)
        exact ⟨Fin.le_def.mpr (by have : k.val ≤ j.val := hkj; omega), hbk⟩
      · rintro ⟨hki, hbk⟩
        exact ⟨le_trans hki (le_of_lt (adj_lt hij)), hbk⟩
  unfold upperPrefixCount
  rw [hsplit, Finset.card_union_of_disjoint]
  · split_ifs <;> simp
  · split_ifs with h
    · rw [Finset.disjoint_singleton_right]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      intro hji _; exact absurd hji (not_le.mpr (adj_lt hij))
    · exact Finset.disjoint_empty_right _

lemma upperPrefixCount_swap_at {i j b : Fin n} (hij : j.val = i.val + 1) (w : Perm n) :
    upperPrefixCount (w * Equiv.swap i j) i b + (if b ≤ w i then 1 else 0) =
    upperPrefixCount w i b + (if b ≤ w j then 1 else 0) := by
  have h1 := upperPrefixCount_succ hij w (b := b)
  have h2 := upperPrefixCount_succ hij (w * Equiv.swap i j) (b := b)
  have h3 := upperPrefixCount_swap_ne hij (ne_of_gt (adj_lt hij)) w (b := b)
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right] at h2
  omega

lemma bruhatLE_swap_of_gt {i j : Fin n} (hij : j.val = i.val + 1) (w : Perm n) (hw : w j < w i) :
    BruhatLE (w * Equiv.swap i j) w := by
  intro a b
  by_cases ha : a = i
  · rcases ha with rfl
    have h := upperPrefixCount_swap_at hij w (b := b)
    by_cases h1 : b ≤ w a <;> by_cases h2 : b ≤ w j
    · simp only [h1, h2, ↓reduceIte] at h; omega
    · simp only [h1, h2, ↓reduceIte] at h; omega
    · exfalso; exact h1 (le_trans h2 (le_of_lt hw))
    · simp only [h1, h2, ↓reduceIte] at h; omega
  · rw [upperPrefixCount_swap_ne hij ha]

lemma bruhatLE_lifting_lt {i j : Fin n} (hij : j.val = i.val + 1) {u v : Perm n}
    (huv : BruhatLE u v) (hu : u i < u j) (hv : v j < v i) :
    BruhatLE u (v * Equiv.swap i j) := by
  intro a b
  by_cases ha : a = i
  · rw [ha]
    have hvs := upperPrefixCount_swap_at hij v (b := b)
    have hle := huv i b
    by_cases hbvj : b ≤ v j
    · have hbvi : b ≤ v i := le_trans hbvj (le_of_lt hv)
      simp only [hbvj, hbvi, ↓reduceIte] at hvs; omega
    · by_cases hbvi : b ≤ v i
      · simp only [hbvj, hbvi, ↓reduceIte] at hvs
        by_contra hgt
        have heq : upperPrefixCount u i b = upperPrefixCount v i b := by omega
        have hj := huv j b
        rw [upperPrefixCount_succ hij u, upperPrefixCount_succ hij v] at hj
        simp only [hbvj, ↓reduceIte, add_zero] at hj
        have hbuj : ¬ b ≤ u j := by
          intro h; simp only [h, ↓reduceIte] at hj; omega
        have hbui : ¬ b ≤ u i := fun h => hbuj (le_trans h (le_of_lt hu))
        by_cases hi0 : i.val = 0
        · have hu0 : upperPrefixCount u i b = 0 := by
            simp only [upperPrefixCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro k _ hk
            have hki : k = i := Fin.ext (by have : k.val ≤ i.val := hk.1; omega)
            exact hbui (hki ▸ hk.2)
          have hv0 : 1 ≤ upperPrefixCount v i b :=
            Finset.card_pos.mpr ⟨i, by simp [hbvi]⟩
          omega
        · let i' : Fin n := ⟨i.val - 1, by omega⟩
          have hii' : i.val = i'.val + 1 := by simp [i']; omega
          have hi'_le := huv i' b
          have hu_s := upperPrefixCount_succ hii' u (b := b)
          have hv_s := upperPrefixCount_succ hii' v (b := b)
          simp only [hbui, hbvi, ↓reduceIte, add_zero] at hu_s hv_s
          omega
      · simp only [hbvj, hbvi, ↓reduceIte] at hvs; omega
  · rw [upperPrefixCount_swap_ne hij ha]; exact huv a b

lemma bruhatLE_lifting_gt {i j : Fin n} (hij : j.val = i.val + 1) {u v : Perm n}
    (huv : BruhatLE u v) (hu : u j < u i) (hv : v j < v i) :
    BruhatLE (u * Equiv.swap i j) (v * Equiv.swap i j) := by
  intro a b
  by_cases ha : a = i
  · rw [ha]
    have hus := upperPrefixCount_swap_at hij u (b := b)
    have hvs := upperPrefixCount_swap_at hij v (b := b)
    have hle := huv i b
    by_cases hbui : b ≤ u i
    · by_cases hbuj : b ≤ u j
      · simp only [hbui, hbuj, ↓reduceIte] at hus
        by_cases hbvj : b ≤ v j
        · have hbvi : b ≤ v i := le_trans hbvj (le_of_lt hv)
          simp only [hbvi, hbvj, ↓reduceIte] at hvs; omega
        · by_cases hbvi : b ≤ v i
          · simp only [hbvi, hbvj, ↓reduceIte] at hvs
            have hj := huv j b
            rw [upperPrefixCount_succ hij u, upperPrefixCount_succ hij v] at hj
            simp only [hbuj, hbvj, ↓reduceIte, add_zero] at hj
            omega
          · simp only [hbvi, hbvj, ↓reduceIte] at hvs; omega
      · simp only [hbui, hbuj, ↓reduceIte] at hus
        split_ifs at hvs <;> omega
    · have hbuj : ¬ b ≤ u j := fun h => hbui (le_trans h (le_of_lt hu))
      simp only [hbui, hbuj, ↓reduceIte] at hus
      have hult : u * Equiv.swap i j = u * Equiv.swap i j := rfl
      -- Need upperPrefixCount u i b ≤ upperPrefixCount (v * s) i b
      -- Note: (u * s) i = u j < u i = (u * s) j, and BruhatLE (u * s) v!
      have hstep := bruhatLE_lifting_lt hij (bruhatLE_trans (bruhatLE_swap_of_gt hij u hu) huv)
        (by simpa [Equiv.Perm.mul_apply] using hu) hv
      exact hstep i b
  · rw [upperPrefixCount_swap_ne hij ha, upperPrefixCount_swap_ne hij ha]; exact huv a b

lemma bruhatLE_one_iff (u : Perm n) : BruhatLE u 1 ↔ u = 1 := by
  constructor
  · intro h
    suffices ∀ k : Fin n, u k ≤ k by
      have heq : ∀ k : Fin n, u k = k := by
        intro k
        by_contra hne
        have hlt : u k < k := lt_of_le_of_ne (this k) hne
        have hsum1 : ∑ x : Fin n, (u x).val = ∑ x : Fin n, x.val :=
          Equiv.sum_comp u (fun x : Fin n => x.val)
        have hsum2 : ∑ x : Fin n, (u x).val < ∑ x : Fin n, x.val :=
          Finset.sum_lt_sum (fun x _ => this x) ⟨k, Finset.mem_univ k, hlt⟩
        omega
      ext k; exact congrArg Fin.val (heq k)
    intro k
    by_contra hgt
    push_neg at hgt
    have h1 : 1 ≤ upperPrefixCount u k (u k) :=
      Finset.card_pos.mpr ⟨k, by simp⟩
    have h2 : upperPrefixCount (1 : Perm n) k (u k) = 0 := by
      simp only [upperPrefixCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ hx
      have h1' : x ≤ k := hx.1
      have h2' : u k ≤ x := hx.2
      exact not_lt.mpr (le_trans h2' h1') hgt
    have := h k (u k)
    omega
  · rintro rfl; exact bruhatLE_refl 1

lemma bruhatLE_inversionCount {u v : Perm n} (huv : BruhatLE u v) :
    inversionCount u ≤ inversionCount v ∧ (u ≠ v → inversionCount u < inversionCount v) := by
  generalize hk : inversionCount v = k
  induction k using Nat.strong_induction_on generalizing u v with
  | h k ih =>
    by_cases hv1 : v = 1
    · subst hv1
      have hu1 := (bruhatLE_one_iff u).mp huv
      subst hu1
      exact ⟨by omega, fun h => absurd rfl h⟩
    · obtain ⟨i, j, hij, hvgt⟩ := exists_descent_of_ne_one hv1
      have hvs_lt : inversionCount (v * Equiv.swap i j) < k := by
        have := inversionCount_swap_of_gt hij v hvgt; omega
      have hune : u i ≠ u j := fun h => adj_ne hij (u.injective h)
      rcases lt_or_gt_of_ne hune with hult | hugt
      · have h1 := bruhatLE_lifting_lt hij huv hult hvgt
        have h2 := ih _ hvs_lt h1 rfl
        exact ⟨by omega, fun _ => by omega⟩
      · have h1 := bruhatLE_lifting_gt hij huv hugt hvgt
        have h2 := ih _ hvs_lt h1 rfl
        have hus := inversionCount_swap_of_gt hij u hugt
        have hvs := inversionCount_swap_of_gt hij v hvgt
        refine ⟨by omega, fun hne => ?_⟩
        have hne' : u * Equiv.swap i j ≠ v * Equiv.swap i j := fun heq =>
          hne (mul_right_cancel heq)
        have := h2.2 hne'
        omega

lemma bruhatLE_antisymm {u v : Perm n} (h1 : BruhatLE u v) (h2 : BruhatLE v u) : u = v := by
  by_contra hne
  have := (bruhatLE_inversionCount h1).2 hne
  have := (bruhatLE_inversionCount h2).1
  omega

lemma bruhatLE_of_swap_gt {i j : Fin n} (hij : j.val = i.val + 1) {u v : Perm n}
    (huvs : BruhatLE (u * Equiv.swap i j) (v * Equiv.swap i j))
    (hu : u j < u i) (hv : v j < v i) :
    BruhatLE u v := by
  intro a b
  by_cases ha : a = i
  · rw [ha]
    have hus := upperPrefixCount_swap_at hij u (b := b)
    have hvs := upperPrefixCount_swap_at hij v (b := b)
    have hle := huvs i b
    by_cases hbvj : b ≤ v j
    · have hbvi : b ≤ v i := le_trans hbvj (le_of_lt hv)
      simp only [hbvi, hbvj, ↓reduceIte] at hvs
      by_cases hbui : b ≤ u i
      · by_cases hbuj : b ≤ u j
        · simp only [hbui, hbuj, ↓reduceIte] at hus; omega
        · simp only [hbui, hbuj, ↓reduceIte] at hus
          by_contra hgt
          have heq : upperPrefixCount (u * Equiv.swap i j) i b =
              upperPrefixCount (v * Equiv.swap i j) i b := by omega
          by_cases hi0 : i.val = 0
          · have hu0 : upperPrefixCount (u * Equiv.swap i j) i b = 0 := by
              simp only [upperPrefixCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro k _ hk
              have hki : k = i := Fin.ext (by have : k.val ≤ i.val := hk.1; omega)
              subst hki
              simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] at hk
              exact hbuj hk.2
            have hv0 : 1 ≤ upperPrefixCount (v * Equiv.swap i j) i b :=
              Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl,
                by simpa [Equiv.Perm.mul_apply] using hbvj⟩⟩
            omega
          · let i' : Fin n := ⟨i.val - 1, by omega⟩
            have hii' : i.val = i'.val + 1 := by simp [i']; omega
            have hi'_le := huvs i' b
            have hu_s := upperPrefixCount_succ hii' (u * Equiv.swap i j) (b := b)
            have hv_s := upperPrefixCount_succ hii' (v * Equiv.swap i j) (b := b)
            simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hbuj, hbvj,
              ↓reduceIte, add_zero] at hu_s hv_s
            omega
      · have hbuj : ¬ b ≤ u j := fun h => hbui (le_trans h (le_of_lt hu))
        simp only [hbui, hbuj, ↓reduceIte] at hus; omega
    · by_cases hbvi : b ≤ v i
      · simp only [hbvi, hbvj, ↓reduceIte] at hvs
        split_ifs at hus <;> omega
      · simp only [hbvi, hbvj, ↓reduceIte] at hvs
        by_cases hbui : b ≤ u i
        · have hj := huvs j b
          rw [upperPrefixCount_succ hij (u * Equiv.swap i j),
              upperPrefixCount_succ hij (v * Equiv.swap i j)] at hj
          simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right, hbui, hbvi,
            ↓reduceIte, add_zero] at hj
          split_ifs at hus <;> omega
        · have hbuj : ¬ b ≤ u j := fun h => hbui (le_trans h (le_of_lt hu))
          simp only [hbui, hbuj, ↓reduceIte] at hus; omega
  · have := huvs a b
    rw [upperPrefixCount_swap_ne hij ha, upperPrefixCount_swap_ne hij ha] at this
    exact this

end Bruhat

section RPolys

variable {n : ℕ}

noncomputable def heckeM (i j : Fin n) (f : Perm n → Polynomial ℤ) : Perm n → Polynomial ℤ :=
  fun u =>
    if u j < u i then f (u * Equiv.swap i j)
    else Polynomial.X * f (u * Equiv.swap i j) + (Polynomial.X - 1) * f u

lemma swap_comm_of_disjoint {i1 j1 i2 j2 : Fin n}
    (h1 : i1 ≠ i2) (h2 : i1 ≠ j2) (h3 : j1 ≠ i2) (h4 : j1 ≠ j2) :
    Equiv.swap i1 j1 * Equiv.swap i2 j2 = Equiv.swap i2 j2 * Equiv.swap i1 j1 := by
  ext x
  simp only [Equiv.Perm.mul_apply]
  by_cases hx1 : x = i1
  · subst hx1
    simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
  · by_cases hx2 : x = j1
    · subst hx2
      simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
    · by_cases hx3 : x = i2
      · subst hx3
        simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1.symm h3.symm,
          Equiv.swap_apply_of_ne_of_ne h2.symm h4.symm]
      · by_cases hx4 : x = j2
        · subst hx4
          simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h1.symm h3.symm,
            Equiv.swap_apply_of_ne_of_ne h2.symm h4.symm]
        · simp [Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_of_ne_of_ne hx3 hx4]

lemma heckeM_comm {i1 j1 i2 j2 : Fin n}
    (h1 : i1 ≠ i2) (h2 : i1 ≠ j2) (h3 : j1 ≠ i2) (h4 : j1 ≠ j2)
    (f : Perm n → Polynomial ℤ) :
    heckeM i1 j1 (heckeM i2 j2 f) = heckeM i2 j2 (heckeM i1 j1 f) := by
  funext u
  have hcomm : u * Equiv.swap i1 j1 * Equiv.swap i2 j2 = u * Equiv.swap i2 j2 * Equiv.swap i1 j1 := by
    rw [mul_assoc, mul_assoc, swap_comm_of_disjoint h1 h2 h3 h4]
  simp only [heckeM, Equiv.Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4,
    Equiv.swap_apply_of_ne_of_ne h1.symm h3.symm, Equiv.swap_apply_of_ne_of_ne h2.symm h4.symm]
  split_ifs <;> simp only [hcomm] <;> ring

lemma swap_braid {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    Equiv.swap i j * Equiv.swap j k * Equiv.swap i j =
    Equiv.swap j k * Equiv.swap i j * Equiv.swap j k := by
  ext x
  simp only [Equiv.Perm.mul_apply]
  by_cases hxi : x = i
  · subst hxi
    simp [Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hij hik, Equiv.swap_apply_of_ne_of_ne hjk.symm hik.symm,
      Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm]
  · by_cases hxj : x = j
    · subst hxj
      simp [Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hij hik, Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm]
    · by_cases hxk : x = k
      · subst hxk
        simp [Equiv.swap_apply_left, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne hij hik, Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm]
      · simp [Equiv.swap_apply_of_ne_of_ne hxi hxj, Equiv.swap_apply_of_ne_of_ne hxj hxk]

lemma heckeM_braid {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (f : Perm n → Polynomial ℤ) :
    heckeM i j (heckeM j k (heckeM i j f)) = heckeM j k (heckeM i j (heckeM j k f)) := by
  funext u
  set s1 := Equiv.swap i j
  set s2 := Equiv.swap j k
  have hs1s2 : s1 * s2 * s1 = s2 * s1 * s2 := swap_braid hij hjk hik
  have h121 : u * Equiv.swap i j * Equiv.swap j k * Equiv.swap i j =
      u * Equiv.swap j k * Equiv.swap i j * Equiv.swap j k := by
    have hb := swap_braid hij hjk hik
    calc u * Equiv.swap i j * Equiv.swap j k * Equiv.swap i j
        = u * (Equiv.swap i j * Equiv.swap j k * Equiv.swap i j) := by simp only [mul_assoc]
      _ = u * (Equiv.swap j k * Equiv.swap i j * Equiv.swap j k) := by rw [hb]
      _ = u * Equiv.swap j k * Equiv.swap i j * Equiv.swap j k := by simp only [mul_assoc]
  have hne_ab : u i ≠ u j := fun h => hij (u.injective h)
  have hne_bc : u j ≠ u k := fun h => hjk (u.injective h)
  have hne_ac : u i ≠ u k := fun h => hik (u.injective h)
  have hs1_sq : u * Equiv.swap i j * Equiv.swap i j = u := by ext x; simp
  have hs2_sq : u * Equiv.swap j k * Equiv.swap j k = u := by ext x; simp
  simp only [heckeM, Equiv.Perm.mul_apply]
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hij hik, Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm,
    Equiv.swap_apply_of_ne_of_ne hjk.symm hik.symm]
  rcases lt_or_gt_of_ne hne_ab with hab | hba <;>
  rcases lt_or_gt_of_ne hne_bc with hbc | hcb <;>
  rcases lt_or_gt_of_ne hne_ac with hac | hca
  · simp only [hab, hbc, hac, not_lt.mpr (le_of_lt hab), not_lt.mpr (le_of_lt hbc),
      not_lt.mpr (le_of_lt hac), ↓reduceIte, h121, hs1_sq, hs2_sq]; try ring
  · exact False.elim (not_lt.mpr (le_of_lt (lt_trans hab hbc)) hca)
  · simp only [hab, hcb, hac, not_lt.mpr (le_of_lt hab), not_lt.mpr (le_of_lt hcb),
      not_lt.mpr (le_of_lt hac), ↓reduceIte, h121, hs1_sq, hs2_sq]; try ring
  · simp only [hab, hcb, hca, not_lt.mpr (le_of_lt hab), not_lt.mpr (le_of_lt hcb),
      not_lt.mpr (le_of_lt hca), ↓reduceIte, h121, hs1_sq, hs2_sq]; try ring
  · simp only [hba, hbc, hac, not_lt.mpr (le_of_lt hba), not_lt.mpr (le_of_lt hbc),
      not_lt.mpr (le_of_lt hac), ↓reduceIte, h121, hs1_sq, hs2_sq]; try ring
  · simp only [hba, hbc, hca, not_lt.mpr (le_of_lt hba), not_lt.mpr (le_of_lt hbc),
      not_lt.mpr (le_of_lt hca), ↓reduceIte, h121, hs1_sq, hs2_sq]; try ring
  · exact False.elim (not_lt.mpr (le_of_lt (lt_trans hcb hba)) hac)
  · simp only [hba, hcb, hca, not_lt.mpr (le_of_lt hba), not_lt.mpr (le_of_lt hcb),
      not_lt.mpr (le_of_lt hca), ↓reduceIte, h121, hs1_sq, hs2_sq]; try ring

noncomputable def R_step : ℕ → Perm n → Perm n → Polynomial ℤ
  | 0, v, u => if u = v then 1 else 0
  | m + 1, v, u =>
    if h : v = 1 then (if u = 1 then 1 else 0)
    else
      let i := (exists_descent_of_ne_one h).choose
      let j := (exists_descent_of_ne_one h).choose_spec.choose
      heckeM i j (R_step m (v * Equiv.swap i j)) u

noncomputable def R_poly (u v : Perm n) : Polynomial ℤ :=
  R_step (inversionCount v) v u

lemma R_poly_one (u : Perm n) : R_poly u (1 : Perm n) = if u = 1 then 1 else 0 := by
  simp [R_poly, (inversionCount_zero_iff (1 : Perm n)).mpr rfl, R_step]

lemma R_poly_descent (v : Perm n) :
    ∀ (i j : Fin n), j.val = i.val + 1 → v j < v i →
      ∀ u : Perm n, R_poly u v = heckeM i j (fun w => R_poly w (v * Equiv.swap i j)) u := by
  generalize hm : inversionCount v = m
  induction m using Nat.strong_induction_on generalizing v with
  | h m ih =>
    intro i j hij hvgt u
    have hv1 : v ≠ 1 := by
      intro h1; subst h1; exact not_lt.mpr (le_of_lt (adj_lt hij)) hvgt
    have hmpos : 0 < m := by
      have := inversionCount_swap_of_gt hij v hvgt; omega
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hmpos)
    let i0 := (exists_descent_of_ne_one hv1).choose
    let j0 := (exists_descent_of_ne_one hv1).choose_spec.choose
    have hij0 : j0.val = i0.val + 1 := (exists_descent_of_ne_one hv1).choose_spec.choose_spec.1
    have hvgt0 : v j0 < v i0 := (exists_descent_of_ne_one hv1).choose_spec.choose_spec.2
    have hvs0_len : inversionCount (v * Equiv.swap i0 j0) = m' := by
      have := inversionCount_swap_of_gt hij0 v hvgt0; omega
    have hvs_len : inversionCount (v * Equiv.swap i j) = m' := by
      have := inversionCount_swap_of_gt hij v hvgt; omega
    have hdef : R_poly u v = heckeM i0 j0 (fun w => R_poly w (v * Equiv.swap i0 j0)) u := by
      simp only [R_poly, hm, R_step, hv1, ↓reduceDIte]
      change heckeM i0 j0 (R_step m' (v * Equiv.swap i0 j0)) u =
        heckeM i0 j0 (fun w => R_step (inversionCount (v * Equiv.swap i0 j0)) (v * Equiv.swap i0 j0) w) u
      rw [hvs0_len]
    rw [hdef]
    by_cases heq : i = i0
    · have hj_eq : j = j0 := Fin.ext (by omega)
      subst heq; subst hj_eq; rfl
    · by_cases hadj1 : j = i0
      · rw [← hadj1] at hij0 hvgt0 hvs0_len ⊢
        have hij_ne : i ≠ j := adj_ne hij
        have hjk_ne : j ≠ j0 := adj_ne hij0
        have hik_ne : i ≠ j0 := Fin.ne_of_val_ne (by omega)
        set s1 := Equiv.swap i j
        set s2 := Equiv.swap j j0
        have hv1_lt : (v * s2) j < (v * s2) i := by
          simp only [s2, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne hij_ne hik_ne]
          exact lt_trans hvgt0 hvgt
        have hv2_lt : (v * s2 * s1) j0 < (v * s2 * s1) j := by
          simp only [s1, s2, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne hij_ne hik_ne,
            Equiv.swap_apply_of_ne_of_ne hik_ne.symm hjk_ne.symm]
          exact hvgt
        have hv3_lt : (v * s1) j0 < (v * s1) j := by
          simp only [s1, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne hik_ne.symm hjk_ne.symm]
          exact lt_trans hvgt0 hvgt
        have hv4_lt : (v * s1 * s2) j < (v * s1 * s2) i := by
          simp only [s1, s2, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne hij_ne hik_ne,
            Equiv.swap_apply_of_ne_of_ne hik_ne.symm hjk_ne.symm]
          exact hvgt0
        have hlen2 : inversionCount (v * s2 * s1) < m' + 1 := by
          have hA : inversionCount (v * s2 * s1) + 1 = inversionCount (v * s2) :=
            inversionCount_swap_of_gt hij (v * s2) hv1_lt
          have hB : inversionCount (v * s2) = m' := hvs0_len
          omega
        have hlen3 : inversionCount (v * s1 * s2) < m' + 1 := by
          have hA : inversionCount (v * s1 * s2) + 1 = inversionCount (v * s1) :=
            inversionCount_swap_of_gt hij0 (v * s1) hv3_lt
          have hB : inversionCount (v * s1) = m' := hvs_len
          omega
        have h1 : (fun w => R_poly w (v * s2)) = heckeM i j (fun w => R_poly w (v * s2 * s1)) :=
          funext (ih m' (by omega) (v * s2) hvs0_len i j hij hv1_lt)
        have h2 : (fun w => R_poly w (v * s2 * s1)) = heckeM j j0 (fun w => R_poly w (v * s2 * s1 * s2)) :=
          funext (ih _ hlen2 (v * s2 * s1) rfl j j0 hij0 hv2_lt)
        have h3 : (fun w => R_poly w (v * s1)) = heckeM j j0 (fun w => R_poly w (v * s1 * s2)) :=
          funext (ih m' (by omega) (v * s1) hvs_len j j0 hij0 hv3_lt)
        have h4 : (fun w => R_poly w (v * s1 * s2)) = heckeM i j (fun w => R_poly w (v * s1 * s2 * s1)) :=
          funext (ih _ hlen3 (v * s1 * s2) rfl i j hij hv4_lt)
        have hbraid_v : v * s2 * s1 * s2 = v * s1 * s2 * s1 := by
          have hb : s2 * s1 * s2 = s1 * s2 * s1 := (swap_braid hij_ne hjk_ne hik_ne).symm
          calc v * s2 * s1 * s2 = v * (s2 * s1 * s2) := by simp only [mul_assoc]
            _ = v * (s1 * s2 * s1) := by rw [hb]
            _ = v * s1 * s2 * s1 := by simp only [mul_assoc]
        change heckeM j j0 (fun w => R_poly w (v * s2)) u = heckeM i j (fun w => R_poly w (v * s1)) u
        rw [h1, h2, h3, h4, hbraid_v]
        exact congrFun (heckeM_braid hij_ne hjk_ne hik_ne _).symm u
      · by_cases hadj2 : j0 = i
        · subst hadj2
          have hij_ne : i0 ≠ j0 := adj_ne hij0
          have hjk_ne : j0 ≠ j := adj_ne hij
          have hik_ne : i0 ≠ j := Fin.ne_of_val_ne (by omega)
          set s1 := Equiv.swap i0 j0
          set s2 := Equiv.swap j0 j
          have hv1_lt : (v * s1) j < (v * s1) j0 := by
            simp only [s1, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne hik_ne.symm hjk_ne.symm]
            exact lt_trans hvgt hvgt0
          have hv2_lt : (v * s1 * s2) j0 < (v * s1 * s2) i0 := by
            simp only [s1, s2, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne hij_ne hik_ne,
              Equiv.swap_apply_of_ne_of_ne hik_ne.symm hjk_ne.symm]
            exact hvgt
          have hv3_lt : (v * s2) j0 < (v * s2) i0 := by
            simp only [s2, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne hij_ne hik_ne]
            exact lt_trans hvgt hvgt0
          have hv4_lt : (v * s2 * s1) j < (v * s2 * s1) j0 := by
            simp only [s1, s2, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne hij_ne hik_ne,
              Equiv.swap_apply_of_ne_of_ne hik_ne.symm hjk_ne.symm]
            exact hvgt0
          have hlen2 : inversionCount (v * s1 * s2) < m' + 1 := by
            have hA : inversionCount (v * s1 * s2) + 1 = inversionCount (v * s1) :=
              inversionCount_swap_of_gt hij (v * s1) hv1_lt
            have hB : inversionCount (v * s1) = m' := hvs0_len
            omega
          have hlen3 : inversionCount (v * s2 * s1) < m' + 1 := by
            have hA : inversionCount (v * s2 * s1) + 1 = inversionCount (v * s2) :=
              inversionCount_swap_of_gt hij0 (v * s2) hv3_lt
            have hB : inversionCount (v * s2) = m' := hvs_len
            omega
          have h1 : (fun w => R_poly w (v * s1)) = heckeM j0 j (fun w => R_poly w (v * s1 * s2)) :=
            funext (ih m' (by omega) (v * s1) hvs0_len j0 j hij hv1_lt)
          have h2 : (fun w => R_poly w (v * s1 * s2)) = heckeM i0 j0 (fun w => R_poly w (v * s1 * s2 * s1)) :=
            funext (ih _ hlen2 (v * s1 * s2) rfl i0 j0 hij0 hv2_lt)
          have h3 : (fun w => R_poly w (v * s2)) = heckeM i0 j0 (fun w => R_poly w (v * s2 * s1)) :=
            funext (ih m' (by omega) (v * s2) hvs_len i0 j0 hij0 hv3_lt)
          have h4 : (fun w => R_poly w (v * s2 * s1)) = heckeM j0 j (fun w => R_poly w (v * s2 * s1 * s2)) :=
            funext (ih _ hlen3 (v * s2 * s1) rfl j0 j hij hv4_lt)
          have hbraid_v : v * s1 * s2 * s1 = v * s2 * s1 * s2 := by
            have hb : s1 * s2 * s1 = s2 * s1 * s2 := swap_braid hij_ne hjk_ne hik_ne
            calc v * s1 * s2 * s1 = v * (s1 * s2 * s1) := by simp only [mul_assoc]
              _ = v * (s2 * s1 * s2) := by rw [hb]
              _ = v * s2 * s1 * s2 := by simp only [mul_assoc]
          change heckeM i0 j0 (fun w => R_poly w (v * s1)) u = heckeM j0 j (fun w => R_poly w (v * s2)) u
          rw [h1, h2, h3, h4, hbraid_v]
          exact congrFun (heckeM_braid hij_ne hjk_ne hik_ne _) u
        · have hd1 : i0 ≠ i := fun h => heq h.symm
          have hd2 : i0 ≠ j := fun h => hadj1 h.symm
          have hd3 : j0 ≠ i := hadj2
          have hd4 : j0 ≠ j := Fin.ne_of_val_ne (by omega)
          have hv1_lt : (v * Equiv.swap i0 j0) j < (v * Equiv.swap i0 j0) i := by
            simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hd1.symm hd3.symm,
              Equiv.swap_apply_of_ne_of_ne hd2.symm hd4.symm] using hvgt
          have hv2_lt : (v * Equiv.swap i j) j0 < (v * Equiv.swap i j) i0 := by
            simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hd1 hd2,
              Equiv.swap_apply_of_ne_of_ne hd3 hd4] using hvgt0
          have h1 : (fun w => R_poly w (v * Equiv.swap i0 j0)) =
              heckeM i j (fun w => R_poly w (v * Equiv.swap i0 j0 * Equiv.swap i j)) :=
            funext (ih m' (by omega) (v * Equiv.swap i0 j0) hvs0_len i j hij hv1_lt)
          have h2 : (fun w => R_poly w (v * Equiv.swap i j)) =
              heckeM i0 j0 (fun w => R_poly w (v * Equiv.swap i j * Equiv.swap i0 j0)) :=
            funext (ih m' (by omega) (v * Equiv.swap i j) hvs_len i0 j0 hij0 hv2_lt)
          have hcomm_v : v * Equiv.swap i0 j0 * Equiv.swap i j = v * Equiv.swap i j * Equiv.swap i0 j0 := by
            rw [mul_assoc, mul_assoc, swap_comm_of_disjoint hd1 hd2 hd3 hd4]
          rw [h1, h2, hcomm_v]
          exact congrFun (heckeM_comm hd1 hd2 hd3 hd4 _) u

lemma R_poly_self (u : Perm n) : R_poly u u = 1 := by
  generalize hm : inversionCount u = m
  induction m using Nat.strong_induction_on generalizing u with
  | h m ih =>
    by_cases hu1 : u = 1
    · subst hu1; simp [R_poly_one]
    · obtain ⟨i, j, hij, hugt⟩ := exists_descent_of_ne_one hu1
      rw [R_poly_descent u i j hij hugt u]
      simp only [heckeM, hugt, ↓reduceIte]
      have hlen : inversionCount (u * Equiv.swap i j) < m := by
        have := inversionCount_swap_of_gt hij u hugt; omega
      exact ih _ hlen _ rfl

lemma R_poly_eq_zero_of_not_bruhatLE (u v : Perm n) (h : ¬ BruhatLE u v) : R_poly u v = 0 := by
  generalize hm : inversionCount v = m
  induction m using Nat.strong_induction_on generalizing u v with
  | h m ih =>
    by_cases hv1 : v = 1
    · subst hv1
      have hu1 : u ≠ 1 := fun h1 => h (h1 ▸ bruhatLE_refl 1)
      simp [R_poly_one, hu1]
    · obtain ⟨i, j, hij, hvgt⟩ := exists_descent_of_ne_one hv1
      rw [R_poly_descent v i j hij hvgt u]
      have hlen : inversionCount (v * Equiv.swap i j) < m := by
        have := inversionCount_swap_of_gt hij v hvgt; omega
      simp only [heckeM]
      split_ifs with hugt
      · exact ih _ hlen _ _ (fun hle => h (bruhatLE_of_swap_gt hij hle hugt hvgt)) rfl
      · have hult : u i < u j := lt_of_le_of_ne (not_lt.mp hugt) (fun heq => adj_ne hij (u.injective heq))
        have h1 : ¬ BruhatLE (u * Equiv.swap i j) (v * Equiv.swap i j) := by
          intro hle
          have hle1 : BruhatLE u (u * Equiv.swap i j) := by
            have := bruhatLE_swap_of_gt hij (u * Equiv.swap i j) (by simpa [Equiv.Perm.mul_apply] using hult)
            simpa [mul_assoc] using this
          exact h (bruhatLE_trans (bruhatLE_trans hle1 hle) (bruhatLE_swap_of_gt hij v hvgt))
        have h2 : ¬ BruhatLE u (v * Equiv.swap i j) := fun hle =>
          h (bruhatLE_trans hle (bruhatLE_swap_of_gt hij v hvgt))
        rw [ih _ hlen _ _ h1 rfl, ih _ hlen _ _ h2 rfl]
        simp

lemma R_poly_is_RPolynomials : RPolynomials (R_poly (n := n)) := by
  refine ⟨R_poly_self, R_poly_eq_zero_of_not_bruhatLE, ?_⟩
  intro u v i j hij
  dsimp only
  intro hvlt
  have hvgt : v j < v i := (inversionCount_swap_lt_iff hij v).mp hvlt
  rw [R_poly_descent v i j hij hvgt u]
  simp only [heckeM, inversionCount_swap_lt_iff hij u]

lemma R_poly_natDegree_le (u v : Perm n) :
    (R_poly u v).natDegree ≤ inversionCount v - inversionCount u := by
  generalize hm : inversionCount v = m
  induction m using Nat.strong_induction_on generalizing u v with
  | h m ih =>
    by_cases hv1 : v = 1
    · subst hv1; simp [R_poly_one]; split_ifs <;> simp
    · obtain ⟨i, j, hij, hvgt⟩ := exists_descent_of_ne_one hv1
      rw [R_poly_descent v i j hij hvgt u]
      have hvs := inversionCount_swap_of_gt hij v hvgt
      have hlen : inversionCount (v * Equiv.swap i j) < m := by omega
      simp only [heckeM]
      split_ifs with hugt
      · have hus := inversionCount_swap_of_gt hij u hugt
        have := ih _ hlen (u * Equiv.swap i j) (v * Equiv.swap i j) rfl
        omega
      · have hult : u i < u j := lt_of_le_of_ne (not_lt.mp hugt) (fun heq => adj_ne hij (u.injective heq))
        have hus := inversionCount_swap_of_lt hij u hult
        have h1 := ih _ hlen (u * Equiv.swap i j) (v * Equiv.swap i j) rfl
        have h2 := ih _ hlen u (v * Equiv.swap i j) rfl
        by_cases huv : BruhatLE u v
        · have huv_ne : u ≠ v := fun heq => not_lt.mpr (le_of_lt hult) (heq ▸ hvgt)
          have huv_lt := (bruhatLE_inversionCount huv).2 huv_ne
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
          · by_cases hzero : R_poly (u * Equiv.swap i j) (v * Equiv.swap i j) = 0
            · simp [hzero]
            · have hle_us : BruhatLE (u * Equiv.swap i j) (v * Equiv.swap i j) := by
                by_contra hnot; exact hzero (R_poly_eq_zero_of_not_bruhatLE _ _ hnot)
              have hlen_us := (bruhatLE_inversionCount hle_us).1
              have := Polynomial.natDegree_mul_le (p := Polynomial.X)
                (q := R_poly (u * Equiv.swap i j) (v * Equiv.swap i j))
              simp only [Polynomial.natDegree_X] at this
              omega
          · have := Polynomial.natDegree_mul_le (p := Polynomial.X - 1)
              (q := R_poly u (v * Equiv.swap i j))
            have hX1 : (Polynomial.X - 1 : Polynomial ℤ).natDegree ≤ 1 := by
              simpa using Polynomial.natDegree_sub_le (Polynomial.X : Polynomial ℤ) 1
            omega
        · rw [R_poly_eq_zero_of_not_bruhatLE (u * Equiv.swap i j) (v * Equiv.swap i j) (by
            intro hle
            have hle1 : BruhatLE u (u * Equiv.swap i j) := by
              have := bruhatLE_swap_of_gt hij (u * Equiv.swap i j) (by simpa [Equiv.Perm.mul_apply] using hult)
              simpa [mul_assoc] using this
            exact huv (bruhatLE_trans (bruhatLE_trans hle1 hle) (bruhatLE_swap_of_gt hij v hvgt)))]
          rw [R_poly_eq_zero_of_not_bruhatLE u (v * Equiv.swap i j) (fun hle =>
            huv (bruhatLE_trans hle (bruhatLE_swap_of_gt hij v hvgt)))]
          simp

end RPolys

section ReverseAndInversion

variable {n : ℕ}

lemma reverseAt_coeff (d : ℕ) (f : Polynomial ℤ) (k : ℕ) :
    (reverseAt d f).coeff k = if k ≤ d then f.coeff (d - k) else 0 := by
  unfold reverseAt
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single (d - k)]
    · have : d - (d - k) = k := by omega
      simp [this]
    · intro b hb hne
      have hb_le : b ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      have : k ≠ d - b := by omega
      simp [this]
    · intro hnot
      exfalso; exact hnot (Finset.mem_range.mpr (by omega))
  · apply Finset.sum_eq_zero
    intro b hb
    have hb_le : b ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have : k ≠ d - b := by omega
    simp [this]

lemma reverseAt_zero (d : ℕ) : reverseAt d 0 = 0 := by
  ext k; simp [reverseAt_coeff]

lemma reverseAt_one : reverseAt 0 1 = 1 := by
  ext k; cases k <;> simp [reverseAt_coeff, Polynomial.coeff_one]

lemma reverseAt_add (d : ℕ) (f g : Polynomial ℤ) :
    reverseAt d (f + g) = reverseAt d f + reverseAt d g := by
  ext k; simp only [Polynomial.coeff_add, reverseAt_coeff]; split_ifs <;> simp

lemma reverseAt_neg (d : ℕ) (f : Polynomial ℤ) :
    reverseAt d (-f) = -reverseAt d f := by
  ext k; simp only [Polynomial.coeff_neg, reverseAt_coeff]; split_ifs <;> simp

lemma reverseAt_sum {α : Type*} (S : Finset α) (d : ℕ) (f : α → Polynomial ℤ) :
    reverseAt d (∑ a ∈ S, f a) = ∑ a ∈ S, reverseAt d (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [reverseAt_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, reverseAt_add, ih]

lemma reverseAt_mul (a b : ℕ) (f g : Polynomial ℤ) (hf : f.natDegree ≤ a) (hg : g.natDegree ≤ b) :
    reverseAt (a + b) (f * g) = reverseAt a f * reverseAt b g := by
  ext k
  rw [reverseAt_coeff, Polynomial.coeff_mul]
  split_ifs with hk
  · rw [Polynomial.coeff_mul]
    have hbij : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (a + b - k), f.coeff x.1 * g.coeff x.2 =
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k,
          (if x.1 ≤ a then f.coeff (a - x.1) else 0) *
          (if x.2 ≤ b then g.coeff (b - x.2) else 0) := by
      have h1 : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (a + b - k), f.coeff x.1 * g.coeff x.2 =
          ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (a + b - k)).filter (fun x : ℕ × ℕ => x.1 ≤ a ∧ x.2 ≤ b),
            f.coeff x.1 * g.coeff x.2 := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro x hx hnot
        simp only [Finset.mem_filter, hx, true_and, not_and_or, not_le] at hnot
        rcases hnot with h1 | h2
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf h1), zero_mul]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hg h2), mul_zero]
      have h2 : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k,
            (if x.1 ≤ a then f.coeff (a - x.1) else 0) *
            (if x.2 ≤ b then g.coeff (b - x.2) else 0) =
          ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun x : ℕ × ℕ => x.1 ≤ a ∧ x.2 ≤ b),
            f.coeff (a - x.1) * g.coeff (b - x.2) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.HasAntidiagonal.antidiagonal k) (fun x : ℕ × ℕ => x.1 ≤ a ∧ x.2 ≤ b)]
        have hzero : ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun x : ℕ × ℕ => ¬(x.1 ≤ a ∧ x.2 ≤ b)),
            (if x.1 ≤ a then f.coeff (a - x.1) else 0) *
            (if x.2 ≤ b then g.coeff (b - x.2) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          simp only [Finset.mem_filter, not_and_or] at hx
          rcases hx.2 with h1 | h2
          · simp [h1]
          · simp [h2]
        rw [hzero, add_zero]
        apply Finset.sum_congr rfl
        intro x hx
        simp only [Finset.mem_filter] at hx
        simp [hx.2.1, hx.2.2]
      rw [h1, h2]
      refine Finset.sum_bij (fun x _ => (a - x.1, b - x.2)) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
        omega
      · intro x1 hx1 x2 hx2 heq
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx1 hx2
        have e1 := congrArg Prod.fst heq
        have e2 := congrArg Prod.snd heq
        ext <;> omega
      · intro y hy
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hy
        refine ⟨(a - y.1, b - y.2), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]; omega
        · ext <;> omega
      · intro x hx
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx
        have e1 : a - (a - x.1) = x.1 := by omega
        have e2 : b - (b - x.2) = x.2 := by omega
        rw [e1, e2]
    rw [hbij]
    apply Finset.sum_congr rfl
    intro x _
    rw [reverseAt_coeff, reverseAt_coeff]
  · symm
    rw [Polynomial.coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [reverseAt_coeff, reverseAt_coeff]
    have : ¬ x.1 ≤ a ∨ ¬ x.2 ≤ b := by omega
    rcases this with h1 | h2
    · simp [h1]
    · simp [h2]

lemma reverseAt_X_mul (d : ℕ) (f : Polynomial ℤ) (hf : f.natDegree ≤ d) :
    reverseAt (d + 2) (Polynomial.X * f) = Polynomial.X * reverseAt d f := by
  have h2 : reverseAt 2 (Polynomial.X : Polynomial ℤ) = Polynomial.X := by
    ext k; rw [reverseAt_coeff, Polynomial.coeff_X, Polynomial.coeff_X]
    split_ifs <;> omega
  have h := reverseAt_mul 2 d Polynomial.X f (by simp) hf
  rw [show 2 + d = d + 2 by omega, h2] at h
  exact h

lemma reverseAt_X_sub_one_mul (d : ℕ) (f : Polynomial ℤ) (hf : f.natDegree ≤ d) :
    reverseAt (d + 1) ((Polynomial.X - 1) * f) = (1 - Polynomial.X) * reverseAt d f := by
  have h1 : reverseAt 1 (Polynomial.X - 1 : Polynomial ℤ) = 1 - Polynomial.X := by
    ext k
    rw [reverseAt_coeff]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_one]
    split_ifs <;> omega
  have hdeg : (Polynomial.X - 1 : Polynomial ℤ).natDegree ≤ 1 := by
    simpa using Polynomial.natDegree_sub_le (Polynomial.X : Polynomial ℤ) 1
  have h := reverseAt_mul 1 d (Polynomial.X - 1) f hdeg hf
  rw [show 1 + d = d + 1 by omega, h1] at h
  exact h

noncomputable def R_bar (u v : Perm n) : Polynomial ℤ :=
  reverseAt (inversionCount v - inversionCount u) (R_poly u v)

lemma R_bar_eq_zero_of_not_bruhatLE (u v : Perm n) (h : ¬ BruhatLE u v) : R_bar u v = 0 := by
  simp [R_bar, R_poly_eq_zero_of_not_bruhatLE u v h, reverseAt_zero]

lemma R_bar_descent_gt {i j : Fin n} (hij : j.val = i.val + 1) {u z : Perm n}
    (hult : u j < u i) (hzlt : z i < z j) :
    R_bar u (z * Equiv.swap i j) = R_bar (u * Equiv.swap i j) z := by
  have hzs : (z * Equiv.swap i j) j < (z * Equiv.swap i j) i := by
    simpa [Equiv.Perm.mul_apply] using hzlt
  have hmul : z * Equiv.swap i j * Equiv.swap i j = z := by
    ext x; simp [Equiv.Perm.mul_apply]
  have hR := R_poly_descent (z * Equiv.swap i j) i j hij hzs u
  rw [hmul] at hR
  simp only [heckeM, hult, ↓reduceIte] at hR
  unfold R_bar
  rw [hR]
  have hz_len := inversionCount_swap_of_lt hij z hzlt
  have hu_len := inversionCount_swap_of_gt hij u hult
  by_cases hle : BruhatLE (u * Equiv.swap i j) z
  · have hlen := (bruhatLE_inversionCount hle).1
    have hdiff : inversionCount (z * Equiv.swap i j) - inversionCount u =
        inversionCount z - inversionCount (u * Equiv.swap i j) := by omega
    rw [hdiff]
  · simp [R_poly_eq_zero_of_not_bruhatLE _ _ hle, reverseAt_zero]

lemma R_bar_descent_lt {i j : Fin n} (hij : j.val = i.val + 1) {u z : Perm n}
    (hult : u i < u j) (hzlt : z i < z j) :
    R_bar u (z * Equiv.swap i j) =
      Polynomial.X * R_bar (u * Equiv.swap i j) z + (1 - Polynomial.X) * R_bar u z := by
  have hzs : (z * Equiv.swap i j) j < (z * Equiv.swap i j) i := by
    simpa [Equiv.Perm.mul_apply] using hzlt
  have hmul : z * Equiv.swap i j * Equiv.swap i j = z := by
    ext x; simp [Equiv.Perm.mul_apply]
  have hR := R_poly_descent (z * Equiv.swap i j) i j hij hzs u
  rw [hmul] at hR
  simp only [heckeM, not_lt.mpr (le_of_lt hult), ↓reduceIte] at hR
  unfold R_bar
  rw [hR, reverseAt_add]
  have hz_len := inversionCount_swap_of_lt hij z hzlt
  have hu_len := inversionCount_swap_of_lt hij u hult
  congr 1
  · by_cases hle : BruhatLE (u * Equiv.swap i j) z
    · have hlen := (bruhatLE_inversionCount hle).1
      have hdiff : inversionCount (z * Equiv.swap i j) - inversionCount u =
          (inversionCount z - inversionCount (u * Equiv.swap i j)) + 2 := by omega
      rw [hdiff]
      exact reverseAt_X_mul _ _ (R_poly_natDegree_le _ _)
    · simp [R_poly_eq_zero_of_not_bruhatLE _ _ hle, reverseAt_zero]
  · by_cases hle : BruhatLE u z
    · have hlen := (bruhatLE_inversionCount hle).1
      have hdiff : inversionCount (z * Equiv.swap i j) - inversionCount u =
          (inversionCount z - inversionCount u) + 1 := by omega
      rw [hdiff]
      exact reverseAt_X_sub_one_mul _ _ (R_poly_natDegree_le _ _)
    · simp [R_poly_eq_zero_of_not_bruhatLE _ _ hle, reverseAt_zero]

lemma sum_perm_pair {i j : Fin n} (hij : j.val = i.val + 1) (F : Perm n → Polynomial ℤ) :
    ∑ z : Perm n, F z =
      ∑ z ∈ Finset.univ.filter (fun z : Perm n => z i < z j),
        (F z + F (z * Equiv.swap i j)) := by
  let S := Finset.univ.filter (fun z : Perm n => z i < z j)
  let T := Finset.univ.filter (fun z : Perm n => ¬ z i < z j)
  have hsplit : ∑ z : Perm n, F z = (∑ z ∈ S, F z) + (∑ z ∈ T, F z) := by
    rw [Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : Perm n => z i < z j)]
  rw [hsplit, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_bij (fun z _ => z * Equiv.swap i j) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hz ⊢
    have hne : z i ≠ z j := fun h => adj_ne hij (z.injective h)
    have hgt : z j < z i := lt_of_le_of_ne hz hne.symm
    simpa [Equiv.Perm.mul_apply] using hgt
  · intro z1 _ z2 _ heq; exact mul_right_cancel heq
  · intro z hz
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    refine ⟨z * Equiv.swap i j, ?_, by ext x; simp [Equiv.Perm.mul_apply]⟩
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    simpa [Equiv.Perm.mul_apply] using le_of_lt hz
  · intro z _
    have : z * Equiv.swap i j * Equiv.swap i j = z := by ext x; simp [Equiv.Perm.mul_apply]
    rw [this]

lemma R_left_inversion (u v : Perm n) :
    ∑ z : Perm n, R_bar u z * R_poly z v = if u = v then 1 else 0 := by
  generalize hm : inversionCount v = m
  induction m using Nat.strong_induction_on generalizing u v with
  | h m ih =>
    by_cases hv1 : v = 1
    · subst hv1
      rw [Finset.sum_eq_single (1 : Perm n)]
      · simp only [R_poly_one, ↓reduceIte, mul_one, R_bar]
        by_cases hu1 : u = 1
        · subst hu1; simp [reverseAt_one]
        · simp [hu1, reverseAt_zero]
      · intro z _ hz; simp [R_poly_one, hz]
      · intro h; exact absurd (Finset.mem_univ 1) h
    · obtain ⟨i, j, hij, hvgt⟩ := exists_descent_of_ne_one hv1
      set s := Equiv.swap i j
      have hvs_len : inversionCount (v * s) < m := by
        have : inversionCount (v * s) + 1 = inversionCount v := inversionCount_swap_of_gt hij v hvgt
        omega
      have hvs_lt : (v * s) i < (v * s) j := by
        simpa [s, Equiv.Perm.mul_apply] using hvgt
      have hs2 : ∀ w : Perm n, w * s * s = w := fun w => by
        ext x; simp [s, Equiv.Perm.mul_apply]
      rw [sum_perm_pair hij]
      have hune : u i ≠ u j := fun h => adj_ne hij (u.injective h)
      rcases lt_or_gt_of_ne hune with hult | hugt
      · -- Case u i < u j: L(u, v) = X * L(u * s, v * s) = 0
        have hstep : ∀ z ∈ Finset.univ.filter (fun z : Perm n => z i < z j),
            R_bar u z * R_poly z v + R_bar u (z * s) * R_poly (z * s) v =
              Polynomial.X * (R_bar (u * s) z * R_poly z (v * s) +
                R_bar (u * s) (z * s) * R_poly (z * s) (v * s)) := by
          intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
          have hRz := R_poly_descent v i j hij hvgt z
          have hRzs := R_poly_descent v i j hij hvgt (z * s)
          have hzgt : (z * s) j < (z * s) i := by simpa [s, Equiv.Perm.mul_apply] using hz
          simp only [heckeM, not_lt.mpr (le_of_lt hz), ↓reduceIte] at hRz
          simp only [heckeM, hzgt, ↓reduceIte] at hRzs
          have hbar1 := R_bar_descent_lt hij hult hz
          have hus_gt : (u * s) j < (u * s) i := by simpa [s, Equiv.Perm.mul_apply] using hult
          have hbar2 := R_bar_descent_gt hij hus_gt hz
          dsimp only [s] at hRz hRzs hbar1 hbar2 hs2 ⊢
          rw [hs2] at hRzs hbar2
          rw [hRz, hRzs, hbar1, hbar2]
          ring
        rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, ← sum_perm_pair hij]
        rw [ih _ hvs_len (u * s) (v * s) rfl]
        have huv : u ≠ v := by
          intro heq; subst heq; exact not_lt.mpr (le_of_lt hult) hvgt
        have husvs : u * s ≠ v * s := fun heq => huv (mul_right_cancel heq)
        simp [huv, husvs]
      · -- Case u j < u i: L(u, v) = L(u * s, v * s) + (X - 1) * L(u, v * s)
        have hstep : ∀ z ∈ Finset.univ.filter (fun z : Perm n => z i < z j),
            R_bar u z * R_poly z v + R_bar u (z * s) * R_poly (z * s) v =
              (R_bar (u * s) z * R_poly z (v * s) +
                R_bar (u * s) (z * s) * R_poly (z * s) (v * s)) +
              (Polynomial.X - 1) * (R_bar u z * R_poly z (v * s) +
                R_bar u (z * s) * R_poly (z * s) (v * s)) := by
          intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
          have hRz := R_poly_descent v i j hij hvgt z
          have hRzs := R_poly_descent v i j hij hvgt (z * s)
          have hzgt : (z * s) j < (z * s) i := by simpa [s, Equiv.Perm.mul_apply] using hz
          simp only [heckeM, not_lt.mpr (le_of_lt hz), ↓reduceIte] at hRz
          simp only [heckeM, hzgt, ↓reduceIte] at hRzs
          have hbar1 := R_bar_descent_gt hij hugt hz
          have hus_lt : (u * s) i < (u * s) j := by simpa [s, Equiv.Perm.mul_apply] using hugt
          have hbar2 := R_bar_descent_lt hij hus_lt hz
          dsimp only [s] at hRz hRzs hbar1 hbar2 hs2 ⊢
          rw [hs2] at hRzs hbar2
          rw [hRz, hRzs, hbar1, hbar2]
          ring
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← sum_perm_pair hij, ← sum_perm_pair hij]
        rw [ih _ hvs_len (u * s) (v * s) rfl, ih _ hvs_len u (v * s) rfl]
        have huvs : u ≠ v * s := by
          intro heq; subst heq; exact not_lt.mpr (le_of_lt hvs_lt) hugt
        have hiff : u * s = v * s ↔ u = v := ⟨mul_right_cancel, fun h => h ▸ rfl⟩
        simp [huvs, hiff]

end ReverseAndInversion

section KLPolys

variable {n : ℕ}

noncomputable def K_step : ℕ → Perm n → Perm n → Polynomial ℤ
  | 0, u, v => if u = v then 1 else 0
  | m + 1, u, v =>
    if inversionCount v - inversionCount u ≤ m then K_step m u v
    else if BruhatLE u v ∧ inversionCount v - inversionCount u = m + 1 then
      let G := ∑ z : Perm n, if z ≠ u then R_poly u z * K_step m z v else 0;
      -(∑ i ∈ Finset.range ((m + 2) / 2), Polynomial.C (G.coeff i) * Polynomial.X ^ i)
    else 0

noncomputable def K_poly (u v : Perm n) : Polynomial ℤ :=
  K_step (inversionCount v - inversionCount u) u v

lemma K_step_eq_of_le (m : ℕ) (u v : Perm n) (h : inversionCount v - inversionCount u ≤ m) :
    K_step m u v = K_poly u v := by
  induction m with
  | zero =>
    have h0 : inversionCount v - inversionCount u = 0 := by omega
    simp [K_poly, h0]
  | succ m ih =>
    by_cases hle : inversionCount v - inversionCount u ≤ m
    · simp only [K_step, hle, ↓reduceIte]
      exact ih hle
    · have heq : inversionCount v - inversionCount u = m + 1 := by omega
      simp [K_poly, heq]

lemma K_poly_self (u : Perm n) : K_poly u u = 1 := by
  simp [K_poly, K_step]

lemma K_poly_eq_zero_of_not_bruhatLE (u v : Perm n) (h : ¬ BruhatLE u v) : K_poly u v = 0 := by
  unfold K_poly
  cases hd : inversionCount v - inversionCount u with
  | zero =>
    have hne : u ≠ v := fun heq => h (heq ▸ bruhatLE_refl u)
    simp [K_step, hne]
  | succ m =>
    have hnot : ¬ (m + 1 ≤ m) := by omega
    simp [K_step, hd, hnot, h]

lemma lower_half_props (d : ℕ) (hd : 0 < d) (G : Polynomial ℤ)
    (hdeg : G.natDegree ≤ d) (hanti : reverseAt d G = -G) :
    let K := - ∑ i ∈ Finset.range ((d + 1) / 2), Polynomial.C (G.coeff i) * Polynomial.X ^ i
    2 * K.natDegree < d ∧ reverseAt d K - K = G := by
  intro K
  have hK_coeff : ∀ k : ℕ, K.coeff k = if k < (d + 1) / 2 then -G.coeff k else 0 := by
    intro k
    simp only [K, Polynomial.coeff_neg, Polynomial.finset_sum_coeff,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hne; simp [hne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
    · rw [Finset.sum_eq_zero]
      · simp
      · intro b hb
        have hlt : b < (d + 1) / 2 := Finset.mem_range.mp hb
        have : k ≠ b := by omega
        simp [this]
  constructor
  · by_cases hK0 : K = 0
    · simp [hK0, hd]
    · have hne : K.coeff K.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hK0
      rw [hK_coeff] at hne
      split_ifs at hne with hlt
      · omega
      · exact absurd rfl hne
  · ext k
    rw [Polynomial.coeff_sub, reverseAt_coeff, hK_coeff, hK_coeff]
    have hanti_k : (reverseAt d G).coeff k = -G.coeff k := by
      rw [hanti, Polynomial.coeff_neg]
    rw [reverseAt_coeff] at hanti_k
    by_cases hkd : k ≤ d
    · simp only [hkd, ↓reduceIte] at hanti_k ⊢
      split_ifs with h1 h2 h3
      · omega
      · omega
      · linarith
      · have hmid : d - k = k := by omega
        rw [hmid] at hanti_k
        linarith
    · have hgt : d < k := not_le.mp hkd
      have hnot : ¬ k < (d + 1) / 2 := by omega
      simp only [hkd, hnot, ↓reduceIte, sub_zero]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hgt)).symm

lemma K_poly_props (u v : Perm n) (huv : BruhatLE u v) :
    (u ≠ v → 2 * (K_poly u v).natDegree < inversionCount v - inversionCount u) ∧
    (K_poly u v).natDegree ≤ inversionCount v - inversionCount u ∧
    reverseAt (inversionCount v - inversionCount u) (K_poly u v) =
      ∑ z : Perm n, R_poly u z * K_poly z v := by
  generalize hd : inversionCount v - inversionCount u = d
  induction d using Nat.strong_induction_on generalizing u v with
  | h d ih =>
    by_cases heq : u = v
    · subst heq
      have hd0 : d = 0 := by omega
      subst hd0
      refine ⟨fun h => absurd rfl h, by simp [K_poly_self], ?_⟩
      rw [K_poly_self, reverseAt_one]
      rw [Finset.sum_eq_single u]
      · simp [R_poly_self, K_poly_self]
      · intro z _ hzu
        by_cases h1 : BruhatLE u z
        · by_cases h2 : BruhatLE z u
          · exact absurd (bruhatLE_antisymm h1 h2).symm hzu
          · simp [K_poly_eq_zero_of_not_bruhatLE z u h2]
        · simp [R_poly_eq_zero_of_not_bruhatLE u z h1]
      · intro h; exact absurd (Finset.mem_univ u) h
    · have hlt_len : inversionCount u < inversionCount v := (bruhatLE_inversionCount huv).2 heq
      have hd_pos : 0 < d := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hd_pos)
      set G := ∑ z : Perm n, if z ≠ u then R_poly u z * K_poly z v else 0
      have hK_eq : K_poly u v =
          - ∑ i ∈ Finset.range ((m + 2) / 2), Polynomial.C (G.coeff i) * Polynomial.X ^ i := by
        unfold K_poly
        rw [hd]
        simp only [K_step, hd, show ¬ (m + 1 ≤ m) by omega, ↓reduceIte, huv, true_and]
        have hG_eq : (∑ z : Perm n, if z ≠ u then R_poly u z * K_step m z v else 0) = G := by
          apply Finset.sum_congr rfl
          intro z _
          split_ifs with hzu
          · by_cases huz : BruhatLE u z
            · have h1 := (bruhatLE_inversionCount huz).2 hzu.symm
              rw [K_step_eq_of_le m z v (by omega)]
            · simp [R_poly_eq_zero_of_not_bruhatLE u z huz]
          · rfl
        rw [hG_eq]
      have hG_deg : G.natDegree ≤ m + 1 := by
        refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le ?_)
        intro z _
        dsimp only [Function.comp_apply]
        split_ifs with hzu
        · by_cases huz : BruhatLE u z
          · by_cases hzv : BruhatLE z v
            · have h1 := (bruhatLE_inversionCount huz).2 hzu.symm
              have h2 := (bruhatLE_inversionCount hzv).1
              have hK_ih := ih (inversionCount v - inversionCount z) (by omega) z v hzv rfl
              have hR_deg := R_poly_natDegree_le u z
              have := Polynomial.natDegree_mul_le (p := R_poly u z) (q := K_poly z v)
              omega
            · simp [K_poly_eq_zero_of_not_bruhatLE z v hzv]
          · simp [R_poly_eq_zero_of_not_bruhatLE u z huz]
        · simp
      have hG_anti : reverseAt (m + 1) G = -G := by
        rw [reverseAt_sum]
        have hterm : ∀ z : Perm n,
            reverseAt (m + 1) (if z ≠ u then R_poly u z * K_poly z v else 0) =
              if z ≠ u then ∑ w : Perm n, R_bar u z * R_poly z w * K_poly w v else 0 := by
          intro z
          split_ifs with hzu
          · by_cases huz : BruhatLE u z
            · by_cases hzv : BruhatLE z v
              · have h1 := (bruhatLE_inversionCount huz).2 hzu.symm
                have h2 := (bruhatLE_inversionCount hzv).1
                have hK_ih := ih (inversionCount v - inversionCount z) (by omega) z v hzv rfl
                have hsplit : m + 1 = (inversionCount z - inversionCount u) +
                    (inversionCount v - inversionCount z) := by omega
                rw [hsplit, reverseAt_mul _ _ _ _ (R_poly_natDegree_le u z) hK_ih.2.1]
                rw [hK_ih.2.2, Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro w _
                simp only [R_bar, mul_assoc]
              · rw [K_poly_eq_zero_of_not_bruhatLE z v hzv, mul_zero, reverseAt_zero]
                symm
                apply Finset.sum_eq_zero
                intro w _
                by_cases hzw : BruhatLE z w
                · have hnot : ¬ BruhatLE w v := fun hwv => hzv (bruhatLE_trans hzw hwv)
                  simp [K_poly_eq_zero_of_not_bruhatLE w v hnot]
                · simp [R_poly_eq_zero_of_not_bruhatLE z w hzw]
            · rw [R_poly_eq_zero_of_not_bruhatLE u z huz, zero_mul, reverseAt_zero]
              symm
              apply Finset.sum_eq_zero
              intro w _
              simp [R_bar_eq_zero_of_not_bruhatLE u z huz]
          · exact reverseAt_zero (m + 1)
        rw [Finset.sum_congr rfl (fun z _ => hterm z)]
        have hadd_u : (∑ z : Perm n, if z ≠ u then ∑ w : Perm n, R_bar u z * R_poly z w * K_poly w v else 0) +
            (∑ w : Perm n, R_bar u u * R_poly u w * K_poly w v) =
            ∑ z : Perm n, ∑ w : Perm n, R_bar u z * R_poly z w * K_poly w v := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
          rw [add_comm]
          symm
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
          congr 1
          symm
          apply Finset.sum_congr rfl
          intro z hz
          simp [Finset.ne_of_mem_erase hz]
        have hfull : ∑ z : Perm n, ∑ w : Perm n, R_bar u z * R_poly z w * K_poly w v = K_poly u v := by
          rw [Finset.sum_comm]
          have h1 : ∀ w : Perm n, ∑ z : Perm n, R_bar u z * R_poly z w * K_poly w v =
              (if u = w then 1 else 0) * K_poly w v := by
            intro w
            rw [← Finset.sum_mul, R_left_inversion]
          rw [Finset.sum_congr rfl (fun w _ => h1 w)]
          rw [Finset.sum_eq_single u]
          · simp
          · intro w _ hwu; simp [hwu.symm]
          · intro h; exact absurd (Finset.mem_univ u) h
        have hu_term : ∑ w : Perm n, R_bar u u * R_poly u w * K_poly w v = K_poly u v + G := by
          have hbar_u : R_bar u u = 1 := by simp [R_bar, R_poly_self, reverseAt_one]
          simp only [hbar_u, one_mul]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
          simp only [R_poly_self, one_mul]
          congr 1
          symm
          dsimp only [G]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
          apply Finset.sum_congr rfl
          intro w hw
          simp [Finset.ne_of_mem_erase hw]
        rw [hfull, hu_term] at hadd_u
        have hsum_eq : (∑ z : Perm n, if z ≠ u then ∑ w : Perm n, R_bar u z * R_poly z w * K_poly w v else 0) = -G := by
          linear_combination hadd_u
        exact hsum_eq
      have hprop := lower_half_props (m + 1) (by omega) G hG_deg hG_anti
      dsimp only at hprop
      rw [show (m + 1 + 1) = m + 2 by omega] at hprop
      rw [← hK_eq] at hprop
      refine ⟨fun _ => hprop.1, by omega, ?_⟩
      have hsum_K : ∑ z : Perm n, R_poly u z * K_poly z v = K_poly u v + G := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
        simp only [R_poly_self, one_mul]
        congr 1
        symm
        dsimp only [G]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
        apply Finset.sum_congr rfl
        intro w hw
        simp [Finset.ne_of_mem_erase hw]
      rw [hsum_K]
      linear_combination hprop.2

end KLPolys

end OMA.Proof_arxiv_2605_20131_R1_H1

theorem OMA.solution : OMA.R_arxiv_2605_20131_R1.H1 := by
  intro n
  refine ⟨OMA.Proof_arxiv_2605_20131_R1_H1.R_poly,
    OMA.Proof_arxiv_2605_20131_R1_H1.K_poly,
    OMA.Proof_arxiv_2605_20131_R1_H1.R_poly_is_RPolynomials, ?_⟩
  refine ⟨OMA.Proof_arxiv_2605_20131_R1_H1.K_poly_self,
    OMA.Proof_arxiv_2605_20131_R1_H1.K_poly_eq_zero_of_not_bruhatLE, ?_⟩
  intro u v huv hne
  have h := OMA.Proof_arxiv_2605_20131_R1_H1.K_poly_props u v huv
  exact ⟨h.1 hne, h.2.2⟩
