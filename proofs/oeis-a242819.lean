import OMAStatements.S_oeis_a242819
import Mathlib

namespace UDD
open Finset

def occ : List ℕ → ℕ
  | a :: b :: c :: d :: t => (if a < b ∧ b < c ∧ ¬ c < d then 1 else 0) + occ (b :: c :: d :: t)
  | _ => 0

def run : List ℕ → ℕ
  | [] => 0
  | [_] => 1
  | a :: b :: t => if a < b then 1 + run (b :: t) else 1

lemma run_le_length : ∀ r : List ℕ, run r ≤ r.length
  | [] => by simp [run]
  | [_] => by simp [run]
  | a :: b :: t => by
      have := run_le_length (b :: t)
      simp only [run]; split_ifs <;> simp at * <;> omega

lemma run_pos : ∀ (a : ℕ) (t : List ℕ), 1 ≤ run (a :: t)
  | a, [] => by simp [run]
  | a, b :: t => by simp only [run]; split_ifs <;> omega

lemma occ_nlt (a b : ℕ) (t : List ℕ) (h : ¬ a < b) : occ (a :: b :: t) = occ (b :: t) := by
  match t with
  | [] => simp [occ]
  | [c] => simp [occ]
  | [c, d] => simp [occ, h]
  | c :: d :: e :: t => simp [occ, h]

lemma occ_short (l : List ℕ) (h : l.length < 4) : occ l = 0 := by
  match l with
  | [] => simp [occ]
  | [_] => simp [occ]
  | [_, _] => simp [occ]
  | [_, _, _] => simp [occ]
  | _ :: _ :: _ :: _ :: _ => exfalso; simp only [List.length_cons] at h; omega

noncomputable def Arr (S : Finset ℕ) : Finset (List ℕ) := S.toList.permutations.toFinset

lemma mem_Arr {S : Finset ℕ} {r : List ℕ} : r ∈ Arr S ↔ r.Nodup ∧ r.toFinset = S := by
  unfold Arr
  rw [List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    refine ⟨h.nodup_iff.mpr S.nodup_toList, ?_⟩
    ext x; simp [h.mem_iff]
  · rintro ⟨h1, h2⟩
    rw [List.perm_ext_iff_of_nodup h1 S.nodup_toList]
    intro x
    rw [Finset.mem_toList, ← h2]; simp

lemma card_Arr (S : Finset ℕ) : (Arr S).card = S.card.factorial := by
  unfold Arr
  rw [List.toFinset_card_of_nodup (List.nodup_permutations _ S.nodup_toList), List.length_permutations,
    Finset.length_toList]

lemma length_of_mem_Arr {S : Finset ℕ} {r : List ℕ} (h : r ∈ Arr S) : r.length = S.card := by
  rw [mem_Arr] at h
  rw [← h.2, List.toFinset_card_of_nodup h.1]
noncomputable def wt (u : ℝ) (j : ℕ) (r : List ℕ) : ℝ := u ^ occ (r.drop j)

noncomputable def ind (u : ℝ) (j : ℕ) (r : List ℕ) : ℝ := if j ≤ run r then wt u j r else 0

lemma point (u : ℝ) : ∀ (j : ℕ) (r : List ℕ), j < r.length →
    ind u j r - ind u (j+1) r =
      (if run r = j then wt u j r else 0) -
        (1 - u) * (if run r = j + 3 ∧ j + 3 < r.length then wt u (j+3) r else 0) := by
  intro j
  induction j with
  | zero =>
    intro r hr
    match r with
    | [] => simp at hr
    | [a] => simp [ind, wt, run, occ]
    | [a, b] => by_cases h : a < b <;> simp [ind, wt, run, occ, h]
    | [a, b, c] => by_cases h : a < b <;> by_cases h2 : b < c <;> simp [ind, wt, run, occ, h, h2]
    | a :: b :: c :: d :: t =>
      have hp := run_pos a (b :: c :: d :: t)
      have hne : run (a :: b :: c :: d :: t) ≠ 0 := by omega
      by_cases h : a < b
      · by_cases h2 : b < c
        · by_cases h3 : c < d
          · have h4 : run (a :: b :: c :: d :: t) ≠ 3 := by
              have := run_pos d t
              simp [run, h, h2, h3]; omega
            have e1 : occ (a :: b :: c :: d :: t) = occ (b :: c :: d :: t) := by
              simp [occ, h3]
            simp [ind, wt, h4, hne, e1, hp]
          · have h4 : run (a :: b :: c :: d :: t) = 3 := by
              simp [run, h, h2, h3]
            have e0 : occ (b :: c :: d :: t) = occ (d :: t) := by
              have : occ (c :: d :: t) = occ (d :: t) := occ_nlt c d t h3
              rw [← this]
              have : occ (b :: c :: d :: t) = occ (c :: d :: t) := by
                match t with
                | [] => simp [occ]
                | e :: t' => simp [occ, h3]
              exact this
            have e1 : occ (a :: b :: c :: d :: t) = 1 + occ (d :: t) := by
              simp [occ, h, h2, h3, e0]
            simp [ind, wt, h4, e1, e0, pow_add]
            ring
        · have e1 : occ (a :: b :: c :: d :: t) = occ (b :: c :: d :: t) := by
            simp [occ, h2]
          have h4 : run (a :: b :: c :: d :: t) ≠ 3 := by
            simp [run, h, h2]
          simp [ind, wt, h4, hne, e1, hp]
      · have e1 : occ (a :: b :: c :: d :: t) = occ (b :: c :: d :: t) := by
          simp [occ, h]
        have h4 : run (a :: b :: c :: d :: t) ≠ 3 := by
          simp [run, h]
        simp [ind, wt, h4, hne, e1, hp]
  | succ j ih =>
    intro r hr
    match r with
    | [] => simp at hr
    | [a] => simp at hr
    | a :: b :: t =>
      have ih' := ih (b :: t) (by simp at hr ⊢; omega)
      have w1 : ∀ k, wt u (k + 1) (a :: b :: t) = wt u k (b :: t) := by
        intro k; simp [wt]
      by_cases h : a < b
      · have hr1 : run (a :: b :: t) = 1 + run (b :: t) := by simp [run, h]
        simp only [ind, w1, hr1] at ih' ⊢
        have e : ∀ k, (k + 1 ≤ 1 + run (b :: t)) ↔ (k ≤ run (b :: t)) := by intro k; omega
        have e2 : ∀ k, (1 + run (b :: t) = k + 1) ↔ (run (b :: t) = k) := by intro k; omega
        have e3 : (1 + run (b :: t) = j + 1 + 3 ∧ j + 1 + 3 < (a :: b :: t).length) ↔
            (run (b :: t) = j + 3 ∧ j + 3 < (b :: t).length) := by
          simp only [List.length_cons]; omega
        have e5 : wt u (j + 1 + 3) (a :: b :: t) = wt u (j + 3) (b :: t) := by
          rw [show j + 1 + 3 = (j + 3) + 1 by ring]; exact w1 _
        simp only [e3, e2 j, e j, e (j+1), e5]
        exact ih'
      · have hr1 : run (a :: b :: t) = 1 := by simp [run, h]
        simp only [ind, hr1]
        by_cases hj : j = 0
        · subst hj
          simp [w1]
        · have a1 : ¬ (j + 1 ≤ 1) := by omega
          have a2 : ¬ (j + 1 + 1 ≤ 1) := by omega
          have a3 : ¬ (1 = j + 1) := by omega
          have a4 : ¬ (1 = j + 1 + 3) := by omega
          simp [a1, a2]
          intro h0; omega
lemma occ_map (f : ℕ → ℕ) : ∀ l : List ℕ, (∀ x ∈ l, ∀ y ∈ l, (x < y ↔ f x < f y)) →
    occ (l.map f) = occ l
  | [], _ => by simp [occ]
  | [a], _ => by simp [occ]
  | [a, b], _ => by simp [occ]
  | [a, b, c], _ => by simp [occ]
  | a :: b :: c :: d :: t, h => by
    have ih := occ_map f (b :: c :: d :: t) (fun x hx y hy => h x (by simp at hx ⊢; tauto) y (by simp at hy ⊢; tauto))
    have h1 := h a (by simp) b (by simp)
    have h2 := h b (by simp) c (by simp)
    have h3 := h c (by simp) d (by simp)
    simp only [List.map_cons] at ih ⊢
    simp only [occ, ih, h1, h2, h3]
lemma map_inj_on (f : ℕ → ℕ) (R : Finset ℕ) (hf : Set.InjOn f R) :
    ∀ l1 l2 : List ℕ, (∀ x ∈ l1, x ∈ R) → (∀ x ∈ l2, x ∈ R) → l1.map f = l2.map f → l1 = l2
  | [], [], _, _, _ => rfl
  | [], b :: l2, _, _, h => by simp at h
  | a :: l1, [], _, _, h => by simp at h
  | a :: l1, b :: l2, h1, h2, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have hab : a = b := hf (h1 a (by simp)) (h2 b (by simp)) h.1
    subst hab
    rw [map_inj_on f R hf l1 l2 (fun x hx => h1 x (by simp [hx])) (fun x hx => h2 x (by simp [hx])) h.2]

lemma Arr_map (R : Finset ℕ) (f : ℕ → ℕ) (hf : Set.InjOn f R) :
    (Arr R).image (List.map f) = Arr (R.image f) := by
  have hsub : (Arr R).image (List.map f) ⊆ Arr (R.image f) := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    rw [mem_Arr] at hr ⊢
    refine ⟨?_, ?_⟩
    · exact hr.1.map_on (fun a ha b hb hab => hf (by rw [← hr.2]; simpa using ha)
        (by rw [← hr.2]; simpa using hb) hab)
    · ext y; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ⟨a, by rw [← hr.2]; simpa using ha, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨a, by rw [← hr.2] at ha; simpa using ha, rfl⟩
  apply Finset.eq_of_subset_of_card_le hsub
  rw [card_Arr, Finset.card_image_of_injOn hf, ← card_Arr]
  apply le_of_eq
  symm
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  have hx' := (mem_Arr.mp hx)
  have hy' := (mem_Arr.mp hy)
  exact map_inj_on f R hf x y (fun a ha => by rw [← hx'.2]; simpa using ha)
    (fun a ha => by rw [← hy'.2]; simpa using ha) hxy

noncomputable def Wsum (u : ℝ) (S : Finset ℕ) : ℝ := ∑ r ∈ Arr S, u ^ occ r

lemma Wsum_image (u : ℝ) (R : Finset ℕ) (f : ℕ → ℕ) (hf : StrictMonoOn f R) :
    Wsum u (R.image f) = Wsum u R := by
  unfold Wsum
  rw [← Arr_map R f hf.injOn, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro r hr
    have := mem_Arr.mp hr
    rw [occ_map f r]
    intro x hx y hy
    exact (hf.lt_iff_lt (by rw [← this.2]; simpa using hx) (by rw [← this.2]; simpa using hy)).symm
  · intro x hx y hy hxy
    have hx' := (mem_Arr.mp hx)
    have hy' := (mem_Arr.mp hy)
    exact map_inj_on f R hf.injOn x y (fun a ha => by rw [← hx'.2]; simpa using ha)
      (fun a ha => by rw [← hy'.2]; simpa using ha) hxy

/-- rank map -/
def rk (R : Finset ℕ) (x : ℕ) : ℕ := (R.filter (· < x)).card

lemma rk_strictMonoOn (R : Finset ℕ) : StrictMonoOn (rk R) R := by
  intro x hx y hy hxy
  unfold rk
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨x, by simp [Finset.mem_coe.mp hx, hxy], by simp⟩
  · intro z hz; simp at hz ⊢; exact ⟨hz.1, by omega⟩

lemma rk_image (R : Finset ℕ) : R.image (rk R) = Finset.range R.card := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    simp only [Finset.mem_range, rk]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    exact ⟨x, hx, by simp⟩
  · rw [Finset.card_image_of_injOn (rk_strictMonoOn R).injOn]; simp

lemma Wsum_range (u : ℝ) (R : Finset ℕ) : Wsum u R = Wsum u (Finset.range R.card) := by
  rw [← rk_image R, Wsum_image u R _ (rk_strictMonoOn R)]
lemma le_run_iff : ∀ (r : List ℕ) (j : ℕ), j ≤ run r ↔ j ≤ r.length ∧ List.IsChain (· < ·) (r.take j)
  | [], j => by simp [run]
  | [a], j => by
    rcases j with _ | j
    · simp [run]
    · simp [run]
  | a :: b :: t, j => by
    have ih := le_run_iff (b :: t)
    rcases j with _ | k
    · simp
    · have key : List.IsChain (· < ·) ((a :: b :: t).take (k + 1)) ↔
          (k = 0 ∨ (a < b ∧ List.IsChain (· < ·) ((b :: t).take k))) := by
        rcases k with _ | k
        · simp
        · simp [List.take_succ_cons, List.isChain_cons_cons]
      rw [key]
      by_cases h : a < b
      · have : run (a :: b :: t) = 1 + run (b :: t) := by simp [run, h]
        rw [this, show k + 1 ≤ 1 + run (b :: t) ↔ k ≤ run (b :: t) by omega, ih k]
        simp only [List.length_cons]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by omega, Or.inr ⟨h, h2⟩⟩
        · rintro ⟨h1, h2 | ⟨_, h2⟩⟩
          · subst h2; simp
          · exact ⟨by omega, h2⟩
      · have : run (a :: b :: t) = 1 := by simp [run, h]
        rw [this]
        simp only [List.length_cons]
        constructor
        · intro h1; have : k = 0 := by omega
          subst this; simp
        · rintro ⟨h1, h2 | ⟨h2, _⟩⟩
          · omega
          · exact absurd h2 h
lemma sort_lt (Q : Finset ℕ) : List.IsChain (· < ·) (Q.sort (· ≤ ·)) := by
  rw [List.isChain_iff_pairwise]
  have h1 := Finset.pairwise_sort Q (· ≤ ·)
  have h2 := Finset.sort_nodup Q (· ≤ ·)
  rw [List.Nodup] at h2
  exact (h1.and h2).imp (fun h => lt_of_le_of_ne h.1 h.2)

lemma fiber (u : ℝ) (S Q : Finset ℕ) (j : ℕ) (hQ : Q ∈ S.powersetCard j) :
    ∑ r ∈ (Arr S).filter (fun r => j ≤ run r ∧ (r.take j).toFinset = Q), u ^ occ (r.drop j) =
      Wsum u (S \ Q) := by
  rw [Finset.mem_powersetCard] at hQ
  unfold Wsum
  apply Finset.sum_nbij' (fun r => r.drop j) (fun p => (Q.sort (· ≤ ·)) ++ p)
  · intro r hr
    simp only [Finset.mem_filter] at hr
    obtain ⟨hr1, hr2, hr3⟩ := hr
    obtain ⟨hn, hs⟩ := mem_Arr.mp hr1
    rw [mem_Arr]
    have hn' : (r.take j ++ r.drop j).Nodup := by rw [List.take_append_drop]; exact hn
    rw [List.nodup_append] at hn'
    refine ⟨hn'.2.1, ?_⟩
    ext x
    simp only [List.mem_toFinset, Finset.mem_sdiff]
    constructor
    · intro hx
      refine ⟨?_, ?_⟩
      · rw [← hs]; simp only [List.mem_toFinset]; exact List.mem_of_mem_drop hx
      · rw [← hr3]; simp only [List.mem_toFinset]
        intro hx'; exact hn'.2.2 x hx' x hx rfl
    · rintro ⟨hx1, hx2⟩
      rw [← hs] at hx1
      simp only [List.mem_toFinset] at hx1
      rw [← List.take_append_drop j r] at hx1
      rcases List.mem_append.mp hx1 with h | h
      · exfalso; apply hx2; rw [← hr3]; simpa using h
      · exact h
  · intro p hp
    obtain ⟨hn, hs⟩ := mem_Arr.mp hp
    simp only [Finset.mem_filter]
    have hlen : (Q.sort (· ≤ ·)).length = j := by rw [Finset.length_sort]; exact hQ.2
    have hdisj : ∀ x ∈ Q.sort (· ≤ ·), ∀ y ∈ p, x ≠ y := by
      intro x hx y hy hxy
      subst hxy
      have h1 : x ∈ Q := by simpa using hx
      have h2 : x ∈ S \ Q := by rw [← hs]; simpa using hy
      exact (Finset.mem_sdiff.mp h2).2 h1
    have hnd : ((Q.sort (· ≤ ·)) ++ p).Nodup := by
      rw [List.nodup_append]; exact ⟨Finset.sort_nodup Q _, hn, hdisj⟩
    have htake : ((Q.sort (· ≤ ·)) ++ p).take j = Q.sort (· ≤ ·) := by
      rw [← hlen]; exact List.take_left
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_Arr]
      refine ⟨hnd, ?_⟩
      ext x
      simp only [List.mem_toFinset, List.mem_append, Finset.mem_sort]
      constructor
      · rintro (h | h)
        · exact hQ.1 h
        · have : x ∈ S \ Q := by rw [← hs]; simpa using h
          exact (Finset.mem_sdiff.mp this).1
      · intro hx
        by_cases hxQ : x ∈ Q
        · exact Or.inl hxQ
        · right
          have : x ∈ S \ Q := Finset.mem_sdiff.mpr ⟨hx, hxQ⟩
          rw [← hs] at this; simpa using this
    · rw [le_run_iff]
      refine ⟨by simp [hlen], ?_⟩
      rw [htake]; exact sort_lt Q
    · rw [htake]; exact Finset.sort_toFinset Q _
  · intro r hr
    simp only [Finset.mem_filter] at hr
    obtain ⟨hr1, hr2, hr3⟩ := hr
    have hr2' := (le_run_iff r j).mp hr2
    have hnd := (mem_Arr.mp hr1).1
    have hnt : (r.take j).Nodup := hnd.sublist (List.take_sublist _ _)
    have hp : (r.take j).Pairwise (· ≤ ·) := by
      have := List.isChain_iff_pairwise.mp hr2'.2
      exact this.imp le_of_lt
    have := (List.toFinset_sort (r := (· ≤ ·)) hnt).mpr hp
    rw [hr3] at this
    show Q.sort (· ≤ ·) ++ r.drop j = r
    rw [this, List.take_append_drop]
  · intro p hp
    have hlen : (Q.sort (· ≤ ·)).length = j := by rw [Finset.length_sort]; exact hQ.2
    show ((Q.sort (· ≤ ·)) ++ p).drop j = p
    rw [← hlen]; exact List.drop_left
  · intro r _; rfl
lemma Ainc (u : ℝ) (S : Finset ℕ) (j : ℕ) (hj : j ≤ S.card) :
    ∑ r ∈ Arr S, ind u j r = (S.card.choose j : ℝ) * Wsum u (Finset.range (S.card - j)) := by
  have h1 : ∑ r ∈ Arr S, ind u j r =
      ∑ r ∈ (Arr S).filter (fun r => j ≤ run r), u ^ occ (r.drop j) := by
    rw [Finset.sum_filter]; rfl
  rw [h1]
  have hmaps : ∀ r ∈ (Arr S).filter (fun r => j ≤ run r), (r.take j).toFinset ∈ S.powersetCard j := by
    intro r hr
    simp only [Finset.mem_filter] at hr
    obtain ⟨hr1, hr2⟩ := hr
    obtain ⟨hn, hs⟩ := mem_Arr.mp hr1
    have hr2' := (le_run_iff r j).mp hr2
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [← hs]
      simp only [List.mem_toFinset] at hx ⊢
      exact List.mem_of_mem_take hx
    · rw [List.toFinset_card_of_nodup (hn.sublist (List.take_sublist _ _)), List.length_take]
      omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [Finset.sum_congr rfl (g := fun _ => Wsum u (Finset.range (S.card - j)))]
  · rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  · intro Q hQ
    rw [Finset.filter_filter]
    have := fiber u S Q j hQ
    rw [this, Wsum_range]
    congr 2
    rw [Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp hQ).1, (Finset.mem_powersetCard.mp hQ).2]
def PP (l : List ℕ) (i : ℕ) : Prop :=
  i + 3 < l.length ∧ l.getD i 0 < l.getD (i + 1) 0 ∧ l.getD (i + 1) 0 < l.getD (i + 2) 0 ∧
    ¬ l.getD (i + 2) 0 < l.getD (i + 3) 0

instance (l : List ℕ) : DecidablePred (PP l) := fun i => by unfold PP; infer_instance

lemma occ_eq_card : ∀ l : List ℕ, occ l = ((Finset.range l.length).filter (PP l)).card
  | [] => by simp [occ]
  | a :: t => by
    have ih := occ_eq_card t
    rw [Finset.card_filter, List.length_cons, Finset.sum_range_succ']
    have h1 : ∀ i, (if PP (a :: t) (i + 1) then 1 else 0) = (if PP t i then 1 else 0) := by
      intro i
      simp only [PP, List.length_cons, List.getD_cons_succ]
      congr 1
      apply propext
      constructor <;> intro h <;> exact ⟨by omega, h.2⟩
    simp only [h1]
    rw [← Finset.card_filter, ← ih]
    have h0 : occ (a :: t) = (if PP (a :: t) 0 then 1 else 0) + occ t := by
      match t with
      | [] => simp [occ, PP]
      | [b] => simp [occ, PP]
      | [b, c] => simp [occ, PP]
      | [b, c, d] => simp [occ, PP]
      | b :: c :: d :: t' =>
        simp only [occ, PP, List.getD_cons_zero, List.getD_cons_succ, List.length_cons]
        have : 0 + 3 < t'.length + 1 + 1 + 1 + 1 := by omega
        simp [this]
    rw [h0, add_comm]
noncomputable def gg {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : ℕ) : ℕ := if h : x < n then (σ ⟨x, h⟩ : ℕ) else 0

def rl {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ := List.ofFn (fun k : Fin n => (σ (Fin.rev k) : ℕ))

lemma rl_length {n : ℕ} (σ : Equiv.Perm (Fin n)) : (rl σ).length = n := by simp [rl]

lemma rl_getD {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) (hk : k < n) :
    (rl σ).getD k 0 = gg σ (n - 1 - k) := by
  simp only [rl, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp only [hk, dif_pos, Option.getD_some, gg]
  have h2 : n - 1 - k < n := by omega
  rw [dif_pos h2]
  congr 2
  ext; simp [Fin.val_rev]; omega

lemma gg_inj {n : ℕ} (σ : Equiv.Perm (Fin n)) {x y : ℕ} (hx : x < n) (hy : y < n)
    (h : gg σ x = gg σ y) : x = y := by
  simp only [gg, dif_pos hx, dif_pos hy] at h
  have := σ.injective (Fin.ext h)
  simpa using this

lemma stmt_pred {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (∃ j₁ j₂ j₃ : Fin n, j₁.val = i.val + 1 ∧ j₂.val = i.val + 2 ∧ j₃.val = i.val + 3 ∧
      σ i < σ j₁ ∧ σ j₂ < σ j₁ ∧ σ j₃ < σ j₂) ↔
    (i.val + 3 < n ∧ gg σ i < gg σ (i + 1) ∧ gg σ (i + 2) < gg σ (i + 1) ∧
      gg σ (i + 3) < gg σ (i + 2)) := by
  constructor
  · rintro ⟨j1, j2, j3, h1, h2, h3, a1, a2, a3⟩
    have hi3 : i.val + 3 < n := by have := j3.isLt; omega
    have e1 : gg σ (i + 1) = σ j1 := by
      simp only [gg, dif_pos (show i.val + 1 < n by omega)]; congr 2; ext; simp [h1]
    have e2 : gg σ (i + 2) = σ j2 := by
      simp only [gg, dif_pos (show i.val + 2 < n by omega)]; congr 2; ext; simp [h2]
    have e3 : gg σ (i + 3) = σ j3 := by
      simp only [gg, dif_pos (show i.val + 3 < n by omega)]; congr 2; ext; simp [h3]
    have e0 : gg σ i = σ i := by simp [gg, i.isLt]
    refine ⟨hi3, ?_, ?_, ?_⟩
    · rw [e0, e1]; exact a1
    · rw [e2, e1]; exact a2
    · rw [e3, e2]; exact a3
  · rintro ⟨hi3, a1, a2, a3⟩
    refine ⟨⟨i + 1, by omega⟩, ⟨i + 2, by omega⟩, ⟨i + 3, by omega⟩, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · simpa [gg, i.isLt, show i.val + 1 < n by omega] using a1
    · simpa [gg, show i.val + 2 < n by omega, show i.val + 1 < n by omega] using a2
    · simpa [gg, show i.val + 3 < n by omega, show i.val + 2 < n by omega] using a3
lemma pp_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) (hk : k < n) :
    PP (rl σ) k ↔ (k + 3 < n ∧ gg σ (n - 1 - k) < gg σ (n - 2 - k) ∧
      gg σ (n - 2 - k) < gg σ (n - 3 - k) ∧ ¬ gg σ (n - 3 - k) < gg σ (n - 4 - k)) := by
  unfold PP
  have hl := rl_length σ
  rw [hl]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    have hk1 : k + 1 < n := by omega
    have hk2 : k + 2 < n := by omega
    have hk3 : k + 3 < n := by omega
    rw [rl_getD σ k hk, rl_getD σ (k+1) hk1] at h1
    rw [rl_getD σ (k+1) hk1, rl_getD σ (k+2) hk2] at h2
    rw [rl_getD σ (k+2) hk2, rl_getD σ (k+3) hk3] at h3
    refine ⟨h0, ?_, ?_, ?_⟩
    · rw [show n - 2 - k = n - 1 - (k+1) by omega]; exact h1
    · rw [show n - 2 - k = n - 1 - (k+1) by omega, show n - 3 - k = n - 1 - (k+2) by omega]; exact h2
    · rw [show n - 3 - k = n - 1 - (k+2) by omega, show n - 4 - k = n - 1 - (k+3) by omega]; exact h3
  · rintro ⟨h0, h1, h2, h3⟩
    have hk1 : k + 1 < n := by omega
    have hk2 : k + 2 < n := by omega
    have hk3 : k + 3 < n := by omega
    refine ⟨h0, ?_, ?_, ?_⟩
    · rw [rl_getD σ k hk, rl_getD σ (k+1) hk1, show n - 1 - (k+1) = n - 2 - k by omega]; exact h1
    · rw [rl_getD σ (k+1) hk1, rl_getD σ (k+2) hk2, show n - 1 - (k+1) = n - 2 - k by omega,
        show n - 1 - (k+2) = n - 3 - k by omega]; exact h2
    · rw [rl_getD σ (k+2) hk2, rl_getD σ (k+3) hk3, show n - 1 - (k+2) = n - 3 - k by omega,
        show n - 1 - (k+3) = n - 4 - k by omega]; exact h3

lemma occ_rl {n : ℕ} (σ : Equiv.Perm (Fin n)) : OMA.S_oeis_a242819.occ σ = occ (rl σ) := by
  rw [occ_eq_card, rl_length]
  unfold OMA.S_oeis_a242819.occ
  refine Finset.card_bij' (fun (i : Fin n) _ => n - 4 - i.val)
    (fun (k : ℕ) (hk : k ∈ (Finset.range n).filter (PP (rl σ))) => (⟨n - 4 - k, by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1; omega⟩ : Fin n)) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [stmt_pred] at hi
    obtain ⟨hi3, a1, a2, a3⟩ := hi
    simp only [Finset.mem_filter, Finset.mem_range]
    have hk : n - 4 - i.val < n := by omega
    refine ⟨hk, ?_⟩
    rw [pp_iff σ _ hk]
    have e1 : n - 1 - (n - 4 - i.val) = i.val + 3 := by omega
    have e2 : n - 2 - (n - 4 - i.val) = i.val + 2 := by omega
    have e3 : n - 3 - (n - 4 - i.val) = i.val + 1 := by omega
    have e4 : n - 4 - (n - 4 - i.val) = i.val := by omega
    rw [e1, e2, e3, e4]
    exact ⟨by omega, a3, a2, by omega⟩
  · intro k hk
    have hk' := Finset.mem_filter.mp hk
    have hkn : k < n := Finset.mem_range.mp hk'.1
    have := (pp_iff σ k hkn).mp hk'.2
    obtain ⟨h3, a1, a2, a3⟩ := this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have e1 : n - 4 - k + 3 = n - 1 - k := by omega
    have e2 : n - 4 - k + 2 = n - 2 - k := by omega
    have e3 : n - 4 - k + 1 = n - 3 - k := by omega
    refine (stmt_pred σ ⟨n - 4 - k, by omega⟩).mpr ⟨by simp; omega, ?_, ?_, ?_⟩
    · show gg σ (n - 4 - k) < gg σ (n - 4 - k + 1)
      rw [e3]
      rw [e3] at *
      have hne : gg σ (n - 3 - k) ≠ gg σ (n - 4 - k) := fun h => by
        have := gg_inj σ (by omega) (by omega) h; omega
      omega
    · show gg σ (n - 4 - k + 2) < gg σ (n - 4 - k + 1)
      rw [e2, e3]; exact a2
    · show gg σ (n - 4 - k + 3) < gg σ (n - 4 - k + 2)
      rw [e1, e2]; exact a1
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [stmt_pred] at hi
    have := hi.1
    ext; simp; omega
  · intro k hk
    have hk' := Finset.mem_filter.mp hk
    have hkn : k < n := Finset.mem_range.mp hk'.1
    have := (pp_iff σ k hkn).mp hk'.2
    simp; omega
lemma rl_inj (n : ℕ) : Function.Injective (fun σ : Equiv.Perm (Fin n) => rl σ) := by
  intro σ τ h
  have h' : (fun k : Fin n => (σ (Fin.rev k) : ℕ)) = (fun k : Fin n => (τ (Fin.rev k) : ℕ)) :=
    List.ofFn_injective h
  ext x
  have := congrFun h' (Fin.rev x)
  simpa using this

lemma rl_mem (n : ℕ) (σ : Equiv.Perm (Fin n)) : rl σ ∈ Arr (Finset.range n) := by
  rw [mem_Arr]
  refine ⟨?_, ?_⟩
  · unfold rl
    rw [List.nodup_ofFn]
    intro a b hab
    have := σ.injective (Fin.ext hab)
    exact Fin.rev_injective this
  · ext x
    simp only [rl, List.mem_toFinset, List.mem_ofFn, Finset.mem_range]
    constructor
    · rintro ⟨k, rfl⟩; exact (σ _).isLt
    · intro hx
      refine ⟨Fin.rev (σ.symm ⟨x, hx⟩), ?_⟩
      simp

lemma sum_perm (u : ℝ) (n : ℕ) :
    ∑ σ : Equiv.Perm (Fin n), u ^ (OMA.S_oeis_a242819.occ σ) = Wsum u (Finset.range n) := by
  unfold Wsum
  have himg : Finset.univ.image (fun σ : Equiv.Perm (Fin n) => rl σ) = Arr (Finset.range n) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hx
      exact rl_mem n σ
    · rw [card_Arr, Finset.card_image_of_injective _ (rl_inj n)]
      simp [Fintype.card_perm]
  rw [← himg, Finset.sum_image (fun a _ b _ h => rl_inj n h)]
  apply Finset.sum_congr rfl
  intro σ _
  rw [occ_rl]

noncomputable def TT (u : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (OMA.S_oeis_a242819.T n k : ℝ) * u ^ k

lemma TT_eq (u : ℝ) (n : ℕ) : TT u n = Wsum u (Finset.range n) := by
  rw [← sum_perm]
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      OMA.S_oeis_a242819.occ σ ∈ Finset.range (n + 1) := by
    intro σ _
    simp only [Finset.mem_range]
    have : OMA.S_oeis_a242819.occ σ ≤ n := by
      unfold OMA.S_oeis_a242819.occ
      calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
        _ = n := by simp
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  unfold TT
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_congr rfl (g := fun _ => u ^ k)]
  · simp [OMA.S_oeis_a242819.T, mul_comm]
  · intro σ hσ
    simp only [Finset.mem_filter] at hσ
    rw [hσ.2]
noncomputable def dd (s : ℝ) (j : ℕ) : ℝ :=
  if j % 3 = 0 then s ^ (j / 3) else if j % 3 = 1 then -s ^ (j / 3) else 0

lemma abstract (s : ℝ) (n : ℕ) (a U : ℕ → ℝ) (hU0 : U 0 = 0) (hUn : ∀ j, n ≤ j → U j = 0)
    (ha : ∀ j, n < j → a j = 0) (han : a n = 1)
    (h : ∀ j < n, a j - a (j + 1) = U j - s * U (j + 3)) :
    ∑ j ∈ range (n + 1), dd s j * a j = if 3 ∣ n then s ^ (n / 3) else 0 := by
  have h' : ∀ j, a j - a (j + 1) = U j - s * U (j + 3) + (if j = n then 1 else 0) := by
    intro j
    rcases lt_trichotomy j n with hj | hj | hj
    · rw [h j hj, if_neg (by omega)]; ring
    · subst hj
      rw [if_pos rfl, han, ha (j + 1) (by omega), hUn j le_rfl, hUn (j + 3) (by omega)]; ring
    · rw [ha j hj, ha (j + 1) (by omega), hUn j hj.le, hUn (j + 3) (by omega), if_neg (by omega)]
      ring
  have F : ∀ K, ∑ j ∈ range (3 * K), dd s j * a j = ∑ i ∈ range K, s ^ i * (a (3 * i) - a (3 * i + 1)) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [show 3 * (K + 1) = 3 * K + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ, ih,
        sum_range_succ]
      have e0 : (3 * K) % 3 = 0 := by omega
      have e1 : (3 * K + 1) % 3 = 1 := by omega
      have e2 : (3 * K + 1 + 1) % 3 = 2 := by omega
      have d0 : (3 * K) / 3 = K := by omega
      have d1 : (3 * K + 1) / 3 = K := by omega
      simp only [dd, e0, e1, e2, d0, d1]
      norm_num
      ring
  have T : ∀ K, ∑ i ∈ range K, s ^ i * (U (3 * i) - s * U (3 * i + 3)) = U 0 - s ^ K * U (3 * K) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [sum_range_succ, ih, show 3 * (K + 1) = 3 * K + 3 by ring]
      ring
  have hsum : ∑ j ∈ range (n + 1), dd s j * a j = ∑ j ∈ range (3 * (n + 1)), dd s j * a j := by
    apply sum_subset
    · intro x hx; simp at hx ⊢; omega
    · intro x hx hx'
      simp at hx hx'
      rw [ha x (by omega), mul_zero]
  rw [hsum, F]
  have : ∀ i, s ^ i * (a (3 * i) - a (3 * i + 1)) =
      s ^ i * (U (3 * i) - s * U (3 * i + 3)) + (if 3 * i = n then s ^ i else 0) := by
    intro i
    rw [h' (3 * i)]
    split_ifs <;> ring
  simp only [this, sum_add_distrib, T, hU0, hUn (3 * (n + 1)) (by omega)]
  simp only [mul_zero, sub_zero, zero_add]
  split_ifs with h3
  · obtain ⟨m, rfl⟩ := h3
    rw [sum_eq_single m]
    · simp
    · intro b _ hb; rw [if_neg (by omega)]
    · intro hm; simp at hm; omega
  · apply sum_eq_zero
    intro i _
    rw [if_neg]
    intro h4; exact h3 ⟨i, h4.symm⟩
theorem key (u : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), dd (1 - u) j * (n.choose j : ℝ) * TT u (n - j) =
      if 3 ∣ n then (1 - u) ^ (n / 3) else 0 := by
  set S : Finset ℕ := Finset.range n with hS
  have hcard : S.card = n := by simp [hS]
  have hlen : ∀ r ∈ Arr S, r.length = n := fun r hr => by rw [length_of_mem_Arr hr, hcard]
  let a : ℕ → ℝ := fun j => ∑ r ∈ Arr S, ind u j r
  let U : ℕ → ℝ := fun j => ∑ r ∈ Arr S, (if run r = j ∧ j < r.length then wt u j r else 0)
  have hU0 : U 0 = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    rw [if_neg]
    rintro ⟨h1, h2⟩
    cases r with
    | nil => simp at h2
    | cons x t => have := run_pos x t; omega
  have hUn : ∀ j, n ≤ j → U j = 0 := by
    intro j hj
    apply Finset.sum_eq_zero
    intro r hr
    rw [if_neg]
    rintro ⟨h1, h2⟩
    rw [hlen r hr] at h2; omega
  have ha : ∀ j, n < j → a j = 0 := by
    intro j hj
    apply Finset.sum_eq_zero
    intro r hr
    have := run_le_length r
    rw [hlen r hr] at this
    simp only [ind]
    rw [if_neg (by omega)]
  have han : a n = 1 := by
    show ∑ r ∈ Arr S, ind u n r = 1
    rw [Ainc u S n hcard.ge, hcard, Nat.choose_self, Nat.sub_self]
    simp [Wsum, Arr, occ]
  have h : ∀ j < n, a j - a (j + 1) = U j - (1 - u) * U (j + 3) := by
    intro j hj
    show ∑ r ∈ Arr S, ind u j r - ∑ r ∈ Arr S, ind u (j + 1) r = _
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    rw [point u j r (by rw [hlen r hr]; exact hj)]
    have : j < r.length := by rw [hlen r hr]; exact hj
    simp only [this, and_true]
  have := abstract (1 - u) n a U hU0 hUn ha han h
  rw [← this]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ n := by simp at hj; omega
  show _ = dd (1 - u) j * ∑ r ∈ Arr S, ind u j r
  rw [Ainc u S j (by rw [hcard]; exact hj'), hcard, ← TT_eq]
  ring
end UDD


open Finset Filter Topology

namespace UDA

/-! ### power series represented by functions on a disc -/

/-- The power series `p` converges to `f` on the open disc of radius `R`. -/
def Rep (R : ℝ) (p : PowerSeries ℂ) (f : ℂ → ℂ) : Prop := ∀ z : ℂ, ‖z‖ < R → Summable (fun n => ‖PowerSeries.coeff n p * z ^ n‖) ∧ HasSum (fun n => PowerSeries.coeff n p * z ^ n) (f z)

variable {R : ℝ}

lemma Rep.add {p q : PowerSeries ℂ} {f g : ℂ → ℂ} (hp : Rep R p f) (hq : Rep R q g) : Rep R (p + q) (fun z => f z + g z) := by
  intro z hz
  obtain ⟨a1, a2⟩ := hp z hz
  obtain ⟨b1, b2⟩ := hq z hz
  simp only [map_add, add_mul]
  exact ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_add_le _ _) (a1.add b1), a2.add b2⟩

lemma Rep.neg {p : PowerSeries ℂ} {f : ℂ → ℂ} (hp : Rep R p f) : Rep R (-p) (fun z => -f z) := by
  intro z hz
  obtain ⟨a1, a2⟩ := hp z hz
  simp only [map_neg, neg_mul, norm_neg]
  exact ⟨a1, a2.neg⟩

lemma Rep.sub {p q : PowerSeries ℂ} {f g : ℂ → ℂ} (hp : Rep R p f) (hq : Rep R q g) : Rep R (p - q) (fun z => f z - g z) := by
  simpa only [sub_eq_add_neg] using hp.add hq.neg

lemma cauchy_prod (a b : ℕ → ℂ) (x y : ℂ) (ha : Summable fun n => ‖a n‖) (hb : Summable fun n => ‖b n‖) (hx : HasSum a x) (hy : HasSum b y) :
    Summable (fun n => ‖∑ kl ∈ antidiagonal n, a kl.1 * b kl.2‖) ∧ HasSum (fun n => ∑ kl ∈ antidiagonal n, a kl.1 * b kl.2) (x * y) := by
  have h1 := summable_norm_sum_mul_antidiagonal_of_summable_norm ha hb
  refine ⟨h1, ?_⟩
  have h := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha hb
  rw [hx.tsum_eq, hy.tsum_eq] at h
  rw [h]
  exact h1.of_norm.hasSum

lemma coeff_prod (p q : PowerSeries ℂ) (z : ℂ) (n : ℕ) : PowerSeries.coeff n (p * q) * z ^ n = ∑ kl ∈ antidiagonal n, (PowerSeries.coeff kl.1 p * z ^ kl.1) * (PowerSeries.coeff kl.2 q * z ^ kl.2) := by
  rw [PowerSeries.coeff_mul, sum_mul]
  refine sum_congr rfl fun kl hkl => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
  rw [← hkl, pow_add]; ring

lemma Rep.mul {p q : PowerSeries ℂ} {f g : ℂ → ℂ} (hp : Rep R p f) (hq : Rep R q g) : Rep R (p * q) (fun z => f z * g z) := by
  intro z hz
  have h := cauchy_prod _ _ _ _ (hp z hz).1 (hq z hz).1 (hp z hz).2 (hq z hz).2
  have e : (fun n => PowerSeries.coeff n (p * q) * z ^ n) = fun n => ∑ kl ∈ antidiagonal n, (PowerSeries.coeff kl.1 p * z ^ kl.1) * (PowerSeries.coeff kl.2 q * z ^ kl.2) := funext fun n => coeff_prod p q z n
  rw [e]
  refine ⟨?_, h.2⟩
  have e2 : (fun n => ‖PowerSeries.coeff n (p * q) * z ^ n‖) = fun n => ‖∑ kl ∈ antidiagonal n, (PowerSeries.coeff kl.1 p * z ^ kl.1) * (PowerSeries.coeff kl.2 q * z ^ kl.2)‖ := funext fun n => by rw [coeff_prod]
  rw [e2]; exact h.1

lemma Rep.poly1 (c : ℂ) : Rep R (PowerSeries.X - PowerSeries.C c) (fun z => z - c) := by
  intro z _
  have h0 : ∀ n, n ∉ range 2 → PowerSeries.coeff n (PowerSeries.X - PowerSeries.C c) * z ^ n = 0 := by
    intro n hn
    rw [mem_range, not_lt] at hn
    rw [map_sub, PowerSeries.coeff_X, PowerSeries.coeff_C, if_neg (by omega), if_neg (by omega)]; simp
  have hs := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) h0
  refine ⟨summable_of_ne_finset_zero (s := range 2) fun n hn => by rw [h0 n hn, norm_zero], ?_⟩
  convert hs using 1
  rw [sum_range_succ, sum_range_one]
  simp [PowerSeries.coeff_X, PowerSeries.coeff_C]; ring

lemma Rep.pow {p : PowerSeries ℂ} {f : ℂ → ℂ} (hp : Rep R p f) (k : ℕ) : Rep R (p ^ k) (fun z => f z ^ k) := by
  induction k with
  | zero =>
    intro z _
    have h0 : ∀ n, n ∉ range 1 → PowerSeries.coeff n (p ^ 0) * z ^ n = 0 := by
      intro n hn
      rw [mem_range, not_lt] at hn
      rw [pow_zero, PowerSeries.coeff_one, if_neg (by omega), zero_mul]
    have hs := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) h0
    refine ⟨summable_of_ne_finset_zero (s := range 1) fun n hn => by rw [h0 n hn, norm_zero], ?_⟩
    convert hs using 1
    simp
  | succ k ih =>
    have := ih.mul hp
    simpa only [pow_succ] using this

lemma Rep.sum {ι : Type} (s : Finset ι) (p : ι → PowerSeries ℂ) (f : ι → ℂ → ℂ) (h : ∀ i ∈ s, Rep R (p i) (f i)) : Rep R (∑ i ∈ s, p i) (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro z _; simp [summable_zero, hasSum_zero]
  | insert a s ha ih =>
    have := (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))
    simpa only [sum_insert ha] using this

lemma Rep.unique {p q : PowerSeries ℂ} {f : ℂ → ℂ} (hR : 0 < R) (hp : Rep R p f) (hq : Rep R q f) : p = q := by
  have key : ∀ p : PowerSeries ℂ, Rep R p f → HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ (fun n => PowerSeries.coeff n p)) 0 := by
    intro p hp
    have hr : ENNReal.ofReal R ≤ (FormalMultilinearSeries.ofScalars ℂ (fun n => PowerSeries.coeff n p)).radius := by
      refine ENNReal.le_of_forall_nnreal_lt fun t ht => ?_
      have ht' : (t : ℝ) < R := by
        have := (ENNReal.lt_ofReal_iff_toReal_lt (by simp)).1 ht
        simpa using this
      refine FormalMultilinearSeries.le_radius_of_summable_norm _ ?_
      have h1 := (hp ((t : ℝ) : ℂ) (by simpa using ht')).1
      refine h1.congr fun n => ?_
      rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow]; simp
    refine ⟨ENNReal.ofReal R, hr, by simpa using hR, ?_⟩
    intro y hy
    have hy' : ‖y‖ < R := by
      rw [Metric.mem_eball, edist_zero_right] at hy
      have := (ENNReal.lt_ofReal_iff_toReal_lt (by simp)).1 hy
      simpa using this
    have := (hp y hy').2
    rw [zero_add]
    refine this.congr_fun fun n => ?_
    simp [FormalMultilinearSeries.ofScalars, smul_eq_mul]
  have h := (key p hp).eq_formalMultilinearSeries (key q hq)
  ext n
  have h2 := congrArg (fun s : FormalMultilinearSeries ℂ ℂ ℂ => s n (fun _ => 1)) h
  simpa [FormalMultilinearSeries.ofScalars] using h2

/-- A function holomorphic on a disc is represented by a power series. -/
lemma Rep.exists (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) : ∃ p : PowerSeries ℂ, Rep R p f := by
  refine ⟨PowerSeries.mk fun n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0, fun z hz => ?_⟩
  have hs : ∀ w : ℂ, ‖w‖ < R → HasSum (fun n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 * w ^ n) (f w) := by
    intro w hw
    have := Complex.hasSum_taylorSeries_on_ball hf (show w ∈ Metric.ball (0:ℂ) R by simpa using hw)
    refine this.congr_fun fun n => ?_
    simp [smul_eq_mul]; ring
  simp only [PowerSeries.coeff_mk]
  refine ⟨?_, hs z hz⟩
  obtain ⟨t, ht1, ht2⟩ := exists_between hz
  have ht0 : 0 < t := lt_of_le_of_lt (norm_nonneg z) ht1
  have hb := (hs ((t : ℝ) : ℂ) (by simpa [abs_of_pos ht0] using ht2)).summable.tendsto_atTop_zero
  obtain ⟨C, hC⟩ := hb.norm.bddAbove_range
  have hq : ‖z‖ / t < 1 := (div_lt_one ht0).2 ht1
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) ((summable_geometric_of_lt_one (by positivity) hq).mul_left C)
  have h1 := hC ⟨n, rfl⟩
  simp only at h1
  rw [norm_mul, norm_pow] at h1 ⊢
  rw [Complex.norm_real, Real.norm_of_nonneg ht0.le] at h1
  rw [div_pow]
  have h2 : 0 < t ^ n := by positivity
  calc _ = (‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0‖ * t ^ n) * (‖z‖ ^ n / t ^ n) := by field_simp
    _ ≤ C * (‖z‖ ^ n / t ^ n) := mul_le_mul_of_nonneg_right h1 (by positivity)

/-- Coefficients bounded by `B^n / n!`. -/
lemma Rep.entire (p : PowerSeries ℂ) (B : ℝ) (hB : 0 ≤ B) (h : ∀ n, ‖PowerSeries.coeff n p‖ ≤ B ^ n / n.factorial) : Rep R p (fun z => ∑' n, PowerSeries.coeff n p * z ^ n) := by
  intro z _
  have hs : Summable (fun n => ‖PowerSeries.coeff n p * z ^ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (Real.summable_pow_div_factorial (B * ‖z‖))
    rw [norm_mul, norm_pow, mul_pow, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (h n) (by positivity)
  exact ⟨hs, hs.of_norm.hasSum⟩

lemma Rep.exp (ω : ℂ) : Rep R (PowerSeries.mk fun n => ω ^ n / (n.factorial : ℂ)) (fun z => Complex.exp (ω * z)) := by
  intro z _
  simp only [PowerSeries.coeff_mk]
  have e : ∀ n : ℕ, ω ^ n / (n.factorial : ℂ) * z ^ n = (ω * z) ^ n / (n.factorial : ℂ) := by intro n; rw [mul_pow]; ring
  simp_rw [e]
  have h := NormedSpace.expSeries_div_hasSum_exp (ω * z)
  rw [← Complex.exp_eq_exp_ℂ] at h
  exact ⟨NormedSpace.norm_expSeries_div_summable (ω * z), h⟩

/-! ### coefficient asymptotics at a pole -/

lemma diff_pow (m : ℕ) : Tendsto (fun n : ℕ => (((n:ℝ) + 1) ^ (m + 1) - (n:ℝ) ^ (m + 1)) / (n:ℝ) ^ m) atTop (𝓝 (m + 1)) := by
  have hd : HasDerivAt (fun x : ℝ => (1 + x) ^ (m + 1)) ((m:ℝ) + 1) 0 := by
    have := ((hasDerivAt_id (0:ℝ)).const_add 1).fun_pow (m + 1)
    simpa using this
  have h1 : Tendsto (fun n : ℕ => (1:ℝ) / n) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_atTop_nhds_zero_nat, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [this]
  have h2 := (hasDerivAt_iff_tendsto_slope.1 hd).comp h1
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [Function.comp, slope_def_field, add_zero, one_pow, sub_zero]
  have e : (1 + 1 / (n:ℝ)) = (n + 1) / n := by field_simp
  rw [e, div_pow, pow_succ (n:ℝ) m]
  field_simp

lemma cesaro (a : ℕ → ℂ) (L : ℂ) (m : ℕ) (h : Tendsto (fun n : ℕ => a n / (n:ℂ) ^ m) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (∑ j ∈ range (n + 1), a j) / (n:ℂ) ^ (m + 1)) atTop (𝓝 (L / (m + 1))) := by
  have hm : ((m:ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
  set g : ℕ → ℝ := fun n => (n:ℝ) ^ m with hg
  set d : ℕ → ℝ := fun n => (((n:ℝ) + 1) ^ (m + 1) - (n:ℝ) ^ (m + 1)) with hd
  have hgd : ∀ n, 0 ≤ d n := fun n => by
    simp only [hd]
    have : (n:ℝ) ^ (m + 1) ≤ ((n:ℝ) + 1) ^ (m + 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
    linarith
  -- a - L d/(m+1) = o(d)
  have hdpos : ∀ᶠ n : ℕ in atTop, 0 < d n := by
    filter_upwards with n
    simp only [hd]
    have : (n:ℝ) ^ (m + 1) < ((n:ℝ) + 1) ^ (m + 1) := pow_lt_pow_left₀ (by linarith) (by positivity) (by omega)
    linarith
  have hsum : ∀ n, ∑ j ∈ range n, d j = (n:ℝ) ^ (m + 1) := by
    intro n
    have := sum_range_sub (fun j : ℕ => (j:ℝ) ^ (m + 1)) n
    simp only [Nat.cast_zero, zero_pow (by omega : m + 1 ≠ 0), sub_zero] at this
    rw [← this]
    exact sum_congr rfl fun j _ => by simp only [hd]; push_cast; rfl
  have hlim : Tendsto (fun n : ℕ => a n / (d n : ℂ)) atTop (𝓝 (L / (m + 1))) := by
    have h1 : Tendsto (fun n : ℕ => ((((((n:ℝ) + 1) ^ (m + 1) - (n:ℝ) ^ (m + 1)) / (n:ℝ) ^ m) : ℝ) : ℂ)) atTop (𝓝 (((m:ℝ) + 1 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp (diff_pow m)
    have hm' : (((m:ℝ) + 1 : ℝ) : ℂ) ≠ 0 := by push_cast; exact hm
    have h2 := h.div h1 hm'
    have e0 : (((m:ℝ) + 1 : ℝ) : ℂ) = (m:ℂ) + 1 := by push_cast; rfl
    rw [e0] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [Pi.div_apply, hd]
    push_cast
    rw [div_div_div_cancel_right₀ (pow_ne_zero _ hn0)]
  have ho : (fun n => a n - L / (m + 1) * (d n : ℂ)) =o[atTop] d := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have h1 : Tendsto (fun n : ℕ => ‖a n / (d n : ℂ) - L / (m + 1)‖) atTop (𝓝 0) := by
      have := (hlim.sub_const (L / (m + 1))).norm
      simpa using this
    filter_upwards [h1.eventually (gt_mem_nhds hc), hdpos] with n h2 h3
    have hd0 : (d n : ℂ) ≠ 0 := by exact_mod_cast h3.ne'
    have : a n - L / (m + 1) * (d n : ℂ) = (a n / (d n : ℂ) - L / (m + 1)) * (d n : ℂ) := by field_simp
    rw [this, norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right h2.le (norm_nonneg _)
  have htop : Tendsto (fun n => ∑ i ∈ range n, d i) atTop atTop := by
    simp_rw [hsum]
    exact (tendsto_pow_atTop (by omega)).comp tendsto_natCast_atTop_atTop
  have hs := ho.sum_range hgd htop
  simp_rw [hsum] at hs
  have hs2 : Tendsto (fun n : ℕ => (∑ j ∈ range n, a j) / (n:ℂ) ^ (m + 1)) atTop (𝓝 (L / (m + 1))) := by
    rw [Asymptotics.isLittleO_iff] at hs
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hs (half_pos hε))
    refine ⟨N + 1, fun n hn => ?_⟩
    have h1 := hN n (by omega)
    have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hnc : (n:ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
    have e : ∑ i ∈ range n, (a i - L / (m + 1) * (d i : ℂ)) = ∑ i ∈ range n, a i - L / (m + 1) * (n:ℂ) ^ (m + 1) := by
      rw [sum_sub_distrib, ← mul_sum]
      congr 2
      rw [← Complex.ofReal_sum, hsum]; push_cast; rfl
    rw [e, Real.norm_of_nonneg (by positivity)] at h1
    rw [dist_eq_norm]
    have e2 : (∑ j ∈ range n, a j) / (n:ℂ) ^ (m + 1) - L / (m + 1) = (∑ i ∈ range n, a i - L / (m + 1) * (n:ℂ) ^ (m + 1)) / (n:ℂ) ^ (m + 1) := by field_simp
    rw [e2, norm_div, norm_pow, Complex.norm_natCast, div_lt_iff₀ (by positivity)]
    have : 0 < (n:ℝ) ^ (m + 1) := by positivity
    nlinarith
  have hlast : Tendsto (fun n : ℕ => a n / (n:ℂ) ^ (m + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (1:ℂ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    have := h.mul h1
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    rw [pow_succ, div_mul_div_comm, mul_one]
  have := hs2.add hlast
  rw [add_zero] at this
  refine this.congr fun n => ?_
  rw [sum_range_succ, add_div]

/-- one factor of the pole -/
lemma pole_step (ρ : ℂ) (hρ : ρ ≠ 0) (G H : PowerSeries ℂ) (h : (PowerSeries.X - PowerSeries.C ρ) * G = H) (n : ℕ) :
    PowerSeries.coeff n G * ρ ^ n = -(1 / ρ) * ∑ j ∈ range (n + 1), PowerSeries.coeff j H * ρ ^ j := by
  induction n with
  | zero =>
    have h0 := congrArg (PowerSeries.coeff 0) h
    rw [sub_mul, map_sub, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_C_mul] at h0
    rw [sum_range_one, ← h0]; field_simp; ring
  | succ n ih =>
    have h0 := congrArg (PowerSeries.coeff (n + 1)) h
    rw [sub_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul] at h0
    rw [sum_range_succ, mul_add, ← ih, ← h0, pow_succ]
    field_simp; ring

theorem pole (ρ : ℂ) (hρ : ρ ≠ 0) (k : ℕ) : ∀ (G H : PowerSeries ℂ) (v : ℂ), (PowerSeries.X - PowerSeries.C ρ) ^ (k + 1) * G = H →
    HasSum (fun n => PowerSeries.coeff n H * ρ ^ n) v →
    Tendsto (fun n : ℕ => PowerSeries.coeff n G * ρ ^ n / (n:ℂ) ^ k) atTop (𝓝 ((-(1 / ρ)) ^ (k + 1) * v / (k.factorial : ℂ))) := by
  induction k with
  | zero =>
    intro G H v h hv
    rw [zero_add, pow_one] at h
    have h1 := (hv.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul (-(1 / ρ))
    simp only [zero_add, pow_one, pow_zero, div_one, Nat.factorial_zero, Nat.cast_one]
    refine h1.congr fun n => ?_
    rw [pole_step ρ hρ G H h n]; rfl
  | succ k ih =>
    intro G H v h hv
    have h1 : (PowerSeries.X - PowerSeries.C ρ) ^ (k + 1) * ((PowerSeries.X - PowerSeries.C ρ) * G) = H := by
      rw [← h, pow_succ _ (k + 1)]; ring
    have h2 := ih _ H v h1 hv
    have h3 := (cesaro _ _ k h2).const_mul (-(1 / ρ))
    have e : -(1 / ρ) * ((-(1 / ρ)) ^ (k + 1) * v / (k.factorial : ℂ) / ((k:ℂ) + 1)) = (-(1 / ρ)) ^ (k + 1 + 1) * v / ((k + 1).factorial : ℂ) := by
      rw [Nat.factorial_succ]; push_cast
      have : (k:ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : k + 1 ≠ 0)
      have hf : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      rw [pow_succ (-(1 / ρ)) (k + 1)]
      field_simp
    rw [e] at h3
    refine h3.congr fun n => ?_
    rw [pole_step ρ hρ G _ rfl n, mul_div_assoc]

/-! ### the denominator -/

noncomputable def a0 : ℝ := Real.sqrt 3 / 2
noncomputable def ρ0 : ℝ := 2 * Real.pi / (3 * Real.sqrt 3)
lemma ρ0_pos : 0 < ρ0 := by unfold ρ0; have := Real.pi_pos; positivity
lemma a_rho : a0 * ρ0 = Real.pi / 3 := by unfold a0 ρ0; have : Real.sqrt 3 ≠ 0 := (by positivity); field_simp
noncomputable def om : ℂ := ⟨-1/2, a0⟩
noncomputable def omb : ℂ := ⟨-1/2, -a0⟩

lemma a0_sq : a0 * a0 = 3 / 4 := by unfold a0; rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
lemma om_sq : om ^ 2 = omb := by
  rw [pow_two]; apply Complex.ext
  · simp only [om, omb, Complex.mul_re]; have := a0_sq; linarith
  · simp only [om, omb, Complex.mul_im]; ring
lemma om_mul : om * omb = 1 := by
  apply Complex.ext
  · simp only [om, omb, Complex.mul_re, Complex.one_re]; have := a0_sq; linarith
  · simp only [om, omb, Complex.mul_im, Complex.one_im]; ring
lemma omb_sq : omb ^ 2 = om := by
  have h1 := om_mul
  have h2 := om_sq
  calc omb ^ 2 = omb ^ 2 * (om * omb) * 1 := by rw [h1]; ring
    _ = om * omb ^ 3 := by ring
    _ = om := by
      have : omb ^ 3 = 1 := by
        calc omb ^ 3 = omb * omb ^ 2 := by ring
          _ = om ^ 2 * (omb * omb) := by rw [om_sq]; ring
          _ = (om * omb) ^ 2 := by ring
          _ = 1 := by rw [h1, one_pow]
      rw [this, mul_one]
lemma om_cube : om ^ 3 = 1 := by rw [pow_succ, om_sq, mul_comm]; exact om_mul
lemma omb_cube : omb ^ 3 = 1 := by rw [pow_succ, omb_sq]; exact om_mul
lemma om_add : om + omb = -1 := by
  apply Complex.ext
  · simp only [om, omb, Complex.add_re, Complex.neg_re, Complex.one_re]; norm_num
  · simp [om, omb]
lemma om_sub : om - omb = 2 * a0 * Complex.I := by
  apply Complex.ext
  · simp [om, omb]
  · simp [om, omb]; ring
lemma I3 : (Complex.I / (Real.sqrt 3 : ℂ)) * (omb - om) = 1 := by
  have h : omb - om = -(2 * a0 * Complex.I) := by rw [← om_sub]; ring
  have h3 : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 3 ≠ 0)
  rw [h]; unfold a0; push_cast
  field_simp
  rw [Complex.I_sq]; ring

/-- coefficients of `S0 - S1` at `s = 1` -/
noncomputable def δ (j : ℕ) : ℂ := (if j % 3 = 0 then 1 else if j % 3 = 1 then -1 else 0) / (j.factorial : ℂ)
noncomputable def pd : PowerSeries ℂ := PowerSeries.mk δ
noncomputable def fd (z : ℂ) : ℂ := Complex.I / (Real.sqrt 3 : ℂ) * (omb * Complex.exp (omb * z) - om * Complex.exp (om * z))

lemma δ_eq (j : ℕ) : δ j = Complex.I / (Real.sqrt 3 : ℂ) * (omb * omb ^ j - om * om ^ j) / (j.factorial : ℂ) := by
  unfold δ
  congr 1
  have hj := Nat.div_add_mod j 3
  have hp : ∀ w : ℂ, w ^ 3 = 1 → w ^ j = w ^ (j % 3) := by
    intro w hw
    conv_lhs => rw [← hj]
    rw [pow_add, pow_mul, hw, one_pow, one_mul]
  rw [hp _ om_cube, hp _ omb_cube]
  have hlt := Nat.mod_lt j (by norm_num : 3 > 0)
  interval_cases hk : j % 3
  · simp only [pow_zero, mul_one]; rw [I3]; simp
  · simp only [pow_one]
    have : omb * omb - om * om = om - omb := by rw [← pow_two, ← pow_two, omb_sq, om_sq]
    rw [this]
    have := I3
    have e : Complex.I / (Real.sqrt 3 : ℂ) * (om - omb) = -(Complex.I / (Real.sqrt 3 : ℂ) * (omb - om)) := by ring
    rw [e, this]; simp
  · have : omb * omb ^ 2 - om * om ^ 2 = 0 := by rw [← pow_succ', ← pow_succ', omb_cube, om_cube, sub_self]
    rw [this]; simp

lemma rep_pd (R : ℝ) : Rep R pd fd := by
  intro z hz
  obtain ⟨a1, a2⟩ := Rep.exp (R := R) om z hz
  obtain ⟨b1, b2⟩ := Rep.exp (R := R) omb z hz
  simp only [PowerSeries.coeff_mk] at a1 a2 b1 b2
  set c := Complex.I / (Real.sqrt 3 : ℂ) with hc
  have e : ∀ n, PowerSeries.coeff n pd * z ^ n = c * (omb * (omb ^ n / (n.factorial : ℂ) * z ^ n) - om * (om ^ n / (n.factorial : ℂ) * z ^ n)) := by
    intro n
    unfold pd
    rw [PowerSeries.coeff_mk, δ_eq]; ring
  simp_rw [e]
  have hs : HasSum (fun n => c * (omb * (omb ^ n / (n.factorial : ℂ) * z ^ n) - om * (om ^ n / (n.factorial : ℂ) * z ^ n))) (fd z) := ((b2.mul_left omb).sub (a2.mul_left om)).mul_left c
  refine ⟨?_, hs⟩
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (((b1.mul_left ‖omb‖).add (a1.mul_left ‖om‖)).mul_left ‖c‖)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (le_of_eq ?_)) (norm_nonneg _)
  rw [norm_mul, norm_mul om]

lemma fd_diff : Differentiable ℂ fd := by unfold fd; fun_prop

lemma om_exp : om = Complex.exp (2 * Real.pi / 3 * Complex.I) := by
  have h : (2 * Real.pi / 3 * Complex.I : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have e : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [e, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  apply Complex.ext
  · simp [om]; norm_num
  · simp [om, a0]

lemma fd_zero (z : ℂ) (hz : fd z = 0) : ∃ k : ℤ, z = ρ0 * (1 + 3 * k) := by
  have h3 : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 3 ≠ 0)
  unfold fd at hz
  have hc : Complex.I / (Real.sqrt 3 : ℂ) ≠ 0 := div_ne_zero Complex.I_ne_zero h3
  have h1 : omb * Complex.exp (omb * z) - om * Complex.exp (om * z) = 0 := (mul_eq_zero.1 hz).resolve_left hc
  have h2 : Complex.exp ((om - omb) * z) = om := by
    rw [sub_mul, Complex.exp_sub]
    rw [div_eq_iff (Complex.exp_ne_zero _)]
    have h4 : om * (om * Complex.exp (omb * z)) = om * Complex.exp (om * z) := by
      rw [← mul_assoc, ← pow_two, om_sq]; linear_combination h1
    have hom : om ≠ 0 := by intro h0; have := om_mul; rw [h0, zero_mul] at this; exact zero_ne_one this
    exact (mul_left_cancel₀ hom h4).symm
  rw [om_sub] at h2
  conv_rhs at h2 => rw [om_exp]
  rw [Complex.exp_eq_exp_iff_exists_int] at h2
  obtain ⟨k, hk⟩ := h2
  refine ⟨k, ?_⟩
  have ha : (a0 : ℂ) ≠ 0 := by exact_mod_cast (by unfold a0; positivity : a0 ≠ 0)
  have har : (a0 : ℂ) * (ρ0 : ℂ) = (Real.pi : ℂ) / 3 := by exact_mod_cast a_rho
  have h5 : Complex.I * (2 * (a0 * z)) = Complex.I * (2 * (Real.pi / 3 * (1 + 3 * k))) := by linear_combination hk
  have h6 := mul_left_cancel₀ Complex.I_ne_zero h5
  have h7 : (a0 : ℂ) * z = a0 * (ρ0 * (1 + 3 * k)) := by rw [← mul_assoc, har]; linear_combination h6 / 2
  exact mul_left_cancel₀ ha h7

lemma exp_rho : Complex.exp (om * ρ0) = Complex.exp (-(ρ0 / 2 : ℝ)) * Complex.exp (Real.pi / 3 * Complex.I) ∧ Complex.exp (omb * ρ0) = Complex.exp (-(ρ0 / 2 : ℝ)) * Complex.exp (-(Real.pi / 3 * Complex.I)) := by
  have har : (a0 : ℂ) * (ρ0 : ℂ) = (Real.pi : ℂ) / 3 := by exact_mod_cast a_rho
  have e1 : om = -1/2 + a0 * Complex.I := by apply Complex.ext <;> simp [om]
  have e2 : omb = -1/2 - a0 * Complex.I := by apply Complex.ext <;> simp [omb]
  constructor
  · rw [← Complex.exp_add, e1]; congr 1; push_cast; linear_combination Complex.I * har
  · rw [← Complex.exp_add, e2]; congr 1; push_cast; linear_combination -Complex.I * har

lemma exp3 : Complex.exp (Real.pi / 3 * Complex.I) = -omb ∧ Complex.exp (-(Real.pi / 3 * Complex.I)) = -om := by
  have h : ∀ x : ℝ, Complex.exp ((x:ℂ) * Complex.I) = ⟨Real.cos x, Real.sin x⟩ := by
    intro x; rw [Complex.exp_mul_I]
    apply Complex.ext
    · simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    · simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  constructor
  · have := h (Real.pi / 3); push_cast at this; rw [this, Real.cos_pi_div_three, Real.sin_pi_div_three]
    apply Complex.ext <;> simp [omb, a0]; norm_num
  · have := h (-(Real.pi / 3)); push_cast at this
    rw [show -((Real.pi : ℂ) / 3 * Complex.I) = -((Real.pi : ℂ) / 3) * Complex.I by ring, this, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three, Real.sin_pi_div_three]
    apply Complex.ext <;> simp [om, a0]; norm_num

lemma fd_rho : fd ρ0 = 0 := by
  unfold fd
  rw [exp_rho.1, exp_rho.2, exp3.1, exp3.2]; ring

lemma fd_deriv : HasDerivAt fd (-Complex.exp (-(ρ0 / 2 : ℝ))) (ρ0 : ℂ) := by
  have h1 : ∀ w : ℂ, HasDerivAt (fun z => Complex.exp (w * z)) (Complex.exp (w * ρ0) * w) (ρ0 : ℂ) := by
    intro w
    have := ((hasDerivAt_id (ρ0 : ℂ)).const_mul w).cexp
    simpa using this
  have h2 := (((h1 omb).const_mul omb).sub ((h1 om).const_mul om)).const_mul (Complex.I / (Real.sqrt 3 : ℂ))
  have e : Complex.I / (Real.sqrt 3 : ℂ) * (omb * (Complex.exp (omb * ρ0) * omb) - om * (Complex.exp (om * ρ0) * om)) = -Complex.exp (-(ρ0 / 2 : ℝ)) := by
    rw [exp_rho.1, exp_rho.2, exp3.1, exp3.2]
    set E := Complex.exp (-(ρ0 / 2 : ℝ))
    have h := I3
    have hm := om_mul
    linear_combination (-E) * h + Complex.I / (Real.sqrt 3 : ℂ) * E * (om - omb) * hm
  rw [e] at h2
  exact h2

/-- `1/ε` where `fd z = (z - ρ0) ε z`. -/
lemma fact : ∃ (pg : PowerSeries ℂ) (g : ℂ → ℂ), Rep (2 * ρ0) pg g ∧ pd * pg = PowerSeries.X - PowerSeries.C (ρ0 : ℂ) ∧ g ρ0 = -(Complex.exp (-(ρ0 / 2 : ℝ)))⁻¹ := by
  have hρ := ρ0_pos
  set ε : ℂ → ℂ := dslope fd ρ0 with hε
  have hεd : Differentiable ℂ ε := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope (by simp)).2 fd_diff.differentiableOn
  have hεv : ε ρ0 = -Complex.exp (-(ρ0 / 2 : ℝ)) := by rw [hε, dslope_same, fd_deriv.deriv]
  have hmul : ∀ z, (z - ρ0) * ε z = fd z := by
    intro z
    have := sub_smul_dslope fd (ρ0 : ℂ) z
    rw [fd_rho, sub_zero, smul_eq_mul] at this; exact this
  have hne : ∀ z ∈ Metric.ball (0:ℂ) (2 * ρ0), ε z ≠ 0 := by
    intro z hz h0
    by_cases hzr : z = ρ0
    · rw [hzr, hεv] at h0
      exact Complex.exp_ne_zero _ (neg_eq_zero.1 h0)
    · have h1 := hmul z
      rw [h0, mul_zero] at h1
      obtain ⟨k, hk⟩ := fd_zero z h1.symm
      rw [mem_ball_zero_iff, hk] at hz
      have hn : ‖(ρ0 : ℂ) * (1 + 3 * k)‖ = ρ0 * |(1 + 3 * k : ℤ)| := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
        congr 1
        have : (1 + 3 * (k:ℂ)) = ((1 + 3 * k : ℤ) : ℂ) := by push_cast; rfl
        rw [this, Complex.norm_intCast]; push_cast; rfl
      rw [hn] at hz
      have h2 : ((|(1 + 3 * k : ℤ)| : ℤ) : ℝ) < 2 := by
        have : ρ0 * ((|(1 + 3 * k : ℤ)| : ℤ) : ℝ) < ρ0 * 2 := by linarith
        exact lt_of_mul_lt_mul_left this hρ.le
      have h3 : |(1 + 3 * k : ℤ)| < 2 := by exact_mod_cast h2
      rw [abs_lt] at h3
      have : k = 0 := by omega
      apply hzr; rw [hk, this]; simp
  obtain ⟨pe, hpe⟩ := Rep.exists (R := 2 * ρ0) ε hεd.differentiableOn
  obtain ⟨pg, hpg⟩ := Rep.exists (R := 2 * ρ0) (fun z => (ε z)⁻¹) (hεd.differentiableOn.inv hne)
  refine ⟨pg, _, hpg, ?_, by rw [hεv, inv_neg]⟩
  have hR : (0:ℝ) < 2 * ρ0 := by positivity
  have h1 : Rep (2 * ρ0) (pd * pg) (fun z => fd z * (ε z)⁻¹) := (rep_pd _).mul hpg
  have h2 := Rep.poly1 (R := 2 * ρ0) (ρ0 : ℂ)
  refine Rep.unique hR h1 ?_
  intro z hz
  have h3 := h2 z hz
  have e : fd z * (ε z)⁻¹ = z - ρ0 := by
    rw [← hmul z, mul_assoc, mul_inv_cancel₀ (hne z (by simpa using hz)), mul_one]
  change _ ∧ HasSum _ (fd z * (ε z)⁻¹)
  rw [e]; exact h3

/-! ### the columns -/

open Polynomial in
noncomputable def ddp (j : ℕ) : Polynomial ℝ := if j % 3 = 0 then (1 - X) ^ (j / 3) else if j % 3 = 1 then -(1 - X) ^ (j / 3) else 0
open Polynomial in
noncomputable def epn (n : ℕ) : Polynomial ℝ := if 3 ∣ n then (1 - X) ^ (n / 3) else 0
open Polynomial in
noncomputable def Tp (n : ℕ) : Polynomial ℝ := ∑ k ∈ range (n + 1), C ((OMA.S_oeis_a242819.T n k : ℝ)) * X ^ k

lemma T_big (n k : ℕ) (h : n < k) : OMA.S_oeis_a242819.T n k = 0 := by
  unfold OMA.S_oeis_a242819.T
  rw [card_eq_zero, filter_eq_empty_iff]
  intro σ _ h2
  have : OMA.S_oeis_a242819.occ σ ≤ n := by
    unfold OMA.S_oeis_a242819.occ
    exact (card_le_univ _).trans (by simp)
  omega

open Polynomial in
lemma Tp_coeff (n k : ℕ) : (Tp n).coeff k = (OMA.S_oeis_a242819.T n k : ℝ) := by
  unfold Tp
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow]
  simp only [mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [mem_range, not_lt] at h
    rw [T_big n k (by omega)]; simp

open Polynomial in
lemma omx_succ (m a : ℕ) : ((1 - X : Polynomial ℝ) ^ (m + 1)).coeff (a + 1) = ((1 - X : Polynomial ℝ) ^ m).coeff (a + 1) - ((1 - X : Polynomial ℝ) ^ m).coeff a := by
  rw [pow_succ, mul_sub, mul_one, coeff_sub, coeff_mul_X]
open Polynomial in
lemma omx_zero (m : ℕ) : ((1 - X : Polynomial ℝ) ^ m).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero]; simp
open Polynomial in
lemma omx_one (m : ℕ) : ((1 - X : Polynomial ℝ) ^ m).coeff 1 = -(m:ℝ) := by
  induction m with
  | zero => simp [coeff_one]
  | succ m ih => rw [omx_succ m 0, ih, omx_zero]; push_cast; ring
open Polynomial in
lemma omx_bound (m : ℕ) : ∀ a, |((1 - X : Polynomial ℝ) ^ m).coeff a| ≤ 2 ^ m := by
  induction m with
  | zero =>
    intro a
    rw [pow_zero, coeff_one]; split_ifs <;> simp
  | succ m ih =>
    intro a
    cases a with
    | zero => rw [omx_zero, abs_one]; exact one_le_pow₀ (by norm_num)
    | succ a =>
      rw [omx_succ]
      have h1 := ih (a + 1)
      have h2 := ih a
      have h3 := abs_sub (((1 - X : Polynomial ℝ) ^ m).coeff (a + 1)) (((1 - X : Polynomial ℝ) ^ m).coeff a)
      rw [pow_succ]; linarith

lemma ddp_bound (j a : ℕ) : |(ddp j).coeff a| ≤ 2 ^ j := by
  have h : (2:ℝ) ^ (j / 3) ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) (Nat.div_le_self _ _)
  unfold ddp
  split_ifs
  · exact (omx_bound _ a).trans h
  · rw [Polynomial.coeff_neg, abs_neg]; exact (omx_bound _ a).trans h
  · simp
lemma epn_bound (j a : ℕ) : |(epn j).coeff a| ≤ 2 ^ j := by
  have h : (2:ℝ) ^ (j / 3) ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) (Nat.div_le_self _ _)
  unfold epn
  split_ifs
  · exact (omx_bound _ a).trans h
  · simp

noncomputable def Dser (a : ℕ) : PowerSeries ℂ := PowerSeries.mk fun j => (((ddp j).coeff a : ℝ) : ℂ) / (j.factorial : ℂ)
noncomputable def Nser (a : ℕ) : PowerSeries ℂ := PowerSeries.mk fun j => (((epn j).coeff a : ℝ) : ℂ) / (j.factorial : ℂ)
noncomputable def Gser (b : ℕ) : PowerSeries ℂ := PowerSeries.mk fun n => (((Tp n).coeff b : ℝ) : ℂ) / (n.factorial : ℂ)

lemma coe_bound (x : ℝ) (j : ℕ) (h : |x| ≤ 2 ^ j) : ‖((x : ℝ) : ℂ) / (j.factorial : ℂ)‖ ≤ 2 ^ j / j.factorial := by
  rw [norm_div, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
  exact div_le_div_of_nonneg_right h (by positivity)

lemma rep_D (R : ℝ) (a : ℕ) : Rep R (Dser a) (fun z => ∑' n, PowerSeries.coeff n (Dser a) * z ^ n) :=
  Rep.entire _ 2 (by norm_num) fun n => by unfold Dser; rw [PowerSeries.coeff_mk]; exact coe_bound _ _ (ddp_bound n a)
lemma rep_N (R : ℝ) (a : ℕ) : Rep R (Nser a) (fun z => ∑' n, PowerSeries.coeff n (Nser a) * z ^ n) :=
  Rep.entire _ 2 (by norm_num) fun n => by unfold Nser; rw [PowerSeries.coeff_mk]; exact coe_bound _ _ (epn_bound n a)

lemma Dser_zero : Dser 0 = pd := by
  unfold Dser pd
  ext j
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  unfold ddp δ
  split_ifs
  · rw [omx_zero]; simp
  · rw [Polynomial.coeff_neg, omx_zero]; simp
  · simp

def KEY : Prop := ∀ (u : ℝ) (n : ℕ), ∑ j ∈ range (n + 1), (if j % 3 = 0 then (1 - u) ^ (j / 3) else if j % 3 = 1 then -(1 - u) ^ (j / 3) else 0) * (n.choose j : ℝ) *
  (∑ k ∈ range (n - j + 1), (OMA.S_oeis_a242819.T (n - j) k : ℝ) * u ^ k) = if 3 ∣ n then (1 - u) ^ (n / 3) else 0

open Polynomial in
lemma key_poly (hK : KEY) (n : ℕ) : ∑ j ∈ range (n + 1), C (n.choose j : ℝ) * (ddp j * Tp (n - j)) = epn n := by
  refine Polynomial.funext fun u => ?_
  rw [eval_finsetSum]
  have h := hK u n
  have e2 : (epn n).eval u = if 3 ∣ n then (1 - u) ^ (n / 3) else 0 := by
    unfold epn; split_ifs <;> simp
  rw [e2, ← h]
  refine sum_congr rfl fun j _ => ?_
  rw [eval_mul, eval_mul, eval_C]
  have e3 : (ddp j).eval u = if j % 3 = 0 then (1 - u) ^ (j / 3) else if j % 3 = 1 then -(1 - u) ^ (j / 3) else 0 := by
    unfold ddp; split_ifs <;> simp
  have e4 : (Tp (n - j)).eval u = ∑ k ∈ range (n - j + 1), (OMA.S_oeis_a242819.T (n - j) k : ℝ) * u ^ k := by
    unfold Tp; rw [eval_finsetSum]; exact sum_congr rfl fun k _ => by simp
  rw [e3, e4]; ring

lemma key_series (hK : KEY) (k : ℕ) : ∑ i ∈ range (k + 1), Dser i * Gser (k - i) = Nser k := by
  ext n
  rw [map_sum]
  simp_rw [PowerSeries.coeff_mul]
  have h := congrArg (fun p => Polynomial.coeff p k) (key_poly hK n)
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul] at h
  simp only [Polynomial.coeff_mul] at h
  unfold Dser Gser Nser
  simp only [PowerSeries.coeff_mk]
  rw [← h]
  simp_rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [sum_comm]
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [mul_sum, sum_div]
  refine sum_congr rfl fun i _ => ?_
  have hc : ((n.choose j : ℕ) : ℂ) * (j.factorial : ℂ) * ((n - j).factorial : ℂ) = (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ n)
  have f1 : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have f2 : ((n - j).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have f3 : ((n.choose j : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : j ≤ n)).ne'
  rw [← hc]
  field_simp

theorem columns (hK : KEY) : ∃ (gv n0 d1 : ℂ), gv = -(Complex.exp (-(ρ0 / 2 : ℝ)))⁻¹ ∧ HasSum (fun n => PowerSeries.coeff n (Nser 0) * (ρ0 : ℂ) ^ n) n0 ∧
    HasSum (fun n => PowerSeries.coeff n (Dser 1) * (ρ0 : ℂ) ^ n) d1 ∧
    ∀ k, ∃ h : ℂ → ℂ, Rep (2 * ρ0) ((PowerSeries.X - PowerSeries.C (ρ0 : ℂ)) ^ (k + 1) * Gser k) h ∧ h ρ0 = gv * n0 * (-(gv * d1)) ^ k := by
  have hρ := ρ0_pos
  have hin : ‖(ρ0 : ℂ)‖ < 2 * ρ0 := by rw [Complex.norm_real, Real.norm_of_nonneg hρ.le]; linarith
  obtain ⟨pg, g, hg, hfac, hgv⟩ := fact
  set Dn : ℕ → ℂ → ℂ := fun a z => ∑' n, PowerSeries.coeff n (Dser a) * z ^ n with hDn
  set Nn : ℕ → ℂ → ℂ := fun a z => ∑' n, PowerSeries.coeff n (Nser a) * z ^ n with hNn
  refine ⟨g ρ0, Nn 0 ρ0, Dn 1 ρ0, hgv, (rep_N (2 * ρ0) 0 _ hin).2, (rep_D (2 * ρ0) 1 _ hin).2, fun k => ?_⟩
  set Y := PowerSeries.X - PowerSeries.C (ρ0 : ℂ) with hY
  have hYr : Rep (2 * ρ0) Y (fun z => z - ρ0) := Rep.poly1 _
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hser := key_series hK k
    rw [sum_range_succ', Dser_zero, Nat.sub_zero] at hser
    have hid : Y ^ (k + 1) * Gser k = pg * (Y ^ k * Nser k - ∑ i ∈ range k, Dser (i + 1) * Y ^ i * (Y ^ (k - 1 - i + 1) * Gser (k - 1 - i))) := by
      have e1 : Y ^ k * (∑ i ∈ range k, Dser (i + 1) * Gser (k - (i + 1))) = ∑ i ∈ range k, Dser (i + 1) * Y ^ i * (Y ^ (k - 1 - i + 1) * Gser (k - 1 - i)) := by
        rw [mul_sum]
        refine sum_congr rfl fun i hi => ?_
        rw [mem_range] at hi
        have e2 : Y ^ k = Y ^ i * Y ^ (k - 1 - i + 1) := by rw [← pow_add]; congr 1; omega
        rw [e2, show k - (i + 1) = k - 1 - i by omega]; ring
      rw [← e1, ← mul_sub, ← hser, add_sub_cancel_left, pow_succ, ← hfac]; ring
    choose! hf hf1 hf2 using ih
    refine ⟨fun z => g z * ((z - ρ0) ^ k * Nn k z - ∑ i ∈ range k, Dn (i + 1) z * (z - ρ0) ^ i * hf (k - 1 - i) z), ?_, ?_⟩
    · rw [hid]
      refine hg.mul (((hYr.pow k).mul (rep_N _ k)).sub (Rep.sum _ _ _ fun i hi => ?_))
      rw [mem_range] at hi
      exact ((rep_D _ (i + 1)).mul (hYr.pow i)).mul (hf1 (k - 1 - i) (by omega))
    · simp only [sub_self]
      cases k with
      | zero => simp
      | succ k =>
        rw [sum_range_succ']
        have hz : ∑ i ∈ range k, Dn (i + 1 + 1) ρ0 * (0:ℂ) ^ (i + 1) * hf (k + 1 - 1 - (i + 1)) ρ0 = 0 := sum_eq_zero fun i _ => by rw [zero_pow (by omega), mul_zero, zero_mul]
        rw [hz, zero_pow (by omega), zero_mul, zero_add, pow_zero, mul_one, hf2 (k + 1 - 1 - 0) (by omega)]
        simp only [Nat.add_sub_cancel, Nat.sub_zero, zero_add]
        rw [pow_succ]; ring

/-! ### the values -/

noncomputable def s0 (j : ℕ) : ℂ := (if j % 3 = 0 then 1 else 0) / (j.factorial : ℂ)
lemma s0_eq (j : ℕ) : s0 j = (1 + om ^ j + omb ^ j) / 3 / (j.factorial : ℂ) := by
  unfold s0
  congr 1
  have hj := Nat.div_add_mod j 3
  have hp : ∀ w : ℂ, w ^ 3 = 1 → w ^ j = w ^ (j % 3) := by
    intro w hw
    conv_lhs => rw [← hj]
    rw [pow_add, pow_mul, hw, one_pow, one_mul]
  rw [hp _ om_cube, hp _ omb_cube]
  have hlt := Nat.mod_lt j (by norm_num : 3 > 0)
  have ha := om_add
  interval_cases hk : j % 3
  · simp; norm_num
  · simp only [pow_one]; rw [add_assoc, ha]; norm_num
  · rw [om_sq, omb_sq, add_assoc, add_comm omb, ha]; norm_num

lemma exp_sum (w x : ℂ) : HasSum (fun n : ℕ => w ^ n / (n.factorial : ℂ) * x ^ n) (Complex.exp (w * x)) := by
  have := (Rep.exp (R := ‖x‖ + 1) w x (by linarith)).2
  simpa only [PowerSeries.coeff_mk] using this

lemma jexp_sum (w x : ℂ) : HasSum (fun n : ℕ => (n:ℂ) * (w ^ n / (n.factorial : ℂ) * x ^ n)) (w * x * Complex.exp (w * x)) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  refine ((exp_sum w x).mul_left (w * x)).congr_fun fun n => ?_
  rw [Nat.factorial_succ]; push_cast
  have h1 : (n:ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
  have h2 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp
  ring

noncomputable def Ev : ℂ := Complex.exp (-(ρ0 / 2 : ℝ))

lemma S0_val : HasSum (fun n => s0 n * (ρ0 : ℂ) ^ n) ((Complex.exp ρ0 + Ev) / 3) := by
  have h := (((exp_sum 1 ρ0).add (exp_sum om ρ0)).add (exp_sum omb ρ0)).div_const 3
  rw [one_mul, exp_rho.1, exp_rho.2, exp3.1, exp3.2] at h
  have e : (Complex.exp ρ0 + Complex.exp (-(ρ0 / 2 : ℝ)) * -omb + Complex.exp (-(ρ0 / 2 : ℝ)) * -om) / 3 = (Complex.exp ρ0 + Ev) / 3 := by
    unfold Ev
    have := om_add
    linear_combination (-Complex.exp (-(ρ0 / 2 : ℝ)) / 3) * this
  rw [e] at h
  refine h.congr_fun fun n => ?_
  rw [s0_eq, one_pow]; ring

lemma δ_val : HasSum (fun n => δ n * (ρ0 : ℂ) ^ n) 0 := by
  have h := (rep_pd (2 * ρ0) (ρ0 : ℂ) (by have := ρ0_pos; rw [Complex.norm_real, Real.norm_of_nonneg this.le]; linarith)).2
  rw [fd_rho] at h
  unfold pd at h
  simpa only [PowerSeries.coeff_mk] using h

lemma jδ_val : HasSum (fun n : ℕ => (n:ℂ) * (δ n * (ρ0 : ℂ) ^ n)) (-(ρ0 : ℂ) * Ev) := by
  have h := (((jexp_sum omb ρ0).mul_left omb).sub ((jexp_sum om ρ0).mul_left om)).mul_left (Complex.I / (Real.sqrt 3 : ℂ))
  rw [exp_rho.1, exp_rho.2, exp3.1, exp3.2] at h
  have e : Complex.I / (Real.sqrt 3 : ℂ) * (omb * (omb * ρ0 * (Complex.exp (-(ρ0 / 2 : ℝ)) * -om)) - om * (om * ρ0 * (Complex.exp (-(ρ0 / 2 : ℝ)) * -omb))) = -(ρ0 : ℂ) * Ev := by
    unfold Ev
    set E := Complex.exp (-(ρ0 / 2 : ℝ))
    have h := I3
    have hm := om_mul
    linear_combination (-E * ρ0) * h + Complex.I / (Real.sqrt 3 : ℂ) * E * ρ0 * (om - omb) * hm
  rw [e] at h
  refine h.congr_fun fun n => ?_
  rw [δ_eq]; ring

lemma N0_coeff (n : ℕ) : PowerSeries.coeff n (Nser 0) = s0 n := by
  unfold Nser s0 epn
  rw [PowerSeries.coeff_mk]
  by_cases h : 3 ∣ n
  · rw [if_pos h, if_pos (Nat.mod_eq_zero_of_dvd h), omx_zero]; simp
  · rw [if_neg h, if_neg (fun h' => h (Nat.dvd_of_mod_eq_zero h'))]; simp

lemma D1_coeff (n : ℕ) : PowerSeries.coeff n (Dser 1) = -((n:ℂ) * δ n + (s0 n - δ n)) / 3 := by
  unfold Dser δ s0 ddp
  rw [PowerSeries.coeff_mk]
  have hj := Nat.div_add_mod n 3
  have hc : (n:ℂ) = 3 * ((n / 3 : ℕ) : ℂ) + ((n % 3 : ℕ) : ℂ) := by exact_mod_cast hj.symm
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hlt := Nat.mod_lt n (by norm_num : 3 > 0)
  rw [hc]
  generalize hq : n / 3 = q
  interval_cases hk : n % 3
  · simp only [if_true]; rw [omx_one]; push_cast; field_simp; ring
  · simp only [one_ne_zero, if_false, if_true]; rw [Polynomial.coeff_neg, omx_one]; push_cast; field_simp; ring
  · simp

theorem final (hK : KEY) (k : ℕ) : Tendsto (fun n : ℕ => (OMA.S_oeis_a242819.T n k : ℝ) / n.factorial * ρ0 ^ n / (n:ℝ) ^ k) atTop (𝓝 (OMA.S_oeis_a242819.c k)) := by
  have hρ := ρ0_pos
  have hρc : (ρ0 : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  obtain ⟨gv, n0, d1, h1, h2, h3, h4⟩ := columns hK
  have hn0 : n0 = (Complex.exp ρ0 + Ev) / 3 := by
    simp_rw [N0_coeff] at h2
    exact h2.unique S0_val
  have hd1 : d1 = -(-(ρ0 : ℂ) * Ev + (Complex.exp ρ0 + Ev) / 3) / 3 := by
    refine h3.unique ?_
    have h := ((jδ_val.add (S0_val.sub δ_val)).neg).div_const 3
    rw [sub_zero] at h
    refine h.congr_fun fun n => ?_
    rw [D1_coeff]; ring
  obtain ⟨h, hr, hv⟩ := h4 k
  have hin : ‖(ρ0 : ℂ)‖ < 2 * ρ0 := by rw [Complex.norm_real, Real.norm_of_nonneg hρ.le]; linarith
  have hp := pole (ρ0 : ℂ) hρc k (Gser k) _ (h ρ0) rfl (hr _ hin).2
  rw [hv] at hp
  -- the constant
  have hEv : Ev ≠ 0 := Complex.exp_ne_zero _
  have hEx : Complex.exp ρ0 / Ev = ((Real.exp (Real.pi / Real.sqrt 3) : ℝ) : ℂ) := by
    unfold Ev
    rw [← Complex.exp_sub, Complex.ofReal_exp]
    congr 1
    have : ρ0 + ρ0 / 2 = Real.pi / Real.sqrt 3 := by
      unfold ρ0
      have : Real.sqrt 3 ≠ 0 := by positivity
      field_simp; norm_num
    rw [← this]; push_cast; ring
  have hc0 : (OMA.S_oeis_a242819.c0 : ℂ) = (Complex.exp ρ0 / Ev + 1) / (3 * ρ0) := by
    rw [hEx]
    have : OMA.S_oeis_a242819.c0 = (Real.exp (Real.pi / Real.sqrt 3) + 1) / (3 * ρ0) := by
      unfold OMA.S_oeis_a242819.c0 ρ0
      have h3 : Real.sqrt 3 ≠ 0 := by positivity
      have hpi := Real.pi_pos.ne'
      field_simp
      ring
    rw [this]; push_cast; rfl
  have hcon : (-(1 / (ρ0 : ℂ))) ^ (k + 1) * (gv * n0 * (-(gv * d1)) ^ k) / (k.factorial : ℂ) = (OMA.S_oeis_a242819.c k : ℂ) := by
    have e1 : -(1 / (ρ0 : ℂ)) * (gv * n0) = OMA.S_oeis_a242819.c0 := by
      rw [hc0, h1, hn0]
      change -(1 / (ρ0 : ℂ)) * (-Ev⁻¹ * ((Complex.exp ρ0 + Ev) / 3)) = _
      field_simp
    have e2 : -(1 / (ρ0 : ℂ)) * -(gv * d1) = (OMA.S_oeis_a242819.c0 - 1) / 3 := by
      rw [hc0, h1, hd1]
      change -(1 / (ρ0 : ℂ)) * -(-Ev⁻¹ * (-(-(ρ0 : ℂ) * Ev + (Complex.exp ρ0 + Ev) / 3) / 3)) = _
      field_simp; ring
    have e3 : (-(1 / (ρ0 : ℂ))) ^ (k + 1) * (gv * n0 * (-(gv * d1)) ^ k) = (-(1 / (ρ0 : ℂ)) * (gv * n0)) * (-(1 / (ρ0 : ℂ)) * -(gv * d1)) ^ k := by rw [mul_pow, pow_succ]; ring
    rw [e3, e1, e2]
    unfold OMA.S_oeis_a242819.c
    push_cast
    rw [div_pow]; field_simp
  rw [hcon] at hp
  have hre := (Complex.continuous_re.tendsto _).comp hp
  rw [Complex.ofReal_re] at hre
  refine hre.congr fun n => ?_
  simp only [Function.comp]
  unfold Gser
  rw [PowerSeries.coeff_mk, Tp_coeff]
  have : ((((OMA.S_oeis_a242819.T n k : ℕ) : ℝ) : ℂ) / (n.factorial : ℂ) * (ρ0 : ℂ) ^ n / (n:ℂ) ^ k) = (((OMA.S_oeis_a242819.T n k : ℝ) / n.factorial * ρ0 ^ n / (n:ℝ) ^ k : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.ofReal_re]

lemma c0_gt : 1 < OMA.S_oeis_a242819.c0 := by
  unfold OMA.S_oeis_a242819.c0
  have hpi := Real.pi_pos
  have h3 : 0 < Real.sqrt 3 := by positivity
  have h3' : 1.73 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [lt_div_iff₀ (by positivity), one_mul]
  have h1 := Real.add_one_le_exp (Real.pi / Real.sqrt 3)
  have h2 : (1 + (Real.pi / Real.sqrt 3 + 1)) * Real.sqrt 3 ≤ (1 + Real.exp (Real.pi / Real.sqrt 3)) * Real.sqrt 3 := mul_le_mul_of_nonneg_right (by linarith) h3.le
  have h4 : (1 + (Real.pi / Real.sqrt 3 + 1)) * Real.sqrt 3 = 2 * Real.sqrt 3 + Real.pi := by field_simp; ring
  have := Real.pi_lt_d2
  linarith

theorem main' (hK : KEY) : type_of% @OMA.S_oeis_a242819.main := by
  intro k
  have hc0 := c0_gt
  have hc : 0 < OMA.S_oeis_a242819.c k := by
    unfold OMA.S_oeis_a242819.c
    have : 0 < OMA.S_oeis_a242819.c0 - 1 := by linarith
    positivity
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have h := (final hK k).div_const (OMA.S_oeis_a242819.c k)
  rw [div_self hc.ne'] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hρ := ρ0_pos
  have e : 3 * Real.sqrt 3 / (2 * Real.pi) = ρ0⁻¹ := by unfold ρ0; rw [inv_div]
  simp only [Pi.div_apply]
  rw [e, inv_pow]
  field_simp

end UDA

theorem OMA.solution : type_of% @OMA.S_oeis_a242819.main := by
  refine UDA.main' fun u n => ?_
  have h := UDD.key u n
  simpa only [UDD.dd, UDD.TT] using h
