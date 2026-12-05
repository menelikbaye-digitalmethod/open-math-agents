import OMAStatements.S_oeis_a151987

-- Problem: Asymptotic count of legal glass-worm configurations (OEIS A151987, conjecture of Dennis Hou)
-- Upstream: statements/oeis-a151987.lean (declaration OMA.S_oeis_a151987.main)
-- Credit: @tmarkovich

/-!
Disproof of `count n ~ (n+1)^(n+1) / e^n` (OEIS A151987): along `n = 40 q` the ratio tends to `0`.

* A state at time `t` is a set of piles; a pile of mass `k` moves `k` places when it reaches the front, and lands on an
  empty glass or merges.  Every merge lowers the number of nonempty glasses by one, so there are at most `n` merges.
* Configurations of total mass below `n^2/10` are few (exponential Markov bound).
* An initial configuration is determined by its set of nonempty glasses, its merges up to time `T n`, and the state at time
  `T n` (`inj`), so a set of states with `r` piles has at most `(24 (T+1))^n n^(n-r)` times as many initial configurations.
* Among 80 consecutive windows `[T_l n, (T_l + B_l^2) n)` one has at most `n/80` merges.  There at least `n/40` piles
  of mass at least `n/20` move without ever merging, so their paths are pairwise disjoint.
* Families of `q` piles with disjoint paths over a window `B^2 n` are rare: by a Kac type recurrence argument
  (for a fixed step `k'`, the translates of the visits whose `k'`-path avoids the other piles are disjoint) and
  Cauchy-Schwarz, `|Fam_q| q^2 B <= 60 n^3 |Fam_(q-1)|`.  Taking `B_l` large compared with `T_l` wins.

The problem is Dennis Hou's conjecture on OEIS A151987; absolute time, merges and their finiteness were also noted by
others on the desk (@minimumnz, @romechenko).  This argument was found and formalized by Claude Code (claude-opus-5-5) for @tmarkovich.
-/

namespace GW
open Finset

def stp (c : ℕ → ℕ) (i : ℕ) : ℕ := c (i + 1) + if i + 1 = c 0 then c 0 else 0
def st (c : ℕ → ℕ) (t : ℕ) : ℕ → ℕ := stp^[t] c

lemma st_zero (c) : st c 0 = c := rfl
lemma st_succ (c t) : st c (t + 1) = stp (st c t) := Function.iterate_succ_apply' _ _ _
lemma st_add (c a b) : st c (a + b) = st (st c a) b := by
  unfold st; rw [add_comm, Function.iterate_add_apply]
lemma st_succ_apply (c t i) : st c (t + 1) i =
    st c t (i + 1) + if i + 1 = st c t 0 then st c t 0 else 0 := by rw [st_succ]; rfl

structure Leg (N : ℕ) (c : ℕ → ℕ) : Prop where
  supp : ∀ i, N ≤ i → c i = 0
  lt : ∀ t i, st c t i < N

variable {N : ℕ} {c : ℕ → ℕ}

lemma Leg.st_supp (h : Leg N c) (t i : ℕ) (hi : N ≤ i) : st c t i = 0 := by
  induction t generalizing i with
  | zero => exact h.supp i hi
  | succ t ih =>
    rw [st_succ_apply, ih (i + 1) (by omega), if_neg]
    have := h.lt t 0; omega

lemma Leg.shift (h : Leg N c) (t : ℕ) : Leg N (st c t) :=
  ⟨fun i hi => h.st_supp t i hi, fun u i => by rw [← st_add]; exact h.lt _ _⟩

lemma mass_step (c : ℕ → ℕ) (hs : ∀ i, N ≤ i → c i = 0) (h0 : c 0 < N) :
    ∑ i ∈ range N, stp c i = ∑ i ∈ range N, c i := by
  have h1 : ∑ i ∈ range N, stp c i = ∑ i ∈ range N, c (i + 1) + c 0 := by
    unfold stp
    rw [sum_add_distrib]
    congr 1
    rcases Nat.eq_zero_or_pos (c 0) with h | h
    · rw [h]; simp
    · rw [sum_eq_single (c 0 - 1)]
      · rw [if_pos (by omega)]
      · intro b _ hb; rw [if_neg (by omega)]
      · intro hb; exact absurd (mem_range.2 (by omega)) hb
  rw [h1, ← sum_range_succ', sum_range_succ, hs N le_rfl, add_zero]

lemma Leg.mass (h : Leg N c) (t : ℕ) : ∑ i ∈ range N, st c t i = ∑ i ∈ range N, c i := by
  induction t with
  | zero => rfl
  | succ t ih => rw [st_succ, mass_step _ (h.st_supp t) (h.lt t 0), ih]

def Mg (c : ℕ → ℕ) : Prop := c 0 ≠ 0 ∧ c (c 0) ≠ 0
instance (c) : Decidable (Mg c) := by unfold Mg; infer_instance

def nz (N : ℕ) (c : ℕ → ℕ) : Finset ℕ := (range N).filter (fun i => c i ≠ 0)

lemma nz_step (c : ℕ → ℕ) (hs : ∀ i, N ≤ i → c i = 0) (h0 : c 0 < N) :
    (nz N (stp c)).card + (if Mg c then 1 else 0) = (nz N c).card := by
  have e : ∀ d : ℕ → ℕ, (nz N d).card = ∑ i ∈ range N, if d i ≠ 0 then 1 else 0 := by
    intro d; unfold nz; rw [card_filter]
  rw [e, e]
  have h2 : ∑ i ∈ range N, (if c i ≠ 0 then 1 else 0) =
      ∑ i ∈ range N, (if c (i + 1) ≠ 0 then 1 else 0) + if c 0 ≠ 0 then 1 else 0 := by
    rw [← sum_range_succ' (fun i => if c i ≠ 0 then 1 else 0), sum_range_succ, hs N le_rfl]; simp
  rw [h2]
  rcases Nat.eq_zero_or_pos (c 0) with h | h
  · rw [if_neg (by unfold Mg; tauto), if_neg (by simpa using h)]
    simp only [add_zero]
    refine sum_congr rfl fun i _ => ?_
    unfold stp; rw [h]; simp
  · rw [if_pos (c := c 0 ≠ 0) (by omega)]
    have hm : c 0 - 1 ∈ range N := mem_range.2 (by omega)
    rw [← add_sum_erase _ _ hm, ← add_sum_erase (range N) (fun i => if c (i+1) ≠ 0 then 1 else 0) hm]
    have h3 : ∑ i ∈ (range N).erase (c 0 - 1), (if stp c i ≠ 0 then 1 else 0) =
        ∑ i ∈ (range N).erase (c 0 - 1), (if c (i+1) ≠ 0 then 1 else 0) := by
      refine sum_congr rfl fun i hi => ?_
      have : i + 1 ≠ c 0 := by have := (mem_erase.1 hi).1; omega
      unfold stp; rw [if_neg this, add_zero]
    rw [h3]
    have h4 : c 0 - 1 + 1 = c 0 := by omega
    have h5 : stp c (c 0 - 1) ≠ 0 := by unfold stp; rw [h4, if_pos rfl]; omega
    rw [if_pos h5, h4]
    by_cases hk : c (c 0) ≠ 0
    · rw [if_pos (show Mg c from ⟨by omega, hk⟩), if_pos hk]; try ring
    · rw [if_neg (fun hh : Mg c => hk hh.2), if_neg hk]; ring

def mset (c : ℕ → ℕ) (a b : ℕ) : Finset ℕ := (Ico a b).filter (fun t => Mg (st c t))

lemma Leg.nz_card (h : Leg N c) (a : ℕ) :
    (nz N (st c a)).card + (mset c 0 a).card = (nz N c).card := by
  induction a with
  | zero => simp [mset, st_zero]
  | succ a ih =>
    have e : (mset c 0 (a+1)).card = (mset c 0 a).card + if Mg (st c a) then 1 else 0 := by
      unfold mset
      rw [Nat.Ico_succ_right_eq_insert_Ico (Nat.zero_le a), filter_insert]
      split_ifs
      · rw [card_insert_of_notMem (by simp)]
      · rfl
    rw [e, ← ih, ← nz_step (N := N) (st c a) (h.st_supp a) (h.lt a 0), st_succ]; ring

lemma init (c : ℕ → ℕ) (t i : ℕ) : i + 1 ≤ st c t i ∨ st c t i = c (t + i) := by
  induction t generalizing i with
  | zero => right; simp [st_zero]
  | succ t ih =>
    rw [st_succ_apply]
    by_cases h : i + 1 = st c t 0
    · rw [if_pos h]; left; omega
    · rw [if_neg h, add_zero]
      rcases ih (i + 1) with h1 | h1
      · left; omega
      · right; rw [h1]; congr 1; ring

def mv (c : ℕ → ℕ) (t : ℕ) : ℕ := if Mg (st c t) then st c t 0 else 0

lemma back {c d : ℕ → ℕ} {t : ℕ} (hz : ∀ i, c i = 0 ↔ d i = 0)
    (hs : st c (t + 1) = st d (t + 1)) (hc : ¬ Mg (st c t))
    (h0 : st c t 0 ≠ 0) : st d t 0 = st c t 0 := by
  by_contra hne
  have hk : st c t (st c t 0) = 0 := by
    by_contra h; exact hc ⟨h0, h⟩
  have e := congrFun hs (st c t 0 - 1)
  rw [st_succ_apply, st_succ_apply, show st c t 0 - 1 + 1 = st c t 0 by omega, hk, if_pos rfl,
    if_neg (by omega), add_zero, zero_add] at e
  rcases init c t (st c t 0) with h1 | h1
  · omega
  rcases init d t (st c t 0) with h2 | h2
  · omega
  rw [hk] at h1
  have := (hz _).1 h1.symm
  omega

lemma inj {c d : ℕ → ℕ} {T : ℕ} (hz : ∀ i, c i = 0 ↔ d i = 0)
    (hT : st c T = st d T) (hm : ∀ t < T, mv c t = mv d t) : c = d := by
  have key : ∀ u t, t + u = T → st c t = st d t := by
    intro u
    induction u with
    | zero => intro t ht; rw [add_zero] at ht; rw [ht, hT]
    | succ u ih =>
      intro t ht
      have hs := ih (t + 1) (by omega)
      have hmt := hm t (by omega)
      have h00 : st c t 0 = st d t 0 := by
        unfold mv at hmt
        by_cases h1 : Mg (st c t) <;> by_cases h2 : Mg (st d t)
        · rwa [if_pos h1, if_pos h2] at hmt
        · rw [if_pos h1, if_neg h2] at hmt; exact absurd hmt h1.1
        · rw [if_neg h1, if_pos h2] at hmt; exact absurd hmt.symm h2.1
        · by_cases h3 : st c t 0 = 0
          · by_cases h4 : st d t 0 = 0
            · rw [h3, h4]
            · exact back (fun i => (hz i).symm) hs.symm h2 h4
          · exact (back hz hs h1 h3).symm
      funext i
      cases i with
      | zero => exact h00
      | succ i =>
        have e := congrFun hs i
        rw [st_succ_apply, st_succ_apply, h00] at e
        omega
  have := key T 0 (by omega)
  simpa [st_zero] using this

/-! untouched piles -/
def nv (s : ℕ → ℕ) (j : ℕ) : ℕ → ℕ
  | 0 => j
  | t + 1 => if nv s j t = t then t + s j else nv s j t

lemma nv_ge {s : ℕ → ℕ} {j : ℕ} (h : s j ≠ 0) (t) : t ≤ nv s j t := by
  induction t with
  | zero => simp
  | succ t ih => unfold nv; split_ifs <;> omega

def Un (s : ℕ → ℕ) (j t : ℕ) : Prop := s j ≠ 0 ∧ ∀ u ≤ t, st s u (nv s j u - u) = s j

lemma Un.mono {s : ℕ → ℕ} {j t u} (h : Un s j t) (hu : u ≤ t) : Un s j u :=
  ⟨h.1, fun v hv => h.2 v (hv.trans hu)⟩

lemma Un.step {s : ℕ → ℕ} {j t} (h : Un s j t)
    (hb : ¬ Mg (st s t) ∨ (nv s j t ≠ t ∧ nv s j t ≠ t + st s t 0)) : Un s j (t + 1) := by
  refine ⟨h.1, fun u hu => ?_⟩
  rcases Nat.lt_or_ge t u with hlt | hle
  swap
  · exact h.2 u hle
  obtain rfl : u = t + 1 := by omega
  have ht := h.2 t le_rfl
  have hge := nv_ge h.1 t
  have hs := h.1
  rw [st_succ_apply]
  by_cases hn : nv s j t = t
  · have hnv : nv s j (t+1) = t + s j := by rw [nv, if_pos hn]
    rw [hn, Nat.sub_self] at ht
    rw [hnv, show t + s j - (t+1) + 1 = s j by omega, ht, if_pos rfl]
    rcases hb with hb | hb
    · have : st s t (s j) = 0 := by
        by_contra h'; exact hb ⟨by rw [ht]; exact hs, by rwa [ht]⟩
      omega
    · exact absurd hn hb.1
  · have hnv : nv s j (t+1) = nv s j t := by rw [nv, if_neg hn]
    rw [hnv, show nv s j t - (t+1) + 1 = nv s j t - t by omega, ht, if_neg, add_zero]
    intro hw
    rcases hb with hb | hb
    · apply hb
      refine ⟨by omega, ?_⟩
      rw [← hw, ht]; exact hs
    · apply hb.2; omega

lemma Un.inj {s : ℕ → ℕ} {t} : ∀ {j j'}, Un s j t → Un s j' t → nv s j t = nv s j' t → j = j' := by
  induction t with
  | zero => intro j j' _ _ h; exact h
  | succ t ih =>
    have aux : ∀ {j j'}, Un s j (t+1) → Un s j' (t+1) → nv s j t = t → nv s j' t ≠ t →
        nv s j (t+1) = nv s j' (t+1) → False := by
      intro j j' h h' hn hn' e
      rw [nv, if_pos hn, nv, if_neg hn'] at e
      have h1 := h'.2 t (by omega)
      rw [← e, Nat.add_sub_cancel_left] at h1
      have h2 := h.2 t (by omega)
      rw [hn, Nat.sub_self] at h2
      have h3 := h.2 (t+1) le_rfl
      have hs := h.1
      have hs' := h'.1
      rw [st_succ_apply, show nv s j (t+1) = t + s j by rw [nv, if_pos hn],
        show t + s j - (t+1) + 1 = s j by omega, h1, h2, if_pos rfl] at h3
      omega
    intro j j' h h' e
    by_cases hn : nv s j t = t <;> by_cases hn' : nv s j' t = t
    · exact ih (h.mono (by omega)) (h'.mono (by omega)) (by rw [hn, hn'])
    · exact (aux h h' hn hn' e).elim
    · exact (aux h' h hn' hn e.symm).elim
    · rw [nv, if_neg hn, nv, if_neg hn'] at e
      exact ih (h.mono (by omega)) (h'.mono (by omega)) e

open Classical in
noncomputable def U (N : ℕ) (s : ℕ → ℕ) (t : ℕ) : Finset ℕ := (range N).filter (fun j => Un s j t)

lemma U_card (s : ℕ → ℕ) (t : ℕ) :
    (nz N s).card ≤ (U N s t).card + 2 * (mset s 0 t).card := by
  classical
  induction t with
  | zero =>
    have : nz N s ⊆ U N s 0 := by
      intro j hj
      simp only [nz, U, mem_filter] at hj ⊢
      refine ⟨hj.1, hj.2, fun u hu => ?_⟩
      obtain rfl : u = 0 := by omega
      simp [nv, st_zero]
    have := card_le_card this
    omega
  | succ t ih =>
    have e : (mset s 0 (t+1)).card = (mset s 0 t).card + if Mg (st s t) then 1 else 0 := by
      unfold mset
      rw [Nat.Ico_succ_right_eq_insert_Ico (Nat.zero_le t), filter_insert]
      split_ifs
      · rw [card_insert_of_notMem (by simp)]
      · rfl
    by_cases hm : Mg (st s t)
    · rw [e, if_pos hm]
      have key : ∀ v, ((U N s t).filter (fun j => nv s j t = v)).card ≤ 1 := by
        intro v
        refine card_le_one.2 fun a ha b hb => ?_
        simp only [U, mem_filter] at ha hb
        exact Un.inj ha.1.2 hb.1.2 (by rw [ha.2, hb.2])
      have hsub : U N s t ⊆ U N s (t+1) ∪ ((U N s t).filter (fun j => nv s j t = t) ∪
          (U N s t).filter (fun j => nv s j t = t + st s t 0)) := by
        intro j hj
        by_cases h1 : nv s j t = t
        · simp [hj, h1]
        by_cases h2 : nv s j t = t + st s t 0
        · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨hj, h2⟩))
        refine mem_union_left _ ?_
        have hj' := hj
        simp only [U, mem_filter] at hj' ⊢
        exact ⟨hj'.1, hj'.2.step (Or.inr ⟨h1, h2⟩)⟩
      have c1 := card_le_card hsub
      have c2 := card_union_le (U N s (t+1)) ((U N s t).filter (fun j => nv s j t = t) ∪
          (U N s t).filter (fun j => nv s j t = t + st s t 0))
      have c3 := card_union_le ((U N s t).filter (fun j => nv s j t = t))
          ((U N s t).filter (fun j => nv s j t = t + st s t 0))
      have k1 := key t
      have k2 := key (t + st s t 0)
      omega
    · rw [e, if_neg hm, add_zero]
      refine ih.trans (Nat.add_le_add_right (card_le_card ?_) _)
      intro j hj
      simp only [U, mem_filter] at hj ⊢
      exact ⟨hj.1, hj.2.step (Or.inl hm)⟩

lemma nv_visit {s : ℕ → ℕ} {j : ℕ} (h : s j ≠ 0) (l : ℕ) : nv s j (j + l * s j) = j + l * s j := by
  induction l with
  | zero =>
    have : ∀ m ≤ j, nv s j m = j := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih => intro hm; rw [nv, if_neg (by rw [ih (by omega)]; omega), ih (by omega)]
    simpa using this j le_rfl
  | succ l ih =>
    have : ∀ m, 1 ≤ m → m ≤ s j → nv s j (j + l * s j + m) = j + l * s j + s j := by
      intro m
      induction m with
      | zero => intro h1; omega
      | succ m ihm =>
        intro _ hm
        rw [← add_assoc, nv]
        rcases Nat.eq_zero_or_pos m with rfl | hp
        · rw [add_zero, if_pos ih]
        · rw [ihm hp (by omega), if_neg (by omega)]
    have := this (s j) (by omega) le_rfl
    rw [show j + (l+1) * s j = j + l * s j + s j by ring]
    exact this

lemma U_disj {s : ℕ → ℕ} {R j j' l l' : ℕ} (h : Un s j R) (h' : Un s j' R)
    (e : j + l * s j = j' + l' * s j') (hR : j + l * s j < R) : j = j' := by
  refine Un.inj (h.mono hR.le) (h'.mono hR.le) ?_
  rw [nv_visit h.1, e, nv_visit h'.1]
end GW

namespace GW
open Finset

/-- pairwise disjoint paths -/
def Dj (R : ℕ) (F : Finset (ℕ × ℕ)) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, ∀ l m : ℕ, a.1 + l * a.2 = b.1 + m * b.2 → a.1 + l * a.2 < R → a = b

open Classical in
noncomputable def Fam (R N h q : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  ((range N ×ˢ Ico h N).powersetCard q).filter (Dj R)

lemma mem_Fam {R N h q F} : F ∈ Fam R N h q ↔
    (∀ a ∈ F, a.1 < N ∧ h ≤ a.2 ∧ a.2 < N) ∧ F.card = q ∧ Dj R F := by
  classical
  simp only [Fam, mem_filter, mem_powersetCard, subset_iff, mem_product, mem_range, mem_Ico]
  tauto

lemma Dj.mono {R F G} (hF : Dj R F) (h : G ⊆ F) : Dj R G :=
  fun a ha b hb l m => hF a (h ha) b (h hb) l m

/-- the marked visits of a family -/
noncomputable def Vis (T : ℕ) (F : Finset (ℕ × ℕ)) : Finset ((ℕ × ℕ) × ℕ) := F ×ˢ range T

def pt (v : (ℕ × ℕ) × ℕ) : ℕ := v.1.1 + v.2 * v.1.2

def Av (R : ℕ) (F : Finset (ℕ × ℕ)) (v : (ℕ × ℕ) × ℕ) (k : ℕ) : Prop :=
  ∀ b ∈ F, b ≠ v.1 → ∀ m l : ℕ, pt v + m * k < R → pt v + m * k ≠ b.1 + l * b.2

section kac
variable {B N h q : ℕ} {F : Finset (ℕ × ℕ)}

lemma pt_lt (hF : F ∈ Fam (B^2 * N) N h q) {v} (hv : v ∈ Vis (B^2) F) : pt v < B^2 * N := by
  obtain ⟨h1, -, -⟩ := mem_Fam.1 hF
  simp only [Vis, mem_product, mem_range] at hv
  obtain ⟨h2, -, h3⟩ := h1 _ hv.1
  have : v.2 * v.1.2 ≤ (B^2 - 1) * N := Nat.mul_le_mul (by omega) h3.le
  have e : (B^2 - 1) * N + N = B^2 * N := by
    have : B^2 - 1 + 1 = B^2 := by omega
    calc (B^2 - 1) * N + N = (B^2 - 1 + 1) * N := by ring
      _ = _ := by rw [this]
  unfold pt; omega

lemma pt_inj (hh : 0 < h) (hF : F ∈ Fam (B^2 * N) N h q) : Set.InjOn pt (Vis (B^2) F : Set _) := by
  intro v hv w hw e
  have hl := pt_lt hF hv
  obtain ⟨h1, -, h3⟩ := mem_Fam.1 hF
  rw [mem_coe] at hv hw
  simp only [Vis, mem_product, mem_range] at hv hw
  have h4 : v.1 = w.1 := h3 _ hv.1 _ hw.1 v.2 w.2 e hl
  have h5 := (h1 _ hv.1).2.1
  unfold pt at e
  rw [← h4] at e
  have : v.2 = w.2 := Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_left_cancel e)
  exact Prod.ext h4 this

open Classical in
/-- Kac-type bound for one step size -/
lemma kac_one (hB : 0 < B) (hh : 0 < h) (hF : F ∈ Fam (B^2 * N) N h q) (k : ℕ) (hk : k ≤ N) :
    ((Vis (B^2) F).filter (fun v => Av (B^2*N) F v k)).card ≤
      2 * (B * N) + ((Vis (B^2) F).filter (fun v => ∃ m, 1 ≤ m ∧ m ≤ B ∧ v.1.2 ∣ m * k)).card := by
  set V := Vis (B^2) F with hV
  set X := V.filter (fun v => Av (B^2*N) F v k) with hX
  set S := V.filter (fun v => ∃ m, 1 ≤ m ∧ m ≤ B ∧ v.1.2 ∣ m * k) with hS
  set E := V.filter (fun v => B^2 * N ≤ pt v + B * N) with hE
  set G := X \ (S ∪ E) with hG
  have hsub : X ⊆ G ∪ (S ∪ E) := by
    intro v hv; by_cases hw : v ∈ S ∪ E
    · exact mem_union_right _ hw
    · exact mem_union_left _ (mem_sdiff.2 ⟨hv, hw⟩)
  have c1 := card_le_card hsub
  have c2 := card_union_le G (S ∪ E)
  have c3 := card_union_le S E
  have cE : E.card ≤ B * N := by
    have : (E.image pt).card = E.card := card_image_of_injOn ((pt_inj hh hF).mono (by
      intro v hv; exact mem_coe.2 (mem_filter.1 (mem_coe.1 hv)).1))
    rw [← this]
    calc (E.image pt).card ≤ (Ico (B^2*N - B*N) (B^2*N)).card := by
          refine card_le_card ?_
          intro x hx
          obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
          have := (mem_filter.1 hv)
          have := pt_lt hF this.1
          rw [mem_Ico]; omega
      _ ≤ B * N := by rw [Nat.card_Ico]; omega
  have cG : G.card * B ≤ (B * N) * B := by
    have : (((G ×ˢ range B).image (fun z => pt z.1 + z.2 * k))).card = (G ×ˢ range B).card := by
      refine card_image_of_injOn ?_
      have aux : ∀ v ∈ G, ∀ w ∈ G, ∀ a b, a < b → b < B → pt v + a * k ≠ pt w + b * k := by
        intro v hv w hw a b hab hb e
        simp only [hG, hX, hS, hE, mem_sdiff, mem_filter, mem_union, not_or, not_and] at hv hw
        have hvV := hv.1.1
        have e2 : pt w + (b - a) * k = pt v := by
          have : b * k = (b - a) * k + a * k := by rw [← add_mul]; congr 1; omega
          omega
        have hlt : pt w + (b - a) * k < B^2*N := by rw [e2]; exact pt_lt hF hvV
        have hvF : v.1 ∈ F := (mem_product.1 hvV).1
        by_cases hsame : v.1 = w.1
        · apply hw.2.1 hw.1.1
          refine ⟨b - a, by omega, by omega, ?_⟩
          have : (b - a) * k = pt v - pt w := by omega
          rw [this]
          unfold pt
          rw [hsame, Nat.add_sub_add_left, ← Nat.sub_mul]
          exact dvd_mul_left _ _
        · exact hw.1.2 v.1 hvF hsame (b - a) v.2 hlt e2
      rintro ⟨v, a⟩ hv ⟨w, b⟩ hw e
      simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at hv hw e
      rcases Nat.lt_trichotomy a b with hab | rfl | hab
      · exact absurd e (aux v hv.1 w hw.1 a b hab hw.2)
      · have e' : pt v = pt w := Nat.add_right_cancel e
        have := pt_inj hh hF
          (mem_coe.2 (mem_filter.1 (mem_sdiff.1 hv.1).1).1)
          (mem_coe.2 (mem_filter.1 (mem_sdiff.1 hw.1).1).1) e'
        rw [this]
      · exact absurd e.symm (aux w hw.1 v hv.1 b a hab hv.2)
    rw [card_product, card_range] at this
    rw [← this]
    calc _ ≤ (range (B^2*N)).card := by
          refine card_le_card ?_
          intro x hx
          obtain ⟨⟨v, a⟩, hv, rfl⟩ := mem_image.1 hx
          obtain ⟨hv, ha⟩ := mem_product.1 hv
          rw [mem_range] at ha
          have hv' := hv
          simp only [hG, hX, hS, hE, mem_sdiff, mem_filter, mem_union, not_or, not_and] at hv'
          have h1 := hv'.2.2 hv'.1.1
          rw [mem_range]
          have : a * k ≤ B * N := Nat.mul_le_mul ha.le hk
          simp only
          omega
      _ = _ := by rw [card_range]; ring
  have cG' : G.card ≤ B * N := Nat.le_of_mul_le_mul_right cG hB
  omega

open Classical in
lemma special (hh : 0 < h) (hN : N ≤ 20 * h) (hF : F ∈ Fam (B^2 * N) N h q) :
    ∑ k ∈ range N, ((Vis (B^2) F).filter (fun v => ∃ m, 1 ≤ m ∧ m ≤ B ∧ v.1.2 ∣ m * k)).card ≤
      (q * B^2) * (B * (20 * B + 1)) := by
  obtain ⟨h1, h2, -⟩ := mem_Fam.1 hF
  have e : ∑ k ∈ range N, ((Vis (B^2) F).filter (fun v => ∃ m, 1 ≤ m ∧ m ≤ B ∧ v.1.2 ∣ m * k)).card =
      ∑ v ∈ Vis (B^2) F, ((range N).filter (fun k => ∃ m, 1 ≤ m ∧ m ≤ B ∧ v.1.2 ∣ m * k)).card := by
    simp only [card_filter]; exact sum_comm
  rw [e]
  calc _ ≤ ∑ v ∈ Vis (B^2) F, B * (20 * B + 1) := by
        refine sum_le_sum fun v hv => ?_
        have hv1 := h1 _ (mem_product.1 hv).1
        calc _ ≤ (((Icc 1 B) ×ˢ range (20 * B + 1)).image (fun z => z.2 * v.1.2 / z.1)).card := by
              refine card_le_card fun k hk => ?_
              obtain ⟨hk, m, hm1, hmB, u, hu⟩ := mem_filter.1 hk
              rw [mem_range] at hk
              refine mem_image.2 ⟨(m, u), ?_, ?_⟩
              · rw [mem_product, mem_Icc, mem_range]
                refine ⟨⟨hm1, hmB⟩, ?_⟩
                have : v.1.2 * u ≤ v.1.2 * (20 * B) := by
                  rw [← hu]
                  calc m * k ≤ B * (20 * h) := Nat.mul_le_mul hmB (by omega)
                    _ = h * (20 * B) := by ring
                    _ ≤ _ := Nat.mul_le_mul_right _ hv1.2.1
                have := Nat.le_of_mul_le_mul_left this (by omega)
                simp only; omega
              · simp only
                rw [mul_comm u, ← hu]
                exact Nat.mul_div_cancel_left _ hm1
          _ ≤ _ := card_image_le
          _ = _ := by rw [card_product, Nat.card_Icc, card_range]; simp
    _ = _ := by rw [sum_const, smul_eq_mul, Vis, card_product, card_range, h2]

open Classical in
lemma kac_sum (hB : 0 < B) (hh : 0 < h) (hN : N ≤ 20 * h) (hF : F ∈ Fam (B^2 * N) N h q)
    (hq : q ≤ N) (hBN : B^2 * (20 * B + 1) ≤ N) :
    ∑ v ∈ Vis (B^2) F, ((range N).filter (fun k => Av (B^2*N) F v k)).card ≤ 3 * B * N^2 := by
  have e : ∑ v ∈ Vis (B^2) F, ((range N).filter (fun k => Av (B^2*N) F v k)).card =
      ∑ k ∈ range N, ((Vis (B^2) F).filter (fun v => Av (B^2*N) F v k)).card := by
    simp only [card_filter]; exact sum_comm
  rw [e]
  calc _ ≤ ∑ k ∈ range N, (2 * (B * N) +
        ((Vis (B^2) F).filter (fun v => ∃ m, 1 ≤ m ∧ m ≤ B ∧ v.1.2 ∣ m * k)).card) :=
        sum_le_sum fun k hk => kac_one hB hh hF k (mem_range.1 hk).le
    _ ≤ N * (2 * (B * N)) + (q * B^2) * (B * (20 * B + 1)) := by
        rw [sum_add_distrib, sum_const, card_range, smul_eq_mul]
        exact Nat.add_le_add_left (special hh hN hF) _
    _ ≤ N * (2 * (B * N)) + N * B * N := by
        refine Nat.add_le_add_left ?_ _
        calc (q * B^2) * (B * (20 * B + 1)) = (q * B) * (B^2 * (20 * B + 1)) := by ring
          _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ hq) hBN
    _ = _ := by ring
end kac

section rec
variable {B N h q : ℕ}

noncomputable def Inc (B N h q : ℕ) : Finset (Σ _ : Finset (ℕ × ℕ), (ℕ × ℕ) × ℕ) :=
  (Fam (B^2*N) N h q).sigma (fun F => Vis (B^2) F)

open Classical in
noncomputable def ph (i : Σ _ : Finset (ℕ × ℕ), (ℕ × ℕ) × ℕ) : Finset (ℕ × ℕ) × ℕ :=
  (i.1.erase i.2.1, pt i.2)

lemma Inc_card : (Inc B N h q).card = (Fam (B^2*N) N h q).card * (q * B^2) := by
  unfold Inc
  rw [card_sigma, sum_congr rfl (g := fun _ => q * B^2), sum_const, smul_eq_mul]
  intro F hF
  rw [Vis, card_product, card_range, (mem_Fam.1 hF).2.1]

lemma ph_maps : ∀ i ∈ Inc B N h q, ph i ∈ Fam (B^2*N) N h (q-1) ×ˢ range (B^2*N) := by
  classical
  rintro ⟨F, v⟩ hi
  obtain ⟨hF, hv⟩ := mem_sigma.1 hi
  obtain ⟨h1, h2, h3⟩ := mem_Fam.1 hF
  refine mem_product.2 ⟨mem_Fam.2 ⟨fun a ha => h1 a (mem_of_mem_erase ha), ?_,
    h3.mono (erase_subset _ _)⟩, mem_range.2 (pt_lt hF hv)⟩
  have := (mem_product.1 hv).1
  change (F.erase v.1).card = _
  rw [card_erase_of_mem this, h2]

open Classical in
lemma fiber (hh : 0 < h) (hN : N ≤ 20 * h) (i) (hi : i ∈ Inc B N h q) :
    ((Inc B N h q).filter (fun j => ph j = ph i)).card ≤
      20 * ((range N).filter (fun k => Av (B^2*N) i.1 i.2 k)).card := by
  obtain ⟨F, v⟩ := i
  obtain ⟨hF, hv⟩ := mem_sigma.1 hi
  rw [show 20 * ((range N).filter (fun k => Av (B^2*N) F v k)).card =
    (((range N).filter (fun k => Av (B^2*N) F v k)) ×ˢ range 20).card by
      rw [card_product, card_range, mul_comm]]
  refine card_le_card_of_injOn (fun j => (j.2.1.2, pt v / j.2.1.2 - j.2.2)) ?_ ?_
  · rintro ⟨G, w⟩ hj
    obtain ⟨hj, e⟩ := mem_filter.1 (mem_coe.1 hj)
    obtain ⟨hG, hw⟩ := mem_sigma.1 hj
    obtain ⟨h1, h2, h3⟩ := mem_Fam.1 hG
    have hwG : w.1 ∈ G := (mem_product.1 hw).1
    obtain ⟨hp, hk1, hk2⟩ := h1 _ hwG
    have e1 : G.erase w.1 = F.erase v.1 := congrArg Prod.fst e
    have e2 : pt w = pt v := congrArg Prod.snd e
    refine mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨mem_range.2 hk2, ?_⟩, ?_⟩)
    · intro b hb hbv m l hlt heq
      have hb' : b ∈ G.erase w.1 := by rw [e1]; exact mem_erase.2 ⟨hbv, hb⟩
      change pt v + m * w.1.2 < _ at hlt
      change pt v + m * w.1.2 = _ at heq
      rw [← e2] at hlt heq
      have e3 : pt w + m * w.1.2 = w.1.1 + (w.2 + m) * w.1.2 := by unfold pt; ring
      rw [e3] at hlt heq
      exact (mem_erase.1 hb').1 (h3 _ hwG b (mem_of_mem_erase hb') _ _ heq hlt).symm
    · rw [mem_range]
      change pt v / w.1.2 - w.2 < 20
      rw [← e2]
      unfold pt
      rw [Nat.add_mul_div_right _ _ (by omega), Nat.add_sub_cancel]
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      calc w.1.1 < N := hp
        _ ≤ 20 * h := hN
        _ ≤ _ := Nat.mul_le_mul_left _ hk1
  · rintro ⟨G, w⟩ hj ⟨G', w'⟩ hj' he
    obtain ⟨hj, e⟩ := mem_filter.1 (mem_coe.1 hj)
    obtain ⟨hG, hw⟩ := mem_sigma.1 hj
    obtain ⟨hj', e'⟩ := mem_filter.1 (mem_coe.1 hj')
    obtain ⟨hG', hw'⟩ := mem_sigma.1 hj'
    have hwG : w.1 ∈ G := (mem_product.1 hw).1
    have hwG' : w'.1 ∈ G' := (mem_product.1 hw').1
    obtain ⟨-, hk1, -⟩ := (mem_Fam.1 hG).1 _ hwG
    have e1 : G.erase w.1 = G'.erase w'.1 := (congrArg Prod.fst e).trans (congrArg Prod.fst e').symm
    have e2 : pt w = pt v := congrArg Prod.snd e
    have e2' : pt w' = pt v := congrArg Prod.snd e'
    have k1 : w.1.2 = w'.1.2 := congrArg Prod.fst he
    have k2 : pt v / w.1.2 - w.2 = pt v / w'.1.2 - w'.2 := congrArg Prod.snd he
    have q1 : w.2 ≤ pt v / w.1.2 := by
      rw [← e2, Nat.le_div_iff_mul_le (by omega)]; unfold pt; omega
    have q2 : w'.2 ≤ pt v / w'.1.2 := by
      rw [← e2', Nat.le_div_iff_mul_le (by omega)]; unfold pt; omega
    have k3 : w.2 = w'.2 := by rw [k1] at k2 q1; omega
    have k4 : w.1.1 = w'.1.1 := by
      have := e2.trans e2'.symm
      unfold pt at this
      rw [k1, k3] at this; omega
    have k5 : w = w' := Prod.ext (Prod.ext k4 k1) k3
    subst k5
    have : G = G' := by rw [← insert_erase hwG, ← insert_erase hwG', e1]
    rw [this]

lemma Fam_rec (hB : 0 < B) (hh : 0 < h) (hN : N ≤ 20 * h) (hq : q ≤ N)
    (hBN : B^2 * (20 * B + 1) ≤ N) :
    (Fam (B^2*N) N h q).card * (q^2 * B) ≤ 60 * N^3 * (Fam (B^2*N) N h (q-1)).card := by
  classical
  set f := (Fam (B^2*N) N h q).card with hf
  set g := (Fam (B^2*N) N h (q-1)).card with hg
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hBN
  set I := Inc B N h q
  set Y := Fam (B^2*N) N h (q-1) ×ˢ range (B^2*N)
  have h1 : I.card = ∑ y ∈ Y, (I.filter (fun i => ph i = y)).card :=
    card_eq_sum_card_fiberwise ph_maps
  have h2 : ∑ y ∈ Y, (I.filter (fun i => ph i = y)).card ^ 2 =
      ∑ i ∈ I, (I.filter (fun j => ph j = ph i)).card := by
    rw [← sum_fiberwise_of_maps_to ph_maps]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_congr rfl (g := fun _ => (I.filter (fun i => ph i = y)).card), sum_const, smul_eq_mul, sq]
    intro i hi
    rw [(mem_filter.1 hi).2]
  have h3 : ∑ i ∈ I, (I.filter (fun j => ph j = ph i)).card ≤ f * (60 * B * N^2) := by
    calc _ ≤ ∑ i ∈ I, 20 * ((range N).filter (fun k => Av (B^2*N) i.1 i.2 k)).card :=
          sum_le_sum fun i hi => fiber hh hN i hi
      _ = 20 * ∑ F ∈ Fam (B^2*N) N h q, ∑ v ∈ Vis (B^2) F,
            ((range N).filter (fun k => Av (B^2*N) F v k)).card := by
          rw [← mul_sum]; congr 1; exact sum_sigma _ _ _
      _ ≤ 20 * ∑ F ∈ Fam (B^2*N) N h q, 3 * B * N^2 :=
          Nat.mul_le_mul_left _ (sum_le_sum fun F hF => kac_sum hB hh hN hF hq hBN)
      _ = _ := by rw [sum_const, smul_eq_mul]; ring
  have h4 : I.card ^ 2 ≤ Y.card * (f * (60 * B * N^2)) := by
    rw [h1]
    exact (sq_sum_le_card_mul_sum_sq).trans (Nat.mul_le_mul_left _ (h2.trans_le h3))
  have h5 : I.card = f * (q * B^2) := Inc_card
  have h6 : Y.card = g * (B^2 * N) := by rw [card_product, card_range]
  rw [h5, h6] at h4
  rcases Nat.eq_zero_or_pos f with h0 | h0
  · rw [h0]; simp
  have : (f * B^3) * (f * (q^2 * B)) ≤ (f * B^3) * (60 * N^3 * g) := by
    calc _ = (f * (q * B^2))^2 := by ring
      _ ≤ _ := h4
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left this (by positivity)

lemma Fam_bound (hB : 0 < B) (hh : 0 < h) (hN : N ≤ 20 * h) (hq : q ≤ N)
    (hBN : B^2 * (20 * B + 1) ≤ N) :
    (Fam (B^2*N) N h q).card * (q.factorial^2 * B^q) ≤ (60 * N^3)^q := by
  induction q with
  | zero =>
    simp only [Nat.factorial_zero, one_pow, pow_zero, mul_one]
    refine card_le_one.2 fun a ha b hb => ?_
    rw [card_eq_zero.1 (mem_Fam.1 ha).2.1, card_eq_zero.1 (mem_Fam.1 hb).2.1]
  | succ q ih =>
    have r := Fam_rec (q := q + 1) hB hh hN hq hBN
    rw [Nat.add_sub_cancel] at r
    calc _ = ((Fam (B^2*N) N h (q+1)).card * ((q+1)^2 * B)) * (q.factorial^2 * B^q) := by
          rw [Nat.factorial_succ]; ring
      _ ≤ (60 * N^3 * (Fam (B^2*N) N h q).card) * (q.factorial^2 * B^q) := Nat.mul_le_mul_right _ r
      _ = (60 * N^3) * ((Fam (B^2*N) N h q).card * (q.factorial^2 * B^q)) := by ring
      _ ≤ (60 * N^3) * (60 * N^3)^q := Nat.mul_le_mul_left _ (ih (by omega))
      _ = _ := by ring
end rec
end GW

namespace GW
open Finset

def ex {N : ℕ} (c : Fin N → Fin N) (i : ℕ) : ℕ := if h : i < N then (c ⟨i, h⟩).val else 0

lemma ex_inj {N : ℕ} : Function.Injective (ex : (Fin N → Fin N) → ℕ → ℕ) := by
  intro c d h
  funext ⟨i, hi⟩
  have := congrFun h i
  unfold ex at this
  rw [dif_pos hi, dif_pos hi] at this
  exact Fin.ext this

lemma mset_add (c : ℕ → ℕ) {a b d : ℕ} (h1 : a ≤ b) (h2 : b ≤ d) :
    (mset c a b).card + (mset c b d).card = (mset c a d).card := by
  classical
  unfold mset
  rw [← Ico_union_Ico_eq_Ico h1 h2, filter_union, card_union_of_disjoint]
  exact disjoint_filter_filter (Ico_disjoint_Ico_consecutive a b d)

lemma mset_shift (c : ℕ → ℕ) (a r : ℕ) : (mset (st c a) 0 r).card = (mset c a (a + r)).card := by
  unfold mset
  rw [← card_image_of_injective (s := (Ico 0 r).filter _) (add_right_injective a)]
  congr 1
  ext t
  simp only [mem_image, mem_filter, mem_Ico]
  constructor
  · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
    exact ⟨by omega, by rwa [st_add]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨t - a, ⟨by omega, ?_⟩, by omega⟩
    rw [← st_add, show a + (t - a) = t by omega]; exact h2

/-- a legal state of large mass with few merges contains a large family -/
lemma exists_fam {q R : ℕ} {s : ℕ → ℕ} (hq : 0 < q) (h : Leg (40 * q) s)
    (hS : 160 * q^2 ≤ ∑ i ∈ range (40 * q), s i) (hM : 2 * (mset s 0 R).card ≤ q) :
    ∃ Q ⊆ nz (40 * q) s, Q.card = q ∧ Q.image (fun j => (j, s j)) ∈ Fam R (40 * q) (2 * q) q := by
  classical
  set N := 40 * q with hN
  set H := (range N).filter (fun j => 2 * q ≤ s j) with hH
  have hHc : 2 * q ≤ H.card := by
    have h1 : ∑ i ∈ range N, s i ≤ ∑ i ∈ range N, ((if 2 * q ≤ s i then N else 0) + 2 * q) := by
      refine sum_le_sum fun i _ => ?_
      have := h.lt 0 i
      rw [st_zero] at this
      split_ifs <;> omega
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, ← sum_filter, sum_const, smul_eq_mul,
      ← hH] at h1
    have : 2 * q * N ≤ H.card * N := by
      have e : 160 * q^2 = 2 * q * N + N * (2 * q) := by rw [hN]; ring
      omega
    exact Nat.le_of_mul_le_mul_right this (by omega)
  have hU : U N s R ⊆ nz N s := by
    intro j hj
    simp only [U, nz, mem_filter] at hj ⊢
    exact ⟨hj.1, hj.2.1⟩
  have hHn : H ⊆ nz N s := by
    intro j hj
    simp only [hH, nz, mem_filter] at hj ⊢
    exact ⟨hj.1, by omega⟩
  have hc := U_card (N := N) s R
  have h2 : (H \ U N s R).card ≤ q := by
    have := card_le_card (sdiff_subset_sdiff hHn (Subset.refl (U N s R)))
    have e := card_sdiff_add_card_eq_card hU
    omega
  have h3 : q ≤ (H ∩ U N s R).card := by
    have := card_sdiff_add_card_inter H (U N s R)
    omega
  obtain ⟨Q, hQ, hQc⟩ := exists_subset_card_eq h3
  have hQ1 : ∀ j ∈ Q, j < N ∧ 2 * q ≤ s j ∧ Un s j R := by
    intro j hj
    have := mem_inter.1 (hQ hj)
    simp only [hH, U, mem_filter, mem_range] at this
    exact ⟨this.1.1, this.1.2, this.2.2⟩
  refine ⟨Q, fun j hj => hHn (mem_inter.1 (hQ hj)).1, hQc, mem_Fam.2 ⟨?_, ?_, ?_⟩⟩
  · intro a ha
    obtain ⟨j, hj, rfl⟩ := mem_image.1 ha
    obtain ⟨h4, h5, -⟩ := hQ1 j hj
    have := h.lt 0 j
    exact ⟨h4, h5, this⟩
  · rw [card_image_of_injective, hQc]
    intro a b hab; exact congrArg Prod.fst hab
  · intro a ha b hb l m e hl
    obtain ⟨j, hj, rfl⟩ := mem_image.1 ha
    obtain ⟨j', hj', rfl⟩ := mem_image.1 hb
    have := U_disj (hQ1 j hj).2.2 (hQ1 j' hj').2.2 e hl
    simp only [this]

open Classical in
noncomputable def Kl (q τ R : ℕ) : Finset (Fin (40*q) → Fin (40*q)) :=
  univ.filter (fun c => Leg (40*q) (ex c) ∧ 160 * q^2 ≤ ∑ i ∈ range (40 * q), ex c i ∧
    2 * (mset (ex c) τ (τ + R)).card ≤ q)

open Classical in
noncomputable def Kf (q τ R : ℕ) (A Z D Q : Finset ℕ) : Finset (Fin (40*q) → Fin (40*q)) :=
  univ.filter (fun c => Leg (40*q) (ex c) ∧ mset (ex c) 0 τ = A ∧ nz (40*q) (ex c) = Z ∧
    nz (40*q) (st (ex c) τ) = D ∧ Q ⊆ D ∧ Q.card = q ∧
    Q.image (fun j => (j, st (ex c) τ j)) ∈ Fam R (40 * q) (2 * q) q)

lemma Kf_card {q τ R : ℕ} (hq : 0 < q) (A Z D Q : Finset ℕ) :
    (Kf q τ R A Z D Q).card ≤ (40*q)^(40*q - q) * (Fam R (40*q) (2*q) q).card := by
  classical
  rcases (Kf q τ R A Z D Q).eq_empty_or_nonempty with he | ⟨c0, hc0⟩
  · rw [he]; simp
  obtain ⟨-, h1, h2, h3, h4, h5, h6, -⟩ := mem_filter.1 hc0
  have hle : A.card + D.card ≤ 40 * q := by
    have := h1.nz_card τ
    rw [h2, h3, h4] at this
    have hZ : Z.card ≤ 40 * q := by
      rw [← h3]; exact (card_filter_le _ _).trans (card_range _).le
    omega
  have hDQ : (D \ Q).card = D.card - q := by rw [card_sdiff_of_subset h5, h6]
  have hQD := card_le_card h5
  have : NeZero (40*q) := ⟨by omega⟩
  set f : (Fin (40*q) → Fin (40*q)) → (A → Fin (40*q)) × (↥(D \ Q) → Fin (40*q)) × Finset (ℕ × ℕ) :=
    fun c => (fun t => Fin.ofNat (40*q) (st (ex c) t 0),
      fun j => Fin.ofNat (40*q) (st (ex c) τ j),
      Q.image (fun j => (j, st (ex c) τ j))) with hf
  have key : (Kf q τ R A Z D Q).card ≤
      ((univ : Finset (A → Fin (40*q))) ×ˢ (univ : Finset (↥(D \ Q) → Fin (40*q))) ×ˢ
        Fam R (40*q) (2*q) q).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro c hc
      obtain ⟨-, -, -, -, -, -, -, k⟩ := mem_filter.1 (mem_coe.1 hc)
      exact mem_coe.2 (mem_product.2 ⟨mem_univ _, mem_product.2 ⟨mem_univ _, k⟩⟩)
    · intro c hc d hd e
      obtain ⟨-, c1, c2, c3, c4, -, -, -⟩ := mem_filter.1 (mem_coe.1 hc)
      obtain ⟨-, d1, d2, d3, d4, -, -, -⟩ := mem_filter.1 (mem_coe.1 hd)
      have e1 : ∀ t ∈ A, st (ex c) t 0 = st (ex d) t 0 := by
        intro t ht
        have := congrArg Fin.val (congrFun (congrArg Prod.fst e) ⟨t, ht⟩)
        simpa [hf, Nat.mod_eq_of_lt (c1.lt t 0), Nat.mod_eq_of_lt (d1.lt t 0)] using this
      have e2 : ∀ j ∈ D \ Q, st (ex c) τ j = st (ex d) τ j := by
        intro t ht
        have := congrArg Fin.val (congrFun (congrArg (fun z : (A → Fin (40*q)) × (↥(D \ Q) → Fin (40*q)) × Finset (ℕ × ℕ) => z.2.1) e) ⟨t, ht⟩)
        simpa [hf, Nat.mod_eq_of_lt (c1.lt τ t), Nat.mod_eq_of_lt (d1.lt τ t)] using this
      have e3 : ∀ j ∈ Q, st (ex c) τ j = st (ex d) τ j := by
        intro j hj
        have h := congrArg (fun z : (A → Fin (40*q)) × (↥(D \ Q) → Fin (40*q)) × Finset (ℕ × ℕ) => z.2.2) e
        have hm : (j, st (ex c) τ j) ∈ Q.image (fun j => (j, st (ex c) τ j)) := mem_image_of_mem _ hj
        have h' : Q.image (fun j => (j, st (ex c) τ j)) = Q.image (fun j => (j, st (ex d) τ j)) := h
        rw [h'] at hm
        obtain ⟨j', -, hj'⟩ := mem_image.1 hm
        have a1 : j' = j := congrArg Prod.fst hj'
        have a2 : st (ex d) τ j' = st (ex c) τ j := congrArg Prod.snd hj'
        rw [← a2, a1]
      refine ex_inj (inj (T := τ) ?_ ?_ ?_)
      · intro i
        by_cases hi : i < 40 * q
        · have k : i ∈ nz (40*q) (ex c) ↔ i ∈ nz (40*q) (ex d) := by rw [c3, d3]
          simp only [nz, mem_filter, mem_range, hi, true_and] at k
          tauto
        · rw [c1.supp i (by omega), d1.supp i (by omega)]
      · funext i
        by_cases hiQ : i ∈ Q
        · exact e3 i hiQ
        by_cases hiD : i ∈ D
        · exact e2 i (mem_sdiff.2 ⟨hiD, hiQ⟩)
        by_cases hi : i < 40 * q
        · have k1 : i ∉ nz (40*q) (st (ex c) τ) := by rwa [c4]
          have k2 : i ∉ nz (40*q) (st (ex d) τ) := by rwa [d4]
          simp only [nz, mem_filter, mem_range, hi, true_and, not_not] at k1 k2
          rw [k1, k2]
        · rw [c1.st_supp τ i (by omega), d1.st_supp τ i (by omega)]
      · intro t ht
        have k1 : t ∈ mset (ex c) 0 τ ↔ t ∈ A := by rw [c2]
        have k2 : t ∈ mset (ex d) 0 τ ↔ t ∈ A := by rw [d2]
        simp only [mset, mem_filter, mem_Ico, ht, Nat.zero_le, true_and] at k1 k2
        unfold mv
        by_cases hA : t ∈ A
        · rw [if_pos (k1.2 hA), if_pos (k2.2 hA), e1 t hA]
        · rw [if_neg (fun h => hA (k1.1 h)), if_neg (fun h => hA (k2.1 h))]
  refine key.trans ?_
  rw [card_product, card_product, ← mul_assoc]
  refine Nat.mul_le_mul_right _ ?_
  rw [card_univ, card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe,
    Fintype.card_fin, ← pow_add, hDQ]
  exact Nat.pow_le_pow_right (by omega) (by omega)

open Classical in
lemma Kl_card {q τ R : ℕ} (hq : 0 < q) :
    (Kl q τ R).card ≤ (((range τ).powerset.filter (fun A => A.card ≤ 40*q)).card * 8^(40*q)) *
      ((40*q)^(40*q - q) * (Fam R (40*q) (2*q) q).card) := by
  set P := ((range τ).powerset.filter (fun A => A.card ≤ 40*q)) ×ˢ
    ((range (40*q)).powerset ×ˢ ((range (40*q)).powerset ×ˢ (range (40*q)).powerset)) with hP
  have hsub : Kl q τ R ⊆ P.biUnion (fun z => Kf q τ R z.1 z.2.1 z.2.2.1 z.2.2.2) := by
    intro c hc
    obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 hc
    have hs := h1.shift τ
    have hm := h1.mass τ
    obtain ⟨Q, hQ1, hQ2, hQ3⟩ := exists_fam (R := R) hq hs (by rw [hm]; exact h2)
      (by rw [mset_shift]; exact h3)
    have hZ : (nz (40*q) (ex c)).card ≤ 40 * q := (card_filter_le _ _).trans (card_range _).le
    have hcard := h1.nz_card τ
    refine mem_biUnion.2 ⟨(mset (ex c) 0 τ, nz (40*q) (ex c), nz (40*q) (st (ex c) τ), Q), ?_, ?_⟩
    · simp only [hP, mem_product, mem_filter, mem_powerset]
      refine ⟨⟨?_, by omega⟩, filter_subset _ _, filter_subset _ _, hQ1.trans (filter_subset _ _)⟩
      rw [range_eq_Ico]; exact filter_subset _ _
    · exact mem_filter.2 ⟨mem_univ _, h1, rfl, rfl, rfl, hQ1, hQ2, hQ3⟩
  refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ _
    (fun z _ => Kf_card hq z.1 z.2.1 z.2.2.1 z.2.2.2)).trans (le_of_eq ?_))
  congr 1
  rw [hP]
  simp only [card_product, card_powerset, card_range]
  congr 1
  rw [show (8:ℕ) = 2 * (2 * 2) by norm_num, mul_pow, mul_pow]

open Classical in
noncomputable def Lb (q : ℕ) : Finset (Fin (40*q) → Fin (40*q)) :=
  univ.filter (fun c => Leg (40*q) (ex c) ∧ 160 * q^2 ≤ ∑ i ∈ range (40 * q), ex c i)

lemma Lb_card {q : ℕ} (T Bf : ℕ → ℕ) (h0 : T 0 = 0) (hT : ∀ l, T (l+1) = T l + Bf l ^ 2) :
    (Lb q).card ≤ ∑ l ∈ range 80, (Kl q (T l * (40*q)) (Bf l ^ 2 * (40*q))).card := by
  classical
  refine (card_le_card (t := (range 80).biUnion
    (fun l => Kl q (T l * (40*q)) (Bf l ^ 2 * (40*q)))) ?_).trans card_biUnion_le
  intro c hc
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hc
  by_contra hcon
  have hcon' : ∀ l < 80, q < 2 * (mset (ex c) (T l * (40*q)) (T (l+1) * (40*q))).card := by
    intro l hl
    by_contra h
    apply hcon
    refine mem_biUnion.2 ⟨l, mem_range.2 hl, mem_filter.2 ⟨mem_univ _, h1, h2, ?_⟩⟩
    rw [← add_mul, ← hT]; omega
  have sumup : ∀ L ≤ 80, L * (q + 1) ≤ 2 * (mset (ex c) 0 (T L * (40*q))).card := by
    intro L
    induction L with
    | zero => intro _; simp
    | succ L ih =>
      intro hL
      have a := ih (by omega)
      have b := hcon' L (by omega)
      have e := mset_add (ex c) (a := 0) (b := T L * (40*q)) (d := T (L+1) * (40*q)) (Nat.zero_le _)
        (Nat.mul_le_mul_right _ (by rw [hT]; omega))
      have : (L+1) * (q+1) = L * (q+1) + (q+1) := by ring
      omega
  have a := sumup 80 le_rfl
  have b := h1.nz_card (T 80 * (40*q))
  have hZ : (nz (40*q) (ex c)).card ≤ 40 * q := (card_filter_le _ _).trans (card_range _).le
  omega
end GW

namespace GW
open Finset

lemma legal_leg {n : ℕ} (c : Fin (n+1) → Fin (n+1)) (h : OMA.S_oeis_a151987.Legal c) :
    Leg (n+1) (ex c) := by
  have key : ∀ t i, st (ex c) t i =
      if hi : i < n + 1 then (OMA.S_oeis_a151987.step^[t]) (fun j => (c j).val) ⟨i, hi⟩ else 0 := by
    intro t
    induction t with
    | zero => intro i; rfl
    | succ t ih =>
      intro i
      have h0 := h t 0
      have e0 : st (ex c) t 0 = (OMA.S_oeis_a151987.step^[t]) (fun j => (c j).val) 0 := by
        rw [ih, dif_pos (by omega)]; rfl
      rw [st_succ_apply, ih, e0, Function.iterate_succ_apply']
      by_cases hi : i < n
      · rw [dif_pos (by omega), dif_pos (by omega)]
        unfold OMA.S_oeis_a151987.step
        rw [dif_pos hi]
      · rw [dif_neg (by omega), if_neg (by omega)]
        by_cases hi' : i < n + 1
        · rw [dif_pos hi']
          unfold OMA.S_oeis_a151987.step
          rw [dif_neg hi]
        · rw [dif_neg hi']
  refine ⟨fun i hi => ?_, fun t i => ?_⟩
  · unfold ex; rw [dif_neg (by omega)]
  · rw [key]
    split_ifs with hi
    · exact h t _
    · omega

open Classical in
noncomputable def Sm (q : ℕ) : Finset (Fin (40*q) → Fin (40*q)) :=
  univ.filter (fun c => ∑ i ∈ range (40 * q), ex c i < 160 * q^2)

lemma count_le {q : ℕ} (hq : 0 < q) :
    OMA.S_oeis_a151987.count (40*q) ≤ (Sm q).card + (Lb q).card := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, 40 * q = n + 1 := ⟨40 * q - 1, by omega⟩
  have h1 : OMA.S_oeis_a151987.count (n+1) ≤
      (univ.filter (fun c : Fin (n+1) → Fin (n+1) => Leg (n+1) (ex c))).card := by
    unfold OMA.S_oeis_a151987.count
    refine card_le_card fun c hc => ?_
    simp only [mem_filter, mem_univ, true_and] at hc ⊢
    exact legal_leg c hc
  rw [← hn] at h1
  refine h1.trans ((card_le_card ?_).trans (card_union_le _ _))
  intro c hc
  by_cases h : ∑ i ∈ range (40 * q), ex c i < 160 * q^2
  · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
  · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hc).2, not_lt.1 h⟩)

lemma Sm_card {q : ℕ} (hq : 0 < q) :
    ((Sm q).card : ℝ) ≤ (Real.exp 1 * (1 + 4 * q)) ^ (40*q) := by
  classical
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  set lam : ℝ := 1 / (4 * q) with hl
  have hl0 : 0 < lam := by positivity
  set y := Real.exp (-lam) with hy
  have hy0 : 0 < y := Real.exp_pos _
  have hy1 : y < 1 := by rw [hy]; exact Real.exp_lt_one_iff.2 (by linarith)
  have h1 : ∀ c ∈ Sm q, (1:ℝ) ≤ Real.exp 1 ^ (40*q) * ∏ i : Fin (40*q), y ^ (c i).val := by
    intro c hc
    have hs := (mem_filter.1 hc).2
    have e : ∑ i ∈ range (40*q), ex c i = ∑ i : Fin (40*q), (c i).val := by
      rw [Finset.sum_range]
      refine sum_congr rfl fun i _ => ?_
      unfold ex; rw [dif_pos i.2]
    rw [e] at hs
    rw [prod_pow_eq_pow_sum, hy, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.one_le_exp
    have hs' : ((∑ i : Fin (40*q), (c i).val : ℕ) : ℝ) ≤ 160 * (q:ℝ)^2 := by exact_mod_cast hs.le
    have : ((∑ i : Fin (40*q), (c i).val : ℕ) : ℝ) * lam ≤ 160 * (q:ℝ)^2 * lam :=
      mul_le_mul_of_nonneg_right hs' hl0.le
    have e2 : 160 * (q:ℝ)^2 * lam = 40 * q := by rw [hl]; field_simp; ring
    push_cast at this ⊢
    linarith
  calc ((Sm q).card : ℝ) = ∑ c ∈ Sm q, (1:ℝ) := by simp
    _ ≤ ∑ c ∈ Sm q, Real.exp 1 ^ (40*q) * ∏ i : Fin (40*q), y ^ (c i).val := sum_le_sum h1
    _ ≤ ∑ c : Fin (40*q) → Fin (40*q), Real.exp 1 ^ (40*q) * ∏ i : Fin (40*q), y ^ (c i).val :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
    _ = Real.exp 1 ^ (40*q) * (∑ k : Fin (40*q), y ^ k.val) ^ (40*q) := by
        rw [← mul_sum, Fintype.sum_pow]
    _ ≤ Real.exp 1 ^ (40*q) * (1 + 4 * q) ^ (40*q) := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
        rw [Fin.sum_univ_eq_sum_range (fun k => y ^ k)]
        have g : (∑ k ∈ range (40*q), y ^ k) * (1 - y) ≤ 1 := by
          rw [geom_sum_mul_neg]; linarith [pow_pos hy0 (40*q)]
        have hb : 1 ≤ (1 + 4 * (q:ℝ)) * (1 - y) := by
          have : y * (1 + lam) ≤ 1 := by
            have := Real.add_one_le_exp lam
            calc y * (1 + lam) ≤ y * Real.exp lam := by
                  apply mul_le_mul_of_nonneg_left _ hy0.le; linarith
              _ = 1 := by rw [hy, ← Real.exp_add]; simp
          have e : (4 * (q:ℝ)) * lam = 1 := by rw [hl]; field_simp
          nlinarith
        exact le_of_mul_le_mul_right (g.trans hb) (by linarith)
    _ = _ := by rw [mul_pow]

lemma exp2 : Real.exp 1 ^ 2 ≤ 7.39 := by
  have := Real.exp_one_lt_d9
  have := Real.exp_pos 1
  nlinarith

lemma Sm_final {q : ℕ} (hq : 0 < q) :
    ((Sm q).card : ℝ) * Real.exp 1 ^ (40*q) ≤ ((40*q : ℕ) + 1 : ℝ) ^ (40*q) := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  calc _ ≤ (Real.exp 1 * (1 + 4 * q)) ^ (40*q) * Real.exp 1 ^ (40*q) :=
        mul_le_mul_of_nonneg_right (Sm_card hq) (by positivity)
    _ = (Real.exp 1 ^ 2 * (1 + 4 * q)) ^ (40*q) := by rw [← mul_pow]; ring
    _ ≤ _ := by
        refine pow_le_pow_left₀ (by positivity) ?_ _
        push_cast
        have := mul_le_mul_of_nonneg_right exp2 (show (0:ℝ) ≤ 1 + 4 * q by positivity)
        linarith

open Classical in
lemma subsets_card (T N : ℕ) :
    (((range (T * N)).powerset.filter (fun A => A.card ≤ N)).card : ℝ) ≤ (3 * (T + 1)) ^ N := by
  set S := (range (T * N)).powerset.filter (fun A => A.card ≤ N) with hS
  set a : ℝ := 1 / (T + 1) with ha
  have hT : (0:ℝ) < T + 1 := by positivity
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := by rw [ha, div_le_one hT]; linarith [(Nat.cast_nonneg T : (0:ℝ) ≤ T)]
  calc (S.card : ℝ) = ∑ A ∈ S, (1:ℝ) := by simp
    _ ≤ ∑ A ∈ S, ((T:ℝ) + 1) ^ N * (a ^ A.card * 1 ^ ((range (T*N)).card - A.card)) := by
        refine sum_le_sum fun A hA => ?_
        have hc := (mem_filter.1 hA).2
        rw [one_pow, mul_one]
        calc (1:ℝ) = (T+1)^N * a^N := by rw [← mul_pow, ha, mul_one_div_cancel hT.ne', one_pow]
          _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha0.le ha1 hc) (by positivity)
    _ ≤ ∑ A ∈ (range (T*N)).powerset, ((T:ℝ) + 1) ^ N * (a ^ A.card * 1 ^ ((range (T*N)).card - A.card)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = ((T:ℝ) + 1) ^ N * (a + 1) ^ (T * N) := by
        rw [← mul_sum, sum_pow_mul_eq_add_pow, card_range]
    _ ≤ ((T:ℝ) + 1) ^ N * 3 ^ N := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [pow_mul]
        refine pow_le_pow_left₀ (by positivity) ?_ _
        calc (a + 1) ^ T ≤ Real.exp a ^ T := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp a) _
          _ = Real.exp (T * a) := by rw [← Real.exp_nat_mul]
          _ ≤ Real.exp 1 := by
              apply Real.exp_le_exp.2
              rw [ha, mul_one_div, div_le_one hT]; linarith
          _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
    _ = _ := by rw [mul_pow, mul_comm]

lemma Fam_real {q B : ℕ} (hB : 0 < B) (hq : 0 < q) (hBN : B^2 * (20 * B + 1) ≤ 40 * q) :
    ((Fam (B^2*(40*q)) (40*q) (2*q) q).card : ℝ) * B ^ q ≤ ((40*q : ℕ) : ℝ) ^ q * (10^6) ^ q := by
  have h := Fam_bound (B := B) (N := 40*q) (h := 2*q) (q := q) hB (by omega) (by omega) (by omega) hBN
  have h' : ((Fam (B^2*(40*q)) (40*q) (2*q) q).card : ℝ) * ((q.factorial:ℝ)^2 * B^q) ≤
      (60 * ((40*q : ℕ):ℝ)^3)^q := by exact_mod_cast h
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hf : (q:ℝ)^q ≤ Real.exp 1 ^ q * q.factorial := by
    have := Real.pow_div_factorial_le_exp (q:ℝ) hq'.le q
    rw [div_le_iff₀ (by positivity)] at this
    rwa [← Real.exp_nat_mul, mul_one]
  have hf2 : ((q:ℝ)^2)^q ≤ 7.39 ^ q * (q.factorial:ℝ)^2 := by
    calc ((q:ℝ)^2)^q = ((q:ℝ)^q)^2 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (Real.exp 1 ^ q * q.factorial)^2 := pow_le_pow_left₀ (by positivity) hf 2
      _ = (Real.exp 1 ^ 2) ^ q * (q.factorial:ℝ)^2 := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm q 2]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) exp2 _) (by positivity)
  have hfac : (0:ℝ) < (q.factorial:ℝ)^2 := by positivity
  refine le_of_mul_le_mul_right ?_ hfac
  calc _ = ((Fam (B^2*(40*q)) (40*q) (2*q) q).card : ℝ) * ((q.factorial:ℝ)^2 * B^q) := by ring
    _ ≤ (60 * ((40*q : ℕ):ℝ)^3)^q := h'
    _ = ((40 * q : ℕ) : ℝ)^q * 96000 ^ q * ((q:ℝ)^2)^q := by
        rw [← mul_pow, ← mul_pow]; congr 1; push_cast; ring
    _ ≤ ((40 * q : ℕ) : ℝ)^q * 96000 ^ q * (7.39 ^ q * (q.factorial:ℝ)^2) :=
        mul_le_mul_of_nonneg_left hf2 (by positivity)
    _ = ((40 * q : ℕ) : ℝ)^q * (96000 * 7.39) ^ q * (q.factorial:ℝ)^2 := by rw [mul_pow]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hfac.le
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

end GW

namespace GW
open Finset
lemma exists_Bn : ∃ f : ℕ → ℕ, (∀ T, 0 < f T) ∧
    ∀ T, (f T : ℝ) = 10^6 * (24 * ((T:ℝ)+1))^40 * 3^40 :=
  ⟨fun T => 10^6 * (24 * (T+1))^40 * 3^40,
    fun T => Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.pow_pos (by omega)))
      (Nat.pow_pos (by norm_num)),
    fun T => by simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]⟩

noncomputable def Bn : ℕ → ℕ := Classical.choose exists_Bn

lemma Bn_pos (T : ℕ) : 0 < Bn T := (Classical.choose_spec exists_Bn).1 T

lemma Bn_cast (T : ℕ) : (Bn T : ℝ) = 10^6 * (24 * ((T:ℝ)+1))^40 * 3^40 :=
  (Classical.choose_spec exists_Bn).2 T

lemma Kl_final {q B T : ℕ} (hB0 : 0 < B) (hBr : (B:ℝ) = 10^6 * (24 * ((T:ℝ)+1))^40 * 3^40) (hq : 0 < q)
    (hBN : B^2 * (20 * B + 1) ≤ 40 * q) :
    ((Kl q (T * (40*q)) (B^2 * (40*q))).card : ℝ) * Real.exp 1 ^ (40*q) ≤ ((40*q : ℕ) : ℝ) ^ (40*q) := by
  classical
  have hB0' : (0:ℝ) < B := by exact_mod_cast hB0
  set N := 40 * q with hN
  have k1 : ((Kl q (T * N) (B^2 * N)).card : ℝ) ≤
      (((range (T * N)).powerset.filter (fun A => A.card ≤ N)).card * 8 ^ N) *
      ((N:ℝ)^(N - q) * (Fam (B^2*N) N (2*q) q).card) := by
    exact_mod_cast Kl_card (τ := T * N) (R := B^2 * N) hq
  have k2 := subsets_card T N
  have k3 := Fam_real hB0 hq hBN
  have he : Real.exp 1 ^ N ≤ 3 ^ N :=
    pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  have hBq : (B:ℝ)^q = (10^6)^q * ((24 * ((T:ℝ)+1))^N * 3^N) := by
    rw [hBr, hN, pow_mul, pow_mul, mul_pow, mul_pow, mul_assoc]
  clear hBr
  refine le_of_mul_le_mul_right ?_ (pow_pos hB0' q)
  calc _ ≤ ((((3 * ((T:ℝ) + 1)) ^ N) * 8 ^ N) * ((N:ℝ)^(N - q) * (Fam (B^2*N) N (2*q) q).card)) * 3 ^ N * B^q := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine mul_le_mul ?_ he (by positivity) (by positivity)
        refine k1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        exact mul_le_mul_of_nonneg_right k2 (by positivity)
    _ = ((24 * ((T:ℝ)+1))^N * 3^N) * (N:ℝ)^(N-q) * ((Fam (B^2*N) N (2*q) q).card * B^q) := by
        rw [show (24:ℝ) * (T+1) = (3 * (T+1)) * 8 by ring, mul_pow (3 * ((T:ℝ)+1)) 8]; ring
    _ ≤ ((24 * ((T:ℝ)+1))^N * 3^N) * (N:ℝ)^(N-q) * ((N:ℝ)^q * (10^6)^q) :=
        mul_le_mul_of_nonneg_left k3 (by positivity)
    _ = (N:ℝ)^(N-q) * (N:ℝ)^q * ((10^6)^q * ((24 * ((T:ℝ)+1))^N * 3^N)) := by ring
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel (by omega), hBq]

end GW

namespace GW
open Finset
noncomputable def Tn : ℕ → ℕ
  | 0 => 0
  | l + 1 => Tn l + Bn (Tn l) ^ 2

lemma Lb_final {q : ℕ} (hq : 0 < q)
    (hBN : ∀ l < 80, (Bn (Tn l))^2 * (20 * Bn (Tn l) + 1) ≤ 40 * q) :
    ((Lb q).card : ℝ) * Real.exp 1 ^ (40*q) ≤ 80 * ((40*q : ℕ) : ℝ) ^ (40*q) := by
  have h : ((Lb q).card : ℝ) ≤ ∑ l ∈ range 80, ((Kl q (Tn l * (40*q)) (Bn (Tn l) ^ 2 * (40*q))).card : ℝ) := by
    exact_mod_cast Lb_card (q := q) Tn (fun l => Bn (Tn l)) rfl (fun l => rfl)
  calc _ ≤ (∑ l ∈ range 80, ((Kl q (Tn l * (40*q)) (Bn (Tn l) ^ 2 * (40*q))).card : ℝ)) * Real.exp 1 ^ (40*q) :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ ∑ l ∈ range 80, ((40*q : ℕ) : ℝ) ^ (40*q) := by
        rw [sum_mul]
        exact sum_le_sum fun l hl => Kl_final (Bn_pos _) (Bn_cast _) hq (hBN l (mem_range.1 hl))
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; norm_num

lemma fin {N : ℕ} {k s l : ℝ} (hN0 : (400:ℝ) ≤ N) (a : k ≤ s + l)
    (b : s * Real.exp 1 ^ N ≤ ((N:ℝ) + 1) ^ N) (c : l * Real.exp 1 ^ N ≤ 80 * (N:ℝ) ^ N)
    (hx : (1/2 : ℝ) < k / (((N : ℝ) + 1) ^ (N + 1) / Real.exp N)) : False := by
  have hexp : Real.exp N = Real.exp 1 ^ N := by rw [← Real.exp_nat_mul, mul_one]
  have d : (N:ℝ)^N ≤ ((N:ℝ)+1)^N := pow_le_pow_left₀ (by positivity) (by linarith) _
  have e : k * Real.exp 1 ^ N ≤ 81 * ((N:ℝ)+1)^N := by
    calc _ ≤ (s + l) * Real.exp 1 ^ N := mul_le_mul_of_nonneg_right a (by positivity)
      _ ≤ _ := by rw [add_mul]; linarith
  have f : (0:ℝ) < ((N:ℝ)+1)^N := by positivity
  rw [hexp, div_div_eq_mul_div, lt_div_iff₀ (by positivity), pow_succ] at hx
  have g : ((N:ℝ)+1)^N * 401 ≤ ((N:ℝ)+1)^N * ((N:ℝ)+1) :=
    mul_le_mul_of_nonneg_left (by linarith) f.le
  linarith

end GW

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a151987.main) := by
  intro hlim
  have h1 : ∀ᶠ n : ℕ in Filter.atTop, (1/2 : ℝ) < (OMA.S_oeis_a151987.count n : ℝ) /
      (((n : ℝ) + 1) ^ (n + 1) / Real.exp n) := hlim.eventually (lt_mem_nhds (by norm_num))
  obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.1 h1
  set M := ∑ l ∈ Finset.range 80, (GW.Bn (GW.Tn l))^2 * (20 * GW.Bn (GW.Tn l) + 1) with hM
  set q := n0 + M + 10 with hq
  have hq0 : 0 < q := by omega
  have hx := hn0 (40 * q) (by omega)
  have a := GW.count_le hq0
  have b := GW.Sm_final hq0
  have c := GW.Lb_final hq0 (by
    intro l hl
    have := Finset.single_le_sum (f := fun l => (GW.Bn (GW.Tn l))^2 * (20 * GW.Bn (GW.Tn l) + 1))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hl)
    have h2 : (GW.Bn (GW.Tn l))^2 * (20 * GW.Bn (GW.Tn l) + 1) ≤ M := this
    omega)
  have a' : (OMA.S_oeis_a151987.count (40 * q) : ℝ) ≤ (GW.Sm q).card + (GW.Lb q).card := by
    exact_mod_cast a
  exact GW.fin (by exact_mod_cast (show 400 ≤ 40 * q by omega)) a' b c hx

