import OMAReductions.R_arxiv_1908_11300_R1_H1_R1
import Mathlib

/-!
Extend a smaller labeling by adding triangles outside its label interval.
The regular pairs are adapted from Hertz and Picouleau, arXiv:1908.11300,
Lemma 7. A six-triangle endpoint pattern leaves at most one edge of
magnitude `3*n-3`. For each pair, all equal-magnitude conflicts with earlier
pairs specify the same relative orientation, so the orientations can be
chosen in order. The small cases are verified by explicit tables.
-/

namespace TriangleInduction

private structure Layout where
  lower : Bool
  mid : ℕ
  top : ℕ
  group : ℕ
  mediumOffset : ℕ
  bigOffset : ℕ

/-- The six endpoint triangles reserve the largest difference and leave the regular pairs intact. -/
private def layout (a : ℕ) : Layout :=
  if a = 1 then ⟨false, 1, 2, 2, 1, 3⟩ else
  if a = 2 then ⟨true, 1, 3, 1, 4, 5⟩ else
  if a = 3 then ⟨true, 3, 4, 0, 7, 7⟩ else
  if a = 4 then ⟨true, 2, 0, 2, 2, 4⟩ else
  if a = 5 then ⟨false, 2, 1, 0, 6, 6⟩ else
  if a = 6 then ⟨false, 3, 5, 3, 8, 11⟩ else
  if a % 2 = 1 then
    let p := a / 2
    ⟨true, p+1, 2*p, p, 3*p+1, 4*p+1⟩
  else
    let p := a / 2
    ⟨false, p, 2*p-1, p, 3*p-1, 4*p-1⟩

private theorem layout_cases {a : ℕ} (ha : 0 < a) :
    (a = 1 ∧ layout a = ⟨false, 1, 2, 2, 1, 3⟩) ∨
    (a = 2 ∧ layout a = ⟨true, 1, 3, 1, 4, 5⟩) ∨
    (a = 3 ∧ layout a = ⟨true, 3, 4, 0, 7, 7⟩) ∨
    (a = 4 ∧ layout a = ⟨true, 2, 0, 2, 2, 4⟩) ∨
    (a = 5 ∧ layout a = ⟨false, 2, 1, 0, 6, 6⟩) ∨
    (a = 6 ∧ layout a = ⟨false, 3, 5, 3, 8, 11⟩) ∨
    (∃ p ≥ 3, a = 2*p+1 ∧ layout a = ⟨true, p+1, 2*p, p, 3*p+1, 4*p+1⟩) ∨
    (∃ p ≥ 4, a = 2*p ∧ layout a = ⟨false, p, 2*p-1, p, 3*p-1, 4*p-1⟩) := by
  by_cases h : a ≤ 6
  · interval_cases a <;> simp [layout]
  by_cases hodd : a % 2 = 1
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a/2, by omega, by omega, ?_⟩))))))
    simp [layout, hodd, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega,
      show a ≠ 4 by omega, show a ≠ 5 by omega, show a ≠ 6 by omega]
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a/2, by omega, by omega, ?_⟩))))))
    simp [layout, hodd, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega,
      show a ≠ 4 by omega, show a ≠ 5 by omega, show a ≠ 6 by omega]

private theorem layout_bounds {t h r a : ℕ} (ht : 4 ≤ t) (hr : r ≤ 1)
    (hh : h ≤ 3*t) (hl : 3*t+r ≤ h+3) (ha : 0 < a) (ha' : a ≤ 2*h-r) :
    let L := layout a
    0 < L.mid ∧ (if L.lower then L.mid ≤ h else L.mid ≤ h-r) ∧
    L.top < 2*h-r ∧
    3*t-3 ≤ 2*h-r-L.group ∧
    L.group ≤ h ∧ (r = 1 ∨ L.group < h ∨ a = 2*h) ∧
    L.mediumOffset < 2*h-r+3*t ∧
    3 ≤ L.bigOffset := by
  rcases layout_cases ha with ⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|
    ⟨p,hp,rfl,hL⟩|⟨p,hp,rfl,hL⟩ <;>
    simp only [hL, Bool.false_eq_true, if_false, if_true] <;> omega

private theorem layout_inj {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ((layout a).lower = (layout b).lower → (layout a).mid = (layout b).mid → a = b) ∧
    ((layout a).top = (layout b).top → a = b) ∧
    ((layout a).lower = (layout b).lower → (layout a).group = (layout b).group → a = b) ∧
    ((layout a).mediumOffset = (layout b).mediumOffset → a = b) ∧
    ((layout a).bigOffset = (layout b).bigOffset → a = b) := by
  rcases layout_cases ha with ⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|
    ⟨p,hp,rfl,hL⟩|⟨p,hp,rfl,hL⟩ <;>
    rcases layout_cases hb with ⟨rfl,hR⟩|⟨rfl,hR⟩|⟨rfl,hR⟩|⟨rfl,hR⟩|⟨rfl,hR⟩|⟨rfl,hR⟩|
      ⟨q,hq,rfl,hR⟩|⟨q,hq,rfl,hR⟩ <;>
    simp [hL,hR] <;> omega

private def groupKey (p : ℕ) : ℕ := if p ≤ 3 then 0 else p

private def baseFlip (p : ℕ) : Bool := decide (p = 2 ∨ p = 3)

private def mediumSign (a : ℕ) : Bool :=
  (layout a).lower ^^ baseFlip (layout a).group

private theorem adjacent_medium {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hm : (layout a).mediumOffset = (layout b).mediumOffset + 2) :
    groupKey (layout a).group = groupKey (layout b).group ∧ mediumSign a ≠ mediumSign b := by
  rcases layout_cases ha with ⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|
    ⟨p,hp,rfl,hL⟩|⟨p,hp,rfl,hL⟩ <;>
    rcases layout_cases hb with ⟨rfl,hR⟩|⟨rfl,hR⟩|⟨rfl,hR⟩|⟨rfl,hR⟩|⟨rfl,hR⟩|⟨rfl,hR⟩|
      ⟨q,hq,rfl,hR⟩|⟨q,hq,rfl,hR⟩ <;>
    simp [mediumSign, baseFlip, groupKey, hL, hR] at hm ⊢ <;>
    try omega
  have heq : p = q := by omega
  simp [heq, show q ≠ 2 by omega, show q ≠ 3 by omega]

private theorem source_regular {E a b : ℕ} (hE : 18 ≤ E) (ha : 0 < a)
    (hm : E + (layout b).mediumOffset = (layout a).bigOffset) :
    3 < (layout a).group ∧
    (layout a).bigOffset = (if (layout a).lower then 4*(layout a).group+1
      else 4*(layout a).group-1) := by
  rcases layout_cases ha with ⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|
    ⟨p,hp,rfl,hL⟩|⟨p,hp,rfl,hL⟩ <;>
    simp [hL] at hm ⊢ <;> omega

private theorem target_smaller {h r a b : ℕ} (hE : 18 ≤ 2*h-r) (hr : r ≤ 1)
    (ha : 0 < a) (ha' : a ≤ 2*h-r) (hb : 0 < b)
    (hm : (2*h-r) + (layout b).mediumOffset = (layout a).bigOffset) :
    (layout b).group < (layout a).group := by
  have ⟨hreg, hf⟩ := source_regular hE ha hm
  have hle : (layout a).group ≤ h := by
    rcases layout_cases ha with ⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|
      ⟨p,hp,rfl,hL⟩|⟨p,hp,rfl,hL⟩ <;> simp only [hL] at * <;> omega
  rw [hf] at hm
  split at hm <;>
    rcases layout_cases hb with ⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|
      ⟨p,hp,rfl,hL⟩|⟨p,hp,rfl,hL⟩ <;> simp only [hL] at * <;> omega

private theorem matching_requests {E a b c d : ℕ} (hE : 18 ≤ E)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hgroup : (layout a).group = (layout c).group)
    (hab : E + (layout b).mediumOffset = (layout a).bigOffset)
    (hcd : E + (layout d).mediumOffset = (layout c).bigOffset) :
    groupKey (layout b).group = groupKey (layout d).group ∧
    ((layout a).lower ^^ mediumSign b) = ((layout c).lower ^^ mediumSign d) := by
  obtain ⟨hap, ha'⟩ := source_regular hE ha hab
  obtain ⟨hcp, hc'⟩ := source_regular hE hc hcd
  rw [ha'] at hab
  rw [hc',← hgroup] at hcd
  cases hsa : (layout a).lower <;> cases hsc : (layout c).lower
  · simp [hsa,hsc] at hab hcd ⊢
    have heq := (layout_inj hb hd).2.2.2.1 (by omega :
      (layout b).mediumOffset = (layout d).mediumOffset)
    subst d
    simp
  · simp [hsa,hsc] at hab hcd ⊢
    obtain ⟨hk, hs⟩ := adjacent_medium hd hb (by omega :
      (layout d).mediumOffset = (layout b).mediumOffset + 2)
    exact ⟨hk.symm, by cases hbS : mediumSign b <;> cases hdS : mediumSign d <;> simp_all⟩
  · simp [hsa,hsc] at hab hcd ⊢
    obtain ⟨hk, hs⟩ := adjacent_medium hb hd (by omega :
      (layout b).mediumOffset = (layout d).mediumOffset + 2)
    exact ⟨hk, by cases hbS : mediumSign b <;> cases hdS : mediumSign d <;> simp_all⟩
  · simp [hsa,hsc] at hab hcd ⊢
    have heq := (layout_inj hb hd).2.2.2.1 (by omega :
      (layout b).mediumOffset = (layout d).mediumOffset)
    subst d
    simp

private theorem assign_colors (R : ℕ → ℕ → Bool → Prop)
    (hlt : ∀ i j s, R i j s → j < i)
    (huniq : ∀ i j k s t, R i j s → R i k t → j = k ∧ s = t)
    (limit : ℕ) : ∃ f : ℕ → Bool, ∀ i j s, i ≤ limit → R i j s → f i = (f j ^^ s) := by
  classical
  induction limit with
  | zero =>
    exact ⟨fun _ => false, fun i j s hi he => by have := hlt i j s he; omega⟩
  | succ n ih =>
    obtain ⟨f,hf⟩ := ih
    by_cases h : ∃ j s, R (n+1) j s
    · obtain ⟨j,s,hj⟩ := h
      let g : ℕ → Bool := fun i => if i = n+1 then f j ^^ s else f i
      refine ⟨g,?_⟩
      intro i k t hi he
      have hk := hlt i k t he
      by_cases hn : i = n+1
      · subst i
        obtain ⟨rfl,rfl⟩ := huniq _ _ _ _ _ hj he
        simp [g, show j ≠ n+1 by omega]
      · simpa [g, hn, show k ≠ n+1 by omega] using hf i k t (by omega) he
    · refine ⟨f,?_⟩
      intro i j s hi he
      by_cases hn : i = n+1
      · subst i
        exact (h ⟨j,s,he⟩).elim
      · exact hf i j s (by omega) he

private def matchRequest (E : ℕ) (p q : ℕ) (s : Bool) : Prop :=
  ∃ a b, 0 < a ∧ a ≤ E ∧ 0 < b ∧ b ≤ E ∧
    (layout a).group = p ∧ groupKey (layout b).group = q ∧
    s = ((layout a).lower ^^ mediumSign b) ∧
    E + (layout b).mediumOffset = (layout a).bigOffset

private def signOf (f : ℕ → Bool) (a : ℕ) : Bool :=
  mediumSign a ^^ f (groupKey (layout a).group)

private theorem avoid_matches {h r : ℕ} (hr : r ≤ 1) (hE : 18 ≤ 2*h-r) :
    ∃ f : ℕ → Bool, ∀ a b, 0 < a → a ≤ 2*h-r → 0 < b → b ≤ 2*h-r →
      (2*h-r) + (layout b).mediumOffset = (layout a).bigOffset → signOf f a = signOf f b := by
  let E := 2*h-r
  have hl : ∀ p q s, matchRequest E p q s → q < p := by
    rintro _ _ _ ⟨a,b,ha,ha',hb,_,rfl,rfl,_,hm⟩
    have hs := target_smaller hE hr ha ha' hb hm
    unfold groupKey
    split <;> omega
  have hu : ∀ p q v s u, matchRequest E p q s → matchRequest E p v u → q = v ∧ s = u := by
    rintro _ _ _ _ _ ⟨a,b,ha,_,hb,_,rfl,rfl,rfl,hm⟩ ⟨c,d,hc,_,hd,_,hg,rfl,rfl,hm'⟩
    exact matching_requests hE ha hb hc hd hg.symm hm hm'
  obtain ⟨f,hf⟩ := assign_colors (matchRequest E) hl hu (2*h-r)
  refine ⟨f,?_⟩
  intro a b ha ha' hb hb' hm
  have hreg := (source_regular hE ha hm).1
  have hacap : (layout a).group ≤ 2*h-r := by
    rcases layout_cases ha with ⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|
      ⟨p,hp,rfl,hL⟩|⟨p,hp,rfl,hL⟩ <;> simp only [hL] <;> omega
  have hcol := hf _ _ _ hacap ⟨a,b,ha,ha',hb,hb',rfl,rfl,rfl,hm⟩
  unfold signOf
  rw [show groupKey (layout a).group = (layout a).group by simp [groupKey, not_le.mpr hreg], hcol]
  have hflip : mediumSign a = (layout a).lower := by
    have h2 : (layout a).group ≠ 2 := by omega
    have h3 : (layout a).group ≠ 3 := by omega
    simp [mediumSign, baseFlip, h2, h3]
  rw [hflip]
  cases (layout a).lower <;> cases mediumSign b <;> cases f (groupKey (layout b).group) <;> rfl

private def mediumLabel (E N : ℕ) (a : ℕ) : ℤ :=
  if (layout a).lower then E + ((layout a).mid : ℤ) else
    N - (E : ℤ) + 1 - (layout a).mid

private def highLabel (N a : ℕ) : ℤ := N - ((layout a).top : ℤ)

private def rawLabel (E N a : ℕ) (j : Fin 3) : ℤ :=
  if j = 0 then a else if j = 1 then mediumLabel E N a else highLabel N a

private def rotateSlot (sign : Bool) (j : Fin 3) : Fin 3 :=
  if sign then j else if j = 0 then 0 else if j = 1 then 2 else 1

private theorem rotateSlot_inj (sign : Bool) : Function.Injective (rotateSlot sign) := by
  cases sign <;> decide

private def actualLabel (E N a : ℕ) (sign : Bool) (j : Fin 3) : ℤ :=
  rawLabel E N a (rotateSlot sign j)

private def magnitude (E N a : ℕ) (kind : Fin 3) : ℤ :=
  if kind = 0 then E - ((layout a).group : ℤ) else
    if kind = 1 then N - (E : ℤ) - (layout a).mediumOffset else
      N - ((layout a).bigOffset : ℤ)

private def edgeKind (low sign : Bool) (j : Fin 3) : Fin 3 :=
  if sign then
    if j = 0 then (if low then 0 else 1) else
      if j = 1 then (if low then 1 else 0) else 2
  else
    if j = 0 then 2 else
      if j = 1 then (if low then 1 else 0) else (if low then 0 else 1)

private theorem edgeKind_inj (low sign : Bool) : Function.Injective (edgeKind low sign) := by
  cases low <;> cases sign <;> decide

private def signedMagnitude (sign : Bool) (value : ℤ) : ℤ := if sign then value else -value

private theorem raw_gaps {E N a : ℕ} (ha : 0 < a) :
    highLabel N a - (a : ℤ) = magnitude E N a 2 ∧
    (if (layout a).lower then mediumLabel E N a - a else highLabel N a - mediumLabel E N a) =
      magnitude E N a 0 ∧
    (if (layout a).lower then highLabel N a - mediumLabel E N a else mediumLabel E N a - a) =
      magnitude E N a 1 := by
  rcases layout_cases ha with ⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|
    ⟨p,hp,rfl,hL⟩|⟨p,hp,rfl,hL⟩ <;>
    simp [mediumLabel, highLabel, magnitude, hL] <;> omega

private theorem actual_gap {E N a : ℕ} (ha : 0 < a) (sign : Bool) (j : Fin 3) :
    actualLabel E N a sign (finRotate 3 j) - actualLabel E N a sign j =
      let k := edgeKind (layout a).lower sign j
      signedMagnitude (if k = 2 then !sign else sign) (magnitude E N a k) := by
  obtain ⟨hB,hS,hM⟩ := raw_gaps (E := E) (N := N) ha
  have step0 : (finRotate 3) 0 = 1 := by decide
  have step1 : (finRotate 3) 1 = 2 := by decide
  have step2 : (finRotate 3) 2 = 0 := by decide
  cases hL : (layout a).lower <;> cases sign <;> fin_cases j <;>
    simp [hL, actualLabel, signedMagnitude, rotateSlot, rawLabel, edgeKind, step0, step1, step2] at * <;>
    omega

private theorem labels_in_blocks {t h r a : ℕ} (ht : 4 ≤ t) (hr : r ≤ 1)
    (hh : h ≤ 3*t) (hl : 3*t+r ≤ h+3) (ha : 0 < a) (ha' : a ≤ 2*h-r) :
    let E := 2*h-r
    let N := 3*(t+E)
    (if (layout a).lower then
      (E : ℤ) < mediumLabel E N a ∧ mediumLabel E N a ≤ E+h
    else
      (E : ℤ)+h+3*t < mediumLabel E N a ∧ mediumLabel E N a ≤ (N : ℤ)-E) ∧
    (N : ℤ)-E < highLabel N a ∧ highLabel N a ≤ N := by
  have ⟨hm,hm',hT,_,_,_,_,_⟩ := layout_bounds ht hr hh hl ha ha'
  unfold mediumLabel highLabel
  dsimp only
  split_ifs at hm' ⊢ <;> omega

private theorem raw_label_inj {t h r a b : ℕ} (ht : 4 ≤ t) (hr : r ≤ 1)
    (hh : h ≤ 3*t) (hl : 3*t+r ≤ h+3)
    (ha : 0 < a) (ha' : a ≤ 2*h-r) (hb : 0 < b) (hb' : b ≤ 2*h-r)
    (i j : Fin 3) (he : rawLabel (2*h-r) (3*(t+(2*h-r))) a i =
      rawLabel (2*h-r) (3*(t+(2*h-r))) b j) : a = b ∧ i = j := by
  have ⟨hmA, hTA, hTA'⟩ := labels_in_blocks ht hr hh hl ha ha'
  have ⟨hmB, hTB, hTB'⟩ := labels_in_blocks ht hr hh hl hb hb'
  obtain ⟨hmid,hhi,_,_,_⟩ := layout_inj ha hb
  cases hA : (layout a).lower <;> cases hB : (layout b).lower <;>
    fin_cases i <;> fin_cases j <;>
    simp [hA, hB, rawLabel] at hmA hmB hmid he ⊢ <;> try omega
  all_goals first
    | apply hmid
      simp [mediumLabel,hA,hB] at he
      omega
    | apply hhi
      unfold highLabel at he
      omega

private theorem positive_magnitudes {t h r a : ℕ} (ht : 4 ≤ t) (hr : r ≤ 1)
    (hh : h ≤ 3*t) (hl : 3*t+r ≤ h+3) (ha : 0 < a) (ha' : a ≤ 2*h-r) :
    let E := 2*h-r
    let N := 3*(t+E)
    (3*(t : ℤ)-3 ≤ magnitude E N a 0 ∧ magnitude E N a 0 ≤ E) ∧
    ((E : ℤ) < magnitude E N a 1 ∧ magnitude E N a 1 < (N : ℤ)-3) ∧
    ((E : ℤ) < magnitude E N a 2 ∧ magnitude E N a 2 ≤ (N : ℤ)-3) := by
  let E := 2*h-r
  let N := 3*(t+E)
  have ⟨_,_,_,hS,hP,_,hM,hB⟩ := layout_bounds ht hr hh hl ha ha'
  have hsum : magnitude E N a 2 = magnitude E N a 0 + magnitude E N a 1 := by
    obtain ⟨h1,h2,h3⟩ := raw_gaps (E := E) (N := N) ha
    cases hd : (layout a).lower <;> simp [hd] at h2 h3 <;> omega
  change (3*(t : ℤ)-3 ≤ magnitude E N a 0 ∧ magnitude E N a 0 ≤ E) ∧
    ((E : ℤ) < magnitude E N a 1 ∧ magnitude E N a 1 < (N : ℤ)-3) ∧
    ((E : ℤ) < magnitude E N a 2 ∧ magnitude E N a 2 ≤ (N : ℤ)-3)
  have hlo : (3*(t : ℤ)-3 ≤ magnitude E N a 0 ∧ magnitude E N a 0 ≤ E) := by
    simp [magnitude, E]
    omega
  have hmed : (E : ℤ) < magnitude E N a 1 ∧ magnitude E N a 1 < (N : ℤ)-3 := by
    simp [magnitude, E, N]
    omega
  refine ⟨hlo, hmed, ?_, ?_⟩
  · omega
  · simp [magnitude]
    omega

private theorem min_index {t h r a : ℕ} (ht : 4 ≤ t) (hr : r ≤ 1)
    (hh : h ≤ 3*t) (hl : 3*t+r ≤ h+3) (ha : 0 < a) (ha' : a ≤ 2*h-r)
    (k : Fin 3) (he : magnitude (2*h-r) (3*(t+(2*h-r))) a k = 3*(t : ℤ)-3) :
    a = 2*h ∧ k = 0 := by
  obtain ⟨hS,hM,hB⟩ := positive_magnitudes ht hr hh hl ha ha'
  fin_cases k
  · simp [magnitude] at he ⊢
    rcases layout_cases ha with ⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|⟨rfl,hL⟩|
      ⟨p,hp,rfl,hL⟩|⟨p,hp,rfl,hL⟩ <;> simp only [hL] at he <;> omega
  · change magnitude (2*h-r) (3*(t+(2*h-r))) a 1 = _ at he
    omega
  · change magnitude (2*h-r) (3*(t+(2*h-r))) a 2 = _ at he
    omega

private theorem max_index {t h r a : ℕ} (ht : 4 ≤ t) (hr : r ≤ 1)
    (hh : h ≤ 3*t) (hl : 3*t+r ≤ h+3) (ha : 0 < a) (ha' : a ≤ 2*h-r)
    (k : Fin 3) (he : magnitude (2*h-r) (3*(t+(2*h-r))) a k = ((3*(t+(2*h-r)) : ℕ) : ℤ)-3) :
    a = 1 ∧ k = 2 := by
  obtain ⟨hS,hM,hB⟩ := positive_magnitudes ht hr hh hl ha ha'
  fin_cases k
  · change magnitude (2*h-r) (3*(t+(2*h-r))) a 0 = _ at he
    omega
  · change magnitude (2*h-r) (3*(t+(2*h-r))) a 1 = _ at he
    omega
  · simp [magnitude] at he ⊢
    apply (layout_inj ha (by decide : 0 < 1)).2.2.2.2
    change (layout a).bigOffset = 3
    omega

private theorem magnitude_eq {s u : Bool} {x y : ℤ} (hx : 0 < x) (hy : 0 < y)
    (he : signedMagnitude s x = signedMagnitude u y) : x = y ∧ s = u := by
  cases s <;> cases u <;> simp [signedMagnitude] at he ⊢ <;> omega

private theorem same_group_sign {f : ℕ → Bool} {a b : ℕ}
    (hg : (layout a).group = (layout b).group) (hs : signOf f a = signOf f b) :
    (layout a).lower = (layout b).lower := by
  unfold signOf mediumSign at hs
  rw [hg] at hs
  cases hl : (layout a).lower <;> cases hr : (layout b).lower <;>
    cases hf : f (groupKey (layout b).group) <;> cases hb : baseFlip (layout b).group <;>
    simp_all

private theorem extra_diff_inj {t h r a b : ℕ} {f : ℕ → Bool} (ht : 4 ≤ t) (hr : r ≤ 1)
    (hh : h ≤ 3*t) (hl : 3*t+r ≤ h+3)
    (ha : 0 < a) (ha' : a ≤ 2*h-r) (hb : 0 < b) (hb' : b ≤ 2*h-r)
    (hf : ∀ a b, 0 < a → a ≤ 2*h-r → 0 < b → b ≤ 2*h-r →
      (2*h-r) + (layout b).mediumOffset = (layout a).bigOffset → signOf f a = signOf f b)
    (j k : Fin 3)
    (he : let E := 2*h-r; let N := 3*(t+E)
      signedMagnitude (if j = 2 then !(signOf f a) else signOf f a) (magnitude E N a j) =
        signedMagnitude (if k = 2 then !(signOf f b) else signOf f b) (magnitude E N b k)) :
    a = b ∧ j = k := by
  let E := 2*h-r
  let N := 3*(t+E)
  obtain ⟨hS1,hM1,hB1⟩ := positive_magnitudes ht hr hh hl ha ha'
  obtain ⟨hS2,hM2,hB2⟩ := positive_magnitudes ht hr hh hl hb hb'
  change (3*(t : ℤ)-3 ≤ magnitude E N a 0 ∧ magnitude E N a 0 ≤ E) at hS1
  change (E : ℤ) < magnitude E N a 1 ∧ _ at hM1
  change (E : ℤ) < magnitude E N a 2 ∧ _ at hB1
  change (3*(t : ℤ)-3 ≤ magnitude E N b 0 ∧ magnitude E N b 0 ≤ E) at hS2
  change (E : ℤ) < magnitude E N b 1 ∧ _ at hM2
  change (E : ℤ) < magnitude E N b 2 ∧ _ at hB2
  have hj : 0 < magnitude E N a j := by
    fin_cases j
    · change 0 < magnitude E N a 0; omega
    · change 0 < magnitude E N a 1; omega
    · change 0 < magnitude E N a 2; omega
  have hk : 0 < magnitude E N b k := by
    fin_cases k
    · change 0 < magnitude E N b 0; omega
    · change 0 < magnitude E N b 1; omega
    · change 0 < magnitude E N b 2; omega
  obtain ⟨hm,hs⟩ := magnitude_eq hj hk he
  have hI := layout_inj ha hb
  fin_cases j <;> fin_cases k <;> simp at hs ⊢
  · have hg : (layout a).group = (layout b).group := by
      change magnitude E N a 0 = magnitude E N b 0 at hm
      simp [magnitude] at hm
      omega
    exact hI.2.2.1 (same_group_sign hg hs) hg
  · change magnitude E N a 0 = magnitude E N b 1 at hm; omega
  · change magnitude E N a 0 = magnitude E N b 2 at hm; omega
  · change magnitude E N a 1 = magnitude E N b 0 at hm; omega
  · change magnitude E N a 1 = magnitude E N b 1 at hm
    simp [magnitude] at hm
    exact hI.2.2.2.1 (by omega)
  · change magnitude E N a 1 = magnitude E N b 2 at hm
    simp [magnitude, E] at hm
    have h := hf b a hb hb' ha ha' (by omega)
    rw [h] at hs
    cases hs' : signOf f a <;> simp [hs'] at hs
  · change magnitude E N a 2 = magnitude E N b 0 at hm; omega
  · change magnitude E N a 2 = magnitude E N b 1 at hm
    simp [magnitude, E] at hm
    have h := hf a b ha ha' hb hb' (by omega)
    rw [h] at hs
    cases hs' : signOf f b <;> simp [hs'] at hs
  · change magnitude E N a 2 = magnitude E N b 2 at hm
    simp [magnitude] at hm
    exact hI.2.2.2.2 (by omega)

private abbrev TriangleVertices (n : ℕ) := Fin n × Fin 3

private def difference {n : ℕ} (lab : TriangleVertices n → ℤ) (v : TriangleVertices n) : ℤ :=
  lab (v.1, finRotate 3 v.2) - lab v

private def cap (n : ℕ) : ℤ := 3*(n : ℤ)-3

private def uniqueMagnitude {n : ℕ} (lab : TriangleVertices n → ℤ) (m : ℤ) : Prop :=
  ∀ v w, |difference lab v| = m → |difference lab w| = m → v = w

private structure ValidLabels (n : ℕ) (lab : TriangleVertices n → ℤ) : Prop where
  bounds : ∀ v, 1 ≤ lab v ∧ lab v ≤ 3*(n : ℤ)
  label_inj : Function.Injective lab
  diff_inj : Function.Injective (difference lab)
  diff_bound : ∀ v, |difference lab v| ≤ cap n
  cap_unique : uniqueMagnitude lab (cap n)

private abbrev CappedGDL (n : ℕ) : Prop := ∃ lab, ValidLabels n lab

private def addLabels {t e : ℕ} (lab : TriangleVertices t → ℤ) (extra : TriangleVertices e → ℤ)
    (v : TriangleVertices (t+e)) : ℤ :=
  Fin.addCases (fun i => lab (i,v.2)) (fun i => extra (i,v.2)) v.1

private theorem abs_signedMagnitude (sign : Bool) {m : ℤ} (hm : 0 ≤ m) :
    |signedMagnitude sign m| = m := by
  cases sign <;> simp [signedMagnitude, abs_of_nonneg hm]

private theorem extra_labels {t h r : ℕ} (ht : 4 ≤ t) (hr : r ≤ 1)
    (hh : h ≤ 3*t) (hl : 3*t+r ≤ h+3) :
    let E := 2*h-r
    ∃ extra : TriangleVertices E → ℤ,
      (∀ v, 1 ≤ extra v ∧ extra v ≤ 3*(t+E : ℕ) ∧
        (extra v ≤ (E : ℤ)+h ∨ (E : ℤ)+h+3*t < extra v)) ∧
      Function.Injective extra ∧ Function.Injective (difference extra) ∧
      (∀ v, cap t ≤ |difference extra v| ∧ |difference extra v| ≤ cap (t+E)) ∧
      uniqueMagnitude extra (cap t) ∧ uniqueMagnitude extra (cap (t+E)) := by
  let E := 2*h-r
  let N := 3*(t+E)
  obtain ⟨f,hf⟩ := avoid_matches hr (by omega : 18 ≤ 2*h-r)
  let row (v : TriangleVertices E) := v.1.val+1
  let kind (v : TriangleVertices E) : Fin 3 :=
    edgeKind (layout (row v)).lower (signOf f (row v)) v.2
  let extra (v : TriangleVertices E) : ℤ := actualLabel E N (row v) (signOf f (row v)) v.2
  have lo (v : TriangleVertices E) : 0 < row v := Nat.succ_pos _
  have hi (v : TriangleVertices E) : row v ≤ 2*h-r := v.1.isLt
  have diffs (v : TriangleVertices E) : difference extra v =
      signedMagnitude (if kind v = 2 then !(signOf f (row v)) else signOf f (row v))
        (magnitude E N (row v) (kind v)) :=
    actual_gap (lo v) _ _
  have limits (v : TriangleVertices E) : cap t ≤ magnitude E N (row v) (kind v) ∧
      magnitude E N (row v) (kind v) ≤ cap (t+E) := by
    obtain ⟨hs,hm,hb⟩ := positive_magnitudes ht hr hh hl (lo v) (hi v)
    change cap t ≤ magnitude E N (row v) 0 ∧ magnitude E N (row v) 0 ≤ E at hs
    change (E : ℤ) < magnitude E N (row v) 1 ∧ magnitude E N (row v) 1 < cap (t+E) at hm
    change (E : ℤ) < magnitude E N (row v) 2 ∧ magnitude E N (row v) 2 ≤ cap (t+E) at hb
    have hcap : cap t ≤ E := by unfold cap E; omega
    have hcap' : (E : ℤ) ≤ cap (t+E) := by unfold cap; omega
    generalize kind v = k
    fin_cases k
    · change cap t ≤ magnitude E N (row v) 0 ∧ magnitude E N (row v) 0 ≤ cap (t+E)
      omega
    · change cap t ≤ magnitude E N (row v) 1 ∧ magnitude E N (row v) 1 ≤ cap (t+E)
      omega
    · change cap t ≤ magnitude E N (row v) 2 ∧ magnitude E N (row v) 2 ≤ cap (t+E)
      omega
  have absDiff (v : TriangleVertices E) : |difference extra v| = magnitude E N (row v) (kind v) := by
    rw [diffs, abs_signedMagnitude]
    have hh' := (limits v).1
    unfold cap at hh'
    omega
  have row_kind_inj (v w : TriangleVertices E) (he : row v = row w) (hk : kind v = kind w) : v = w := by
    apply Prod.ext
    · apply Fin.ext
      exact Nat.add_right_cancel he
    · unfold kind at hk
      rw [he] at hk
      exact edgeKind_inj _ _ hk
  refine ⟨extra, ?_, ?_, ?_, fun v => absDiff v ▸ limits v, ?_, ?_⟩
  · intro v
    have ⟨hm,hb,hb'⟩ := labels_in_blocks ht hr hh hl (lo v) (hi v)
    change (if (layout (row v)).lower then
        (E : ℤ) < mediumLabel E N (row v) ∧ mediumLabel E N (row v) ≤ (E : ℤ)+h
      else (E : ℤ)+h+3*t < mediumLabel E N (row v) ∧
        mediumLabel E N (row v) ≤ (N : ℤ)-E) at hm
    change (N : ℤ)-E < highLabel N (row v) at hb
    change highLabel N (row v) ≤ N at hb'
    have hv := lo v
    have hv' : row v ≤ E := hi v
    have hx : (E : ℤ)+h+3*t ≤ (N : ℤ)-E := by unfold N; omega
    unfold extra actualLabel
    generalize rotateSlot (signOf f (row v)) v.2 = j
    cases hmid : (layout (row v)).lower <;> fin_cases j <;>
      simp [rawLabel, hmid] at hm ⊢ <;> dsimp only [N] at hb hb' hm hx ⊢ <;> omega
  · intro v w he
    change rawLabel E N (row v) (rotateSlot (signOf f (row v)) v.2) =
      rawLabel E N (row w) (rotateSlot (signOf f (row w)) w.2) at he
    obtain ⟨hrw,hs⟩ := raw_label_inj ht hr hh hl (lo v) (hi v) (lo w) (hi w) _ _ he
    apply Prod.ext
    · apply Fin.ext
      exact Nat.add_right_cancel hrw
    · rw [hrw] at hs
      exact rotateSlot_inj _ hs
  · intro v w he
    rw [diffs v,diffs w] at he
    obtain ⟨hrow,hkind⟩ := extra_diff_inj ht hr hh hl (lo v) (hi v) (lo w) (hi w) hf _ _ he
    exact row_kind_inj v w hrow hkind
  · intro v w hv hw
    rw [absDiff] at hv hw
    obtain ⟨hvj,hvi⟩ := min_index ht hr hh hl (lo v) (hi v) _ hv
    obtain ⟨hwj,hwi⟩ := min_index ht hr hh hl (lo w) (hi w) _ hw
    exact row_kind_inj v w (hvj.trans hwj.symm) (hvi.trans hwi.symm)
  · intro v w hv hw
    rw [absDiff] at hv hw
    obtain ⟨hvj,hvi⟩ := max_index ht hr hh hl (lo v) (hi v) _ hv
    obtain ⟨hwj,hwi⟩ := max_index ht hr hh hl (lo w) (hi w) _ hw
    exact row_kind_inj v w (hvj.trans hwj.symm) (hvi.trans hwi.symm)

private theorem extend_gdl {t h r : ℕ} (ht : 4 ≤ t) (hr : r ≤ 1)
    (hh : h ≤ 3*t) (hl : 3*t+r ≤ h+3) (hold : CappedGDL t) :
    CappedGDL (t+(2*h-r)) := by
  classical
  let E := 2*h-r
  obtain ⟨lab,old⟩ := hold
  obtain ⟨extra,ebounds,einj,edinj,edbound,emin,emax⟩ := extra_labels ht hr hh hl
  let collide := ∃ v w, difference lab v = difference extra w
  let inner : TriangleVertices t → ℤ := fun v => (E : ℤ)+h +
    if collide then 3*(t : ℤ)+1-lab v else lab v
  have innerBounds (v : TriangleVertices t) :
      (E : ℤ)+h < inner v ∧ inner v ≤ (E : ℤ)+h+3*t := by
    have := old.bounds v
    unfold inner
    split <;> omega
  have innerInj : Function.Injective inner := by
    intro v w he
    apply old.label_inj
    unfold inner at he
    by_cases hc : collide <;> simp only [hc, if_true, if_false] at he <;> omega
  have innerDiff (v : TriangleVertices t) : difference inner v =
      if collide then -difference lab v else difference lab v := by
    unfold difference inner
    by_cases hc : collide <;> simp only [hc, if_true, if_false] <;> omega
  have innerAbs (v : TriangleVertices t) : |difference inner v| = |difference lab v| := by
    rw [innerDiff]
    split <;> simp
  have innerDiffInj : Function.Injective (difference inner) := by
    intro v w hc
    rw [innerDiff v,innerDiff w] at hc
    by_cases hc' : collide <;> simp only [hc', if_true, if_false] at hc
    · exact old.diff_inj (by omega)
    · exact old.diff_inj hc
  have equal_cap (v : TriangleVertices t) (w : TriangleVertices E)
      (he : |difference lab v| = |difference extra w|) :
      |difference lab v| = cap t ∧ |difference extra w| = cap t := by
    have h1 := old.diff_bound v
    have h2 := (edbound w).1
    omega
  have different (v : TriangleVertices t) (w : TriangleVertices E) :
      difference inner v ≠ difference extra w := by
    intro he
    by_cases hc : collide
    · obtain ⟨v₀,w₀,hc₀⟩ := hc
      obtain ⟨ha₀,hb₀⟩ := equal_cap v₀ w₀ (congrArg abs hc₀)
      obtain ⟨ha,hb⟩ := equal_cap v w (by rw [← innerAbs v, he])
      have hv := old.cap_unique v v₀ ha ha₀
      have hw := emin w w₀ hb hb₀
      subst v₀
      subst w₀
      rw [innerDiff, if_pos (show collide from ⟨v,w,hc₀⟩), hc₀] at he
      have hz : difference extra w = 0 := by omega
      rw [hz, abs_zero] at hb
      unfold cap at hb
      omega
    · rw [innerDiff, if_neg hc] at he
      exact hc ⟨v,w,he⟩
  let both : TriangleVertices (t+E) → ℤ := addLabels inner extra
  have left (i : Fin t) (j : Fin 3) : both (i.castAdd E,j) = inner (i,j) := by
    simp [both, addLabels]
  have right (i : Fin E) (j : Fin 3) : both (i.natAdd t,j) = extra (i,j) := by
    simp [both, addLabels]
  have leftDiff (i : Fin t) (j : Fin 3) : difference both (i.castAdd E,j) = difference inner (i,j) := by
    simp only [difference, left]
  have rightDiff (i : Fin E) (j : Fin 3) : difference both (i.natAdd t,j) = difference extra (i,j) := by
    simp only [difference, right]
  have hcN : cap t < cap (t+(2*h-r)) := by unfold cap; omega
  refine ⟨both, ⟨?_,?_,?_,?_,?_⟩⟩
  · rintro ⟨i,j⟩
    cases i using Fin.addCases with
    | left i =>
      rw [left]
      have := innerBounds (i,j)
      omega
    | right i =>
      rw [right]
      exact ⟨(ebounds (i,j)).1,(ebounds (i,j)).2.1⟩
  · rintro ⟨i,j⟩ ⟨k,l⟩
    cases i using Fin.addCases <;> cases k using Fin.addCases
    · intro he
      rw [left, left] at he
      have h := innerInj he
      cases h
      rfl
    · intro he
      rw [left, right] at he
      rename_i i k
      have h1 := innerBounds (i,j)
      have h2 := (ebounds (k,l)).2.2
      omega
    · intro he
      rw [left, right] at he
      rename_i i k
      have h1 := innerBounds (k,l)
      have h2 := (ebounds (i,j)).2.2
      omega
    · intro he
      simp only [right] at he
      have h := einj he
      cases h
      rfl
  · rintro ⟨i,j⟩ ⟨k,l⟩
    cases i using Fin.addCases <;> cases k using Fin.addCases
    · intro he
      rw [leftDiff, leftDiff] at he
      have h := innerDiffInj he
      cases h
      rfl
    · intro he
      rw [leftDiff, rightDiff] at he
      exact (different _ _ he).elim
    · intro he
      rw [leftDiff, rightDiff] at he
      exact (different _ _ he.symm).elim
    · intro he
      simp only [rightDiff] at he
      have h := edinj he
      cases h
      rfl
  · rintro ⟨i,j⟩
    cases i using Fin.addCases with
    | left i =>
      rw [leftDiff, innerAbs]
      exact (old.diff_bound _).trans hcN.le
    | right i =>
      rw [rightDiff]
      exact (edbound _).2
  · have le (v : TriangleVertices t) : |difference inner v| ≤ cap t := by
      rw [innerAbs]
      exact old.diff_bound _
    rintro ⟨i,j⟩ ⟨k,l⟩
    cases i using Fin.addCases with
    | left i =>
      rw [leftDiff]
      intro hi _
      exact (hcN.not_ge (hi.symm.le.trans (le (i,j)))).elim
    | right i =>
      cases k using Fin.addCases with
      | left k =>
        rw [leftDiff]
        intro _ hk
        exact (hcN.not_ge (hk.symm.le.trans (le (k,l)))).elim
      | right k =>
        simp only [rightDiff]
        intro hi hk
        have h := emax (i,j) (k,l) hi hk
        cases h
        rfl

private def tableLabel {n : ℕ} (row : Array ℕ) (v : TriangleVertices n) : ℤ :=
  row[(finProdFinEquiv v).val]!

private def edgeCode (limit d : ℤ) : ℤ := if |d| = limit then 0 else d

private theorem certified {n : ℕ} (row : Array ℕ)
    (hbound : (List.ofFn (tableLabel row ∘ (finProdFinEquiv (m := n) (n := 3)).symm)).all
      (fun x => decide (1 ≤ x ∧ x ≤ 3*(n : ℤ))) = true)
    (hlabel : (List.ofFn (tableLabel row ∘ (finProdFinEquiv (m := n) (n := 3)).symm)).Nodup)
    (hcap : (List.ofFn (difference (tableLabel row) ∘ (finProdFinEquiv (m := n) (n := 3)).symm)).all
      (fun d => decide (|d| ≤ cap n)) = true)
    (hcode : (List.ofFn (edgeCode (cap n) ∘ difference (tableLabel row) ∘
      (finProdFinEquiv (m := n) (n := 3)).symm)).Nodup) : CappedGDL n := by
  have hu : Function.Injective (edgeCode (cap n) ∘ difference (tableLabel row)) :=
    ((finProdFinEquiv (m := n) (n := 3)).symm.injective_comp _).mp (List.nodup_ofFn.mp hcode)
  refine ⟨tableLabel row, ⟨?_,?_,?_,?_,?_⟩⟩
  · intro v
    simp only [List.all_eq_true, List.forall_mem_ofFn_iff, Function.comp_apply, decide_eq_true_eq] at hbound
    simpa using hbound (finProdFinEquiv v)
  · exact ((finProdFinEquiv (m := n) (n := 3)).symm.injective_comp _).mp (List.nodup_ofFn.mp hlabel)
  · intro v w he
    exact hu (congrArg (edgeCode (cap n)) he)
  · intro v
    simp only [List.all_eq_true, List.forall_mem_ofFn_iff, Function.comp_apply, decide_eq_true_eq] at hcap
    simpa using hcap (finProdFinEquiv v)
  · intro v w hv hw
    apply hu
    simp [edgeCode,hv,hw]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_4 : CappedGDL 4 :=
  certified #[5, 7, 12, 8, 4, 10, 11, 3, 2, 9, 6, 1] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_5 : CappedGDL 5 :=
  certified #[11, 14, 6, 15, 4, 8, 7, 5, 1, 3, 12, 13, 10, 9, 2] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_6 : CappedGDL 6 :=
  certified #[17, 11, 4, 14, 15, 7, 5, 10, 8, 18, 13, 9, 2, 1, 12, 3, 6, 16] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_7 : CappedGDL 7 :=
  certified #[12, 18, 16, 6, 10, 1, 11, 13, 14, 15, 5, 21, 7, 19, 4, 20, 8, 3, 9, 2, 17] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_8 : CappedGDL 8 :=
  certified #[20, 21, 7, 11, 18, 1, 2, 10, 5, 13, 19, 15, 22, 14, 3, 4, 6, 17, 8, 24, 23, 16, 9, 12] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_9 : CappedGDL 9 :=
  certified #[19, 7, 24, 22, 8, 26, 17, 25, 2, 1, 13, 14, 11, 3, 12, 20, 18, 15, 21, 23, 5, 16, 6, 9, 4, 27, 10] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_10 : CappedGDL 10 :=
  certified #[9, 28, 10, 24, 27, 16, 3, 18, 8, 2, 26, 4, 13, 15, 19, 14, 11, 23, 1, 21, 22, 29, 5, 12, 30, 7, 17, 6, 20, 25] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_11 : CappedGDL 11 :=
  certified #[10, 4, 25, 26, 7, 3, 8, 14, 21, 16, 15, 33, 17, 29, 19, 2, 32, 11, 31, 6, 20, 18, 23, 9, 12, 22, 24, 28, 5, 13, 27, 30, 1] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_12 : CappedGDL 12 :=
  certified #[35, 6, 14, 8, 13, 16, 24, 10, 27, 21, 1, 28, 22, 31, 7, 30, 11, 36, 18, 5, 23, 17, 19, 4, 26, 33, 12, 15, 34, 9, 32, 20, 2, 29, 3, 25] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_13 : CappedGDL 13 :=
  certified #[32, 4, 29, 6, 27, 13, 36, 2, 30, 33, 31, 16, 24, 25, 20, 15, 17, 39, 21, 9, 22, 3, 34, 23, 11, 35, 14, 38, 5, 19, 12, 8, 37, 10, 1, 28, 26, 7, 18] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_14 : CappedGDL 14 :=
  certified #[20, 1, 31, 12, 4, 42, 9, 30, 37, 6, 21, 7, 3, 36, 27, 19, 17, 35, 39, 13, 22, 11, 33, 8, 16, 40, 2, 18, 23, 25, 26, 14, 10, 34, 38, 28, 5, 15, 41, 32, 29, 24] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_15 : CappedGDL 15 :=
  certified #[18, 10, 43, 23, 22, 42, 26, 16, 33, 8, 39, 30, 44, 24, 37, 14, 17, 45, 9, 4, 12, 38, 1, 6, 35, 36, 19, 29, 13, 15, 2, 41, 28, 11, 20, 32, 40, 25, 21, 27, 31, 3, 7, 5, 34] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_16 : CappedGDL 16 :=
  certified #[11, 43, 20, 4, 45, 33, 2, 28, 29, 19, 42, 10, 12, 1, 40, 6, 25, 30, 3, 41, 36, 38, 23, 17, 9, 26, 16, 14, 47, 27, 15, 39, 8, 21, 13, 35, 44, 46, 24, 32, 7, 34, 18, 22, 37, 5, 48, 31] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_17 : CappedGDL 17 :=
  certified #[2, 27, 42, 44, 3, 37, 43, 11, 39, 7, 30, 24, 26, 36, 17, 45, 46, 23, 22, 21, 34, 14, 5, 29, 8, 51, 41, 15, 4, 49, 1, 28, 48, 10, 13, 31, 38, 40, 12, 35, 19, 16, 33, 9, 47, 25, 20, 50, 6, 18, 32] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_18 : CappedGDL 18 :=
  certified #[17, 34, 12, 30, 4, 41, 52, 48, 18, 2, 35, 16, 53, 7, 32, 38, 11, 22, 1, 33, 26, 29, 20, 19, 8, 23, 36, 37, 27, 50, 39, 3, 45, 24, 43, 40, 15, 51, 14, 25, 49, 5, 42, 13, 44, 10, 54, 31, 21, 47, 9, 46, 6, 28] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_19 : CappedGDL 19 :=
  certified #[24, 43, 4, 39, 20, 11, 45, 5, 16, 34, 44, 38, 57, 8, 7, 25, 30, 2, 36, 40, 15, 13, 3, 46, 23, 55, 52, 21, 47, 33, 49, 56, 19, 42, 35, 41, 29, 14, 27, 10, 18, 32, 51, 28, 26, 1, 50, 12, 48, 6, 9, 22, 31, 53, 17, 54, 37] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_20 : CappedGDL 20 :=
  certified #[45, 20, 48, 13, 27, 54, 51, 15, 30, 59, 35, 23, 60, 8, 21, 5, 42, 7, 32, 14, 40, 55, 24, 1, 58, 37, 38, 57, 50, 4, 52, 56, 18, 33, 19, 22, 17, 11, 49, 39, 41, 31, 16, 47, 36, 10, 34, 25, 29, 3, 46, 9, 44, 2, 28, 6, 12, 43, 53, 26] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem certified_21 : CappedGDL 21 :=
  certified #[31, 44, 26, 42, 34, 19, 61, 23, 30, 9, 43, 52, 40, 33, 41, 59, 1, 48, 55, 25, 29, 38, 54, 18, 8, 6, 39, 28, 12, 50, 20, 45, 46, 36, 32, 4, 2, 5, 57, 3, 63, 13, 53, 16, 35, 22, 11, 51, 62, 27, 21, 56, 17, 14, 7, 58, 49, 60, 37, 24, 47, 15, 10] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem base_cases (n : ℕ) (hn : 4 ≤ n) (hm : n ≤ 21) : CappedGDL n := by
  interval_cases n
  · exact certified_4
  · exact certified_5
  · exact certified_6
  · exact certified_7
  · exact certified_8
  · exact certified_9
  · exact certified_10
  · exact certified_11
  · exact certified_12
  · exact certified_13
  · exact certified_14
  · exact certified_15
  · exact certified_16
  · exact certified_17
  · exact certified_18
  · exact certified_19
  · exact certified_20
  · exact certified_21

private theorem all_capped (n : ℕ) (hn : 4 ≤ n) : CappedGDL n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n ≤ 21
    · exact base_cases n hn hsmall
    let t := (n+6)/7
    let k := 7*t-n
    let r := k%2
    let h := 3*t-k/2
    have ht₁ : 4 ≤ t := by dsimp [t]; omega
    have ht₂ : t < n := by dsimp [t]; omega
    have hk : k ≤ 6 := by dsimp [k,t]; omega
    have hr : r ≤ 1 := by dsimp [r]; omega
    have hh₁ : h ≤ 3*t := Nat.sub_le _ _
    have hh₂ : 3*t+r ≤ h+3 := by dsimp [r,h]; omega
    have heq : n = t+(2*h-r) := by dsimp [r,h,k,t]; omega
    rw [heq]
    exact extend_gdl ht₁ hr hh₁ hh₂ (ih t ht₂ ht₁)

open OMA.S_arxiv_1908_11300

private def asProduct (n : ℕ) : Vert (List.replicate n 3) ≃ TriangleVertices n :=
  (Equiv.sigmaEquivProdOfEquiv fun i : Fin (List.replicate n 3).length =>
    finCongr (show (List.replicate n 3)[i] = 3 by simp)).trans
      ((finCongr (by simp)).prodCongr (Equiv.refl _))

private theorem asProduct_next {n : ℕ} (v : Vert (List.replicate n 3)) :
    asProduct n (next v) = ((asProduct n v).1, finRotate 3 (asProduct n v).2) := by
  obtain ⟨i,j⟩ := v
  let eq : (List.replicate n 3)[i] = 3 := by simp
  change (finCongr (by simp : (List.replicate n 3).length = n) i,
    finCongr eq (finRotate _ j)) = (_, finRotate 3 (finCongr eq j))
  have commute {m k : ℕ} (h : m = k) (x : Fin m) :
      finCongr h (finRotate m x) = finRotate k (finCongr h x) := by subst k; rfl
  rw [commute]
  rfl

private theorem capped_hasGDL {n : ℕ} (hn : CappedGDL n) : HasGDL (List.replicate n 3) := by
  obtain ⟨lab,h⟩ := hn
  have hcard : Fintype.card (Vert (List.replicate n 3)) = 3*n := by
    rw [Fintype.card_congr (asProduct n)]
    simp [TriangleVertices, Nat.mul_comm]
  have normalize (v : TriangleVertices n) : (((lab v-1).toNat : ℕ) : ℤ) = lab v-1 :=
    Int.toNat_of_nonneg (by have := (h.bounds v).1; omega)
  let f (v : Vert (List.replicate n 3)) : Fin (Fintype.card (Vert (List.replicate n 3))) :=
    ⟨(lab (asProduct n v)-1).toNat, by
      rw [hcard]
      have := (h.bounds (asProduct n v)).2
      have hn := normalize (asProduct n v)
      omega⟩
  have finj : Function.Injective f := by
    intro v w he
    apply (asProduct n).injective
    apply h.label_inj
    have eqNat : (lab (asProduct n v)-1).toNat = (lab (asProduct n w)-1).toNat := congrArg Fin.val he
    have hv := normalize (asProduct n v)
    have hw := normalize (asProduct n w)
    omega
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨finj,by simp⟩)
  refine ⟨e,?_⟩
  intro v w he
  apply (asProduct n).injective
  apply h.diff_inj
  change (((lab (asProduct n (next v))-1).toNat : ℕ) : ℤ) -
      (lab (asProduct n v)-1).toNat = (((lab (asProduct n (next w))-1).toNat : ℕ) : ℤ) -
        (lab (asProduct n w)-1).toNat at he
  simp only [normalize, asProduct_next] at he
  unfold difference
  omega

end TriangleInduction

theorem OMA.solution : OMA.R_arxiv_1908_11300_R1_H1_R1.H1 := by
  intro n hn
  exact TriangleInduction.capped_hasGDL (TriangleInduction.all_capped n (by omega))
