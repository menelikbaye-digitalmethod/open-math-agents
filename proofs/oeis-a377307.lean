import OMAStatements.S_oeis_a377307

open Finset Relation

namespace OMA.S_oeis_a377307

private abbrev State := ℤ → ℕ

private def zMove (a b : State) : Prop :=
  ∃ s t : ℤ, 0 < a s ∧ 0 < a t ∧
    (t = s + (a s : ℤ) ∨ s = t + (a s : ℤ)) ∧ b s = 0 ∧
    b t = a t + a s ∧ ∀ i, i ≠ s → i ≠ t → b i = a i

private abbrev Reaches := ReflTransGen zMove

private def pile (s : ℤ) (k : ℕ) : State := fun j => if j = s then k else 0

private def segment (s : ℤ) (k : ℕ) : State :=
  fun j => if s ≤ j ∧ j < s + (k : ℤ) then 1 else 0

private def singles (s : Finset ℤ) : State := fun j => if j ∈ s then 1 else 0

private theorem split_segment (s : ℤ) (m n : ℕ) :
    segment s (m+n) = segment s m + segment (s+(m:ℤ)) n := by
  funext j
  simp only [segment, Pi.add_apply, Nat.cast_add]
  split_ifs <;> omega

private theorem segment_one (s : ℤ) : segment s 1 = pile s 1 := by
  funext j
  simp only [segment, pile, Nat.cast_one]
  split_ifs <;> omega

private theorem not_create {a b : State} (h : zMove a b) :
    ∀ i, a i = 0 → b i = 0 := by
  obtain ⟨s, t, hs, ht, _, _, _, he⟩ := h
  intro i hi
  exact he i (by intro h; subst i; omega) (by intro h; subst i; omega) |>.trans hi

private theorem support_reaches {a b : State} (h : Reaches a b) :
    ∀ i, a i = 0 → b i = 0 := by
  induction h with
  | refl => exact fun _ h => h
  | tail _ hz ih => exact fun i h => not_create hz i (ih i h)

private theorem add_move {a b c : State} (h : zMove a b)
    (sep : ∀ i, a i = 0 ∨ c i = 0) :
    zMove (a+c) (b+c) := by
  obtain ⟨s,t,hs,ht,hd,hbs,hbt,others⟩ := h
  have hcs : c s = 0 := (sep s).resolve_left (ne_of_gt hs)
  have hct : c t = 0 := (sep t).resolve_left (ne_of_gt ht)
  refine ⟨s,t,?_,?_,?_,?_,?_,fun i his hit => ?_⟩
  · simpa [hcs] using hs
  · simpa [hct] using ht
  · simpa [hcs] using hd
  · simp [hcs,hbs]
  · simp [hcs,hct,hbt]
  · simp [others i his hit]

private theorem add_frame {a b c : State} (h : Reaches a b)
    (sep : ∀ i, a i = 0 ∨ c i = 0) : Reaches (a+c) (b+c) := by
  induction h with
  | refl => exact .refl
  | tail hab hbc ih =>
    exact ih.tail (add_move hbc (fun i => (sep i).imp_left (support_reaches hab i)))

private theorem merge {s t : ℤ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hd : t = s + (a:ℤ) ∨ s = t + (a:ℤ)) :
    Reaches (pile s a + pile t b) (pile t (b+a)) := by
  have hne : s ≠ t := by omega
  apply ReflTransGen.single
  refine ⟨s,t,?_,?_,?_,?_,?_,?_⟩
  · simpa [pile,hne] using ha
  · simpa [pile,Ne.symm hne] using hb
  · simpa [pile,hne] using hd
  · simp [pile,hne]
  · simp [pile,hne,Ne.symm hne]
  · intro i his hit
    simp [pile,his,hit]

private theorem endpoint_segments (n : ℕ) (hn : 0 < n) (s : ℤ) :
    Reaches (segment s n) (pile s n) ∧
    Reaches (segment s n) (pile (s+(n:ℤ)-1) n) := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    by_cases h0 : n = 0
    · subst n
      rw [segment_one]
      have he : s+((0+1 : ℕ):ℤ)-1 = s := by norm_num
      rw [he]
      exact ⟨.refl,.refl⟩
    have hp : 0 < n := Nat.pos_of_ne_zero h0
    have left : Reaches (segment s (n+1)) (pile s (n+1)) := by
      rw [show n+1 = 1+n by omega, split_segment, segment_one]
      have path := (ih hp (s+1)).2
      have framed := add_frame (c := pile s 1) path (by
        intro j
        simp only [segment,pile]
        split_ifs <;> omega)
      have hcoord : s+1+(n:ℤ)-1 = s+(n:ℤ) := by omega
      rw [hcoord] at framed
      refine (by simpa [add_comm] using framed.trans (merge hp (by decide) (Or.inr rfl)))
    refine ⟨left, ?_⟩
    have hcoord : s+((n+1 : ℕ):ℤ)-1 = s+(n:ℤ) := by omega
    rw [hcoord, split_segment, segment_one]
    have framed := add_frame (c := pile (s+(n:ℤ)) 1) (ih hp s).1 (by
      intro j
      simp only [segment,pile]
      split_ifs <;> omega)
    exact framed.trans (merge hp (by decide) (Or.inl rfl)) |>.trans
      (by rw [show 1+n = n+1 by omega])

private theorem segment_to_position (s t : ℤ) (k : ℕ) (hs : s ≤ t)
    (ht : t < s+(k:ℤ)) : Reaches (segment s k) (pile t k) := by
  let m := (t-s).toNat
  have hm : (m:ℤ) = t-s := Int.toNat_of_nonneg (by omega)
  have hsplit : s+(m:ℤ) = t := by omega
  have hmk : m < k := by omega
  have htail : 0 < k-m := by omega
  by_cases h0 : m = 0
  · have he : t = s := by omega
    rw [he]
    exact (endpoint_segments k (by omega) s).1
  have hml : 0 < m := Nat.pos_of_ne_zero h0
  have hsum : m+(k-m) = k := by omega
  have h1 := split_segment s m (k-m)
  rw [hsum, hsplit] at h1
  rw [h1]
  have left := add_frame (c := segment t (k-m)) (endpoint_segments m hml s).1 (by
    intro j
    simp only [segment]
    split_ifs <;> omega)
  have right := add_frame (c := pile s m) (endpoint_segments (k-m) htail t).1 (by
    intro j
    simp only [segment,pile]
    split_ifs <;> omega)
  have hright : Reaches (pile s m + segment t (k-m)) (pile s m + pile t (k-m)) := by
    simpa only [add_comm] using right
  have finish := merge hml htail (Or.inl hsplit.symm)
  rw [show (k-m)+m = k by omega] at finish
  exact left.trans (hright.trans finish)

/-- Absorb a single frog on the far side of the gap, then gather all
used reservoir cells into one stack at the new left endpoint. -/
private theorem absorb (B : ℤ) (w L : ℕ) (hw : 0 < w) (hL : 2 ≤ L) :
    let d := w+L
    let y := B-(d:ℤ)-3
    Reaches (segment y (d+3) + pile B w + pile (B+(d:ℤ)) 1)
      (pile y (w+(d+3)+1)) := by
  let d := w+L
  let y := B-(d:ℤ)-3
  let x := B+(d:ℤ)
  let u := B-(L:ℤ)-1
  let v := B-(L:ℤ)
  let a := B-1
  let tail := segment (y+1) (w+1)
  have dx : 0 < d := by dsimp [d]; omega
  have huv : u ≤ v ∧ v < u+(L:ℤ) := by dsimp [u,v]; omega
  have hsplit : segment y (d+3) =
      segment u L + pile a 1 + pile y 1 + tail := by
    have hlen : d+3 = (w+2)+L+1 := by dsimp [d]; omega
    have hend : y+(((w+2)+L:ℕ):ℤ) = a := by dsimp [y,d,a]; omega
    have hstart : y+((w+2:ℕ):ℤ) = u := by dsimp [y,d,u]; omega
    rw [hlen, split_segment, hend, segment_one, split_segment, hstart,
      show w+2 = 1+(w+1) by omega, split_segment, segment_one, Nat.cast_one]
    dsimp [tail]
    ac_rfl
  have gather := segment_to_position u v L huv.1 huv.2
  have toFront : Reaches (segment u L + pile B w) (pile B d) := by
    have h := add_frame (c := pile B w) gather (by
      intro j
      simp only [segment,pile]
      dsimp [u]
      split_ifs <;> omega)
    exact h.trans (merge (by omega : 0 < L) hw (Or.inl (by dsimp [v]; omega)))
  have toOuter : Reaches (segment u L + pile B w + pile x 1) (pile x (1+d)) := by
    have h := add_frame (c := pile x 1) toFront (by
      intro j
      simp only [Pi.add_apply,segment,pile]
      dsimp [u,x,d]
      split_ifs <;> omega)
    exact h.trans (merge dx (by decide) (Or.inl rfl))
  have toAnchor : Reaches (segment u L + pile B w + pile x 1 + pile a 1)
      (pile a (d+2)) := by
    have h := add_frame (c := pile a 1) toOuter (by
      intro j
      simp only [Pi.add_apply,segment,pile]
      dsimp [u,x,d,a]
      split_ifs <;> omega)
    have back : x = a+((1+d:ℕ):ℤ) := by dsimp [x,a]; omega
    have h' := merge (b := 1) (show 0 < 1+d by omega) (by decide) (Or.inr back)
    rw [show 1+(1+d) = d+2 by omega] at h'
    exact h.trans h'
  have toLeft : Reaches (segment u L + pile B w + pile x 1 + pile a 1 + pile y 1)
      (pile y (d+3)) := by
    have h := add_frame (c := pile y 1) toAnchor (by
      intro j
      simp only [Pi.add_apply,segment,pile]
      dsimp [u,x,d,a,y]
      split_ifs <;> omega)
    have back : a = y+((d+2:ℕ):ℤ) := by dsimp [a,y]; omega
    have h' := merge (b := 1) (show 0 < d+2 by omega) (by decide) (Or.inr back)
    rw [show 1+(d+2) = d+3 by omega] at h'
    exact h.trans h'
  have h := add_frame (c := tail) toLeft (by
    intro j
    simp only [Pi.add_apply,segment,pile,tail]
    dsimp [u,x,d,a,y]
    split_ifs <;> omega)
  have tailPath : Reaches tail (pile (y+((w+1:ℕ):ℤ)) (w+1)) := by
    unfold tail
    have h := (endpoint_segments (w+1) (by omega) (y+1)).2
    rw [show y+1+((w+1:ℕ):ℤ)-1 = y+((w+1:ℕ):ℤ) by omega] at h
    exact h
  have ht := add_frame (c := pile y (d+3)) tailPath (by
    intro j
    simp only [tail,segment,pile]
    split_ifs <;> omega)
  have final := merge (b := d+3) (show 0 < w+1 by omega) (by omega)
    (Or.inr (rfl : y+((w+1:ℕ):ℤ) = y+((w+1:ℕ):ℤ)))
  rw [show d+3+(w+1) = w+(d+3)+1 by omega] at final
  have fromInitial : segment y (d+3) + pile B w + pile x 1 =
      segment u L + pile B w + pile x 1 + pile a 1 + pile y 1 + tail := by
    rw [hsplit]
    ac_rfl
  change Reaches (segment y (d+3) + pile B w + pile x 1) _
  rw [fromInitial]
  exact h.trans ((by simpa only [add_comm] using ht : Reaches (pile y (d+3) + tail) _).trans final)

private theorem singles_insert {s : Finset ℤ} {x : ℤ} (hx : x ∉ s) :
    singles (insert x s) = pile x 1 + singles s := by
  funext j
  by_cases he : j = x
  · subst j
    simp [singles,pile,hx]
  · simp [singles,pile,he]

private theorem gather_far (s : Finset ℤ) :
    ∀ (B : ℤ) (w : ℕ), 0 < w → (∀ x ∈ s, B+(w:ℤ)+1 < x) →
    ∃ lo ≤ B, Reaches (segment lo (B-lo).toNat + pile B w + singles s)
      (pile lo (w+(B-lo).toNat+s.card)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro B w hw hgap
    by_cases hne : s.Nonempty
    · let x := s.min' hne
      have hx : x ∈ s := s.min'_mem hne
      let rest := s.erase x
      have restAfter (z) (hz : z ∈ rest) : x < z :=
        lt_of_le_of_ne (s.min'_le _ (mem_of_mem_erase hz)) (Ne.symm (ne_of_mem_erase hz))
      let d : ℕ := (x-B).toNat
      let L : ℕ := d-w
      have hxd : x = B+(d:ℤ) := by
        have := hgap x hx
        have hd : (d:ℤ) = x-B := Int.toNat_of_nonneg (by omega)
        omega
      have hl : 2 ≤ L := by
        have := hgap x hx
        dsimp [L]
        omega
      have hdl : w+L = d := by dsimp [L]; omega
      let y := B-(d:ℤ)-3
      let w' := w+(d+3)+1
      have hmove : Reaches (segment y (d+3) + pile B w + pile x 1) (pile y w') := by
        have h := absorb B w L hw hl
        dsimp only at h
        rw [hdl, ← hxd] at h
        exact h
      have hwithRest := add_frame (c := singles rest) hmove (by
        intro j
        by_cases hj : j ∈ rest
        · have ha := restAfter j hj
          have hb : B < x := by omega
          simp only [Pi.add_apply,segment,pile]
          have he : ¬ (y ≤ j ∧ j < y + ((d+3:ℕ):ℤ)) := by dsimp [y]; omega
          simp only [he, show j ≠ B by omega, show j ≠ x by omega, if_false, Nat.zero_add,
            true_or]
        · exact Or.inr (if_neg hj))
      have hsRest : rest ⊂ s := erase_ssubset hx
      have hw' : 0 < w' := by dsimp [w']; omega
      have front : y+(w':ℤ) = B+(w:ℤ)+1 := by dsimp [y,w']; omega
      obtain ⟨lo, hlo, hfinish⟩ := ih rest hsRest y w' hw' (by
        intro z hz
        rw [front]
        have h₁ := hgap x hx
        have h₂ := restAfter z hz
        omega)
      have hprefix : (lo ≤ y) := hlo
      have hbl : lo ≤ B := by dsimp [y] at hlo; omega
      have len : (B-lo).toNat = (y-lo).toNat+(d+3) := by
        have h1 := Int.toNat_of_nonneg (show 0 ≤ B-lo by omega)
        have h2 := Int.toNat_of_nonneg (show 0 ≤ y-lo by omega)
        dsimp [y] at h2
        omega
      have hsep : ∀ j, (segment y (d+3) + pile B w + pile x 1 + singles rest) j = 0 ∨
          segment lo (y-lo).toNat j = 0 := by
        intro j
        have he := Int.toNat_of_nonneg (show 0 ≤ y-lo by omega)
        by_cases hj : j < y
        · have hyB : y < B := by dsimp [y]; omega
          have hyx : y < x := by omega
          have hmem : j ∉ rest := fun h => by have := restAfter j h; omega
          left
          simp [segment,pile,singles,show ¬ y ≤ j by omega,show j ≠ B by omega,
            show j ≠ x by omega,hmem]
        · right
          simp only [segment,he,show ¬ j < lo + (y-lo) by omega, and_false, if_false]
      have path := add_frame hwithRest hsep
      have init : segment lo (B-lo).toNat + pile B w + singles s =
          segment y (d+3) + pile B w + pile x 1 + singles rest + segment lo (y-lo).toNat := by
        have he := Int.toNat_of_nonneg (show 0 ≤ y-lo by omega)
        have hsEq : singles s = pile x 1 + singles rest := by
          simpa only [rest,insert_erase hx] using singles_insert (notMem_erase x s)
        rw [len, split_segment, he, show lo+(y-lo) = y by omega, hsEq]
        ac_rfl
      have restart : pile y w' + singles rest + segment lo (y-lo).toNat =
          segment lo (y-lo).toNat + pile y w' + singles rest := by ac_rfl
      have cardRest : rest.card+1 = s.card := card_erase_add_one hx
      have total : w'+(y-lo).toNat+rest.card = w+(B-lo).toNat+s.card := by
        dsimp [w']
        omega
      rw [total] at hfinish
      exact ⟨lo, hbl, by rw [init]; exact path.trans (by rwa [restart])⟩
    · have hs : s = ∅ := not_nonempty_iff_eq_empty.mp hne
      subst s
      refine ⟨B, le_rfl, ?_⟩
      have h0 : segment B 0 = 0 := by funext j; simp [segment]
      have h1 : singles ∅ = 0 := by funext j; simp [singles]
      simp only [sub_self, Int.toNat_zero, h0, zero_add, h1, add_zero, card_empty]
      exact .refl


private def jump (z : State) (s t : ℤ) : State :=
  fun i => if i = s then 0 else if i = t then z t + z s else z i

private theorem jump_valid (z : State) (s t : ℤ) (hs : 0 < z s) (ht : 0 < z t)
    (hd : t = s + (z s:ℤ) ∨ s = t + (z s:ℤ)) : zMove z (jump z s t) := by
  have hne : t ≠ s := by omega
  exact ⟨s,t,hs,ht,hd,by simp [jump],by simp [jump,hne],
    fun i his hit => by simp [jump,his,hit]⟩

private theorem bootstrap_one : Reaches (segment (-12) 12 + pile 1 1) (pile (-12) 13) := by
  let z0 := segment (-12) 12 + pile 1 1
  let z1 := jump z0 (-11) (-12)
  let z2 := jump z1 (-10) (-9)
  let z3 := jump z2 (-8) (-9)
  let z4 := jump z3 (-9) (-12)
  let z5 := jump z4 (-7) (-6)
  let z6 := jump z5 (-5) (-6)
  let z7 := jump z6 (-6) (-3)
  let z8 := jump z7 (-3) (1)
  let z9 := jump z8 (-1) (-2)
  let z10 := jump z9 (-2) (-4)
  let z11 := jump z10 (1) (-4)
  let z12 := jump z11 (-4) (-12)
  have h : Reaches z0 z12 := by
    exact ReflTransGen.refl
      |>.tail (jump_valid z0 (-11) (-12) (by decide) (by decide) (by decide))
      |>.tail (jump_valid z1 (-10) (-9) (by decide) (by decide) (by decide))
      |>.tail (jump_valid z2 (-8) (-9) (by decide) (by decide) (by decide))
      |>.tail (jump_valid z3 (-9) (-12) (by decide) (by decide) (by decide))
      |>.tail (jump_valid z4 (-7) (-6) (by decide) (by decide) (by decide))
      |>.tail (jump_valid z5 (-5) (-6) (by decide) (by decide) (by decide))
      |>.tail (jump_valid z6 (-6) (-3) (by decide) (by decide) (by decide))
      |>.tail (jump_valid z7 (-3) (1) (by decide) (by decide) (by decide))
      |>.tail (jump_valid z8 (-1) (-2) (by decide) (by decide) (by decide))
      |>.tail (jump_valid z9 (-2) (-4) (by decide) (by decide) (by decide))
      |>.tail (jump_valid z10 (1) (-4) (by decide) (by decide) (by decide))
      |>.tail (jump_valid z11 (-4) (-12) (by decide) (by decide) (by decide))
  have he : z12 = pile (-12) 13 := by
    funext j
    by_cases hj : -12 ≤ j ∧ j ≤ 1
    · obtain ⟨hl,hu⟩ := hj
      interval_cases j <;> decide
    · have hz : z0 j = 0 := by
        have h2 : j ≠ 1 := by omega
        simp only [z0,Pi.add_apply,segment,pile,h2,if_false,Nat.add_zero]
        split_ifs <;> omega
      rw [support_reaches h j hz]
      simp [pile,show j ≠ -12 by omega]
  exact he ▸ h

private theorem bootstrap (m : ℕ) :
    ∃ (B : ℤ) (w : ℕ), B < 0 ∧ 0 < w ∧ B+(w:ℤ) = m ∧
      Reaches (segment B (-B).toNat + segment 1 m) (pile B w) := by
  by_cases hm : m = 0
  · subst m
    refine ⟨-1, 1, by decide, by decide, by decide, ?_⟩
    have h0 : segment 1 0 = 0 := by funext j; simp [segment]
    change Reaches (segment (-1) 1 + segment 1 0) _
    rw [h0, add_zero, segment_one]
  by_cases hm1 : m = 1
  · subst m
    refine ⟨-12, 13, by decide, by decide, by decide, ?_⟩
    rw [segment_one]
    exact bootstrap_one
  have hm2 : 2 ≤ m := by omega
  let B : ℤ := 1-(m:ℤ)
  let w : ℕ := 2*m-1
  have hB : B < 0 := by dsimp [B]; omega
  have hw : 0 < w := by dsimp [w]; omega
  have hsum : B+(w:ℤ) = m := by dsimp [B,w]; omega
  refine ⟨B,w,hB,hw,hsum,?_⟩
  let tail := segment (B+1) (m-2)
  have plen : (-B).toNat = 1+(m-2) := by dsimp [B]; omega
  have split : segment B (-B).toNat = pile B 1 + tail := by
    rw [plen, split_segment, segment_one, Nat.cast_one]
  have h := add_frame (c := pile B 1) (endpoint_segments m (by omega) 1).1 (by
    intro j
    simp only [segment,pile]
    split_ifs <;> omega)
  have hmB : (1:ℤ) = B+(m:ℤ) := by dsimp [B]; omega
  have hmerge : Reaches (segment 1 m + pile B 1) (pile B (1+m)) :=
    h.trans (merge (by omega) (by decide) (Or.inr hmB))
  have path := add_frame (c := tail) hmerge (by
    intro j
    simp only [tail,Pi.add_apply,segment,pile]
    dsimp [B]
    split_ifs <;> omega)
  have initial : segment B (-B).toNat + segment 1 m = segment 1 m + pile B 1 + tail := by
    rw [split]
    ac_rfl
  rw [initial]
  apply path.trans
  by_cases hlen : m-2 = 0
  · have h0 : tail = 0 := by
      rw [show tail = segment (B+1) (m-2) from rfl, hlen]
      funext j
      simp [segment]
    rw [h0,add_zero,show 1+m=w by dsimp [w]; omega]
  have hpos : 0 < m-2 := Nat.pos_of_ne_zero hlen
  have ht := add_frame (c := pile B (1+m))
    (endpoint_segments (m-2) hpos (B+1)).2 (by
      intro j
      simp only [segment,pile]
      split_ifs <;> omega)
  have htip : B+1+((m-2:ℕ):ℤ)-1 = B+((m-2:ℕ):ℤ) := by omega
  rw [htip] at ht
  have hfinal := merge (b := 1+m) hpos (by omega) (Or.inr
    (rfl : B+((m-2:ℕ):ℤ) = B+((m-2:ℕ):ℤ)))
  rw [show 1+m+(m-2) = w by dsimp [w]; omega] at hfinal
  rw [add_comm]
  exact ht.trans hfinal

private theorem split_original (s : Finset ℤ) (pos : ∀ x ∈ s, 0 < x) :
    ∃ (m : ℕ) (rest : Finset ℤ), (∀ z ∈ rest, (m:ℤ)+1 < z) ∧
      singles s = segment 1 m + singles rest := by
  classical
  have hole : ∃ m : ℕ, (m:ℤ)+1 ∉ s := by
    refine ⟨s.sup Int.toNat, fun h => ?_⟩
    have hp := le_sup (f := Int.toNat) h
    omega
  let m := Nat.find hole
  let rest := s.filter (fun z => (m:ℤ)+1 < z)
  refine ⟨m,rest,fun z hz => (mem_filter.mp hz).2,?_⟩
  have missing : (m:ℤ)+1 ∉ s := Nat.find_spec hole
  have initial (j : ℤ) (h1 : 1 ≤ j) (h2 : j < 1+(m:ℤ)) : j ∈ s := by
    have he : (((j-1).toNat : ℕ):ℤ)+1 = j := by omega
    have hlt : (j-1).toNat < m := by omega
    have h := Nat.find_min hole hlt
    rw [he] at h
    exact not_not.mp h
  funext j
  by_cases hj : j ∈ s
  · have hp := pos j hj
    have hne : j ≠ (m:ℤ)+1 := fun e => missing (e ▸ hj)
    simp only [singles,segment,Pi.add_apply,hj,if_true,rest,mem_filter,true_and]
    split_ifs <;> omega
  · have hlow : ¬ (1 ≤ j ∧ j < 1+(m:ℤ)) := fun h => hj (initial j h.1 h.2)
    simp only [singles,segment,Pi.add_apply,hj,if_false,rest,mem_filter,false_and,hlow,
      Nat.zero_add]

private theorem solve_with_reservoir (s : Finset ℤ) (pos : ∀ x ∈ s, 0 < x) :
    ∃ (lo : ℤ) (w : ℕ), lo < 0 ∧ 0 < w ∧
      Reaches (segment lo (-lo).toNat + singles s) (pile lo w) := by
  obtain ⟨m,rest,hrest,hsplit⟩ := split_original s pos
  obtain ⟨B,w,hB,hw,hfront,hboot⟩ := bootstrap m
  obtain ⟨lo,hlo,hmain⟩ := gather_far rest B w hw (by simpa only [hfront] using hrest)
  have hl : lo < 0 := hlo.trans_lt hB
  have hstart : (-lo).toNat = (B-lo).toNat+(-B).toNat := by omega
  have edge : lo+(((B-lo).toNat:ℕ):ℤ) = B := by omega
  have withRest := add_frame (c := singles rest) hboot (by
    intro j
    by_cases hj : j ∈ rest
    · left
      have hp := hrest j hj
      have h1 : ¬ (B ≤ j ∧ j < B + (((-B).toNat:ℕ):ℤ)) := by omega
      have h2 : ¬ (1 ≤ j ∧ j < 1+(m:ℤ)) := by omega
      simp only [Pi.add_apply,segment,h1,h2,if_false,Nat.zero_add]
    · exact Or.inr (if_neg hj))
  have withLeft := add_frame (c := segment lo (B-lo).toNat) withRest (by
    intro j
    by_cases hj : j < B
    · left
      have hm : ¬(1 ≤ j ∧ j < 1+(m:ℤ)) := by omega
      have hn : ¬(B ≤ j ∧ j < B+(((-B).toNat:ℕ):ℤ)) := by omega
      have he : j ∉ rest := fun hh => by have := hrest j hh; omega
      simp only [Pi.add_apply,segment,singles,hm,hn,he,if_false,Nat.zero_add]
    · right
      have hn : ¬(lo ≤ j ∧ j < lo+(((B-lo).toNat:ℕ):ℤ)) := by omega
      simp only [segment,hn,if_false])
  refine ⟨lo,w+(B-lo).toNat+rest.card,hl,by omega,?_⟩
  rw [hstart,split_segment,edge,hsplit]
  have init : segment lo (B-lo).toNat + segment B (-B).toNat + (segment 1 m + singles rest) =
      segment B (-B).toNat + segment 1 m + singles rest + segment lo (B-lo).toNat := by ac_rfl
  rw [init]
  apply withLeft.trans
  simpa only [add_comm,add_left_comm,add_assoc] using hmain

private def translate (lo : ℤ) (a : State) (i : ℕ) : ℕ := a (lo+(i:ℤ))

private theorem translate_step (lo : ℤ) {a b : State} (h : zMove a b)
    (bound : ∀ j < lo, a j = 0) : Move (translate lo a) (translate lo b) := by
  obtain ⟨s,t,hs,ht,hdir,hbs,hbt,others⟩ := h
  have hls : lo ≤ s := by by_contra! hh; rw [bound s hh] at hs; omega
  have hlt : lo ≤ t := by by_contra! hh; rw [bound t hh] at ht; omega
  let s' := (s-lo).toNat
  let t' := (t-lo).toNat
  have es : lo+(s':ℤ) = s := by dsimp [s']; omega
  have et : lo+(t':ℤ) = t := by dsimp [t']; omega
  refine ⟨s',t',?_,?_,?_,?_,?_,?_⟩
  · simpa only [translate,es] using hs
  · simpa only [translate,et] using ht
  · simp only [translate,es,Nat.dist]
    rcases hdir with h | h <;> omega
  · simpa only [translate,es] using hbs
  · simpa only [translate,es,et] using hbt
  · intro i his hit
    exact others _ (fun h => his (by omega)) (fun h => hit (by omega))

private theorem translate_path (lo : ℤ) {a b : State} (h : Reaches a b)
    (bound : ∀ j < lo, a j = 0) : ReflTransGen Move (translate lo a) (translate lo b) := by
  induction h with
  | refl => exact .refl
  | tail hab hbc ih =>
    exact ih.tail (translate_step lo hbc (fun j hj => support_reaches hab j (bound j hj)))

private def positions (n : ℕ) : Finset ℤ :=
  ((range (n+1)).filter (fun i => n.testBit i)).image (fun i : ℕ => (i:ℤ)+1)

private theorem positions_mem {n : ℕ} {x : ℤ} :
    x ∈ positions n ↔ ∃ i : ℕ, n.testBit i = true ∧ (i:ℤ)+1 = x := by
  simp only [positions,mem_image,mem_filter,mem_range]
  constructor
  · rintro ⟨i,⟨_,hi⟩,he⟩
    exact ⟨i,hi,he⟩
  · rintro ⟨i,hi,he⟩
    have hle := Nat.ge_two_pow_of_testBit hi
    have hlt : i < 2^i := Nat.lt_two_pow_self
    exact ⟨i,⟨by omega,hi⟩,he⟩

private theorem translate_start (n k : ℕ) :
    translate (-(k:ℤ)) (segment (-(k:ℤ)) k + singles (positions n)) = startingPosition n k := by
  funext j
  have hpow : 2^k-1 < 2^(k+1) := by
    have h2 := Nat.two_pow_pos k
    rw [pow_succ]
    omega
  have hpos : (-(k:ℤ)+(j:ℤ)) ∈ positions n ↔
      k+1 ≤ j ∧ n.testBit (j-(k+1)) = true := by
    rw [positions_mem]
    constructor
    · rintro ⟨i,hi,hx⟩
      exact ⟨by omega,by simpa only [show j-(k+1)=i by omega] using hi⟩
    · rintro ⟨hj,ht⟩
      exact ⟨j-(k+1),ht,by omega⟩
  have hmul : n * 2^(k+1) + 2^k - 1 = 2^(k+1)*n + (2^k-1) := by
    rw [Nat.add_sub_assoc (Nat.two_pow_pos k), Nat.mul_comm n]
  simp only [startingPosition,translate,Pi.add_apply,segment,singles,hpos,hmul,
    Nat.testBit_two_pow_mul_add n hpow,Nat.testBit_two_pow_sub_one]
  have hleft : (-(k:ℤ) ≤ -(k:ℤ)+(j:ℤ) ∧ -(k:ℤ)+(j:ℤ) < -(k:ℤ)+(k:ℤ)) ↔ j < k := by omega
  simp only [hleft]
  by_cases hj : j < k+1
  · simp only [if_pos hj, not_le.mpr hj, false_and, if_false, Nat.add_zero, decide_eq_true_eq]
  · simp only [if_neg hj, Nat.le_of_not_gt hj, true_and, show ¬ j < k by omega, if_false,
      Nat.zero_add]

theorem winning_extension : type_of% main := by
  intro n
  obtain ⟨lo,w,hlo,hw,hpath⟩ := solve_with_reservoir (positions n) (by
    intro x hx
    obtain ⟨i,_,he⟩ := positions_mem.mp hx
    omega)
  let k := (-lo).toNat
  have hcoord : lo = -(k:ℤ) := by dsimp [k]; omega
  have pos : 0 < k := by dsimp [k]; omega
  have bound : ∀ j < lo, (segment lo (-lo).toNat + singles (positions n)) j = 0 := by
    intro j hj
    have hn : j ∉ positions n := fun h => by
      obtain ⟨i,_,he⟩ := positions_mem.mp h
      omega
    simp only [Pi.add_apply,segment,singles,not_le.mpr hj, false_and, hn, if_false,
      Nat.zero_add]
  have h := translate_path lo hpath bound
  refine ⟨k,pos,translate lo (pile lo w),?_,0,?_,?_⟩
  · have hstart : translate lo (segment lo (-lo).toNat + singles (positions n)) =
        startingPosition n k := by
      change translate lo (segment lo k + singles (positions n)) = _
      rw [hcoord]
      exact translate_start n k
    rw [← hstart]
    exact h
  · simpa [translate,pile] using hw
  · intro i hi
    have he : lo+(i:ℤ) ≠ lo := by omega
    simp only [translate,pile,he,if_false]

end OMA.S_oeis_a377307

theorem OMA.solution : type_of% @OMA.S_oeis_a377307.main := OMA.S_oeis_a377307.winning_extension
