import OMAStatements.S_oeis_a394819

section
namespace A394819

open OMA.S_oeis_a394819

theorem map_faro (f : ℕ → ℕ) (left right : List ℕ) :
    (faro left right).map f = faro (left.map f) (right.map f) := by
  simp only [faro, List.length_map]
  split <;>
    simp [List.map_flatMap, List.zipIdx_map, List.flatMap_map]

def canonical (word : List ℕ) : List ℕ :=
  let labels := word.eraseDups
  word.map labels.idxOf

def joinPatterns (leftCount rightCount : ℕ) (left right : List ℕ) : List (List ℕ) :=
  let shifted := right.map (· + leftCount)
  if leftCount ∣ rightCount ∨ rightCount ∣ leftCount then
    [left ++ shifted, canonical (faro left shifted)]
  else [left ++ shifted]

def distinctPatterns (words : List (List ℕ)) : List (List ℕ) :=
  (words.foldl (fun (seen : Std.TreeSet (List ℕ)) word => seen.insert word) {}).toList

theorem mem_distinctPatterns (word : List ℕ) (words : List (List ℕ)) :
    word ∈ distinctPatterns words ↔ word ∈ words := by
  have h (seen : Std.TreeSet (List ℕ)) (rest : List (List ℕ)) :
      word ∈ rest.foldl (fun s w => s.insert w) seen ↔ word ∈ seen ∨ word ∈ rest := by
    induction rest generalizing seen with
    | nil => simp
    | cons head tail ih =>
      rw [List.foldl_cons, ih, Std.TreeSet.mem_insert]
      simp only [List.mem_cons]
      aesop
  simpa [distinctPatterns] using h {} words

theorem distinctPatterns_nodup (words : List (List ℕ)) :
    (distinctPatterns words).Nodup := by
  let seen := words.foldl (fun (s : Std.TreeSet (List ℕ)) word => s.insert word) {}
  change seen.toList.Nodup
  have h := Std.TreeSet.distinct_toList (t := seen)
  exact h.imp (fun hab he => hab (by simp [he]))

def patternTable (width : ℕ) : ℕ → Array (List (List ℕ))
  | 0 => #[[]]
  | 1 => #[[], [List.replicate width 0]]
  | n+2 =>
    let previous := patternTable width (n+1)
    let next := (List.range (n+1)).flatMap fun i =>
      let leftCount := i+1
      let rightCount := n+2-leftCount
      previous[leftCount]!.flatMap fun left =>
        previous[rightCount]!.flatMap fun right => joinPatterns leftCount rightCount left right
    previous.push (distinctPatterns next)

def patternCount (blocks width : ℕ) : ℕ :=
  ((patternTable width blocks)[blocks]!).length

def packWord : List ℕ → ℕ
  | [] => 0
  | label :: tail => label + 16 * packWord tail

def unpackWord : ℕ → ℕ → List ℕ
  | 0, _ => []
  | length+1, value => value % 16 :: unpackWord length (value / 16)

theorem unpack_pack {word : List ℕ} (h : ∀ j ∈ word, j < 16) :
    unpackWord word.length (packWord word) = word := by
  induction word with
  | nil => rfl
  | cons label tail ih =>
    have hlabel := h label (List.mem_cons_self ..)
    have htail (j : ℕ) (hj : j ∈ tail) := h j (List.mem_cons_of_mem _ hj)
    simp only [List.length_cons, packWord, unpackWord, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hlabel, List.cons.injEq, true_and]
    rw [show (label + 16 * packWord tail) / 16 = packWord tail by omega]
    exact ih htail

theorem packWord_injective_of_length {left right : List ℕ}
    (hl : ∀ j ∈ left, j < 16) (hr : ∀ j ∈ right, j < 16)
    (hlen : left.length = right.length) (hpack : packWord left = packWord right) :
    left = right := by
  simpa only [unpack_pack hl, unpack_pack hr] using
    (congrArg₂ unpackWord hlen hpack)

end A394819
end

section
namespace A394819

open OMA.S_oeis_a394819
open scoped List

private def weave (short long : List ℕ) (ratio start : ℕ) (shortFirst : Bool) : List ℕ :=
  (short.zipIdx start).flatMap fun (card, i) =>
    let chunk := (long.drop (i*ratio)).take ratio
    if shortFirst then card :: chunk else chunk ++ [card]

private theorem weave_perm (short long : List ℕ) (ratio start : ℕ) (shortFirst : Bool)
    (hlen : long.length = (start+short.length)*ratio) :
    (weave short long ratio start shortFirst).Perm (short ++ long.drop (start*ratio)) := by
  induction short generalizing start with
  | nil =>
    have h : long.drop (start*ratio) = [] := by
      apply List.drop_eq_nil_of_le
      simpa using hlen.le
    simp [weave, h]
  | cons card tail ih =>
    have hlen' : long.length = (start+1+tail.length)*ratio := by
      convert hlen using 2
      simp only [List.length_cons]
      omega
    have hn := ih (start+1) hlen'
    let chunk := (long.drop (start*ratio)).take ratio
    let rest := long.drop ((start+1)*ratio)
    have hsplit : chunk ++ rest = long.drop (start*ratio) := by
      simp [chunk, rest, Nat.add_mul, List.drop_take_append_drop]
    have hp : (if shortFirst then card :: chunk else chunk ++ [card]).Perm (card :: chunk) := by
      cases shortFirst
      · exact List.perm_append_comm
      · rfl
    simp only [weave, List.zipIdx_cons, List.flatMap_cons]
    change ((if shortFirst then card :: chunk else chunk ++ [card]) ++
      weave tail long ratio (start+1) shortFirst).Perm
      (card :: (tail ++ long.drop (start*ratio)))
    have ht := (hp.append hn).trans ((List.perm_append_comm_assoc chunk tail rest).cons card)
    simpa only [List.cons_append, hsplit] using ht

private theorem weave_sublists (short long : List ℕ) (ratio start : ℕ) (shortFirst : Bool)
    (hlen : long.length = (start+short.length)*ratio) :
    short <+ weave short long ratio start shortFirst ∧
      long.drop (start*ratio) <+ weave short long ratio start shortFirst := by
  induction short generalizing start with
  | nil =>
    have h : long.drop (start*ratio) = [] := by
      apply List.drop_eq_nil_of_le
      simpa using hlen.le
    simp [weave, h]
  | cons card tail ih =>
    have hlen' : long.length = (start+1+tail.length)*ratio := by
      convert hlen using 2
      simp only [List.length_cons]
      omega
    obtain ⟨hs, hl⟩ := ih (start+1) hlen'
    let chunk := (long.drop (start*ratio)).take ratio
    let rest := long.drop ((start+1)*ratio)
    let piece := if shortFirst then card :: chunk else chunk ++ [card]
    have hsplit : chunk ++ rest = long.drop (start*ratio) := by
      simp [chunk, rest, Nat.add_mul, List.drop_take_append_drop]
    have hc : [card] <+ piece := by
      cases shortFirst
      · exact List.sublist_append_right chunk [card]
      · exact List.sublist_append_left [card] chunk
    have hj : chunk <+ piece := by
      cases shortFirst
      · exact List.sublist_append_left chunk [card]
      · exact List.sublist_append_right [card] chunk
    simp only [weave, List.zipIdx_cons, List.flatMap_cons]
    change [card] ++ tail <+ piece ++ weave tail long ratio (start+1) shortFirst ∧
      long.drop (start*ratio) <+ piece ++ weave tail long ratio (start+1) shortFirst
    exact ⟨hc.append hs, hsplit ▸ hj.append hl⟩

private theorem faro_preserves (left right : List ℕ) (hl : 0 < left.length) (hr : 0 < right.length)
    (hdiv : left.length ∣ right.length ∨ right.length ∣ left.length) :
    (faro left right).Perm (left ++ right) ∧ left <+ faro left right ∧ right <+ faro left right := by
  by_cases h : left.length ≤ right.length
  · have hd : left.length ∣ right.length := by
      rcases hdiv with hd | hd
      · exact hd
      · rw [le_antisymm h (Nat.le_of_dvd hl hd)]
    have hh : right.length = (0+left.length)*(right.length/left.length) := by
      simp [Nat.mul_div_cancel' hd]
    have hp := weave_perm left right (right.length/left.length) 0 true hh
    have hs := weave_sublists left right (right.length/left.length) 0 true hh
    simpa [faro, h, weave] using And.intro hp hs
  · have hd : right.length ∣ left.length := by
      rcases hdiv with hd | hd
      · exact (h (Nat.le_of_dvd hr hd)).elim
      · exact hd
    have hh : left.length = (0+right.length)*(left.length/right.length) := by
      simp [Nat.mul_div_cancel' hd]
    have hp := weave_perm right left (left.length/right.length) 0 false hh
    have hp' : (faro left right).Perm (right ++ left) := by
      simpa [faro, h, weave] using hp
    have hs := weave_sublists right left (left.length/right.length) 0 false hh
    refine ⟨hp'.trans List.perm_append_comm, ?_, ?_⟩
    · simpa [faro, h, weave] using hs.2
    · simpa [faro, h, weave] using hs.1

theorem faro_perm (left right : List ℕ) (hl : 0 < left.length) (hr : 0 < right.length)
    (hdiv : left.length ∣ right.length ∨ right.length ∣ left.length) :
    (faro left right).Perm (left ++ right) :=
  (faro_preserves left right hl hr hdiv).1

theorem faro_filter (left right : List ℕ) (hl : 0 < left.length) (hr : 0 < right.length)
    (hdiv : left.length ∣ right.length ∨ right.length ∣ left.length) (keep : ℕ → Bool) :
    (right.filter keep = [] → (faro left right).filter keep = left.filter keep) ∧
      (left.filter keep = [] → (faro left right).filter keep = right.filter keep) := by
  obtain ⟨hp, hleft, hright⟩ := faro_preserves left right hl hr hdiv
  have hf := (hp.filter keep).length_eq
  rw [List.filter_append, List.length_append] at hf
  constructor
  · intro h
    exact ((hleft.filter keep).eq_of_length (by simp [h] at hf; exact hf.symm)).symm
  · intro h
    exact ((hright.filter keep).eq_of_length (by simp [h] at hf; exact hf.symm)).symm

def blockCards {n : ℕ} (width : ℕ) (i : Fin n) : List ℕ :=
  List.range' (i.val*width) width

theorem length_blockCards_flatMap {n : ℕ} (width : ℕ) (labels : List (Fin n)) :
    (labels.flatMap (blockCards width)).length = labels.length * width := by
  induction labels with
  | nil => simp
  | cons i tail ih => simp [blockCards, Nat.add_mul, ih, Nat.add_comm]

theorem generated_leaf_blocks {n width : ℕ} (hw : 0 < width) {p : List ℕ}
    (hp : Generated n width p) :
    ∃ labels : List (Fin n), labels ≠ [] ∧ p.Perm (labels.flatMap (blockCards width)) := by
  induction hp with
  | block i =>
    exact ⟨[i], by simp, by simp [blockCards]⟩
  | concat hl hr ihl ihr =>
    obtain ⟨l, hlne, hpl⟩ := ihl
    obtain ⟨r, _, hpr⟩ := ihr
    refine ⟨l++r, by simp [hlne], ?_⟩
    rw [List.flatMap_append]
    exact hpl.append hpr
  | @shuffle left right hl hr hdiv ihl ihr =>
    obtain ⟨l, hlne, hpl⟩ := ihl
    obtain ⟨r, hrne, hpr⟩ := ihr
    have hlpos : 0 < left.length := by
      rw [hpl.length_eq, length_blockCards_flatMap]
      exact Nat.mul_pos (List.length_pos_of_ne_nil hlne) hw
    have hrpos : 0 < right.length := by
      rw [hpr.length_eq, length_blockCards_flatMap]
      exact Nat.mul_pos (List.length_pos_of_ne_nil hrne) hw
    refine ⟨l++r, by simp [hlne], ?_⟩
    rw [List.flatMap_append]
    exact (faro_perm left right hlpos hrpos hdiv).trans (hpl.append hpr)

theorem blockCards_labels {n width : ℕ} (hw : 0 < width) (i : Fin n) :
    (blockCards width i).map (fun card => card / width) = List.replicate width i.val := by
  apply List.ext_getElem
  · simp [blockCards]
  · intro j hj _
    have hj' : j < width := by simpa [blockCards] using hj
    simp only [blockCards, List.getElem_map, List.getElem_range', List.getElem_replicate,
      Nat.one_mul]
    rw [Nat.mul_comm i.val width, Nat.mul_add_div hw, Nat.div_eq_of_lt hj', Nat.add_zero]

theorem list_eq_of_labels_and_fibers {α : Type*} (label : α → ℕ) (left right : List α)
    (hlabels : left.map label = right.map label)
    (hfibers : ∀ i, left.filter (fun a => label a == i) =
      right.filter (fun a => label a == i)) :
    left = right := by
  induction left generalizing right with
  | nil => simpa using hlabels.symm
  | cons a left ih =>
    cases right with
    | nil => simp at hlabels
    | cons b right =>
      have hl := List.cons.inj hlabels
      have hhead : a = b := by
        have h := hfibers (label a)
        simpa [hl.1] using congrArg List.head? h
      subst b
      congr 1
      apply ih right hl.2
      intro i
      have h := hfibers i
      by_cases hi : label a = i
      · simpa [hi] using h
      · simpa [hi] using h

private def blockFiber (width label : ℕ) (deck : List ℕ) : List ℕ :=
  deck.filter (fun card => card / width == label)

private def OrderedFibers (n width : ℕ) (deck : List ℕ) : Prop :=
  ∀ label, blockFiber width label deck = [] ∨
    ∃ i : Fin n, i.val = label ∧ blockFiber width label deck = blockCards width i

private theorem combine_fibers {n width : ℕ} (hw : 0 < width) {left right output : List ℕ}
    (hl : OrderedFibers n width left) (hr : OrderedFibers n width right)
    (hnd : (left ++ right).Nodup)
    (hcombine : ∀ label, blockFiber width label left = [] ∨ blockFiber width label right = [] →
      blockFiber width label output = blockFiber width label left ++ blockFiber width label right) :
    OrderedFibers n width output := by
  intro label
  have hempty : blockFiber width label left = [] ∨ blockFiber width label right = [] := by
    rcases hl label with hl0 | ⟨i, hi, hli⟩
    · exact Or.inl hl0
    rcases hr label with hr0 | ⟨j, hj, hrj⟩
    · exact Or.inr hr0
    have hij : i = j := Fin.ext (hi.trans hj.symm)
    subst j
    have hm : i.val*width ∈ blockCards width i := by
      simp [blockCards, List.mem_range'_1, hw]
    have hml : i.val*width ∈ left := List.mem_of_mem_filter (hli.symm ▸ hm)
    have hmr : i.val*width ∈ right := List.mem_of_mem_filter (hrj.symm ▸ hm)
    exact ((List.nodup_append'.mp hnd).2.2 hml hmr).elim
  rw [hcombine label hempty]
  rcases hempty with h | h
  · simpa [h] using hr label
  · simpa [h] using hl label

private theorem generated_ordered_fibers {n width : ℕ} (hw : 0 < width) {p : List ℕ}
    (hp : Generated n width p) (hnd : p.Nodup) : OrderedFibers n width p := by
  induction hp with
  | block i =>
    intro label
    have he (card : ℕ) (hcard : card ∈ blockCards width i) : card / width = i.val := by
      have hmem : card / width ∈ (blockCards width i).map (fun c => c / width) :=
        List.mem_map_of_mem hcard
      rw [blockCards_labels hw i] at hmem
      exact (List.mem_replicate.mp hmem).2
    by_cases hi : i.val = label
    · right
      refine ⟨i, hi, List.filter_eq_self.mpr ?_⟩
      intro c hc
      simp [he c hc, hi]
    · left
      apply List.filter_eq_nil_iff.mpr
      intro c hc
      simp [he c hc, hi]
  | @concat left right hp₁ hp₂ ih₁ ih₂ =>
    obtain ⟨hl, hr, _⟩ := List.nodup_append'.mp hnd
    exact combine_fibers hw (ih₁ hl) (ih₂ hr) hnd
      (fun _ _ => by simp [blockFiber])
  | @shuffle left right hp₁ hp₂ hdiv ih₁ ih₂ =>
    have hpos {l : List ℕ} (h : Generated n width l) : 0 < l.length := by
      obtain ⟨labels, hl, hp⟩ := generated_leaf_blocks hw h
      rw [hp.length_eq, length_blockCards_flatMap]
      exact Nat.mul_pos (List.length_pos_of_ne_nil hl) hw
    have hnd' := (faro_perm left right (hpos hp₁) (hpos hp₂) hdiv).nodup hnd
    obtain ⟨hl, hr, _⟩ := List.nodup_append'.mp hnd'
    apply combine_fibers hw (ih₁ hl) (ih₂ hr) hnd'
    intro label he
    obtain ⟨hf₁, hf₂⟩ := faro_filter left right (hpos hp₁) (hpos hp₂) hdiv
      (fun card => card / width == label)
    rcases he with h | h
    · rw [h, List.nil_append]
      exact hf₂ h
    · rw [h, List.append_nil]
      exact hf₁ h

theorem full_deck_eq_of_label_word {n width : ℕ} (hw : 0 < width) {left right : List ℕ}
    (hl : Generated n width left) (hr : Generated n width right)
    (hpl : left.Perm (List.range (n*width))) (hpr : right.Perm (List.range (n*width)))
    (hword : left.map (fun x => x/width) = right.map (fun x => x/width)) : left = right := by
  apply list_eq_of_labels_and_fibers (fun x => x/width) left right hword
  intro label
  change blockFiber width label left = blockFiber width label right
  have hperm := (hpl.trans hpr.symm).filter (fun x => x/width == label)
  change (blockFiber width label left).Perm (blockFiber width label right) at hperm
  rcases generated_ordered_fibers hw hl (hpl.symm.nodup List.nodup_range) label with hl0 | ⟨i, hi, hli⟩
  · exact hl0.trans (List.perm_nil.mp (hl0 ▸ hperm.symm)).symm
  rcases generated_ordered_fibers hw hr (hpr.symm.nodup List.nodup_range) label with hr0 | ⟨j, hj, hrj⟩
  · exact (List.perm_nil.mp (hr0 ▸ hperm)).trans hr0.symm
  have he : i = j := Fin.ext (hi.trans hj.symm)
  exact hli.trans (he ▸ hrj.symm)

end A394819
end

section
namespace A394819

open OMA.S_oeis_a394819

def weaveSequential (ratio : ℕ) (shortFirst : Bool) :
    List ℕ → List ℕ → List ℕ
  | [], _ => []
  | card :: tail, long =>
    let chunk := long.take ratio
    let rest := weaveSequential ratio shortFirst tail (long.drop ratio)
    if shortFirst then card :: (chunk ++ rest) else chunk ++ card :: rest

private theorem weaveSequential_eq (ratio : ℕ) (shortFirst : Bool)
    (short long : List ℕ) (start : ℕ) :
    weaveSequential ratio shortFirst short (long.drop (start * ratio)) =
      (short.zipIdx start).flatMap (fun (card, i) =>
        let chunk := (long.drop (i * ratio)).take ratio
        if shortFirst then card :: chunk else chunk ++ [card]) := by
  induction short generalizing start with
  | nil => rfl
  | cons card tail ih =>
    simp only [weaveSequential, List.zipIdx_cons, List.flatMap_cons]
    rw [List.drop_drop, show start * ratio + ratio = (start + 1) * ratio by
      rw [Nat.add_mul, Nat.one_mul]]
    rw [ih (start+1)]
    cases shortFirst <;> simp [List.append_assoc]

def faroSequential (left right : List ℕ) : List ℕ :=
  if left.length ≤ right.length then
    weaveSequential (right.length / left.length) true left right
  else
    weaveSequential (left.length / right.length) false right left

theorem faroSequential_eq (left right : List ℕ) :
    faroSequential left right = faro left right := by
  simp only [faroSequential, faro]
  split
  · simpa [List.drop_zero] using
      weaveSequential_eq (right.length / left.length) true left right 0
  · simpa [List.drop_zero] using
      weaveSequential_eq (left.length / right.length) false right left 0

def canonicalFrom (seen : List ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: rest =>
    let i := seen.idxOf a
    let next := if i = seen.length then seen ++ [a] else seen
    i :: canonicalFrom next rest

private def finalLabels (seen word : List ℕ) : List ℕ :=
  List.eraseDupsBy.loop (· == ·) word seen.reverse

private theorem finalLabels_cons (seen rest : List ℕ) (a : ℕ) :
    finalLabels seen (a :: rest) =
      finalLabels (if a ∈ seen then seen else seen ++ [a]) rest := by
  by_cases h : a ∈ seen <;>
    simp [finalLabels, List.eraseDupsBy.loop, List.any_beq, List.reverse_append, h]

private theorem seen_prefix_finalLabels (seen word : List ℕ) :
    seen <+: finalLabels seen word := by
  induction word generalizing seen with
  | nil => simp [finalLabels, List.eraseDupsBy.loop]
  | cons a rest ih =>
    rw [finalLabels_cons]
    by_cases h : a ∈ seen
    · simpa only [if_pos h] using ih seen
    · rw [if_neg h]
      exact (show seen <+: seen ++ [a] from ⟨[a], rfl⟩).trans (ih (seen ++ [a]))

private theorem canonicalFrom_eq (seen word : List ℕ) :
    canonicalFrom seen word = word.map (finalLabels seen word).idxOf := by
  induction word generalizing seen with
  | nil => rfl
  | cons a rest ih =>
    rw [finalLabels_cons]
    simp only [canonicalFrom, List.map_cons, List.idxOf_eq_length_iff]
    by_cases h : a ∈ seen
    · simp only [h, not_true_eq_false, if_true, if_false, ih]
      obtain ⟨extra, he⟩ := seen_prefix_finalLabels seen rest
      rw [← he, List.idxOf_append_of_mem h]
    · simp only [h, not_false_eq_true, if_true, if_false, ih]
      obtain ⟨extra, he⟩ := seen_prefix_finalLabels (seen ++ [a]) rest
      rw [← he, List.idxOf_append_of_mem (show a ∈ seen ++ [a] by simp),
        List.idxOf_append_of_notMem h, List.idxOf_eq_length h]
      simp

def canonicalSequential (word : List ℕ) : List ℕ := canonicalFrom [] word

theorem canonicalSequential_eq (word : List ℕ) :
    canonicalSequential word = canonical word :=
  canonicalFrom_eq [] word

private theorem canonicalFrom_append (seen pre suffix : List ℕ) :
    canonicalFrom seen (pre ++ suffix) =
      canonicalFrom seen pre ++ canonicalFrom (finalLabels seen pre) suffix := by
  induction pre generalizing seen with
  | nil => simp [canonicalFrom, finalLabels, List.eraseDupsBy.loop]
  | cons a tail ih =>
    rw [List.cons_append, canonicalFrom, canonicalFrom, List.cons_append, finalLabels_cons]
    simp only [List.idxOf_eq_length_iff, ite_not, ih]

theorem canonicalSequential_lex_at_difference (pre suffix nextSuffix : List ℕ)
    {a b : ℕ} (ordered : pre.eraseDups.idxOf a < pre.eraseDups.idxOf b) :
    List.Lex (· < ·) (canonicalSequential (pre ++ a :: suffix))
      (canonicalSequential (pre ++ b :: nextSuffix)) := by
  simp only [canonicalSequential, canonicalFrom_append]
  apply List.Lex.append_left
  exact List.Lex.rel ordered

theorem canonical_next_eq_prefix_idxOf (pre suffix : List ℕ) (a : ℕ)
    (fixed : canonical (pre ++ a :: suffix) = pre ++ a :: suffix) :
    pre.eraseDups.idxOf a = a := by
  rw [← canonicalSequential_eq, canonicalSequential, canonicalFrom_append] at fixed
  have lengths : (canonicalFrom [] pre).length = pre.length := by
    rw [canonicalFrom_eq, List.length_map]
  have tails := List.append_inj_right fixed lengths
  change pre.eraseDups.idxOf a :: _ = a :: suffix at tails
  exact (List.cons.inj tails).1

private theorem finalLabels_filter (keep : ℕ → Bool) (seen word : List ℕ) :
    (finalLabels seen word).filter keep = finalLabels (seen.filter keep) (word.filter keep) := by
  induction word generalizing seen with
  | nil => simp [finalLabels, List.eraseDupsBy.loop]
  | cons a rest ih =>
    rw [finalLabels_cons, ih]
    by_cases hk : keep a = true
    · simp only [List.filter_cons, hk, if_true, finalLabels_cons]
      simp only [List.mem_filter, hk, and_true]
      split <;> simp [List.filter_append, hk]
    · rw [List.filter_cons, if_neg hk]
      congr 1
      split <;> simp [List.filter_append, hk]

theorem eraseDups_filter_labels (keep : ℕ → Bool) (word : List ℕ) :
    word.eraseDups.filter keep = (word.filter keep).eraseDups :=
  finalLabels_filter keep [] word

end A394819
end

section
namespace A394819

open OMA.S_oeis_a394819

private def packedOnes : ℕ → ℕ
  | 0 => 0
  | n+1 => 1 + 16 * packedOnes n

theorem packWord_append (left right : List ℕ) :
    packWord (left ++ right) = packWord left + 16^left.length * packWord right := by
  induction left with
  | nil => simp [packWord]
  | cons label tail ih =>
    simp only [List.cons_append, packWord, List.length_cons, ih, pow_succ]
    ring

private theorem packWord_shift (word : List ℕ) (offset : ℕ) :
    packWord (word.map (· + offset)) = packWord word + offset * packedOnes word.length := by
  induction word with
  | nil => simp [packWord, packedOnes]
  | cons label tail ih =>
    simp only [List.map_cons, packWord, List.length_cons, packedOnes, ih]
    ring

theorem packWord_bound {word : List ℕ} (h : ∀ a ∈ word, a < 16) :
    packWord word < 16^word.length := by
  induction word with
  | nil => decide
  | cons a tail ih =>
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [packWord, List.length_cons, pow_succ']
    omega

private theorem packWord_split {word : List ℕ} (h : ∀ a ∈ word, a < 16)
    (k : ℕ) (hk : k ≤ word.length) :
    packWord (word.take k) = packWord word % 16^k ∧
      packWord (word.drop k) = packWord word / 16^k := by
  have ht : (word.take k).length = k := List.length_take_of_le hk
  have hbound := packWord_bound (word := word.take k) (fun a ha => h a (List.mem_of_mem_take ha))
  rw [ht] at hbound
  have hsplit := congrArg packWord (List.take_append_drop k word)
  rw [packWord_append, ht] at hsplit
  constructor
  · rw [← hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbound]
  · rw [← hsplit, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hbound,
      Nat.zero_add]

def packedWeave (ratio : ℕ) (shortFirst : Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | count+1, short, long =>
    let base := 16^ratio
    let card := short % 16
    let chunk := long % base
    let chunkKey := if shortFirst then card + 16*chunk else chunk + base*card
    chunkKey + (16*base) * packedWeave ratio shortFirst count (short/16) (long/base)

private theorem packedWeave_eq (ratio : ℕ) (shortFirst : Bool)
    {short long : List ℕ} (hlen : long.length = short.length * ratio)
    (hshort : ∀ a ∈ short, a < 16) (hlong : ∀ a ∈ long, a < 16) :
    packedWeave ratio shortFirst short.length (packWord short) (packWord long) =
      packWord (weaveSequential ratio shortFirst short long) := by
  induction short generalizing long with
  | nil => rfl
  | cons a tail ih =>
    have ha := hshort a (List.mem_cons_self ..)
    have htail (b : ℕ) (hb : b ∈ tail) : b < 16 := hshort b (List.mem_cons_of_mem _ hb)
    have hlen' : long.length = tail.length*ratio + ratio := by
      simpa only [List.length_cons, Nat.succ_mul] using hlen
    have hle : ratio ≤ long.length := by omega
    have hd : (long.drop ratio).length = tail.length*ratio := by
      rw [List.length_drop, hlen']
      omega
    obtain ⟨hmod, hdiv⟩ := packWord_split hlong ratio hle
    have hrest := ih hd htail (fun b hb => hlong b (List.mem_of_mem_drop hb))
    have ht : (long.take ratio).length = ratio := List.length_take_of_le hle
    simp only [List.length_cons, packedWeave, packWord, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ha, Nat.add_mul_div_left _ _ (by decide : 0 < 16),
      Nat.div_eq_of_lt ha, Nat.zero_add, ← hmod, ← hdiv, hrest]
    rw [weaveSequential]
    cases shortFirst <;> simp [packWord, packWord_append, ht] <;> ring

def packedFaro (leftLength rightLength left right : ℕ) : ℕ :=
  if leftLength ≤ rightLength then
    packedWeave (rightLength/leftLength) true leftLength left right
  else
    packedWeave (leftLength/rightLength) false rightLength right left

theorem packedFaro_eq {left right : List ℕ} (hl : 0 < left.length) (hr : 0 < right.length)
    (hdiv : left.length ∣ right.length ∨ right.length ∣ left.length)
    (hleft : ∀ a ∈ left, a < 16) (hright : ∀ a ∈ right, a < 16) :
    packedFaro left.length right.length (packWord left) (packWord right) =
      packWord (faro left right) := by
  rw [← faroSequential_eq]
  by_cases h : left.length ≤ right.length
  · have hd : left.length ∣ right.length := by
      rcases hdiv with hd | hd
      · exact hd
      · rw [le_antisymm h (Nat.le_of_dvd hl hd)]
    simp only [packedFaro, faroSequential, if_pos h]
    exact packedWeave_eq _ true (Nat.mul_div_cancel' hd).symm hleft hright
  · have hd : right.length ∣ left.length :=
      hdiv.resolve_left fun hd => h (Nat.le_of_dvd hr hd)
    simp only [packedFaro, faroSequential, if_neg h]
    exact packedWeave_eq _ false (Nat.mul_div_cancel' hd).symm hright hleft

private def packedCanonicalFrom (seen : List ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | length+1, value =>
    let label := value % 16
    let index := seen.idxOf label
    let next := if index = seen.length then seen ++ [label] else seen
    index + 16 * packedCanonicalFrom next length (value / 16)

def packedCanonical (length value : ℕ) : ℕ := packedCanonicalFrom [] length value

private theorem packedCanonicalFrom_eq (seen word : List ℕ) (h : ∀ a ∈ word, a < 16) :
    packedCanonicalFrom seen word.length (packWord word) = packWord (canonicalFrom seen word) := by
  induction word generalizing seen with
  | nil => rfl
  | cons a tail ih =>
    have ha := h a (List.mem_cons_self ..)
    have ht (b : ℕ) (hb : b ∈ tail) : b < 16 := h b (List.mem_cons_of_mem _ hb)
    simp only [List.length_cons, packedCanonicalFrom, packWord, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ha, Nat.add_mul_div_left _ _ (by decide : 0 < 16),
      Nat.div_eq_of_lt ha, Nat.zero_add, canonicalFrom, ih _ ht]

theorem packedCanonical_eq (word : List ℕ) (h : ∀ a ∈ word, a < 16) :
    packedCanonical word.length (packWord word) = packWord (canonical word) := by
  rw [← canonicalSequential_eq]
  exact packedCanonicalFrom_eq [] word h

def packedConcatKey (width i j left right : ℕ) : ℕ :=
  left + 16^(i*width) * (right + i*packedOnes (j*width))

private theorem packedOnes_add (a b : Nat) :
    packedOnes (a + b) = packedOnes a + 16^a * packedOnes b := by
  induction a with
  | zero => simp [packedOnes]
  | succ a ih =>
    rw [Nat.succ_add, packedOnes, ih, packedOnes, pow_succ]
    ring

theorem packedConcatKey_assoc (width a b c x y z : Nat) :
    packedConcatKey width (a+b) c (packedConcatKey width a b x y) z =
      packedConcatKey width a (b+c) x (packedConcatKey width b c y z) := by
  simp only [packedConcatKey, Nat.add_mul, pow_add, packedOnes_add]
  ring

def packedJoin (width i j left right : ℕ) : List ℕ :=
  let leftLength := i*width
  let rightLength := j*width
  let shifted := right + i*packedOnes rightLength
  let appendKey := left + 16^leftLength * shifted
  if i ∣ j ∨ j ∣ i then
    let shuffled := packedFaro leftLength rightLength left shifted
    [appendKey, packedCanonical (leftLength+rightLength) shuffled]
  else [appendKey]

theorem packedJoin_eq (width i j : ℕ) (hw : 0 < width) (hi : 0 < i) (hj : 0 < j)
    (left right : List ℕ) (hl : left.length = i*width) (hr : right.length = j*width)
    (hleft : ∀ a ∈ left, a < 16) (hright : ∀ a ∈ right, a+i < 16) :
    packedJoin width i j (packWord left) (packWord right) =
      (joinPatterns i j left right).map packWord := by
  let shifted := right.map (· + i)
  have hs : shifted.length = j*width := by simpa [shifted] using hr
  have hkey : packWord shifted = packWord right + i*packedOnes (j*width) := by
    change packWord (right.map (· + i)) = _
    rw [packWord_shift, hr]
  by_cases hd : i ∣ j ∨ j ∣ i
  · have hdiv : left.length ∣ shifted.length ∨ shifted.length ∣ left.length := by
      rwa [hl, hs, Nat.mul_dvd_mul_iff_right hw, Nat.mul_dvd_mul_iff_right hw]
    have hp : 0 < left.length := hl ▸ Nat.mul_pos hi hw
    have hp' : 0 < shifted.length := hs ▸ Nat.mul_pos hj hw
    have hlabels : ∀ a ∈ shifted, a < 16 := by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact hright b hb
    have hpack := packedFaro_eq hp hp' hdiv hleft hlabels
    rw [hl, hs, hkey] at hpack
    have hperm := faro_perm left shifted hp hp' hdiv
    have hcanon := packedCanonical_eq (faro left shifted) fun a ha => by
      rcases List.mem_append.mp (hperm.mem_iff.mp ha) with ha | ha
      · exact hleft a ha
      · exact hlabels a ha
    have hlen : (faro left shifted).length = i*width+j*width := by
      rw [hperm.length_eq, List.length_append, hl, hs]
    rw [hlen] at hcanon
    simp only [packedJoin, joinPatterns, if_pos hd, hpack, hcanon,
      List.map_cons, List.map_nil, packWord_append, hl, packWord_shift, hr]
    rfl
  · simp [packedJoin, joinPatterns, hd, packWord_append, hl, packWord_shift, hr]

def packedJoinTable (width : ℕ) : ℕ → Array (List ℕ)
  | 0 => #[[]]
  | 1 => #[[], [0]]
  | n+2 =>
    let previous := packedJoinTable width (n+1)
    let seen := (List.range (n+1)).foldl (fun (seen : Std.TreeSet ℕ) k =>
      let i := k+1
      let j := n+2-i
      previous[i]!.foldl (fun seen left =>
        previous[j]!.foldl (fun seen right =>
          (packedJoin width i j left right).foldl (fun keys key => keys.insert key) seen)
          seen) seen) {}
    previous.push seen.toList

def packedJoinCount (n width : ℕ) : ℕ := ((packedJoinTable width n)[n]!).length

end A394819
end

section
namespace A394819

def packedJoinStride (leftSize rightSize : Nat) : Nat :=
  if leftSize ∣ rightSize ∨ rightSize ∣ leftSize then 2 else 1

theorem packedJoin_length_eq_stride (width leftSize rightSize left right : Nat) :
    (packedJoin width leftSize rightSize left right).length =
      packedJoinStride leftSize rightSize := by
  by_cases allowed : leftSize ∣ rightSize ∨ rightSize ∣ leftSize <;>
    simp [packedJoin, packedJoinStride, allowed]

def packedJoinAtSplitOrdinal (width leftSize rightSize : Nat)
    (left right : Array Nat) (rank : Nat) : Nat :=
  let stride := packedJoinStride leftSize rightSize
  let pair := rank / stride
  (packedJoin width leftSize rightSize left[pair / right.size]! right[pair % right.size]!)[rank % stride]!

theorem packedJoinAtSplitOrdinal_encode (width leftSize rightSize : Nat)
    (left right : Array Nat) (i j op : Nat) (hj : j < right.size)
    (hop : op < packedJoinStride leftSize rightSize) :
    packedJoinAtSplitOrdinal width leftSize rightSize left right
      (packedJoinStride leftSize rightSize * (right.size * i + j) + op) =
      (packedJoin width leftSize rightSize left[i]! right[j]!)[op]! := by
  have stridePos : 0 < packedJoinStride leftSize rightSize := by omega
  have rightPos : 0 < right.size := by omega
  simp only [packedJoinAtSplitOrdinal, Nat.mul_add_div stridePos,
    Nat.div_eq_of_lt hop, Nat.add_zero, Nat.mul_add_div rightPos, Nat.div_eq_of_lt hj,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hop, Nat.mod_eq_of_lt hj]

def packedJoinSplitSize (blocks : Nat) (rows : Array (Array Nat)) (leftSize : Nat) : Nat :=
  let rightSize := blocks - leftSize
  rows[leftSize]!.size * rows[rightSize]!.size * packedJoinStride leftSize rightSize

private def findPackedJoinSplit (width blocks : Nat) (rows : Array (Array Nat)) :
    Nat → Nat → Nat → Nat
  | _, 0, _ => 0
  | leftSize, remaining + 1, rank =>
    let count := packedJoinSplitSize blocks rows leftSize
    if rank < count then
      let rightSize := blocks - leftSize
      packedJoinAtSplitOrdinal width leftSize rightSize rows[leftSize]! rows[rightSize]! rank
    else
      findPackedJoinSplit width blocks rows (leftSize + 1) remaining (rank - count)

def packedJoinAtOrdinal (width blocks : Nat) (rows : Array (Array Nat)) (ordinal : Nat) : Nat :=
  findPackedJoinSplit width blocks rows 1 (blocks - 1) ordinal

private def findPackedJoinWith (width blocks : Nat) (rowSize : Nat → Nat)
    (keyAt : Nat → Nat → Nat) : Nat → Nat → Nat → Nat
  | _, 0, _ => 0
  | leftSize, remaining + 1, rank =>
    let rightSize := blocks - leftSize
    let stride := packedJoinStride leftSize rightSize
    let count := rowSize leftSize * rowSize rightSize * stride
    if rank < count then
      let pair := rank / stride
      (packedJoin width leftSize rightSize
        (keyAt leftSize (pair / rowSize rightSize))
        (keyAt rightSize (pair % rowSize rightSize)))[rank % stride]!
    else
      findPackedJoinWith width blocks rowSize keyAt (leftSize + 1) remaining (rank - count)

def packedJoinAtOrdinalWith (width blocks : Nat) (rowSize : Nat → Nat)
    (keyAt : Nat → Nat → Nat) (ordinal : Nat) : Nat :=
  findPackedJoinWith width blocks rowSize keyAt 1 (blocks - 1) ordinal

structure PackedJoinAddress where
  leftSize : Nat
  rightSize : Nat
  leftIndex : Nat
  rightIndex : Nat
  operation : Nat

private def findPackedJoinAddress (blocks : Nat) (rowSize : Nat → Nat) :
    Nat → Nat → Nat → Option PackedJoinAddress
  | _, 0, _ => none
  | leftSize, remaining + 1, rank =>
    let rightSize := blocks - leftSize
    let stride := packedJoinStride leftSize rightSize
    let count := rowSize leftSize * rowSize rightSize * stride
    if rank < count then
      let pair := rank / stride
      some ⟨leftSize, rightSize, pair / rowSize rightSize, pair % rowSize rightSize, rank % stride⟩
    else
      findPackedJoinAddress blocks rowSize (leftSize + 1) remaining (rank - count)

def packedJoinAddress (blocks : Nat) (rowSize : Nat → Nat) (ordinal : Nat) :
    Option PackedJoinAddress :=
  findPackedJoinAddress blocks rowSize 1 (blocks - 1) ordinal

theorem packedJoinAddress_sizes (blocks : Nat) (rowSize : Nat → Nat) (ordinal : Nat)
    (address : PackedJoinAddress) (found : packedJoinAddress blocks rowSize ordinal = some address) :
    0 < address.leftSize ∧ 0 < address.rightSize ∧ address.leftSize + address.rightSize = blocks := by
  have step (first remaining rank : Nat) (positive : 0 < first)
      (bounded : first + remaining ≤ max blocks 1)
      (h : findPackedJoinAddress blocks rowSize first remaining rank = some address) :
      0 < address.leftSize ∧ 0 < address.rightSize ∧ address.leftSize + address.rightSize = blocks := by
    induction remaining generalizing first rank with
    | zero => simp [findPackedJoinAddress] at h
    | succ remaining ih =>
      simp only [findPackedJoinAddress] at h
      split at h
      · injection h with equal
        subst address
        simp only
        omega
      · exact ih _ _ (by omega) (by omega) h
  exact step 1 (blocks-1) ordinal (by omega) (by omega) found

def PackedJoinAddress.eval (address : PackedJoinAddress) (width : Nat)
    (keyAt : Nat → Nat → Nat) : Nat :=
  (packedJoin width address.leftSize address.rightSize
    (keyAt address.leftSize address.leftIndex)
    (keyAt address.rightSize address.rightIndex))[address.operation]!

theorem packedJoinAtOrdinalWith_eq_address (width blocks : Nat) (rowSize : Nat → Nat)
    (keyAt : Nat → Nat → Nat) (ordinal : Nat) :
    packedJoinAtOrdinalWith width blocks rowSize keyAt ordinal =
      ((packedJoinAddress blocks rowSize ordinal).map (·.eval width keyAt)).getD 0 := by
  have step (first remaining rank : Nat) :
      findPackedJoinWith width blocks rowSize keyAt first remaining rank =
        ((findPackedJoinAddress blocks rowSize first remaining rank).map (·.eval width keyAt)).getD 0 := by
    induction remaining generalizing first rank with
    | zero => rfl
    | succ remaining ih =>
      simp only [findPackedJoinWith, findPackedJoinAddress]
      split <;> first | rfl | exact ih _ _
  exact step 1 (blocks-1) ordinal

theorem PackedJoinAddress.eval_concat (address : PackedJoinAddress) (width : Nat)
    (keyAt : Nat → Nat → Nat) (concat : address.operation = 0) :
    address.eval width keyAt =
      packedConcatKey width address.leftSize address.rightSize
        (keyAt address.leftSize address.leftIndex) (keyAt address.rightSize address.rightIndex) := by
  simp only [PackedJoinAddress.eval, concat, packedJoin]
  split <;> rfl

theorem packedJoinAtOrdinalWith_eq (width blocks : Nat) (rows : Array (Array Nat))
    (rowSize : Nat → Nat) (keyAt : Nat → Nat → Nat)
    (sizes : ∀ b, rowSize b = rows[b]!.size)
    (lookup : ∀ b index, keyAt b index = (rows[b]!)[index]!) (ordinal : Nat) :
    packedJoinAtOrdinalWith width blocks rowSize keyAt ordinal =
      packedJoinAtOrdinal width blocks rows ordinal := by
  have sizesEq : rowSize = fun b => rows[b]!.size := funext sizes
  have lookupEq : keyAt = fun b index => (rows[b]!)[index]! :=
    funext fun b => funext (lookup b)
  subst rowSize
  subst keyAt
  have step (first remaining rank : Nat) :
      findPackedJoinWith width blocks (fun b => rows[b]!.size)
        (fun b index => (rows[b]!)[index]!) first remaining rank =
        findPackedJoinSplit width blocks rows first remaining rank := by
    induction remaining generalizing first rank with
    | zero => rfl
    | succ remaining ih =>
      simp only [findPackedJoinWith, findPackedJoinSplit, packedJoinSplitSize,
        packedJoinAtSplitOrdinal, ih]
      rfl
  exact step 1 (blocks-1) ordinal

theorem packedJoinAtOrdinalWith_key_congr (width blocks : Nat) (rowSize : Nat → Nat)
    (firstKey secondKey : Nat → Nat → Nat)
    (same : ∀ b, 0 < b → b < blocks → ∀ i, firstKey b i = secondKey b i)
    (ordinal : Nat) :
    packedJoinAtOrdinalWith width blocks rowSize firstKey ordinal =
      packedJoinAtOrdinalWith width blocks rowSize secondKey ordinal := by
  have go (first remaining rank : Nat) (positive : 0 < first)
      (bounded : first + remaining ≤ max blocks 1) :
      findPackedJoinWith width blocks rowSize firstKey first remaining rank =
        findPackedJoinWith width blocks rowSize secondKey first remaining rank := by
    induction remaining generalizing first rank with
    | zero => rfl
    | succ remaining ih =>
      have leftLt : first < blocks := by omega
      have rightPos : 0 < blocks-first := by omega
      have rightLt : blocks-first < blocks := by omega
      simp only [findPackedJoinWith, same first positive leftLt,
        same (blocks-first) rightPos rightLt, ih (first+1) _ (by omega) (by omega)]
  exact go 1 (blocks-1) ordinal (by decide) (by omega)

def packedJoinSplitOffset (blocks : Nat) (rows : Array (Array Nat)) : Nat → Nat → Nat
  | _, 0 => 0
  | first, skipped + 1 =>
    packedJoinSplitSize blocks rows first + packedJoinSplitOffset blocks rows (first + 1) skipped

private theorem findPackedJoinSplit_at_offset (width blocks : Nat) (rows : Array (Array Nat))
    (first skipped remaining rank : Nat)
    (valid : rank < packedJoinSplitSize blocks rows (first + skipped)) :
    findPackedJoinSplit width blocks rows first (skipped + (remaining + 1))
      (packedJoinSplitOffset blocks rows first skipped + rank) =
    packedJoinAtSplitOrdinal width (first + skipped) (blocks - (first + skipped))
      rows[first + skipped]! rows[blocks - (first + skipped)]! rank := by
  induction skipped generalizing first with
  | zero =>
    simp only [Nat.add_zero, Nat.zero_add, packedJoinSplitOffset] at valid ⊢
    rw [findPackedJoinSplit, if_pos valid]
  | succ skipped ih =>
    have hskip : skipped + 1 + (remaining + 1) = skipped + (remaining + 1) + 1 := by omega
    rw [hskip, packedJoinSplitOffset, findPackedJoinSplit]
    rw [if_neg (by omega), show
      packedJoinSplitSize blocks rows first + packedJoinSplitOffset blocks rows (first + 1) skipped + rank -
        packedJoinSplitSize blocks rows first = packedJoinSplitOffset blocks rows (first + 1) skipped + rank
      by omega]
    have hindex : first + (skipped + 1) = first + 1 + skipped := by omega
    rw [hindex] at valid ⊢
    exact ih (first + 1) valid

theorem packedJoinAtOrdinal_split (width blocks : Nat) (rows : Array (Array Nat))
    (skipped rank : Nat) (available : skipped < blocks - 1)
    (valid : rank < packedJoinSplitSize blocks rows (1 + skipped)) :
    packedJoinAtOrdinal width blocks rows (packedJoinSplitOffset blocks rows 1 skipped + rank) =
      packedJoinAtSplitOrdinal width (1 + skipped) (blocks - (1 + skipped))
        rows[1 + skipped]! rows[blocks - (1 + skipped)]! rank := by
  unfold packedJoinAtOrdinal
  rw [show blocks - 1 = skipped + (blocks - 2 - skipped + 1) by omega]
  exact findPackedJoinSplit_at_offset width blocks rows 1 skipped (blocks - 2 - skipped) rank valid

private theorem packedJoinSplitOffset_rank_lt (blocks : Nat) (rows : Array (Array Nat))
    (first skipped remaining rank : Nat)
    (valid : rank < packedJoinSplitSize blocks rows (first + skipped)) :
    packedJoinSplitOffset blocks rows first skipped + rank <
      packedJoinSplitOffset blocks rows first (skipped + (remaining + 1)) := by
  induction skipped generalizing first with
  | zero =>
    simp only [Nat.add_zero, Nat.zero_add, packedJoinSplitOffset] at valid ⊢
    omega
  | succ skipped ih =>
    have hskip : skipped + 1 + (remaining + 1) = skipped + (remaining + 1) + 1 := by omega
    have hindex : first + (skipped + 1) = first + 1 + skipped := by omega
    rw [hskip, packedJoinSplitOffset, packedJoinSplitOffset]
    rw [hindex] at valid
    have h := ih (first + 1) valid
    omega

theorem packedJoinAtOrdinal_contains (width blocks : Nat) (rows : Array (Array Nat))
    (skipped i j op : Nat) (available : skipped < blocks - 1)
    (hi : i < rows[1 + skipped]!.size) (hj : j < rows[blocks - (1 + skipped)]!.size)
    (hop : op < packedJoinStride (1 + skipped) (blocks - (1 + skipped))) :
    ∃ ordinal < packedJoinSplitOffset blocks rows 1 (blocks - 1),
      packedJoinAtOrdinal width blocks rows ordinal =
        (packedJoin width (1 + skipped) (blocks - (1 + skipped))
          (rows[1 + skipped]!)[i]! (rows[blocks - (1 + skipped)]!)[j]!)[op]! := by
  let left := rows[1 + skipped]!
  let right := rows[blocks - (1 + skipped)]!
  let stride := packedJoinStride (1 + skipped) (blocks - (1 + skipped))
  let rank := stride * (right.size * i + j) + op
  have hp : right.size * i + j < left.size * right.size := by
    have hmul := Nat.mul_le_mul_left right.size (show i + 1 ≤ left.size by exact hi)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm right.size left.size] at hmul
    change j < right.size at hj
    omega
  have valid : rank < packedJoinSplitSize blocks rows (1 + skipped) := by
    have hmul := Nat.mul_le_mul_left stride (show right.size * i + j + 1 ≤ _ from hp)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm stride (left.size * right.size)] at hmul
    change op < stride at hop
    change stride * (right.size * i + j) + op < left.size * right.size * stride
    omega
  refine ⟨packedJoinSplitOffset blocks rows 1 skipped + rank, ?_, ?_⟩
  · rw [show blocks - 1 = skipped + (blocks - 2 - skipped + 1) by omega]
    exact packedJoinSplitOffset_rank_lt blocks rows 1 skipped (blocks - 2 - skipped) rank valid
  · rw [packedJoinAtOrdinal_split width blocks rows skipped rank available valid]
    exact packedJoinAtSplitOrdinal_encode _ _ _ left right i j op hj hop

private theorem findPackedJoinSplit_mem (width blocks : Nat) (rows : Array (Array Nat))
    (first remaining rank : Nat)
    (valid : rank < packedJoinSplitOffset blocks rows first remaining) :
    ∃ k < remaining, ∃ left ∈ (rows[first+k]!).toList,
      ∃ right ∈ (rows[blocks-(first+k)]!).toList,
        findPackedJoinSplit width blocks rows first remaining rank ∈
          packedJoin width (first+k) (blocks-(first+k)) left right := by
  induction remaining generalizing first rank with
  | zero => simp [packedJoinSplitOffset] at valid
  | succ remaining ih =>
    rw [findPackedJoinSplit]
    by_cases here : rank < packedJoinSplitSize blocks rows first
    · rw [if_pos here]
      let left := rows[first]!
      let right := rows[blocks-first]!
      let stride := packedJoinStride first (blocks-first)
      let pair := rank / stride
      change rank < left.size * right.size * stride at here
      have stridePos : 0 < stride := by
        dsimp [stride, packedJoinStride]
        split <;> decide
      have rightPos : 0 < right.size := by
        by_contra! h
        simp [Nat.eq_zero_of_le_zero h] at here
      have hi : pair / right.size < left.size :=
        (Nat.div_lt_iff_lt_mul rightPos).2 ((Nat.div_lt_iff_lt_mul stridePos).2 here)
      have hj : pair % right.size < right.size := Nat.mod_lt _ rightPos
      have hl : left[pair / right.size]! ∈ left.toList := by
        rw [getElem!_pos left (pair / right.size) hi]
        exact Array.getElem_mem_toList hi
      have hr : right[pair % right.size]! ∈ right.toList := by
        rw [getElem!_pos right (pair % right.size) hj]
        exact Array.getElem_mem_toList hj
      have hop : rank % stride <
          (packedJoin width first (blocks-first) left[pair / right.size]!
            right[pair % right.size]!).length := by
        rw [packedJoin_length_eq_stride]
        exact Nat.mod_lt _ stridePos
      refine ⟨0, Nat.zero_lt_succ _, _, by simpa using hl, _, by simpa using hr, ?_⟩
      let outputs := packedJoin width first (blocks-first) left[pair / right.size]!
        right[pair % right.size]!
      change outputs[rank % stride]! ∈ outputs
      rw [getElem!_pos outputs (rank % stride) hop]
      exact List.getElem_mem hop
    · rw [if_neg here]
      rw [packedJoinSplitOffset] at valid
      have later : rank - packedJoinSplitSize blocks rows first <
          packedJoinSplitOffset blocks rows (first+1) remaining := by omega
      obtain ⟨k, hk, left, hl, right, hr, member⟩ := ih (first+1) _ later
      refine ⟨k+1, by omega, left, ?_, right, ?_, ?_⟩
      all_goals simpa only [show first + (k+1) = first+1+k by omega] using ‹_›

theorem packedJoinAtOrdinal_mem (width blocks : Nat) (rows : Array (Array Nat)) (rank : Nat)
    (valid : rank < packedJoinSplitOffset blocks rows 1 (blocks-1)) :
    ∃ k < blocks-1, ∃ left ∈ (rows[1+k]!).toList,
      ∃ right ∈ (rows[blocks-(1+k)]!).toList,
        packedJoinAtOrdinal width blocks rows rank ∈
          packedJoin width (1+k) (blocks-(1+k)) left right :=
  findPackedJoinSplit_mem width blocks rows 1 (blocks-1) rank valid

def decodeOrdinalFields (bits : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | count + 1, payload =>
    payload % (2^bits) :: decodeOrdinalFields bits count (payload >>> bits)

theorem drop_decodeOrdinalFields (bits count payload offset : Nat) :
    (decodeOrdinalFields bits count payload).drop offset =
      decodeOrdinalFields bits (count - offset) (payload >>> (offset * bits)) := by
  induction offset generalizing count payload with
  | zero => simp
  | succ offset ih =>
    cases count with
    | zero => simp [decodeOrdinalFields]
    | succ count =>
      simp only [decodeOrdinalFields, List.drop_succ_cons, ih, Nat.succ_sub_succ_eq_sub,
        Nat.succ_mul]
      rw [Nat.add_comm (offset * bits) bits, Nat.shiftRight_add]

theorem getElem!_map_decodeOrdinalFields (f : Nat → Nat) (bits count payload index : Nat)
    (bounded : index < count) :
    ((decodeOrdinalFields bits count payload).map f)[index]! =
      f ((payload >>> (index * bits)) % (2^bits)) := by
  have atHead : ((decodeOrdinalFields bits count payload).map f)[index]! =
      (((decodeOrdinalFields bits count payload).map f).drop index)[0]! := by
    simp only [getElem!_def, List.getElem?_drop, Nat.add_zero]
  rw [atHead, ← List.map_drop, drop_decodeOrdinalFields]
  cases h : count - index with
  | zero => omega
  | succ rest => simp [decodeOrdinalFields]

def decodeOrdinalDeltas : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | count + 1, previous, payload =>
    let (value, rest) :=
      if payload % 2 == 0 then (previous + 2, payload >>> 1)
      else if payload % 4 == 1 then (previous + 1, payload >>> 2)
      else if payload % 8 == 3 then (previous + 12, payload >>> 3)
      else
        let code := (payload >>> 3) % (2^17)
        let value := if code % 2 == 0 then previous + code/2
          else previous - (code/2 + 1)
        (value, payload >>> 20)
    value :: decodeOrdinalDeltas count value rest

def ordinalEncodedRowSize (fields : Array (Nat × Nat × Nat)) (blocks : Nat) : Nat :=
  fields[blocks]!.1

def ordinalEncodedKeyAt (width : Nat) (fields : Array (Nat × Nat × Nat)) :
    Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, blocks, index =>
    let (count, bits, payload) := fields[blocks]!
    if blocks ≤ 1 || index ≥ count then 0
    else
      packedJoinAtOrdinalWith width blocks (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt width fields fuel) ((payload >>> (bits*index)) % (2^bits))

theorem ordinalEncodedKeyAt_fuel_irrelevant (width : Nat) (fields : Array (Nat × Nat × Nat))
    (blocks : Nat) :
    ∀ first second, blocks ≤ first → blocks ≤ second → ∀ index,
      ordinalEncodedKeyAt width fields first blocks index =
        ordinalEncodedKeyAt width fields second blocks index := by
  induction blocks using Nat.strong_induction_on with
  | h blocks ih =>
    intro first second hfirst hsecond index
    cases first with
    | zero =>
      have hz : blocks = 0 := by omega
      subst blocks
      cases second <;> simp [ordinalEncodedKeyAt]
    | succ first =>
      cases second with
      | zero =>
        have hz : blocks = 0 := by omega
        subst blocks
        simp [ordinalEncodedKeyAt]
      | succ second =>
        simp only [ordinalEncodedKeyAt]
        split
        · rfl
        · apply packedJoinAtOrdinalWith_key_congr
          intro child _ smaller i
          exact ih child smaller first second (by omega) (by omega) i

def ordinalEncodedRow (width : Nat) (fields : Array (Nat × Nat × Nat)) (blocks : Nat) :
    List Nat :=
  (List.range (ordinalEncodedRowSize fields blocks)).map (ordinalEncodedKeyAt width fields blocks blocks)

theorem length_decodeOrdinalFields (bits count payload : Nat) :
    (decodeOrdinalFields bits count payload).length = count := by
  induction count generalizing payload with
  | zero => rfl
  | succ count ih => simp [decodeOrdinalFields, ih]

theorem ordinalEncodedRow_eq (width : Nat) (fields : Array (Nat × Nat × Nat))
    (blocks : Nat) (positive : 1 < blocks) (count bits payload : Nat)
    (data : fields[blocks]! = (count, bits, payload)) :
    ordinalEncodedRow width fields blocks =
      (decodeOrdinalFields bits count payload).map
        (packedJoinAtOrdinalWith width blocks (ordinalEncodedRowSize fields)
          (ordinalEncodedKeyAt width fields (blocks-1))) := by
  have hsize : ordinalEncodedRowSize fields blocks = count := by simp [ordinalEncodedRowSize, data]
  have step : blocks = blocks-1+1 := by omega
  apply List.ext_getElem (by simp [ordinalEncodedRow, hsize, length_decodeOrdinalFields])
  intro index leftBound rightBound
  have inside : index < count := by
    simpa [ordinalEncodedRow, hsize] using leftBound
  let evaluate := packedJoinAtOrdinalWith width blocks (ordinalEncodedRowSize fields)
    (ordinalEncodedKeyAt width fields (blocks-1))
  have target : ((decodeOrdinalFields bits count payload).map evaluate)[index]! =
      evaluate ((payload >>> (index*bits)) % (2^bits)) :=
    getElem!_map_decodeOrdinalFields evaluate bits count payload index inside
  rw [getElem!_pos ((decodeOrdinalFields bits count payload).map evaluate) index rightBound, Nat.mul_comm index bits] at target
  change (ordinalEncodedRow width fields blocks)[index] =
      ((decodeOrdinalFields bits count payload).map evaluate)[index]
  rw [target]
  simp only [ordinalEncodedRow, List.getElem_map, List.getElem_range]
  conv_lhs => rw [show ordinalEncodedKeyAt width fields blocks blocks index =
      ordinalEncodedKeyAt width fields (blocks-1+1) blocks index from
        congrArg (fun fuel => ordinalEncodedKeyAt width fields fuel blocks index) step]
  simp [ordinalEncodedKeyAt, data, Nat.not_le.mpr positive, Nat.not_le.mpr inside, evaluate]

def ordinalEncodedRows (width : Nat) (fields : Array (Nat × Nat × Nat)) :
    Array (Array Nat) :=
  fields.mapIdx fun blocks _ => (ordinalEncodedRow width fields blocks).toArray

theorem ordinalEncodedRows_entry (width : Nat) (fields : Array (Nat × Nat × Nat)) (blocks : Nat) :
    (ordinalEncodedRows width fields)[blocks]! = (ordinalEncodedRow width fields blocks).toArray := by
  by_cases inside : blocks < fields.size
  · simp only [ordinalEncodedRows, getElem!_def, Array.getElem?_mapIdx,
      getElem?_pos fields blocks inside, Option.map_some]
  · have outside : ¬ blocks < (ordinalEncodedRows width fields).size := by
      simpa [ordinalEncodedRows] using inside
    have empty : fields[blocks]! = (0, 0, 0) := by
      rw [getElem!_neg fields blocks inside]
      rfl
    rw [getElem!_neg (ordinalEncodedRows width fields) blocks outside]
    simp [ordinalEncodedRow, ordinalEncodedRowSize, empty]
    rfl

theorem ordinalEncodedRow_getElem! (width : Nat) (fields : Array (Nat × Nat × Nat))
    (blocks index : Nat) :
    (ordinalEncodedRow width fields blocks)[index]! =
      ordinalEncodedKeyAt width fields blocks blocks index := by
  by_cases inside : index < ordinalEncodedRowSize fields blocks
  · simp [ordinalEncodedRow, inside]
  · have outside : ¬ index < (ordinalEncodedRow width fields blocks).length := by
      simpa [ordinalEncodedRow] using inside
    rw [getElem!_neg (ordinalEncodedRow width fields blocks) index outside]
    cases blocks with
    | zero => rfl
    | succ blocks =>
      have unbounded : (fields[blocks+1]!).1 ≤ index := Nat.le_of_not_lt inside
      simp [ordinalEncodedKeyAt, unbounded]

theorem packedJoinAtOrdinalWith_encodedRows (width blocks fuel ordinal : Nat)
    (fields : Array (Nat × Nat × Nat)) (enough : blocks ≤ fuel+1) :
    packedJoinAtOrdinalWith width blocks (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt width fields fuel) ordinal =
      packedJoinAtOrdinal width blocks (ordinalEncodedRows width fields) ordinal := by
  trans packedJoinAtOrdinalWith width blocks (ordinalEncodedRowSize fields)
    (fun b index => ordinalEncodedKeyAt width fields b b index) ordinal
  · apply packedJoinAtOrdinalWith_key_congr
    intro b _ smaller index
    exact ordinalEncodedKeyAt_fuel_irrelevant width fields b fuel b (by omega) (by omega) index
  · apply packedJoinAtOrdinalWith_eq
    · intro b
      simp [ordinalEncodedRows_entry, ordinalEncodedRow]
    · intro b index
      rw [ordinalEncodedRows_entry, List.getElem!_toArray, ordinalEncodedRow_getElem!]

def checkDuplicateJoinOrdinals (join : Nat → Nat) (duplicates : List (Nat × Nat)) : Bool :=
  duplicates.all fun (ordinal, representative) => join ordinal == join representative

theorem checkDuplicateJoinOrdinals_flatten (join : Nat → Nat)
    (chunks : List (List (Nat × Nat)))
    (checked : ∀ chunk ∈ chunks, checkDuplicateJoinOrdinals join chunk = true) :
    checkDuplicateJoinOrdinals join chunks.flatten = true := by
  simp only [checkDuplicateJoinOrdinals, List.all_flatten, List.all_eq_true] at *
  intro chunk member
  exact checked chunk member

theorem duplicateJoinOrdinal_eq (join : Nat → Nat) (duplicates : List (Nat × Nat))
    (checked : checkDuplicateJoinOrdinals join duplicates = true)
    {ordinal representative : Nat} (member : (ordinal, representative) ∈ duplicates) :
    join ordinal = join representative :=
  beq_iff_eq.mp (List.all_eq_true.mp checked (ordinal, representative) member)

theorem duplicateJoinOrdinal_mem (join : Nat → Nat) (duplicates : List (Nat × Nat))
    (checked : checkDuplicateJoinOrdinals join duplicates = true)
    {ordinal representative : Nat} (member : (ordinal, representative) ∈ duplicates)
    {row : List Nat} (covered : join representative ∈ row) : join ordinal ∈ row :=
  duplicateJoinOrdinal_eq join duplicates checked member ▸ covered

theorem joinOrdinalRange_subset (join : Nat → Nat) (count : Nat)
    (representatives : List Nat) (duplicates : List (Nat × Nat))
    (checked : checkDuplicateJoinOrdinals join duplicates = true)
    (partition : List.range count ⊆ representatives ++ duplicates.map Prod.fst)
    (targets : duplicates.map Prod.snd ⊆ representatives) :
    (List.range count).map join ⊆ representatives.map join := by
  intro key member
  obtain ⟨ordinal, inRange, rfl⟩ := List.mem_map.mp member
  rcases List.mem_append.mp (partition inRange) with chosen | duplicate
  · exact List.mem_map_of_mem chosen
  · obtain ⟨⟨source, target⟩, pair, same⟩ := List.mem_map.mp duplicate
    change source = ordinal at same
    subst source
    exact duplicateJoinOrdinal_mem join duplicates checked pair
      (List.mem_map_of_mem (targets (List.mem_map_of_mem pair)))

def joinOrdinalMask : List Nat → Nat
  | [] => 0
  | ordinal :: rest => 2^ordinal ||| joinOrdinalMask rest

theorem testBit_joinOrdinalMask (ordinals : List Nat) (ordinal : Nat) :
    (joinOrdinalMask ordinals).testBit ordinal = true ↔ ordinal ∈ ordinals := by
  induction ordinals with
  | nil => simp [joinOrdinalMask]
  | cons head tail ih =>
    simp only [joinOrdinalMask, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

theorem joinOrdinalPartition_of_masks (count : Nat)
    (representatives : List Nat) (duplicates : List (Nat × Nat))
    (complete : (joinOrdinalMask representatives ||| joinOrdinalMask (duplicates.map Prod.fst)) =
      2^count - 1)
    (closed : (joinOrdinalMask representatives ||| joinOrdinalMask (duplicates.map Prod.snd)) =
      joinOrdinalMask representatives) :
    (List.range count ⊆ representatives ++ duplicates.map Prod.fst) ∧
    (duplicates.map Prod.snd ⊆ representatives) ∧
    (representatives ⊆ List.range count) := by
  have allOrdinals (ordinal : Nat) :
      ordinal ∈ representatives ∨ ordinal ∈ duplicates.map Prod.fst ↔ ordinal < count := by
    have bits := congrArg (fun mask => Nat.testBit mask ordinal) complete
    simp only [Nat.testBit_or, Nat.testBit_two_pow_sub_one] at bits
    rw [← testBit_joinOrdinalMask, ← testBit_joinOrdinalMask (duplicates.map Prod.fst),
      ← Bool.or_eq_true, bits, decide_eq_true_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro ordinal member
    exact List.mem_append.mpr ((allOrdinals ordinal).mpr (List.mem_range.mp member))
  · intro ordinal member
    have bits := congrArg (fun mask => Nat.testBit mask ordinal) closed
    simp only [Nat.testBit_or, (testBit_joinOrdinalMask _ _).mpr member,
      Bool.or_true] at bits
    exact (testBit_joinOrdinalMask _ _).mp bits.symm
  · intro ordinal member
    exact List.mem_range.mpr ((allOrdinals ordinal).mp (Or.inl member))

def packedLexKey (length key : Nat) : Nat :=
  let rec reverse : Nat → Nat → Nat → Nat
    | 0, _, reversed => reversed
    | remaining + 1, value, reversed =>
      reverse remaining (value >>> 4) (16 * reversed + value % 16)
  reverse length key 0

def mergeOverlappingJoinChunks : List (List Nat) → List Nat
  | [] => []
  | [last] => last
  | first :: second :: rest => first.dropLast ++ mergeOverlappingJoinChunks (second :: rest)

private theorem mergeOverlappingJoinChunks_head (first : List Nat) (rest : List (List Nat))
    (longEnough : 1 < first.length) :
    (mergeOverlappingJoinChunks (first :: rest)).head? = first.head? := by
  cases rest with
  | nil => rfl
  | cons second tail =>
    cases first with
    | nil => simp at longEnough
    | cons head firstTail =>
      cases firstTail with
      | nil => simp at longEnough
      | cons next more => rfl

theorem chain_mergeOverlappingJoinChunks (key : Nat → Nat) (chunks : List (List Nat))
    (sizes : ∀ chunk ∈ chunks, 1 < chunk.length)
    (each : ∀ chunk ∈ chunks, (chunk.map key).IsChain (· < ·))
    (overlap : chunks.IsChain (fun first next => first.getLast? = next.head?)) :
    ((mergeOverlappingJoinChunks chunks).map key).IsChain (· < ·) := by
  induction chunks with
  | nil => simp [mergeOverlappingJoinChunks]
  | cons first rest ih =>
    cases rest with
    | nil => exact each first (by simp)
    | cons second tail =>
      have firstLong := sizes first (by simp)
      have secondLong := sizes second (by simp)
      have hfirst := each first (by simp)
      have tailChain := ih
        (fun chunk member => sizes chunk (List.mem_cons_of_mem _ member))
        (fun chunk member => each chunk (List.mem_cons_of_mem _ member)) overlap.tail
      have firstExists : first ≠ [] := by
        intro empty
        simp [empty] at firstLong
      let shared := first.getLast firstExists
      have firstSplit : first.dropLast ++ [shared] = first :=
        List.dropLast_concat_getLast firstExists
      have tailHead : (mergeOverlappingJoinChunks (second :: tail)).head? = some shared := by
        rw [mergeOverlappingJoinChunks_head second tail secondLong, ← overlap.rel]
        rw [← firstSplit]
        simp
      obtain ⟨suffix, suffixEq⟩ := List.head?_eq_some_iff.mp tailHead
      rw [mergeOverlappingJoinChunks, suffixEq]
      rw [suffixEq] at tailChain
      rw [← firstSplit, List.map_append] at hfirst
      simp only [List.map_append, List.map_cons, List.map_nil] at hfirst ⊢
      simpa only [List.append_assoc, List.singleton_append] using
        hfirst.append_overlap tailChain (by simp)

end A394819
end

section
open A394819
namespace FaroNineRecursiveChildrenW6
def fields : Array (Nat × Nat × Nat) := #[
  (0, 0, 0),
  (1, 0, 0),
  (2, 1, 0x2),
  (6, 3, 0x19d50),
  (23, 5, 0x2d278f8a30f36f6c338bd54831040),
  (86, 7, 0x16ab529d2f24684f9de06cc972bbb66b8b10991d03c68b121c283039b263870b0dfc17aedb72e1bb66ad2cd8aefdf55a7529519f365c98eb15284c911203c70d182c509101c305080c10100),
  (430, 10, 0x2aca929ca540ca34054b3fca19589f2749b265a525e54254932448f3ecf92353f22cf794a5068c893d4f368487214f13be4e4dd9b93535665336a0832047f9287d1ec791dc751cc711bc6d1ae489186919c6591243699a418c6117d9517547516408f85b16457154531444f1353b4e63c8e99363d91636394c63762da2681894bd2d6723561cd935d85354d38d0d133ccd32cc98ce3131cc55ecc33054a521465104b3ac498b8473a4e711443394e3384df374db8b22b659941043f0f43b8a2260e4370d4330c42f0b42b0a427094230841f0741b06417054130440f0340b02407014030062488a2087a1c86a1985d926418e632152fe142f613844bb2e4b72d4b32c4af2b53e4f13a4e20f4ad2949e0e8320b619848251f44d1d4451b43d804960548d2181a0480e017fdfd7edf94650d41904409003f8fc3e8f83d8f43c8f03b8ec3a8e8398e4388e0378dc369775d5f65cdf55c5765d1f35bd6b5b5697c9f17bd6758d5f56d5754d655855d5652a4a12649122481ed7adec7a9e979d6e5b16a5a1e578de177ddd76de4789e0779dc769d975dd574dd173dcd72dc971dc570dc16fdbd6edb96ddb56cdb16bdad2a8a8298a4288a02789c2689825894248902388c2288821884208801f87c1e8781d8741c8701b86c1a86819864188601785c1685815854148501384c1284811844108400f83c0e8380d8340c8300b82c0a82809824088200781c0681805814048100380c028080180400800),
  (1724, 12, 0x35b35935735535335134f34d34b34934792234534334133f33d33b33992033733533333132f32d32b32932732532332191e91c31f31d31b31931731531331130f30d91a91891630b3093073053033012ff91491291090f5c75c62fd2fb2f92f790c2f52f32f12ef2ed2eb2e92e72e52e32e12df90a9082dd9052db2d92d79069042d52d32d19029015c55c42cf2cd2cb2c92c72c52c32c12bf8fe8fc2bd2bb2b92b72b52b32b12af2ad2ab2a92a78fa8f82a52a32a129f8f68f429d29b29929729529329128f28d28b8f28f08ee8ec8eb8e95c35c25c15c08e728928728528328127f27d27b2798e68e48e28e02772752732718df26f26d26b26926726526326125f25d25b8de8dc8da8d88d68d55bf5be8d38d18cf8d28d08ce8cd8cc8cb8ca8c98c751b51a5195185175162592572552538c425124f24d24b24924724524324123f23d23b8c22392372358c08bf5bb5ba23323122f22d22b2298bc8ba22722522322121f21d21b21921721521321120f20d20b2092072052032011ff1fd1fb1f91f71f51f31f11ef1ed1eb1e91e71e51e38b88b68b48b28b08ae1e11df1dd1db1d91d78ac8aa8a98a75b95b85b75b61d51d31d11cf8a41cd1cb1c91c71c51c31c11bf1bd1bb1b91b71b51b38a28a089f5b55b489d89c89b8995155145135125115101b11af1ad1ab1a91a78968941a58911a31a189289019f19d19b19919719519319188e88c88a8898875b15b05af5ae18f18d18b18918718588488218318117f17d17b17917717517317116f16d16b16916716516316115f15d15b15915715515315114f14d14b14914788087e87c87a87887687487287186f5ad5ac5ab5aa86d86b86c86a86986786886686586386185f86486286085e85d85b85950f50e50d50c50b50a85885785585385650950850750650550485184f84d85084e84c84b84a8498478458488468448438415a55a484083f83e83d83b83c83a83983883783583383182f83683483283082e82d82b82982782582349149048f48e48d48c48b48a48948848748648548448348248148047f47e47d47c47b14514314182013f13d13b13913781e81c81b59f59e13513313112f12d12b81881681412912712512312111f11d11b11911711511311110f10d10b10910781281080e80c80a80880680480359d59c8018007ff7fd4fd4fc4fb4fa4f94f81051031010ff7fa7f80fd0fb0f90f70f50f37f67f47f37f15995985975960f10ef0ed0eb0e90e70e50e30e10df0dd0db7ee7ec7ea7e87e67e40d90d70d50d30d10cf0cd0cb0c90c70c50c30c10bf0bd0bb0b90b70b50b30b10af0ad0ab0a90a70a50a30a109f09d09b09909709509309108f08d08b08908708508308107f07d07b07907707507307106f06d06b06906706506306105f05d05b05905705505305104f04d04b04904704504304103f03d03b03903703503303102f02d02b02902702502302101f01d01b01901701501301100f00d00b0090070050030017e27e07de7dc7da7d87d67d47d27d07ce7cc7ca7c87c67c47c27c07be7bc7ba7b87b67b57b37b17af7ad7ab59559459359259159058f58e58d58c58b58a7a97a77a87a67a57a37a179f4f74f64f54f44f34f24f14f04ef4ee4ed4ec79d79b79c79a79979758558479679579379178f79479279078e78d78b78978778578378177f77d77b78c78a78878647a47947847747647547447347247147046f46e46d46c46b46a46946846746646546477977777877677577477377177257f57e76f57d57c76d76c76b7694e54e44e34e24e14e076776576376676476276175f76075e75d75b75975c4df4de4dd4dc4db4da75775575675475375175275074f74d57757657557474b74974774574374173f73d74a74874674474274073e73c73b73973773573373172f72d72b72972772572372171f71d71b71971771571371170f4074064054044034024014003ff3fe3fd3fc3fb3fa3f93f83f73f63f53f43f33f23f13f03ef3ee3ed3ec3eb3ea3e93e83e73e63e53e43e33e23e13e03df3de3dd3dc3db3da3d93d83d73d63d53d43d33d23d13d03cf3ce3cd3cc3cb3ca3c93c83c73c63c53c43c33c23c13c03bf3be3bd3bc3bb3ba3b93b83b73b63b53b43b33b270d70c70b70a7095675667077057067047037027016ff4cd4cc4cb4ca4c94c86fd6fb6f96fc6fa6f86f76f56f66f46f35635626f16ef6ed6eb6e96e76e56e36f06ee6ec6ea6e86e66e46e26e16df6dd6db6d96d76d56d36d16cf6e06de6dc6da44c44b44a44944844744644544444344244144043f43e43d43c43b43a4394384374366cd6cb6cc6ca6c96c755d55c55b55a6c56c36c46c26c16bf6bd6bb4c14c04bf4be4bd4bc4bb4ba4b94b84b74b66b96b76b56b36b16af6b86b66b46b26b06ae6ad6ab6a96a76a56a355555455355255155054f54e54d54c54b54a6a169f69d69b69969769569369168f68d68b68968768568368167f67d67b6796776756a069e69c69a69869669469269068e68c68a68868668468268067e67c67a67867667467335a67135866f66d35635466b35235034e66934c34a34834666734466566334234066133e33c65f33a33865d65b33633465965733233032e32c65565332a32832632432232065131e31c31a31864f64d31631431231030e30c30a3083063043023002fe64b2fc6492fa6472f82f66456432f42f264163f63d63b6396372f02ee2ec2ea2e82e66356332e42e22e02de6312dc62f62d2da2d82d62d42d22d062b6292ce2cc6272ca2c86252c62c42c22c02be6236212bc2ba61f61d61b6196176152b82b62b42b22b02ae2ac2aa2a82a62a42a22a029e29c29a29829629429229028e28c28a28828628428228027e27c27a27827627427227026e26c26a26826626426226025e25c25a61325861125625425260f25024e24c60d60b24a24824624424224023e23c23a23823623460960723223060560322e22c22a2286015ff5fd5fb5f95f722622422222021e21c5f55f35f15ef5ed5eb5e95e75e55e35e15df5dd5db5d95d75d55d35d15cf5cd5cb5c921a21821621421221020e20c20a2082062042022001fe1fc1fa1f81f61f41f21f01ee1ec1ea1e81e61e41e21e01de1dc1da1d81d61d41d21d01ce1cc1ca1c81c61c41c21c01be1bc1ba1b81b61b41b21b01ae1ac1aa1a81a61a41a21a019e19c19a19819619419219018e18c18a18818618418218017e17c17a17817617417217016e16c16a16816616416216015e15c15a15815615415215014e14c14a14814614414214013e13c13a13813613413213012e12c12a12812612412212011e11c11a11811611411211010e10c10a1081061041021000fe0fc0fa0f80f60f40f20f00ee0ec0ea0e80e60e40e20e00de0dc0da0d80d60d40d20d00ce0cc0ca0c80c60c40c20c00be0bc0ba0b80b60b40b20b00ae0ac0aa0a80a60a40a20a009e09c09a09809609409209008e08c08a08808608408208007e07c07a07807607407207006e06c06a06806606406206005e05c05a05805605405205004e04c04a04804604404204003e03c03a03803603403203002e02c02a02802602402202001e01c01a01801601401201000e00c00a008006004002000),
  (8926, 14, 0x35dcd7535ccd7135bcd6d35ad4275094d69359cd65508d421507d41d358da4d506cd61c220d5f3574d5b3564d57504cd55504540f354d40d3547086353cd4d352cd49351cd45350cd4134fcd3d8c1da2134ecd39687cd3734d7084c208d3334c4d2f34b54075014d2b34a4d273494d23500d4014ffd3fd34853fb4fe4d1f4fdcd1d4fd4d1bc20307ec1f13f38bf4d19345cd154fbd3ed344d9c934453eb4fa53e7343cd0d8bed9f3671d3e54f8cd0b34253e1341d9f1670f07ac1e30768bd53df4f762ed4f6cd054f662f34f5e2eb4f553d3340cd01c1d199d8ba7073666d999665e2e7665630e33fccfd33ee2e333e4cf7c1c0cf533cccf133bcced33acce9339cce5338e2df8b6cce1337ccdd336f06ec1b0cd9335ccd5334ccd1333cccdc1ab0688b64ccb8b54cc9331e2d78b4ccc5c19a2d1330e2cf3304cbfc1922cdc18e2cb8c3230a32f4cbb32e4cb732d53cf32cccb132bccad4f35a4532acca94f2f060c178ca73294ca33284c9f3274c9b3264c973254c933245a17323cc8dc17305a322cc89321cc854f153c34f053bf4ef53bb4ee53b7320cc814ed53b3c16305631fcc7d31ecc796704c7731d4c7331c4c6f31b53af4eb59bf66f4c6b31a4c6767a4c654ead9bbc153052c14304e318cc614ea4c5f3174c5b31653a74e9704cc129993c127047664598f8c223066636302315cc55314cc51313cc4d312cc498b1cc47311539f4e7539b4e65397310cc4130fd39530f5393c113042c10303e30ee2bd30e4c3730d62bf8aecc3330c4c2f30b4c2b30a4c273094c233084c1f307538d4e2d3894e1d3854e0d3814dfcc1b3064c173054c134df537bc0f303ac0e3036c0d13794ddd3754dce2b18ab4c114dc536f8aa536d4dae2af303cc0d8aae2a74da53674d953634d8535fc0cb0318a8702f8a7702d8a7e29b8c022fe8bf22fa8be22f68a64c0b3024c074d7535b4d653578a5e29330153554d4d35168f4c03300534f4d3702ac0a30262ffda132ff5a11683f0242fed34b4d253472fe5345c08a2898a162812fdcbf566e53434d059e54cfd33d4cee2878a0e27f2fccbf12fbcbed2facbe9678d9e14ce53374cd59b34ccd3314cbf020c07b01dc06e275c06598b6626273661d9858bca2f08bba2ec8baa27189b6269c05e26f89ae267c05a265898e261897e25d8967015c04e25b895dc597161c577159c557150be72f94be32f84bdfc040bdd2f6cbd92f5cbd52f4cbd12f3cbcd2f2cbc92f1cbc5c038bc32f04bbf2ef700c2eecbb92edf00ac0262e48b88bb52eccbb12ebcbad2eacba92e9f006c010ba52e8cba12e7cb9d2e6cb992e5cb952e4cb912e3cb8d2e2cb892e1cb852e0cb812dfcb7d2decb792ddcb752dccb712dbcb6d2dacb692d9cb652d8cb612d7cb5d2d6cb592d5cb55c00b000bffaffcbfeaff82d4cb512d3cb4d2d2cb492d1cb45bfdaff42d0cb412cfcb3d2cecb39bfcaff0bfbefed8b822de8b722da2cdcb352cccb312cbefeabfa0b2d2cacb292c9cb252c8cb212c7cb1d2c6cb192c5cb152c4cb112c3efe6bf90b0d2c2cb09bf8afe1bf7e2d88b5a2d48b48b072c16fdc2c0cb012bfcafd2becaf92bdcaf5bf6afd8bf5e2d08b3afd5bf52fd3bf45c537149c517141c4f7138af32bc4aef2bb4aeb65a4ae9659cae72b96fcebf30ae32b84adf2b74adb2b66fcabf20ad78944ad52b4cad12b3cacd2b2cac9893d93b6434ac764e590b2b14ac3bf1afc4bf08ac12afe24d2af4abb892cab92adefc0bef98e5bef6fbb89258e363858df891e2c88b198dd8b08ab52accab12abcaad2aad95f2aa4aa7bee2fb62a94aa32a84a9f2a74a9b2a64a972a54a932a44a8f2a34a8b2a24a872a14a832a04a7f29f4a7b29e4a7729d4a7329c4a6f29b4a6b29a4a672994a632984a5f2975931640ca5b2966fb4becafb0bebafacbeaafa8be98a572954a532944a4f2936fa4be898dbbe86f9f63658d763562be8af22ba292ca49890e23f291ca45be72f9a290ca4128fca3dbe62f9688f623988d623188b622988ee23788ce22f88ae2278896221888e21fbe56f938876219886e2178ae22b68ad22b228eca3928dca35656ca33884ca31656595728bca2dbe42f8ebe32f8a28aca29289ca25288ca21287ca1d286ca19be22f86be10a172854a13884620d64b58ff883e20b2844a0f2834a0b2824a07281592b64a58fd63eef82be02f7ebdf6f7bbde58d3bdde20963462b08aba207633d8cd8aaa2a88a9a2a48a8af75bdce205880ef74bdcaf71bdbef6dbdae20187f5c4d7131c4b7129c4971221ff87edc477119c457111c43710af69280ca0127fe1f787cc9fd27ec9f9bda2f66bd92f6227dc9f5bd809f327c49ef27b49eb27a6f5ebd72f5a279c9e587c61ed278c9e187be1eb277ef58bd5a1e987961e1879e1e3877ef55bd4ef518776f4f87662988a5a1db875e2948a4a2908a3a28c8a289dd276ef4c27649d727549d3bd2af4827449cfbd1af4527349cb27249c727149c327061d3873c9bf26f49bbbd12f42bd02f3ebcf2f3a26e49b726d49b326c49af26b49ab26a49a726949a3268499f267499b26649972654993264498f263498b262498726149832606f38bcdaf34bccaf30bcba1cd87261c587061bd86e61b586c61cb871e1c386fe1bb86de1b386bef2dbcaef29bc9ef2586b61a98a222868a122828a0227e86ae1a789f227a89e227686961a1868e19f8676199866e197bc8e195864618d8626193863e18b861ef22bc86f1f861618185f5c417101c3f70f9c3d70f218385fe17b85e617585c617785ce16f62def1bbc6616d85a50d343458b5433d0cd62cd8b185ae167432d0c962150c7bc710c5430d0c1bc698afbc6188142fd0bd42ed0b942dd0b542cd0b142bd0ad42ad0a9429d0a5428d0a1427d09d426d099bc5e15d425d095424d09160b585960ae15b423d08d422d85760a5089421d8274215853609626ebc56f138545083420507f41f626c89aa14f41ee268899907941dd8ad41d58ab62a507361f587bbc41071629d87941bd06d41ad069419d065418d061417d05d416d059415ef0f4155851608d053414584f608584d607d04f612d81d898904d412d049bc350474115043410503f40f503bbc3103940dd03540cd03140bd02d40ad029409d025408d021407d01d406d019405ef0b4055013404500f898225e403500b402500740150036296f07628e13984d58774004fff3ff61293fed8a1627e13784ccff93fdcff561c6127bc22f063fccff13fbcfed3facfe9bc16f03bc06effbbf6efb612581b3f9cfe53f8cfe13f7e11d606611984561113f74fdb3f658436930fd73f54fd36911a42605d81568f1a3a68e1a3668d1a3268c1a2e68b1a2a68a097f25f532b4ca497b4c9c979bbe097725d53234c849734c7d31d25c496f4c6d3194c5d3154c4d31125b530f25aeef6bbd130d25a530b4c249672596ef2bbc62548948963258495f257495b25653034c0495725549534bfd2fdbbbaeecbba8951253c94d252c949251c945250c94124fc93d24ec93924dc93524cc93124bd2ef4bb52eb4ba52e74b952e34b852df4b752db4b652d74b552d34b452cf4b352cb4b252c74b152c324b492b4b052bf4af52bb4ae52b724a49272494923248491fbba2ee6bb92ee2bb82edebb72eda24752b54acc91b24652b14abd2ad4aaeed8bb5e25089389174aa52a724552a54a8eed4244c9114a8529f4a7529b243c90d242c909241c9054a652974a552934a4528f4a3528b4a25287bb4aed0bb3e24c892aecdbb32ecbbb25c3570d1c3370c9c3170c090324048ff23f48fb23e6ec6bb108f723d48f323c48ef23b48eb23a6ec2bb008e723948e323848df2376ebebaf2ebbbae6244890a24088f88db23648d723548d323448cf23348cb23248c723148c323048bf22f48bb22e6eb6bad2eb2bac2eaebab08b722d48b322c48af22b48ab22a48a722948a3228489f227489b22648972254893224488f223488b22248872214883220487f21f487b21e487721d487321c486f21b486b21a48672194863218485f217485b21648572154853214484f213484b21248472114843210483f20f483b20e483720d483320c482f20b482b20a48272094823208481f207481b20648172054813204480f203480b2024807201480320047ff1ff47fb1fe47f71fd47f31fc47ef1fb47eb1fa47e71f947e31f847df1f747db1f647d71f547d31f447cf1f347cb1f247c71f147c31f047bf1ef47bb1ee47b71ed47b31ec6eaabaa2ea6ba92ea2ba82e9eba72e9aba62e96ba52e92ba42e8eba32e8aba22e86ba12e82ba02e7e1ebc7ad1eac7a91e9c7a51e8c7a11e7c79d1e6c7991e5c7951e4c7911e3c78db9f2e7ab9e2e76b9d2e72b9c6e6fb9b6e6bb9a6e6788f223a88e223688d223288c222e88b222a88a22261e2c7891e1c785b992e621e0c7811dfc77d1dec7791ddc7751dcc7711dbc76d1dac7691d9c765b982e5eb972e5ab966e578892222888221eb956e53b952e52b946e4fb936e4b70bdc2e70b5c2c70adc2a70a5c28709dc267095c241d8c7611d7c75db922e461d6c7591d5c7551d4ee44b90ae4188522121d4474f1d3474b1d247471d14743b8fae3cb8eae381d0473f1cf473b1ce47371cd47331cc472f1cb472b1ca47271c947231c8471f1c7471b1c647171c547131c4470f1c3470b1c247071c147031c046ff1bf46fb1be6e36b8d2e32b8c2e2eb8b2e2ab8a2e26b892e23b886210883a20c882ae1fb87ae1db86dc237089c217081c1f707ae193f44fcf3f36e183f2cfc93f1cfc53f0cfc13efcfbd3eecfb93edcfb53ecee173ec62048808faf3eb4fab3ea4fa73e94fa33e84f9f3e74f9b3e64f973e54f933e44f8f3e34f8b3e24f873e14f833e04f7f3df4f7b3de4f773dd4f733dc4f6f3db4f6b3da4f673d94f633d84f5f3d74f5b3d64f573d54f533d44f4fb856e133d34f4bb852e123d24f47b846e0fb836e0bb826e073d14f433d04f3f3cf4f3b3ce4f373cd4f333cc5a206878f2f3cb4f2b6859a146849a106839a0c6829a086819a046809a0067f99fc67e86f71bd528149fd27d1bcd27b1bc5a39b812e021bbc6ed682ee001bad2791ba59b11b9d27749d46e51b8d9dd66bedfeb7f12731b8527149bd26d49ad269499d2651b7c6ddb7e9983b7e6df787e21f666061f21b6d263498525f49746d9496d259b7d2df21b5c6d5495d255494d251493d24d492d2491b4c6d11b3c6cd1b2c6c9491d245490d24148fd23d48ed23948dd23548cd23148bd22d48ad229489d225488d221487d21d486edf0b7badedb7ae1f087ba1ec87a86c71b146c31b046bf1af5a3368c5a2f68b5a2b68a6de8b79ade41aec6b91adc6b56815a0368059ff67f59fbb78ade01acc6b11abd9ad66ac6ad1aac6a91a9c6a51a8c6a1675d9d5674d9d1673d9cd66a59a766959a3668599fb77addcb76add965fd97db75edd587a21e665ed97965de1e265d597365c61deb74edd1b74add0b73edcd705dc167055c14704dc12b72edc97045c10703dc0e7035c0c1a7c69d1a6c699654edc6b7106971a546931a4592563dedc2b70068f1a3468b1a246871a16dbeb6f18cbb6eedb963261d287421ce1a0c68119fc67d19ec67919dc67519cc67119bc66d19ac669199c665653594b65259476515943b6dadb4b6cadb0b6badacb6aada8198c661197c65d196c659195c655194c651193c64d192c649191c645190c64118fc63d18ec63918dc63518cc63118bc62d18ac629189c625188c621187c61d186c619185c615184c611183c60d182c609181c605180c60117fc5fd17ec5f917dc5f517cc5f117bc5ed17ac5e9179c5e5178c5e1177c5dd176c5d9175c5d5174c5d1173c5cd172c5c9171c5c5170c5c116fc5bd16ec5b916dc5b516cc5b116bc5ad16ac5a9169c5a5168c5a1167c59d166c599165c595164c591163c58d162d91f63c591d63bd91b63b591963ad91764558e9639eda6b692da2b682d9eb672d9ab662d96b652d92b642d8eb632d8ab622d86b612d82b602d7eb5f2d7ab5e6d77b5d6d73b5c6d6f631d8c5b5b6d6b87321ca87221c687121c287021be86f21ba86e21b6630d8c162fe1b262f58bb62e61aeb5a6d67b5a2d66b596d63b586d5f702dc0a7025c08701dc067015c04700dc027005c00b576d5bb572d5ab566d5786921a2868219eb556d53b552d52b546d4f867219a8662196b53589db526d473ca4f273c96d4cb528f233c8589bb522d463c7d86db516d433c75841604e1948648f1b3c6583f604618eb506d3f3c5cf153c4cf113c3e18c8628f0d3c2cf098622186b4f6d3bb4e4f073c14f033c06d3cb4ead383bfcefdb4ded35b4ced31b4bed2db4acefb3be4ef73bd4ef33bc4eef3bb4eeb3ba4ee73b94ee33b84edf3b74edb3b64ed73b54ed33b44ecf3b34ecb3b24ec73b159f267c0ec33b04ebf67a19e667919e267819de67719da67619d667519d267419ce673217c85e9899625ed2561ad869b4a2d26b491895624d891623d88d622d8676195863618585f6176d23b486d1fb476d1bb466d1760f580f60ed80d60e580b60dd80960d580785d9833601583167219c660bd9c267019be66f19ba66e180360059b266c19ae66b19aa66a19a666919a2668199eb456d13b446d14b44ad10b43ed0d85b216a85a2166b42e164858ad09b422d07858215eb416d03b406d04b40ad00b3fe15c856acfdb3ee158855a154854acf9b3decf8b3dacf5b3cdbf36fc9bf16fc1bef6fbacf1853214ab3beceeb3b6148851acebb3a6ceab3a2ce7b396144850a14084face3b38ace184f213ab37ecddb36ecd9b35ecdeb372cdab362cd6b356cd384e213684d2132b346ccfb33613084ba12c84aa128849accbb326cc7b316cc3b306ccab322cc6b312cc2b302cbfb2f6cbbb2e6cb7b2d6cb3b2c6cafb2b6cabb2a6ca7b296ca3b286c9fb276c9bb266c97b256c9358cd63258c563058bd62e58b562c58ad62a58a5628589d6265895624588d6225885620587d61e587561c586d61a5865618585d6165855614584d6125845610583d60e583560c582d60a5825608581d6065815604580d602580560057fd5fe57f55fc57ed5fa57e55f857dd5f657d55f457cd5f257c55f057bd5ee57b55ec57ad5ea57a55e8579d5e657955e4578d5e257855e0577d5de16252174854587b240585160ec8e484e1054844581483e103483520b15fc57db232101b22e0ff843210a15ec579482520748160fb480d20115dc57547fec88b21857315c6c8483c60ed15bc56d47f51fb47e51f747d51f347c51ef83be0eb15ac569159c565158c56147b51eb47a51e747951e347851df47751dbb20ac80b1fe0d1b1f60cf842210684121028336c7b832ec7a83260c5b1e6c77831e0c36f85be06f7dbde6f75bdc157c55d156e0bf82ec559155c555b1d2c72b1c0553154454f1536c6eb1b054b82e60b5152454782de0b3b1aac69b19ec6582c60ad82be0ab83f20fa83e20f683d20f21514543150453f14f453b14e4537829e0a3827e09b825e09314d453314c452f14b452b14a4527b18ac60b17ac5cb16ac58b15ac541494523148451f147451b14645171454513144450f143450b1424507141450314044ff13f44fb13e44f713d44f313c44ef13b44eb13a44e713944e313844df1376c52b142c4eb132c4ab122c46b112c42b1020918236089821608181f607981d607181b60698196061817605981560518136049811604180f6039823e08b821e08381fe07b81de07381be06b819e063817e05b815e053813e04b811e04380fe03b80dec3fb0f603580c602d80a60258086c3bb0e6c37b0d6c33b0c603380be02b809e023807e0f083ba0ec83aa0e8839a0e4838a0e0837a0dc836a0d8835a0d4834ac2f8076019806e017b0bac2db0ae015804600d8026013803e00b801dbdb6f69bd96f61bd76f5ac298014ebd800cebbb0a0eb9b09dffd3adceb57feceb383320ca3ac4eafb096c237fd5ff13ab4eab3aa5ff37fbcea73a96c24b088ea3b086c1fb076c1bb066c173a84e9f3a74e9b3a64e973a54e937f35fc97f15fc13a44e8f3a34e8b3a24e873a159686598e833a04e7f657995c656995865599546549950653994c6529948651994465084db13651d5474c4d71356c14b0491d1473c4d313451cd472d1c9471c4cf13344cb1326c10b03ac0db02e0c082fa0bc82e91c5470d1c146fd1bd46ec4c713151b946dd1b546cd1b146bc4c31306c08b0191ad46ad1a9469d1a5468d1a1467d19d466d199465d195464d191463d18d462d189461d185460d18112fc4bd12ec4b945fd17d45ed17945dd17545cd17145bd16d45ad169459d165458d161457d15d456d159455d155454d151453d14d452d149451d145450d14144fd13d44ed13944dd13544cd13144bd12d44ad129449d125448d121447d11d446d119445d115444d111443d10d442d109441d105440d10143fd0fd43ed0f943dd0f543cd0f143bd0ed43ad0e9439d0e5438d0e1437d0dd436d0d9435d0d512dc4b512cc4b112bc4ad12ac4a9129c4a5128c4a1b012c02b002bfeaff6bfb82e20b682d20b2afe6bf7afe2bf6afd6bf3afc6bef6f3dbce6f35bcc6f2dbca6f25bc86f1dbc66f15bc4127c49d126c499125c495124c491123c48d122c489afb2beaafa2be6af92be2121c485120c48111fc47d11ec47911dc47511cc47111bc46d11ac469119c465af82bdeaf72bdaaf62bd6af56bd3af46bcfaf36bcb82a20a682920a2828209e827209a82620968252092118c461117c45d116c459115c455114c451113c44d112c449111c445110c44110fc43d10ec43910dc43510cc43110bc42d10ac429109c425108c421107c41d106c419105c415104c411103c40d102c409af22bc6af12bc2af02bbeaef2bbaaee2bb6aed2bb2aec2baeaeb2baaaea2ba6ae92ba2ae82b9eae70407101440310043ff0ff43fb0fe43f70fd43f30fc43ef0fb43eb0fa43e70f943e30f843df0f743db0f643d70f543d30f443cf0f343cb0f243c70f143c30f043bf0ef43bb0ee43b70ed43b30ec43af0eb43ab0ea43a70e943a30e8439f0e7439b0e643970e543930e4438f0e3438b0e243870e143830e0437f0df437b0de43770dd43730dc436f0db436b0da43670d943630d8435f0d7435b0d643570d543530d4434f0d3434b0d243470d143430d0433f0cf433b0ce43370cd43330cc432f0cb432b0ca43270c943230c8431f0c7431b0c643170c543130c4430f0c3430b0c243070c143030c042ff0bf42fb0be42f70bd42f30bc42ef0bb42eb0ba42e70b942e30b842df0b742db0b642d70b542d30b442cf0b342cb0b242c70b142c30b042bf0af42bb0ae42b70ad42b30ac42af0ab42ab0aa42a70a942a30a8429f0a7429b0a642970a542930a4428f0a3428b0a242870a142830a0427f09f427b09e427709d427309c426f09b426b09a42670994263098425f097425b09642570954253094424f093424b09242470914243090423f08f423b08e423708d423308c422f08b422b08a42270894223088421f087421b08642170854213084420f083420b0824207081420308041ff07f41fb07e41f707d41f307c41ef07b41eb07a41e707941e307841df07741db07641d707541d307441cf07341cb07241c707141c307041bf06f41bb06e41b706d41b306c41af06b41ab06a41a706941a3068419f067419b06641970654193064418f063418b06241870614183060417f05f417b05e417705d417305c416f05b416b05a41670594163058415f057415b05641570554153054414f053414b05241470514143050413f04f413b04e413704d413304c412f04b412b04a41270494123048411f047411b04641170454113044410f043410b0424107041410304040ff03f40fb03e40f703d40f303c40ef03b40eb03a40e703940e303840df03740db03640d703540d303440cf03340cb03240c703140c303040bf02f40bb02e40b702d40b302c40af02b40ab02a40a702940a3028409f027409b02640970254093024408f023408b02240870214083020407f01f407b01e407701d407301c406f01b406b01a40670194063018405f017405b01640570154053014404f013404b01240470114043010403f00f403b00e403700d403300c402f00b402b00a40270094023008401f007401b00640170054013004400f003400b002400700140030006b9aae62b96ae52b92ae42b8eae32b8aae22b86ae12b82ae02b7eadf2b7aade2b76add2b72adc2b6eadb2b6aada2b66ad92b62ad82b5ead72b5aad62b56ad52b52ad42b4ead32b4aad22b46ad12b42ad02b3eacf2b3aace2b36acd2b32acc2b2eacb2b2aaca2b26ac92b22ac82b1eac72b1aac62b16ac52b12ac42b0eac32b0aac22b06ac12b02ac02afeabf2afaabe2af6abd2af2abc2aefabb6aebaba6ae7ab96ae3ab86adfab76adbab66ad7ab56ad3ab46acfab36acbab26ac7ab16ac3824208e823208a82220868212082820207e81f207a81e207681d207281c206e81b206a81a20668192062818205e817205a81620568152052814204e813204a81220468112042810203e80f203a80e2036ab06abfaaf6abbaae6ab7ab02abeaaf2abaaae2ab6aad6ab3aac6aafaab6aabaaa6aa7aa96aa3aa86a9f6f0dbc26f05bc06efdbbe6ef5bbc6eedbba6ee5bb86eddbb66ed5bb46ecdbb26ec5bb06ebdbae6eb5bac6eadbaa6ea5ba86e9dba66e95ba46e8dba26e85ba0aa76a9b39f4e7baa72a9a39e4e77aa66a9739d4e73807201a806201639c4e6f39b4e6baa56a93aa46a8f39a4e673994e633984e5faa52a92aa42a8e3974e5b3964e573954e53aa36a8baa26a87aa16a83aa06a7fa9f6a7ba9e6a773944e4f3934e4b3924e473914e433904e3f38f4e3b38e4e3738d4e3338c4e2f38b4e2b38a4e273894e233884e1f3874e1b3864e173854e133844e0f3834e0b3824e073814e033804dff37f4dfb37e4df737d4df337c4def37b4deb37a4de73794de33784ddf3774ddb3764dd73754dd33744dcf3734dcb64e99383724dc7371593064b992c64a992864999246489920647991c64699186459914370cdc136fcdbd36ecdb936dcdb536ccdb136bcdad36acda9369cda5368cda1367cd9d366cd99365cd95364cd91363cd8d362cd89361cd85360cd8135fd90c6428d7d35ecd79640990063f98fc63e98f863d98f463c98f063b98ec63a98e8639aa75a9cea74a9caa718012002a9be0007ffaa6da9aea6ca9aaa69a99db936e49b916e41b8f6e3aa657fe1ff6a98ea61a97ea5da98aa60a97aa5ca96ea597fd1ff27fc1feea95ea557fb1fea7fa1fe6a94ea51a93ea4da92ea49a91ea45a90ea41a94aa50a93aa4ca92aa48a91aa44a90aa40a8fea3da8eea39a8dea35a8cea31a8bea2da8aea29a89ea25a88ea21a87ea1da86ea19a85ea15a84ea11a83ea0da82dfe47f89fe07f79fdc7f69fd87f595dd57715db57695d957615d757595d557515d357495d157415cf57395cd57315cb57295c957215c757195c557115c357095c157015bf56f95bd56f15bb56e95b956e15b756d95b556d15b356c95b156c15af56b95ad56b15ab56a95a956a15a756995a556915a356895a1568159f567959d567159b56695995661597565959556515935649591564158f563958d563158b56295895621fbd5ffd7fd7eed7fb5fe57f7a822a067ed5fb37ec5fada815faf7eadfbc7ee9fa9a80d7d15f3dfa75f357cb5f25fb65fd57f35fc57efa8029ff5f1d7c55f0d7c17ec97ed7e969fb5fadfa35fa57e7a7f29faa7e5fa17e769f7a7d57bf5ef5f9f7e6d7bb5ee5fae6e05b806dfdb7e6df5b7c7e669f37e55f917e5df937e3e9f27e35f897e2df877e15f817df69f1a7bdf837dfdf7b6dedb7a6de5b786dddb76a7b5f797dd5f777dce9ec7dc5f6d7dbdf6ba7adf697d95f677d8dfa47e8a9e9a79df617d75f597d55f517d35f497d15f5f7d6df577d4df4f7d2df477d0e9e8a79a9e5a78e9e1a77e9dda76df417cf5f397cd5f317cb5f297c95f217c75f197c55f117c35f097c15f017bf5ef97bd5ef17bb5ee97cfdf3b7cddf337cbdf2b7c9df237c7df1b7c5df137c3df0b7c1df037bfd8b662d18b262c18ae62b18aa62a18a662918a2628189e627189a62618966251892624188e623188aa7657a35dd57a15dcd79f5dc579d5dbd79b5db69d8a75a9d4a74df987e5a9d1a73d7475c656eb5af568f59857455c5d6e95aed68d597d7435c556e75ae568b59757415c4d6e55add689596d73f5c456e37e496b55a1d6597e397995dad7975e557695d9d7935d969cca72a9c9a71d73d5c3d6e15acd685595d73b5ce570d5c2d6df5b756b15abd6835955681594d7375c256db7e296ad59fd6517e197915d8e9c15e3d7615e3578b5d7d75da7129c2a7029bfa6f69bba6e69b7a6d69b35cd57075b656ab59f564f5ccd7055b5d6a959ed64d5cc572f5c0d7015b556d37e096a75a95679621988459dd88061f987c61e987861d964b592587061b986c61a986861998646189860617985c5f969af5f8e9b0a6ba9ada6ad7b75ed5f767dd1f725f857df5f757db5f657d75f557d3a6a29a6a6969a35ecd7b15ebd7ad5eadf6e5ea57a75e95f6aa68699fa68299ea67699ba6669976da5b686d9db666d95b646d8db626d85b606d7db5ea656993a64698fa63698b5e2575b5e1d759a652992a64298ea63298aa622986a616983a60697fa5f697b7d81f5e7d71f5a7d61f567d51f527d41f4e7d31f4aa5e69775cb56ff5b456a359d56475cad6fd5b3df465a856735915f425e16973a5c5783a5b696ba5a6967a5969635d5d755a57695ba566957a556953a54694fa53694ba5257815d4d77f5d4577d5d3d77b5d357795ddd74b5d26974a5ca970a5ba96ca5aa968a59a964a58a960a57a95ca56a958a55a954a54a950a53a94ca52a948a51e945a50e941a4fe93da4ee939a4de935a4ce931a4be92da4ae929a49e925a48e921a47e91da46e919a45e915a44e911a43e90da42e909a41e905a40e901a3fe8fda3ee8f9a3de8f5a3ce8f1a3be8eda3ae8e9a39e8e5a38e8e1a37e8dda36e8d9a35e8d5a34e8d1a33e8cda32e8c9a31e8c5a30e8c1a2fe8bda2ee8b9a2de8b5a2ce8b1a2be8ada2ae8a9a29e8a5a28e8a1a27e89d5ca57275bed6f95b356cb5a7d69d59c564359bd64150b942c50a942850994245089420507941c506941850594145049410503940c5029408501940450094004ff93fc4fe93f84fd93f44fc93f04fb93ec4fa93e84f993e44f893e04f793dc4f693d84f593d44f493d04f393cc4f293c84f193c44f093c04ef93bc4ee93b84ed93b44ec93b04eb93ac4ea93a84e993a44e893a04e7939c4e693984e593944e493904e3938c4e293884e193844e093804df937c4de93784dd93744dc93704db936c4da93684d993644d893604d7935c4d693584d593544d493504d3934c4d293484d193444d093404cf933c4ce93384cd93344cc93304cb932c4ca93284c993244c893204c7931c4c693184c593144c493104c3930c4c293084c193044c093004bf92fc4be92f84bd92f44bc92f04bb92ec4ba92e84b992e44b892e04b792dc4b692d84b592d44b492d04b392cc4b292c84b192c44b092c04af92bc4ae92b84ad92b44ac92b04ab92ac4aa92a84a992a44a892a04a7929c4a692984a592944a492904a3928c4a292884a192844a0928049f927c49e927849d927449c927049b926c49a926849992644989260497925c496925849592544949250493924c49292484919244490924048f923c48e923848d923448c923048b922c48a922848992244889220487921c486921848592144849210483920c48292084819204480920047f91fc47e91f847d91f447c91f047b91ec47a91e847991e447891e047791dc47691d847591d447491d047391cc47291c847191c447091c046f91bc46e91b846d91b446c91b046b91ac46a91a846991a446891a0467919c466919846591944649190463918c46291884619184460918045f917c45e917845d917445c917045b916c45a916845991644589160457915c456915845591544549150453914c45291484519144450914044f913c44e913844d913444c913044b912c44a912844991244489120447911c446911844591144449110443910c44291084419104440910043f90fc43e90f843d90f443c90f043b90ec43a90e843990e443890e043790dc43690d843590d47b95ee3a269ee17b7dedda265edb7b91ee2a25e896a255ee07b79ed97b568937b5ded3a249ed17b3decd7b26891a23decb7b1db396ce1b376cd9b356cd288da22dec57b05ebd7b0debf7aee88ca229eb97ad5eb77ace889a21deb17b61ed67abded47b4a885a2128837b41ecea20687f7ab5ea97a95ea17a75e997a55e917aadea77a8de9f7a6de977a4de8fa20287ea1f687ba1e6877a1d68737a35e897a15e8179f5e7979d5e7179b5e697a2de877a0de7f5ff97fc5fe97f85fd97f45fc97f05fb97ec5fa97e85f997e45f897e05f797dc5f697d85f597d45f4a871a1be86da1c286ea1b286ba1a68677b11ec27b01ebe7af1ebaa196863a192862a18685f7ae1eb67ad1eb2a17685ca16e8596cb5b2c6cadb2a6ca5b28a15e855a14e851a13e84da12e849a15a854a14a850a13a84ca12a848a11e8457ab1eaa7aa1ea6a10e841a0fe83da0ee8397a91ea27a81e9e7a71e9a7a61e967a51e927a41e8ea0de835a0ce831a0be82da0ae829a09e825a0da834a0ca830a0ba82ca0aa828a09a824a08e821a07e81da06e819a05e815a04e811a03e80da02e809a01e805a00e8019ffe7fd9fee7f99fde7f59fce7f19fbde8c7a29e887a19e847a09e8079f953154c152f54b952d54b152b54a952954a1527549952554915235489521548151f547951d547151b54695195461517545951554515135449511544150f543950d543150b5429509542150754195055411503540950154014ff53f94fd53f14fb53e94f953e14f753d94f553d14f353c94f153c14ef53b94ed53b14eb53a94e953a14e753994e553914e353894e153814df53794dd5371e657985e63797e7ec9fa9e5d79667e99f9de5b795de647989e607979e5579467e59f8de53793e7e49f89e4d7925e4579067e19f7e7dd9f6de4b791de4378fdb1b6c69b196c61b176c59b156c51b136c49b116c41e3d78e5e3578c5e2d78a67d99f5de3b78dde3378bde2b789e7d89f59e257885e1d7865e1578467d59f4de23787de1b785de13783de547949e507939e0d7825e057805dfd77e5df577c5ded77a5de57785ddd7765dd57745dcd7725dc57705dbd76e5db59f467cf9f367cb782de07780ddff77eddf777cddef77adde7778dddf776ddd7774ddcf772ddc7770ddbf76eddb776ce7d09f3a7cc9f29db176b5da97695da17675d997655d917635d897615d8175f5d7975d5d7175b5d697595d617575d597555d517535d497515d4174f5d3974d5d3174b5d297495d217475d197455d117435d097415d0173f5cf973d5cf173b5ce97395ce17375cd97355cd17335cc97315cc172f5cb972d5cb172b5ca97295ca17275c997255c917235c897215c8171f5c7971d5c7171b5c697195c6171767c99f1e7c59f0e7c19efe7bd9eee7b99ede7b59ecddaf76adda7768dd9f766dd97764dd8f762dd87760dd7f75edd7775cdd6f75add67758dd5f756dd57754dd4f752dd47750dd3f74edd3774cdd2f74add27748dd1f746dd17744dd0f742d7a25e8179e5e7179a5e617965e517925e4178e5e3178a5e217865e117825e0177e5df177a5de177673bdceb739dce3737dcdb735dcd3733dccb731dcc372fdcbb72ddcb372bdcab729dca3727dc9b725dc93723dc8b721dc8371fdc7b71ddc735dd17725dc176e5db176a5da17665d917625d8175e5d7175a5d617565d517525d4174e5d3174a5d227b19ebe7ad9eae7a99e9e7b09eba7ac9eaa7a89e9a7a59e8e7a19e7e79d9e6de3c78e9e3878d9e3478c9e3078b9e2c78a9e28789a7999e5e7959e4e7919e3e7989e5a7949e4a7909e3a78d9e2e7899e1e7859e0e7819dfe77d9dee7799dddb036c09b016c01aff6bf9afd6bf1afb6be9af96be1af76bd9af56bd1af36bc9af16bc1aef6bb9aed6bb1aeb6ba9ae96ba1ae76b99ae56b91ae36b89ae16b827759dce7719dbe76d9dae7699d9e7659d8e7619d7e75d9d6e7599d5e7559d4e7519d3e74d9d2e7499dd27729dc276e9db276a9da27669d927629d8275e9d7275a9d627569d527529d4274e9d3274a9d227479d167439d0673f7831e0a9cf673b9ce67377821e069cd67339cc672f7811e027801dfe77f1dfa9cb672b77e1df69ca67279c967239c8671f9c7671b77d1df277c1dee77b1dea77a1de67791de27781dde7771dda7761dd67751dd27741dce7731dca7721dc67711dc27701dbe76f1dba76e1db676d1db29c6671735da7159c4cd749c4670f9c3670b35c8d709c267079c1670335b8d6c35aa7019bfe6fd9becd683598d64358a6f935826f79bd4d5e9bce6f19bbe6ed3570d5a9bae6e99b9cd58355a6e59b8cd54354a6e135426df9b766db9b64d4e35326d79b566d39b44d4a35226cf9b34d4635126cb9b266c79b166c39b04d423500d3e34f0d3a34e26bf9af4d3634d26bb9ae66b79ad66b334c8d3034b8d2c9ac66af9ab66ab9aa66a79a94d2a34a0d263490d2234826a33478d1c3468d183458d143448d103438d0c3428d08341a6a19a7e69d341269b9a666979a54d0234026939a44cfe9a3e68d33f268b9a24cfa33e268733da6859a0e68199fccf433ca67d99ee67999de67599ce67199be66d99ae669999ccf033b8cec33a8ce8339a665998e661997cce43388ce0337a65d996ccdc336a659995ccd8335a655994e651993ccd43348cd09934cce3330cca3320cc6331264b330a649991ccc032fa645990e64198fccbc32ea63d98ee63932e0cb698de63598ce63132d0cb232c0cae32b262f98b4caa32a262b98a66279894ca63292623988661f987661b98666179856613984660f983660b9824ca23280c9e3270c9a3260c963250c9232426079814c8e32326039804c8a32225ff97f4c863210c823200c7e31f0c7a31e0c7631d0c7231c0c6e31b0c6a31a0c6631925fb97e65f797d4c6231825f397c65ef97b65eb97a4c5e3170c5a3160c563150c523140c4e3130c4a3120c463110c423100c3e30f0c3a30e0c3630d0c3230c0c2e30b0c2a30a0c263090c223080c1e3070c1a3060c163050c123040c0e30325e7302a5e53020c06978e5e1977e5dd976e5d930125d73008c002ffa5d5974e5d12ff25cf97365cb2fea5c9971e5c5970e5c196fe5bd96ee5b92fe0bf62fd0bf22fc0bee2fb0bea2fa25b796d4be696ce5b196bcbe42f88be096b4bde96ae5a9969e5a52f70bda2f625a3968659f967659b966659796565939644bd62f50bd22f40bce2f30bca2f20bc6963cbc42f08bc02ef8bbc9634bba962e5892ee0bb6961e585960e5812ed0bb295fe57d95ee5792ec0bae2eb0baa95de5752ea0ba695ce57195be56d95ae569959e565958e561957e55d2e90ba22e80b9e2e70b9a956e559955e555954e551953e54d952e549951e545950e54194fe53d94ee53994de53594ce53194be52d94ae529949e525948e521947e51d946e519945e515944e511943e50d942e509941e505940e5012e60b962e50b922e40b8e2e30b8a2e20b862e10b822e00b7e2df0b7a2de0b762dd0b722dc0b6e2db0b6a2da0b662d90b622d824ff93f64fb93e64f793d4b5e2d70b5a2d60b562d50b522d40b4e2d30b4a2d20b462d124f393c4b422d024ef93b64eb93a4b3e2cf0b3a2ce0b362cd0b322cc0b2e2cb0b2a2ca0b262c90b222c80b1e2c70b1a2c60b162c50b122c40b0e2c30b0a2c224e72c1a4e5938e4e12c124df93764db93664d793564d393464cf93364cb93264c79314b022c00afe2bf0afa2be0af62bd0af22bc0aee2bb0aea2ba0ae62b90ae22b80ade2b70ada2b60ad62b50ad22b40ace2b30aca2b20ac62b10ac22b00abe2af0aba2ae0ab62ad0ab22ac0aae2ab0aaa2aa0aa62a90aa22a80a9e2a70a9a2a60a962a50a922a40a8e2a30a8a2a20a862a10a822a00a7e29f0a7a29e0a7629d0a7229c0a6e29b0a6a29a0a662990a622980a5e2970a5a2960a562950a522940a4e2930a4a2920a462910a422900a3e28f0a3a28e0a3628d0a3228c0a2e28b0a2a28a0a262890a222880a1e2870a1a2860a162850a122840a0e2830a0a2820a0628124c32808a0093049fe92fe4bd92ec9fc27ea4b927e09f627d09f292dc9f027b89ec92d64b327a89e827989e427889e0277a4b192be4ad92ae4a9929e4a5928e4a1927c9dc927649b926649727689d827589d427489d0273a495924e491923e48d922e489921e485920e48191fe47d91ee47991de47591ce47191be46d91ae469919e465918e461917e45d916e45927309ca27209c627109c227009be26f09ba26e09b626d09b226c09ae26b09aa26a09a626909a2268099e267099a26609962650992264098e263098a26209862610982260097e25f097a25e097625d097225c096e25b096a25a09662590962258095e257095a25609562550952254094e253094a25209462510942250093e24f093a24e093624d093224c092e24b092a24a09262490922248091e247091a24609162450912244090e243090a2420906241090224008fe23f08fa23e08f623d08f223c08ee23b08ea23a08e623908e223808de23708da23608d623508d223408ce23308ca23208c623108c223008be22f08ba22e08b622d08b222c08ae22b08aa22a08a622908a2228089e227089a22608962250892224088e223088a22208862210882220087e21f087a21e087621d087221c086e21b086a21a08662190862218085e217085a21608562150852214084e213084a21208462110842210083e20f083a20e083620d083220c082e20b082a20a08262090822208081e207081a20608162050812204080e203080a2020806201080220007fe1ff07fa1fe07f61fd07f21fc07ee1fb07ea1fa07e61f907e21f807de1f707da1f607d61f507d21f407ce1f307ca1f207c61f107c21f007be1ef07ba1ee07b61ed07b21ec07ae1eb07aa1ea07a61e907a21e8079e1e7079a1e607961e507921e4078e1e3078a1e207861e107821e0077e1df077a1de07761dd07721dc076e1db076a1da07661d907621d8075e1d7075a1d607561d507521d4074e1d3074a1d207461d107421d0073e1cf073a1ce07361cd07321cc072e1cb072a1ca07261c907221c8071e1c7071a1c607161c507121c4070e1c3070a1c207061c107021c006fe1bf06fa1be06f61bd245791546f21bc24531bb86ec1ba86e81b986e41b886e0914644f91346de1b7244b91246da1b606d61b506d21b406ce1b306ca1b206c6911c6c41b0a445910e44190fc6c090f46be1af06ba1ae06b61ad06b21ac06ae1ab06aa1aa06a61a906a21a8243b90e643790d643390c642f90b642b90a64279096423908641f907641b906469e1a7069a1a606961a506921a4068e1a3068a1a206861a106821a0067e19f067a19e067619d067219c066e19b066a19a06661990662198065e197065a19606561950652194064e193064a19206461910642190063e18f063a18e063618d063218c062e18b062a18a06261890622188061e187061a18606161850612184060e183060a1820606181060218005fe17f05fa17e05f617d05f217c05ee17b05ea17a05e617905e217805de17705da17605d617505d217405ce17305ca17205c617105c217005be16f05ba16e05b616d05b216c05ae16b05aa16a05a616905a2168059e167059a16605961650592164058e163058a905e415904e411903e40d902e409901e405900e4018ffe3fd8fee3f98fde3f58fce3f18fbe3ed8fae3e98f9e3e58f8e3e18f7e3dd8f6e3d98f5e3d58f4e3d18f3e3cd8f2e3c98f1e3c58f0e3c18efe3bd8eee3b98ede3b58ece3b18ebe3ad8eae3a98e9e3a58e8e3a18e7e39d8e6e3998e5e3958e4e3918e3e38d8e2e3898e1e3858e0e3818dfe37d8dee3798dde3758dce3718dbe36d8dae3698d9e3658d8e3618d7e35d8d6e3598d5e3558d4e3518d3e34d8d2e3498d1e3458d0e3418cfe33d8cee3398cde3358cce3318cbe32d8cae3298c9e3258c8e3218c7e31d8c6e3198c5e3158c4c5881618584160858015f857c15e857815d857415c857015b856c15a856815985641588560157855c156855815585541548550153854c15285481518544150854014f853c14e853814d853414c853014b852c14a852814985241488520147851c146851814585141448510143850c14285081418504140850013f84fc13e84f813d84f413c84f013b84ec13a84e813984e413884e013784dc13684d813584d413484d013384cc13284c813184c413084c012f84bc12e84b812d84b412c84b012b84ac12a84a812984a412884a0127849c126849812584941248490123848c12284881218484120848011f847c11e847811d847411c847011b846c11a846811984641188460117845c116845811584541148450113844c11284481118444110844010f843c10e843810d843410c843010b842c10a842810984241088420107841c106841810584141048410103840c1028408101840410084000ff83fc0fe83f80fd83f40fc83f00fb83ec0fa83e80f983e40f883e00f783dc0f683d80f583d40f483d00f383cc0f283c80f183c40f083c00ef83bc0ee83b80ed83b40ec83b00eb83ac0ea83a80e983a40e883a00e7839c0e683980e583940e483900e3838c0e283880e183840e083800df837c0de83780dd83740dc83700db836c0da83680d983640d883600d7835c0d683580d583540d483500d3834c0d283480d183440d083400cf833c0ce83380cd83340cc83300cb832c0ca83280c983240c883200c7831c0c683180c583140c483100c3830c0c283080c183040c083000bf82fc0be82f80bd82f40bc82f00bb82ec0ba82e80b982e40b882e00b782dc0b682d80b582d40b482d00b382cc0b282c80b182c40b082c00af82bc0ae82b80ad82b40ac82b00ab82ac0aa82a80a982a40a882a00a7829c0a682980a582940a482900a3828c0a282880a182840a0828009f827c09e827809d827409c827009b826c09a826809982640988260097825c096825809582540948250093824c09282480918244090824008f823c08e823808d823408c823008b822c08a822808982240888220087821c086821808582140848210083820c08282080818204080820007f81fc07e81f807d81f407c81f007b81ec07a81e807981e407881e007781dc07681d807581d407481d007381cc07281c807181c407081c006f81bc06e81b806d81b406c81b006b81ac06a81a806981a406881a0067819c066819806581940648190063818c06281880618184060818005f817c05e817805d817405c817005b816c05a816805981640588160057815c056815805581540548150053814c05281480518144050814004f813c04e813804d813404c813004b812c04a812804981240488120047811c046811804581140448110043810c04281080418104040810003f80fc03e80f803d80f403c80f003b80ec03a80e803980e403880e003780dc03680d803580d403480d003380cc03280c803180c403080c002f80bc02e80b802d80b402c80b002b80ac02a80a802980a402880a0027809c026809802580940248090023808c02280880218084020808001f807c01e807801d807401c807001b806c01a806801980640188060017805c016805801580540148050013804c01280480118044010804000f803c00e803800d803400c803000b802c00a802800980240088020007801c006801800580140048010003800c002800800180040008000)]
end FaroNineRecursiveChildrenW6
end

section
namespace A394819

def ordinalEncodedKeyAtCached (width limit : Nat) (fields : Array (Nat × Nat × Nat))
    (cached : Nat → Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, blocks, index =>
    let (count, bits, payload) := fields[blocks]!
    if blocks ≤ 1 || index ≥ count then 0
    else if blocks ≤ limit then cached blocks index
    else
      packedJoinAtOrdinalWith width blocks (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAtCached width limit fields cached fuel)
        ((payload >>> (bits*index)) % (2^bits))

theorem ordinalEncodedKeyAtCached_eq (width limit : Nat) (fields : Array (Nat × Nat × Nat))
    (cached : Nat → Nat → Nat)
    (checked : ∀ b i, 1 < b → b ≤ limit → i < (fields[b]!).1 →
      cached b i = ordinalEncodedKeyAt width fields b b i)
    (fuel blocks index : Nat) (enough : blocks ≤ fuel) :
    ordinalEncodedKeyAtCached width limit fields cached fuel blocks index =
      ordinalEncodedKeyAt width fields fuel blocks index := by
  induction fuel generalizing blocks index with
  | zero => rfl
  | succ fuel ih =>
    simp only [ordinalEncodedKeyAtCached, ordinalEncodedKeyAt]
    generalize field : fields[blocks]! = row
    rcases row with ⟨count, bits, payload⟩
    dsimp only
    split
    · rfl
    rename_i active
    split
    · rename_i small
      have validBlock : 1 < blocks := by
        by_contra h
        simp [show blocks ≤ 1 by omega] at active
      have validIndex : index < count := by
        by_contra h
        simp [show index ≥ count by omega] at active
      have cachedEq := checked blocks index validBlock small (by simpa only [field] using validIndex)
      rw [cachedEq]
      rw [ordinalEncodedKeyAt_fuel_irrelevant width fields blocks blocks (fuel+1) (by omega) enough index]
      simp only [ordinalEncodedKeyAt, field, active]
      rfl
    · apply packedJoinAtOrdinalWith_key_congr
      intro child _ bounded position
      exact ih child position (by omega)

end A394819
end

section
open A394819 FaroNineRecursiveChildrenW6
namespace FaroWidthSixCache

def cachedPayloads : Array Nat := #[0, 0,
  0x101010101010111111000000,
  0x210210210210210210220220220110110110222222101010101010122122122100100100212121212121000000222222111111000000,
  0x321032103210321032103210331033103310221022102210333033302120121021201210323032303230121012101210333333210210210210210210233023302330211021102110323023203230232011101110333033302220222011101110333333220220220110110110233323332101201021012010231323132313201020102010323232323232101010101010333333222222101010101010213321332133210021002100333333122122122100100100132312321323123210001000133313331222122210001000321321321321321321000000331331331221221221000000333333212121212121000000233233233211211211000000323232323232111111000000333333222222111111000000,
  0x432104321043210432104321043210442104421044210332103321033210444104441032310232103231023210434104341043410232102321023210444404432013210321302132013210444444321032103210321032103210344103441034410322103221032210434103431043410343102221022210444104441033310333102221022210444404433013310331202122012210444444331033103310221022102210344403444032120312103212031210342403424034240312103121031210434304343043430212102121021210444404433033330212102121021210444444333033302120121021201210444444323032303230121012101210344443442130210321023102130210434343434343210210210210210210444444333333210210210210210210324403244032440321103211032110444404423032330233201121012110444444233023302330211021102110243402343024340234302111021110244402444023330233302111021110432403243024320432403211011110442404244023320332303211011110444404432032320323203211011110344304434043220322302211011110434304343043430222202211011110444404433033330222202211011110444444323023203230232011101110444444333033302220222011101110244442443320330233012101120110434343434343220220220110110110444444333333220220220110110110324443244432101320103210132010324143241432414320103201032010444444233323332101201021012010444444231323132313201020102010243432434324343210102101021010244442443323333210102101021010432432432432432432101010101010442442442332332332101010101010444444323232323232101010101010344344344322322322101010101010434343434343222222101010101010444444333333222222101010101010321443214432144321003210032100444444213321332133210021002100244442441323133213312001020100434343434343122122122100100100444444333333122122122100100100214342134321434213432100021000214442144421333213332100021000444444132312321323123210001000444444133313331222122210001000143241324312432143241320010000144241424412332133231320010000144441443213232132321320010000134431443414322132231220010000143431434314343122221220010000144441443313333122221220010000432143214321432143214321000000442144214421332133213321000000444144413231232132312321000000434143414341232123212321000000444444321321321321321321000000344134413441322132213221000000434134314341343122212221000000444144413331333122212221000000444444331331331221221221000000344434443212312132123121000000342434243424312131213121000000434343434343212121212121000000444444333333212121212121000000324432443244321132113211000000444444233233233211211211000000243423432434234321112111000000244424442333233321112111000000432432432432432432111111000000442442442332332332111111000000444444323232323232111111000000344344344322322322111111000000434343434343222222111111000000444444333333222222111111000000,
  0x543210543210543210543210543210543210553210553210553210443210443210443210555210555210434210343210434210343210545210545210545210343210343210343210553510553510423410243210423410243210555510554310243210432410324310243210543510543510543510243210243210243210545250545250341230143210341230143210553550553420143210423140213420143210555550543210432140321430214320143210555555432104321043210432104321043210455210455210455210433210433210433210545210454210545210454210333210333210555210555210444210444210333210333210555510554410244210442310323310233210455410455410455410233210233210233210555550544210442140421330213320133210555555442104421044210332103321033210455510455510432310423210432310423210453510453510453510423210423210423210545410545410545410323210323210323210555510554410444410323210323210323210543510453410543510453410223210223210553510553510443410443410223210223210555550544410444130231230213230123210545450545450341430123210321230123210555550543410434140341230212320123210553550553440143410443120213220123210555555444104441032310232103231023210555555434104341043410232102321023210455250455250431230413210431230413210455550455320413210432130421320413210453550453550423120413210423120413210453250453250453250413210413210413210455450455450431430213210231230213210545450454540543210321320132130213210555550544440443210321320132130213210543540543540543540213210213210213210553550553440443440213210213210213210555555444404432013210321302132013210453515453515423012403210423012403210455255455231403210431203410231403210455555453210432103421032410321403210454515454515424012303210323012303210455455455431403410231203210231203210545454545454321032103210321032103210555555444444321032103210321032103210435510435510435510432210432210432210555510553410434410344310223210232210555550534410344130441320213220132210555555344103441034410322103221032210354510345410354510345410322210322210355510355510344410344410322210322210543510435410354310543510432210222210553510535510344310443410432210222210555510554310434310434310432210222210455410554510543310433410332210222210545410545410545410333310332210222210555510554410444410333310332210222210555550543410343140341340312220122210555550544410444130331330312220122210555555434103431043410343102221022210555555444104441033310333102221022210355550355440314410344120321220312210545450454540543310331330122120212210555550544440443310331330122120212210555555444404433013310331202122012210355555354410344104341022310221302210545454545454331033103310221022102210555555444444331033103310221022102210435550435550432120431210432120431210435250435250435250431210431210431210555550534440344430212310213210231210534540534540534540231210231210231210555550534240342430424310213120131210534250435240534250435240131210131210535250535250434240434240131210131210555555344403444032120312103212031210555555342403424034240312103121031210354540354540354540321210321210321210355550355440344440321210321210321210543540354350435430543210212120121210553550355340434430443210212120121210555550543430434340343210212120121210455450545540334330433210212120121210545450454540543330333210212120121210555550544440443330333210212120121210453540354530453540324230121210121210545450545450343430323230121210121210555555434304343043430212102121021210555555444404433033330212102121021210354250345240354250345240311210311210355250355250344240344240311210311210543540534530543540234230211210211210455450455450433430233230211210211210355555354440344402312012310212301210354545354545324042301210321012301210355555354240342404324012310121301210355255355244304240344201310211301210545454545454333033302120121021201210555555444444333033302120121021201210455455455433403430233201210211201210453545354535423042304230121012101210545454545454323032303230121012101210555555444444323032303230121012101210435555435521430210432102431021430210435255435255431201430210431201430210435215435215435215430210430210430210554214554214554214330210330210330210435455435455431401230210231201230210554514554514324314230210320310230210534514534514534514230210230210230210555555344443442130210321023102130210554554554324134214320130210320130210354514354514354514320210320210320210435415345315435415340310220210220210554514554514334314330310220210220210554554554334134314330120210220120210354545345454354210321021302102310210355555354444344210321021302102310210354554354554324124310210320120310210354254354254354254310210310210310210355255355244344244310210310210310210543543543543543543210210210210210210553553553443443443210210210210210210555555434343434343210210210210210210455455455433433433210210210210210210545454545454333333210210210210210210555555444444333333210210210210210210432550432550432550432110432110432110552550552340432440342430112310132110555550532440324430244320113210132110555555324403244032440321103211032110355550355240342440324420311210312110352450342540352450342540312110312110352550352550342440342440312110312110545450454540542330233230321120112110555550544440442330233230321120112110542350432540352430542350432110112110552350532550342430442340432110112110552550552430432430432430432110112110452540552450542330432340332110112110542540542540542540332330332110112110552550552440442440332330332110112110555555444404423032330233201121012110355555352440324402344021310211302110545454545454233023302330211021102110555555444444233023302330211021102110325450324540325450324540321110321110325550325550324440324440321110321110555550524340234320434230432110121110555550524440244420333230332110121110555555243402343024340234302111021110555555244402444023330233302111021110254350243540235430254350243110211110255350253550234430244340243110211110255550255430243430243430243110211110245540255450254330243340233110211110254540254540254540233330233110211110255550255440244440233330233110211110543250432540325430254320543210111110553250532550324430244320443210111110555250552430423430243420343210111110545250452540523430234320343210111110555550543240324320432430243210111110455240552450524330243320433210111110545240542540524540233320333210111110555250552440424440233320333210111110555550544240424420332330233210111110455540555430234230243230423210111110453540535450354230242320423210111110545450454540543230232320323210111110555550544440443230232320323210111110435540355430554320243220432210111110555550534430443440322320232210111110354530454350453450432220322210111110355530555340443440432220322210111110543540354350435430543220222210111110553550355340434430443220222210111110555550543430434340343220222210111110455450545540334330433220222210111110545450454540543330333220222210111110555550544440443330333220222210111110555555432403243024320432403211011110555555442404244023320332303211011110555555444404432032320323203211011110555555344304434043220322302211011110555555434304343043430222202211011110555555444404433033330222202211011110255555254340234304234034230111201110255555254440244403233033230111201110545454545454323023203230232011101110555555444444323023203230232011101110545454545454333033302220222011101110555555444444333033302220222011101110325555325544320440324401321011320110324554324554324554320110320110320110555555244442443320330233012101120110554554554234324334230320110210120110254545245454254330233033201101210110255555254444244330233033201101210110245345235435245345230430210110210110254554254554234334230330210110210110435245325435245325430240320110110110554254524554234324330230320110110110554554554324324324320320320110110110354534554354534224320230220110110110543543543543543543220220220110110110553553553443443443220220220110110110555555434343434343220220220110110110455455455433433433220220220110110110545454545454333333220220220110110110555555444444333333220220220110110110432555432555432101432010432101432010432515432515432515432010432010432010535414535414535414232010232010232010535454535454231424132010231020132010555555324443244432101320103210132010555555324143241432414320103201032010355555352444324442310120310210312010545454545454233323332101201021012010555555444444233323332101201021012010355555352414324142341420310201302010352415342514352415342514302010302010352515352515342414342414302010302010545314535413545314232413202010202010454515454515434313232313202010202010545354535453241324132413201020102010545454545454231323132313201020102010555555444444231323132313201020102010325454325454325454321010321010321010325555325544324444321010321010321010423545324535423545324030121010121010525454525454323434323030121010121010555555243432434324343210102101021010555555244442443323333210102101021010254354235435243543254310210101201010255355235534243443244310210101201010255555254343243434234310210101201010245545254554233433243310210101201010254545245454254333233310210101201010255555254444244333233310210101201010245354235453245354231413201010201010254545254545234343231313201010201010543254325432543254325432101010101010553255325532443244324432101010101010555255524342343243423432101010101010545254525452343234323432101010101010555555432432432432432432101010101010455245524552433243324332101010101010545245425452454233323332101010101010555255524442444233323332101010101010555555442442442332332332101010101010455545554323423243234232101010101010453545354535423242324232101010101010545454545454323232323232101010101010555555444444323232323232101010101010435543554355432243224322101010101010555555344344344322322322101010101010354534543545345432223222101010101010355535553444344432223222101010101010543543543543543543222222101010101010553553553443443443222222101010101010555555434343434343222222101010101010455455455433433433222222101010101010545454545454333333222222101010101010555555444444333333222222101010101010432155432155432155432100432100432100532544532544532544132100132100132100555555321443214432144321003210032100355155355124342144324142300120302100355555352144321442314421300210302100455455455423432433123132100120102100545454545454213321332133210021002100555555444444213321332133210021002100325555325514324144321441320010320100325145324154325145324154320100320100325155325155324144324144320100320100524534523543524534123143120100120100425455425455423433123133120100120100555555244442441323133213312001020100254545245454254133213313231001200100255555254444244133213313231001200100254135243154235143254135243100200100255135253155234143244134243100200100255155255143243143243143243100200100245154255145254133243134233100200100254154254154254154233133233100200100255155255144244144233133233100200100543524532543524532143124132100100100455425452455423432133123132100100100455455455432432432132132132100100100435453455435453422132123122100100100543543543543543543122122122100100100553553553443443443122122122100100100555555434343434343122122122100100100455455455433433433122122122100100100545454545454333333122122122100100100555555444444333333122122122100100100321545321454321545321454321000321000321555321555321444321444321000321000555555214342134321434213432100021000555555214442144421333213332100021000255555251434213431243413243100201000255555251444214441233313233100201000545454545454132312321323123210001000555555444444132312321323123210001000545454545454133313331222122210001000555555444444133313331222122210001000215435214354213543215435214300210000215535215355213443214434214300210000215555215543214343214343214300210000214554215545215433214334213300210000215454215454215454213333213300210000215555215544214444213333213300210000555555143241324312432143241320010000555555144241424412332133231320010000555555144441443213232132321320010000555555134431443414322132231220010000555555143431434314343122221220010000555555144441443313333122221220010000154325143254132543125432154320100000155325153255132443124432144320100000155525155243142343124342134320100000154525145254152343123432134320100000155555154324132432143243124320100000145524155245152433124332143320100000154524154254152454123332133320100000155525155244142444123332133320100000155555154424142442133233123320100000145554155543123423124323142320100000145354153545135423124232142320100000154545145454154323123232132320100000155555154444144323123232132320100000143554135543155432124322143220100000155555153443144344132232123220100000135453145435145345143222132220100000135553155534144344143222132220100000154354135435143543154322122220100000155355135534143443144322122220100000155555154343143434134322122220100000145545154554133433143322122220100000154545145454154333133322122220100000155555154444144333133322122220100000543215432154321543215432154321000000553215532155321443214432144321000000555215552143421343214342134321000000545215452154521343213432134321000000555515543124321432413243124321000000555555432143214321432143214321000000455214552145521433214332143321000000545214542154521454213332133321000000555215552144421444213332133321000000555515544124421442313233123321000000555555442144214421332133213321000000455514555143231423214323142321000000453514535145351423214232142321000000545415454154541323213232132321000000555515544144441323213232132321000000555555444144413231232132312321000000555555434143414341232123212321000000455554553241321432134213241321000000545454545454321321321321321321000000555555444444321321321321321321000000435514355143551432214322143221000000555515534143441344312232123221000000555555344134413441322132213221000000354513454135451345413222132221000000355513555134441344413222132221000000543514354135431543514322122221000000553515355134431443414322122221000000555515543143431434314322122221000000455415545154331433413322122221000000545415454154541333313322122221000000555515544144441333313322122221000000555555434134314341343122212221000000555555444144413331333122212221000000355553554431441344123212231221000000545454545454331331331221221221000000555555444444331331331221221221000000435554355543212431214321243121000000435254352543525431214312143121000000555555344434443212312132123121000000555555342434243424312131213121000000354543545435454321213212132121000000355553554434444321213212132121000000543543543543543543212121212121000000553553553443443443212121212121000000555555434343434343212121212121000000455455455433433433212121212121000000545454545454333333212121212121000000555555444444333333212121212121000000432554325543255432114321143211000000555555324432443244321132113211000000355553552434244324423112131211000000545454545454233233233211211211000000555555444444233233233211211211000000325453245432545324543211132111000000325553255532444324443211132111000000555555243423432434234321112111000000555555244424442333233321112111000000254352435423543254352431121111000000255352535523443244342431121111000000255552554324343243432431121111000000245542554525433243342331121111000000254542545425454233332331121111000000255552554424444233332331121111000000543254325432543254325432111111000000553255325532443244324432111111000000555255524342343243423432111111000000545254525452343234323432111111000000555555432432432432432432111111000000455245524552433243324332111111000000545245425452454233323332111111000000555255524442444233323332111111000000555555442442442332332332111111000000455545554323423243234232111111000000453545354535423242324232111111000000545454545454323232323232111111000000555555444444323232323232111111000000435543554355432243224322111111000000555555344344344322322322111111000000354534543545345432223222111111000000355535553444344432223222111111000000543543543543543543222222111111000000553553553443443443222222111111000000555555434343434343222222111111000000455455455433433433222222111111000000545454545454333333222222111111000000555555444444333333222222111111000000]

def key (blocks index : Nat) : Nat :=
  (cachedPayloads[blocks]! >>> (24*blocks*index)) % 2^(24*blocks)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked (b i : Nat) (positive : 1 < b) (small : b ≤ 6)
    (valid : i < (fields[b]!).1) :
    key b i = ordinalEncodedKeyAt 6 fields b b i := by
  have test (blocks : Nat) (hlo : 1 < blocks) (hhi : blocks ≤ 6) :
      (List.range (fields[blocks]!).1).all
        (fun j => key blocks j == ordinalEncodedKeyAt 6 fields blocks blocks j) = true := by
    interval_cases blocks <;> decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp (test b positive small) i (List.mem_range.mpr valid))

theorem eval_eq (ordinal : Nat) :
    packedJoinAtOrdinalWith 6 9 (ordinalEncodedRowSize fields)
      (ordinalEncodedKeyAtCached 6 6 fields key 8) ordinal =
    packedJoinAtOrdinalWith 6 9 (ordinalEncodedRowSize fields)
      (ordinalEncodedKeyAt 6 fields 8) ordinal := by
  apply packedJoinAtOrdinalWith_key_congr
  intro b _ hb i
  exact ordinalEncodedKeyAtCached_eq 6 6 fields key checked 8 b i (by omega)

end FaroWidthSixCache
end

section
open A394819 FaroNineRecursiveChildrenW6
namespace FaroRootW6

def eval := packedJoinAtOrdinalWith 6 9 (ordinalEncodedRowSize fields)
  (ordinalEncodedKeyAtCached 6 6 fields FaroWidthSixCache.key 8)

def repChunk (first count payload : Nat) : List Nat :=
  first :: decodeOrdinalDeltas count first payload

def group0 := [
  repChunk 0 72 0x0,
  repChunk 144 72 0x0,
  repChunk 288 72 0x0,
  repChunk 432 72 0x0,
  repChunk 576 72 0x0]
def group1 := [
  repChunk 720 72 0x0,
  repChunk 864 72 0x0,
  repChunk 1008 72 0x0,
  repChunk 1152 72 0x0,
  repChunk 1296 72 0x0]
def group2 := [
  repChunk 1440 72 0x0,
  repChunk 1584 72 0x0,
  repChunk 1728 72 0x0,
  repChunk 1872 72 0x0,
  repChunk 2016 72 0x0]
def group3 := [
  repChunk 2160 72 0x0,
  repChunk 2304 72 0x0,
  repChunk 2448 72 0x0,
  repChunk 2592 72 0x0,
  repChunk 2736 72 0x0]
def group4 := [
  repChunk 2880 72 0x0,
  repChunk 3024 72 0x0,
  repChunk 3168 72 0x0,
  repChunk 3312 72 0x0,
  repChunk 3456 72 0x0]
def group5 := [
  repChunk 3600 72 0x0,
  repChunk 3744 72 0x0,
  repChunk 3888 72 0x0,
  repChunk 4032 72 0x0,
  repChunk 4176 72 0x0]
def group6 := [
  repChunk 4320 72 0x0,
  repChunk 4464 72 0x0,
  repChunk 4608 72 0x0,
  repChunk 4752 72 0x0,
  repChunk 4896 72 0x0]
def group7 := [
  repChunk 5040 72 0x0,
  repChunk 5184 72 0x0,
  repChunk 5328 72 0x0,
  repChunk 5472 72 0x20a55c000000000000000,
  repChunk 39043 72 0x0]
def group8 := [
  repChunk 39187 72 0x0,
  repChunk 39331 72 0x0,
  repChunk 39475 72 0x0,
  repChunk 39619 72 0x0,
  repChunk 39763 72 0x0]
def group9 := [
  repChunk 39907 72 0x0,
  repChunk 40051 72 0x86f4f000000000000,
  repChunk 5644 72 0x0,
  repChunk 5788 72 0x85daf0010b8ee00000000000000,
  repChunk 5908 72 0x85dd785daf42edb8085e6f00010b96e85caf042e1b8085cef042e3b80085daf042e9b8]
def group10 := [
  repChunk 40247 72 0x10b85e85c3721713d0b8ae42e37a171dc10b9de2172dc0085dcf,
  repChunk 6100 72 0x85a57010b61e85b17010b79e000000000042b5b80,
  repChunk 40365 72 0x42c2ba1613d0b0ae21623c10b02e010b1df0b22e8590f42c8b821663e166de1663c10b22e10b2df0b32e10b3de859f70216a3d0b52e216b3c,
  repChunk 40419 72 0x18573742b97c2babc2b97a15cdd0ae5f0aeae42bb7a15ddc08580f858378580f8583710b0de858778584f,
  repChunk 40520 72 0x0]
def group11 := [
  repChunk 40664 72 0x433af80000,
  repChunk 6384 72 0x0,
  repChunk 6528 72 0x0,
  repChunk 6672 72 0x0,
  repChunk 6816 72 0x0]
def group12 := [
  repChunk 6960 72 0x0,
  repChunk 7104 72 0x0,
  repChunk 7248 72 0x0,
  repChunk 7392 72 0x0,
  repChunk 7536 72 0x411438000000000000000]
def group13 := [
  repChunk 40998 72 0x1048fe00,
  repChunk 7788 72 0x8183f818670000000000000,
  repChunk 7930 72 0x8161f8164740aff8815c70,
  repChunk 8064 72 0x2023fd0120e00000000000000,
  repChunk 8204 72 0x10028e000200afe00b9c0000000000100ebe80767100f3f00f8e]
def group14 := [
  repChunk 41126 72 0x1001ff0024e8011f,
  repChunk 8480 72 0x0,
  repChunk 8624 72 0x0,
  repChunk 8768 72 0x0,
  repChunk 8912 72 0x0]
def group15 := [
  repChunk 9056 72 0x0,
  repChunk 9200 72 0x0,
  repChunk 9344 72 0xd066e341a7b41bb9a0dbda0e5c683af683d71a0fbda105da0fbda105c006852f685570d0b1ed0b6e1a17bda185cd0c1ed0c6e0d0d1ed0d6e34367b437b80000,
  repChunk 36139 72 0x67f8f67fb706800f6803706808f680b76808f680b71a033da03dc6810f68137006820f682376820f682371a093da09dc6828f682b76828f682b706830f,
  repChunk 9586 72 0x0]
def group16 := [
  repChunk 9730 72 0x0,
  repChunk 9874 72 0x0,
  repChunk 10018 72 0x0,
  repChunk 10162 72 0x0,
  repChunk 10306 72 0x0]
def group17 := [
  repChunk 10450 72 0x0,
  repChunk 10594 72 0x0,
  repChunk 10738 72 0x31a27b1a3bb1a27b1a3bb1a27b1a3bb1a27b1a3bb1a27b1a3bb1a27b1a3b800,
  repChunk 10870 72 0x18b3bd8b45cc5a1ec5a6e000,
  repChunk 11010 72 0x0]
def group18 := [
  repChunk 11154 72 0x61a6f61a9761a6f61a97000000,
  repChunk 11294 72 0x0,
  repChunk 11438 72 0x0,
  repChunk 11582 72 0x180abd80b5c602ef60317000,
  repChunk 11722 72 0x5f84f5f87700000000]
def group19 := [
  repChunk 11864 72 0x17b13d7b1dc00000000000017cabd7cb5c00,
  repChunk 12004 72 0x3780b800,
  repChunk 40563 72 0x0,
  repChunk 40707 72 0x0,
  repChunk 40851 72 0x387e78000000000000]
def group20 := [
  repChunk 12068 72 0x0,
  repChunk 12212 72 0xe6cce0dffde6fff707004f3802b81c033c3804b8e015e700b70380978700f70000000,
  repChunk 41868 72 0xdfa2ee72be739677391f39c93b9c7f9ce41c0001ce7fc000000,
  repChunk 41021 72 0xe713ee718e039c7f9ce41c0e03dee042e7020f70237007030f3818b9c0c3c0000719e071ee038ef01c7b80392f01c9b80e4bc0391700,
  repChunk 12412 72 0xe00ae7004f700777004f00df3dce01ce005e06f1ee6fcee005e01bd781beb81bd79cde1dbff3dbffddbff3dbffdcdffdee002e7000f3800bb7ff780384f7380737fd786ff7700]
def group21 := [
  repChunk 41175 72 0xdff9e1bfe5c0000000000704af0000,
  repChunk 12562 72 0xdfc5e6fe3737f179bf8dc0,
  repChunk 12698 72 0xde2ae1bc63dbc6dcde35ede3ae01bca3dbcadcde55ede5ae0006f44f6f4776f44f6f477001bd63c6f577000,
  repChunk 41259 72 0x0,
  repChunk 41403 72 0x0]
def group22 := [
  repChunk 41547 72 0x1c225ce111e0070797383c79c1e5c383e78707970038447800000000,
  repChunk 41655 72 0x5b5af5b5d72dae7adafb82db27adb3b8b6d1eb6d6e0000000000000e119e,
  repChunk 12976 72 0x2da77ada8b85b54f5b577,
  repChunk 13116 72 0x0,
  repChunk 13260 72 0x6e90f3748b81ba63c0dd22e00000b41deb422eb41deb422e000000]
def group23 := [
  repChunk 13384 72 0x166a3d66addba53c000000dccae37337b734b86e6cf3736b801b9f3db9fdcdcfdedd02e,
  repChunk 13464 72 0x5936f5939700dc79edc7ee6e3ef0dc76edc71edc76e00dc91edc96e6e4af3725b80000,
  repChunk 13588 72 0x2c597ac5ab8db75e6dbb70db7dedb82e0db8de14fc758cb76dc4f36e2b8db8dedb92e1b733cdb9ae0000000,
  repChunk 13708 72 0x378a3800000000000036c57b6c6bb6c57b6c6b836c97b6cab8db2dedb32e0,
  repChunk 42278 72 0xdd8bedd90e03768fb76a380376ff9bb81c6ee1f37713800000000de47e00]
def group24 := [
  repChunk 13956 72 0xaef9eaefee2bc07abc1b80000dd73edd78e1baf7dbb01c,
  repChunk 14092 72 0x56c4f56c772b637ab64b803711f9b891cdc3fe1b871c0000005708f570b700000,
  repChunk 14218 72 0x2b3f7ab40bab3f7ab40bab3f7ab40bab3f7ab40bab3f7ab40bab3f7ab40b80dbdfe06de8700000000,
  repChunk 14338 72 0x36f6f800000db88e000000,
  repChunk 14436 72 0x0]
def group25 := [
  repChunk 14580 72 0x6d08700000368ff81b461c0000000000,
  repChunk 42622 72 0x1529bd52a5c1b397db3a1db38fcd9c8e0006cf3f367a3801b3efcd9f8e0153b3d53bdd53b3d53bdc6d07f,
  repChunk 14832 72 0x6ca3f00d930e0000a8cdea8d2e6ca7f6caa7000,
  repChunk 14956 72 0x6c1df360f38053b2f53b573613fb61538000d87fe361f38000000,
  repChunk 15086 72 0xcfbae000000000001aff7db001c0]
def group26 := [
  repChunk 41815 72 0x6b5c7000067eef33f7b819fdbd9fe5ccff1e67f9700d009e6805700d021e00d006e1a01bc0,
  repChunk 42776 72 0xd67be06c6ecfbae33ef78000000067a370d693e6b4a701ad47c6b507000d6c7e,
  repChunk 15348 72 0x33d37b3d4b8067b4f33dab867b8f0067ab767a8f19e9dc67a8f33d4b8067b4f01af781b0b8cf5ee001ac9fc06c6e67c3700,
  repChunk 15438 72 0x354f3b3b37b3b4b8ced5ecedaeced5e0669e066ee6769701aaafc0ce5c19db5c00d57be0682ecefee677ef01a1780d0dccef6e000d5abed5b0e00d5c7ed5ccecf49ecf4ee,
  repChunk 42828 72 0x6739700033a878ce9ee06756f00ce96e674af674d733a67b3a7bb3a6799d35c674ef67517033ac799d65c354bfb54d386a9bf]
def group27 := [
  repChunk 42063 72 0x14493d449dc0000000033a2799d15c33a47819d05c33a2799d15c6746f674976746f6749719d2bd9d35cce99ece9eece99e,
  repChunk 15730 72 0x19a5dc000000000000a241ea246e,
  repChunk 42133 72 0x19b5bc66d5766d2f66d5719b5bd9b65c19b7bccdbee0cdc9e66e573372799b95d9b8bc336fbb36e799b75c00cdd9e000000,
  repChunk 15892 72 0xcd61ecd66e66b2f66b5766b2f66b5766b2f3359b8cd69ecd6ee66b6f66b97335c7b35db83360799b05c66c2f3361b8cd89e66c5700141fbd4205ccdb5ecdbaecdb5e66db7336d799b6dd9b63c66d77,
  repChunk 15990 72 0x13f0bd3f15c0000027f87a7f9b800003493f9a4a1da497cd24ce6921f0348d3800]
def group28 := [
  repChunk 16110 72 0xd107e6884703443f9a221c0000000000000,
  repChunk 16246 72 0x6871f00d0cce0004f32f4f3574f32f4f3570343bf9a1e1c,
  repChunk 16366 72 0xcfd7e67ec700001a01fc680670013a6bd3a75d3a6bd3a75c0d037ed03ce340ffb41138003417f9a0c1c0,
  repChunk 16488 72 0x4e24f4e27764aef64b1764aef3257b992bbcc95eec959e019378194bb254bb253780000d03c0682e648b73245781920dc00033f2f99f99c0,
  repChunk 16558 72 0x6793f67967000033d6f99eb9c13813d381dc67b3f67b670c97dec982ec97de325ebb25d7b25ebb25d78000649f70]
def group29 := [
  repChunk 16650 72 0x191f3c00619e00305703234b80019dffccf00e6484f3242b99213c3240b86484f0b5f3a6e3ba6e27a6e3bb24278648173240780310f0188b864757,
  repChunk 16706 72 0xc88ee0000000c8f9e0647570,
  repChunk 42507 72 0x3274b993a3c04ade025773272b99393c0000c98ae064ccf000000000,
  repChunk 42627 72 0x64e570064f2f64f5764f2f0234f0237764f370672bf672e764faf64fd764faf327db993ebc5f31d34c5d93ebcc9f6ec9f1e023af023d7327ab993d3c0c9dae64ecf03272b864e8f,
  repChunk 42705 72 0x3d1e03d6eca1eecdefe66f87650ef3287b86512f03285b806516f19455d944bc19435c650ef65117650ef0202f02057650f7650cf01940dc6504f0]
def group30 := [
  repChunk 42795 72 0x4cb2f4cb576524f65277032977994bdc0329d78ca72eca6deca72eca6deca72e6538f000e37b37c38ca65e01c8f00e4b994bdd94b3d94bdd94b3c01cef66fa76528f,
  repChunk 16986 72 0xc9daec9d5ec9daec9d5e3274bb2737b274b8c9d5ec9dae0327b7993ddd93d3d93ddcc9edec9f2ec9edec9f2ec9ede64f7764f4f64f77193e3c64f7764f4f193cdd93c3c0c9d2e193b3c64eb764e8f3274b800,
  repChunk 42903 72 0x198a7c19891c000000260d7a60eb81995fd9969c032727b273bb2727b273bb2727b273b864eaf,
  repChunk 17190 72 0x3210b99083c0c832e65c7f00d6b86415700000032f8f865ee7000000,
  repChunk 42933 72 0x658ff00cab98fe5c0000032d9f865b070c859e190a5c642af03211b8190abc0c643a5afba5ae7a5afbb21378642376420f]
def group31 := [
  repChunk 17386 72 0x3201b9900bc00000c7b6e0063eaf31f5b8c7d9e0188f00c4b98fa5cc7d1e18f95cc7c9e18f85c00,
  repChunk 43055 72 0xca6beca70ec82dec832e6418f320cb8c835e32e8e9552ec835e641b7320d79906dd950fc04adcc832e6418f03208b99043c1902dcc815e03200b80c815e640b70c81de0150f00a8b9902dcc815e,
  repChunk 17508 72 0x1902dc0c825e0640b70320979904dcc825e0112f0089b9903dcc81de1902dcc815e06403719013d901dcc80de0249e012573202b80,
  repChunk 43201 72 0x321d7b21ebb21d78c872e03221783410e9472ec87de321ebb21d7b21eb990f3d90fdd90f3c643b7193ffc030dcc87ae643cf190edd90e3c643776434f190cdc6434f643776434f00d4f00d77643576432f03215b990abc0,
  repChunk 17624 72 0x63e17000c7e9ec7eee0c7f9e0165e0058b8c7f2e0000000c9b7e326d38c869ec86eec869e643570]
def group32 := [
  repChunk 43307 72 0x3206b99033c0c80ae6404f0c802e6400f0031f8b8063fcf31feb8c7fde008af0045b98fedcc7f5e00c7dae063f4f00,
  repChunk 43397 72 0x320cb8c835e03208b8019083d908dc6424f0032f00357642576422f19085d907bc0c82ee6416f064117320878c81ee0c829ec82ee6416f0054f00577641776414f0,
  repChunk 43477 72 0x178b78c862ec85de3216bb215781908dcc845e,
  repChunk 31556 72 0x1749380000ba5bc1749b8000002ebef00005d46e0,
  repChunk 43580 72 0x1735780083c008dc000065e003370006de0072e2e4b701744f82e8670005cd5e00b97dc05d33e2e9a70174ef8]
def group33 := [
  repChunk 31716 72 0x1b2c7555555555555555546d2bc0001bc0025c00021e0026e0001af000db8001ef002171731b8,
  repChunk 43655 72 0x2af00000101b44746d0bc0d9f3a3679e06ce1d551b3af0d9d3a3671e,
  repChunk 43729 72 0x55555555555555555555555555555555554e6b7c,
  repChunk 29036 72 0x392775555555555555555555555555555555555,
  repChunk 43741 72 0x6ee1d555551bc0f0000029e001570000e780075c00049e00257000167800095c000]
def group34 := [
  repChunk 43837 72 0x47810005daae000000000bc63c00011e04,
  repChunk 43885 72 0x2aaaaaaaaaaaaaaaaaaa8451e00008f0201bdc75555546f93c,
  repChunk 27015 72 0x4203755555555555555555555555,
  repChunk 44010 72 0x55555555555555555555555555555555508ffc0,
  repChunk 27127 72 0x189e00000421b75555555555]
def group35 := [
  repChunk 43973 72 0x7ef0000000b6e000000,
  repChunk 44077 72 0x400000a78004000000000,
  repChunk 44196 72 0x80f00000000000000,
  repChunk 44209 72 0xb9e0000000e5c00000,
  repChunk 44313 72 0x15780000081d88755547633c0000]
def group36 := [
  repChunk 44395 72 0x61d2e000c3f3c0000000032f00000010,
  repChunk 44461 72 0x2aaa781be000033c0200008f021e107547843c00006780400011e04,
  repChunk 29158 72 0xcf0080004f08003be375555555555555555555,
  repChunk 44569 72 0x15183c0001e40001e43ce0ea8f38780004f080003c8313d700062a1e00013c20000f21e547547953c,
  repChunk 23038 72 0x0]
def group37 := [
  repChunk 23182 72 0x0,
  repChunk 23326 72 0x0,
  repChunk 23470 72 0x0,
  repChunk 23614 72 0x0,
  repChunk 23758 72 0x6c0057db000a76c0057db1a9f7000000000000000]
def group38 := [
  repChunk 30755 72 0x180053b6002bed80053b0009f60014e000a760013e084de04317042cf021ab80029c0014e000a700053b0009f60014edb6c00e7db6c12abc096ae0961e04b970005380029c0014ec0027c136bc09cae09c1e04e9760013ec0029c0014e000a7,
  repChunk 31125 72 0x6700e000a70005380029c0014e000a70005380029d8004fb000a70005380029c0014e000a760013ec0029c0014e000a700053b0009f0372f01beb81bc780e05c0014e000a700053b0009f60014ed800afb,
  repChunk 44649 72 0x0,
  repChunk 44793 72 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db3833f00,
  repChunk 31177 72 0x4fb000a70005380029d8004fb000a76c0057db000a76c0057db3464f0000000d0e5db6db6db6db6db6db]
def group39 := [
  repChunk 31571 72 0x36db6db6db6db6db3461f0000000cca1c0014e000a70005380029c0014e000a760013ec0029c0014e000a700053b,
  repChunk 31705 72 0xcb89c0014e000a70005380029d8004fb3330f001993bb6db3361f00198b380029c0014e000a700053b0009f6285feaaaaaaaaa8a12bb,
  repChunk 44885 72 0x36db6c13b3c09eee09e5e04fd76d828e78149dc148bc0a5aedb6db6db6db6db6c1893c0c5ee0c55e063576db6db0690f034db834b7803dddb6ccc5fc6644e663be,
  repChunk 30975 72 0xdb6db6db6db6db6db607f3edb6db6db6db6d81da780efdc0eebc078aedb6db6db6d82347811cdc11bbc08f2edb,
  repChunk 30713 72 0x1a4a3b6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db]
def group40 := [
  repChunk 44925 72 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db67147e,
  repChunk 31267 72 0xce61db6db6db6db6db6db0105f6db6db6db6db6db6cd2abc06952edb6db6db6db,
  repChunk 44937 72 0x66d0edb6c00e7db6d8a22faaaaaa3ed1e0000f20c70dc0000e4bb6db6db6db6db6db6694fe,
  repChunk 44959 72 0x101eb43aaaaaaaaaaa9ebdf8cce9db6d801cfb6db0039f6db666f5e010fb43aa280eedb6cceafc,
  repChunk 44996 72 0x59dc058bc02dae02d1e01737016ef0081bb0009f000538cc03c8cc11d8004f80029c270bea8fc778cc61d8004f80029c6651e419943b6c0087d8004f80a5780555c0543c02b2ec0027c055bc02c2e02b9e31f2f51f86747e13c0001e]
def group41 := [
  repChunk 32258 72 0xaaaaaa8b35e6614ec0027d8004fb3318f10cc61d8004fb0009f62717eaa8fcf786654ec0027d8004fb333cf118ebb80c77bc199b3b6c0087db60043e02b9e,
  repChunk 27246 72 0x555555555555555555555555555555555555,
  repChunk 27318 72 0x43fdcea8ff778000001cf000080000000065e115d5d,
  repChunk 45146 72 0xccc47c6630edb6db6c01a7c0014e000a70005380029db6d801cfb6d80997804f5c04e3c649de000010f002000033c0,
  repChunk 32121 72 0x3600d3edb6db60289e014f7014af1922fa3245700015bb6002be000a7000538ca4bcca6dd8004f80029c6553e6564e2533e894db8cacfccaf1db6db6661de657aec0027d8005380029c0014e000a700053b0009f]
def group42 := [
  repChunk 32021 72 0xccb1bc4cb29ccb1fccb29c4a77d129f7129df480b3c0001e40001e4cb29d9969f8cb79db6d8028fb6db6ccc7bccb35d996b79971bb6db331cf4332076db6db600d3edb6db,
  repChunk 32235 72 0x3c902b3a40a9eaa00013c20000f203e347555555555550ba9f329bf19533b0015f6c0057db32b8f04cae1d8004fb0009f,
  repChunk 45265 72 0x994fbb32a9f194f3b0009f66559e32b3732b1f32b47195a7995ebb32c7f195e3b0009f0048f0029b8027780013c3278f3281700021cca2fcca39c2457e8919bb32a1f32987000538ca93ccab5c0008766587e32b8760013e0085e004d70048f193e780005e2,
  repChunk 45295 72 0xaaaaaaaaaaaaaaaaaaaaaaaaaaa98fd78650de651ee19487994cb994bf994d3848a7d2070f5,
  repChunk 19631 72 0x555555555555555555555555555555555555]
def group43 := [
  repChunk 19703 72 0x555555555555555555555555555555555555,
  repChunk 19775 72 0x555555555555555555555555555555555555,
  repChunk 19847 72 0x555555555555555555555555555555555555,
  repChunk 19919 72 0x555555555555555555555555555555555555,
  repChunk 19991 72 0x555555555555555555555555555555555555]
def group44 := [
  repChunk 20063 72 0x555555555555555555555555555555555555,
  repChunk 20135 72 0x555555555555555555555555555555555555,
  repChunk 20207 72 0x555555555555555555555555555555555555,
  repChunk 20279 72 0x555555555555555555555555555555555555,
  repChunk 20351 72 0x555555555555555555555555555555555555]
def group45 := [
  repChunk 20423 72 0x555555555555555555555555555555555555,
  repChunk 20495 72 0x555555555555555555555555555555555555,
  repChunk 20567 72 0x555555555555555555555555555555555555,
  repChunk 20639 72 0x555555555555555555555555555555555555,
  repChunk 20711 72 0x555555555555555555555555555555555555]
def group46 := [
  repChunk 20783 72 0x555555555555555555555555555555555555,
  repChunk 20855 72 0x555555555555555555555555555555555555,
  repChunk 20927 72 0x555555555555555555555555555555555555,
  repChunk 20999 72 0x555555555555555555555555555555555555,
  repChunk 21071 72 0x555555555555555555555555555555555555]
def group47 := [
  repChunk 21143 72 0x555555555555555555555555555555555555,
  repChunk 21215 72 0x555555555555555555555555555555555555,
  repChunk 21287 72 0x5dc67555555,
  repChunk 45423 72 0x0,
  repChunk 45567 72 0x0]
def group48 := [
  repChunk 45711 72 0x0,
  repChunk 45855 72 0x0,
  repChunk 45999 72 0x0,
  repChunk 46143 72 0x400,
  repChunk 46286 72 0xc0f000000000]
def group49 := [
  repChunk 46235 72 0x555548fa3c000000000000000,
  repChunk 37175 72 0xa780040000023be7555555555555555555,
  repChunk 46407 72 0x35fa701afef8d7f9c06c05e0000000157800000800,
  repChunk 46488 72 0x1ae3b800000000360af000019e01000019e,
  repChunk 46529 72 0x155555550ba3c00006780400006789195d555552462f12313aa48c5e00008f02]
def group50 := [
  repChunk 29464 72 0xd857c6c2ce0361af00007912473aa491de00013c20010af9d555555555555555,
  repChunk 32784 72 0x224c07549303c0002f106c36e000d8bbc0001e400011e04494cea9253780004f080000cf1b0938,
  repChunk 46682 72 0x15555555555555555555555555555555552bebc0001e5,
  repChunk 27558 72 0x80000000003cf03644701b23f92b55d555555555,
  repChunk 46766 72 0xda01c06d07e3684701b4478000378200013c2128e3aaa4a3de000000117800]
def group51 := [
  repChunk 46826 72 0x1b5e780003c80004f080003c89591d52564f000019e010000029e001000019e,
  repChunk 32876 72 0xcf00800023c08000014f00080000cf1b5a380dadfc6d70e0,
  repChunk 46951 72 0xaaaaaaaaaaaaaa5ea780005e20000f200013c200017896edd25b8f12dc3aa4b71ea36e1701b7478,
  repChunk 27605 72 0x4baf755555555555555555555555555555,
  repChunk 47064 72 0x4000000000002678]
def group52 := [
  repChunk 47128 72 0x1bcc78000043c0080000cf0089931d5264cf00000000036f,
  repChunk 32936 72 0x5e2044e975555555555544fcf0000bc40001e49a19d2684f0000790000790000bc40001e46f22e0,
  repChunk 47219 72 0x6fa4e037d6f022833aaaaaaaaaaaa28cf80004f080005e24d60e9357780003c80003c80003782,
  repChunk 47272 72 0x6ffdea0000f2a4de8e9379780003c80003c8dfb5c06fe9e00013c200017889b69d526daf00002bc040001bc,
  repChunk 33002 72 0x161d3c0001e540002f100007938eba4e35e4e38e938d7aa80005e20000f237fd701c02780005e2a0001788dfddc]
def group53 := [
  repChunk 24762 72 0x0,
  repChunk 24906 72 0x0,
  repChunk 25050 72 0x1e4de0000000000000000,
  repChunk 21313 72 0x315bc0c5570628783145c01899e00000000000003cc5c3cb3c3cbdc3cabc1e56e,
  repChunk 22177 72 0x1f92e0fc4f0fc7707e1787e2b807e0783f05c1f79e1f7ee0fbaf018b6e]
def group54 := [
  repChunk 25482 72 0x1acf800d49c006b3e0d3ef069fb869d7869eb869c7869db869b7800349dc348bc1a46e0d1ef03475c3463c068ab83443c0d0f70685780000,
  repChunk 21361 72 0x1a93800d67c06b4e0359f035c70359f01ad38b723c1534b81ae381acf81ae381acf81ae381acf81ae381acf80d69c06b3e003527016ea782a757035c70359f035c70359f035c70359f01ad38b74bc1539b80d69c06b3e035a7,
  repChunk 22277 72 0x35a701acf800d49c006b3e06b8e06b3e06b8e06b3e06b8e06b3e06b8e06b3e06b8e06b3e06b8e06b3e06b8e06b3e035a701acf81ae381acf81ae381acf81ae381acf81ae381acf80d69c06b3e06b8e06b3e06b8e06b3e06b8e06b3e035a716da782a557035c70359f035c70359f035c70359f01ad380d67c,
  repChunk 22347 72 0x61b27035c70359f035c70359f035c70359f035c70359f035c70359f035c70359f01ad380d67c0d71c0d67c0d71c0d67c0d71c0d67c06b4e0359f035c70359f035c70359f,
  repChunk 47469 72 0x18985c0d71c0d67c0d71c0d67c0d71c0d67c0d71c0d67c06b4e65c5f0000000000000]
def group55 := [
  repChunk 47588 72 0xaaaaaa93f278000000c4ace06b8e06b3e06b8e06b3e06b8e06b3e06b8e06b3e035a732f7780000,
  repChunk 37427 72 0xc063e0027d47555,
  repChunk 23131 72 0x2fa83817dabc00beb6e0000000000000,
  repChunk 47653 72 0x14a023c5010ea9404780003c8389f70007165e62a87035c70359f035c76606f3155b81ae381acf81ae3b303f862a87035c70359f035c70359f01ad38b56bc14fdb80d69c5aa5e09a5dc0bea7e,
  repChunk 37448 72 0x35c70359f035c70359f035c70359f035c765fef62a57035c765fff3152380d69c06b3e06b8e06b3e06b8e06b3e06b8e06b3e06b8e06b3e035a701acf81ae381acf81ae381acf81ae381acf81ae381acf800d49c05adde0e2dbcbed0e17dbbc2fb5b97dafcbed8e0dda7d]
def group56 := [
  repChunk 22467 72 0x1c5e7afac3817d83cbec2e5f61f5f64700006ebfe9410794113a5041e0000f20468b755555555555469ef629c7035c70359f,
  repChunk 33216 72 0x2aaaaaaaaaaa9c4debeb8e5f5cf5f5f75f5cf57d79c0dcdfd282cf282e74a0b3d4715ee038b6f62aa7035c70359f035c76606f62ad7035c76607f3156381ae381acf81ae381acf81ae381acf80d69c5aade,
  repChunk 27773 72 0x4e0175555555555555555555555555555555,
  repChunk 47822 72 0x555555555555555555555555538f7c00000,
  repChunk 27885 72 0x4e197555555555555555555]
def group57 := [
  repChunk 47984 72 0x3b3c0,
  repChunk 47889 72 0x40000000000000,
  repChunk 48032 72 0x294a75554a567c08000000000085e0000,
  repChunk 48079 72 0x4f082982754a617c80004f08039d3700073dbe100000878010,
  repChunk 48143 72 0x55555555555555555555555555555555555202fc]
def group58 := [
  repChunk 29772 72 0x478575555555555555555555555555555555555,
  repChunk 48155 72 0xa739d5555529d6f0000029e00100000000,
  repChunk 48251 72 0xe89bc00011e04,
  repChunk 33494 72 0x1cbb783973701cbd78000395f700000000000,
  repChunk 33598 72 0x200395f701cb3780395b701cb1780395770000]
def group59 := [
  repChunk 48394 72 0xaaaaaaaaaaaaaaaaaaaaa951f78000000055e0,
  repChunk 37633 72 0x555555555555555555555555555555555555,
  repChunk 37705 72 0xa7f1d5555552a06f15033a5409e15013aa5405e0a7f9d529fef000000029c87555,
  repChunk 48489 72 0x10151b3a5469e0545ce9516780a891d52a24f0a889d52a22f0a881d2a1ef0015073aa541de15063aa5419e0a821d52a08f0,
  repChunk 48580 72 0x0]
def group60 := [
  repChunk 48724 72 0x0,
  repChunk 48868 72 0x0,
  repChunk 49012 72 0x0,
  repChunk 49156 72 0x0,
  repChunk 49300 72 0x0]
def group61 := [
  repChunk 49444 72 0x0,
  repChunk 49588 72 0x3071bc00,
  repChunk 123 72 0x0,
  repChunk 267 72 0x0,
  repChunk 411 72 0x0]
def group62 := [
  repChunk 555 72 0x0,
  repChunk 699 72 0x0,
  repChunk 843 72 0x0,
  repChunk 987 72 0x0,
  repChunk 1131 72 0x0]
def group63 := [
  repChunk 1275 72 0x0,
  repChunk 1419 72 0x0,
  repChunk 1563 72 0x0,
  repChunk 1707 72 0x0,
  repChunk 1851 72 0x0]
def group64 := [
  repChunk 1995 72 0x0,
  repChunk 2139 72 0x0,
  repChunk 2283 72 0x0,
  repChunk 2427 72 0x0,
  repChunk 2571 72 0x0]
def group65 := [
  repChunk 2715 72 0x0,
  repChunk 2859 72 0x0,
  repChunk 3003 72 0x0,
  repChunk 3147 72 0x0,
  repChunk 3291 72 0x0]
def group66 := [
  repChunk 3435 72 0x0,
  repChunk 3579 72 0x0,
  repChunk 3723 72 0x0,
  repChunk 3867 72 0x0,
  repChunk 4011 72 0x0]
def group67 := [
  repChunk 4155 72 0x0,
  repChunk 4299 72 0x0,
  repChunk 4443 72 0x2e1c755555555555555555555556080dc0000,
  repChunk 49625 72 0x585178000008000,
  repChunk 4547 72 0x1608de00000580eb800000000]
def group68 := [
  repChunk 4645 72 0x1f4bb8000000007113700000000,
  repChunk 49755 72 0xb032f00080bac9d555552ebaf0000478100,
  repChunk 4753 72 0xafdef0202ed6755555603adc0057ef782bf5dc000000,
  repChunk 4837 72 0x5555555555555555555585e1c0057e3782befdc000,
  repChunk 29880 72 0x20bc59d5552f1af00007907e0ee000fc6bc0001e45e1cea9787780004f08004e0f7555]
def group69 := [
  repChunk 49934 72 0x0,
  repChunk 50078 72 0x2c2bbc00000,
  repChunk 4989 72 0x0,
  repChunk 5133 72 0x0,
  repChunk 5277 72 0x2bcc3c000000aeff7000000]
def group70 := [
  repChunk 5367 72 0x2bae5c00015db1e01180a3aafd66e00000000,
  repChunk 50210 72 0x2bb13c02303c754c0f3c0001e42010b8006e73700015d89e,
  repChunk 5543 72 0x5555555555555557357057447aba25c015d31e1182a3aafc76e02ba73c574cb8,
  repChunk 27950 72 0x65e15c95d5555555555555555555555555555,
  repChunk 50291 72 0x4000278430ae754c2bfd000000107800010000]
def group71 := [
  repChunk 50380 72 0x2aaaaaaaaaaa80f780005e20000f230da74c367d00009e100007908156e040b5f20000578,
  repChunk 29932 72 0x13767826e9700137a7840e8f0000bc40001e4c409d3100f000047810000087850167,
  repChunk 23929 72 0x9ab3c1354b800026c0f04d7ae0009b33c1364b813657826c7700,
  repChunk 24041 72 0x8000043c08158e000997dc000006743f000ce60e0,
  repChunk 50516 72 0x15780000099cb9c0ce6be0000063cce72e06740f00]
def group72 := [
  repChunk 50563 72 0x15555555319ef00000000abc00000400,
  repChunk 37941 72 0x1605de000000200318e755,
  repChunk 5659 72 0x250638000000000000000,
  repChunk 24757 72 0x0,
  repChunk 24901 72 0x2bd43c00c926e000002541380000009567e0]
def group73 := [
  repChunk 5853 72 0x4cf270015e89e04018ee3aaaaaaaafa86e004aa3f0254e38,
  repChunk 25621 72 0x0,
  repChunk 25765 72 0x9b50e0af34f0082bc79c15e61e01859dc000004d927026ccf8,
  repChunk 25829 72 0xaf2d75794fabca9c15e71e1322a74d80dcd05be0000ded05ee682ef080003c9a091cd047e1069dc04cdee266af04ccee2662f0daa2e004daff,
  repChunk 50820 72 0x4d7df30d57880003d5e42e26bff93601c09b0fe186b3c4323c7555f39dc251df993c3d5e56e4a3bf251e384a3ff0c9f1e4646ceabe7bbd795fabcb1ebcbbc]
def group74 := [
  repChunk 6021 72 0x268af002101780003ca99323a64c5e00013c20000f2051aa7555555555555d6070,
  repChunk 24157 72 0x2bdcbc00008c9d1d535e971a187c68607343278d0c6ed0c3ea1a171c00,
  repChunk 6069 72 0xcae5e99593a6561eaf0e7000015e69e001578f3800000,
  repChunk 25019 72 0x99f3e99f8f5e15e0d78238af08f2bc1dd340fc9a08e4d03f0267e3899fbe004cee75789788cad1d57c57749c1f0937ce9377ecaa1f5e1ee9377e0126c1c935fe,
  repChunk 6195 72 0x125bfc496e757797a65d0ebe05bd777fd77938577d78aef77aef3faef67aef6f577bb800af0af0996a3a6bcaed16fe68b87345d795a2e5cd173e68ba70999bc364fb80]
def group75 := [
  repChunk 6255 72 0x96f2e4cbbf4cbe7aee6faee9757747b114b93301c997fe9984e997fe4cc0757787932ec75f00dd25cfc92e8f5dddecafae49727,
  repChunk 25682 72 0x0,
  repChunk 25826 72 0x0,
  repChunk 25970 72 0x8a3b88a1788a2b88a0784505c0089e7800000000,
  repChunk 26114 72 0x477dc23b5e23bae11d8f11db7011d6f08ebb8474bc4755c23a1e039c5c1cd9e0735b8399bc1ccee00e62f0000000]
def group76 := [
  repChunk 26258 72 0x1e56e0f26f03c95c1e41e000000000000000,
  repChunk 26402 72 0x1bd69c006a4e00359f276df64ec8e4e97edb6ca9a9c548fedb6db6d933b383d53c1eaae1ea1e1ea6e1e9de1ea2e1e99e000f3d70f38f079cb83cd3c0f3370f2ef,
  repChunk 51069 72 0x0,
  repChunk 51213 72 0x483876db64f0ce035a7158efb6002bed80053b6002bed93c3380d69ce70de000003800b80d69ce6bbe0,
  repChunk 51251 72 0x6ceaf03671b80000000da3be0484e760013ec0027d8a63faaaaaa673de00]
def group77 := [
  repChunk 23411 72 0xdb6d932b393a7fb27467272df6db65498e2a29f6db6db6c9961c9d47d93a4389cc7db6d9527386101e0ca6e0c9de065976db6db06b4f035fb835d78a6e5cd9bfe9078e906fe6cdc724a3f24a6724a3f24a67,
  repChunk 32455 72 0x4316f12211db6d93b5381ae381acf81ae39580fb6db276c7035c72b01f6db6918dee066e06b8e06b3e06b8ee71de70337035c7738df3819381ae381acf80d69c60f9e10c63c3818381ae381acf93a6fb27447272bf6db65494e2a27f6db,
  repChunk 34138 72 0x308ef0863de6cf071243f924539243f924539243f92453b67c79b3e5db3dbc4d9e4e1c9bfaa726ee01b40fc487e760013ec0027d8a68faaa677de0000f210c0dc00,
  repChunk 21737 72 0x5a3ee035a7183b7829bb70d9b9ed9bee0006cf7f33ce74cf33dc0c1c0d71c0d67c0d71dce33dc0cdc0d71c0d67c0d71dce3fce068e035a701acf80d69c06b3e06b8e06b3e06b8e06b3e06b8e06b3e06b8e06b3e0035270,
  repChunk 34190 72 0x6b3e06b8e06b3e06b8e06b3e035a701acf81ae381acf81ae381acf80d69c06b3e06b8e06b3e06b8e06b3e06b8e06b3e035a701acf81ae381acf81ae381acf80d69c06b3e003527001acf81ae381acf81ae381acf81ae381acf81ae381acf80d69ce713e1c0a9c0d71c0d67c0d71c0d67c06b4e307ef]
def group78 := [
  repChunk 21843 72 0x6ce5f19eb3aa67ade6fe0701ad380d67c0d71c0d67c0d71dcd0bcdfcee06b8e06b3e06b8e06b3e06b8e06b3e06b8e06b3e06b8e06b3e06b8e06b3e035a7,
  repChunk 23569 72 0xd927e67c0e99ef7b7e5381ae381acf81ae381acf81ae3b9947b7e7b81ae381acf81ae381acf80d69c06b3e035a701acf81ae381acf81ae381acf81ae381acf81ae381acf80d69c06b3e06b8ee683e6fe67035c70359f01ad38c0c3c14bab81b25bcd92ee,
  repChunk 23611 72 0x15555538af6fa47035c70359f035c70359f035c70359f035c70359f035c70359f035c70359f035c7730af6fb17035c70359f035c70359f035c70359f01ad380d67c0d71dcc57cdf74e035a701acf81ae381acf80d69c06b3e0035270180b78295b70d8eded8f2e,
  repChunk 30011 72 0x1651b81ae381acf806b0e54dfe54e4e2ffef058d70588f218e7b6303806c6cf6c6f76c6cf6c6f70363bfb63d3801c4bfa67e1e67e4e99f8780003c814dddd555555,
  repChunk 34248 72 0xd71c0d67c0d71c0d67c0d71c0d67c0d71caa27c4e5ce06b8e06b3e035a7397479be35c0d71c0d67c0d71c0d67c06b4e0359f001a93800d67c06b4e0359f01ad380d67c06b4e0359f01ad39cc27c37d5381ae381acf81ae39532f9386381ae381acf81ae381acf80d69c6005e]
def group79 := [
  repChunk 22879 72 0x487be243e706c46f1b115c00003634fa41439222380912fc2853e9a007920c1c1433f54d003d20e9c483cf49084ec0027d8004f829d781515c1503c8621e48567272a7,
  repChunk 23733 72 0x361ef9a063a6815eded8e06b8e06b3e06b8e06b3e06b8ee595edee2e06b8e06b3e035a701acf806b0e01acf806b0e01acf81ae381acf81ae381acf81ae381acf81ae381acf81ae381acf80d69c06b3e06b8ee5d7e6f907035c70359f01ad38bf73c0273b921d38,
  repChunk 23761 72 0x6b3e035a701acf81ae381acf81ae381acf81ae381acf81ae381acf81ae381acf81ae381acf81ae381acf81ae381acf81ae381acf81ae381acf81ae381acf80d69c06b3e035a701acf81ae3b95ff9bd91c0d71ca7efc9a89c0d71c0d67c0d71c0d67c0d71ca7ffc9a99c0d71c0d67c06b4e2fbaf05b7705b2f147fb86c18f6c1b700,
  repChunk 22117 72 0x1217bc90bfdc0860de485e760013ec0027c1563c0ac6e0abde430ef4874726a47035c70359f035c729fff26a67035c70359f035c70359f035c70359f035c70359f035c72a07f26ae7035c70359f035c70359f035c77284f6f2b7035c70359f035c70359f01ad380d67c0d71c0d67c0d71c0d67c0d71c0d67c0d71c0d67c0d71c0d67c0d71c0d67c06b4e,
  repChunk 32945 72 0x4820723b4711d9f91db3811ddf91df38d7c9ed7ceed7c9e6be5700000006c1bf6c1e71b07fd2121c8f69c8f5fc8f69c23dbf1433f54d063d2149c143bf4d063c90b4e]
def group80 := [
  repChunk 51483 72 0x1555555555555555555555555555555555555b5cf,
  repChunk 28165 72 0x25e0020000000000f3c10c91c0864fe5b3775555555,
  repChunk 51551 72 0x14e000a76db60073edb60a5de053970534f21b47800037821a3e3aaa68fde0000053c00200,
  repChunk 33107 72 0x55555555555555555555555555556e23c905cedb6db6c01a7c0014e000a7,
  repChunk 28235 72 0x4cf00005b637555555555555555]
def group81 := [
  repChunk 51663 72 0x242e3a42cf92191c0027c0014e137df554d3bfc8090c4ed21afc090dcec0087d8004fb487cf0243eb80029c9111e008000,
  repChunk 51729 72 0x1043bf7021e5f8922c9db6db6d8034fb6db6db0069f6db6db054cf02abb82a9790f3bc90a8ed2167d2141c0014e4864f040001e4,
  repChunk 51764 72 0x12289d227fd22b1d22a7d2281da4597a454b89bbfa2706e2703e9a96f900006f04043bf7021e7f8879ce043d2f244d3b48a3f48b0760043edb0021f69155e916eed2303c20000f,
  repChunk 51809 72 0x14e000a700053b0009f690cbe486c760013e000a7243e79090f8edb0021f60013e093de04a9704a4f0256bb0009f04aaf025ab8258790fcbc48a07489bf48a870009f69161e914ee9149e9162e915de1506a60ea9a99f9,
  repChunk 33359 72 0x1b6db6db6db6d8082f80029c0014e000a70005380029c0014ec0027d8005380029c0014e000a760013ec0029c0014e000a760013ec0029db6d801cfb6db000876db60073e000a7]
def group82 := [
  repChunk 33589 72 0x9114edb0021f6d8010f82587812edc12dbc0982e0979e04c7704c2f014dbb0009f0005391a63c8d3eec0027c0014e46adf235a3b0009f00053845e7d5117f76db60073e000a70005380029c0014ec0027d80043b6db,
  repChunk 51857 72 0x1b6db6db6db6db6020bedb6db6db6db6db6d80043b6db0039f6db60073edb6d21cfc90f4ec0027d8004fb488af2,
  repChunk 33617 72 0x8747fb0009f60013ed1a9bc8d5aec0027d8004fb46bbf23613b0009f60013ec45efd5118176db60073edb6c00e7db6d80043b6db6db6db6db6db6020bedb,
  repChunk 30072 72 0x46ae4ea9ab9780004f080054fd75555555555555555555555,
  repChunk 51910 72 0x21d7b80000000043f2f000019e43f27021faf90fd9c087f5e0000f]
def group83 := [
  repChunk 51947 72 0x3578755555555555555555555554d68bc000021e004,
  repChunk 51979 72 0x80000,
  repChunk 52122 72 0x166d5e00000000000,
  repChunk 6333 72 0x0,
  repChunk 6477 72 0x0]
def group84 := [
  repChunk 6621 72 0x0,
  repChunk 6765 72 0x0,
  repChunk 6909 72 0x0,
  repChunk 7053 72 0x0,
  repChunk 7197 72 0x15e9ee00000000000000000]
def group85 := [
  repChunk 52218 72 0xaf78f00000,
  repChunk 7439 72 0xaf10f05784b8000af24f00803688755555555e1cdc0,
  repChunk 7507 72 0x2bbcbc236ca754db2bc0002f108a3ee001a6a5c00015df9e02bbc5c0,
  repChunk 7571 72 0x2bdb3857597abacdc0aebcf11b713aaefa6e00aec6f5763b800aedaf08db59d577fb715dadeaed7700,
  repChunk 30117 72 0x4dc19d3704f370674dc13c0001e40adb6eaaaaaaaaaaaaddde0000f2056e2755555555555]
def group86 := [
  repChunk 52416 72 0x21b8f3aaa6e41e0000de09155dc08abde000033c8abce04561f22b1381159bc0001e,
  repChunk 52490 72 0x15dd65c00575f78575cb80000000000015e35e,
  repChunk 38344 72 0x2ba23c021bb13aaaee22e00ae86f5743b8000000aebaf008dd41d,
  repChunk 7873 72 0x84936760711e00375760013e06e5e037d70378f3430b8002b91bcae4572b91beb925c0000000,
  repChunk 52566 72 0x15ce9e0000000919aedb6db0051f60013ec0029c0014e000a70005380029d8004fb4923f2495388d2faa234ae492bf249938926de]
def group87 := [
  repChunk 7975 72 0x15bdee0000000000000000,
  repChunk 52644 72 0x193dfcc9f0f5ba9e56e9b8add6f56ebb8c9fbed93d1c3281f80029c91d5e248ec704477d57607700c9e3ec9e8e001941fc0014e000a7248878,
  repChunk 8179 72 0x56f178249cbb6db6c0147db6db600a3edb6db498ff4998708d5fa235ae9333e24cf39268bc9346e9341e9185dc08c3de49a2760013ec0027c0e13c071ee0715e67a57,
  repChunk 8195 72 0xadb0f15b5ae0000adccf011c013aaeb76e6495f64987324bfb6c904e324dfb6c90cf5b95e2b71dc56e57ab72dc0,
  repChunk 8279 72 0x3221fb22338c88fec894e56c17ab60dd5b05f5b0ae056c7795b1ae645bf645e76451f64547645df6c8a8e3230fb6458756cd7892509c224be8893b8892faeaeae15b35f5b3ae0ada4f27034ebac4b8]
def group88 := [
  repChunk 8359 72 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa9b82e,
  repChunk 28336 72 0x54e1c7c8000043c0080000000065e17e35d5555555,
  repChunk 38395 72 0x157800000800023c080003c80004f080004f08386e7,
  repChunk 52905 72 0x5e2000033c02a0000f211c15c08e1fe40001e40001e40001e400011e0400,
  repChunk 52981 72 0x7908e4ae0011ce3d4e449d3910f00007902c83baaaaaaaaaaaac8d780003c80003c8e3f1d38fbf4]
def group89 := [
  repChunk 53027 72 0xaec2f0000001001c853aaaaaaaaaa7235e,
  repChunk 8389 72 0x0,
  repChunk 8533 72 0x2aaba2db80000ade4f0056eab800000000,
  repChunk 38436 72 0x15d08dc56d57ab6adc056db7ab6ddcadb8f472f0ea9cbc7a91e6dc0cc1ae02b6f3c56dcb82b703d5b82e0adc8f20e581d,
  repChunk 38446 72 0x2cc7baaaaaaaaaaaaaaaaaaaaaaaa7c8e2b68bd5b46e56d27d6d3b95b51e8e609d]
def group90 := [
  repChunk 53197 72 0x2b7bbc0020e6a9d55539aef00007908f66e0011f1bc0001e47344ea9cd1780004f08,
  repChunk 8747 72 0x0,
  repChunk 8891 72 0x0,
  repChunk 9035 72 0x3248b80ac8cf5646b800aca0f239ce755cb35c0000566078acbd70,
  repChunk 34894 72 0x101cf33aaaaaa73dde00008f020011eadc00000]
def group91 := [
  repChunk 53346 72 0xb924b800ac70f05634b800000000000acc4f0,
  repChunk 38501 72 0x40000039e875555555555555555555555,
  repChunk 53422 72 0x2b2d3c0000,
  repChunk 9351 72 0x5617b8000,
  repChunk 53572 72 0x159ade0000000]
def group92 := [
  repChunk 9467 72 0x0,
  repChunk 9611 72 0x0,
  repChunk 9755 72 0x0,
  repChunk 9899 72 0x0,
  repChunk 10043 72 0x0]
def group93 := [
  repChunk 10187 72 0x0,
  repChunk 10331 72 0x0,
  repChunk 10475 72 0x5413b80000000000000,
  repChunk 53664 72 0x2a143c0,
  repChunk 10717 72 0x53e37829efdc00014fbde0407624eaaaaab657b8]
def group94 := [
  repChunk 10801 72 0x53cb784768cea9da3780003c8494d7000bc42e0000a7a2f053cdb8,
  repChunk 10873 72 0x53bb78a7737053bd791da93aad846e29debd4ef6e,
  repChunk 10989 72 0x0,
  repChunk 11133 72 0x29484e0298f3d4c7ae000a654f532ab829973c8ed89d56af570000533c7a99e5c00,
  repChunk 30256 72 0x53357800047700ea9dc07a92625c09321ea76f8e9dbd780003c816f69d5555555555]
def group95 := [
  repChunk 11253 72 0x14c11e2775ceb52bb80029873c14c2ae0000000000,
  repChunk 11373 72 0x1555555a83dc14bcde52f2b8000a600f02777ce9dde7a92705c0b84ee052fd794bf2e0,
  repChunk 38604 72 0x52e1b800000000a606f000200ef09d5,
  repChunk 53968 72 0x29693c014b2ae00000000000a5ecf000,
  repChunk 11613 72 0x2955bc052a5b80000000000]
def group96 := [
  repChunk 11741 72 0x169f5c00a504f2940dc14a15ea50b7014a2de528ab80052957821e1d3aaad1c2e00,
  repChunk 35004 72 0x149e1e00a4e170149d9e23c66755a1fdc52757a93adc00527f784f171d3c5af52536b8,
  repChunk 11909 72 0x52427d243b94911f4916e00524e794936e14941e4f231d68137000a4b4f14962e52597d25ab80000,
  repChunk 12023 72 0x55555555555555555555555555555555554ff15c,
  repChunk 28421 72 0x41e00004000006466755555555]
def group97 := [
  repChunk 54213 72 0x2598f880005e2000010f002a00001de0083ce6754f3a7ca80003ca8,
  repChunk 35038 72 0x9d6ae9d67e4eb47275b790000790000794eb4769d7be9d94e9d8be4ed0769dc5e9d6aec0027d8005380029d8004fb4ee4f08276f3b6db0039f6db60073edb607d5e03f5703f0f,
  repChunk 54328 72 0x40001e4e4f769cafe9cc8e002be000a700053939a3c4e6d700021da741fa7483800af80029c0014e4e92f2000178a7493b4e9bf1ea63a2286e000a7274f793a95d3a87d3a91c9d4de4ead760013ec0027da75df80000cf,
  repChunk 54360 72 0x47b3ce9ecefa00017880003c800023c080003c80003c80004f0800023c080004f25b63812dc3d,
  repChunk 54430 72 0x27b73b002df6db4f84f4f57769ec1e9edaeda7c1785427be3b6db0039f6db60073edb60811e04137040ef25d7f909752e04bb3f20000f20000de]
def group98 := [
  repChunk 54459 72 0x27bd7900009e13de5d3ddfc9ef0e4f7af20000578080003c800007780200013c9764e04bb6f4f54769ebbe4f6874f63f,
  repChunk 34179 72 0x13da1c0057db0015f4f5ef27b4bb4f72f020f879d3e21f14f6874f65f27b83a7b6f93d89d88abfa7c37e9ed2e2297e88abba7b8795000079000079554f68713dabc80003c9edaec0027d8004fb,
  repChunk 54571 72 0xaaaaaaaaaaabdfde200017880005e29e80e9e77e4f4676002bed800afb4f4ef4f5b74f58f04f59713d6bd0000bc44f58769ebbe,
  repChunk 30323 72 0xaa3dc005535e131cbc0001e40001e40001e40001e40001bc100009e13e6c74f9abc0001bc1005ee67,
  repChunk 35122 72 0x9e19cedd1e127b03b4f69f027b63800afb0009f0312f018eb818c780c85c0641e0013197cedaae009d4fd3e37c3b6f38004ecfe4ed4e2a92f032970324f]
def group99 := [
  repChunk 34391 72 0xaaaaa7d91e04f26760013e000a7279f780409e5cec0027c0014e4f46f0089e78e4f4ce278ff4f51f09eb0e9ec5e279eb89e99c4f23e000a7,
  repChunk 38686 72 0x3319f000001d0abc000004f25769e5fe04f1c760013ec41a7d,
  repChunk 12053 72 0x0,
  repChunk 12197 72 0x574a70c92fc93ffc9409c93ffd5d31c064a7e73f8f02779bb6db57147000000c9f7c01284fb6db0039f6db6ae7ce,
  repChunk 34609 72 0x6b0fe00d5f1caeffe5780706b07e00000387678a76d3a76bf93b89d3b7fc3efa75543f4dc0014e0fdff5559ccdc5747f]
def group100 := [
  repChunk 12287 72 0x337ab8a622f5311b8298abc8fc81d56705753137d314b94c55e9f8f3a1f06eaf14e02bc9f88869c6af0e1abcf9c30bc09d5aeaf0ce577bf4eb1f4ea870005395de9c531d784ebd7577a7,
  repChunk 38706 72 0x278c7778af778d72775f5014f280fb93b63bbc47914079da813fa81a3800afb6002be0679e034770342f2675fa81cba81b7a777e7777bf2672b80aa35c5511e0aa15c2733f504df3bc1389cd7c9ce1c2a8cf03537034ef2c8cba986be9875ca61ef4fca9d,
  repChunk 34431 72 0xb36dba98efd4c78ea642f14c7eea63bf531e382992bc5323b94c91e8fd41d53f50f4fda760013ec0027da7f478a7f63b0009f60013ed3febc5de21c9e27c9e31dde1fc50107500df280c38010f93c6393b9fb5022f50017,
  repChunk 38721 72 0x2cd86e2b5bf927339271f927339271fab5b398e7f98e938c747dd1a3ca639731d1f31d4718e9f9d1a3d3e0ddb6dab3f38c74fc24e9f6db64960e31ce72b5dfb6db5682718e8f8e8ede53f79da7f3f93f71d8004fb1089f55,
  repChunk 38727 72 0x570673505f350873505f350873505f712cf0a79b3b0009f60013ed3d13d4c56e3507f350a706a1be7126f27a3bab7639a85f843c3e43c8e21e3f56ea71a82f8e265ea7b43a7b2f93dc1d3db7d3d91d8800fa1feee1febe8800b87fffaacd76ea62efa6317298cbd3f707]
def group101 := [
  repChunk 34731 72 0x2018109d555555555558163c818135d5555555555444ebd5c11c5705f2200721fdf,
  repChunk 55032 72 0x409a7ae04d4bf26a63813543ceff4e1dff7c9a9ae02aa77001559784d60f0000bc547f48ea9fd27800023c,
  repChunk 55072 72 0x534e780021fe23aaa7f8def01cef017ef01cef017e00015e1e02dcf015e,
  repChunk 12527 72 0xc4f7c00ea29e021ff63aaacc82e5316fa98b9c00029953c054c90e00,
  repChunk 12597 72 0xb2deb800c34fcc359c61abee9fde52e9b8061c3e30e2700000000000]
def group102 := [
  repChunk 38769 72 0xcf8fccf99ccf8fccf99e96a3c2968de967fe9689c00a5b6f0a5b1719fff8d001c001a07f801c72bc83ffe7555,
  repChunk 12793 72 0xf069e1000079e0b5c000000001e1cfc3c3838ab1bc1561b8aafbc2be8b80,
  repChunk 24439 72 0x307471839f8c1d1c183bf87552f2404a755012bc00011e0400011e040001e40001e782d73c16f8782a7,
  repChunk 25249 72 0x33bc719ddf8cef1c19dff87202f240527559595c6173e30ba7185cf9d413cea0ae00000,
  repChunk 26123 72 0x52e778480d8eaa036780005e20000f21377dc002be0b8d007c6804e3401f38dc79000079c6d5c000]
def group103 := [
  repChunk 12863 72 0xa5cef0020101b1d55555556535714b65ea5b3700,
  repChunk 12935 72 0xa5c0f000002965dc0,
  repChunk 13033 72 0x0,
  repChunk 13177 72 0x20653aac75ae0000000a4b0f01494ae0000000,
  repChunk 55401 72 0x78ed7000f203e7902778fff2730b80aa55c5521e15775c0a45cf522eb80a468f5234b80a474f523ab8148fde2]
def group104 := [
  repChunk 55434 72 0x148c5e0881fceaab1aaba914fe9159d48b5e522cba9157e9161c148c9e5231b80a46ef240f0754e00dde3cfc3c7839e3dbcf1eeef1e9e540002f,
  repChunk 13405 72 0x520778a40b7001483dea41f72906fe9079c0000052287829125c00,
  repChunk 13523 72 0xb71fcb729c00000002dfff005be8e2df3f75fcf51f8b8b7d7cb7e1c16fdf9d7fbc90489d562d17a3f1fa3f470,
  repChunk 13619 72 0x146f5e51bcb8c377cc381c00c3a7c0186f3986dfb9587d1c7b861bfe61c4e0c397ce569e2412e755898dc016dcf8b6e9c5b73eebd1ea3a370,
  repChunk 13701 72 0x9db2e04ee0f5415075053bc0001e40c486eaaaaaaaaaaa81eae00c2dfcc2e9cc2dfcc2e9c6173ee549ea35f7146c5f46cae0]
def group105 := [
  repChunk 55569 72 0x51967a8cb5c0000000028dcbc090551d54154f5,
  repChunk 13853 72 0x9f0282f0146b8144794e8dc14541f4546e0000a2c2f50599d615d7000000000,
  repChunk 34739 72 0x145b7d45c1c28bff80029ca255e51317512ff289d38004f80029c1f8feab090ba8a9fa8ab3a8a9f9451be8a6dca29bed4511c0a2afec0027da8ae79516270feff43fc5ca2c7ea2d8ea2d3ea2d8e516ef2517276a2f7e4ee1700142bb,
  repChunk 14003 72 0x14496e000000000a34fe000a70005380029c0014ec0027da8b638028a93c00a23aea2f0e,
  repChunk 55646 72 0x13c3dc002982b85175f28bb3a88c3d4462e0a2efe51787511d7a88edd45cfd45d9ca2ebe50c8f54341d4337d4341c1e77eab051b80516df0005394589c512778]
def group106 := [
  repChunk 55675 72 0x14439e28865c14441e48368eab033b8a220f5110b8000a23cf0906a1d541a8f000079,
  repChunk 14243 72 0xa1ecf050f2b800028813c08106f1d55555602b7050fc7a87e5c,
  repChunk 14323 72 0xa1eaf0000028705c00,
  repChunk 14421 72 0x0,
  repChunk 14565 72 0x14181e0a0b9700000000000]
def group107 := [
  repChunk 14697 72 0x523f7523df52407080afa203aea48fea494e524af525376a4bbe5252760013e0559e02b7702b2f285db80a074f503ab8028213d410ae028243d4122e0a098f2421675579f5c,
  repChunk 55838 72 0xa42aed487fd4859d8004fb0fe9f577bdc0a032fa035700000140c1ea06172818bd4232743fbdd3909d38ffc9c80f40c5ea456ec0027d8004fb4e2a70140e1e,
  repChunk 55856 72 0x4e2df6db69be8e000028083c0500ab8028093d47fdda70e3a712fb0009f69c34ea028f,
  repChunk 14955 72 0x9f7ef4fbfb813f11ea346e9bd0e9bcbe4de674fc67a8d6ba8d5fa8d7383d6fd5d397009bbfed3759c04fd4793f4ee000000,
  repChunk 15063 72 0xa80004f080003c818e21d55555555554eec1c136f7d3701c9f58f9f5b700013757d3761c]
def group108 := [
  repChunk 55920 72 0xf5b5e0f5aae7ad4f7ad770f5b7e00013c9fe0e04ff4f0f5a0e00157778014013c00027840002f1427a7509e3d55,
  repChunk 24517 72 0x27ef3c000090a71d5383377acff7ad273d68f83d6638,
  repChunk 15185 72 0x9da1c09db7c04ecce4fa87942da750b63c9f4a70000013ef5e0027d9dc4fb5f93ed4e0,
  repChunk 25357 72 0x9f0af27c25c9f0bf42e675709dc9d1fc9d29c4e8fe13a33809d2fc4e98e9f1ef4f8fb89d37c4e9ce009d67c9d71c13e75e9f3b72765f13b3382767f,
  repChunk 15369 72 0x4f607813d6ee5437e2a1c702a1ff1510381512f80a879c4f6878442ec75556f5dc004f6d7a7b6dc00]
def group109 := [
  repChunk 15449 72 0x29cbf29ce714e6f94e83a79fbc09e7570279fbe7a05c0053d7e53dce9e95f4f4b380000,
  repChunk 15567 72 0xa7292578f666e7b32f3d99b8007b47f525675253f52567292c79ed1dc3da5f87b4871472f947439ed2fcf698e2ae6f055c6e55c1e02ad9728eff28f27156b780f2b80f079420be7931c0,
  repChunk 35073 72 0x19e567262bfb6a41ff3ca4e261cfb4c307004c6df00053b0009f60014ec0027da9197809e63704f3578a9133877dfa1dfae290273d95f948e9d48dfd4911d4907cf64ce051efe,
  repChunk 56158 72 0xa728ef7808a3aced477fca3a8e000a70748faaaaab5e6e2793bd3c9ee2794bca8f03a6393a632fa6343a792fe7939c98abe98b0e09903e000a70005380029ca40de0,
  repChunk 35255 72 0x278d3c0a362ec0027d8004fb4c6c700013c91e0278f5c4c87f26907133cfb2670725f6704bf3e4bf8e25fbf12fe380980fc9a67c4d34e1300384c8df]
def group110 := [
  repChunk 15729 72 0x25a3f25a6713157c4d58e25a8725a5f25a8712d3f92d5393bf5e09df37096bfc96c9c25b3f012d638000004babe4d43e4d48e4d43e4d48e25d270,
  repChunk 15821 72 0x4c9bf0005394543c094531d4527ca294e0db5f555568cde772fe7739d31efc98f8f3ba1e9dd17098f3ec0027da6373a7763d3bb2e98bbea2ebf3bace98d3e000a7262f3ceed78a302e0004389890e0259ff25a27,
  repChunk 15861 72 0x4c9bf121438a1c9ca1bfc50e0e9db2f19db074c8df4c907009937e000a70005393211d3b85e13b7ae09dc4f2770dca22fc5118e9903ed31e1c511be5120e288ff289270a24fc5128e5123e5128e0a25fc28967,
  repChunk 15931 72 0x21ea3aa87a9e00017880003c85117700098c6e050dbe50e0e1437f943939437f8a1c1ca1b7ca1c1c50dfe50e4f3b49e27685c9933e4c9a79da2f9da570a1e7ca1f1ca1e7c050e4e,
  repChunk 56327 72 0x4eca780843e275555666dc13b15e4ec4b800009dacf02]
def group111 := [
  repChunk 16059 72 0x22093aab232e00027523c2750dc0027563c9d5770000027603c09d777,
  repChunk 56401 72 0x9d06f122193aab19ae027433d3a1ae09d14f4e8ab8009d28f04e90b89d24f4e92b80274d3c2,
  repChunk 16255 72 0x2726dc00000000000273e3c04e76b809cf8f4e7cb8,
  repChunk 56468 72 0x2713dc00004e39789c6f7004e3f7938fae0027243c2445075560ddc009c9af,
  repChunk 56498 72 0x3385ee0270ebca23c3a700aef8f7e7c7c71f203cf902e001f257d7c97707c9df3e4f38ab33c252bb8009c42f4e21b809c4ef]
def group112 := [
  repChunk 56521 72 0x4560e22aff1158388abfde5a3d3832e455fe4564e22b1f115939157fbcb67ce0fb9157f9159384567e22b474e137922483aa8921f3844f383bf3840e9c24f2708dd383fe9c207013865e270bdc9c30f51209d4480f9c3074e1879,
  repChunk 25481 72 0x26f6bc137a6e9bcff4de83809be2f137bee026fabd37d6e09bf2f2449e7555d3dc08a87c8a91c8a87c8a91e6fe3d37f2e00022adf,
  repChunk 16693 72 0x949fc94a9e6db3dd915c94a9c949fc4a50e9b70f51301d56b17004dc07a6e05c00000000000,
  repChunk 16815 72 0x544472a2478f982e00143df943f39f35fcf9b0e50ffe5104e155578113b811179241dc128cf928e3928cf928e3cda37cda4b8002521f12913928ff89481e6d83e6d8de6d7fe6d89c4db479d8fdc94a9c949fc4a50e,
  repChunk 56617 72 0x13686e0026d5bc2a0abaa09faa0b383cefd37b777c91f542a76a867e7c9070a1afd9431380a1d7d50b3d50e5ca1b1df28bcf946ef943ef948e0f955ef95ae000f987e544475441f]
def group113 := [
  repChunk 56644 72 0x9b4cf02227a3aaa1d9aed1db9d3673f3678e475bf0021f6da3ae388f03eda3b63a3affa9f57826d0dd3685ea7ceeda3a33cd9ffaa033b002df6db472e7475bf6db5418f,
  repChunk 16937 72 0x135fde04d7ab826bf3d35fae04d837cd84b84d82fcd84380000013689e009b3570,
  repChunk 17039 72 0x53c7726287260ff68dc4e20ddf20e0720ddf20e072385f931639309fb46ea720dff20e2711c47d1c51c41cfe2617f68de8e9ae2f053ed76a7efe29f53b0009f61d9feaaaad5bcd69fcd6b380000,
  repChunk 56736 72 0x105cf898a7c98b1c416ce0105ff88301d3561e13556e46edf68dc8e46eff6a795e9aaf70832fc8339c08347c8351c106af88359c106cf88369c106efbcfa78,
  repChunk 17193 72 0xa736ea733e539a70721faaa9cae002085f20887011adfc98a9c8241c8237c411ce02095f209874d37789a6b700826fcf3b5e9a757000414fe20a87]
def group114 := [
  repChunk 56776 72 0x68cd8e099fcf4cfeb899f9f99fc708cdfe8ce4e011a27d1a31d19ffd1a09c0268b3c1344ae004d1b7a68ddd1a87d1a91c8d47e8d4ce11aa7d1ab1d3489e,
  repChunk 35427 72 0x4ccab826673d333ae13345e515f1d5425700118efd18f9c1337de99bf7000099dcf4ceeb8004675f,
  repChunk 56822 72 0x1122f91c7fb45cc71123f912539123f88e4fda2e83a654bc538575383f5386706f9faa776e04cac7ccadb8000265ebd32f6e013311e99897009996f,
  repChunk 17601 72 0x45b7f45ba745a1f45a470022e5fb45c2745b5f45b8701326de0992f72239f223c70223ff22427111ff88901c447fe2240704487e448cf3291e1dbfdc8e2fd1749d1717c8e09c4488e,
  repChunk 17691 72 0x8acfe8ad4e4c577cc58b800043bfe43c4e21e1f21e474c697a634dc00008b57e4760e087e1c087f7c43fce4c81793202e]
def group115 := [
  repChunk 17803 29 0x4363e21b2721aff21b2710d8f90da3cc4b7cc4cb8]

def groups := [group0, group1, group2, group3, group4, group5, group6, group7, group8, group9, group10, group11, group12, group13, group14, group15, group16, group17, group18, group19, group20, group21, group22, group23, group24, group25, group26, group27, group28, group29, group30, group31, group32, group33, group34, group35, group36, group37, group38, group39, group40, group41, group42, group43, group44, group45, group46, group47, group48, group49, group50, group51, group52, group53, group54, group55, group56, group57, group58, group59, group60, group61, group62, group63, group64, group65, group66, group67, group68, group69, group70, group71, group72, group73, group74, group75, group76, group77, group78, group79, group80, group81, group82, group83, group84, group85, group86, group87, group88, group89, group90, group91, group92, group93, group94, group95, group96, group97, group98, group99, group100, group101, group102, group103, group104, group105, group106, group107, group108, group109, group110, group111, group112, group113, group114, group115]
def chunks := groups.flatten

end FaroRootW6
end

section
namespace A394819

open OMA.S_oeis_a394819

inductive LabelGenerated (n width : ℕ) : List ℕ → Prop
  | block (i : Fin n) : LabelGenerated n width (List.replicate width i.val)
  | concat {left right : List ℕ} : LabelGenerated n width left →
      LabelGenerated n width right → LabelGenerated n width (left ++ right)
  | shuffle {left right : List ℕ} : LabelGenerated n width left →
      LabelGenerated n width right →
      (left.length ∣ right.length ∨ right.length ∣ left.length) →
      LabelGenerated n width (faro left right)

theorem generated_labels {n width : ℕ} (hw : 0 < width) {deck : List ℕ}
    (h : Generated n width deck) :
    LabelGenerated n width (deck.map (fun card => card / width)) := by
  induction h with
  | block i =>
    change LabelGenerated n width ((blockCards width i).map _)
    rw [blockCards_labels hw i]
    exact .block i
  | concat _ _ hl hr =>
    simpa only [List.map_append] using LabelGenerated.concat hl hr
  | shuffle _ _ hdiv hl hr =>
    rw [map_faro]
    exact .shuffle hl hr (by simpa only [List.length_map] using hdiv)

theorem lift_generated_labels {n width : ℕ} (hw : 0 < width) {word : List ℕ}
    (h : LabelGenerated n width word) :
    ∃ deck, Generated n width deck ∧ deck.map (fun card => card / width) = word := by
  induction h with
  | block i => exact ⟨blockCards width i, .block i, blockCards_labels hw i⟩
  | concat _ _ ihl ihr =>
    obtain ⟨left, hl, hleft⟩ := ihl
    obtain ⟨right, hr, hright⟩ := ihr
    exact ⟨left ++ right, .concat hl hr, by rw [List.map_append, hleft, hright]⟩
  | shuffle _ _ hdiv ihl ihr =>
    obtain ⟨left, hl, hleft⟩ := ihl
    obtain ⟨right, hr, hright⟩ := ihr
    have hd := hdiv
    rw [← hleft, ← hright, List.length_map, List.length_map] at hd
    exact ⟨faro left right, .shuffle hl hr hd, by rw [map_faro, hleft, hright]⟩

private theorem all_block_cards (n width : ℕ) :
    (List.finRange n).flatMap (blockCards width) = List.range (n*width) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map]
    change (List.finRange n).flatMap (blockCards width) ++
      (List.range' (n*width) width ++ []) = _
    rw [ih, List.append_nil, List.range_eq_range', List.range_eq_range']
    simpa [Nat.succ_mul] using (List.range'_append_1 (s := 0) (m := n*width) (n := width))

theorem label_count_blocks {n width : ℕ} (hw : 0 < width) (labels : List (Fin n))
    (i : Fin n) :
    ((labels.flatMap (blockCards width)).map (fun card => card / width)).count i.val =
      labels.count i * width := by
  induction labels with
  | nil => simp
  | cons head tail ih =>
    simp only [List.flatMap_cons, List.map_append, blockCards_labels hw, List.count_append,
      ih, List.count_replicate, List.count_cons, beq_iff_eq]
    by_cases h : head = i
    · subst head
      simp [Nat.add_mul, Nat.add_comm]
    · have hn : head.val ≠ i.val := fun he => h (Fin.ext he)
      simp [h, hn]

theorem full_perm_iff_label_count {n width : ℕ} (hw : 0 < width) {deck : List ℕ}
    (hg : Generated n width deck) :
    deck.Perm (List.range (n*width)) ↔
      ∀ i : Fin n, (deck.map (fun card => card / width)).count i.val = width := by
  obtain ⟨labels, _, hp⟩ := generated_leaf_blocks hw hg
  have hcount (i : Fin n) :
      (deck.map (fun card => card / width)).count i.val = labels.count i * width :=
    ((hp.map (fun card => card / width)).count_eq _).trans (label_count_blocks hw labels i)
  constructor
  · intro h i
    rw [((h.map (fun card => card / width)).count_eq _), ← all_block_cards, label_count_blocks hw]
    simp
  · intro h
    have he : labels.Perm (List.finRange n) := by
      apply List.perm_iff_count.mpr
      intro i
      have hh := (hcount i).symm.trans (h i)
      have hi : labels.count i = 1 := Nat.eq_of_mul_eq_mul_right hw (by simpa using hh)
      simpa using hi
    rw [← all_block_cards]
    exact hp.trans (he.flatMap (fun _ _ => List.Perm.refl _))

theorem permutationCount_eq_label_encard {n width : ℕ} (hw : 0 < width) :
    permutationCount n width =
      {word : List ℕ | LabelGenerated n width word ∧
        ∀ i : Fin n, word.count i.val = width}.encard := by
  let decks := {deck : List ℕ | Generated n width deck ∧ deck.Perm (List.range (n*width))}
  let words := {word : List ℕ | LabelGenerated n width word ∧
    ∀ i : Fin n, word.count i.val = width}
  let project : decks → words := fun d => ⟨d.val.map (fun card => card/width),
    generated_labels hw d.property.1,
    (full_perm_iff_label_count hw d.property.1).mp d.property.2⟩
  have hi : Function.Injective project := by
    intro x y h
    apply Subtype.ext
    exact full_deck_eq_of_label_word hw x.property.1 y.property.1 x.property.2 y.property.2
      (congrArg Subtype.val h)
  have hs : Function.Surjective project := by
    intro word
    obtain ⟨deck, hg, hproj⟩ := lift_generated_labels hw word.property.1
    have hp := (full_perm_iff_label_count hw hg).mpr (by rw [hproj]; exact word.property.2)
    exact ⟨⟨deck,hg,hp⟩, Subtype.ext hproj⟩
  exact Set.encard_congr (Equiv.ofBijective project ⟨hi, hs⟩)

end A394819
end

section
namespace A394819

private theorem eraseDups_map_on (f : ℕ → ℕ) (word : List ℕ)
    (hf : Set.InjOn f {a | a ∈ word}) :
    (word.map f).eraseDups = word.eraseDups.map f := by
  have hloop (rest seen : List ℕ) (hr : rest ⊆ word) (hs : seen ⊆ word) :
      List.eraseDupsBy.loop (· == ·) (rest.map f) (seen.map f) =
        (List.eraseDupsBy.loop (· == ·) rest seen).map f := by
    induction rest generalizing seen with
    | nil => simp [List.eraseDupsBy.loop]
    | cons head tail ih =>
      have hh := hr (List.mem_cons_self ..)
      have ht : tail ⊆ word := fun _ h => hr (List.mem_cons_of_mem _ h)
      have hany : (seen.map f).any (fun x => f head == x) = seen.any (fun x => head == x) := by
        rw [List.any_map]
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, Function.comp_apply, beq_iff_eq]
        exact exists_congr fun x => and_congr_right fun hx => ⟨hf hh (hs hx), congrArg f⟩
      simp only [List.map_cons, List.eraseDupsBy.loop, hany]
      cases h : seen.any (fun x => head == x)
      · apply ih (head :: seen) ht
        intro x hx
        rcases List.mem_cons.mp hx with he | hm
        · exact he.symm ▸ hh
        · exact hs hm
      · exact ih seen ht hs
  exact hloop word [] (fun _ h => h) (by simp)

private theorem idxOf_map_on (f : ℕ → ℕ) (word : List ℕ) (label : ℕ)
    (hf : ∀ a ∈ word, f a = f label → a = label) :
    (word.map f).idxOf (f label) = word.idxOf label := by
  induction word with
  | nil => rfl
  | cons head tail ih =>
    have ht := ih (fun a h => hf a (List.mem_cons_of_mem _ h))
    by_cases h : head = label
    · simp [h]
    · have hn : f head ≠ f label := fun e => h (hf head (List.mem_cons_self ..) e)
      simp [h, hn, ht]

theorem canonical_map_on (f : ℕ → ℕ) (word : List ℕ)
    (hf : Set.InjOn f {a | a ∈ word}) :
    canonical (word.map f) = canonical word := by
  simp only [canonical, eraseDups_map_on f word hf, List.map_map]
  apply List.map_congr_left
  intro a ha
  exact idxOf_map_on f word.eraseDups a
    (fun x hx => hf (List.mem_eraseDups.mp hx) ha)

theorem canonical_map (f : ℕ → ℕ) (hf : Function.Injective f) (word : List ℕ) :
    canonical (word.map f) = canonical word :=
  canonical_map_on f word hf.injOn

theorem eraseDups_idxOf_map (f : ℕ → ℕ) (hf : Function.Injective f)
    (word : List ℕ) (label : ℕ) :
    (word.map f).eraseDups.idxOf (f label) = word.eraseDups.idxOf label := by
  rw [eraseDups_map_on f word hf.injOn]
  exact idxOf_map_on f word.eraseDups label (fun _ _ eq => hf eq)

theorem canonical_decode (word : List ℕ) :
    (canonical word).map (fun i => word.eraseDups[i]!) = word := by
  unfold canonical
  rw [List.map_map]
  trans word.map id
  · apply List.map_congr_left
    intro label hlabel
    have hm : label ∈ word.eraseDups := by simpa using hlabel
    change word.eraseDups[word.eraseDups.idxOf label]! = label
    rw [getElem!_pos word.eraseDups _ (List.idxOf_lt_length_of_mem hm)]
    exact List.getElem_idxOf _
  · exact List.map_id word

theorem canonical_label_lt {word : List ℕ} {i : ℕ} (hi : i ∈ canonical word) :
    i < word.eraseDups.length := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
  exact List.idxOf_lt_length_of_mem (by simpa using ha)

theorem normalization_injective (word : List ℕ) :
    Set.InjOn word.eraseDups.idxOf {a | a ∈ word} := by
  intro a ha b hb h
  have ha' : a ∈ word.eraseDups := List.mem_eraseDups.mpr ha
  have hb' : b ∈ word.eraseDups := List.mem_eraseDups.mpr hb
  have he := congrArg (fun i => word.eraseDups[i]?) h
  rw [List.getElem?_idxOf ha', List.getElem?_idxOf hb'] at he
  exact Option.some.inj he

theorem canonical_idempotent (word : List ℕ) : canonical (canonical word) = canonical word :=
  canonical_map_on word.eraseDups.idxOf word (normalization_injective word)

theorem canonical_count (word : List ℕ) {a : ℕ} (ha : a ∈ word) :
    (canonical word).count (word.eraseDups.idxOf a) = word.count a := by
  simp only [canonical, List.count_eq_countP, List.countP_map]
  apply List.countP_congr
  intro b hb
  simp only [Function.comp_apply, beq_iff_eq]
  exact ⟨normalization_injective word hb ha, congrArg word.eraseDups.idxOf⟩

end A394819
end

section
namespace A394819

open OMA.S_oeis_a394819

def relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : ℕ) : ℕ :=
  if h : a < n then (σ ⟨a,h⟩).val else a

theorem relabel_lt {n a : ℕ} (σ : Equiv.Perm (Fin n)) (ha : a < n) :
    relabel σ a = (σ ⟨a,ha⟩).val := dif_pos ha

theorem relabel_inverse {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : ℕ) :
    relabel σ.symm (relabel σ a) = a := by
  by_cases ha : a < n
  · rw [relabel_lt σ ha, relabel_lt σ.symm (σ ⟨a,ha⟩).isLt]
    exact congrArg Fin.val (σ.symm_apply_apply ⟨a,ha⟩)
  · simp [relabel, ha]

theorem relabel_injective {n : ℕ} (σ : Equiv.Perm (Fin n)) : Function.Injective (relabel σ) :=
  Function.LeftInverse.injective (relabel_inverse σ)

theorem relabel_generated {n width : ℕ} (σ : Equiv.Perm (Fin n)) {word : List ℕ}
    (h : LabelGenerated n width word) : LabelGenerated n width (word.map (relabel σ)) := by
  induction h with
  | block i =>
    rw [List.map_replicate, relabel_lt σ i.isLt]
    exact LabelGenerated.block (σ i)
  | concat _ _ hl hr =>
    simpa only [List.map_append] using LabelGenerated.concat hl hr
  | shuffle _ _ hd hl hr =>
    rw [map_faro]
    exact LabelGenerated.shuffle hl hr (by simpa only [List.length_map] using hd)

theorem generated_label_lt {n width : ℕ} {word : List ℕ} (hw : 0 < width)
    (h : LabelGenerated n width word) {a : ℕ} (ha : a ∈ word) : a < n := by
  obtain ⟨deck, hdeck, hword⟩ := lift_generated_labels hw h
  obtain ⟨labels, _, hp⟩ := generated_leaf_blocks hw hdeck
  rw [← hword] at ha
  have hm := (hp.map (fun card => card / width)).mem_iff.mp ha
  rw [List.map_flatMap] at hm
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hm
  rw [blockCards_labels hw i] at hi
  exact (List.mem_replicate.mp hi).2 ▸ i.isLt

theorem eraseDups_nodup (word : List ℕ) : word.eraseDups.Nodup := by
  have hn (rest seen : List ℕ) (h : seen.Nodup) :
      (List.eraseDupsBy.loop (· == ·) rest seen).Nodup := by
    induction rest generalizing seen with
    | nil => simp [List.eraseDupsBy.loop, h]
    | cons head tail ih =>
      rw [List.eraseDupsBy.loop]
      cases he : seen.any (fun x => head == x)
      · apply ih
        apply List.nodup_cons.mpr
        refine ⟨?_, h⟩
        intro hm
        have ht : seen.any (fun x => head == x) = true :=
          List.any_eq_true.mpr ⟨head, hm, by simp⟩
        rw [ht] at he
        contradiction
      · exact ih seen h
  exact hn word [] (by simp)

theorem canonical_relabel_full {n width : ℕ} {word : List ℕ}
    (hw : 0 < width) (hgen : LabelGenerated n width word)
    (hcount : ∀ i : Fin n, word.count i.val = width) :
    ∃ σ : Equiv.Perm (Fin n), (canonical word).map (relabel σ) = word := by
  classical
  let labels := word.eraseDups
  have hmem (i : Fin n) : i.val ∈ labels := by
    apply List.mem_eraseDups.mpr
    exact List.count_pos_iff.mp (hcount i ▸ hw)
  let toFin : {i // i ∈ labels} ≃ Fin n := {
    toFun x := ⟨x.val, generated_label_lt hw hgen (List.mem_eraseDups.mp x.property)⟩
    invFun i := ⟨i.val, hmem i⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  let e := (List.Nodup.getEquiv labels (eraseDups_nodup word)).trans toFin
  have hlen : labels.length = n := by
    simpa using Fintype.card_congr e
  let σ : Equiv.Perm (Fin n) := (finCongr hlen.symm).trans e
  refine ⟨σ, ?_⟩
  calc
    _ = (canonical word).map (fun i => labels[i]!) := by
      apply List.map_congr_left
      intro i hi
      have hil : i < labels.length := canonical_label_lt hi
      have hin : i < n := hlen ▸ hil
      rw [relabel_lt σ hin, getElem!_pos labels i hil]
      rfl
    _ = word := canonical_decode word

theorem count_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (word : List ℕ) (i : Fin n) :
    (word.map (relabel σ)).count (σ i).val = word.count i.val := by
  have ht : relabel σ i.val = (σ i).val := relabel_lt σ i.isLt
  rw [← ht]
  induction word with
  | nil => simp
  | cons a rest ih =>
    by_cases h : a = i.val
    · simp [h, ih]
    · have hn : relabel σ a ≠ relabel σ i.val := fun he => h (relabel_injective σ he)
      simp [h, hn, ih]

theorem canonical_full {n width : ℕ} {word : List ℕ}
    (hw : 0 < width) (hgen : LabelGenerated n width word)
    (hcount : ∀ i : Fin n, word.count i.val = width) :
    LabelGenerated n width (canonical word) ∧
      (∀ i : Fin n, (canonical word).count i.val = width) ∧
      canonical (canonical word) = canonical word := by
  obtain ⟨σ, hσ⟩ := canonical_relabel_full hw hgen hcount
  have hinv : word.map (relabel σ.symm) = canonical word := by
    conv_lhs => rw [← hσ, List.map_map]
    trans (canonical word).map id
    · exact List.map_congr_left (fun i _ => relabel_inverse σ i)
    · exact List.map_id _
  have hc := relabel_generated σ.symm hgen
  rw [hinv] at hc
  refine ⟨hc, fun i => ?_, ?_⟩
  · rw [← count_relabel σ (canonical word) i, hσ]
    exact hcount (σ i)
  · have h := canonical_map (relabel σ) (relabel_injective σ) (canonical word)
    rw [hσ] at h
    exact h.symm

end A394819
end

section
namespace A394819

open OMA.S_oeis_a394819

def fullLabelWords (n width : ℕ) : Set (List ℕ) :=
  {word | LabelGenerated n width word ∧ ∀ i : Fin n, word.count i.val = width}

def canonicalFullWords (n width : ℕ) : Set (List ℕ) :=
  {word | word ∈ fullLabelWords n width ∧ canonical word = word}

noncomputable def canonicalFullEquiv {n width : ℕ} (hw : 0 < width) :
    (canonicalFullWords n width × Equiv.Perm (Fin n)) ≃ fullLabelWords n width := by
  let act : canonicalFullWords n width × Equiv.Perm (Fin n) → fullLabelWords n width :=
    fun ⟨word, σ⟩ =>
      ⟨word.val.map (relabel σ), relabel_generated σ word.property.1.1, fun i => by
        have h := count_relabel σ word.val (σ.symm i)
        rw [σ.apply_symm_apply] at h
        rw [h]
        exact word.property.1.2 (σ.symm i)⟩
  apply Equiv.ofBijective act
  constructor
  · rintro ⟨u, σ⟩ ⟨v, τ⟩ h
    have he : u.val.map (relabel σ) = v.val.map (relabel τ) := congrArg Subtype.val h
    have hc := congrArg canonical he
    rw [canonical_map _ (relabel_injective σ), canonical_map _ (relabel_injective τ),
      u.property.2, v.property.2] at hc
    have huv : u = v := Subtype.ext hc
    subst v
    congr 1
    ext i
    have hcount : u.val.count i.val = width := u.property.1.2 i
    have hm : i.val ∈ u.val := List.count_pos_iff.mp (by rw [hcount]; exact hw)
    have hl := List.map_inj_left.mp he i.val hm
    rw [relabel_lt σ i.isLt, relabel_lt τ i.isLt] at hl
    exact hl
  · intro word
    obtain ⟨σ, hs⟩ := canonical_relabel_full hw word.property.1 word.property.2
    obtain ⟨hg, hc, hfix⟩ := canonical_full hw word.property.1 word.property.2
    let u : canonicalFullWords n width := ⟨canonical word.val, ⟨hg, hc⟩, hfix⟩
    exact ⟨(u, σ), Subtype.ext hs⟩

theorem permutationCount_eq_factorial_mul {n width : ℕ} (hw : 0 < width) :
    permutationCount n width = (canonicalFullWords n width).encard * (n.factorial : ℕ∞) := by
  rw [permutationCount_eq_label_encard hw]
  change (fullLabelWords n width).encard = _
  change ENat.card (fullLabelWords n width) = _
  have hp : ENat.card (Equiv.Perm (Fin n)) = (n.factorial : ℕ∞) := by
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rw [← ENat.card_congr (canonicalFullEquiv hw), ENat.card_prod, hp]
  rfl

end A394819
end

section
namespace A394819

open OMA.S_oeis_a394819

theorem label_word_length_pos {n width : ℕ} (hw : 0 < width) {word : List ℕ}
    (h : LabelGenerated n width word) : 0 < word.length := by
  obtain ⟨p, hp, hpw⟩ := lift_generated_labels hw h
  obtain ⟨labels, hne, hperm⟩ := generated_leaf_blocks hw hp
  rw [← hpw, List.length_map, hperm.length_eq, length_blockCards_flatMap]
  exact Nat.mul_pos (List.length_pos_of_ne_nil hne) hw

theorem map_generated_of_bound {n m width : ℕ} (hw : 0 < width) {word : List ℕ}
    (h : LabelGenerated n width word) (f : ℕ → ℕ)
    (hf : ∀ a ∈ word, f a < m) :
    LabelGenerated m width (word.map f) := by
  induction h with
  | block i =>
    have hi : i.val ∈ List.replicate width i.val := List.mem_replicate.mpr ⟨hw.ne', rfl⟩
    rw [List.map_replicate]
    exact LabelGenerated.block ⟨f i.val, hf _ hi⟩
  | concat _ _ hl hr =>
    rw [List.map_append]
    exact LabelGenerated.concat
      (hl (fun a ha => hf a (List.mem_append_left _ ha)))
      (hr (fun a ha => hf a (List.mem_append_right _ ha)))
  | shuffle h₁ h₂ hd hl hr =>
    have hp := faro_perm _ _ (label_word_length_pos hw h₁) (label_word_length_pos hw h₂) hd
    rw [map_faro]
    exact LabelGenerated.shuffle
      (hl (fun a ha => hf a (hp.mem_iff.mpr (List.mem_append_left _ ha))))
      (hr (fun a ha => hf a (hp.mem_iff.mpr (List.mem_append_right _ ha))))
      (by simpa only [List.length_map] using hd)

theorem canonical_generated_subword {n width : ℕ} (hw : 0 < width) {word : List ℕ}
    (h : LabelGenerated n width word) :
    LabelGenerated word.eraseDups.length width (canonical word) := by
  apply map_generated_of_bound hw h
  intro a ha
  exact List.idxOf_lt_length_of_mem (List.mem_eraseDups.mpr ha)

theorem canonical_full_subword {n width : ℕ} (hw : 0 < width) {word : List ℕ}
    (hg : LabelGenerated n width word) (hh : ∀ a ∈ word, word.count a = width) :
    canonical word ∈ canonicalFullWords word.eraseDups.length width := by
  refine ⟨⟨canonical_generated_subword hw hg, ?_⟩, canonical_idempotent word⟩
  intro i
  let a := word.eraseDups[i.val]
  have hm : a ∈ word.eraseDups := List.getElem_mem _
  have ha : a ∈ word := List.mem_eraseDups.mp hm
  have hi : word.eraseDups.idxOf a = i.val := (eraseDups_nodup word).idxOf_getElem i.val i.isLt
  rw [← hi, canonical_count word ha]
  exact hh a ha

theorem fullLabelWords_length {n width : ℕ} (hw : 0 < width) {word : List ℕ}
    (h : word ∈ fullLabelWords n width) : word.length = n * width := by
  obtain ⟨deck, hg, hword⟩ := lift_generated_labels hw h.1
  have hp := (full_perm_iff_label_count hw hg).mpr (by rw [hword]; exact h.2)
  rw [← hword, List.length_map, hp.length_eq, List.length_range]

theorem subword_length {n width : ℕ} (hw : 0 < width) {word : List ℕ}
    (hg : LabelGenerated n width word) (hh : ∀ a ∈ word, word.count a = width) :
    word.length = word.eraseDups.length * width := by
  have h := fullLabelWords_length hw (canonical_full_subword hw hg hh).1
  simpa only [canonical, List.length_map] using h

theorem label_count_dvd {n width : ℕ} (hw : 0 < width) {word : List ℕ}
    (h : LabelGenerated n width word) {a : ℕ} (ha : a ∈ word) :
    width ∣ word.count a := by
  let i : Fin n := ⟨a, generated_label_lt hw h ha⟩
  obtain ⟨deck, hg, hp⟩ := lift_generated_labels hw h
  obtain ⟨labels, _, hl⟩ := generated_leaf_blocks hw hg
  have hc := (hl.map (fun card => card/width)).count_eq a
  rw [hp] at hc
  have he := label_count_blocks hw labels i
  exact hc.trans he ▸ dvd_mul_left _ _

private theorem children_once_of_perm {n width : ℕ} (hw : 0 < width)
    {left right parent : List ℕ} (hl : LabelGenerated n width left) (hr : LabelGenerated n width right)
    (hp : parent.Perm (left ++ right)) (hf : ∀ a ∈ parent, parent.count a = width) :
    (∀ a ∈ left, left.count a = width) ∧ (∀ a ∈ right, right.count a = width) ∧
      left.Disjoint right := by
  have htotal (a : ℕ) (ha : a ∈ left ++ right) : left.count a + right.count a = width := by
    rw [← List.count_append, ← hp.count_eq]
    exact hf a (hp.mem_iff.mpr ha)
  have hleft (a : ℕ) (ha : a ∈ left) : left.count a = width := by
    have ht := htotal a (List.mem_append_left _ ha)
    have h := Nat.le_of_dvd (List.count_pos_iff.mpr ha) (label_count_dvd hw hl ha)
    omega
  have hright (a : ℕ) (ha : a ∈ right) : right.count a = width := by
    have ht := htotal a (List.mem_append_right _ ha)
    have h := Nat.le_of_dvd (List.count_pos_iff.mpr ha) (label_count_dvd hw hr ha)
    omega
  refine ⟨hleft, hright, List.disjoint_left.mpr (fun a ha hb => ?_)⟩
  have ht := htotal a (List.mem_append_left _ ha)
  rw [hleft a ha, hright a hb] at ht
  omega

theorem concat_children_once {n width : ℕ} (hw : 0 < width)
    {left right : List ℕ} (hl : LabelGenerated n width left) (hr : LabelGenerated n width right)
    (hf : ∀ a ∈ left ++ right, (left ++ right).count a = width) :
    (∀ a ∈ left, left.count a = width) ∧ (∀ a ∈ right, right.count a = width) ∧
      left.Disjoint right :=
  children_once_of_perm hw hl hr (List.Perm.refl _) hf

theorem faro_children_once {n width : ℕ} (hw : 0 < width)
    {left right : List ℕ} (hl : LabelGenerated n width left) (hr : LabelGenerated n width right)
    (hd : left.length ∣ right.length ∨ right.length ∣ left.length)
    (hf : ∀ a ∈ faro left right, (faro left right).count a = width) :
    (∀ a ∈ left, left.count a = width) ∧ (∀ a ∈ right, right.count a = width) ∧
      left.Disjoint right :=
  children_once_of_perm hw hl hr (faro_perm _ _ (label_word_length_pos hw hl)
    (label_word_length_pos hw hr) hd) hf

end A394819
end

section
namespace A394819

open OMA.S_oeis_a394819

private def joinRename (left right : List ℕ) (a : ℕ) : ℕ :=
  if a ∈ left then left.eraseDups.idxOf a
  else right.eraseDups.idxOf a + left.eraseDups.length

private theorem joinRename_injective (left right : List ℕ) :
    Set.InjOn (joinRename left right) {a | a ∈ left ++ right} := by
  intro a ha b hb he
  change a ∈ left ++ right at ha
  change b ∈ left ++ right at hb
  by_cases hal : a ∈ left <;> by_cases hbl : b ∈ left
  · simp only [joinRename, if_pos hal, if_pos hbl] at he
    exact normalization_injective left hal hbl he
  · simp only [joinRename, if_pos hal, if_neg hbl] at he
    have hlt := List.idxOf_lt_length_of_mem (List.mem_eraseDups.mpr hal)
    omega
  · simp only [joinRename, if_neg hal, if_pos hbl] at he
    have hlt := List.idxOf_lt_length_of_mem (List.mem_eraseDups.mpr hbl)
    omega
  · simp only [joinRename, if_neg hal, if_neg hbl, Nat.add_right_cancel_iff] at he
    exact normalization_injective right ((List.mem_append.mp ha).resolve_left hal)
      ((List.mem_append.mp hb).resolve_left hbl) he

theorem canonical_faro_join (left right : List ℕ) (hd : left.Disjoint right)
    (hl : 0 < left.length) (hr : 0 < right.length)
    (hdiv : left.length ∣ right.length ∨ right.length ∣ left.length) :
    canonical (faro left right) =
      canonical (faro (canonical left) ((canonical right).map (· + left.eraseDups.length))) := by
  have hleft : left.map (joinRename left right) = canonical left := by
    unfold canonical
    apply List.map_congr_left
    intro a ha
    simp [joinRename, ha]
  have hright : right.map (joinRename left right) =
      (canonical right).map (· + left.eraseDups.length) := by
    rw [canonical, List.map_map]
    apply List.map_congr_left
    intro a ha
    simp [joinRename, show a ∉ left from fun h => hd h ha]
  have hp := faro_perm left right hl hr hdiv
  have hinj : Set.InjOn (joinRename left right) {a | a ∈ faro left right} :=
    fun _ ha _ hb he => joinRename_injective left right (hp.mem_iff.mp ha) (hp.mem_iff.mp hb) he
  rw [← hleft, ← hright, ← map_faro]
  exact (canonical_map_on _ _ hinj).symm

theorem canonical_append_disjoint (left right : List ℕ) (hd : left.Disjoint right) :
    canonical (left ++ right) =
      canonical left ++ (canonical right).map (· + left.eraseDups.length) := by
  have hremove : right.removeAll left = right := by
    apply List.filter_eq_self.mpr
    intro a ha
    have hnot : a ∉ left := fun hl => hd hl ha
    simp [hnot]
  have hdedup : (left ++ right).eraseDups = left.eraseDups ++ right.eraseDups := by
    rw [List.eraseDups_append, hremove]
  simp only [canonical, hdedup, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro a ha
    exact List.idxOf_append_of_mem (List.mem_eraseDups.mpr ha)
  · apply List.map_congr_left
    intro a ha
    have hnot : a ∉ left.eraseDups := fun hl => hd (List.mem_eraseDups.mp hl) ha
    rw [List.idxOf_append_of_notMem hnot]
    exact Nat.add_comm _ _

end A394819
end

section
namespace A394819

open OMA.S_oeis_a394819

private theorem split_sizes {n width : ℕ} (hw : 0 < width)
    {left right word : List ℕ} (hl : LabelGenerated n width left)
    (hr : LabelGenerated n width right)
    (hc : ∀ a ∈ left, left.count a = width)
    (hd : ∀ a ∈ right, right.count a = width)
    (hp : word.Perm (left ++ right)) (hlen : word.length = n * width) :
    0 < left.eraseDups.length ∧ 0 < right.eraseDups.length ∧
      left.eraseDups.length + right.eraseDups.length = n := by
  have hleft := subword_length hw hl hc
  have hright := subword_length hw hr hd
  have hposl := label_word_length_pos hw hl
  have hposr := label_word_length_pos hw hr
  rw [hleft] at hposl
  rw [hright] at hposr
  refine ⟨Nat.pos_of_ne_zero (by intro h; simp [h] at hposl),
    Nat.pos_of_ne_zero (by intro h; simp [h] at hposr), ?_⟩
  apply Nat.eq_of_mul_eq_mul_right hw
  rw [Nat.add_mul, ← hleft, ← hright, ← List.length_append, ← hp.length_eq, hlen]

theorem canonicalFullWords_decompose {n width : ℕ} (hw : 0 < width) {word : List ℕ}
    (h : word ∈ canonicalFullWords n width) :
    (n = 1 ∧ word = List.replicate width 0) ∨
      ∃ i j, 0 < i ∧ 0 < j ∧ i + j = n ∧
        ∃ left ∈ canonicalFullWords i width, ∃ right ∈ canonicalFullWords j width,
          word ∈ joinPatterns i j left right := by
  obtain ⟨⟨hg, hcount⟩, hcanon⟩ := h
  have hlen := fullLabelWords_length hw (show word ∈ fullLabelWords n width from ⟨hg, hcount⟩)
  have hf (a : ℕ) (ha : a ∈ word) : word.count a = width :=
    hcount ⟨a, generated_label_lt hw hg ha⟩
  cases hg with
  | block k =>
    have hn : n = 1 := by
      simp only [List.length_replicate] at hlen
      exact (Nat.eq_of_mul_eq_mul_right hw (by simpa only [Nat.one_mul] using hlen)).symm
    have hz : k.val = 0 := by have := k.isLt; omega
    exact Or.inl ⟨hn, by simp [hz]⟩
  | concat hl hr =>
    obtain ⟨hc, hd, hdisj⟩ := concat_children_once hw hl hr hf
    obtain ⟨hi, hj, hij⟩ := split_sizes hw hl hr hc hd (List.Perm.refl _) hlen
    refine Or.inr ⟨_, _, hi, hj, hij, _, canonical_full_subword hw hl hc,
      _, canonical_full_subword hw hr hd, ?_⟩
    rw [← hcanon, canonical_append_disjoint _ _ hdisj]
    unfold joinPatterns
    split <;> simp
  | shuffle hl hr hdiv =>
    obtain ⟨hc, hd, hdisj⟩ := faro_children_once hw hl hr hdiv hf
    have hposl := label_word_length_pos hw hl
    have hposr := label_word_length_pos hw hr
    have hp := faro_perm _ _ hposl hposr hdiv
    obtain ⟨hi, hj, hij⟩ := split_sizes hw hl hr hc hd hp hlen
    have hblocks := hdiv
    rw [subword_length hw hl hc, subword_length hw hr hd,
      Nat.mul_dvd_mul_iff_right hw, Nat.mul_dvd_mul_iff_right hw] at hblocks
    refine Or.inr ⟨_, _, hi, hj, hij, _, canonical_full_subword hw hl hc,
      _, canonical_full_subword hw hr hd, ?_⟩
    rw [← hcanon, canonical_faro_join _ _ hdisj hposl hposr hdiv]
    simp [joinPatterns, hblocks]

end A394819
end

section
namespace A394819

open OMA.S_oeis_a394819

theorem singleBlock_canonicalFullWords (width : ℕ) :
    List.replicate width 0 ∈ canonicalFullWords 1 width := by
  refine ⟨⟨LabelGenerated.block ⟨0, by decide⟩, ?_⟩, ?_⟩
  · intro i
    simp
  · unfold canonical
    apply List.map_congr_left (g := id) (f := (List.replicate width 0).eraseDups.idxOf) (by
      intro a ha
      obtain ⟨hw, rfl⟩ := List.mem_replicate.mp ha
      cases width with
      | zero => simp at hw
      | succ k => simp [List.replicate_succ, List.eraseDups_cons])
    |>.trans (List.map_id _)

theorem joinPatterns_canonicalFullWords {i j width : ℕ} (hw : 0 < width)
    {left right word : List ℕ} (hl : left ∈ canonicalFullWords i width)
    (hr : right ∈ canonicalFullWords j width) (hm : word ∈ joinPatterns i j left right) :
    word ∈ canonicalFullWords (i+j) width := by
  let shifted := right.map (· + i)
  have hinj : Function.Injective (fun b : ℕ => b+i) := fun _ _ h => Nat.add_right_cancel h
  have hgl : LabelGenerated (i+j) width left := by
    simpa using map_generated_of_bound hw hl.1.1 id (fun a ha =>
      Nat.lt_of_lt_of_le (generated_label_lt hw hl.1.1 ha) (Nat.le_add_right i j))
  have hgr : LabelGenerated (i+j) width shifted :=
    map_generated_of_bound hw hr.1.1 _ (fun a ha => by
      have := generated_label_lt hw hr.1.1 ha
      omega)
  have hshift (a : ℕ) (ha : a ∈ shifted) : i ≤ a := by
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    omega
  have hd : left.Disjoint shifted := List.disjoint_left.mpr (fun a ha hb => by
    have := generated_label_lt hw hl.1.1 ha
    have := hshift a hb
    omega)
  have hcounts (a : Fin (i+j)) : (left ++ shifted).count a.val = width := by
    rw [List.count_append]
    by_cases ha : a.val < i
    · rw [hl.1.2 ⟨a.val, ha⟩, List.count_eq_zero_of_not_mem (fun h => (Nat.not_le_of_lt ha) (hshift _ h)),
        Nat.add_zero]
    · have hs : a.val = (a.val-i)+i := by omega
      have hi : a.val-i < j := by have := a.isLt; omega
      have hc := (List.count_map_of_injective right (· + i) hinj (a.val-i)).trans (hr.1.2 ⟨_, hi⟩)
      change shifted.count ((a.val-i)+i) = width at hc
      rw [← hs] at hc
      rw [List.count_eq_zero_of_not_mem (fun h => ha (generated_label_lt hw hl.1.1 h)), hc,
        Nat.zero_add]
  have hleftSize : left.eraseDups.length = i := by
    apply Nat.eq_of_mul_eq_mul_right hw
    rw [← subword_length hw hl.1.1 (fun a ha => hl.1.2 ⟨a, generated_label_lt hw hl.1.1 ha⟩)]
    exact fullLabelWords_length hw hl.1
  have happ : left ++ shifted ∈ canonicalFullWords (i+j) width := by
    refine ⟨⟨.concat hgl hgr, hcounts⟩, ?_⟩
    rw [canonical_append_disjoint _ _ hd, hl.2, hleftSize]
    change left ++ (canonical (right.map (· + i))).map (· + i) = left ++ shifted
    rw [canonical_map _ hinj, hr.2]
  by_cases hdiv : i ∣ j ∨ j ∣ i
  · simp only [joinPatterns, if_pos hdiv, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact happ
    have hlenl := fullLabelWords_length hw hl.1
    have hlenr : shifted.length = j*width := by
      simpa only [shifted, List.length_map] using fullLabelWords_length hw hr.1
    have hdiv' : left.length ∣ shifted.length ∨ shifted.length ∣ left.length := by
      rwa [hlenl, hlenr, Nat.mul_dvd_mul_iff_right hw, Nat.mul_dvd_mul_iff_right hw]
    have hp := faro_perm _ _ (label_word_length_pos hw hgl) (label_word_length_pos hw hgr) hdiv'
    obtain ⟨hg, hc, hh⟩ := canonical_full hw (.shuffle hgl hgr hdiv')
      (fun a => (hp.count_eq a.val).trans (hcounts a))
    exact ⟨⟨hg, hc⟩, hh⟩
  · simp [joinPatterns, hdiv] at hm
    rw [hm]
    exact happ

end A394819
end

section
namespace A394819

theorem patternTable_size (width n : ℕ) : (patternTable width n).size = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      change (patternTable width (n+2)).size = n+2+1
      rw [patternTable, Array.size_push, ih]

theorem patternTable_prefix (width n j : ℕ) (hj : j ≤ n) :
    (patternTable width (n+1))[j]! = (patternTable width n)[j]! := by
  cases n with
  | zero =>
    have : j = 0 := by omega
    subst j
    rfl
  | succ n =>
    have hl : j < (patternTable width (n+1)).size := by rw [patternTable_size]; omega
    change (patternTable width (n+2))[j]! = (patternTable width (n+1))[j]!
    simp only [getElem!_def]
    rw [patternTable.eq_3, Array.getElem?_push_lt hl]
    rw [getElem?_pos (patternTable width (n+1)) j hl]

private theorem patternTable_entry (width n j : ℕ) (hj : j ≤ n) :
    (patternTable width n)[j]! = (patternTable width j)[j]! := by
  induction n with
  | zero =>
    have : j = 0 := by omega
    subst j
    rfl
  | succ n ih =>
    by_cases h : j = n+1
    · subst j
      rfl
    · have hle : j ≤ n := by omega
      rw [patternTable_prefix width n j hle, ih hle]

theorem patternTable_last (width n : ℕ) :
    (patternTable width (n+2))[n+2]! =
      distinctPatterns ((List.range (n+1)).flatMap fun k =>
        (patternTable width (n+1))[k+1]!.flatMap fun left =>
          (patternTable width (n+1))[n+2-(k+1)]!.flatMap fun right =>
            joinPatterns (k+1) (n+2-(k+1)) left right) := by
  rw [patternTable.eq_3]
  simp only [getElem!_def, Array.getElem?_push, patternTable_size,
    if_true]

theorem mem_patternTable {width : ℕ} (hw : 0 < width) (n : ℕ) (hn : 0 < n)
    (word : List ℕ) :
    word ∈ (patternTable width n)[n]! ↔ word ∈ canonicalFullWords n width := by
  induction n using Nat.strong_induction_on generalizing word with
  | h n ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero =>
        change word ∈ [List.replicate width 0] ↔ _
        constructor
        · intro h
          rw [List.mem_singleton.mp h]
          exact singleBlock_canonicalFullWords width
        · intro h
          rcases canonicalFullWords_decompose hw h with ⟨_, he⟩ | ⟨i, j, hi, hj, he, _⟩
          · exact List.mem_singleton.mpr he
          · omega
      | succ n =>
        change word ∈ (patternTable width (n+2))[n+2]! ↔ _
        rw [patternTable_last, mem_distinctPatterns]
        simp only [List.mem_flatMap, List.mem_range]
        constructor
        · rintro ⟨k, hk, left, hl, right, hr, hm⟩
          have hi : 0 < k+1 := by omega
          have hj : 0 < n+2-(k+1) := by omega
          rw [patternTable_entry width (n+1) (k+1) (by omega)] at hl
          rw [patternTable_entry width (n+1) (n+2-(k+1)) (by omega)] at hr
          have h := joinPatterns_canonicalFullWords hw
            ((ih (k+1) (by omega) hi left).mp hl)
            ((ih (n+2-(k+1)) (by omega) hj right).mp hr) hm
          rwa [show k+1+(n+2-(k+1)) = n+2 by omega] at h
        · intro h
          rcases canonicalFullWords_decompose hw h with ⟨he, _⟩ | ⟨i, j, hi, hj, he, left, hl, right, hr, hm⟩
          · omega
          · have hi' : i-1+1 = i := by omega
            have hj' : n+2-i = j := by omega
            refine ⟨i-1, by omega, left, ?_, right, ?_, ?_⟩
            · rw [hi', patternTable_entry width (n+1) i (by omega)]
              exact (ih i (by omega) hi left).mpr hl
            · rw [hi', hj', patternTable_entry width (n+1) j (by omega)]
              exact (ih j (by omega) hj right).mpr hr
            · rwa [hi', hj']

theorem patternTable_last_nodup (width n : ℕ) :
    ((patternTable width n)[n]!).Nodup := by
  cases n with
  | zero => simp [patternTable]
  | succ n =>
    cases n with
    | zero => simp [patternTable]
    | succ n =>
      rw [patternTable_last]
      exact distinctPatterns_nodup _

theorem canonicalFullWords_encard_eq_patternCount {n width : ℕ}
    (hw : 0 < width) (hn : 0 < n) :
    (canonicalFullWords n width).encard = (patternCount n width : ℕ∞) := by
  let words := (patternTable width n)[n]!
  have he : (↑words.toFinset : Set (List ℕ)) = canonicalFullWords n width := by
    ext word
    rw [Finset.mem_coe, List.mem_toFinset]
    exact mem_patternTable hw n hn word
  rw [← he, Set.encard_coe_eq_coe_finsetCard,
    List.toFinset_card_of_nodup (patternTable_last_nodup width n)]
  rfl

theorem permutationCount_eq_patternCount {n width : ℕ} (hw : 0 < width) (hn : 0 < n) :
    OMA.S_oeis_a394819.permutationCount n width =
      (patternCount n width : ℕ∞) * (n.factorial : ℕ∞) := by
  rw [permutationCount_eq_factorial_mul hw, canonicalFullWords_encard_eq_patternCount hw hn]

end A394819
end

section
namespace A394819

theorem packedJoinTable_size (width n : ℕ) : (packedJoinTable width n).size = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      change (packedJoinTable width (n+2)).size = n+2+1
      rw [packedJoinTable, Array.size_push, ih]

theorem packedJoinTable_entry (width n j : ℕ) (hj : j ≤ n) :
    (packedJoinTable width n)[j]! = (packedJoinTable width j)[j]! := by
  induction n with
  | zero =>
    have : j = 0 := by omega
    subst j
    rfl
  | succ n ih =>
    by_cases h : j = n+1
    · subst j
      rfl
    · have hj' : j ≤ n := by omega
      apply Eq.trans _ (ih hj')
      cases n with
      | zero =>
        have : j = 0 := by omega
        subst j
        rfl
      | succ n =>
        have hlt : j < (packedJoinTable width (n+1)).size := by
          rw [packedJoinTable_size]
          omega
        change (packedJoinTable width (n+2))[j]! = (packedJoinTable width (n+1))[j]!
        simp only [getElem!_def]
        rw [packedJoinTable.eq_3, Array.getElem?_push_lt hlt]
        rw [getElem?_pos (packedJoinTable width (n+1)) j hlt]

def packedCandidates (previous : Array (List ℕ)) (n width : ℕ) : List ℕ :=
  (List.range (n+1)).flatMap fun k =>
    let i := k+1
    let j := n+2-i
    previous[i]!.flatMap fun left =>
      previous[j]!.flatMap fun right => packedJoin width i j left right

def collectKeys (keys : List ℕ) : Std.TreeSet ℕ :=
  keys.foldl (fun seen key => seen.insert key) {}

theorem packedJoinTable_last (width n : ℕ) :
    (packedJoinTable width (n+2))[n+2]! =
      (collectKeys (packedCandidates (packedJoinTable width (n+1)) n width)).toList := by
  rw [packedJoinTable.eq_3]
  simp only [getElem!_def, Array.getElem?_push, packedJoinTable_size, if_true,
    collectKeys, packedCandidates, List.foldl_flatMap]

theorem mem_collectKeys (keys : List ℕ) (key : ℕ) :
    key ∈ (collectKeys keys).toList ↔ key ∈ keys := by
  have h (rest : List ℕ) (seen : Std.TreeSet ℕ) :
      key ∈ rest.foldl (fun s k => s.insert k) seen ↔ key ∈ seen ∨ key ∈ rest := by
    induction rest generalizing seen with
    | nil => simp
    | cons head tail ih =>
      rw [List.foldl_cons, ih, Std.TreeSet.mem_insert]
      simp only [List.mem_cons]
      aesop
  simpa [collectKeys] using h keys {}

theorem packWord_replicate_zero (width : ℕ) : packWord (List.replicate width 0) = 0 := by
  induction width with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, packWord, ih]

theorem packedJoin_of_full {i j width : ℕ} (hw : 0 < width)
    (hi : 0 < i) (hj : 0 < j) (hb : i+j ≤ 16)
    {left right : List ℕ} (hl : left ∈ canonicalFullWords i width)
    (hr : right ∈ canonicalFullWords j width) :
    packedJoin width i j (packWord left) (packWord right) =
      (joinPatterns i j left right).map packWord :=
  packedJoin_eq width i j hw hi hj left right (fullLabelWords_length hw hl.1)
    (fullLabelWords_length hw hr.1)
    (fun _ ha => by have := generated_label_lt hw hl.1.1 ha; omega)
    (fun _ ha => by have := generated_label_lt hw hr.1.1 ha; omega)

theorem mem_packedJoinTable {width : ℕ} (hw : 0 < width) (n : ℕ) (hn : 0 < n) (hb : n ≤ 16)
    (key : ℕ) :
    key ∈ (packedJoinTable width n)[n]! ↔
      ∃ word ∈ canonicalFullWords n width, packWord word = key := by
  induction n using Nat.strong_induction_on generalizing key with
  | h n ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero =>
        change key ∈ [0] ↔ _
        constructor
        · intro h
          rw [List.mem_singleton.mp h]
          exact ⟨_, singleBlock_canonicalFullWords width, packWord_replicate_zero width⟩
        · rintro ⟨word, hf, hkey⟩
          rcases canonicalFullWords_decompose hw hf with ⟨_, he⟩ | ⟨i, j, hi, hj, he, _⟩
          · rw [he, packWord_replicate_zero] at hkey
            exact List.mem_singleton.mpr hkey.symm
          · omega
      | succ n =>
        change key ∈ (packedJoinTable width (n+2))[n+2]! ↔ _
        rw [packedJoinTable_last, mem_collectKeys]
        simp only [packedCandidates, List.mem_flatMap, List.mem_range]
        constructor
        · rintro ⟨k, hk, lkey, hl, rkey, hr, hp⟩
          let i := k+1
          let j := n+2-i
          have hi : 0 < i := by dsimp [i]; omega
          have hj : 0 < j := by dsimp [i, j]; omega
          have he : i+j = n+2 := by dsimp [i, j]; omega
          change lkey ∈ (packedJoinTable width (n+1))[i]! at hl
          change rkey ∈ (packedJoinTable width (n+1))[j]! at hr
          change key ∈ packedJoin width i j lkey rkey at hp
          rw [packedJoinTable_entry width (n+1) i (by omega)] at hl
          rw [packedJoinTable_entry width (n+1) j (by omega)] at hr
          obtain ⟨left, hleft, rfl⟩ := (ih i (by omega) hi (by omega) lkey).mp hl
          obtain ⟨right, hright, rfl⟩ := (ih j (by omega) hj (by omega) rkey).mp hr
          rw [packedJoin_of_full hw hi hj (by omega) hleft hright] at hp
          obtain ⟨word, hword, rfl⟩ := List.mem_map.mp hp
          exact ⟨word, he ▸ joinPatterns_canonicalFullWords hw hleft hright hword, rfl⟩
        · rintro ⟨word, hword, rfl⟩
          rcases canonicalFullWords_decompose hw hword with ⟨he, _⟩ |
            ⟨i, j, hi, hj, he, left, hl, right, hr, hm⟩
          · omega
          · have hi' : i-1+1 = i := by omega
            have hj' : n+2-i = j := by omega
            refine ⟨i-1, by omega, packWord left, ?_, packWord right, ?_, ?_⟩
            · rw [hi', packedJoinTable_entry width (n+1) i (by omega)]
              exact (ih i (by omega) hi (by omega) _).mpr ⟨left, hl, rfl⟩
            · rw [hi', hj', packedJoinTable_entry width (n+1) j (by omega)]
              exact (ih j (by omega) hj (by omega) _).mpr ⟨right, hr, rfl⟩
            · rw [hi', hj', packedJoin_of_full hw hi hj (by omega) hl hr]
              exact List.mem_map_of_mem hm

theorem packedJoinTable_nodup (width n : ℕ) :
    ((packedJoinTable width n)[n]!).Nodup := by
  cases n with
  | zero => simp [packedJoinTable]
  | succ n =>
    cases n with
    | zero => simp [packedJoinTable]
    | succ n =>
      rw [packedJoinTable_last]
      exact Std.TreeSet.distinct_toList.imp (fun h he => h (by simp [he]))

theorem packedJoinCount_eq_patternCount {n width : ℕ}
    (hw : 0 < width) (hn : 0 < n) (hb : n ≤ 16) :
    packedJoinCount n width = patternCount n width := by
  let row := (patternTable width n)[n]!
  have hnodup : (row.map packWord).Nodup := by
    apply (patternTable_last_nodup width n).map_on
    intro left hl right hr he
    have hl' := (mem_patternTable hw n hn left).mp hl
    have hr' := (mem_patternTable hw n hn right).mp hr
    exact packWord_injective_of_length
      (fun _ ha => Nat.lt_of_lt_of_le (generated_label_lt hw hl'.1.1 ha) hb)
      (fun _ ha => Nat.lt_of_lt_of_le (generated_label_lt hw hr'.1.1 ha) hb)
      ((fullLabelWords_length hw hl'.1).trans (fullLabelWords_length hw hr'.1).symm) he
  have hp : ((packedJoinTable width n)[n]!).Perm (row.map packWord) := by
    apply (List.perm_ext_iff_of_nodup (packedJoinTable_nodup width n) hnodup).mpr
    intro key
    rw [mem_packedJoinTable hw n hn hb, List.mem_map]
    exact exists_congr fun word => and_congr_left' (mem_patternTable hw n hn word).symm
  have he := hp.length_eq
  rw [List.length_map] at he
  exact he

end A394819
end

section
namespace A394819

private theorem packedCandidates_subset_ordinals_of_childRows (previous : Array (List Nat))
    (rows : Array (Array Nat)) (n width : Nat)
    (included : ∀ b : Nat, 0 < b → b ≤ n+1 → previous[b]! ⊆ (rows[b]!).toList) :
    packedCandidates previous n width ⊆
      (List.range (packedJoinSplitOffset (n+2) rows 1 (n+1))).map
        (packedJoinAtOrdinal width (n+2) rows) := by
  intro key member
  simp only [packedCandidates, List.mem_flatMap, List.mem_range] at member
  obtain ⟨k, hk, left, hl, right, hr, hj⟩ := member
  obtain ⟨i, hi, hli⟩ := List.mem_iff_getElem.mp (included (k+1) (by omega) (by omega) hl)
  obtain ⟨j, hj', hrj⟩ := List.mem_iff_getElem.mp (included (n+2-(k+1)) (by omega) (by omega) hr)
  obtain ⟨op, hop, hkey⟩ := List.mem_iff_getElem.mp hj
  have leftIndex : i < rows[1+k]!.size := by simpa [Nat.add_comm] using hi
  have rightIndex : j < rows[n+2-(1+k)]!.size := by simpa [Nat.add_comm 1 k] using hj'
  rw [packedJoin_length_eq_stride] at hop
  obtain ⟨ordinal, bound, same⟩ :=
    packedJoinAtOrdinal_contains width (n+2) rows k i j op (by omega) leftIndex rightIndex
      (by simpa [Nat.add_comm 1 k] using hop)
  refine List.mem_map.mpr ⟨ordinal, List.mem_range.mpr (by simpa using bound), ?_⟩
  have left_eq : (rows[k+1]!)[i]! = left := by
    rw [getElem!_pos _ _ (by simpa using hi), ← Array.getElem_toList]
    exact hli
  have right_eq : (rows[n+2-(k+1)]!)[j]! = right := by
    rw [getElem!_pos _ _ (by simpa using hj'), ← Array.getElem_toList]
    exact hrj
  rw [same, Nat.add_comm 1 k, left_eq, right_eq, getElem!_pos _ _]
  · exact hkey

private theorem ordinals_subset_packedCandidates (previous : Array (List Nat))
    (rows : Array (Array Nat)) (n width : Nat)
    (sound : ∀ b : Nat, 0 < b → b ≤ n+1 → (rows[b]!).toList ⊆ previous[b]!) :
    ((List.range (packedJoinSplitOffset (n+2) rows 1 (n+1))).map
      (packedJoinAtOrdinal width (n+2) rows)) ⊆ packedCandidates previous n width := by
  intro key member
  obtain ⟨rank, hRank, rfl⟩ := List.mem_map.mp member
  obtain ⟨k, hk, left, hl, right, hr, hjoin⟩ :=
    packedJoinAtOrdinal_mem width (n+2) rows rank (by simpa using List.mem_range.mp hRank)
  simp only [packedCandidates, List.mem_flatMap, List.mem_range]
  rw [Nat.add_comm 1 k] at hl hr hjoin
  exact ⟨k, by omega, left, sound _ (by omega) (by omega) hl,
    right, sound _ (by omega) (by omega) hr, hjoin⟩

theorem ordinalRepresentatives_subset_packedRow
    (rows : Array (Array Nat)) (n width : Nat)
    (sound : ∀ b : Nat, 0 < b → b ≤ n+1 →
      (rows[b]!).toList ⊆ (packedJoinTable width (n+1))[b]!)
    (representatives : List Nat)
    (bounded : representatives ⊆ List.range (packedJoinSplitOffset (n+2) rows 1 (n+1))) :
    representatives.map (packedJoinAtOrdinal width (n+2) rows) ⊆
      (packedJoinTable width (n+2))[n+2]! := by
  intro key member
  obtain ⟨ordinal, selected, rfl⟩ := List.mem_map.mp member
  rw [packedJoinTable_last, mem_collectKeys]
  exact ordinals_subset_packedCandidates _ rows n width sound (List.mem_map_of_mem (bounded selected))

theorem ordinalEncodedRows_sound (width limit : Nat) (fields : Array (Nat × Nat × Nat))
    (base : ordinalEncodedRowSize fields 1 = 1)
    (valid : ∀ blocks, 1 < blocks → blocks ≤ limit →
      decodeOrdinalFields (fields[blocks]!).2.1 (fields[blocks]!).1 (fields[blocks]!).2.2 ⊆
        List.range (packedJoinSplitOffset blocks (ordinalEncodedRows width fields) 1 (blocks-1))) :
    ∀ blocks, 0 < blocks → blocks ≤ limit →
      ((ordinalEncodedRows width fields)[blocks]!).toList ⊆ (packedJoinTable width blocks)[blocks]! := by
  intro blocks
  induction blocks using Nat.strong_induction_on with
  | h blocks ih =>
    intro positive bounded
    rw [ordinalEncodedRows_entry, List.toList_toArray]
    cases blocks with
    | zero => omega
    | succ blocks =>
      cases blocks with
      | zero =>
        simp [ordinalEncodedRow, ordinalEncodedKeyAt, base, packedJoinTable]
      | succ n =>
        let row := fields[n+2]!
        have decodeEq := ordinalEncodedRow_eq width fields (n+2) (by omega)
          row.1 row.2.1 row.2.2 (by rfl)
        rw [decodeEq]
        have evaluate :
            packedJoinAtOrdinalWith width (n+2) (ordinalEncodedRowSize fields)
              (ordinalEncodedKeyAt width fields (n+2-1)) =
              packedJoinAtOrdinal width (n+2) (ordinalEncodedRows width fields) := by
          funext ordinal
          exact packedJoinAtOrdinalWith_encodedRows _ _ _ ordinal fields (by omega)
        rw [evaluate]
        apply ordinalRepresentatives_subset_packedRow _ n width
        · intro child hlo hhi key member
          have childBound : child ≤ limit := by omega
          rw [packedJoinTable_entry width (n+1) child hhi]
          exact ih child (by omega) hlo childBound member
        · simpa only [row, show n+2-1 = n+1 by omega] using valid (n+2) (by omega) bounded

theorem le_packedJoinCount_of_sound_ordinals
    (rows : Array (Array Nat)) (n width : Nat)
    (sound : ∀ b : Nat, 0 < b → b ≤ n+1 →
      (rows[b]!).toList ⊆ (packedJoinTable width (n+1))[b]!)
    (representatives : List Nat)
    (bounded : representatives ⊆ List.range (packedJoinSplitOffset (n+2) rows 1 (n+1)))
    (distinct : (representatives.map (packedJoinAtOrdinal width (n+2) rows)).Nodup) :
    representatives.length ≤ packedJoinCount (n+2) width := by
  rw [← List.length_map (packedJoinAtOrdinal width (n+2) rows), packedJoinCount]
  exact distinct.length_le_of_subset (ordinalRepresentatives_subset_packedRow rows n width
    sound representatives bounded)

theorem packedRow_subset_ordinalRepresentatives
    (rows : Array (Array Nat)) (n width : Nat)
    (included : ∀ b : Nat, 0 < b → b ≤ n+1 →
      (packedJoinTable width (n+1))[b]! ⊆ (rows[b]!).toList)
    (representatives : List Nat) (duplicates : List (Nat × Nat))
    (checked : checkDuplicateJoinOrdinals (packedJoinAtOrdinal width (n+2) rows) duplicates = true)
    (partition : List.range (packedJoinSplitOffset (n+2) rows 1 (n+1)) ⊆
      representatives ++ duplicates.map Prod.fst)
    (targets : duplicates.map Prod.snd ⊆ representatives) :
    (packedJoinTable width (n+2))[n+2]! ⊆
      representatives.map (packedJoinAtOrdinal width (n+2) rows) := by
  intro key member
  rw [packedJoinTable_last, mem_collectKeys] at member
  exact joinOrdinalRange_subset _ _ representatives duplicates checked partition targets
    (packedCandidates_subset_ordinals_of_childRows _ rows n width included member)

private theorem packedJoinCount_le_of_ordinal_partition
    (rows : Array (Array Nat)) (n width : Nat)
    (included : ∀ b : Nat, 0 < b → b ≤ n+1 →
      (packedJoinTable width (n+1))[b]! ⊆ (rows[b]!).toList)
    (representatives : List Nat) (duplicates : List (Nat × Nat))
    (checked : checkDuplicateJoinOrdinals (packedJoinAtOrdinal width (n+2) rows) duplicates = true)
    (partition : List.range (packedJoinSplitOffset (n+2) rows 1 (n+1)) ⊆
      representatives ++ duplicates.map Prod.fst)
    (targets : duplicates.map Prod.snd ⊆ representatives) :
    packedJoinCount (n+2) width ≤ representatives.length := by
  rw [← List.length_map (packedJoinAtOrdinal width (n+2) rows), packedJoinCount]
  apply (packedJoinTable_nodup width (n+2)).length_le_of_subset
  exact packedRow_subset_ordinalRepresentatives rows n width included
    representatives duplicates checked partition targets

theorem ordinalEncodedRows_cover (width limit : Nat) (fields : Array (Nat × Nat × Nat))
    (base : ordinalEncodedRowSize fields 1 = 1)
    (duplicates : Nat → List (Nat × Nat))
    (checked : ∀ blocks, 1 < blocks → blocks ≤ limit →
      checkDuplicateJoinOrdinals
        (packedJoinAtOrdinal width blocks (ordinalEncodedRows width fields)) (duplicates blocks) = true)
    (partition : ∀ blocks, 1 < blocks → blocks ≤ limit →
      List.range (packedJoinSplitOffset blocks (ordinalEncodedRows width fields) 1 (blocks-1)) ⊆
        decodeOrdinalFields (fields[blocks]!).2.1 (fields[blocks]!).1 (fields[blocks]!).2.2 ++
          (duplicates blocks).map Prod.fst)
    (targets : ∀ blocks, 1 < blocks → blocks ≤ limit →
      (duplicates blocks).map Prod.snd ⊆
        decodeOrdinalFields (fields[blocks]!).2.1 (fields[blocks]!).1 (fields[blocks]!).2.2) :
    ∀ blocks, 0 < blocks → blocks ≤ limit →
      (packedJoinTable width blocks)[blocks]! ⊆ ((ordinalEncodedRows width fields)[blocks]!).toList := by
  intro blocks
  induction blocks using Nat.strong_induction_on with
  | h blocks ih =>
    intro positive bounded
    rw [ordinalEncodedRows_entry, List.toList_toArray]
    cases blocks with
    | zero => omega
    | succ blocks =>
      cases blocks with
      | zero =>
        simp [ordinalEncodedRow, ordinalEncodedKeyAt, base, packedJoinTable]
      | succ n =>
        let row := fields[n+2]!
        rw [ordinalEncodedRow_eq width fields (n+2) (by omega)
          row.1 row.2.1 row.2.2 (by rfl)]
        have evaluate :
            packedJoinAtOrdinalWith width (n+2) (ordinalEncodedRowSize fields)
              (ordinalEncodedKeyAt width fields (n+2-1)) =
              packedJoinAtOrdinal width (n+2) (ordinalEncodedRows width fields) := by
          funext ordinal
          exact packedJoinAtOrdinalWith_encodedRows _ _ _ ordinal fields (by omega)
        rw [evaluate]
        refine packedRow_subset_ordinalRepresentatives _ n width ?_ _ (duplicates (n+2)) ?_ ?_ ?_
        · intro child hlo hhi key member
          have childBound : child ≤ limit := by omega
          rw [packedJoinTable_entry width (n+1) child hhi] at member
          exact ih child (by omega) hlo childBound member
        · exact checked (n+2) (by omega) bounded
        · simpa only [row, show n+2-1 = n+1 by omega] using partition (n+2) (by omega) bounded
        · exact targets (n+2) (by omega) bounded

theorem packedJoinCount_le_of_duplicate_targets_of_covering_children
    (rows : Array (Array Nat)) (n width mask : Nat)
    (included : ∀ b : Nat, 0 < b → b ≤ n+1 →
      (packedJoinTable width (n+1))[b]! ⊆ (rows[b]!).toList)
    (duplicates : List (Nat × Nat))
    (checked : checkDuplicateJoinOrdinals (packedJoinAtOrdinal width (n+2) rows) duplicates = true)
    (sources : joinOrdinalMask (duplicates.map Prod.fst) = mask)
    (targets : ∀ target ∈ duplicates.map Prod.snd,
      target < packedJoinSplitOffset (n+2) rows 1 (n+1) ∧ mask.testBit target = false) :
    packedJoinCount (n+2) width ≤
      ((List.range (packedJoinSplitOffset (n+2) rows 1 (n+1))).filter
        (fun ordinal => !mask.testBit ordinal)).length := by
  let count := packedJoinSplitOffset (n+2) rows 1 (n+1)
  let reps := (List.range count).filter (fun ordinal => !mask.testBit ordinal)
  have cover : List.range count ⊆ reps ++ duplicates.map Prod.fst := by
    intro ordinal inRange
    rw [List.mem_append]
    cases h : mask.testBit ordinal with
    | false => exact Or.inl (List.mem_filter.mpr ⟨inRange, by simp [h]⟩)
    | true =>
      exact Or.inr ((testBit_joinOrdinalMask _ ordinal).mp (sources.symm ▸ h))
  have retained : duplicates.map Prod.snd ⊆ reps := by
    intro target member
    obtain ⟨bounded, available⟩ := targets target member
    exact List.mem_filter.mpr ⟨List.mem_range.mpr bounded, by simp [available]⟩
  exact packedJoinCount_le_of_ordinal_partition rows n width included
    reps duplicates checked cover retained

theorem refute_pending_statement_of_le (hle : packedJoinCount 9 7 ≤ packedJoinCount 9 6) :
    ¬ (type_of% @OMA.S_oeis_a394819.main) := by
  have h6 : packedJoinCount 9 6 = patternCount 9 6 :=
    packedJoinCount_eq_patternCount (by decide) (by decide) (by decide)
  have h7 : packedJoinCount 9 7 = patternCount 9 7 :=
    packedJoinCount_eq_patternCount (by decide) (by decide) (by decide)
  have counts : OMA.S_oeis_a394819.permutationCount 9 7 ≤
      OMA.S_oeis_a394819.permutationCount 9 6 := by
    rw [permutationCount_eq_patternCount (by decide) (by decide),
      permutationCount_eq_patternCount (by decide) (by decide), ← h6, ← h7]
    gcongr
  intro statement
  exact (not_lt_of_ge counts) (statement.1 9 6 (by decide) (by decide))

end A394819
end

section
namespace A394819

private def combinePackedFactors (width : Nat) (left right : Nat × Nat) : Nat × Nat :=
  (left.1 + right.1, packedConcatKey width left.1 right.1 left.2 right.2)

private theorem combinePackedFactors_assoc (width : Nat) (a b c : Nat × Nat) :
    combinePackedFactors width (combinePackedFactors width a b) c =
      combinePackedFactors width a (combinePackedFactors width b c) := by
  simp only [combinePackedFactors, Nat.add_assoc, packedConcatKey_assoc]

def packedFactorValue (keyAt : Nat → Nat → Nat) (factor : Nat × Nat) : Nat × Nat :=
  (factor.1, keyAt factor.1 factor.2)

def packedFactorProduct (width : Nat) (keyAt : Nat → Nat → Nat)
    (factors : List (Nat × Nat)) : Nat × Nat :=
  factors.foldr (fun factor tail => combinePackedFactors width (packedFactorValue keyAt factor) tail)
    (0, 0)

theorem packedFactorProduct_singleton (width : Nat) (keyAt : Nat → Nat → Nat)
    (factor : Nat × Nat) :
    packedFactorProduct width keyAt [factor] = packedFactorValue keyAt factor := by
  simp [packedFactorProduct, combinePackedFactors, packedFactorValue, packedConcatKey]
  exact Or.inr rfl

theorem packedFactorProduct_append (width : Nat) (keyAt : Nat → Nat → Nat)
    (left right : List (Nat × Nat)) :
    packedFactorProduct width keyAt (left ++ right) =
      (let a := packedFactorProduct width keyAt left
       let b := packedFactorProduct width keyAt right
       (a.1 + b.1, packedConcatKey width a.1 b.1 a.2 b.2)) := by
  change packedFactorProduct width keyAt (left ++ right) =
    combinePackedFactors width (packedFactorProduct width keyAt left) (packedFactorProduct width keyAt right)
  induction left with
  | nil =>
    simp [packedFactorProduct, combinePackedFactors, packedConcatKey]
  | cons first tail ih =>
    simp only [List.cons_append, packedFactorProduct, List.foldr_cons] at ih ⊢
    rw [ih, combinePackedFactors_assoc]

def ordinalConcatFactors (fields : Array (Nat × Nat × Nat)) : Nat → Nat → Nat → List (Nat × Nat)
  | 0, blocks, index => [(blocks, index)]
  | fuel + 1, blocks, index =>
    let (count, bits, payload) := fields[blocks]!
    if blocks ≤ 1 || index ≥ count then [(blocks, index)]
    else
      let ordinal := (payload >>> (bits * index)) % (2^bits)
      match packedJoinAddress blocks (ordinalEncodedRowSize fields) ordinal with
      | none => [(blocks, index)]
      | some address =>
        if address.operation = 0 then
          ordinalConcatFactors fields fuel address.leftSize address.leftIndex ++
            ordinalConcatFactors fields fuel address.rightSize address.rightIndex
        else [(blocks, index)]

def ordinalFactorKey (width : Nat) (fields : Array (Nat × Nat × Nat))
    (blocks index : Nat) : Nat :=
  ordinalEncodedKeyAt width fields blocks blocks index

theorem ordinalConcatFactors_product (width : Nat) (fields : Array (Nat × Nat × Nat))
    (fuel blocks index : Nat) :
    packedFactorProduct width (ordinalFactorKey width fields)
      (ordinalConcatFactors fields fuel blocks index) =
    (blocks, ordinalFactorKey width fields blocks index) := by
  induction fuel generalizing blocks index with
  | zero => simp [ordinalConcatFactors, packedFactorProduct_singleton, packedFactorValue]
  | succ fuel ih =>
    rw [ordinalConcatFactors]
    generalize field : fields[blocks]! = row
    rcases row with ⟨count, bits, payload⟩
    dsimp only
    split
    · simp [packedFactorProduct_singleton, packedFactorValue]
    rename_i active
    split
    · simp [packedFactorProduct_singleton, packedFactorValue]
    rename_i address found
    split
    · rename_i concat
      obtain ⟨leftPos, rightPos, sizeEq⟩ := packedJoinAddress_sizes _ _ _ _ found
      rw [packedFactorProduct_append, ih, ih]
      simp only
      have keyEq : ordinalFactorKey width fields blocks index =
          packedConcatKey width address.leftSize address.rightSize
            (ordinalFactorKey width fields address.leftSize address.leftIndex)
            (ordinalFactorKey width fields address.rightSize address.rightIndex) := by
        cases blocks with
        | zero => omega
        | succ blocks =>
          simp only [ordinalFactorKey, ordinalEncodedKeyAt, field, active]
          rw [packedJoinAtOrdinalWith_eq_address, found]
          simp only [Option.map_some, Option.getD_some]
          rw [address.eval_concat _ _ concat]
          rw [ordinalEncodedKeyAt_fuel_irrelevant width fields address.leftSize blocks
            address.leftSize (by omega) (by omega) address.leftIndex,
            ordinalEncodedKeyAt_fuel_irrelevant width fields address.rightSize blocks
              address.rightSize (by omega) (by omega) address.rightIndex]
          rfl
      rw [sizeEq, keyEq]
    · simp [packedFactorProduct_singleton, packedFactorValue]

def ordinalJoinConcatFactors (fields : Array (Nat × Nat × Nat)) (blocks ordinal : Nat) :
    Option (List (Nat × Nat)) :=
  match packedJoinAddress blocks (ordinalEncodedRowSize fields) ordinal with
  | none => none
  | some address =>
    if address.operation = 0 then
      some (ordinalConcatFactors fields blocks address.leftSize address.leftIndex ++
        ordinalConcatFactors fields blocks address.rightSize address.rightIndex)
    else none

theorem ordinalJoinConcatFactors_eval (width : Nat) (fields : Array (Nat × Nat × Nat))
    (blocks ordinal : Nat) (factors : List (Nat × Nat))
    (found : ordinalJoinConcatFactors fields blocks ordinal = some factors) :
    packedJoinAtOrdinalWith width blocks (ordinalEncodedRowSize fields)
      (ordinalEncodedKeyAt width fields (blocks-1)) ordinal =
      (packedFactorProduct width (ordinalFactorKey width fields) factors).2 := by
  simp only [ordinalJoinConcatFactors] at found
  split at found
  · contradiction
  rename_i address decoded
  split at found
  · rename_i concat
    injection found with equal
    subst factors
    obtain ⟨leftPos, rightPos, sizeEq⟩ := packedJoinAddress_sizes _ _ _ _ decoded
    rw [packedJoinAtOrdinalWith_eq_address, decoded, packedFactorProduct_append,
      ordinalConcatFactors_product, ordinalConcatFactors_product]
    simp only [Option.map_some, Option.getD_some]
    rw [address.eval_concat _ _ concat]
    simp only [ordinalFactorKey]
    rw [ordinalEncodedKeyAt_fuel_irrelevant width fields address.leftSize (blocks-1)
      address.leftSize (by omega) (by omega) address.leftIndex,
      ordinalEncodedKeyAt_fuel_irrelevant width fields address.rightSize (blocks-1)
      address.rightSize (by omega) (by omega) address.rightIndex]
  · contradiction

def checkOrdinalConcatPair (fields : Array (Nat × Nat × Nat)) (blocks : Nat)
    (pair : Nat × Nat) : Bool :=
  match ordinalJoinConcatFactors fields blocks pair.1,
      ordinalJoinConcatFactors fields blocks pair.2 with
  | some source, some target => source == target
  | _, _ => false

theorem checkOrdinalConcatPair_sound (width : Nat) (fields : Array (Nat × Nat × Nat))
    (blocks : Nat) (pair : Nat × Nat) (checked : checkOrdinalConcatPair fields blocks pair = true) :
    packedJoinAtOrdinalWith width blocks (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt width fields (blocks-1)) pair.1 =
      packedJoinAtOrdinalWith width blocks (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt width fields (blocks-1)) pair.2 := by
  simp only [checkOrdinalConcatPair] at checked
  split at checked
  · rename_i source target sourceFound targetFound
    rw [ordinalJoinConcatFactors_eval width fields blocks pair.1 source sourceFound,
      ordinalJoinConcatFactors_eval width fields blocks pair.2 target targetFound,
      beq_iff_eq.mp checked]
  · contradiction

def checkOrdinalJoinDuplicatesWith (fields : Array (Nat × Nat × Nat)) (blocks : Nat)
    (join : Nat → Nat) (pairs : List (Nat × Nat)) : Bool :=
  pairs.all fun pair => checkOrdinalConcatPair fields blocks pair ||
    (join pair.1 == join pair.2)

theorem checkOrdinalJoinDuplicatesWith_sound (width blocks : Nat)
    (fields : Array (Nat × Nat × Nat)) (join : Nat → Nat)
    (agree : ∀ ordinal, join ordinal = packedJoinAtOrdinalWith width blocks (ordinalEncodedRowSize fields)
      (ordinalEncodedKeyAt width fields (blocks-1)) ordinal)
    (pairs : List (Nat × Nat)) (checked : checkOrdinalJoinDuplicatesWith fields blocks join pairs = true) :
    checkDuplicateJoinOrdinals join pairs = true := by
  apply List.all_eq_true.mpr
  intro pair member
  have valid := List.all_eq_true.mp checked pair member
  simp only [Bool.or_eq_true] at valid
  rcases valid with structural | evaluated
  · apply beq_iff_eq.mpr
    rw [agree, agree]
    exact checkOrdinalConcatPair_sound width fields blocks pair structural
  · exact evaluated

end A394819
end

section
namespace A394819

open scoped BigOperators

private theorem sumDegrees {γ : Type*} (s : Finset γ) (degree : γ → ℕ)
    (h : ∀ x ∈ s, degree x = 1 ∨ degree x = 2) :
    (∑ x ∈ s, degree x) = s.card + (s.filter fun x => degree x = 2).card := by
  calc
    (∑ x ∈ s, degree x) = ∑ x ∈ s, ((1 : ℕ) + if degree x = 2 then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro x hx
      rcases h x hx with h₁ | h₂
      · simp [h₁]
      · simp [h₂]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_boole]
      simp

end A394819
end

section
namespace A394819

abbrev WordPair := List ℕ × List ℕ

def joinPatternPairs (i j : ℕ) (left right : WordPair) : List WordPair :=
  (joinPatterns i j left.1 right.1).zip (joinPatterns i j left.2 right.2)

inductive PairedPatterns (width width' : ℕ) : ℕ → WordPair → Prop
  | block : PairedPatterns width width' 1 (List.replicate width 0, List.replicate width' 0)
  | join {i j : ℕ} {left right result : WordPair} :
      PairedPatterns width width' i left →
      PairedPatterns width width' j right →
      result ∈ joinPatternPairs i j left right →
      PairedPatterns width width' (i+j) result

end A394819
end

section
namespace A394819

open OMA.S_oeis_a394819

private theorem map_decoded_canonical {word other : List ℕ}
    (he : canonical word = canonical other) :
    word.map (fun a => other.eraseDups[word.eraseDups.idxOf a]!) = other := by
  change word.map ((fun i => other.eraseDups[i]!) ∘ word.eraseDups.idxOf) = other
  rw [← List.map_map]
  change (canonical word).map _ = other
  rw [he, canonical_decode]

def rootMask (leftCount rightCount width : ℕ) (shuffle : Bool) : List ℕ :=
  let left := List.replicate (leftCount * width) 0
  let right := List.replicate (rightCount * width) 1
  if shuffle then faro left right else left ++ right

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rootMask_endpoints_check :
    ∀ (widthIndex : Fin 2) (n i : Fin 10) (shuffle : Bool),
      1 < n.val → 0 < i.val → i.val < n.val →
      (shuffle = true → i.val ∣ n.val-i.val ∨ n.val-i.val ∣ i.val) →
      (rootMask i.val (n.val-i.val) (widthIndex.val+6) shuffle)[0]? ≠
        (rootMask i.val (n.val-i.val) (widthIndex.val+6) shuffle)[n.val*(widthIndex.val+6)-1]? := by
  decide +kernel

end A394819
end

section
namespace A394819

open scoped BigOperators
open OMA.S_oeis_a394819

def singletonShuffleMask (n width : ℕ) (shortFirst : Bool) : List ℕ :=
  if shortFirst then rootMask 1 (n-1) width true else rootMask (n-1) 1 width true

private def cutOverlap (n width cut : ℕ) (shortFirst : Bool) : ℕ :=
  (List.zipWith (fun x y => x == 0 && y == 0)
    (singletonShuffleMask n width shortFirst) (rootMask cut (n-cut) width false)).count true

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem singletonCut_mask_check :
    ∀ (widthIndex : Fin 2) (n cut : Fin 10) (shortFirst : Bool),
      2 ≤ n.val → 0 < cut.val → cut.val < n.val →
      cutOverlap n.val (widthIndex.val+6) cut.val shortFirst % (widthIndex.val+6) = 0 →
      widthIndex.val+6 < n.val ∧ cut.val = (if shortFirst then n.val-1 else 1) := by
  decide +kernel

private def balancedCutOverlap (n width split cut : ℕ) : ℕ :=
  (List.zipWith (fun x y => x == 0 && y == 0)
    (rootMask split (n-split) width true) (rootMask cut (n-cut) width false)).count true

private def balancedRatio (n split : ℕ) : ℕ :=
  max split (n-split) / min split (n-split)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem balancedCut_mask_check :
    ∀ (widthIndex : Fin 2) (n split cut : Fin 10),
      2 ≤ split.val → 2 ≤ n.val-split.val →
      (split.val ∣ n.val-split.val ∨ n.val-split.val ∣ split.val) →
      0 < cut.val → cut.val < n.val →
      balancedCutOverlap n.val (widthIndex.val+6) split.val cut.val % (widthIndex.val+6) = 0 →
      cut.val % (balancedRatio n.val split.val+1) = 0 := by
  decide +kernel

end A394819
end

section
namespace A394819

open OMA.S_oeis_a394819

def singletonLargeSlice (n width : ℕ) (shortFirst : Bool) (word : List ℕ) : List ℕ :=
  if shortFirst then word.take ((n-1)*width) else word.drop width

private def singletonSliceOverlap (n width i : ℕ) (shortFirst shuffle : Bool) : ℕ :=
  let marker := if shortFirst then 0 else 1
  let mask := singletonLargeSlice n width shortFirst (singletonShuffleMask n width shortFirst)
  (List.zipWith (fun x y => x == marker && y == 0)
    mask (rootMask i (n-1-i) width shuffle)).count true

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem singletonSlice_root_check :
    ∀ (widthIndex : Fin 2) (n i : Fin 10) (shortFirst shuffle : Bool),
      widthIndex.val+8 ≤ n.val → 0 < i.val → i.val < n.val-1 →
      (shuffle = true → i.val ∣ n.val-1-i.val ∨ n.val-1-i.val ∣ i.val) →
      singletonSliceOverlap n.val (widthIndex.val+6) i.val shortFirst shuffle %
        (widthIndex.val+6) = 0 →
      shuffle = true ∧ i.val = (if shortFirst then n.val-2 else 1) := by
  decide +kernel

def selectByMask (word mask : List ℕ) (marker : ℕ) : List ℕ :=
  (List.zipWith (fun a tag => if tag = marker then some a else none) word mask).filterMap id

def singletonInnerLong (n width : ℕ) (shortFirst : Bool) (raw : List ℕ) : List ℕ :=
  selectByMask (singletonLargeSlice n width shortFirst raw)
    (singletonShuffleMask (n-1) width (!shortFirst)) (if shortFirst then 0 else 1)

private def nineBlockChildMask (shortFirst : Bool) : List ℕ :=
  singletonInnerLong 9 6 shortFirst (singletonShuffleMask 9 6 shortFirst)

private def nineBlockChildOverlap (i : ℕ) (shortFirst shuffle : Bool) : ℕ :=
  (List.zipWith (fun x y => x == (if shortFirst then 0 else 1) && y == 0)
    (nineBlockChildMask shortFirst) (rootMask i (7-i) 6 shuffle)).count true

set_option maxHeartbeats 0 in
private theorem nineBlockChild_root_check :
    ∀ (i : Fin 7) (shortFirst shuffle : Bool), 0 < i.val →
      (shuffle = true → i.val ∣ 7-i.val ∨ 7-i.val ∣ i.val) →
      nineBlockChildOverlap i.val shortFirst shuffle % 6 = 0 →
      shuffle = true ∧ i.val = (if shortFirst then 6 else 1) := by
  decide +kernel

end A394819
end

section
namespace A394819

open OMA.S_oeis_a394819

theorem selectByMask_mem {word mask : List ℕ} {marker a : ℕ}
    (h : a ∈ selectByMask word mask marker) : a ∈ word := by
  induction word generalizing mask with
  | nil =>
    simp [selectByMask] at h
  | cons head tail ih =>
    cases mask with
    | nil => simp [selectByMask] at h
    | cons tag rest =>
      by_cases he : tag = marker
      · have hm : a = head ∨ a ∈ selectByMask tail rest marker := by
          simpa [selectByMask, he] using h
        rcases hm with rfl | ht
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih ht)
      · have ht : a ∈ selectByMask tail rest marker := by
          simpa [selectByMask, he] using h
        exact List.mem_cons_of_mem _ (ih ht)

def canonicalRootOutput (i : ℕ) (shuffle : Bool) (left right : List ℕ) : List ℕ :=
  let shifted := right.map (· + i)
  if shuffle then canonicalSequential (faroSequential left shifted) else left ++ shifted

end A394819
end

section
namespace A394819

open OMA.S_oeis_a394819

private theorem lex_append_of_eq_length {left nextLeft : List ℕ}
    (ordered : List.Lex (· < ·) left nextLeft) (sameLength : left.length = nextLeft.length)
    (right nextRight : List ℕ) :
    List.Lex (· < ·) (left ++ right) (nextLeft ++ nextRight) := by
  induction ordered with
  | nil => simp at sameLength
  | rel step => exact .rel step
  | cons _ ih => exact .cons (ih (Nat.succ.inj sameLength))

private theorem lex_map_add {right nextRight : List ℕ}
    (ordered : List.Lex (· < ·) right nextRight) (offset : ℕ) :
    List.Lex (· < ·) (right.map (· + offset)) (nextRight.map (· + offset)) := by
  induction ordered with
  | nil => exact .nil
  | rel step => exact .rel (Nat.add_lt_add_right step offset)
  | cons _ ih => exact .cons ih

theorem canonicalRootOutput_concat_lex {i : ℕ} {left nextLeft right nextRight : List ℕ}
    (sameLength : left.length = nextLeft.length)
    (ordered : List.Lex (· < ·) left nextLeft ∨
      left = nextLeft ∧ List.Lex (· < ·) right nextRight) :
    List.Lex (· < ·) (canonicalRootOutput i false left right)
      (canonicalRootOutput i false nextLeft nextRight) := by
  rcases ordered with hl | ⟨rfl, hr⟩
  · exact lex_append_of_eq_length hl sameLength _ _
  · exact List.Lex.append_left _ (lex_map_add hr i) _

private theorem reversePackedWord (word : List ℕ) (digits : ∀ x ∈ word, x < 16)
    (acc : ℕ) :
    packedLexKey.reverse word.length (packWord word) acc =
      acc * 16^word.length + packWord word.reverse := by
  induction word generalizing acc with
  | nil => simp [packedLexKey.reverse, packWord]
  | cons a tail ih =>
    have ha := digits a (by simp)
    have ht : ∀ x ∈ tail, x < 16 := fun x hx => digits x (by simp [hx])
    have shift : (packWord (a :: tail) >>> 4) = packWord tail := by
      rw [Nat.shiftRight_eq_div_pow]
      change (a + 16 * packWord tail) / 16 = packWord tail
      omega
    have low : packWord (a :: tail) % 16 = a := by
      change (a + 16 * packWord tail) % 16 = a
      omega
    rw [List.length_cons, packedLexKey.reverse, shift, low, ih ht,
      List.reverse_cons, packWord_append, List.length_reverse, pow_succ]
    simp only [packWord, Nat.mul_zero, Nat.add_zero]
    ring

private theorem packReverse_lt_of_lex {left right : List ℕ}
    (ordered : List.Lex (· < ·) left right) (sameLength : left.length = right.length)
    (digits : ∀ x ∈ left, x < 16) :
    packWord left.reverse < packWord right.reverse := by
  induction ordered with
  | nil => simp at sameLength
  | @rel a left b right h =>
    have lengths : left.length = right.length := Nat.succ.inj sameLength
    have bound := packWord_bound (word := left.reverse)
      (fun x hx => digits x (List.mem_cons_of_mem _ (List.mem_reverse.mp hx)))
    rw [List.length_reverse] at bound
    have next : (a + 1) * 16^left.length ≤ b * 16^left.length :=
      Nat.mul_le_mul_right _ h
    simp only [List.reverse_cons, packWord_append, List.length_reverse,
      packWord, Nat.mul_zero, Nat.add_zero] at *
    rw [← lengths]
    rw [Nat.add_mul, Nat.one_mul] at next
    rw [Nat.mul_comm (16^left.length) a, Nat.mul_comm (16^left.length) b]
    omega
  | @cons a left right _ ih =>
    have lengths : left.length = right.length := Nat.succ.inj sameLength
    have smaller := ih lengths (fun x hx => digits x (by simp [hx]))
    simp only [List.reverse_cons, packWord_append, List.length_reverse,
      packWord, Nat.mul_zero, Nat.add_zero] at *
    rw [← lengths]
    exact Nat.add_lt_add_right smaller _

theorem packedLexKey_lt_of_lex {left right : List ℕ}
    (ordered : List.Lex (· < ·) left right) (sameLength : left.length = right.length)
    (leftDigits : ∀ x ∈ left, x < 16) (rightDigits : ∀ x ∈ right, x < 16) :
    packedLexKey left.length (packWord left) < packedLexKey right.length (packWord right) := by
  simpa only [packedLexKey, reversePackedWord _ leftDigits, reversePackedWord _ rightDigits,
    Nat.zero_mul, Nat.zero_add] using packReverse_lt_of_lex ordered sameLength leftDigits

theorem lex_of_packedLexKey_lt {left right : List ℕ}
    (sameLength : left.length = right.length)
    (leftDigits : ∀ x ∈ left, x < 16) (rightDigits : ∀ x ∈ right, x < 16)
    (ordered : packedLexKey left.length (packWord left) <
      packedLexKey right.length (packWord right)) :
    List.Lex (· < ·) left right := by
  by_contra notOrdered
  have notReverse : ¬ List.Lex (· < ·) right left := fun h =>
    (Nat.not_lt_of_ge ordered.le) (packedLexKey_lt_of_lex h sameLength.symm rightDigits leftDigits)
  obtain rfl := Std.Trichotomous.trichotomous left right notOrdered notReverse
  exact (Nat.lt_irrefl _) ordered

theorem idxOf_lt_of_filter_idxOf_lt (keep : ℕ → Bool) {a b : ℕ}
    (keepB : keep b = true) (seen : List ℕ)
    (ordered : (seen.filter keep).idxOf a < (seen.filter keep).idxOf b) :
    seen.idxOf a < seen.idxOf b := by
  induction seen with
  | nil => simp at ordered
  | cons head tail ih =>
    have different : a ≠ b := by
      intro same
      subst b
      exact (Nat.lt_irrefl _) ordered
    by_cases ha : head = a
    · subst head
      rw [List.idxOf_cons_self, List.idxOf_cons_ne _ different]
      exact Nat.zero_lt_succ _
    by_cases hb : head = b
    · subst head
      simp [keepB] at ordered
    rw [List.idxOf_cons_ne _ ha, List.idxOf_cons_ne _ hb]
    apply Nat.succ_lt_succ
    apply ih
    cases kept : keep head with
    | false => simpa [List.filter_cons, kept] using ordered
    | true =>
      simpa [List.filter_cons, kept, List.idxOf_cons_ne _ ha, List.idxOf_cons_ne _ hb] using ordered

theorem canonicalSequential_lex_at_filtered_difference (keep : ℕ → Bool)
    (pre suffix nextSuffix : List ℕ) {a b : ℕ} (keepB : keep b = true)
    (ordered : (pre.filter keep).eraseDups.idxOf a < (pre.filter keep).eraseDups.idxOf b) :
    List.Lex (· < ·) (canonicalSequential (pre ++ a :: suffix))
      (canonicalSequential (pre ++ b :: nextSuffix)) := by
  apply canonicalSequential_lex_at_difference
  apply idxOf_lt_of_filter_idxOf_lt keep keepB
  simpa only [eraseDups_filter_labels] using ordered

theorem interleaving_first_difference (keep : ℕ → Bool)
    {left right operandPre tail nextTail : List ℕ} {a b : ℕ}
    (tags : left.map keep = right.map keep)
    (fixed : left.filter (fun x => !keep x) = right.filter (fun x => !keep x))
    (projectLeft : left.filter keep = operandPre ++ a :: tail)
    (projectRight : right.filter keep = operandPre ++ b :: nextTail) :
    ∃ pre rest nextRest, left = pre ++ a :: rest ∧ right = pre ++ b :: nextRest ∧
      pre.filter keep = operandPre ∧ keep b = true := by
  induction left generalizing right operandPre with
  | nil =>
    have lengthEq := congrArg List.length projectLeft
    simp at lengthEq
  | cons x xs ih =>
    cases right with
    | nil => simp at tags
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at tags
      obtain ⟨sameTag, sameTags⟩ := tags
      cases hx : keep x with
      | false =>
        have hy : keep y = false := sameTag.symm.trans hx
        simp only [List.filter_cons, hx, hy, Bool.not_false, if_true, List.cons.injEq] at fixed
        obtain ⟨rfl, sameFixed⟩ := fixed
        simp only [List.filter_cons, hx, Bool.false_eq_true, if_false] at projectLeft projectRight
        obtain ⟨pre, rest, nextRest, hl, hr, hp, hb⟩ :=
          ih sameTags sameFixed projectLeft projectRight
        exact ⟨x :: pre, rest, nextRest, congrArg (x :: ·) hl, congrArg (x :: ·) hr,
          by simp [hx, hp], hb⟩
      | true =>
        have hy : keep y = true := sameTag.symm.trans hx
        simp only [List.filter_cons, hx, hy, Bool.not_true, Bool.false_eq_true, if_false] at fixed
        simp only [List.filter_cons, hx, hy, if_true] at projectLeft projectRight
        cases operandPre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at projectLeft projectRight
          obtain ⟨rfl, _⟩ := projectLeft
          obtain ⟨rfl, _⟩ := projectRight
          exact ⟨[], xs, ys, rfl, rfl, rfl, hy⟩
        | cons z zs =>
          simp only [List.cons_append, List.cons.injEq] at projectLeft projectRight
          obtain ⟨rfl, pl⟩ := projectLeft
          obtain ⟨rfl, pr⟩ := projectRight
          obtain ⟨pre, rest, nextRest, hl, hr, hp, hb⟩ := ih sameTags fixed pl pr
          exact ⟨y :: pre, rest, nextRest, congrArg (y :: ·) hl, congrArg (y :: ·) hr,
            by simp [hy, hp], hb⟩

theorem canonicalSequential_interleaving_lex (keep : ℕ → Bool)
    {left right operandPre tail nextTail : List ℕ} {a b : ℕ}
    (tags : left.map keep = right.map keep)
    (fixed : left.filter (fun x => !keep x) = right.filter (fun x => !keep x))
    (projectLeft : left.filter keep = operandPre ++ a :: tail)
    (projectRight : right.filter keep = operandPre ++ b :: nextTail)
    (ordered : operandPre.eraseDups.idxOf a < operandPre.eraseDups.idxOf b) :
    List.Lex (· < ·) (canonicalSequential left) (canonicalSequential right) := by
  obtain ⟨pre, rest, nextRest, rfl, rfl, projectedPre, keepB⟩ :=
    interleaving_first_difference keep tags fixed projectLeft projectRight
  apply canonicalSequential_lex_at_filtered_difference keep pre rest nextRest keepB
  simpa only [projectedPre] using ordered

theorem faro_map_tags_eq (keep : ℕ → Bool) (left right nextLeft nextRight : List ℕ)
    (leftTags : left.map keep = nextLeft.map keep)
    (rightTags : right.map keep = nextRight.map keep) :
    (faro left right).map keep = (faro nextLeft nextRight).map keep := by
  let encode (tag : Bool) : ℕ := if tag then 1 else 0
  have mapped (word : List ℕ) :
      ((word.map (encode ∘ keep)).map (· == 1)) = word.map keep := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro a _
    cases h : keep a <;> simp [encode, h]
  rw [← mapped (faro left right), ← mapped (faro nextLeft nextRight),
    map_faro (encode ∘ keep) left right, map_faro (encode ∘ keep) nextLeft nextRight]
  simp only [← List.map_map, leftTags, rightTags]

theorem faro_filter_operands (keep : ℕ → Bool) (left right : List ℕ)
    (leftPos : 0 < left.length) (rightPos : 0 < right.length)
    (divides : left.length ∣ right.length ∨ right.length ∣ left.length)
    (leftKeep : ∀ a ∈ left, keep a = true)
    (rightDrop : ∀ a ∈ right, keep a = false) :
    (faro left right).filter keep = left ∧
      (faro left right).filter (fun a => !keep a) = right := by
  constructor
  · rw [(faro_filter left right leftPos rightPos divides keep).1
      (List.filter_eq_nil_iff.mpr (fun a ha => by simp [rightDrop a ha]))]
    exact List.filter_eq_self.mpr leftKeep
  · let drop (a : ℕ) := !keep a
    have leftDrop : left.filter drop = [] := List.filter_eq_nil_iff.mpr
      (fun a ha => by simp [drop, leftKeep a ha])
    rw [(faro_filter left right leftPos rightPos divides drop).2 leftDrop]
    exact List.filter_eq_self.mpr (fun a ha => by simp [drop, rightDrop a ha])

private theorem lex_first_difference {left right : List ℕ}
    (ordered : List.Lex (· < ·) left right) (sameLength : left.length = right.length) :
    ∃ pre a b rest nextRest, left = pre ++ a :: rest ∧
      right = pre ++ b :: nextRest ∧ a < b := by
  induction ordered with
  | nil => simp at sameLength
  | @rel a left b right h => exact ⟨[], a, b, left, right, rfl, rfl, h⟩
  | @cons a left right _ ih =>
    obtain ⟨pre, x, y, rest, nextRest, hl, hr, h⟩ := ih (Nat.succ.inj sameLength)
    exact ⟨a :: pre, x, y, rest, nextRest, congrArg (a :: ·) hl, congrArg (a :: ·) hr, h⟩

theorem canonical_faro_left_lex (keep : ℕ → Bool) {left nextLeft right : List ℕ}
    (leftPos : 0 < left.length) (rightPos : 0 < right.length)
    (divides : left.length ∣ right.length ∨ right.length ∣ left.length)
    (sameLength : left.length = nextLeft.length)
    (leftKeep : ∀ a ∈ left, keep a = true)
    (nextLeftKeep : ∀ a ∈ nextLeft, keep a = true)
    (rightDrop : ∀ a ∈ right, keep a = false)
    (leftCanonical : canonical left = left) (nextCanonical : canonical nextLeft = nextLeft)
    (ordered : List.Lex (· < ·) left nextLeft) :
    List.Lex (· < ·) (canonical (faro left right)) (canonical (faro nextLeft right)) := by
  have leftTags : left.map keep = nextLeft.map keep := by
    rw [List.map_eq_replicate_iff.mpr leftKeep, List.map_eq_replicate_iff.mpr nextLeftKeep, sameLength]
  have tags := faro_map_tags_eq keep left right nextLeft right leftTags rfl
  obtain ⟨projectLeft, fixedLeft⟩ :=
    faro_filter_operands keep left right leftPos rightPos divides leftKeep rightDrop
  obtain ⟨projectNext, fixedNext⟩ :=
    faro_filter_operands keep nextLeft right (sameLength ▸ leftPos) rightPos
      (sameLength ▸ divides) nextLeftKeep rightDrop
  obtain ⟨pre, a, b, rest, nextRest, hl, hn, smaller⟩ := lex_first_difference ordered sameLength
  have ra := canonical_next_eq_prefix_idxOf pre rest a (hl ▸ leftCanonical)
  have rb := canonical_next_eq_prefix_idxOf pre nextRest b (hn ▸ nextCanonical)
  simp only [← canonicalSequential_eq]
  exact canonicalSequential_interleaving_lex keep tags (fixedLeft.trans fixedNext.symm)
    (projectLeft.trans hl) (projectNext.trans hn) (by simpa only [ra, rb] using smaller)

theorem canonical_faro_right_shift_lex {i : ℕ} {left right nextRight : List ℕ}
    (leftPos : 0 < left.length) (rightPos : 0 < right.length)
    (divides : left.length ∣ right.length ∨ right.length ∣ left.length)
    (sameLength : right.length = nextRight.length)
    (leftBound : ∀ a ∈ left, a < i)
    (rightCanonical : canonical right = right) (nextCanonical : canonical nextRight = nextRight)
    (ordered : List.Lex (· < ·) right nextRight) :
    List.Lex (· < ·) (canonical (faro left (right.map (· + i))))
      (canonical (faro left (nextRight.map (· + i)))) := by
  let shift (a : ℕ) := a + i
  let leftTag (a : ℕ) := decide (a < i)
  have leftKeep (a) (ha : a ∈ left) : leftTag a = true :=
    decide_eq_true (leftBound a ha)
  have shiftedDrop (word : List ℕ) (a) (ha : a ∈ word.map shift) : leftTag a = false := by
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    exact decide_eq_false (show ¬ b + i < i by omega)
  have shiftedLengths : (right.map shift).length = (nextRight.map shift).length := by
    simpa using sameLength
  have shiftedTags (word : List ℕ) :
      (word.map shift).map (fun a => !leftTag a) =
        List.replicate (word.map shift).length true := by
    exact List.map_eq_replicate_iff.mpr (fun a ha => by simp [shiftedDrop word a ha])
  have tags : (faro left (right.map shift)).map (fun a => !leftTag a) =
      (faro left (nextRight.map shift)).map (fun a => !leftTag a) := by
    apply faro_map_tags_eq _ _ _ _ _ rfl
    rw [shiftedTags right, shiftedTags nextRight, shiftedLengths]
  obtain ⟨fixed, project⟩ := faro_filter_operands leftTag left (right.map shift)
    leftPos (by simpa using rightPos) (by simpa using divides) leftKeep (shiftedDrop right)
  obtain ⟨fixedNext, projectNext⟩ := faro_filter_operands leftTag left (nextRight.map shift)
    leftPos (by simpa [← sameLength] using rightPos)
    (by simpa [← sameLength] using divides) leftKeep (shiftedDrop nextRight)
  obtain ⟨pre, a, b, rest, nextRest, hr, hn, smaller⟩ := lex_first_difference ordered sameLength
  have ra := canonical_next_eq_prefix_idxOf pre rest a (hr ▸ rightCanonical)
  have rb := canonical_next_eq_prefix_idxOf pre nextRest b (hn ▸ nextCanonical)
  have shiftInj : Function.Injective shift := fun _ _ h => Nat.add_right_cancel h
  simp only [← canonicalSequential_eq]
  apply canonicalSequential_interleaving_lex (fun x => !leftTag x) tags
    (by simpa using fixed.trans fixedNext.symm)
    (by simpa only [hr, List.map_append, List.map_cons] using project)
    (by simpa only [hn, List.map_append, List.map_cons] using projectNext)
  simpa only [eraseDups_idxOf_map shift shiftInj, ra, rb] using smaller

theorem canonicalRootOutput_lex_of_children {width i j : ℕ}
    (hw : 0 < width) (hi : 0 < i) (hj : 0 < j)
    (shuffle : Bool) (allowed : shuffle = true → i ∣ j ∨ j ∣ i)
    {left nextLeft right nextRight : List ℕ}
    (hl : left ∈ canonicalFullWords i width) (hnl : nextLeft ∈ canonicalFullWords i width)
    (hr : right ∈ canonicalFullWords j width) (hnr : nextRight ∈ canonicalFullWords j width)
    (ordered : (List.Lex (· < ·) left nextLeft ∧ (shuffle = false ∨ right = nextRight)) ∨
      (left = nextLeft ∧ List.Lex (· < ·) right nextRight)) :
    List.Lex (· < ·) (canonicalRootOutput i shuffle left right)
      (canonicalRootOutput i shuffle nextLeft nextRight) := by
  have leftLength := fullLabelWords_length hw hl.1
  have nextLeftLength := fullLabelWords_length hw hnl.1
  have rightLength := fullLabelWords_length hw hr.1
  have nextRightLength := fullLabelWords_length hw hnr.1
  cases shuffle
  · exact canonicalRootOutput_concat_lex (leftLength.trans nextLeftLength.symm)
      (ordered.imp And.left id)
  · have divides : left.length ∣ right.length ∨ right.length ∣ left.length := by
      rw [leftLength, rightLength, Nat.mul_dvd_mul_iff_right hw, Nat.mul_dvd_mul_iff_right hw]
      exact allowed rfl
    have leftPos := leftLength ▸ (Nat.mul_pos hi hw : 0 < i * width)
    have rightPos := rightLength ▸ (Nat.mul_pos hj hw : 0 < j * width)
    have leftBound : ∀ a ∈ left, a < i := fun a ha => generated_label_lt hw hl.1.1 ha
    simp only [canonicalRootOutput, if_true, canonicalSequential_eq, faroSequential_eq]
    rcases ordered with ⟨lex, h | rfl⟩ | ⟨rfl, lex⟩
    · contradiction
    · let keep (a : ℕ) := decide (a < i)
      have shiftedDrop (a) (ha : a ∈ right.map (· + i)) : keep a = false := by
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
        exact decide_eq_false (show ¬ b + i < i by omega)
      exact canonical_faro_left_lex keep leftPos (by simpa using rightPos)
        (by simpa using divides) (leftLength.trans nextLeftLength.symm)
        (fun a ha => decide_eq_true (leftBound a ha))
        (fun a ha => decide_eq_true (generated_label_lt hw hnl.1.1 ha))
        shiftedDrop hl.2 hnl.2 lex
    · exact canonical_faro_right_shift_lex leftPos rightPos divides
        (rightLength.trans nextRightLength.symm) leftBound hr.2 hnr.2 lex

theorem packedJoin_root_entry_eq {width i j : ℕ}
    (hw : 0 < width) (hi : 0 < i) (hj : 0 < j) (blocksBound : i + j ≤ 16)
    (shuffle : Bool) (allowed : shuffle = true → i ∣ j ∨ j ∣ i)
    {left right : List ℕ}
    (hl : left ∈ canonicalFullWords i width) (hr : right ∈ canonicalFullWords j width) :
    (packedJoin width i j (packWord left) (packWord right))[if shuffle then 1 else 0]! =
      packWord (canonicalRootOutput i shuffle left right) := by
  have leftDigits (a) (ha : a ∈ left) : a < 16 := by
    have h := generated_label_lt hw hl.1.1 ha
    omega
  have shiftedDigits (a) (ha : a ∈ right) : a + i < 16 := by
    have h := generated_label_lt hw hr.1.1 ha
    omega
  rw [packedJoin_eq width i j hw hi hj left right (fullLabelWords_length hw hl.1)
    (fullLabelWords_length hw hr.1) leftDigits shiftedDigits]
  cases shuffle
  · by_cases hd : i ∣ j ∨ j ∣ i <;> simp [joinPatterns, canonicalRootOutput, hd]
  · simp [joinPatterns, canonicalRootOutput, allowed rfl, canonicalSequential_eq, faroSequential_eq]

private theorem canonicalRootOutput_mem {width i j : ℕ} (hw : 0 < width)
    (shuffle : Bool) (allowed : shuffle = true → i ∣ j ∨ j ∣ i)
    {left right : List ℕ} (hl : left ∈ canonicalFullWords i width)
    (hr : right ∈ canonicalFullWords j width) :
    canonicalRootOutput i shuffle left right ∈ canonicalFullWords (i + j) width := by
  apply joinPatterns_canonicalFullWords hw hl hr
  cases shuffle
  · by_cases hd : i ∣ j ∨ j ∣ i <;> simp [canonicalRootOutput, joinPatterns, hd]
  · simp [canonicalRootOutput, joinPatterns, allowed rfl, canonicalSequential_eq, faroSequential_eq]

theorem packedJoin_root_lt_of_children {width i j : ℕ}
    (hw : 0 < width) (hi : 0 < i) (hj : 0 < j) (blocksBound : i + j ≤ 16)
    (shuffle : Bool) (allowed : shuffle = true → i ∣ j ∨ j ∣ i)
    {left nextLeft right nextRight : List ℕ}
    (hl : left ∈ canonicalFullWords i width) (hnl : nextLeft ∈ canonicalFullWords i width)
    (hr : right ∈ canonicalFullWords j width) (hnr : nextRight ∈ canonicalFullWords j width)
    (ordered : (List.Lex (· < ·) left nextLeft ∧ (shuffle = false ∨ right = nextRight)) ∨
      (left = nextLeft ∧ List.Lex (· < ·) right nextRight)) :
    packedLexKey ((i + j) * width)
        (packedJoin width i j (packWord left) (packWord right))[if shuffle then 1 else 0]! <
      packedLexKey ((i + j) * width)
        (packedJoin width i j (packWord nextLeft) (packWord nextRight))[if shuffle then 1 else 0]! := by
  rw [packedJoin_root_entry_eq hw hi hj blocksBound shuffle allowed hl hr,
    packedJoin_root_entry_eq hw hi hj blocksBound shuffle allowed hnl hnr]
  have before := canonicalRootOutput_mem hw shuffle allowed hl hr
  have after := canonicalRootOutput_mem hw shuffle allowed hnl hnr
  have beforeLength := fullLabelWords_length hw before.1
  have afterLength := fullLabelWords_length hw after.1
  have beforeDigits (x) (hx : x ∈ canonicalRootOutput i shuffle left right) : x < 16 :=
    (generated_label_lt hw before.1.1 hx).trans_le blocksBound
  have afterDigits (x) (hx : x ∈ canonicalRootOutput i shuffle nextLeft nextRight) : x < 16 :=
    (generated_label_lt hw after.1.1 hx).trans_le blocksBound
  have lex := canonicalRootOutput_lex_of_children hw hi hj shuffle allowed hl hnl hr hnr ordered
  simpa only [beforeLength, afterLength] using
    packedLexKey_lt_of_lex lex (beforeLength.trans afterLength.symm) beforeDigits afterDigits

def PackedJoinAddress.orderShortcut (rowSize : ℕ → ℕ)
    (first next : PackedJoinAddress) : Bool :=
  decide (first.leftSize = next.leftSize ∧ first.rightSize = next.rightSize ∧
    first.operation = next.operation ∧
    (first.operation = 0 ∨ first.operation = 1 ∧
      (first.leftSize ∣ first.rightSize ∨ first.rightSize ∣ first.leftSize)) ∧
    first.leftIndex < rowSize first.leftSize ∧ first.rightIndex < rowSize first.rightSize ∧
    next.leftIndex < rowSize next.leftSize ∧ next.rightIndex < rowSize next.rightSize ∧
    ((first.leftIndex < next.leftIndex ∧
        (first.operation = 0 ∨ first.rightIndex = next.rightIndex)) ∨
      (first.leftIndex = next.leftIndex ∧ first.rightIndex < next.rightIndex)))

theorem packedJoinAtOrdinal_orderShortcut_sound {width blocks : ℕ}
    (hw : 0 < width) (blocksBound : blocks ≤ 16) (rowSize : ℕ → ℕ)
    (keyAt : ℕ → ℕ → ℕ) (wordAt : ℕ → ℕ → List ℕ)
    (childValid : ∀ size index, 0 < size → size < blocks → index < rowSize size →
      wordAt size index ∈ canonicalFullWords size width ∧
        keyAt size index = packWord (wordAt size index))
    (childOrder : ∀ size first next, 0 < size → size < blocks →
      first < next → next < rowSize size →
      List.Lex (· < ·) (wordAt size first) (wordAt size next))
    {a b : ℕ} {first next : PackedJoinAddress}
    (firstAddress : packedJoinAddress blocks rowSize a = some first)
    (nextAddress : packedJoinAddress blocks rowSize b = some next)
    (checked : first.orderShortcut rowSize next = true) :
    packedLexKey (blocks * width) (packedJoinAtOrdinalWith width blocks rowSize keyAt a) <
      packedLexKey (blocks * width) (packedJoinAtOrdinalWith width blocks rowSize keyAt b) := by
  obtain ⟨leftPos, rightPos, total⟩ := packedJoinAddress_sizes blocks rowSize a first firstAddress
  rw [packedJoinAtOrdinalWith_eq_address, packedJoinAtOrdinalWith_eq_address,
    firstAddress, nextAddress, Option.map_some, Option.map_some, Option.getD_some, Option.getD_some]
  cases first with
  | mk i j left right op =>
    cases next with
    | mk nextI nextJ nextLeft nextRight nextOp =>
      simp only [PackedJoinAddress.orderShortcut, decide_eq_true_eq] at checked
      obtain ⟨rfl, rfl, rfl, operation, li, ri, nli, nri, compared⟩ := checked
      change 0 < i at leftPos
      change 0 < j at rightPos
      change i + j = blocks at total
      have iSmall : i < blocks := by omega
      have jSmall : j < blocks := by omega
      have bound : i + j ≤ 16 := total ▸ blocksBound
      obtain ⟨hl, kl⟩ := childValid i left leftPos iSmall li
      obtain ⟨hr, kr⟩ := childValid j right rightPos jSmall ri
      obtain ⟨hnl, knl⟩ := childValid i nextLeft leftPos iSmall nli
      obtain ⟨hnr, knr⟩ := childValid j nextRight rightPos jSmall nri
      simp only [PackedJoinAddress.eval, kl, kr, knl, knr]
      rw [← total]
      rcases operation with rfl | ⟨rfl, divides⟩
      · apply packedJoin_root_lt_of_children hw leftPos rightPos bound false (by simp) hl hnl hr hnr
        rcases compared with ⟨h, _⟩ | ⟨rfl, h⟩
        · exact Or.inl ⟨childOrder i left nextLeft leftPos iSmall h nli, Or.inl rfl⟩
        · exact Or.inr ⟨rfl, childOrder j right nextRight rightPos jSmall h nri⟩
      · apply packedJoin_root_lt_of_children hw leftPos rightPos bound true (fun _ => divides) hl hnl hr hnr
        rcases compared with ⟨h, impossible | rfl⟩ | ⟨rfl, h⟩
        · contradiction
        · exact Or.inl ⟨childOrder i left nextLeft leftPos iSmall h nli, Or.inr rfl⟩
        · exact Or.inr ⟨rfl, childOrder j right nextRight rightPos jSmall h nri⟩

private def ordinalOrderShortcut (blocks : ℕ) (rowSize : ℕ → ℕ) (a b : ℕ) : Bool :=
  match packedJoinAddress blocks rowSize a, packedJoinAddress blocks rowSize b with
  | some first, some next => first.orderShortcut rowSize next
  | _, _ => false

def checkOrdinalOrder (width blocks : ℕ) (rowSize : ℕ → ℕ)
    (keyAt : ℕ → ℕ → ℕ) (a b : ℕ) : Bool :=
  ordinalOrderShortcut blocks rowSize a b || decide (
    packedLexKey (blocks * width) (packedJoinAtOrdinalWith width blocks rowSize keyAt a) <
    packedLexKey (blocks * width) (packedJoinAtOrdinalWith width blocks rowSize keyAt b))

theorem checkOrdinalOrder_sound {width blocks : ℕ} (hw : 0 < width) (blocksBound : blocks ≤ 16)
    (rowSize : ℕ → ℕ) (keyAt : ℕ → ℕ → ℕ) (wordAt : ℕ → ℕ → List ℕ)
    (childValid : ∀ size index, 0 < size → size < blocks → index < rowSize size →
      wordAt size index ∈ canonicalFullWords size width ∧
        keyAt size index = packWord (wordAt size index))
    (childOrder : ∀ size first next, 0 < size → size < blocks →
      first < next → next < rowSize size →
      List.Lex (· < ·) (wordAt size first) (wordAt size next))
    {a b : ℕ} (checked : checkOrdinalOrder width blocks rowSize keyAt a b = true) :
    packedLexKey (blocks * width) (packedJoinAtOrdinalWith width blocks rowSize keyAt a) <
      packedLexKey (blocks * width) (packedJoinAtOrdinalWith width blocks rowSize keyAt b) := by
  simp only [checkOrdinalOrder, Bool.or_eq_true] at checked
  rcases checked with shortcut | direct
  · unfold ordinalOrderShortcut at shortcut
    split at shortcut
    · exact packedJoinAtOrdinal_orderShortcut_sound hw blocksBound rowSize keyAt wordAt
        childValid childOrder (by assumption) (by assumption) shortcut
    · contradiction
  · exact of_decide_eq_true direct

theorem checkOrdinalOrder_chain_sound {width blocks : ℕ}
    {rowSize : ℕ → ℕ} {keyAt : ℕ → ℕ → ℕ} {ordinals : List ℕ}
    (sound : ∀ a b, checkOrdinalOrder width blocks rowSize keyAt a b = true →
      packedLexKey (blocks * width) (packedJoinAtOrdinalWith width blocks rowSize keyAt a) <
        packedLexKey (blocks * width) (packedJoinAtOrdinalWith width blocks rowSize keyAt b))
    (checked : ordinals.IsChain (fun a b => checkOrdinalOrder width blocks rowSize keyAt a b = true)) :
    (ordinals.map (fun a =>
      packedLexKey (blocks * width) (packedJoinAtOrdinalWith width blocks rowSize keyAt a))).IsChain
      (· < ·) :=
  List.isChain_map_of_isChain _ sound checked

theorem unpack_packedJoinTable_key {width blocks key : ℕ} (hw : 0 < width)
    (hn : 0 < blocks) (bound : blocks ≤ 16)
    (member : key ∈ (packedJoinTable width blocks)[blocks]!) :
    unpackWord (blocks * width) key ∈ canonicalFullWords blocks width ∧
      key = packWord (unpackWord (blocks * width) key) := by
  obtain ⟨word, valid, rfl⟩ := (mem_packedJoinTable hw blocks hn bound key).mp member
  rw [← fullLabelWords_length hw valid.1,
    unpack_pack (fun a ha => (generated_label_lt hw valid.1.1 ha).trans_le bound)]
  exact ⟨valid, rfl⟩

theorem checkOrdinalOrder_sound_of_packed_rows {width blocks : ℕ}
    (hw : 0 < width) (blocksBound : blocks ≤ 16)
    (rowSize : ℕ → ℕ) (keyAt : ℕ → ℕ → ℕ)
    (childMember : ∀ size index, 0 < size → size < blocks → index < rowSize size →
      keyAt size index ∈ (packedJoinTable width size)[size]!)
    (childOrder : ∀ size first next, 0 < size → size < blocks →
      first < next → next < rowSize size →
      packedLexKey (size * width) (keyAt size first) <
        packedLexKey (size * width) (keyAt size next))
    {a b : ℕ} (checked : checkOrdinalOrder width blocks rowSize keyAt a b = true) :
    packedLexKey (blocks * width) (packedJoinAtOrdinalWith width blocks rowSize keyAt a) <
      packedLexKey (blocks * width) (packedJoinAtOrdinalWith width blocks rowSize keyAt b) := by
  let wordAt (size index : ℕ) := unpackWord (size * width) (keyAt size index)
  have valid (size index : ℕ) (positive : 0 < size) (smaller : size < blocks)
      (inside : index < rowSize size) :
      wordAt size index ∈ canonicalFullWords size width ∧
        keyAt size index = packWord (wordAt size index) :=
    unpack_packedJoinTable_key hw positive (by omega) (childMember size index positive smaller inside)
  apply checkOrdinalOrder_sound hw blocksBound rowSize keyAt wordAt valid _ checked
  intro size first next positive smaller ordered inside
  obtain ⟨firstValid, firstEq⟩ := valid size first positive smaller (ordered.trans inside)
  obtain ⟨nextValid, nextEq⟩ := valid size next positive smaller inside
  have firstLength := fullLabelWords_length hw firstValid.1
  have nextLength := fullLabelWords_length hw nextValid.1
  apply lex_of_packedLexKey_lt (firstLength.trans nextLength.symm)
  · exact fun x hx => (generated_label_lt hw firstValid.1.1 hx).trans_le (by omega)
  · exact fun x hx => (generated_label_lt hw nextValid.1.1 hx).trans_le (by omega)
  · rw [firstLength, nextLength, ← firstEq, ← nextEq]
    exact childOrder size first next positive smaller ordered inside

theorem checkOrdinalOrder_sound_of_encoded_rows {width blocks : ℕ}
    (hw : 0 < width) (blocksBound : blocks ≤ 16) (fields : Array (ℕ × ℕ × ℕ))
    (keyAt : ℕ → ℕ → ℕ)
    (matching : ∀ size index, 0 < size → size < blocks →
      keyAt size index = ordinalEncodedKeyAt width fields size size index)
    (sound : ∀ size, 0 < size → size < blocks →
      ((ordinalEncodedRows width fields)[size]!).toList ⊆ (packedJoinTable width size)[size]!)
    (orderedRows : ∀ size, 0 < size → size < blocks →
      ((ordinalEncodedRow width fields size).map (packedLexKey (size * width))).IsChain (· < ·))
    {a b : ℕ}
    (checked : checkOrdinalOrder width blocks (ordinalEncodedRowSize fields) keyAt a b = true) :
    packedLexKey (blocks * width)
        (packedJoinAtOrdinalWith width blocks (ordinalEncodedRowSize fields) keyAt a) <
      packedLexKey (blocks * width)
        (packedJoinAtOrdinalWith width blocks (ordinalEncodedRowSize fields) keyAt b) := by
  apply checkOrdinalOrder_sound_of_packed_rows hw blocksBound
    (ordinalEncodedRowSize fields) keyAt _ _ checked
  · intro size index pos smaller inside
    rw [matching size index pos smaller]
    apply sound size pos smaller
    rw [ordinalEncodedRows_entry, List.toList_toArray]
    exact List.mem_map_of_mem (List.mem_range.mpr inside)
  · intro size first next pos smaller ordered inside
    rw [matching size first pos smaller, matching size next pos smaller]
    have pairwise := List.isChain_iff_pairwise.mp (orderedRows size pos smaller)
    have firstBound : first < ((ordinalEncodedRow width fields size).map
        (packedLexKey (size * width))).length := by
      simpa [ordinalEncodedRow] using ordered.trans inside
    have nextBound : next < ((ordinalEncodedRow width fields size).map
        (packedLexKey (size * width))).length := by
      simpa [ordinalEncodedRow] using inside
    have order := List.pairwise_iff_getElem.mp pairwise first next firstBound nextBound ordered
    simpa only [ordinalEncodedRow, List.getElem_map, List.getElem_range] using order

theorem ordinalEncodedRows_ordered {width limit : ℕ}
    (hw : 0 < width) (limitBound : limit ≤ 16) (fields : Array (ℕ × ℕ × ℕ))
    (evalKey : ℕ → ℕ → ℕ → ℕ)
    (matching : ∀ blocks size index, 0 < size → size < blocks →
      evalKey blocks size index = ordinalEncodedKeyAt width fields size size index)
    (base : ordinalEncodedRowSize fields 1 = 1)
    (sound : ∀ size, 0 < size → size ≤ limit →
      ((ordinalEncodedRows width fields)[size]!).toList ⊆ (packedJoinTable width size)[size]!)
    (checks : ∀ blocks, 1 < blocks → blocks ≤ limit →
      (decodeOrdinalFields (fields[blocks]!).2.1 (fields[blocks]!).1 (fields[blocks]!).2.2).IsChain
        (fun a b => checkOrdinalOrder width blocks (ordinalEncodedRowSize fields)
          (evalKey blocks) a b = true)) :
    ∀ blocks, 0 < blocks → blocks ≤ limit →
      ((ordinalEncodedRow width fields blocks).map (packedLexKey (blocks * width))).IsChain (· < ·) := by
  intro blocks
  induction blocks using Nat.strong_induction_on with
  | h blocks ih =>
    intro positive bounded
    by_cases small : blocks = 1
    · subst blocks
      simp [ordinalEncodedRow, base]
    have nonbase : 1 < blocks := by omega
    have evaluateEq :
        packedJoinAtOrdinalWith width blocks (ordinalEncodedRowSize fields) (evalKey blocks) =
          packedJoinAtOrdinalWith width blocks (ordinalEncodedRowSize fields)
            (ordinalEncodedKeyAt width fields (blocks-1)) := by
      funext ordinal
      apply packedJoinAtOrdinalWith_key_congr
      intro size pos smaller index
      rw [matching blocks size index pos smaller]
      exact ordinalEncodedKeyAt_fuel_irrelevant width fields size size (blocks-1)
        (by omega) (by omega) index
    let row := fields[blocks]!
    rw [ordinalEncodedRow_eq width fields blocks nonbase row.1 row.2.1 row.2.2 rfl,
      ← evaluateEq, List.map_map]
    apply checkOrdinalOrder_chain_sound _ (checks blocks nonbase bounded)
    intro a b checked
    exact checkOrdinalOrder_sound_of_encoded_rows hw (bounded.trans limitBound) fields (evalKey blocks)
      (matching blocks) (fun size pos smaller => sound size pos (by omega))
      (fun size pos smaller => ih size smaller pos (by omega)) checked

def checkEncodedOrdinalOrderBatch (width blocks : ℕ) (fields : Array (ℕ × ℕ × ℕ))
    (keyAt : ℕ → ℕ → ℕ) (offset batchSize : ℕ) : Bool :=
  let row := fields[blocks]!
  let readField (index : ℕ) := (row.2.2 >>> (index * row.2.1)) % (2^row.2.1)
  (List.range (min batchSize (row.1 - 1 - offset))).all fun i =>
    checkOrdinalOrder width blocks (ordinalEncodedRowSize fields) keyAt
      (readField (offset + i)) (readField (offset + i + 1))

theorem encodedOrdinalOrder_of_batches (width blocks : ℕ) (fields : Array (ℕ × ℕ × ℕ))
    (keyAt : ℕ → ℕ → ℕ) (batchSize : ℕ) (positive : 0 < batchSize)
    (checks : ∀ batch, batch * batchSize + 1 < (fields[blocks]!).1 →
      checkEncodedOrdinalOrderBatch width blocks fields keyAt (batch * batchSize) batchSize = true) :
    (decodeOrdinalFields (fields[blocks]!).2.1 (fields[blocks]!).1 (fields[blocks]!).2.2).IsChain
      (fun a b => checkOrdinalOrder width blocks (ordinalEncodedRowSize fields) keyAt a b = true) := by
  let count := (fields[blocks]!).1
  let bits := (fields[blocks]!).2.1
  let payload := (fields[blocks]!).2.2
  let ordinals := decodeOrdinalFields bits count payload
  have lengthEq : ordinals.length = count := length_decodeOrdinalFields bits count payload
  have read (index : ℕ) (inside : index < ordinals.length) :
      ordinals[index] = (payload >>> (index * bits)) % (2^bits) := by
    have result := getElem!_map_decodeOrdinalFields id bits count payload index (lengthEq ▸ inside)
    rw [List.map_id] at result
    change ordinals[index]! = _ at result
    simpa only [id_eq, getElem!_pos ordinals index inside] using result
  apply List.isChain_iff_getElem.mpr
  intro index inside
  change index + 1 < ordinals.length at inside
  have split : index / batchSize * batchSize + index % batchSize = index := by
    rw [Nat.mul_comm (index / batchSize), Nat.div_add_mod]
  have lower : index / batchSize * batchSize + 1 < count := by omega
  have localIndex : index % batchSize <
      min batchSize (count - 1 - index / batchSize * batchSize) := by
    apply Nat.lt_min.mpr
    exact ⟨Nat.mod_lt _ positive, by omega⟩
  have checked := checks (index / batchSize) lower
  change (List.range (min batchSize (count - 1 - index / batchSize * batchSize))).all _ = true at checked
  have pair := List.all_eq_true.mp checked (index % batchSize) (List.mem_range.mpr localIndex)
  change checkOrdinalOrder width blocks (ordinalEncodedRowSize fields) keyAt
    ((payload >>> ((index / batchSize * batchSize + index % batchSize) * bits)) % (2^bits))
    ((payload >>> ((index / batchSize * batchSize + index % batchSize + 1) * bits)) % (2^bits)) = true at pair
  rw [split] at pair
  have prior : index < ordinals.length := by omega
  change checkOrdinalOrder width blocks (ordinalEncodedRowSize fields) keyAt
    (getElem ordinals index prior) (getElem ordinals (index + 1) inside) = true
  rwa [read index prior, read (index + 1) inside]

end A394819
end

section
open A394819 FaroNineRecursiveChildrenW6

namespace FaroWidthSixOrderedRows

def childKey (blocks : Nat) :=
  ordinalEncodedKeyAtCached 6 6 fields FaroWidthSixCache.key (blocks-1)

def matching (blocks size index : Nat) (_ : 0 < size) (smaller : size < blocks) :
    childKey blocks size index = ordinalEncodedKeyAt 6 fields size size index := by
  unfold childKey
  rw [ordinalEncodedKeyAtCached_eq 6 6 fields FaroWidthSixCache.key FaroWidthSixCache.checked
    (blocks-1) size index (by omega)]
  exact ordinalEncodedKeyAt_fuel_irrelevant 6 fields size (blocks-1) size (by omega) (by omega) index

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def batchChecked (blocks batch : Nat) (lo : 1 < blocks) (hi : blocks ≤ 8)
    (inside : batch * 96 + 1 < (fields[blocks]!).1) :
    checkEncodedOrdinalOrderBatch 6 blocks fields (childKey blocks) (batch * 96) 96 = true := by
  interval_cases blocks
  · change batch * 96 + 1 < 2 at inside
    have upper : batch < 1 := by omega
    interval_cases batch <;> decide +kernel
  · change batch * 96 + 1 < 6 at inside
    have upper : batch < 1 := by omega
    interval_cases batch <;> decide +kernel
  · change batch * 96 + 1 < 23 at inside
    have upper : batch < 1 := by omega
    interval_cases batch <;> decide +kernel
  · change batch * 96 + 1 < 86 at inside
    have upper : batch < 1 := by omega
    interval_cases batch <;> decide +kernel
  · change batch * 96 + 1 < 430 at inside
    have upper : batch < 5 := by omega
    interval_cases batch <;> decide +kernel
  · change batch * 96 + 1 < 1724 at inside
    have upper : batch < 18 := by omega
    interval_cases batch <;> decide +kernel
  · change batch * 96 + 1 < 8926 at inside
    have upper : batch < 93 := by omega
    interval_cases batch <;> decide +kernel

def checks (blocks : Nat) (lo : 1 < blocks) (hi : blocks ≤ 8) :
    (decodeOrdinalFields (fields[blocks]!).2.1 (fields[blocks]!).1 (fields[blocks]!).2.2).IsChain
      (fun a b => checkOrdinalOrder 6 blocks (ordinalEncodedRowSize fields)
        (childKey blocks) a b = true) := by
  apply encodedOrdinalOrder_of_batches 6 blocks fields (childKey blocks) 96 (by decide)
  intro batch inside
  exact batchChecked blocks batch lo hi inside

def ordered
    (sound : ∀ size, 0 < size → size ≤ 8 →
      ((ordinalEncodedRows 6 fields)[size]!).toList ⊆ (packedJoinTable 6 size)[size]!) :
    ∀ blocks, 0 < blocks → blocks ≤ 8 →
      ((ordinalEncodedRow 6 fields blocks).map (packedLexKey (blocks * 6))).IsChain (· < ·) :=
  ordinalEncodedRows_ordered (by decide) (by decide) fields childKey matching (by decide) sound checks

end FaroWidthSixOrderedRows
end

section
open A394819 FaroRootW6 FaroNineRecursiveChildrenW6
namespace FaroVerifyW6
def valid := fun (chunk : List Nat) => decide (chunk.IsChain (fun a b =>
  checkOrdinalOrder 6 9 (ordinalEncodedRowSize fields) (FaroWidthSixOrderedRows.childKey 9) a b = true))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def all_groups_checked : groups.all (fun group => group.all valid) = true := by
  simp only [groups, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  repeat' first | apply And.intro | decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group_checked : ∀ group ∈ groups, group.all valid = true :=
  List.all_eq_true.mp all_groups_checked
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chunk_checked : ∀ chunk ∈ chunks, valid chunk = true := by
  intro chunk member
  obtain ⟨group, inGroups, inGroup⟩ := List.mem_flatten.mp member
  exact List.all_eq_true.mp (group_checked group inGroups) chunk inGroup
def representatives := mergeOverlappingJoinChunks chunks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def length_checked : representatives.length = 41430 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def overlap : chunks.IsChain (fun a b => a.getLast? = b.head?) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bounds : representatives.all (fun o => decide (o < 56876)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ordered
    (sound : ∀ size, 0 < size → size ≤ 8 →
      ((ordinalEncodedRows 6 fields)[size]!).toList ⊆ (packedJoinTable 6 size)[size]!) :
    (representatives.map (fun o => packedLexKey 54 (eval o))).IsChain (· < ·) := by
  apply chain_mergeOverlappingJoinChunks _ chunks
  · intro chunk member
    have sizes : chunks.all (fun c => decide (1 < c.length)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp sizes chunk member)
  · intro chunk member
    let key := FaroWidthSixOrderedRows.childKey 9
    have chain : chunk.IsChain (fun a b =>
        checkOrdinalOrder 6 9 (ordinalEncodedRowSize fields) key a b = true) :=
      of_decide_eq_true (chunk_checked chunk member)
    change (chunk.map (fun o => packedLexKey (9 * 6)
      (packedJoinAtOrdinalWith 6 9 (ordinalEncodedRowSize fields) key o))).IsChain (· < ·)
    exact checkOrdinalOrder_chain_sound
      (fun _ _ checked => checkOrdinalOrder_sound_of_encoded_rows (by decide) (by decide) fields
        key (FaroWidthSixOrderedRows.matching 9)
        (fun size pos smaller => sound size pos (by omega))
        (fun size pos smaller => FaroWidthSixOrderedRows.ordered sound size pos (by omega)) checked)
      chain
  · exact overlap
end FaroVerifyW6
end

section
open A394819
namespace FaroNineRecursiveChildrenW7
def fields : Array (Nat × Nat × Nat) := #[
  (0, 0, 0),
  (1, 0, 0),
  (2, 1, 0x2),
  (6, 3, 0x19d50),
  (23, 5, 0x2d278f8a30f36f6c338bd54831040),
  (86, 7, 0x16ab529d2f24684f9de06cc972bbb66b8b10991d03c68b121c283039b263870b0dfc17aedb72e1bb66ad2cd8aefdf55a7529519f365c98eb15284c911203c70d182c509101c305080c10100),
  (430, 10, 0x2aca929ca540ca34054b3fca19589f2749b265a525e54254932448f3ecf92353f22cf794a5068c893d4f368487214f13be4e4dd9b93535665336a0832047f9287d1ec791dc751cc711bc6d1ae489186919c6591243699a418c6117d9517547516408f85b16457154531444f1353b4e63c8e99363d91636394c63762da2681894bd2d6723561cd935d85354d38d0d133ccd32cc98ce3131cc55ecc33054a521465104b3ac498b8473a4e711443394e3384df374db8b22b659941043f0f43b8a2260e4370d4330c42f0b42b0a427094230841f0741b06417054130440f0340b02407014030062488a2087a1c86a1985d926418e632152fe142f613844bb2e4b72d4b32c4af2b53e4f13a4e20f4ad2949e0e8320b619848251f44d1d4451b43d804960548d2181a0480e017fdfd7edf94650d41904409003f8fc3e8f83d8f43c8f03b8ec3a8e8398e4388e0378dc369775d5f65cdf55c5765d1f35bd6b5b5697c9f17bd6758d5f56d5754d655855d5652a4a12649122481ed7adec7a9e979d6e5b16a5a1e578de177ddd76de4789e0779dc769d975dd574dd173dcd72dc971dc570dc16fdbd6edb96ddb56cdb16bdad2a8a8298a4288a02789c2689825894248902388c2288821884208801f87c1e8781d8741c8701b86c1a86819864188601785c1685815854148501384c1284811844108400f83c0e8380d8340c8300b82c0a82809824088200781c0681805814048100380c028080180400800),
  (1724, 12, 0x35b35935735535335134f34d34b34934792234534334133f33d33b33992033733533333132f32d32b32932732532332191e91c31f31d31b31931731531331130f30d91a91891630b3093073053033012ff91491291090f5c75c62fd2fb2f92f790c2f52f32f12ef2ed2eb2e92e72e52e32e12df90a9082dd9052db2d92d79069042d52d32d19029015c55c42cf2cd2cb2c92c72c52c32c12bf8fe8fc2bd2bb2b92b72b52b32b12af2ad2ab2a92a78fa8f82a52a32a129f8f68f429d29b29929729529329128f28d28b8f28f08ee8ec8eb8e95c35c25c15c08e728928728528328127f27d27b2798e68e48e28e02772752732718df26f26d26b26926726526326125f25d25b8de8dc8da8d88d68d55bf5be8d38d18cf8d28d08ce8cd8cc8cb8ca8c98c751b51a5195185175162592572552538c425124f24d24b24924724524324123f23d23b8c22392372358c08bf5bb5ba23323122f22d22b2298bc8ba22722522322121f21d21b21921721521321120f20d20b2092072052032011ff1fd1fb1f91f71f51f31f11ef1ed1eb1e91e71e51e38b88b68b48b28b08ae1e11df1dd1db1d91d78ac8aa8a98a75b95b85b75b61d51d31d11cf8a41cd1cb1c91c71c51c31c11bf1bd1bb1b91b71b51b38a28a089f5b55b489d89c89b8995155145135125115101b11af1ad1ab1a91a78968941a58911a31a189289019f19d19b19919719519319188e88c88a8898875b15b05af5ae18f18d18b18918718588488218318117f17d17b17917717517317116f16d16b16916716516316115f15d15b15915715515315114f14d14b14914788087e87c87a87887687487287186f5ad5ac5ab5aa86d86b86c86a86986786886686586386185f86486286085e85d85b85950f50e50d50c50b50a85885785585385650950850750650550485184f84d85084e84c84b84a8498478458488468448438415a55a484083f83e83d83b83c83a83983883783583383182f83683483283082e82d82b82982782582349149048f48e48d48c48b48a48948848748648548448348248148047f47e47d47c47b14514314182013f13d13b13913781e81c81b59f59e13513313112f12d12b81881681412912712512312111f11d11b11911711511311110f10d10b10910781281080e80c80a80880680480359d59c8018007ff7fd4fd4fc4fb4fa4f94f81051031010ff7fa7f80fd0fb0f90f70f50f37f67f47f37f15995985975960f10ef0ed0eb0e90e70e50e30e10df0dd0db7ee7ec7ea7e87e67e40d90d70d50d30d10cf0cd0cb0c90c70c50c30c10bf0bd0bb0b90b70b50b30b10af0ad0ab0a90a70a50a30a109f09d09b09909709509309108f08d08b08908708508308107f07d07b07907707507307106f06d06b06906706506306105f05d05b05905705505305104f04d04b04904704504304103f03d03b03903703503303102f02d02b02902702502302101f01d01b01901701501301100f00d00b0090070050030017e27e07de7dc7da7d87d67d47d27d07ce7cc7ca7c87c67c47c27c07be7bc7ba7b87b67b57b37b17af7ad7ab59559459359259159058f58e58d58c58b58a7a97a77a87a67a57a37a179f4f74f64f54f44f34f24f14f04ef4ee4ed4ec79d79b79c79a79979758558479679579379178f79479279078e78d78b78978778578378177f77d77b78c78a78878647a47947847747647547447347247147046f46e46d46c46b46a46946846746646546477977777877677577477377177257f57e76f57d57c76d76c76b7694e54e44e34e24e14e076776576376676476276175f76075e75d75b75975c4df4de4dd4dc4db4da75775575675475375175275074f74d57757657557474b74974774574374173f73d74a74874674474274073e73c73b73973773573373172f72d72b72972772572372171f71d71b71971771571371170f4074064054044034024014003ff3fe3fd3fc3fb3fa3f93f83f73f63f53f43f33f23f13f03ef3ee3ed3ec3eb3ea3e93e83e73e63e53e43e33e23e13e03df3de3dd3dc3db3da3d93d83d73d63d53d43d33d23d13d03cf3ce3cd3cc3cb3ca3c93c83c73c63c53c43c33c23c13c03bf3be3bd3bc3bb3ba3b93b83b73b63b53b43b33b270d70c70b70a7095675667077057067047037027016ff4cd4cc4cb4ca4c94c86fd6fb6f96fc6fa6f86f76f56f66f46f35635626f16ef6ed6eb6e96e76e56e36f06ee6ec6ea6e86e66e46e26e16df6dd6db6d96d76d56d36d16cf6e06de6dc6da44c44b44a44944844744644544444344244144043f43e43d43c43b43a4394384374366cd6cb6cc6ca6c96c755d55c55b55a6c56c36c46c26c16bf6bd6bb4c14c04bf4be4bd4bc4bb4ba4b94b84b74b66b96b76b56b36b16af6b86b66b46b26b06ae6ad6ab6a96a76a56a355555455355255155054f54e54d54c54b54a6a169f69d69b69969769569369168f68d68b68968768568368167f67d67b6796776756a069e69c69a69869669469269068e68c68a68868668468268067e67c67a67867667467367166f66d66b66966766566366165f65d65b65965765565365164f64d64b64964764564364163f63d63b63963763563363162f62d62b62962762562362161f61d61b61961761561361160f60d60b6096076056036015ff5fd5fb5f95f75f55f35f15ef5ed5eb5e95e75e55e35e15df5dd5db5d95d75d55d35d15cf5cd5cb5c935a35835635435235034e34c34a34834634434234033e33c33a33833633433233032e32c32a32832632432232031e31c31a31831631431231030e30c30a3083063043023002fe2fc2fa2f82f62f42f22f02ee2ec2ea2e82e62e42e22e02de2dc2da2d82d62d42d22d02ce2cc2ca2c82c62c42c22c02be2bc2ba2b82b62b42b22b02ae2ac2aa2a82a62a42a22a029e29c29a29829629429229028e28c28a28828628428228027e27c27a27827627427227026e26c26a26826626426226025e25c25a25825625425225024e24c24a24824624424224023e23c23a23823623423223022e22c22a22822622422222021e21c21a21821621421221020e20c20a2082062042022001fe1fc1fa1f81f61f41f21f01ee1ec1ea1e81e61e41e21e01de1dc1da1d81d61d41d21d01ce1cc1ca1c81c61c41c21c01be1bc1ba1b81b61b41b21b01ae1ac1aa1a81a61a41a21a019e19c19a19819619419219018e18c18a18818618418218017e17c17a17817617417217016e16c16a16816616416216015e15c15a15815615415215014e14c14a14814614414214013e13c13a13813613413213012e12c12a12812612412212011e11c11a11811611411211010e10c10a1081061041021000fe0fc0fa0f80f60f40f20f00ee0ec0ea0e80e60e40e20e00de0dc0da0d80d60d40d20d00ce0cc0ca0c80c60c40c20c00be0bc0ba0b80b60b40b20b00ae0ac0aa0a80a60a40a20a009e09c09a09809609409209008e08c08a08808608408208007e07c07a07807607407207006e06c06a06806606406206005e05c05a05805605405205004e04c04a04804604404204003e03c03a03803603403203002e02c02a02802602402202001e01c01a01801601401201000e00c00a008006004002000),
  (9012, 14, 0x35dcd7535ccd7135bcd6d35ad4275094d69359cd65508d421507d41d358da4d506cd61c220d5f3574d5b3564d57504cd55504540f354d40d3547086353cd4d352cd49351cd45350cd4134fcd3d8c1da2134ecd39687cd3734d7084c208d3334c4d2f34b54075014d2b34a4d273494d23500d4014ffd3fd34853fb4fe4d1f4fdcd1d4fd4d1bc20307ec1f13f38bf4d19345cd154fbd3ed344d9c934453eb4fa53e7343cd0d8bed9f3671d3e54f8cd0b34253e1341d9f1670f07ac1e30768bd53df4f762ed4f6cd054f662f34f5e2eb4f553d3340cd01c1d199d8ba7073666d999665e2e7665630e33fccfd33ee2e333e4cf7c1c0cf533cccf133bcced33acce9339cce5338e2df8b6cce1337ccdd336f06ec1b0cd9335ccd5334ccd1333cccdc1ab0688b64ccb8b54cc9331e2d78b4ccc5c19a2d1330e2cf3304cbfc1922cdc18e2cb8c3230a32f4cbb32e4cb732d53cf32cccb132bccad4f35a4532acca94f2f060c178ca73294ca33284c9f3274c9b3264c973254c933245a17323cc8dc17305a322cc89321cc854f153c34f053bf4ef53bb4ee53b7320cc814ed53b3c16305631fcc7d31ecc796704c7731d4c7331c4c6f31b53af4eb59bf66f4c6b31a4c6767a4c654ead9bbc153052c14304e318cc614ea4c5f3174c5b31653a74e9704cc129993c127047664598f8c223066636302315cc55314cc51313cc4d312cc498b1cc47311539f4e7539b4e65397310cc4130fd39530f5393c113042c10303e30ee2bd30e4c3730d62bf8aecc3330c4c2f30b4c2b30a4c273094c233084c1f307538d4e2d3894e1d3854e0d3814dfcc1b3064c173054c134df537bc0f303ac0e3036c0d13794ddd3754dce2b18ab4c114dc536f8aa536d4dae2af303cc0d8aae2a74da53674d953634d8535fc0cb0318a8702f8a7702d8a7e29b8c022fe8bf22fa8be22f68a64c0b3024c074d7535b4d653578a5e29330153554d4d35168f4c03300534f4d3702ac0a30262ffda132ff5a11683f0242fed34b4d253472fe5345c08a2898a162812fdcbf566e53434d059e54cfd33d4cee2878a0e27f2fccbf12fbcbed2facbe9678d9e14ce53374cd59b34ccd3314cbf020c07b01dc06e275c06598b6626273661d9858bca2f08bba2ec8baa27189b6269c05e26f89ae267c05a265898e261897e25d8967015c04e25b895dc597161c577159c557150be72f94be32f84bdfc040bdd2f6cbd92f5cbd52f4cbd12f3cbcd2f2cbc92f1cbc5c038bc32f04bbf2ef700c2eecbb92edf00ac0262e48b88bb52eccbb12ebcbad2eacba92e9f006c010ba52e8cba12e7cb9d2e6cb992e5cb952e4cb912e3cb8d2e2cb892e1cb852e0cb812dfcb7d2decb792ddcb752dccb712dbcb6d2dacb692d9cb652d8cb612d7cb5d2d6cb592d5cb55c00b000bffaffcbfeaff82d4cb512d3cb4d2d2cb492d1cb45bfdaff42d0cb412cfcb3d2cecb39bfcaff0bfbefed8b822de8b722da2cdcb352cccb312cbefeabfa0b2d2cacb292c9cb252c8cb212c7cb1d2c6cb192c5cb152c4cb112c3efe6bf90b0d2c2cb09bf8afe1bf7e2d88b5a2d48b48b072c16fdc2c0cb012bfcafd2becaf92bdcaf5bf6afd8bf5e2d08b3afd5bf52fd3bf45c537149c517141c4f7138af32bc4aef2bb4aeb65a4ae9659cae72b96fcebf30ae32b84adf2b74adb2b66fcabf20ad78944ad52b4cad12b3cacd2b2cac9893d93b6434ac764e590b2b14ac3bf1afc4bf08ac12afe24d2af4abb892cab92adefc0bef98e5bef6fbb89258e363858df891e2c88b198dd8b08ab52accab12abcaad2aad95f2aa4aa7bee2fb62a94aa32a84a9f2a74a9b2a64a972a54a932a44a8f2a34a8b2a24a872a14a832a04a7f29f4a7b29e4a7729d4a7329c4a6f29b4a6b29a4a672994a632984a5f2975931640ca5b2966fb4becafb0bebafacbeaafa8be98a572954a532944a4f2936fa4be898dbbe86f9f63658d763562be8af22ba292ca49890e23f291ca45be72f9a290ca4128fca3dbe62f9688f623988d623188b622988ee23788ce22f88ae2278896221888e21fbe56f938876219886e2178ae22b68ad22b228eca3928dca35656ca33884ca31656595728bca2dbe42f8ebe32f8a28aca29289ca25288ca21287ca1d286ca19be22f86be10a172854a13884620d64b58ff883e20b2844a0f2834a0b2824a07281592b64a58fd63eef82be02f7ebdf6f7bbde58d3bdde20963462b08aba207633d8cd8aaa2a88a9a2a48a8af75bdce205880ef74bdcaf71bdbef6dbdae20187f5c4d7131c4b7129c4971221ff87edc477119c457111c43710af69280ca0127fe1f787cc9fd27ec9f9bda2f66bd92f6227dc9f5bd809f327c49ef27b49eb27a6f5ebd72f5a279c9e587c61ed278c9e187be1eb277ef58bd5a1e987961e1879e1e3877ef55bd4ef518776f4f87662988a5a1db875e2948a4a2908a3a28c8a289dd276ef4c27649d727549d3bd2af4827449cfbd1af4527349cb27249c727149c327061d3873c9bf26f49bbbd12f42bd02f3ebcf2f3a26e49b726d49b326c49af26b49ab26a49a726949a3268499f267499b26649972654993264498f263498b262498726149832606f38bcdaf34bccaf30bcba1cd87261c587061bd86e61b586c61cb871e1c386fe1bb86de1b386bef2dbcaef29bc9ef2586b61a98a222868a122828a0227e86ae1a789f227a89e227686961a1868e19f8676199866e197bc8e195864618d8626193863e18b861ef22bc86f1f861618185f5c417101c3f70f9c3d70f218385fe17b85e617585c617785ce16f62def1bbc6616d85a50d343458b5433d0cd62cd8b185ae167432d0c962150c7bc710c5430d0c1bc698afbc6188142fd0bd42ed0b942dd0b542cd0b142bd0ad42ad0a9429d0a5428d0a1427d09d426d099bc5e15d425d095424d09160b585960ae15b423d08d422d85760a5089421d8274215853609626ebc56f138545083420507f41f626c89aa14f41ee268899907941dd8ad41d58ab62a507361f587bbc41071629d87941bd06d41ad069419d065418d061417d05d416d059415ef0f4155851608d053414584f608584d607d04f612d81d898904d412d049bc350474115043410503f40f503bbc3103940dd03540cd03140bd02d40ad029409d025408d021407d01d406d019405ef0b4055013404500f898225e403500b402500740150036296f07628e13984d58774004fff3ff61293fed8a1627e13784ccff93fdcff561c6127bc22f063fccff13fbcfed3facfe9bc16f03bc06effbbf6efb612581b3f9cfe53f8cfe13f7e11d606611984561113f74fdb3f658436930fd73f54fd36911a42605d81568f1a3a68e1a3668d1a3268c1a2e68b1a2a68a097f25f532b4ca497b4c9c979bbe097725d53234c849734c7d31d25c496f4c6d3194c5d3154c4d31125b530f25aeef6bbd130d25a530b4c249672596ef2bbc62548948963258495f257495b25653034c0495725549534bfd2fdbbbaeecbba8951253c94d252c949251c945250c94124fc93d24ec93924dc93524cc93124bd2ef4bb52eb4ba52e74b952e34b852df4b752db4b652d74b552d34b452cf4b352cb4b252c74b152c324b492b24a49272494923248491f4b052bf4af52bb4ae52b7bba2ee6bb92ee2bb82edebb72eda24752b54acc91b24652b14abd2ad4aaeed8bb5e25089389174aa52a724552a54a8eed4244c9114a8529f4a7529b243c90d242c909241c9054a652974a552934a4528f4a3528b4a25287bb4aed0bb3e24c892aecdbb32ecbbb25c3570d1c3370c9c3170c090324048ff23f48fb23e6ec6bb108f723d48f323c48ef23b48eb23a6ec2bb008e723948e323848df2376ebebaf2ebbbae6244890a24088f88db23648d723548d323448cf23348cb23248c723148c323048bf22f48bb22e6eb6bad2eb2bac2eaebab08b722d48b322c48af22b48ab22a48a722948a3228489f227489b22648972254893224488f223488b22248872214883220487f21f487b21e487721d487321c486f21b486b21a48672194863218485f217485b21648572154853214484f213484b21248472114843210483f20f483b20e483720d483320c482f20b482b20a48272094823208481f207481b20648172054813204480f203480b2024807201480320047ff1ff47fb1fe47f71fd47f31fc47ef1fb47eb1fa47e71f947e31f847df1f747db1f647d71f547d31f447cf1f347cb1f247c71f147c31f047bf1ef47bb1ee47b71ed47b31ec6eaabaa2ea6ba92ea2ba82e9eba72e9aba62e96ba52e92ba42e8eba32e8aba22e86ba12e82ba02e7e1ebc7ad1eac7a91e9c7a51e8c7a11e7c79d1e6c7991e5c7951e4c7911e3c78db9f2e7ab9e2e76b9d2e72b9c6e6fb9b6e6bb9a6e6788f223a88e223688d223288c222e88b222a88a22261e2c7891e1c785b992e621e0c7811dfc77d1dec7791ddc7751dcc7711dbc76d1dac7691d9c765b982e5eb972e5ab966e578892222888221eb956e53b952e52b946e4fb936e4b70bdc2e70b5c2c70adc2a70a5c28709dc267095c241d8c7611d7c75db922e461d6c7591d5c7551d4ee44b90ae4188522121d4474f1d3474b1d247471d14743b8fae3cb8eae381d0473f1cf473b1ce47371cd47331cc472f1cb472b1ca47271c947231c8471f1c7471b1c647171c547131c4470f1c3470b1c247071c147031c046ff1bf46fb1be6e36b8d2e32b8c2e2eb8b2e2ab8a2e26b892e23b886210883a20c882ae1fb87ae1db86dc237089c217081c1f707ae193f44fcf3f36e183f2cfc93f1cfc53f0cfc13efcfbd3eecfb93edcfb53ecee173ec62048808faf3eb4fab3ea4fa73e94fa33e84f9f3e74f9b3e64f973e54f933e44f8f3e34f8b3e24f873e14f833e04f7f3df4f7b3de4f773dd4f733dc4f6f3db4f6b3da4f673d94f633d84f5f3d74f5b3d64f573d54f533d44f4fb856e133d34f4bb852e123d24f47b846e0fb836e0bb826e073d14f433d04f3f3cf4f3b3ce4f373cd4f333cc5a206878f2f3cb4f2b6859a146849a106839a0c6829a086819a046809a0067f99fc67e86f71bd528149fd27d1bcd27b1bc5a39b812e021bbc6ed682ee001bad2791ba59b11b9d27749d46e51b8d9dd66bedfeb7f12731b8527149bd26d49ad269499d2651b7c6ddb7e9983b7e6df787e21f666061f21b6d263498525f49746d9496d259b7d2df21b5c6d5495d255494d251493d24d492d2491b4c6d11b3c6cd1b2c6c9491d245490d24148fd23d48ed23948dd23548cd23148bd22d48ad229489d225488d221487d21d486edf0b7badedb7ae1f087ba1ec87a86c71b146c31b046bf1af5a3368c5a2f68b5a2b68a6de8b79ade41aec6b91adc6b56815a0368059ff67f59fbb78ade01acc6b11abd9ad66ac6ad1aac6a91a9c6a51a8c6a1675d9d5674d9d1673d9cd66a59a766959a3668599fb77addcb76add965fd97db75edd587a21e665ed97965de1e265d597365c61deb74edd1b74add0b73edcd705dc167055c14704dc12b72edc97045c10703dc0e7035c0c1a7c69d1a6c699654edc6b7106971a546931a4592563dedc2b70068f1a3468b1a246871a16dbeb6f18cbb6eedb963261d287421ce1a0c68119fc67d19ec67919dc67519cc67119bc66d19ac669199c665653594b65259476515943b6dadb4b6cadb0b6badacb6aada8198c661197c65d196c659195c655194c651193c64d192c649191c645190c64118fc63d18ec63918dc63518cc63118bc62d18ac629189c625188c621187c61d186c619185c615184c611183c60d182c609181c605180c60117fc5fd17ec5f917dc5f517cc5f117bc5ed17ac5e9179c5e5178c5e1177c5dd176c5d9175c5d5174c5d1173c5cd172c5c9171c5c5170c5c116fc5bd16ec5b916dc5b516cc5b116bc5ad16ac5a9169c5a5168c5a1167c59d166c599165c595164c591163c58d162d91f63c591d63bd91b63b591963ad91764558e9639eda6b692da2b682d9eb672d9ab662d96b652d92b642d8eb632d8ab622d86b612d82b602d7eb5f2d7ab5e6d77b5d6d73b5c6d6f631d8c5b5b6d6b87321ca87221c687121c287021be86f21ba86e21b6630d8c162fe1b262f58bb62e61aeb5a6d67b5a2d66b596d63b586d5f702dc0a7025c08701dc067015c04700dc027005c00b576d5bb572d5ab566d5786921a2868219eb556d53b552d52b546d4f867219a8662196b53589db526d473ca4f273c96d4cb528f233c8589bb522d463c7d86db516d433c75841604e1948648f1b3c6583f604618eb506d3f3c5cf153c4cf113c3e18c8628f0d3c2cf098622186b4f6d3bb4e4f073c14f033c06d3cb4ead383bfcefdb4ded35b4ced31b4bed2db4acefb3be4ef73bd4ef33bc4eef3bb4eeb3ba4ee73b94ee33b84edf3b74edb3b64ed73b54ed33b44ecf3b34ecb3b24ec73b159f267c0ec33b04ebf67a19e667919e267819de67719da67619d667519d267419ce673217c85e9899625ed2561ad869b4a2d26b491895624d891623d88d622d8676195863618585f6176d23b486d1fb476d1bb466d1760f580f60ed80d60e580b60dd80960d580785d9833601583167219c660bd9c267019be66f19ba66e180360059b266c19ae66b19aa66a19a666919a2668199eb456d13b446d14b44ad10b43ed0d85b216a85a2166b42e164858ad09b422d07858215eb416d03b406d04b40ad00b3fe15c856acfdb3ee158855a154854acf9b3decf8b3dacf5b3cdbf36fc9bf16fc1bef6fbacf1853214ab3beceeb3b6148851acebb3a6ceab3a2ce7b396144850a14084face3b38ace184f213ab37ecddb36ecd9b35ecdeb372cdab362cd6b356cd384e213684d2132b346ccfb33613084ba12c84aa128849accbb326cc7b316cc3b306ccab322cc6b312cc2b302cbfb2f6cbbb2e6cb7b2d6cb3b2c6cafb2b6cabb2a6ca7b296ca3b286c9fb276c9bb266c97b256c9358cd63258c563058bd62e58b562c58ad62a58a5628589d6265895624588d6225885620587d61e587561c586d61a5865618585d6165855614584d6125845610583d60e583560c582d60a5825608581d6065815604580d602580560057fd5fe57f55fc57ed5fa57e55f857dd5f657d55f457cd5f257c55f057bd5ee57b55ec57ad5ea57a55e8579d5e657955e4578d5e257855e0577d5de16252174854587b240585160ec8e484e1054844581483e103483520b15fc57db232101b22e0ff843210a15ec579482520748160fb480d20115dc57547fec88b21857315c6c8483c60ed15bc56d47f51fb47e51f747d51f347c51ef83be0eb15ac569159c565158c56147b51eb47a51e747951e347851df47751dbb20ac80b1fe0d1b1f60cf842210684121028336c7b832ec7a83260c5b1e6c77831e0c36f85be06f7dbde6f75bdc157c55d156e0bf82ec559155c555b1d2c72b1c0553154454f1536c6eb1b054b82e60b5152454782de0b3b1aac69b19ec6582c60ad82be0ab83f20fa83e20f683d20f21514543150453f14f453b14e4537829e0a3827e09b825e09314d453314c452f14b452b14a4527b18ac60b17ac5cb16ac58b15ac541494523148451f147451b14645171454513144450f143450b1424507141450314044ff13f44fb13e44f713d44f313c44ef13b44eb13a44e713944e313844df1376c52b142c4eb132c4ab122c46b112c42b1020918236089821608181f607981d607181b60698196061817605981560518136049811604180f6039823e08b821e08381fe07b81de07381be06b819e063817e05b815e053813e04b811e04380fe03b80dec3fb0f6c3bb0e6c37b0d6c33b0c603580c602d80a602580860f083ba0ec83aa03380be02b809e023807e0e8839a0e4838a0e0837a0dc836a0d8835a0d4834ac2f8076019806e017b0bac2db0ae015804600d8026013803e00b801dbdb6f69bd96f61bd76f5ac298014ebd800cebbb0a0eb9b09dffd3adceb57feceb383320ca3ac4eafb096c237fd5ff13ab4eab3aa5ff37fbcea73a96c24b088ea3b086c1fb076c1bb066c173a84e9f3a74e9b3a64e973a54e937f35fc97f15fc13a44e8f3a34e8b3a24e873a159686598e833a04e7f657995c656995865599546549950653994c6529948651994465084db13651d5474c4d71356c14b0491d1473c4d313451cd472d1c9471c4cf13344cb1326c10b03ac0db02e0c082fa0bc82e84c713151c5470d1c146fd1bd46ec4c313051b946dd1b546cd1b146bec08b0184bf12f44bb12e51ad46ad1a9469d1a5468d1a1467d19d466d199465d195464d191463d18d462d189461d185460d18112dc4b512cc4b112bc4ad12ac4a9129c4a5128c4a145fd17d45ed17945dd17545cd17145bd16d45ad169459d165458d161457d15d456d159455d155454d151453d14d452d149451d145450d14144fd13d44ed13944dd13544cd13144bd12d44ad129449d125448d121447d11d446d119445d115444d111443d10d442d109441d105440d10143fd0fd43ed0f943dd0f543cd0f143bd0ed43ad0e9439d0e5438d0e1437d0dd436d0d9435d0d5b012c02b002bfeaff6bfb82e20b682d20b2afe6bf7afe2bf6afd6bf3afc6bef6f3dbce6f35bcc6f2dbca6f25bc86f1dbc66f15bc4127c49d126c499125c495124c491123c48d122c489afb2beaafa2be6af92be2121c485120c48111fc47d11ec47911dc47511cc47111bc46d11ac469119c465af82bdeaf72bdaaf62bd6af56bd3af46bcfaf36bcb82a20a682920a2828209e827209a82620968252092118c461117c45d116c459115c455114c451113c44d112c449111c445110c44110fc43d10ec43910dc43510cc43110bc42d10ac429109c425108c421107c41d106c419105c415104c411103c40d102c409af22bc6af12bc2af02bbeaef2bbaaee2bb6aed2bb2aec2baeaeb2baaaea2ba6ae92ba2ae82b9eae70407101440310043ff0ff43fb0fe43f70fd43f30fc43ef0fb43eb0fa43e70f943e30f843df0f743db0f643d70f543d30f443cf0f343cb0f243c70f143c30f043bf0ef43bb0ee43b70ed43b30ec43af0eb43ab0ea43a70e943a30e8439f0e7439b0e643970e543930e4438f0e3438b0e243870e143830e0437f0df437b0de43770dd43730dc436f0db436b0da43670d943630d8435f0d7435b0d643570d543530d4434f0d3434b0d243470d143430d0433f0cf433b0ce43370cd43330cc432f0cb432b0ca43270c943230c8431f0c7431b0c643170c543130c4430f0c3430b0c243070c143030c042ff0bf42fb0be42f70bd42f30bc42ef0bb42eb0ba42e70b942e30b842df0b742db0b642d70b542d30b442cf0b342cb0b242c70b142c30b042bf0af42bb0ae42b70ad42b30ac42af0ab42ab0aa42a70a942a30a8429f0a7429b0a642970a542930a4428f0a3428b0a242870a142830a0427f09f427b09e427709d427309c426f09b426b09a42670994263098425f097425b09642570954253094424f093424b09242470914243090423f08f423b08e423708d423308c422f08b422b08a42270894223088421f087421b08642170854213084420f083420b0824207081420308041ff07f41fb07e41f707d41f307c41ef07b41eb07a41e707941e307841df07741db07641d707541d307441cf07341cb07241c707141c307041bf06f41bb06e41b706d41b306c41af06b41ab06a41a706941a3068419f067419b06641970654193064418f063418b06241870614183060417f05f417b05e417705d417305c416f05b416b05a41670594163058415f057415b05641570554153054414f053414b05241470514143050413f04f413b04e413704d413304c412f04b412b04a41270494123048411f047411b04641170454113044410f043410b0424107041410304040ff03f40fb03e40f703d40f303c40ef03b40eb03a40e703940e303840df03740db03640d703540d303440cf03340cb03240c703140c303040bf02f40bb02e40b702d40b302c40af02b40ab02a40a702940a3028409f027409b02640970254093024408f023408b02240870214083020407f01f407b01e407701d407301c406f01b406b01a40670194063018405f017405b01640570154053014404f013404b01240470114043010403f00f403b00e403700d403300c402f00b402b00a40270094023008401f007401b00640170054013004400f003400b002400700140030006b9aae62b96ae52b92ae42b8eae32b8aae22b86ae12b82ae02b7eadf2b7aade2b76add2b72adc2b6eadb2b6aada2b66ad92b62ad82b5ead72b5aad62b56ad52b52ad42b4ead32b4aad22b46ad12b42ad02b3eacf2b3aace2b36acd2b32acc2b2eacb2b2aaca2b26ac92b22ac82b1eac72b1aac62b16ac52b12ac42b0eac32b0aac22b06ac12b02ac02afeabf2afaabe2af6abd2af2abc2aefabb6aebaba6ae7ab96ae3ab86adfab76adbab66ad7ab56ad3ab46acfab36acbab26ac7ab16ac3824208e823208a82220868212082820207e81f207a81e207681d207281c206e81b206a81a20668192062818205e817205a81620568152052814204e813204a81220468112042810203e80f203a80e2036ab06abfaaf6abbaae6ab7ab02abeaaf2abaaae2ab6aad6ab3aac6aafaab6aabaaa6aa7aa96aa3aa86a9f6f0dbc26f05bc06efdbbe6ef5bbc6eedbba6ee5bb86eddbb66ed5bb46ecdbb26ec5bb06ebdbae6eb5bac6eadbaa6ea5ba86e9dba66e95ba46e8dba26e85ba0aa76a9b39f4e7baa72a9a39e4e77aa66a9739d4e73807201a806201639c4e6f39b4e6baa56a93aa46a8f39a4e673994e633984e5faa52a92aa42a8e3974e5b3964e573954e53aa36a8baa26a87aa16a83aa06a7fa9f6a7ba9e6a773944e4f3934e4b3924e473914e433904e3f38f4e3b38e4e3738d4e3338c4e2f38b4e2b38a4e273894e233884e1f3874e1b3864e173854e133844e0f3834e0b3824e073814e033804dff37f4dfb37e4df737d4df337c4def37b4deb37a4de73794de33784ddf3774ddb3764dd73754dd33744dcf3734dcb64e99383724dc7371593064b992c64a992864999246489920647991c64699186459914370cdc136fcdbd36ecdb936dcdb536ccdb136bcdad36acda9369cda5368cda1367cd9d366cd99365cd95364cd91363cd8d362cd89361cd85360cd8135fd90c6428d7d35ecd79640990063f98fc63e98f863d98f463c98f063b98ec63a98e8639aa75a9cea74a9caa718012002a9be0007ffaa6da9aea6ca9aaa69a99db936e49b916e41b8f6e3aa657fe1ff6a98ea61a97ea5da98aa60a97aa5ca96ea597fd1ff27fc1feea95ea557fb1fea7fa1fe6a94ea51a93ea4da92ea49a91ea45a90ea41a94aa50a93aa4ca92aa48a91aa44a90aa40a8fea3da8eea39a8dea35a8cea31a8bea2da8aea29a89ea25a88ea21a87ea1da86ea19a85ea15a84ea11a83ea0da82dfe47f89fe07f79fdc7f69fd87f595dd57715db57695d957615d757595d557515d357495d157415cf57395cd57315cb57295c957215c757195c557115c357095c157015bf56f95bd56f15bb56e95b956e15b756d95b556d15b356c95b156c15af56b95ad56b15ab56a95a956a15a756995a556915a356895a1568159f567959d567159b56695995661597565959556515935649591564158f563958d563158b56295895621fbd5ffd7fd7eed7fb5fe57f7a822a067ed5fb37ec5fada815faf7eadfbc7ee9fa9a80d7d15f3dfa75f357cb5f25fb65fd57f35fc57efa8029ff5f1d7c55f0d7c17ec97ed7e969fb5fadfa35fa57e7a7f29faa7e5fa17e769f7a7d57bf5ef5f9f7e6d7bb5ee5fae6e05b806dfdb7e6df5b7c7e669f37e55f917e5df937e3e9f27e35f897e2df877e15f817df69f1a7bdf837dfdf7b6dedb7a6de5b786dddb76a7b5f797dd5f777dce9ec7dc5f6d7dbdf6ba7adf697d95f677d8dfa47e8a9e9a79df617d75f597d55f517d35f497d15f5f7d6df577d4df4f7d2df477d0e9e8a79a9e5a78e9e1a77e9dda76df417cf5f397cd5f317cb5f297c95f217c75f197c55f117c35f097c15f017bf5ef97bd5ef17bb5ee97cfdf3b7cddf337cbdf2b7c9df237c7df1b7c5df137c3df0b7c1df037bfd8b662d18b262c18ae62b18aa62a18a662918a2628189e627189a62618966251892624188e623188aa7657a35dd57a15dcd79f5dc579d5dbd79b5db69d8a75a9d4a74df987e5a9d1a73d7475c656eb5af568f59857455c5d6e95aed68d597d7435c556e75ae568b59757415c4d6e55add689596d73f5c456e37e496b55a1d6597e397995dad7975e557695d9d7935d969cca72a9c9a71d73d5c3d6e15acd685595d73b5ce570d5c2d6df5b756b15abd6835955681594d7375c256db7e296ad59fd6517e197915d8e9c15e3d7615e3578b5d7d75da7129c2a7029bfa6f69bba6e69b7a6d69b35cd57075b656ab59f564f5ccd7055b5d6a959ed64d5cc572f5c0d7015b556d37e096a75a95679621988459dd88061f987c61e987861d964b592587061b986c61a986861998646189860617985c5f969af5f8e9b0a6ba9ada6ad7b75ed5f767dd1f725f857df5f757db5f657d75f557d3a6a29a6a6969a35ecd7b15ebd7ad5eadf6e5ea57a75e95f6aa68699fa68299ea67699ba6669976da5b686d9db666d95b646d8db626d85b606d7db5ea656993a64698fa63698b5e2575b5e1d759a652992a64298ea63298aa622986a616983a60697fa5f697b7d81f5e7d71f5a7d61f567d51f527d41f4e7d31f4aa5e69775cb56ff5b456a359d56475cad6fd5b3df465a856735915f425e16973a5c5783a5b696ba5a6967a5969635d5d755a57695ba566957a556953a54694fa53694ba5257815d4d77f5d4577d5d3d77b5d357795ddd74b5d26974a5ca970a5ba96ca5aa968a59a964a58a960a57a95ca56a958a55a954a54a950a53a94ca52a948a51e945a50e941a4fe93da4ee939a4de935a4ce931a4be92da4ae929a49e925a48e921a47e91da46e919a45e915a44e911a43e90da42e909a41e905a40e901a3fe8fda3ee8f9a3de8f5a3ce8f1a3be8eda3ae8e9a39e8e5a38e8e1a37e8dda36e8d9a35e8d5a34e8d1a33e8cda32e8c9a31e8c5a30e8c1a2fe8bda2ee8b9a2de8b5a2ce8b1a2be8ada2ae8a9a29e8a5a28e8a1a27e89d5ca57275bed6f95b356cb5a7d69d59c564359bd64150b942c50a942850994245089420507941c506941850594145049410503940c5029408501940450094004ff93fc4fe93f84fd93f44fc93f04fb93ec4fa93e84f993e44f893e04f793dc4f693d84f593d44f493d04f393cc4f293c84f193c44f093c04ef93bc4ee93b84ed93b44ec93b04eb93ac4ea93a84e993a44e893a04e7939c4e693984e593944e493904e3938c4e293884e193844e093804df937c4de93784dd93744dc93704db936c4da93684d993644d893604d7935c4d693584d593544d493504d3934c4d293484d193444d093404cf933c4ce93384cd93344cc93304cb932c4ca93284c993244c893204c7931c4c693184c593144c493104c3930c4c293084c193044c093004bf92fc4be92f84bd92f44bc92f04bb92ec4ba92e84b992e44b892e04b792dc4b692d84b592d44b492d04b392cc4b292c84b192c44b092c04af92bc4ae92b84ad92b44ac92b04ab92ac4aa92a84a992a44a892a04a7929c4a692984a592944a492904a3928c4a292884a192844a0928049f927c49e927849d927449c927049b926c49a926849992644989260497925c496925849592544949250493924c49292484919244490924048f923c48e923848d923448c923048b922c48a922848992244889220487921c486921848592144849210483920c48292084819204480920047f91fc47e91f847d91f447c91f047b91ec47a91e847991e447891e047791dc47691d847591d447491d047391cc47291c847191c447091c046f91bc46e91b846d91b446c91b046b91ac46a91a846991a446891a0467919c466919846591944649190463918c46291884619184460918045f917c45e917845d917445c917045b916c45a916845991644589160457915c456915845591544549150453914c45291484519144450914044f913c44e913844d913444c913044b912c44a912844991244489120447911c446911844591144449110443910c44291084419104440910043f90fc43e90f843d90f443c90f043b90ec43a90e843990e443890e043790dc43690d843590d47b95ee3a269ee17b7dedda265edb7b91ee2a25e896a255ee07b79ed97b568937b5ded3a249ed17b3decd7b26891a23decb7b1db396ce1b376cd9b356cd288da22dec57b05ebd7b0debf7aee88ca229eb97ad5eb77ace889a21deb17b61ed67abded47b4a885a2128837b41ecea20687f7ab5ea97a95ea17a75e997a55e917aadea77a8de9f7a6de977a4de8fa20287ea1f687ba1e6877a1d68737a35e897a15e8179f5e7979d5e7179b5e697a2de877a0de7f5ff97fc5fe97f85fd97f45fc97f05fb97ec5fa97e85f997e45f897e05f797dc5f697d85f597d45f4a871a1be86da1c286ea1b286ba1a68677b11ec27b01ebe7af1ebaa196863a192862a18685f7ae1eb67ad1eb2a17685ca16e8596cb5b2c6cadb2a6ca5b28a15e855a14e851a13e84da12e849a15a854a14a850a13a84ca12a848a11e8457ab1eaa7aa1ea6a10e841a0fe83da0ee8397a91ea27a81e9e7a71e9a7a61e967a51e927a41e8ea0de835a0ce831a0be82da0ae829a09e825a0da834a0ca830a0ba82ca0aa828a09a824a08e821a07e81da06e819a05e815a04e811a03e80da02e809a01e805a00e8019ffe7fd9fee7f99fde7f59fce7f19fbde8c7a29e887a19e847a09e8079f953154c152f54b952d54b152b54a952954a1527549952554915235489521548151f547951d547151b54695195461517545951554515135449511544150f543950d543150b5429509542150754195055411503540950154014ff53f94fd53f14fb53e94f953e14f753d94f553d14f353c94f153c14ef53b94ed53b14eb53a94e953a14e753994e553914e353894e153814df53794dd5371e657985e63797e7ec9fa9e5d79667e99f9de5b795de647989e607979e5579467e59f8de53793e7e49f89e4d7925e4579067e19f7e7dd9f6de4b791de4378fdb1b6c69b196c61b176c59b156c51b136c49b116c427d99f5de3d78e5e3578c5e2d78a5e3b78dde3378bde2b789e7d89f5a7d59f4de257885e1d7865e157845e23787de1b785de13783de547949e50793a7d19f3e7cd9f2de0d7825e057805dfd77e5df577c5ded77a5de57785ddd7765dd57745dcd7725dc57705dbd76e5db5782de07780ddff77eddf777cddef77adde7778dddf776ddd7774ddcf772ddc7770ddbf76eddb776ce7d09f3a7cc9f2a7c99f1e7c59f0e7c19efe7bd9eee7b99ede7b59ecddb176b5da97695da17675d997655d917635d897615d8175f5d7975d5d7175b5d697595d617575d597555d517535d497515d4174f5d3974d5d3174b5d297495d217475d197455d117435d097415d0173f5cf973d5cf173b5ce97395ce17375cd97355cd17335cc97315cc172f5cb972d5cb172b5ca97295ca17275c997255c917235c897215c8171f5c7971d5c7171b5c697195c617175daf76adda7768dd9f766dd97764dd8f762dd87760dd7f75edd7775cdd6f75add67758dd5f756dd57754dd4f752dd47750dd3f74edd3774cdd2f74add27748dd1f746dd17744dd0f742d7a25e8179e5e7179a5e617965e517925e4178e5e3178a5e217865e117825e0177e5df177a5de177673bdceb739dce3737dcdb735dcd3733dccb731dcc372fdcbb72ddcb372bdcab729dca3727dc9b725dc93723dc8b721dc8371fdc7b71ddc735dd17725dc176e5db176a5da17665d917625d8175e5d7175a5d617565d517525d4174e5d3174a5d227b19ebe7ad9eae7a99e9e7b09eba7ac9eaa7a89e9a7a59e8e7a19e7e79d9e6de3c78e9e3878d9e3478c9e3078b9e2c78a9e28789a7999e5e7959e4e7919e3e7989e5a7949e4a7909e3a78d9e2e7899e1e7859e0e7819dfe77d9dee7799dddb036c09b016c01aff6bf9afd6bf1afb6be9af96be1af76bd9af56bd1af36bc9af16bc1aef6bb9aed6bb1aeb6ba9ae96ba1ae76b99ae56b91ae36b89ae16b827759dce7719dbe76d9dae7699d9e7659d8e7619d7e75d9d6e7599d5e7559d4e7519d3e74d9d2e7499dd27729dc276e9db276a9da27669d927629d8275e9d7275a9d627569d527529d4274e9d3274a9d227479d167439d0673f9cf673b9ce67379cd67339cc672f9cb672b9ca67279c967239c8671f9c7671b7831e0a7821e067811e027801dfe77f1dfa77e1df677d1df277c1dee77b1dea77a1de67791de27781dde7771dda7761dd67751dd27741dce7731dca7721dc67711dc27701dbe76f1dba76e1db676d1db29c667179c567139c4670f9c3670b9c267079c167039c066ff9bf66fb9be66f79bd66f39bc66ef9bb66eb9ba66e79b966e39b866df9b766db9b666d79b566d39b466cf9b366cb9b266c79b166c39b066bf9af66bb9ae66b79ad66b39ac66af9ab66ab9aa66a79a966a39a8669f9a7669b9a666979a566939a4668f9a3668b9a266879a166839a0667f99f667b99e667799d667399c666f9c627169c527129c4270e9c3270a9c227069c127029c026fe9bf26fa9be26f69bd26f29bc26ee9bb26ea9ba26e69b926e29b826de9b726da9b626d69b526d29b426ce9b326ca9b226c69b126c29b026be9af26ba9ae26b69ad26b29ac26ae9ab26aa9aa26a69a926a29a8269e9a7269a9a626969a526929a4268e9a3268a9a226869a126829a0267e99f267a99e267699d267299c266e99b4d7699acd7499a666735c8d7099966639984d6e35b0d6a997e65d996cd683598d649964d623582657357a655994cd5c356a651993cd58355a64d355264b3548d5099266473538d4c99166433528d48990663f3518d4498f663b98e66373508d4034f8d3c98d663334e8d3834d8d3498c662f98b662b34c8d3034b8d2c98a662798966239884d2a34a0d263490d22987cd203478d1c346a61d986e6193460d163452617344a61534426139844d0e3430d0a3420d063410d02340260f33fa60d33f260b33ea60933e0cf6981e60533d0cf2980e60197fe5fd97ee5f933c0cee33b0cea33a0ce697de5f53390ce297ce5f13380cde3370cda97bccd8335a5ed97accd4334a5e93340cce33325e7332a5e5978ccc83318cc43308cc032fa5e1977ccbc32ea5dd976ccb832da5d9975e5d532d0cb232c25d39744cae32b0caa32a25cf9734ca632925cb97265c797165c397065bf96f4ca23280c9e3270c9a3260c9632525bb96e4c923240c8e32325b796d4c8a32225b396c4c863210c8232025af96b65ab96a4c7e31f0c7a31e25a796965a331d8c7431ca5a1967e59d31c0c6e31b0c6a31a0c663190c623180c5e3170c5a316259b96665973158c543148c509654c4e964e591963cc4c3128c48963658b3118c443108c4030f8c3c9624c3a961e58530e0c36960cc34960657f95f657b95e4c3230c0c2e30b0c2a30a257795d657395c656f95b4c263090c223080c1e3070c1a3060c163050c123040c0e3030c0a3020c063010c023000bfe2ff0bfa2fe0bf62fd0bf22fc0bee2fb0bea2fa256b2f9a569959cbe42f8a5652f80bde958e561957cbdc2f68bd8957655b95665579556553954654f2f58bd42f48bd02f38bcc2f28bc89534bc62f1254b2f0a549951cbc02ef8bbc2ee8bb82eda545950cbb42eca54194fcbb02eba53d94ecbac2ea8ba82e9a53994de53594ce53194bcba42e88ba02e78b9c2e6a52d94ae529949e525948e521947e51d946e519945e515944e511943e50d942e509941e505940e5012e60b962e50b922e40b8e2e30b8a2e20b862e10b822e00b7e2df0b7a2de0b762dd0b722dc0b6e2db24ff93f64fb93e64f793d4b6a2da0b662d90b622d80b5e2d70b5a2d60b562d524f393c4b522d424ef93b64eb93a4b4e2d30b4a2d20b462d10b422d00b3e2cf0b3a2ce24e79394b362cd24e39384b322cc0b2e937e4dd936e4d92cb0b2a2ca0b26935e4d5934e4d1933e4cd932e4c9931e4c52c90b222c80b1e2c70b1a2c60b162c50b122c40b0e2c30b0a2c20b062c10b022c00afe2bf0afa2be0af62bd24c39304af22bc24bf2bba4bd92ecaec2baa4b92ba0ae62b924b72b88ae092d64b32b78adc2b68ad892c64af92b4ad62b50ad292ae4a92b40ace929e4a5928cacc2b28ac82b18ac42b08ac02af8abc2ae8ab82ada4a1927cab42aca49d926cab02aba499925caac2aa8aa82a9a495924e491923e48d922e489921caa42a88aa02a78a9c2a68a982a5a485920e48191fe47d91ee47991de47591ce47191be46d91ae469919e465918e461917e45d916e4592a50a922a40a8e2a30a8a2a20a862a10a822a00a7e29f0a7a29e0a7629d0a7229c0a6e29b0a6a29a0a662990a622980a5e2970a5a2960a562950a522940a4e2930a4a2920a462910a422900a3e28f0a3a28e0a3628d0a3228c0a2e28b0a2a28a0a262890a222880a1e2870a1a2860a162850a122840a0e2830a0a2820a062810a0228009fe27f09fa27e09f627d09f227c09ee27b09ea27a09e627909e227809de27709da27609d627509d227409ce27309ca27209c627109c227009be26f09ba26e09b626d09b226c09ae26b09aa26a09a626909a2268099e267099a26609962650992264098e263098a26209862610982260245725fa45525f245325e8978914644f25d89749134972912e44925c096e25b096a25a0966259244791164432588960257a44190fc95c256a43d2560956255095290ee43990de43590ce43190be42d254094e253094a2520946251094290ae429909e425908e421907e41d906e419250093e24f093a24e093624d093224c092e24b092a24a09262490922248091e247091a24609162450912244090e243090a242090624124179054902240241390448fe23f08fa23e240f90348f623d240b902640790148f223c08ee23b08ea23a08e623908e223808de237240390063ff8ff63fb8fe48da23608d623508d223423f78fd63f38fc63ef8fb48ce23308ca23208c623108c223008be22f08ba22e23eb8fa63e78f963e38f863df8f763db8f663d78f563d38f463cf8f363cb8f263c78f163c38f063bf22d88b422c88b022b88ac22a88a822988a422888a0227889c226889822588942248890223888c222a3bd8eee3b98ede3b58ece3b18ebe3ad8eae3a98e9e3a58e8e3a18e7e39d8e6e3998e5e3958e4e3918e3e38d8e2e3898e1e3858e0e3818dfe37d8dee3798dde3758dce3718dbe36d8dae3698d9e3658d8e3618d7e35d8d6e3598d5e3558d4e3518d3e34d8d2e3498d1e3458d0e3418cfe33d8cee3398cde3358cce3318cbe32d8cae3298c9e3258c8e3218c7e31d8c6e3198c5e3158c4c8882218884220888021f887c21e887821d887421c887021b886c21a886821988642188860217885c216885821588542148850213884c21288482118844210884020f883c20e883820d883420c883020b882c20a882820988242088820207881c206881820588142048810203880c2028808201880420088001ff87fc1fe87f81fd87f41fc87f01fb87ec1fa87e81f987e41f887e01f787dc1f687d81f587d41f487d01f387cc1f287c81f187c41f087c01ef87bc1ee87b81ed87b41ec87b01eb87ac1ea87a81e987a41e887a01e7879c1e687981e587941e487901e3878c1e287881e187841e087801df877c1de87781dd87741dc87701db876c1da87681d987641d887601d7875c1d687581d587541d487501d3874c1d287481d187441d087401cf873c1ce87381cd87341cc87301cb872c1ca87281c987241c887201c7871c1c687181c587141c487101c3870c1c287081c187041c087001bf86fc1be86f81bd86f41bc86f01bb86ec1ba86e81b986e41b886e01b786dc1b686d81b586d41b486d01b386cc1b286c81b186c41b086c01af86bc1ae86b81ad86b41ac86b01ab86ac1aa86a81a986a41a886a01a7869c1a686981a586941a486901a3868c1a286881a186841a0868019f867c19e867819d867419c867019b866c19a866819986641988660197865c196865819586541948650193864c19286481918644190864018f863c18e863818d863418c863018b862c18a862818986241888620187861c186861818586141848610183860c18286081818604180860017f85fc17e85f817d85f417c85f017b85ec17a85e817985e417885e017785dc17685d817585d417485d017385cc17285c817185c417085c016f85bc16e85b816d85b416c85b016b85ac16a85a816985a416885a0167859c166859816585941648590163858c16285881618584160858015f857c15e857815d857415c857015b856c15a856815985641588560157855c156855815585541548550153854c15285481518544150854014f853c14e853814d853414c853014b852c14a852814985241488520147851c146851814585141448510143850c14285081418504140850013f84fc13e84f813d84f413c84f013b84ec13a84e813984e413884e013784dc13684d813584d413484d013384cc13284c813184c413084c012f84bc12e84b812d84b412c84b012b84ac12a84a812984a412884a0127849c126849812584941248490123848c12284881218484120848011f847c11e847811d847411c847011b846c11a846811984641188460117845c116845811584541148450113844c11284481118444110844010f843c10e843810d843410c843010b842c10a842810984241088420107841c106841810584141048410103840c1028408101840410084000ff83fc0fe83f80fd83f40fc83f00fb83ec0fa83e80f983e40f883e00f783dc0f683d80f583d40f483d00f383cc0f283c80f183c40f083c00ef83bc0ee83b80ed83b40ec83b00eb83ac0ea83a80e983a40e883a00e7839c0e683980e583940e483900e3838c0e283880e183840e083800df837c0de83780dd83740dc83700db836c0da83680d983640d883600d7835c0d683580d583540d483500d3834c0d283480d183440d083400cf833c0ce83380cd83340cc83300cb832c0ca83280c983240c883200c7831c0c683180c583140c483100c3830c0c283080c183040c083000bf82fc0be82f80bd82f40bc82f00bb82ec0ba82e80b982e40b882e00b782dc0b682d80b582d40b482d00b382cc0b282c80b182c40b082c00af82bc0ae82b80ad82b40ac82b00ab82ac0aa82a80a982a40a882a00a7829c0a682980a582940a482900a3828c0a282880a182840a0828009f827c09e827809d827409c827009b826c09a826809982640988260097825c096825809582540948250093824c09282480918244090824008f823c08e823808d823408c823008b822c08a822808982240888220087821c086821808582140848210083820c08282080818204080820007f81fc07e81f807d81f407c81f007b81ec07a81e807981e407881e007781dc07681d807581d407481d007381cc07281c807181c407081c006f81bc06e81b806d81b406c81b006b81ac06a81a806981a406881a0067819c066819806581940648190063818c06281880618184060818005f817c05e817805d817405c817005b816c05a816805981640588160057815c056815805581540548150053814c05281480518144050814004f813c04e813804d813404c813004b812c04a812804981240488120047811c046811804581140448110043810c04281080418104040810003f80fc03e80f803d80f403c80f003b80ec03a80e803980e403880e003780dc03680d803580d403480d003380cc03280c803180c403080c002f80bc02e80b802d80b402c80b002b80ac02a80a802980a402880a0027809c026809802580940248090023808c02280880218084020808001f807c01e807801d807401c807001b806c01a806801980640188060017805c016805801580540148050013804c01280480118044010804000f803c00e803800d803400c803000b802c00a802800980240088020007801c006801800580140048010003800c002800800180040008000)]
end FaroNineRecursiveChildrenW7
end

section
open A394819 FaroNineRecursiveChildrenW7
namespace FaroWidthSevenCache

def cachedPayloads : Array Nat := #[0, 0,
  0x1010101010101011111110000000,
  0x210210210210210210210220220220210110110110222222210101010101010122122122120100100100212121212121210000000222222211111110000000,
  0x32103210321032103210321032103310331033103210221022102210333033303210212012102120121032303230323032101210121012103333333210210210210210210210233023302330231021102110211032302320323023203210111011103330333032202220221011101110333333322022022021011011011023332333231021012010210120102313231323132310201020102010323232323232321010101010101033333332222222101010101010102133213321332130210021002100333333312212212212010010010013231232132312321320100010001333133313221222122010001000321321321321321321321000000033133133132122122122100000003333333212121212121210000000233233233231211211211000000032323232323232111111100000003333333222222211111110000000,
  0x4321043210432104321043210432104321044210442104421043210332103321033210444104441043210323102321032310232104341043410434104321023210232102321044440444302132013210321302132013210444444432103210321032103210321032103441034410344103421032210322103221043410343104341034310432102221022210444104441043310333103321022210222104444044430313301331032120212201221044444443310331033103210221022102210344403444034210321203121032120312103424034240342403421031210312103121043430434304343043210212102121021210444404443033330332102121021210212104444444333033303210212012102120121044444443230323032303210121012101210344443444231021302103210231021302104343434343434321021021021021021021044444443333333210210210210210210210324403244032440324103211032110321104444044420332303233023120112101211044444442330233023302310211021102110243402343024340234302431021110211102444024440243302333023310211102111043240324302432043240324302111011110442404244024320332303233021110111104444044430232302323023230211101111034430443404342032230223202111011110434304343043430432202222021110111104444044430333303322022220211101111044444443230232032302320321011101110444444433303330322022202210111011102444424443230332033023101210112011043434343434343220220220210110110110444444433333332202202202101101101103244432444324103210132010321013201032414324143241432410320103201032010444444423332333231021012010210120104444444231323132313231020102010201024343243432434324310210102101021010244442444323333233102101021010210104324324324324324324321010101010101044244244243233233233210101010101010444444432323232323232101010101010103443443443423223223221010101010101043434343434343222222210101010101010444444433333332222222101010101010103214432144321443214032100321003210044444442133213321332130210021002100244442444123313231332130120010201004343434343434312212212212010010010044444443333333122122122120100100100214342134321434213432143021000210002144421444214332133321330210002100044444441323123213231232132010001000444444413331333132212221220100010001432413243124321432413243120001000014424142441243213323132331200010000144441444312323123231232312000100001344314434143421322312232120001000014343143431434314322122221200010000144441444313333133221222212000100004321432143214321432143214321000000044214421442143213321332133210000000444144414321323123213231232100000004341434143414321232123212321000000044444443213213213213213213210000000344134413441342132213221322100000004341343143413431432122212221000000044414441433133313321222122210000000444444433133133132122122122100000003444344434213212312132123121000000034243424342434213121312131210000000434343434343432121212121212100000004444444333333321212121212121000000032443244324432413211321132110000000444444423323323323121121121100000002434234324342343243121112111000000024442444243323332331211121110000000432432432432432432432111111100000004424424424323323323321111111000000044444443232323232323211111110000000344344344342322322322111111100000004343434343434322222221111111000000044444443333333222222211111110000000,
  0x543210543210543210543210543210543210543210553210553210553210543210443210443210443210555210555210543210434210343210434210343210545210545210545210543210343210343210343210553510553510543210423410243210423410243210555510555410324310243210432410324310243210543510543510543510543210243210243210243210545250545250543210341230143210341230143210553550553540213420143210423140213420143210555550554320143210432140321430214320143210555555543210432104321043210432104321043210455210455210455210453210433210433210433210545210454210545210454210543210333210333210555210555210544210444210443210333210333210555510555410424410244210432310323310233210544510544510544510543210233210233210233210555550554420144210442140321330213320133210555555544210442104421043210332103321033210455510455510453210432310423210432310423210453510453510453510453210423210423210423210545410545410545410543210323210323210323210555510555410444410443210323210323210323210543510453410543510453410543210223210223210553510553510543410443410443210223210223210555550554440144410432130231230213230123210545450545450543410341230123210321230123210555550554340143410434140321230212320123210553550553540413440143410423120213220123210555555544410444104321032310232103231023210555555543410434104341043210232102321023210455250455250453210431230413210431230413210455550455530421320413210432130421320413210453550453550453210423120413210423120413210453250453250453250453210413210413210413210455450455450453410431230213210231230213210545450454540545430213210321320132130213210555550554440444430213210321320132130213210543540543540543540543210213210213210213210553550553540443440443210213210213210213210555555544440444302132013210321302132013210453515453515453210423012403210423012403210455255455253410231403210431203410231403210455555455321403210432103421032410321403210454515454515454210423012303210323012303210455455455453410431403210231203210231203210545454545454543210321032103210321032103210555555544444443210321032103210321032103210435510435510435510435210432210432210432210555510555310443410434410342310223210232210555550553440134410344130421320213220132210555555534410344103441034210322103221032210354510345410354510345410354210322210322210355510355510354410344410344210322210322210543510435410354310543510435410322210222210553510535510354310443410434410322210222210555510555410343410343410343410322210222210455410554510545310433410334310322210222210545410545410545410543310333310322210222210555510555410444410443310333310322210222210555550554340134310434130431430212220122210555550554440144410433130331330212220122210555555543410343104341034310432102221022210555555544410444104331033310332102221022210355550355540341440314410342120321220312210545450454540545430313310331320122120212210555550554440444430313310331320122120212210555555544440444303133013310321202122012210355555355441304410344104321022310221302210545454545454543310331033103210221022102210555555544444443310331033103210221022102210435550435550435210432120431210432120431210435250435250435250435210431210431210431210555550553440434440342130212310213210231210534540534540534540534210231210231210231210555550553420434240342430421310213120131210534250435240534250435240534210131210131210535250535250534240434240434210131210131210555555534440344403421032120312103212031210555555534240342403424034210312103121031210354540354540354540354210321210321210321210355550355540344440344210321210321210321210543540354350435430543540321210212120121210553550355350434430443440321210212120121210555550554340343430434340321210212120121210455450545540534330433430321210212120121210545450454540545430333330321210212120121210555550554440444430333330321210212120121210453540354530453540354230423210121210121210545450545450543430343230323210121210121210555555543430434304343043210212102121021210555555544440444303333033210212102121021210354250345240354250345240354210311210311210355250355250354240344240344210311210311210543540534530543540534230243210211210211210455450455450453430433230233210211210211210355555355444304440342102312012310212301210354545354545354240324012301210321012301210355555355424304240342404321012310121301210355255355254340244304240341201310211301210545454545454543330333032102120121021201210555555544444443330333032102120121021201210455455455453430433403230231201210211201210453545354535453240324032403210121012101210545454545454543230323032303210121012101210555555544444443230323032303210121012101210435555435552431021430210432102431021430210435255435255435210431201430210431201430210435215435215435215435210430210430210430210554214554214554214534210330210330210330210435455435455435410431201230210231201230210554514554514534214324310230210320310230210534514534514534514534210230210230210230210555555534444344423102130210321023102130210554554554534214324134210320130210320130210354514354514354514354210320210320210320210435415345315435415345310430210220210220210554514554514534314334310330210220210220210554554554534314334134310320120210220120210354545345454354542310210321021302102310210355555355444344442310210321021302102310210354554354554354214324120310210320120310210354254354254354254354210310210310210310210355255355254344244344210310210310210310210543543543543543543543210210210210210210210553553553543443443443210210210210210210210555555543434343434343210210210210210210210455455455453433433433210210210210210210210545454545454543333333210210210210210210210555555544444443333333210210210210210210210432550432550432550432510432110432110432110552550552530442340432440342130112310132110555550553240432440324430241320113210132110555555532440324403244032410321103211032110355550355520344240342440324120311210312110352450342540352450342540352410312110312110352550352550352440342440342410312110312110545450454540545420332330233230121120112110555550554440444420332330233230121120112110542350432540352430542350432540312110112110552350532550352430442340432440312110112110552550552540342340342340342340312110112110452540552450542530432340332430312110112110542540542540542540542330332330312110112110552550552540442440442330332330312110112110555555544440444203323032330231201121012110355555355244302440324402341021310211302110545454545454542330233023302310211021102110555555544444442330233023302310211021102110325450324540325450324540325410321110321110325550325550325440324440324410321110321110555550552430423430243420343240312110121110555550552440424440243320333230312110121110555555524340234302434023430243102111021110555555524440244402433023330233102111021110254350243540235430254350243540231110211110255350253550235430244340243440231110211110255550255540234340234340234340231110211110245540255450254530243340233430231110211110254540254540254540254330233330231110211110255550255540244440244330233330231110211110543250432540325430254320543250432110111110553250532550325430244320443240432110111110555250552540324340234320434230432110111110545250452540525430234320343230432110111110555550554320432430243240324320432110111110455240552450524530243320433240332110111110545240542540524540254320333230332110111110555250552540424440244320333230332110111110555550554420442440243230323320332110111110455540555450324320342320432340232110111110453540535450354530242320423240232110111110545450454540545430232320323230232110111110555550554440444430232320323230232110111110435540355430554350243220432240322110111110555550553440344340434230223220322110111110354530454350453450435420322230222110111110355530555350443440434420322230222110111110543540354350435430543540322220222110111110553550355350434430443440322220222110111110555550554340343430434340322220222110111110455450545540534330433430322220222110111110545450454540545430333330322220222110111110555550554440444430333330322220222110111110555555543240324302432043240324302111011110555555544240424402432033230323302111011110555555544440444302323023230232302111011110555555534430443404342032230223202111011110555555543430434304343043220222202111011110555555544440444303333033220222202111011110255555255434203430243403243043210111201110255555255444204440243303233033210111201110545454545454543230232032302320321011101110555555544444443230232032302320321011101110545454545454543330333032202220221011101110555555544444443330333032202220221011101110325555325554324044320440324101321011320110325445325445325445325410320110320110320110555555524444244432303320330231012101120110554554554524334234324330230120110210120110254545245454254543230330233031201101210110255555255444244443230330233031201101210110245345235435245345235430240310210110210110254554254554254334234330230310210110210110435245325435245325435240320430210110110110554254524554254324334230320330210110110110554554554534234234234230230230210110110110354534554354534524324230220320210110110110543543543543543543543220220220210110110110553553553543443443443220220220210110110110555555543434343434343220220220210110110110455455455453433433433220220220210110110110545454545454543333333220220220210110110110555555544444443333333220220220210110110110432555432555432510432101432010432101432010432515432515432515432510432010432010432010535414535414535414532410232010232010232010535454535454532414231420132010231020132010555555532444324443241032101320103210132010555555532414324143241432410320103201032010355555355244342444324102310120310210312010545454545454542333233323102101201021012010555555544444442333233323102101201021012010355555355241342414324142341020310201302010352415342514352415342514352410302010302010352515352515352414342414342410302010302010545314535413545314532413242310202010202010454515454515454313432313232310202010202010545354535453542314231423142310201020102010545454545454542313231323132310201020102010555555544444442313231323132310201020102010325454325454325454325410321010321010321010325555325554324444324410321010321010321010423545324535423545324530423010121010121010525454525454523434323430323010121010121010555555524343243432434324310210102101021010555555524444244432333323310210102101021010254354235435243543254354231010210101201010255355235535243443244344231010210101201010255555255434234343243434231010210101201010245545254554253433243343231010210101201010254545245454254543233333231010210101201010255555255444244443233333231010210101201010245354235453245354235413241310201010201010254545254545254343234313231310201010201010543254325432543254325432543210101010101010553255325532543244324432443210101010101010555255525432434234324342343210101010101010545254525452543234323432343210101010101010555555543243243243243243243210101010101010455245524552453243324332433210101010101010545245425452454254323332333210101010101010555255525442444244323332333210101010101010555555544244244243233233233210101010101010455545554532432342324323423210101010101010453545354535453242324232423210101010101010545454545454543232323232323210101010101010555555544444443232323232323210101010101010435543554355435243224322432210101010101010555555534434434434232232232210101010101010354534543545345435423222322210101010101010355535553544344434423222322210101010101010543543543543543543543222222210101010101010553553553543443443443222222210101010101010555555543434343434343222222210101010101010455455455453433433433222222210101010101010545454545454543333333222222210101010101010555555544444443333333222222210101010101010432155432155432155432150432100432100432100532544532544532544532140132100132100132100555555532144321443214432140321003210032100355155355152344124342144324102300120302100355555355214342144321442314021300210302100455455455452433423432133123102100120102100545454545454542133213321332130210021002100555555544444442133213321332130210021002100325555325551324414324144321401320010320100325145324154325145324154325140320100320100325155325155325144324144324140320100320100524534523543524534523143124130120100120100425455425455425433423133123130120100120100555555524444244412331323133213012001020100254545245454254541233133213313201001200100255555255444244441233133213313201001200100254135243154235143254135243154230100200100255135253155235143244134243144230100200100255155255154234134234134234134230100200100245154255145254153243134233143230100200100254154254154254154254133233133230100200100255155255154244144244133233133230100200100543524532543524532543124132143120100100100455425452455425432433123132133120100100100455455455453423423423123123123120100100100435453455435453452432123122132120100100100543543543543543543543122122122120100100100553553553543443443443122122122120100100100555555543434343434343122122122120100100100455455455453433433433122122122120100100100545454545454543333333122122122120100100100555555544444443333333122122122120100100100321545321454321545321454321540321000321000321555321555321544321444321440321000321000555555521434213432143421343214302100021000555555521444214442143321333213302100021000255555255143241343214341234314230100201000255555255144241444214331233313230100201000545454545454541323123213231232132010001000555555544444441323123213231232132010001000545454545454541333133313221222122010001000555555544444441333133313221222122010001000215435214354213543215435214354213000210000215535215355213543214434214344213000210000215555215554213434213434213434213000210000214554215545215453214334213343213000210000215454215454215454215433213333213000210000215555215554214444214433213333213000210000555555514324132431243214324132431200010000555555514424142441243213323132331200010000555555514444144431232312323123231200010000555555513443144341434213223122321200010000555555514343143431434314322122221200010000555555514444144431333313322122221200010000154325143254132543125432154325143200100000155325153255132543124432144324143200100000155525155254132434123432143423143200100000154525145254152543123432134323143200100000155555155432143243124324132432143200100000145524155245152453124332143324133200100000154524154254152454125432133323133200100000155525155254142444124432133323133200100000155555155442144244124323132332133200100000145554155545132432134232143234123200100000145354153545135453124232142324123200100000154545145454154543123232132323123200100000155555155444144443123232132323123200100000143554135543155435124322143224132200100000155555155344134434143423122322132200100000135453145435145345143542132223122200100000135553155535144344143442132223122200100000154354135435143543154354132222122200100000155355135535143443144344132222122200100000155555155434134343143434132222122200100000145545154554153433143343132222122200100000154545145454154543133333132222122200100000155555155444144443133333132222122200100000543215432154321543215432154321543210000000553215532155321543214432144321443210000000555215552154321434213432143421343210000000545215452154521543213432134321343210000000555515554132431243214324132431243210000000555555543214321432143214321432143210000000455214552145521453214332143321433210000000545214542154521454215432133321333210000000555215552154421444214432133321333210000000555515554142441244214323132331233210000000555555544214421442143213321332133210000000455514555145321432314232143231423210000000453514535145351453214232142321423210000000545415454154541543213232132321323210000000555515554144441443213232132321323210000000555555544414441432132312321323123210000000555555543414341434143212321232123210000000455554555342132413214321342132413210000000545454545454543213213213213213213210000000555555544444443213213213213213213210000000435514355143551435214322143221432210000000555515553144341434413423122321232210000000555555534413441344134213221322132210000000354513454135451345413542132221322210000000355513555135441344413442132221322210000000543514354135431543514354132221222210000000553515355135431443414344132221222210000000555515554134341343413434132221222210000000455415545154531433413343132221222210000000545415454154541543313333132221222210000000555515554144441443313333132221222210000000555555543413431434134314321222122210000000555555544414441433133313321222122210000000355553555434144314413421232122312210000000545454545454543313313313212212212210000000555555544444443313313313212212212210000000435554355543521432124312143212431210000000435254352543525435214312143121431210000000555555534443444342132123121321231210000000555555534243424342434213121312131210000000354543545435454354213212132121321210000000355553555434444344213212132121321210000000543543543543543543543212121212121210000000553553553543443443443212121212121210000000555555543434343434343212121212121210000000455455455453433433433212121212121210000000545454545454543333333212121212121210000000555555544444443333333212121212121210000000432554325543255432514321143211432110000000555555532443244324432413211321132110000000355553555234424342443241231121312110000000545454545454542332332332312112112110000000555555544444442332332332312112112110000000325453245432545324543254132111321110000000325553255532544324443244132111321110000000555555524342343243423432431211121110000000555555524442444243323332331211121110000000254352435423543254352435423111211110000000255352535523543244342434423111211110000000255552555423434234342343423111211110000000245542554525453243342334323111211110000000254542545425454254332333323111211110000000255552555424444244332333323111211110000000543254325432543254325432543211111110000000553255325532543244324432443211111110000000555255525432434234324342343211111110000000545254525452543234323432343211111110000000555555543243243243243243243211111110000000455245524552453243324332433211111110000000545245425452454254323332333211111110000000555255525442444244323332333211111110000000555555544244244243233233233211111110000000455545554532432342324323423211111110000000453545354535453242324232423211111110000000545454545454543232323232323211111110000000555555544444443232323232323211111110000000435543554355435243224322432211111110000000555555534434434434232232232211111110000000354534543545345435423222322211111110000000355535553544344434423222322211111110000000543543543543543543543222222211111110000000553553553543443443443222222211111110000000555555543434343434343222222211111110000000455455455453433433433222222211111110000000545454545454543333333222222211111110000000555555544444443333333222222211111110000000]

def key (blocks index : Nat) : Nat :=
  (cachedPayloads[blocks]! >>> (28*blocks*index)) % 2^(28*blocks)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked (b i : Nat) (positive : 1 < b) (small : b ≤ 6)
    (valid : i < (fields[b]!).1) :
    key b i = ordinalEncodedKeyAt 7 fields b b i := by
  have test (blocks : Nat) (hlo : 1 < blocks) (hhi : blocks ≤ 6) :
      (List.range (fields[blocks]!).1).all
        (fun j => key blocks j == ordinalEncodedKeyAt 7 fields blocks blocks j) = true := by
    interval_cases blocks <;> decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp (test b positive small) i (List.mem_range.mpr valid))

def join (blocks : Nat) : Nat → Nat :=
  packedJoinAtOrdinalWith 7 blocks (ordinalEncodedRowSize fields)
    (ordinalEncodedKeyAtCached 7 6 fields key (blocks-1))

def join_eq (blocks ordinal : Nat) :
    join blocks ordinal =
      packedJoinAtOrdinalWith 7 blocks (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields (blocks-1)) ordinal := by
  unfold join
  apply packedJoinAtOrdinalWith_key_congr
  intro b _ hb i
  exact ordinalEncodedKeyAtCached_eq 7 6 fields key checked (blocks-1) b i (by omega)

def eval_eq (ordinal : Nat) :
    packedJoinAtOrdinalWith 7 9 (ordinalEncodedRowSize fields)
      (ordinalEncodedKeyAtCached 7 6 fields key 8) ordinal =
    packedJoinAtOrdinalWith 7 9 (ordinalEncodedRowSize fields)
      (ordinalEncodedKeyAt 7 fields 8) ordinal :=
  join_eq 9 ordinal

end FaroWidthSevenCache
end

section
open A394819 FaroNineRecursiveChildrenW7

namespace FaroWidthSevenSparseCache

private def slots : Array Nat := #[1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def payloads : Array Nat := #[0,
  0x6666666455245524552453243324332433211111110000000465624565246562456524653243332433321111111000000046662466624655245552455324333243332111111100000006546254652465426546254652433323333211111110000000664626466246542554525455243332333321111111000000066662666524545245452454524333233332111111100000005665266562656425445244542433323333211111110000000656526565265652654424444243332333321111111000000066662666525555255442444424333233332111111100000006666666545245425452454254323332333211111110000000666666655525552544244424432333233321111111000000046666466654525542552453234323342332111111100000006565656565656544244244243233233233211111110000000666666655555554424424424323323323321111111000000054666546665463254323542325432354232111111100000005463654636546365463254232542325423211111110000000666666645554555453243234232432342321111111000000066666664535453545354532423242324232111111100000004656546565465654653243232432324323211111110000000466664666545555455324323243232432321111111000000065465465465465465465432323232323232111111100000006646646646545545545543232323232323211111110000000666666654545454545454323232323232321111111000000056656656656454454454432323232323232111111100000006565656565656544444443232323232323211111110000000666666655555554444444323232323232321111111000000054366543665436654362543225432254322111111100000006666666435543554355435243224322432211111110000000466664666345535453554352342232423221111111000000065656565656565344344344342322322322111111100000006666666555555534434434434232232232211111110000000436564356543656435654365243222432221111111000000043666436664365543555435524322243222111111100000006666666354534543545345435423222322211111110000000666666635553555354434443442322232221111111000000036546354653465436546354653422232222111111100000003664636466346543554535455342223222211111110000000366663666534545345453454534222322221111111000000035665366563656435445344543422232222111111100000003656536565365653654434444342223222211111110000000366663666535555355443444434222322221111111000000065436543654365436543654365432222222111111100000006643664366436543554355435543222222211111110000000666366636543545345435453454322222221111111000000065636563656365434543454345432222222111111100000006666666543543543543543543543222222211111110000000566356635663564354435443544322222221111111000000065635653656356536543444344432222222111111100000006663666365535553554344434443222222211111110000000666666655355355354344344344322222221111111000000056665666564354345343543453432222222111111100000005646564656465643534353435343222222211111110000000656565656565654343434343434322222221111111000000066666665555555434343434343432222222111111100000005466546654665463543354335433222222211111110000000666666645545545545343343343322222221111111000000046564565465645654653433343332222222111111100000004666466646554555455343334333222222211111110000000654654654654654654654333333322222221111111000000066466466465455455455433333332222222111111100000006666666545454545454543333333222222211111110000000566566566564544544544333333322222221111111000000065656565656565444444433333332222222111111100000006666666555555544444443333333222222211111110000000,
  0x6666666325553255532544324443244132111321110000000366666366254352454325452345425341211312111000000036666636625535255532544234442434121131211100000006565656565656524342343243423432431211121110000000666666655555552434234324342343243121112111000000065656565656565244424442433233323312111211100000006666666555555524442444243323332331211121110000000326546325465324654326546325465324111321111000000032664632646632465432554532545532411132111100000003266663266653245453245453245453241113211110000000325665326656326564325445324454324111321111000000032656532656532656532654432444432411132111100000003266663266653255553255443244443241113211110000000666666625435243542354325435243542311121111000000066666662553525355235432443424344231112111100000006666666255552555423434234342343423111211110000000666666624554255452545324334233432311121111000000066666662545425454254542543323333231112111100000006666666255552555424444244332333323111211110000000265436254365243654236543265436254311211111000000026643626436624365423554325543525431121111100000002666362663652435452345432545342543112111110000000265636256365263654234543245434254311211111000000026666626654325435423543524354325431121111100000002566352663562635642354432544352443112111110000000265635265365263565236543244434244311211111000000026663626636525355523554324443424431121111100000002666662665532553552354342434432443112111110000000256665266656243543245343254345234311211111000000025646526465624656423534325343523431121111100000002656562565652656542343432434342343112111110000000266666266555255554234343243434234311211111000000025466524665426654623543325433524331121111100000002666662664552455452545342334332433112111110000000246564256546256456254653243334233311211111000000024666426664625545525455324333423331121111100000002654652465462546542654652433332333112111110000000266466246646254554255455243333233311211111000000026666626654524545425454524333323331121111100000002566562656652645442544542433332333112111110000000265656256565265654244444243333233311211111000000026666626655525555424444424333323331121111100000006543265432654326543265432654326543211111110000000664326643266432654325543255432554321111111000000066632666326543254532454325453245432111111100000006563265632656326543245432454324543211111110000000666626665243542354325435243542354321111111000000066666665432543254325432543254325432111111100000005663256632566325643254432544325443211111110000000656325653265632565326543244432444321111111000000066632666326553255532554324443244432111111100000006666266652535523553254342434423443211111110000000666666655325532553254324432443244321111111000000056662566625643254342534325434253432111111100000005646256462564625643253432534325343211111110000000656526565265652654324343243432434321111111000000066662666525555255432434324343243432111111100000006666666555255525432434234324342343211111110000000666666654525452545254323432343234321111111000000056666566645324352432543245324352432111111100000006565656565656543243243243243243243211111110000000666666655555554324324324324324324321111111000000054662546625466254632543325433254332111111100000006666266642554525455245342334323433211111110000000,
  0x3666663665453454543545453421213212123121210000000356656365665364544354454342121321212312121000000036565635656536565434444434212132121231212100000003666663665553555543444443421213212123121210000000356465346564356465346524352421312121312121000000036565636565636545434542434242131212131212100000006543654365436543654365436543212121212121210000000664366436643654355435543554321212121212121000000066636663654354534543545345432121212121212100000006563656365636543454345434543212121212121210000000666666654354354354354354354321212121212121000000056635663566356435443544354432121212121212100000006563565365635653654344434443212121212121210000000666366636553555355434443444321212121212121000000066666665535535535434434434432121212121212100000005666566656435434534354345343212121212121210000000564656465646564353435343534321212121212121000000065656565656565434343434343432121212121212100000006666666555555543434343434343212121212121210000000546654665466546354335433543321212121212121000000066666664554554554534334334332121212121212100000004656456546564565465343334333212121212121210000000466646664655455545534333433321212121212121000000065465465465465465465433333332121212121212100000006646646646545545545543333333212121212121210000000666666654545454545454333333321212121212121000000056656656656454454454433333332121212121212100000006565656565656544444443333333212121212121210000000666666655555554444444333333321212121212121000000054326654326654326654326154321154321154321100000006436556436556436556432512432112432112432110000000666666643255432554325543251432114321143211000000046626646626345523545325543521341123141321100000004666664663254532554325534251324113214132110000000566566566563544534543244234213211231213211000000065656565656565324432443244324132113211321100000006666666555555532443244324432413211321132110000000436666436662435525435255432512431121431211000000043625643526543625643526543625143121143121100000004362664362664362554352554352514312114312110000000635645634654635645634254235241231211231211000000053656653656653654453424423424123121123121100000006666666355553555234424342443241231121312110000000365656356565365652344244324424312112311211000000036666636655535555234424432442431211231121100000003652463542653462543652463542653412113112110000000366246364266346254355245354255341211311211000000036626636626534524534524534524534121131121100000003562653662563652643542453442543412113112110000000365265365265365265365244344244341211311211000000036626636626535525535524434424434121131121100000006546356436546356436542352432542312112112110000000566536563566536543544234243244231211211211000000056656656656453453453423423423423121121121100000005465645665465645635432342332432312112112110000000654654654654654654654233233233231211211211000000066466466465455455455423323323323121121121100000006666666545454545454542332332332312112112110000000566566566564544544544233233233231211211211000000065656565656565444444423323323323121121121100000006666666555555544444442332332332312112112110000000432656432565432656432565432651432111432111000000043266643266643265543255543255143211143211100000006666666325453245432545324543254132111321110000000,
  0x6666616645514554515453413343314332212222210000000465641565461564561546531433341333221222221000000046664166646155455154553143334133322122222100000006546514654615465416546514333313332212222210000000664661466461545541554551433331333221222221000000066666166545145454154545143333133322122222100000005665616566516454415445414333313332212222210000000656561565651656541444441433331333221222221000000066666166555155554144444143333133322122222100000006666666543514354135431543514354132221222210000000666666655351535513543144341434413222122221000000066666665555155541343413434134341322212222100000006666666455415545154531433413343132221222210000000666666654541545415454154331333313222122221000000066666665555155541444414433133331322212222100000003666663665453145413545143541543212223122210000000366666366555315551354414344144321222312221000000065656565656565434134314341343143212221222100000006666666555555543413431434134314321222122210000000656565656565654441444143313331332122212221000000066666665555555444144414331333133212221222100000004366664366654351554315514352124321224312210000000436556436556436556436521431221431221431221000000066666663555535554341443144134212321223122100000006656656656354453454354413412312213212312210000000365656356565365654341441344142312212321221000000036666636655535555434144134414231221232122100000003564563465463564563465413514213212213212210000000365665365665365445345441341421321221321221000000054635643654635643654635143154132122122122100000006653656356653654354453414314413212212212210000000665665665645345345345341341341321221221221000000046564566546564563543534133143132122122122100000006546546546546546546543313313313212212212210000000664664664654554554554331331331321221221221000000066666665454545454545433133133132122122122100000005665665665645445445443313313313212212212210000000656565656565654444444331331331321221221221000000066666665555555444444433133133132122122122100000005436665436665436215432125431215432125431210000000543626543626543626543621543121543121543121000000064652564652564652564352134312134312134312100000006465656465656435253425312431213421312431210000000666666643555435554352143212431214321243121000000066666664352543525435254352143121431214312100000004666664663554535554352134212314213214231210000000656565656565653444344434213212312132123121000000066666665555555344434443421321231213212312100000004666664663524535254352534521314213124131210000000463526453625463526453625463521413121413121000000046362646362646352545352545352141312141312100000006564256465246564256435243534213131213131210000000565626565626565424543424343421313121313121000000065646564656465342534253425342131213121312100000006565656565656534243424342434213121312131210000000666666655555553424342434243421312131213121000000043656543656543656543652143212143212143212100000004366664366654355554355214321214321214321210000000534656435646534656435641534121232121232121000000063656563656563454543454143412123212123212100000006666666354543545435454354213212132121321210000000666666635555355543444434421321213212132121000000036546534654635465436546534212132121231212100000003664663466463545543554553421213212123121210000000,
  0x6656256656256453254354213413214314213413210000000645625645625645625645321341321341321341321000000066666664555545553421324132143213421324132100000006656656656453254352453214312413214312413210000000465625465625465625465321431321431321431321000000054652645642654652645642154132133132133132100000006656256656256454254454214413213313213313210000000665665665645425445245421431231321331231321000000046565645656546565342132143213241321342132100000004666664665554555534213214321324132134213210000000465665465665465325435231421321431231421321000000046536546536546536546532142132142132142132100000004663664663654553554553214213214213214213210000000654654654654654654654321321321321321321321000000066466466465455455455432132132132132132132100000006666666545454545454543213213213213213213210000000566566566564544544544321321321321321321321000000065656565656565444444432132132132132132132100000006666666555555544444443213213213213213213210000000543661543661543661543621543221543221543221000000066366166364155345154355145324122342124322100000006666616643515435514355413524312243212432210000000666666643551435514355143521432214322143221000000046666146663145535145355143523142232142322100000004635614536514635614536514635214232214232210000000463661463661463551453551453521423221423221000000065656156565165653144344134434123223122322100000006666616655515555314434413443412322312232210000000653461543651463541653461543651423221223221000000066346164366146354155345154355142322122322100000006636616636514534514534514534514232212232210000000563651663561653641543451443541423221223221000000065365165365165365165344144344142322122322100000006636616636515535515534414434414232212232210000000666666655551555314434143441342312232123221000000046666646635541355143551345213242132241322100000006565656565656534413441344134213221322132210000000666666655555553441344134413421322132213221000000043656143565143656143565143652143222143222100000004366614366614365514355514355214322214322210000000666661663541534541354531454351423221232221000000066666166355153555135443144434142322123222100000006666666354513454135451345413542132221322210000000666666635551355513544134441344213222132221000000036546135465134654136546135465134222132222100000003664613646613465413554513545513422213222210000000366661366651345451345451345451342221322221000000035665136656136564135445134454134222132222100000003656513656513656513654413444413422213222210000000366661366651355551355441344441342221322221000000065436154365143654136543165436154322122222100000006643616436614365413554315543515432212222210000000666361663651435451345431545341543221222221000000065636156365163654134543145434154322122222100000006666616654315435413543514354315432212222210000000566351663561635641354431544351443221222221000000065635165365163565136543144434144322122222100000006663616636515355513554314443414432212222210000000666661665531553551354341434431443221222221000000056665166656143543145343154345134322122222100000005646516465614656413534315343513432212222210000000656561565651656541343431434341343221222221000000066666166555155554134343143434134322122222100000005466514665416654613543315433514332212222210000000,
  0x6666666555555543214321432143214321432143210000000546621546621546621546321543321543321543321000000066662166642155452154552145342133432134332100000006666616645512455214552415324313243312433210000000666666645521455214552145321433214332143321000000046562145652146562145652146532143332143332100000004666214666214655214555214553214333214333210000000654621546521465421654621546521433321333321000000066462164662146542155452154552143332133332100000006666216665214545214545214545214333213333210000000566521665621656421544521445421433321333321000000065652165652165652165442144442143332133332100000006666216665215555215544214444214333213333210000000666661665451245421545241542541323331233321000000066666166555125552154424144244132333123332100000006666666545214542154521454215432133321333210000000666666655521555215442144421443213332133321000000046666146665145255142552145323143233142332100000006565615656516565414244214424312332313233210000000666661665551555541424421442431233231323321000000066666665555155541424412442143231323312332100000004666664665524155214552154321334213324133210000000656565656565654421442144214321332133213321000000066666665555555442144214421432133213321332100000005466615466615463215432315423215432315423210000000546361546361546361546321542321542321542321000000066666166455154555145324132342132432134232100000006456516456516456516453213423213423213423210000000666661664531545351453541532421324231242321000000064536154635164536154635164532124232124232100000006463616463616453515453515453212423212423210000000666666645551455514532143231423214323142321000000066666664535145351453514532142321423214232100000004656514656514656514653214323214323214323210000000466661466651455551455321432321432321432321000000065465146546154654165465143232132323123232100000006646614664615455415545514323213232312323210000000666661665451454541545451432321323231232321000000056656165665164544154454143232132323123232100000006565615656516565414444414323213232312323210000000666661665551555541444441432321323231232321000000056465146564156465146534153432123232123232100000006565616565616545414543414343212323212323210000000666666654541545415454154321323213232132321000000066666665555155541444414432132321323213232100000004653614563514653614563514653214223214223210000000466361466361465351455351455321422321422321000000065465164564165465164534135432132232132232100000005665615665615645415443413443213223213223210000000466666466555415551453213423123421323412321000000046565646565646535143512341232143212341232100000004666664665354153514535154321234212324123210000000466366466365451355415351452312421322412321000000065656565656565444144414321323123213231232100000006666666555555544414441432132312321323123210000000566566566564541544514341342312321322312321000000056465646564656435143514351432123212321232100000006565656565656543414341434143212321232123210000000666666655555554341434143414321232123212321000000054666654666354213254132154321354213254132100000005463665463665463215423125413215423125413210000000546326546326546326546321541321541321541321000000066532566532566532564532144132144132144132100000005465665465665465215423123413213423123413210000000,
  0x1566356163566315643541435443154432212222201000000165635615365631565365143444314443221222220100000016663661636553155535514344431444322122222010000001666666165535513553541344344134432212222201000000156665616656431543453143543415343221222220100000015646561465646156435314353431534322122222010000001656565165656516543431434343143432212222201000000166666616555551554343143434314343221222220100000015466541665466154635413354331543322122222010000001666666164554515455451343343134332212222201000000146564516546561456546153433314333221222220100000014666461664655145554515343331433322122222010000001654654165465416546541654333133332212222201000000166466416646541554554155433313333221222220100000016666661654545145454514543331333322122222010000001566566156656415445441544333133332212222201000000165656516565651654444144433313333221222220100000016666661655555155444414443331333322122222010000006543216543216543216543216543216543216543210000000664321664321664321654321554321554321554321000000066632166632165432154532145432154532145432100000006563216563216563216543214543214543214543210000000664621664621654321534521354321534521354321000000066662166652143542135432154352143542135432100000006546216546216546216543213543213543213543210000000656361656361654321452341254321452341254321000000066466166465132453125432153425132453125432100000006666616654312543215432514325413254312543210000000666666654321543215432154321543215432154321000000056632156632156632156432154432154432154432100000006563215653216563215653216543214443214443210000000666321666321655321555321554321444321444321000000066662166652153552135532154342143442134432100000006556216556216556216543213443213443213443210000000666661665531255321553251432441324431244321000000066666665532155321553215432144321443214432100000005666215666215643215434215343215434215343210000000564621564621564621564321534321534321534321000000065652165652165652165432143432143432143432100000006666216665215555215543214343214343214343210000000654621564521654621564521654321334321334321000000066462166462165452155452155432133432133432100000006666616655512555215432413423413243412343210000000656561656561654521452341234321432341234321000000066666166545125452154525143234132343123432100000006646616646515245512545215342313243312343210000000666666655521555215432143421343214342134321000000066666665452154521545215432134321343213432100000005663615663615643215423415243215423415243210000000566661566641532431524321543241532431524321000000056466156466156432153423152432153423152432100000005643615643615643615643215243215243215243210000000566561566561564521542341324321342341324321000000065656156565165654132432143243124324132432100000006666616655515555413243214324312432413243210000000654651654651654651654321324321324321324321000000066466166465155455155432132432132432132432100000006666666555515554132431243214324132431243210000000564626564626564321534123514321534123514321000000056636656636452134251432154231452134251432100000005666665664325143215432145321435214325143210000000565626565626565321534123414321434123414321000000056656656656452154251432134231432134231432100000006565656565656543214321432143214321432143210000000]

private def pageKey (page offset : Nat) : Nat :=
  (payloads[slots[page]!]! >>> (196 * offset)) % 2^196

private def fallback :=
  ordinalEncodedKeyAtCached 7 6 fields FaroWidthSevenCache.key 7 7

def key (blocks index : Nat) : Nat :=
  if blocks ≤ 6 then FaroWidthSevenCache.key blocks index
  else if slots[index / 64]! = 0 then fallback index
  else pageKey (index / 64) (index % 64)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def pageChecked (page : Nat) (bound : page < 27) (hit : slots[page]! ≠ 0) :
    (List.range 64).all (fun offset =>
      pageKey page offset == fallback (page * 64 + offset)) = true := by
  interval_cases page <;> first | exact (hit (by decide)).elim | decide +kernel

def checked (blocks index : Nat) (positive : 1 < blocks) (small : blocks ≤ 7)
    (inside : index < (fields[blocks]!).1) :
    key blocks index = ordinalEncodedKeyAt 7 fields blocks blocks index := by
  by_cases h : blocks ≤ 6
  · exact (if_pos h).trans (FaroWidthSevenCache.checked blocks index positive h inside)
  have eq : blocks = 7 := by omega
  subst blocks
  have fallbackEq : fallback index = ordinalEncodedKeyAt 7 fields 7 7 index :=
    ordinalEncodedKeyAtCached_eq 7 6 fields FaroWidthSevenCache.key FaroWidthSevenCache.checked
      7 7 index (by decide)
  change index < 1724 at inside
  unfold key
  rw [if_neg (by decide : ¬ 7 ≤ 6)]
  split
  · exact fallbackEq
  · rename_i hit
    have eq := beq_iff_eq.mp (List.all_eq_true.mp
      (pageChecked (index / 64) (by omega) hit) (index % 64)
      (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
    rw [Nat.mul_comm (index / 64), Nat.div_add_mod] at eq
    exact eq.trans fallbackEq

def join (blocks : Nat) : Nat → Nat :=
  packedJoinAtOrdinalWith 7 blocks (ordinalEncodedRowSize fields)
    (ordinalEncodedKeyAtCached 7 7 fields key (blocks-1))

def join_eq (blocks ordinal : Nat) :
    join blocks ordinal =
      packedJoinAtOrdinalWith 7 blocks (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields (blocks-1)) ordinal := by
  unfold join
  apply packedJoinAtOrdinalWith_key_congr
  intro size _ smaller index
  exact ordinalEncodedKeyAtCached_eq 7 7 fields key checked (blocks-1) size index (by omega)

end FaroWidthSevenSparseCache
end

section
open A394819 FaroNineRecursiveChildrenW7
namespace FaroRootW7

def eval := FaroWidthSevenSparseCache.join 9

def sourceMask : Nat := 0xaaaaaaaaaa6aaaaa9aaaaa2aa96aaaaaaaaaaa562aaaaaa2aaaa95a8aa8aa40005a8a6aaaa82a96aaa5228248a405aaaaaaa96aaaaaaa5aaaaaaaa5aaaaaaaaaaa55aaaa940055aaaa2aaaaaa558aa2aaaaaaaaaaaaa556a8aa28a8aaa40005552aaa0aaaa95aa9aaa40aaaa80aaaaaaa940001554000400001556aa6aaaaaa6a9a916aaa96aaaaaaaaaaaaaaaaaaaa555aaaa5aaa5055aa96aaaaaaa96a41569aaaa51441556aaaa96aa962aaa2aaa568a294000156aaaa5aaaaaaaaaaaaaaaaaaaa95556aa940055a0a5aa50000000000055aaa2aa55aaaaa56a0a0aaaaa950001415540140015541556a8aa55a6aa95a0a094a28001415569aa5a6aaaa2a555aaaaaaaaaaaaaa955400280028000555055000000001001554000020a8002824044000020a0000000000000502014140000400000000000001408880420000000020500000000000005000000000000555555555556aaa6aaaaaaaa96aa916aaaaaa56aaaaaaaaaaaaaaaaaaaaaaaaaaa5555aaaa916aa9aaaaaaaaaaa51441556aa96aaa96aa94156aaaaaaaa9556aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa955555555555aaaaaaaaa555000555555aa5aaaaaaaa550550500555555aa5aa945aaaa55aaaaaaaaaaaaaaaaaa955554154415540100000001400000000000000000000000000500000000555555555556aaaa5a9aaaaa96aaaaa4055aaaa5aaaaaaaaaaaaaaaaaaa94156aaaaa95aaaaa5aaaaaaaaaaaa5400505050505550555aa96aa96aa94055aaaaaaaaaaa5555aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa9555555555550000055555505050500555555a5055a50550221405000140502814050a01500000002800000000555555555555400540000000000000141555555555552950551645a9514154941554591694156450a95505501556881554000000000005555555555555555555555555555555555555555555aa698a8aa405aa8aa9690aaaaa0aaaaaaaa5005501000555a82a56a960a04000555aaaa000aaaa5555aaaaaaaaaaaaaaaaaa955554000000000000000000000000000001540015555540040000155400400050000001400000000000555555555556aa96aaaaa94156aaaaaaa96aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa550550500555555aaaaaa555aaaaaaaaa555000555555aaaaaaaaaaaaaaaaaaaaaaa555555555556aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa955555555555555555555555555555555555555555540000000000055555555555555555555555000555000000555555555555555555005000550000000550000000000000000000000000000000000000000015555555555500000000000000005555555555549451494155450a55055055aaa005555500000000000001555555555555555555555555555555555555555555555540005000140005004014000500000555500010000005550010000140000000014000000000000000000000015555555555500000151400000000000001414000140000000000141400005400000000000141555555555550140550000500050505005555550000055550005555550000050500000000000000000155555555555000000000000000000000000000000000000000000000000055555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555a400591400400015560a2940005164500000000050000000000555555555554a540555a5055105550aaa5555055000555555aa820555550000000000000155555555555555555555555555555555555555555555554014001540014000001555554000000140000001540000000000000000000000001540000000000000000000000000000000000000000000000000000000000000000000001555555555550000000000000000555555555554001554001555554001554000001555555555555555554000000000005555555555540000000000055555555555555555555555000000000000000000000000000000000000000000055555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555550000030003000000f00000fc000fcf00c000003c00f033c0000f000000f00f00000ff0ff00000ff00000000ffcf03f330fff00c000003033c003c00000000000000000fff000f0ff00c0000003cf30fff000f00f0000fc3fc003c000000000000000ffff0ff0f0f00ff03fff03fff03f303f0fcc3cc00ffc003fffffffffff03003cf000fc000000003fffcf30fff00f000f0ff000000fff0000000000000000000000000000000000000000000000000000003fffffffffff000ffffff0f00ffffff0f0fc03fc00003fffffffffffff0f30fcf30fff03f0f03fff0f0f0ff0000ffff000000000003ffffffffffffffffffffffffffffffffffffffffffcccf0f30fff03f0f3c0003fffc00003fffffffffffff0f0ff0f00ffffff000fff000ffffff000000000003fffffffffff0000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbaf20a20aaad00a20d30aaa500000555e30a20a20a20c10000555a20faaaaaa20d00d00000aaa000500555555410000d20510410000000510500555aaa410000aaa410fff555a20a20000555a20a20a20a20a20a20a20a20000000555555000000000555000555555000eba000410000aaaaaa555555aaa000000000000000000000aaaaaa555555410410410410000aaa000410555555410aaafff555000410510500410500510555500500500500500000000500510410555555555555555555d20500000555000d20d20000000500500500500500500555000555555000000000000555555000000000000000000000000000000000000000000000000000000000000000000000000000000000000000555555555555555555000000555555555555000500555500000000500500500500500500555555555555555555000aaaaaaaaa555555000555555000aaaaaaaaaaaaaaafff555aaa000aaaaaa555555000000000000000000aaaaaafff55f55ffff55f55f55f55f55f55fffffff55f55f55f55f55f55f55f55f55f55f55f41041055541000041055555500041041041041055500000041041041041041041041041041041055555555555555555500000055555500000055555555555500000000000000000055555555555555555500000000000000000000000000000000000000000000000000000000000000000000055555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555f55f55f55f55f55f55f55f55f55f55f55f55f55f55f55f55f55f55f55f55f55f55f00000000000000000000000000001fffffc00000000000000000000003fffff800000000000000000000007ffffffffffe000003fffffffffff000000000003fffff80000000000000000000000000000000000000000000007ffffffffffe000003fffffffffff000000000003fffffffffff000000000003ffffffffffffffffffffffffffffffffff000001fffffc000007ffffffffffe000000000007ffffffffffe00000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffff0000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffff0000000000000000000003fffffffffffffffffffff0000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffaec42aa0baf0108d814000282aaa800000a2002000002a800002bef1fd0d140340f055500a00000000000000000000002c43d5540280000000a0000000000000000028002aa000000000280002aa8000000000000000000000000000000000000000000000000000000000fa6c42aa0ba50108d814000282aaa800000a2002000002a8000023471d50d140340f055500a00000000000000000000002c43d5540280000000a000000000000000002000200000000000280002aa80000000000000000000000000000000000000000000000000000000005555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def dupChunk (first span count firstTarget payload : Nat) : List (Nat × Nat) :=
  let mask := (sourceMask >>> first) % 2^span
  (((List.range span).filter mask.testBit).map (· + first)).zip
    (firstTarget :: decodeOrdinalDeltas (count - 1) firstTarget payload)

def group0 := [
  dupChunk 18024 24 24 0 0x0,
  dupChunk 18048 24 24 48 0x0,
  dupChunk 18072 24 24 96 0x0,
  dupChunk 18096 24 24 144 0x0,
  dupChunk 18120 24 24 192 0x0,
  dupChunk 18144 24 24 240 0x0,
  dupChunk 18168 24 24 288 0x0,
  dupChunk 18192 24 24 336 0x0]
def group1 := [
  dupChunk 18216 24 24 384 0x0,
  dupChunk 18240 24 24 432 0x0,
  dupChunk 18264 24 24 480 0x0,
  dupChunk 18288 24 24 528 0x0,
  dupChunk 18312 24 24 576 0x0,
  dupChunk 18336 24 24 624 0x0,
  dupChunk 18360 24 24 672 0x0,
  dupChunk 18384 24 24 720 0x0]
def group2 := [
  dupChunk 18408 24 24 768 0x0,
  dupChunk 18432 24 24 816 0x0,
  dupChunk 18456 24 24 864 0x0,
  dupChunk 18480 24 24 912 0x0,
  dupChunk 18504 24 24 960 0x0,
  dupChunk 18528 24 24 1008 0x0,
  dupChunk 18552 24 24 1056 0x0,
  dupChunk 18576 24 24 1104 0x0]
def group3 := [
  dupChunk 18600 24 24 1152 0x0,
  dupChunk 18624 24 24 1200 0x0,
  dupChunk 18648 24 24 1248 0x0,
  dupChunk 18672 24 24 1296 0x0,
  dupChunk 18696 24 24 1344 0x0,
  dupChunk 18720 24 24 1392 0x0,
  dupChunk 18744 24 24 1440 0x0,
  dupChunk 18768 24 24 1488 0x0]
def group4 := [
  dupChunk 18792 24 24 1536 0x0,
  dupChunk 18816 24 24 1584 0x0,
  dupChunk 18840 24 24 1632 0x0,
  dupChunk 18864 24 24 1680 0x0,
  dupChunk 18888 24 24 1728 0x0,
  dupChunk 18912 24 24 1776 0x0,
  dupChunk 18936 24 24 1824 0x0,
  dupChunk 18960 24 24 1872 0x0]
def group5 := [
  dupChunk 18984 24 24 1920 0x0,
  dupChunk 19008 24 24 1968 0x0,
  dupChunk 19032 24 24 2016 0x0,
  dupChunk 19056 24 24 2064 0x0,
  dupChunk 19080 24 24 2112 0x0,
  dupChunk 19104 24 24 2160 0xae7000,
  dupChunk 19128 24 24 2380 0x183800,
  dupChunk 19152 24 24 2486 0xce000a7000001ce0]
def group6 := [
  dupChunk 19176 24 24 2562 0xce,
  dupChunk 19200 24 24 2614 0x3380011c00093800016700,
  dupChunk 19224 24 24 2704 0x8e0008e0008e000670002380033800010e,
  dupChunk 19248 24 24 2774 0x0,
  dupChunk 19272 24 24 2822 0x0,
  dupChunk 19296 24 24 2870 0x0,
  dupChunk 19320 24 24 2918 0x0,
  dupChunk 19344 24 24 2966 0x0]
def group7 := [
  dupChunk 19368 24 24 3014 0x6700024e0000c1c00,
  dupChunk 19392 24 24 3128 0x438000ce00087000000ce00067,
  dupChunk 19416 24 24 3204 0xce00047000670002380008e,
  dupChunk 19440 24 24 3266 0x670003380014e00059c00,
  dupChunk 19464 24 24 3350 0x73800000670005380,
  dupChunk 19488 24 24 3422 0x30700000,
  dupChunk 19512 24 24 3516 0x8e000470006700003380019c000ce00039c,
  dupChunk 19536 24 24 3596 0x238003380011c0010e000938]
def group8 := [
  dupChunk 19560 24 24 3674 0x7380000,
  dupChunk 19584 24 24 3734 0x438000470008700019c00008e000ce000476,
  dupChunk 19608 24 24 3818 0xce0006700014e00021c0008700,
  dupChunk 19632 24 24 3894 0x670003380021c000670000ce0012700000ce,
  dupChunk 19656 24 24 3984 0x67000338000470003380011c00047000670,
  dupChunk 19680 24 24 4054 0x4380008e0008e000ce000011c0011c0011c0011c000ce000e7,
  dupChunk 19704 24 24 4140 0x19c000ce000a70000ce00029c3000047,
  dupChunk 19728 1751 24 4232 0x219fe0008e000ce0008700021c00047000238003380019c0008e0008e]
def group9 := [
  dupChunk 21480 47 24 8 0x0,
  dupChunk 21528 47 24 56 0x0,
  dupChunk 21576 47 24 104 0x0,
  dupChunk 21624 47 24 152 0x0,
  dupChunk 21672 47 24 200 0x0,
  dupChunk 21720 47 24 248 0x0,
  dupChunk 21768 47 24 296 0x0,
  dupChunk 21816 47 24 344 0x0]
def group10 := [
  dupChunk 21864 47 24 392 0x0,
  dupChunk 21912 47 24 440 0x0,
  dupChunk 21960 47 24 488 0x0,
  dupChunk 22008 47 24 536 0x0,
  dupChunk 22056 47 24 584 0x0,
  dupChunk 22104 47 24 632 0x0,
  dupChunk 22152 47 24 680 0x0,
  dupChunk 22200 47 24 728 0x0]
def group11 := [
  dupChunk 22248 47 24 776 0x0,
  dupChunk 22296 47 24 824 0x2bb4e0000,
  dupChunk 22344 47 24 6464 0x0,
  dupChunk 22392 47 24 6512 0x0,
  dupChunk 22440 47 24 6560 0x0,
  dupChunk 22488 47 24 6608 0x0,
  dupChunk 22536 47 24 6656 0x0,
  dupChunk 22584 47 24 6704 0x0]
def group12 := [
  dupChunk 22632 47 24 6752 0x0,
  dupChunk 22680 47 24 6800 0x0,
  dupChunk 22728 47 24 6848 0x0,
  dupChunk 22776 47 24 6896 0x0,
  dupChunk 22824 47 24 6944 0x0,
  dupChunk 22872 47 24 6992 0x0,
  dupChunk 22920 47 24 7040 0x0,
  dupChunk 22968 47 24 7088 0x0]
def group13 := [
  dupChunk 23016 47 24 7136 0x0,
  dupChunk 23064 47 24 7184 0x0,
  dupChunk 23112 47 24 7232 0x0,
  dupChunk 23160 907 24 7280 0xaaa984b38000,
  dupChunk 24068 47 24 19756 0x155555555555,
  dupChunk 24116 47 24 19780 0x155555555555,
  dupChunk 24164 47 24 19804 0x155555555555,
  dupChunk 24212 47 24 19828 0x155555555555]
def group14 := [
  dupChunk 24260 47 24 19852 0x155555555555,
  dupChunk 24308 47 24 19876 0x155555555555,
  dupChunk 24356 47 24 19900 0x155555555555,
  dupChunk 24404 47 24 19924 0x155555555555,
  dupChunk 24452 47 24 19948 0x155555555555,
  dupChunk 24500 47 24 19972 0x155555555555,
  dupChunk 24548 47 24 19996 0x155555555555,
  dupChunk 24596 47 24 20020 0x155555555555]
def group15 := [
  dupChunk 24644 47 24 20044 0x155555555555,
  dupChunk 24692 47 24 20068 0x155555555555,
  dupChunk 24740 47 24 20092 0x155555555555,
  dupChunk 24788 47 24 20116 0x155555555555,
  dupChunk 24836 47 24 20140 0x155555555555,
  dupChunk 24884 354 24 20164 0x2f380533801d9c00019cdcefd555555,
  dupChunk 25309 182 24 12435 0x48ece006a710ccf88711c8707c8711c8707c022b27000470092700067,
  dupChunk 25492 63 24 22341 0x5e09c5dffc2f18e2f13e05ea1c5e97c0efe390aaf885d9c85cfc85d9c85cfc]
def group16 := [
  dupChunk 25556 148 24 21517 0x2787e15a47000476000c29c0021c0021c0059c0149c001ce016c7000471781f,
  dupChunk 25704 64 24 22357 0x2687e2694e0008e2697e136670004700014e1379f137e709bef8276ce000ce2773e,
  dupChunk 25768 447 24 22375 0x11e9380239c2f20e004470006700023802a1c008ce02c43f133ff13427133ff,
  dupChunk 26216 147 24 21801 0x44ece44e7e012d43800b1c0011c8a3fc4584e457fe4584e457fe0,
  dupChunk 26363 53 24 13853 0xbeaf8bf2385f8fc5fa9c5f9fc3014e300fe301ce3017e301ce3017e184a71847f03dc8e447be22767,
  dupChunk 26416 141 24 21843 0x2c0ce600067001b038003380023800d38013380011c0274e000ce17d5f,
  dupChunk 26563 59 24 17793 0x471259f094338003380021c0011c0051c255be2574e095df895f3895df84c41c261fe131a7,
  dupChunk 26622 26 24 22699 0x8ccde248fe2494e248fe249ce0008e1251f]
def group17 := [
  dupChunk 26648 24 24 32 0x0,
  dupChunk 26672 24 24 80 0x0,
  dupChunk 26696 24 24 128 0x9c0e00000,
  dupChunk 26720 24 24 1422 0x0,
  dupChunk 26744 24 24 1470 0x0,
  dupChunk 26768 24 24 1518 0x0,
  dupChunk 26792 24 24 1566 0x82b3800,
  dupChunk 26816 24 24 5794 0x0]
def group18 := [
  dupChunk 26840 24 24 5842 0x0,
  dupChunk 26864 24 24 5890 0x0,
  dupChunk 26888 24 24 5938 0x400e,
  dupChunk 26912 24 24 6496 0x0,
  dupChunk 26936 24 24 6544 0x0,
  dupChunk 26960 24 24 6592 0x3bc38000,
  dupChunk 26984 24 24 8550 0x0,
  dupChunk 27008 24 24 8598 0x0]
def group19 := [
  dupChunk 27032 24 24 8646 0x0,
  dupChunk 27056 24 24 8694 0x1b50e0,
  dupChunk 27080 24 24 12236 0x0,
  dupChunk 27104 24 24 12284 0x0,
  dupChunk 27128 196 24 12332 0x1523380000,
  dupChunk 27324 24 24 23200 0x0,
  dupChunk 27348 24 24 23248 0x0,
  dupChunk 27372 24 24 23296 0x0]
def group20 := [
  dupChunk 27396 110 24 23344 0x2aaaaaa1c3be00,
  dupChunk 27506 24 24 19762 0x155555555555,
  dupChunk 27530 24 24 19786 0x155555555555,
  dupChunk 27554 24 24 19810 0x155555555555,
  dupChunk 27578 24 24 20457 0x155555555555,
  dupChunk 27602 24 24 20481 0x155555555555,
  dupChunk 27626 24 24 20505 0x155555555555,
  dupChunk 27650 196 24 20529 0x4449d555555]
def group21 := [
  dupChunk 27846 24 24 24932 0x0,
  dupChunk 27870 24 24 24980 0x0,
  dupChunk 27894 24 24 25028 0x0,
  dupChunk 27918 282 24 25076 0x15938,
  dupChunk 28200 24 24 25812 0x0,
  dupChunk 28224 24 24 25860 0x0,
  dupChunk 28248 368 24 25908 0xcaabe0000,
  dupChunk 28616 24 24 12 0x11a70000]
def group22 := [
  dupChunk 28640 24 24 340 0x1b538000,
  dupChunk 28664 24 24 1260 0x209c000,
  dupChunk 28688 24 24 1436 0x284e000,
  dupChunk 28712 24 24 1804 0x3a27000,
  dupChunk 28736 24 24 2780 0x46a3800,
  dupChunk 28760 24 24 5086 0x109c00,
  dupChunk 28784 24 24 5198 0x454e00,
  dupChunk 28808 24 24 5798 0x184700]
def group23 := [
  dupChunk 28832 24 24 6232 0x67380,
  dupChunk 28856 24 24 6484 0x469c0,
  dupChunk 28880 24 24 6812 0x7ece0,
  dupChunk 28904 24 24 7872 0x10470,
  dupChunk 28928 24 24 8178 0xaf38,
  dupChunk 28952 24 24 8574 0x521c,
  dupChunk 28976 24 24 8948 0x84e,
  dupChunk 29000 24 24 9060 0x9367]
def group24 := [
  dupChunk 29024 24 24 12200 0x611c00000,
  dupChunk 29048 24 24 12634 0xace00000,
  dupChunk 29072 24 24 12766 0x454700000,
  dupChunk 29096 24 24 13920 0x298380000,
  dupChunk 29120 162 24 15294 0x154b8a9c0000,
  dupChunk 29282 24 24 27153 0x5540101d55555555,
  dupChunk 29306 70 24 27240 0xfdff55555555,
  dupChunk 29376 24 24 23206 0x8d38000]
def group25 := [
  dupChunk 29400 47 24 23534 0x155543c11c000,
  dupChunk 29447 47 24 27415 0x5555477ffd555555,
  dupChunk 29494 24 24 19758 0x55555008d7555555,
  dupChunk 29518 24 24 19922 0x55555406d5d55555,
  dupChunk 29542 24 24 20382 0x5555550041755555,
  dupChunk 29566 24 24 20470 0x55555540285d5555,
  dupChunk 29590 24 24 20654 0x5555555012e75555,
  dupChunk 29614 70 24 20979 0x555555546859d555]
def group26 := [
  dupChunk 29684 24 24 27680 0x5555555500407555,
  dupChunk 29708 70 24 27767 0x2cafd55,
  dupChunk 29778 24 24 24948 0x11a70,
  dupChunk 29802 47 24 25276 0xaaaaaaaaa852838,
  dupChunk 29849 24 24 27942 0x5555555555004075,
  dupChunk 29873 208 24 28029 0x555555555540101d,
  dupChunk 30081 70 24 28116 0x927f,
  dupChunk 30151 47 24 26098 0x2131c00000]
def group27 := [
  dupChunk 30198 24 24 28267 0x40101d5555555555,
  dupChunk 30222 116 24 28354 0x5004075555555555,
  dupChunk 30338 116 24 28441 0x540101d555555555,
  dupChunk 30454 139 24 28528 0x5badf5bb075b9ff5ba276f81f555555555,
  dupChunk 30594 35 24 6 0x5a6df5a7075a63f5a667003670b557eb55ceb543eb548e0160e16d8fd6d99d6d67d6d71c0109c,
  dupChunk 30630 35 24 332 0x5723f572675721f57247023c70b2bbeb2c0eb2a7eb2ace013ce1680fd6819d67e7d67f1c0189c,
  dupChunk 30666 35 24 1190 0xacefeacf4eacefeacf4e00f4e15bd7d5be1d5bcfd5bd9c0099c2b8cfab8e3ab8bfab8d38,
  dupChunk 30702 35 24 1382 0x5677f567a75671f5674700c070ae4beae50eae47eae4ce0084e15dbfd5dc9d5da7d5db1c0081c]
def group28 := [
  dupChunk 30738 35 24 1702 0x55d1f55d4755cff55d27006270ac63eac68eac5beac60e004ce15947d5951d5937d5941c0079c,
  dupChunk 30774 35 24 1898 0xa5abea5b0ea5a3ea5a8e0164e14d57d4d61d4d4fd4d59c0a41c2ae3faae53aae2faae438,
  dupChunk 30810 35 24 2764 0x2898fa89a3a895fa8973809e385251f52547524bf524e7614987d4991d496fd4979c01e9c,
  dupChunk 30846 43 24 3244 0x98ce13eafd3eb9d3e87d3e91c0649c,
  dupChunk 30890 47 24 4908 0x1b9c00000,
  dupChunk 30938 47 24 5064 0x4a700003d8e0006470,
  dupChunk 30986 47 24 5772 0x5538000f1c00228e0004270,
  dupChunk 31034 47 24 6384 0x1b38002c1c00084e0003c70]
def group29 := [
  dupChunk 31082 47 24 6780 0xa61c0013ce0006270,
  dupChunk 31130 47 24 7742 0x153800329c0024ce0005670,
  dupChunk 31178 47 24 8406 0x1138003c9c00084e0007870,
  dupChunk 31226 47 24 8908 0x21ce0006470,
  dupChunk 31274 47 24 9322 0x19c9c00000,
  dupChunk 31322 47 24 11018 0x1ac70004738005f1c00,
  dupChunk 31370 47 24 12010 0x2a38003f1c00084e000b670,
  dupChunk 31418 47 24 12634 0x1e6700001f0e0007870]
def group30 := [
  dupChunk 31466 47 24 13530 0x563800379c002d0e0000670,
  dupChunk 31514 47 24 14330 0x1da7000a93800931c00,
  dupChunk 31562 47 24 15772 0xa93800829c0000ce0016e70,
  dupChunk 31610 323 24 17044 0x49d55001275540049d552f3770,
  dupChunk 31934 119 24 29209 0x85d55083ef5540049d550012755,
  dupChunk 32054 71 24 27187 0x49d5507fe75540085d55002b755,
  dupChunk 32126 71 24 29347 0x1b38002c1c00084e0180ef55,
  dupChunk 32198 75 24 23520 0x5a3b0084760060ec7035c0013ce0006270]
def group31 := [
  dupChunk 32278 139 24 31393 0x3bedb0a3d75541effd805a3b0084760060ec0421d80363b031df,
  dupChunk 32422 95 24 32059 0x550a9df6000bec49a1d55002175544913db,
  dupChunk 32518 53 24 29466 0x6057c605dc0161d5187bf187d71870f187270021754627fc6285c6243c6249cc6bbd8002fb0ba77,
  dupChunk 32571 36 24 26058 0x5dc7c5dcdc013dd517cef17d0717c3f17c570031754600bc6011c5fdfc5fe5c006dd51820f,
  dupChunk 32607 36 24 26064 0x1652f1654700137545987c598dc597bc5981d545997c599dc598bc5991c0479d5177cf,
  dupChunk 32643 36 24 26090 0x14b3c14b9c0085d51726f17287171ff1721700107545867c586dc5863c5869c00f5d51655f,
  dupChunk 32679 24 24 21823 0x16a2f16a4704f4f0504704fff0501704fcf04fe704dff04e1704dcf04de704d7f04d970506f056770562f05647055ff056170542f05447052df,
  dupChunk 32703 36 24 26418 0x166ef16707551675f167771672f1674700317545a7fc5a85c5a6bc5a71c004dd516a7f]
def group32 := [
  dupChunk 32739 36 24 26448 0x19c7c19cdc00f5d515cdf15cf715c8f15ca70039754573fc5745c5733c5739c0315d51671f,
  dupChunk 32775 30 24 22683 0x14553fc5545c5523c5529c01a1d51596f15987158ff1591706a5f06ac706a7f06a9706a4f06a670687f068970672f,
  dupChunk 32806 36 24 21155 0x1c700047019b380038e0008e036ff05bc705b7f05b9705b4f05b670597f059970594f05967058ff0591700757,
  dupChunk 32843 119 24 22763 0x8e003ce0008e000ce005be0008e0008e003ce002ce17dcf5540049d551acb7,
  dupChunk 32963 48 24 23605 0x2aace2aa9e2ab2e2aafe2b7ce2b79e2b92e2b8fe2b94e2b91e0042eaa87e4b80038e0008e0013f,
  dupChunk 33011 47 24 22251 0x10e0100e0010e03cdf00053803638008380b49c0014e00d8e0020e03bbf000670004700667602de7,
  dupChunk 33059 70 24 22331 0xaa0f02eaa8010baaa239ee000ce0010e0100e0010e02c47,
  dupChunk 33130 48 24 29719 0x10e0100e0010e0071f0005380363800838017fc0019c0011c0199d85c23d5500127]
def group33 := [
  dupChunk 33179 58 24 24051 0x1b38002c1c00084e0035d7,
  dupChunk 33238 95 24 25248 0x6c7000f380059c0010e002c707dd780fc7707937800627,
  dupChunk 33334 99 24 21721 0x2b75540085d5517f970fadfaaa3f0ae000e7,
  dupChunk 33434 71 24 28009 0x49d55001275541c81d550021755,
  dupChunk 33506 395 24 29922 0x49d55001275540049d550012755,
  dupChunk 33902 107 24 30014 0x1e65d55002175541e6bd550012755,
  dupChunk 34010 129 24 30083 0x1f3f3802ff9f0df8f9f1cf83fc003ce0016700043800b1c0024e1791f55,
  dupChunk 34139 82 24 8399 0x84e0435973dd9f1f4739f2ff85a8bd5554ca7]
def group34 := [
  dupChunk 34222 47 24 25858 0x23a1e04775c2279e00189c0006ce000b07,
  dupChunk 34270 133 24 21821 0xaa8fd0b80091c00b0e00089c0020e000e71516f80363b29ea7,
  dupChunk 34408 96 24 32989 0xf3df0f4070f3ef002175544b93d953138a80fca8c1c552fecab21c000ce2a71f,
  dupChunk 34504 47 24 28306 0x20042eaa897a7b221870004700047001e70004700067002df0f05f0f0a70f08f0f0d70f0bf0f2a70f28f,
  dupChunk 34552 111 24 28392 0x54321fdb6003bedb22de700071c0011c447bec4b11d5,
  dupChunk 34664 132 24 30247 0xc989cc907c0027e0008e0008e003ce0008e000ce005be0008e0008e003ce002ce1391f5540049d,
  dupChunk 34797 47 24 25341 0x3ce0008e000ce005be0008e0008e003ce002ce1063f5540049d554526731d1f,
  dupChunk 34845 86 24 26181 0xaa8010baaa7b86ea6e7e3cdce3592753f5f1e8470f45fb1e6c700047]
def group35 := [
  dupChunk 34944 120 24 30358 0xc0de9c0e0fc0041c0dd9cfc4fd55001275540049d55,
  dupChunk 35069 78 24 14265 0x1553b74700047039070391f00047039070373f606f4e0707ec0de9c0e0fd81bd381c1fb037a7,
  dupChunk 35165 43 24 14313 0x74bf874f3874e78750b874ff87833878278788b8787f87893878878010baaa676ee03be703aff0008703b47,
  dupChunk 35212 79 24 34201 0xbe97aaa2b74e000ce0010e0100e0010e24f3f648ece000a7006c7001071282fb,
  dupChunk 35296 111 24 34489 0xa80093aaa1fb5ed10b9c7357c43ace438fe2739f0035f64f30e2769f,
  dupChunk 35408 98 24 30523 0x825fc9869c9677c4030e0010e0afce0a9fe3847e1c2471c21f0247f800338002380333b021a385e53d,
  dupChunk 35507 73 24 17381 0x21c17c9c17dfd0f97d88853aaa6646e000ce0b4ce0b53e3803e3814e380fe08e7e4c40e4b2fe202e7,
  dupChunk 35585 77 24 16021 0x2380333b0374385c6bd5532747437df438270650749c5f43b4700047061470615f0004706147]
def group36 := [
  dupChunk 35663 71 24 26551 0x1a8ff21ce70705f60e04e0e0fec87a7ca3a1ca1afc431ce357fe1ac4760db4e0dbfe3587e21a674a97f21ba7,
  dupChunk 35734 27 24 24775 0x36380079c002ce000870016380049c8ccde351be3534e352fe0e0be51dce94d7e440ce213271a89f,
  dupChunk 35761 24 24 244 0x48e0058700044e0010700073800d1c0024e000e70017380039c,
  dupChunk 35785 24 24 604 0xa7001338000164700163800f1c000ce002e7,
  dupChunk 35809 24 24 1198 0xb380021c0058e001273000d380061c00a8e00127000738001a7,
  dupChunk 35833 24 24 1520 0xa70007380119c0024e001470002380049c004ce00167000e8e001e7,
  dupChunk 35857 24 24 1906 0x54e007a700093800d9c01163800001a7,
  dupChunk 35881 24 24 2760 0x5270009380169c00573800307000a380089c0094e00127]
def group37 := [
  dupChunk 35905 24 24 3348 0x22c70037380299c003d380089c00ace00d67,
  dupChunk 35929 24 24 4670 0x0,
  dupChunk 35953 24 24 4718 0x14e000a70005380029c0014e008c7000,
  dupChunk 35977 24 24 4944 0xce380049c00b0e0012700133800003a7,
  dupChunk 36001 24 24 5612 0x13380079c002ce000870016380049c0034e000c9c0014e003e7,
  dupChunk 36025 24 24 5948 0x9380099c00073800006070,
  dupChunk 36049 24 24 6154 0x21c004ce002470002380021c00d0e00127000a3800039c,
  dupChunk 36073 24 24 6434 0x12700073800b9c001ce001b1c003ce0016700043800b1c0024e00127]
def group38 := [
  dupChunk 36097 24 24 6800 0x194700163800f1c000ce002e70012380161c0011380041c001ce00347,
  dupChunk 36121 24 24 7626 0x2270003380069c0014e00327000002ce00067,
  dupChunk 36145 24 24 7814 0x9c70009380081c0074e000670021380019c0094e001c70009380049c,
  dupChunk 36169 24 24 8320 0xf380059c0010e002c70009380089c0020e001470014380029c0064e00207,
  dupChunk 36193 24 24 8668 0x47000b380011c002ce00019c003038000267,
  dupChunk 36217 24 24 8894 0x5380029c0014e000a70005380069c0071380049c00b0e001273,
  dupChunk 36241 24 24 9358 0x3a7,
  dupChunk 36265 24 24 9462 0x15b9c00000]
def group39 := [
  dupChunk 36289 24 24 10898 0xc9c009638001a70005380189c00,
  dupChunk 36313 24 24 11420 0x228e00039c000015380071c00c8e00127,
  dupChunk 36337 24 24 11934 0x79c002ce000870016380049c005ce006a70003ce004270,
  dupChunk 36361 24 24 12334 0xb380011c0010e000e700010e001a700010e0006c7,
  dupChunk 36385 24 24 12564 0x49c0025380071c0024e0012700008e000870008380019c,
  dupChunk 36409 24 24 12784 0xce001a70005380039c000738002c70004380041c0010e00707,
  dupChunk 36433 24 24 13070 0xce0016700073800d9c00b9380000067,
  dupChunk 36457 24 24 13578 0x1f1c00093800a9c014ce00127002c38006c7000f0e00067]
def group40 := [
  dupChunk 36481 24 24 14298 0x1a470000074e00069c0014e001e7,
  dupChunk 36505 24 24 14880 0x4c380041c000ce004e70024380201c0024e004a7005b380109c0024e003a7,
  dupChunk 36529 24 24 15772 0x2270007380189c000ce000b47000033800387,
  dupChunk 36553 24 24 16200 0x1e700093801d9c004a38004a7000f0e000670,
  dupChunk 36577 24 24 16748 0x184e000987000173800f9c0138e00101c,
  dupChunk 36601 196 24 17458 0xa70005380029c0014e000a70005380029c0014e3622700353802f9c,
  dupChunk 36797 24 24 31718 0x5380029c0014e000a70005380029c0014e000a70005380029c0014e000a7,
  dupChunk 36821 70 24 31862 0x975a0012eb40025d68004bad0009742aebc0014e000a7]
def group41 := [
  dupChunk 36891 48 24 29242 0x23a002ce8004ba2623e000a70005380029c0014e000a70547ba0012eb,
  dupChunk 36939 36 24 27187 0x9742b6bc0014e12b374003dd000b740011d0016740025d001374003dd000b7,
  dupChunk 36975 32 24 29334 0x36380079c002ce000870016380049c45fbe000a7056dba0012eb,
  dupChunk 37007 24 24 23440 0x2e70012380161c0011380041c001ce003470009380039c005ce000e7,
  dupChunk 37031 44 24 23844 0x5380029c0014e000a70005380029c0014e000a710283800b1c0078e00067,
  dupChunk 37075 52 24 32330 0x25d13a7f0005380029c0014e000a705c93a0012e85c3780029c0014e000a7,
  dupChunk 37127 40 24 27417 0x63e3e000a705f43a0012e85ee780029c0014e138774003dd000b740011d00167,
  dupChunk 37167 24 24 19749 0x1a740025d000774005dd000775400d9d000f74002dd0004740059d00097]
def group42 := [
  dupChunk 37191 24 24 19949 0x1402c9d0016740079d000374005dd00127400b1d50011740021d00077,
  dupChunk 37215 24 24 20313 0x3400a9d000974001dd5000d740015d001375555,
  dupChunk 37239 24 24 20437 0x974004dd000b75400e9d000f74002dd0004740059d0009740019d000d7,
  dupChunk 37263 24 24 20627 0xaaaaa001ae8002ba000ee8011ba0012e80053a,
  dupChunk 37287 24 24 20725 0x140061d000a740045d0025740025d000d740095d0009740045d5009d7,
  dupChunk 37311 24 24 21069 0x307540095d0011740061d003c754005dd0009740071d500327,
  dupChunk 37335 86 24 21380 0xd000974334fc0014e000a70005380029c0014e000a7000538b23dd00207,
  dupChunk 37421 36 24 29646 0x5285d000f74002dd0004740059d0009745307c0014e000a70005383351d00097]
def group43 := [
  dupChunk 37457 44 24 33014 0x2956e8007ba0016e80023a002ce8004ba2997e000a70005380029c0014e000a7,
  dupChunk 37501 38 24 33110 0x21c0058e001271026f80029c0014e000a706a23a0012eb40025d0d43f,
  dupChunk 37539 24 24 24990 0x2270008380039c0068e0012700073800b9c001ce001b1c003ce00167,
  dupChunk 37563 44 24 25384 0xa70005380029c0014e1da0700163800f1c000ce002e70012380161c,
  dupChunk 37607 40 24 33314 0x4740059d000974558fc0014e0def740025d0de3f0005380029c0014e000a7,
  dupChunk 37647 36 24 27961 0x974382bc0014e150574003dd000b740011d0016740025d001374003dd000b7,
  dupChunk 37683 36 24 29886 0xa706efba0012eb40025d68004bad000975a0012eb,
  dupChunk 37719 24 24 33566 0x5380029c0014e000a70005380029c0014e000a70005380029c0014e000a7]
def group44 := [
  dupChunk 37743 242 24 33710 0x5380029c0014e000a70005380029c0014e000a70005380029c0014e000a7,
  dupChunk 37985 72 24 33854 0x5bafc0014e000a70005383c95d000975a0012e8792780029c0014e000a7,
  dupChunk 38057 32 24 28095 0x29c0014e000a707abba0012e87a5f85b2dd000f74002dd0004740059d00097,
  dupChunk 38089 84 24 34058 0x14e000a707e83a0012e87e2780029c0014e000a70005380029c0014e000a7,
  dupChunk 38173 30 24 34190 0x12700073800b9c001ce001b1c003ce0016700043800b1c0024e20e1f,
  dupChunk 38203 36 24 26120 0x1e34700163800f1c000ce002e70012380161c0011380041c001ce00347,
  dupChunk 38239 46 24 34274 0x20f6e8004ba20dfe000a70005380029c0014e000a70005380029c0014e000a7,
  dupChunk 38285 38 24 34406 0xf74002dd0004740059d000974610fc0014e000a70005380029c0014e000a7]
def group45 := [
  dupChunk 38323 36 24 28333 0x14e000a70005385ff5d000f74002dd0004740059d0009746077c0014e18237,
  dupChunk 38359 44 24 34598 0x29c0014e000a70899ba0012eb40025d1132f0005380029c0014e000a7,
  dupChunk 38403 102 24 34718 0x29c232ae8004bad0009744653c0014e000a70005380029c0014e000a7,
  dupChunk 38505 64 24 34838 0x3236e8007ba0016e80023a002ce8004ba3277e000a70005380029c0014e000a7,
  dupChunk 38569 80 24 34934 0xa700053847e5d000975a0012e88fc780029c0014e11eb740025d11dff,
  dupChunk 38649 138 24 35042 0x14e000a709333a0012e892d780029c0014e000a70005380029c0014e000a7,
  dupChunk 38787 46 24 35174 0x2561e000a70005380029c0014e19d974003dd000b740011d0016740025d19f9f,
  dupChunk 38833 78 24 30474 0x12e8988f80029c0014e000a70005380029c0014e000a70005384af1d00097]
def group46 := [
  dupChunk 38911 80 24 30507 0xa70005380029c0014e000a70005380029c0014e000a709893a0012eb,
  dupChunk 38991 94 24 35522 0x5384ef1d0009744ec3c0014e000a70005380029c0014e137f740025d1373f,
  dupChunk 39085 124 24 35642 0x167000870008700047000a7000678b99f0005380029c0014e000a70005380029c0014e000a7,
  dupChunk 39210 47 24 60 0x47000e70001d3800538005380019c0019c0049c000ce000ce000a700067000470006700067,
  dupChunk 39258 47 24 254 0x11c0019c0061c0019c0029c000ce0020e0014e001a7000870008700047000a70006700067000a76003ce000ce000ce,
  dupChunk 39306 47 24 482 0x870006700107000b380051c0021c0041c0069c0019c0021c0061c0019c0029c0078e0,
  dupChunk 39354 47 24 758 0x184e001ce002ce00147000e700087,
  dupChunk 39402 47 24 1066 0x39c0019c0019c0019c0039c00020e0008e0008e0008e0008e0008e0060e0]
def group47 := [
  dupChunk 39450 47 24 1224 0x3380093800016700014e0010e0010e0008e0014e000ce000ce0008700047,
  dupChunk 39498 47 24 1358 0x67000470006700067000b380043800438002380053800338002380023800338003380011c0029c0019c0021c00067,
  dupChunk 39546 47 24 1510 0x3380021c0011c0049c0001d3800538005380019c0019c0049c000ce000ce,
  dupChunk 39594 47 24 1690 0x870008700047000a7000670006700023800338002380033800238005380033800438000ce00087000670006700067,
  dupChunk 39642 47 24 1830 0x8e0008e0008e0008e0008e000ce000e7000670006700067000670004380029c000b38,
  dupChunk 39690 47 24 1968 0x6d9c00000,
  dupChunk 39738 47 24 2452 0x94e000019c0011c0029c0019c0049c0034e0008700047003270,
  dupChunk 39786 47 24 2686 0x4380011c0019c0008ec00059c0021c0021c0011c0029c0019c0039c0059c000ce0034e]
def group48 := [
  dupChunk 39834 47 24 2864 0x8700047000670003380029c3000670004380033800338004380008e0010e,
  dupChunk 39882 47 24 2978 0x1d380019c0011c0029c0019c0069c0020e0022700021c0011c0069c00fce0,
  dupChunk 39930 47 24 3342 0x10e0002380023800538003380093801938007380033800d380239c00034e0008700047,
  dupChunk 39978 47 24 3692 0x1ce000ce004ce0032700093800a9c0004380023801438004070,
  dupChunk 40026 47 24 4004 0xb9c0079c00c9c0054e000f38000ce0024e0064e00147,
  dupChunk 40074 47 24 4326 0x0,
  dupChunk 40122 47 24 4374 0x0,
  dupChunk 40170 47 24 4422 0x0]
def group49 := [
  dupChunk 40218 47 24 4470 0x47000470004700047000470004700047000470004700047000470004700047000470004700047000470004700ae70,
  dupChunk 40266 47 24 4728 0x327000470004700047,
  dupChunk 40314 47 24 4830 0x238002380073800079c0019c0019c0019c0019c0019c0019c0019c0019c0019c0019c0019c00c1c,
  dupChunk 40362 47 24 5014 0x244e0010e0010e0008e0014e000ce0094e0010e0010e0008e0014e000ce001ce0001070004700047,
  dupChunk 40410 47 24 5504 0x67000b380043800438002380053800338005380041c0011c0039c003ce000ce000ce000ce003ce002070004700667,
  dupChunk 40458 47 24 5842 0xe9c0011c0011c0011d800538005380019c0019c0049c000ce000ce000a70006700047,
  dupChunk 40506 47 24 6024 0x11c0029c0019c0049c00004380023800838002380023800238002380023800b38,
  dupChunk 40554 47 24 6156 0x24e00127000670004700067002670019380043800438002380053800338004380014e0008e0008e000ce00087]
def group50 := [
  dupChunk 40602 47 24 6388 0x49c000ce000ce000a700067000470006700067000b3800438004380023800538003380033800738002380033b00167,
  dupChunk 40650 47 24 6584 0x11c0029c0019c0019c0029d800f3800338003380021c0011c0039c00074e0014e0014e00067,
  dupChunk 40698 47 24 6806 0x18700067000a7001e3800021c0011c0019c0061c0019c0029c000ce0020e0014e001a700087,
  dupChunk 40746 47 24 7054 0xda7000e700167000a38007380043800b380021c0019c0041c002ce001470008700107001a700067,
  dupChunk 40794 47 24 7516 0x11c0011c0061c0021c0121c0000,
  dupChunk 40842 47 24 7668 0x14e0008e0024e00107000870006700073800338003380033800b380001070004700047,
  dupChunk 40890 47 24 7828 0x14e000ce0030e00033801e38004380093800c1c0021c0051c00347000e7000870008700047000a70006700087,
  dupChunk 40938 47 24 8160 0x14e000ce0020e0012700127000a760020e00187000670006700107001e7000676002ce004ce006670008700087]
def group51 := [
  dupChunk 40986 47 24 8554 0x238002380023b000a7000a700033800338009380019c0019c0014e000ce0008e000ce000ce001670008700087,
  dupChunk 41034 47 24 8776 0xce000a70006700067000a700010e0008e0010e0008e002ce00,
  dupChunk 41082 47 24 8892 0x14e0010700047001e700160e0010e0010e0008e0014e000ce0094e0010e0010e0008e0014e000ce000ce00067,
  dupChunk 41130 47 24 9302 0x8e0008e0008e0008e0008e0008e001ce0001e700067000670006700067000670006700067000670006700067,
  dupChunk 41178 47 24 9444 0x327000470004700047000470004700047000470004700047000470004700047000470004700047,
  dupChunk 41226 47 24 9570 0x0,
  dupChunk 41274 47 24 9618 0x0,
  dupChunk 41322 47 24 9666 0x0]
def group52 := [
  dupChunk 41370 47 24 9714 0x24e0006700067000538003380023800338003380059c0021c0021c0011c0029c0019c0,
  dupChunk 41418 47 24 9858 0x11c0029c0019c0019c0029d800f3800338003380021c0011c0039c00074e0014e0014e00067,
  dupChunk 41466 47 24 10080 0x18700067000a7001e3800021c0011c0019c0061c0019c0029c000ce0020e0014e001a700087,
  dupChunk 41514 47 24 10328 0xc27000e700167000a38007380043800b380021c0019c0041c002ce001470008700107001a700067,
  dupChunk 41562 47 24 10766 0x0,
  dupChunk 41610 47 24 10814 0x8e0008e0008e0008e0008e0060e0000,
  dupChunk 41658 47 24 10932 0x41c0011c0011c0011c0011c0011c0,
  dupChunk 41706 47 24 11016 0x21c0011c0049c001ce003c700067000670006700ae700010e0008e000ce000e7000670006700067]
def group53 := [
  dupChunk 41754 47 24 11378 0x11c0011c0011c0011d800d380033b00127001c7001c380043800438002380053800338005380014700047,
  dupChunk 41802 47 24 11634 0x2ce00029c0021c0021c0011c0029c0019c00007c70004700107,
  dupChunk 41850 47 24 11874 0x29c0019c0049c0011c0011c0079c000,
  dupChunk 41898 47 24 11986 0x538009380011c0008e00227000670016730004700087001270006760,
  dupChunk 41946 47 24 12184 0xce000ce0024e0006700067000538003380023800338003380059c0021c0021c0011c0029c0019c0021c0008e,
  dupChunk 41994 47 24 12340 0x87000470004700067600010e0008e0014e0008e0008e001ce0003a7000a7000a7,
  dupChunk 42042 47 24 12516 0xce0010e0004380023800338002380033800438000ce0010e0008e000ce000a70006700067000470006700067,
  dupChunk 42090 47 24 12648 0x93800538009380053800838009ce0010e0010e0008e0014e000ce0008ec003c7000e7000870008700047]
def group54 := [
  dupChunk 42138 47 24 12962 0x4700047000470004700047000870008700067000738003380033800338003380021c0011c0019c0010e0008e0020e,
  dupChunk 42186 47 24 13120 0x69c00000,
  dupChunk 42234 47 24 13196 0x3a7000a7000a700033800338009380019c0019c0014e000ce0008e000ce000ce00167000870008700047000a7,
  dupChunk 42282 47 24 13412 0x3380021c0011c000a7000470012700001ce0,
  dupChunk 42330 47 24 13514 0x19c001ce6000ce000ce0034e0007380043800438003380029c0019c0029c0019c0019c0008e,
  dupChunk 42378 47 24 13678 0x11c0029c0021c0019c002ce000a7000476000ce001a700067003070004380023800438001ce,
  dupChunk 42426 47 24 13892 0x10e0008e0008e0014e000ce0014e0044e00d8e002a7000870008700047000a70006760008e0008e,
  dupChunk 42474 47 24 14188 0x53800016700014e0010e0010e0008e0014e000ce0]
def group55 := [
  dupChunk 42522 47 24 14302 0x338003380033800043800238003380039c0019c0019c0019c0019c000438,
  dupChunk 42570 47 24 14420 0x20e0008e0008e0008e0008e0008e0000838002380023800238002380023800338,
  dupChunk 42618 47 24 14520 0x0,
  dupChunk 42666 47 24 14568 0x6e380000,
  dupChunk 42714 47 24 14834 0x33800538000e700010e0008e0004380023800d380,
  dupChunk 42762 47 24 14954 0xe7000014e0014e000ce0010e000ce0024e000ce002ce0006700047,
  dupChunk 42810 47 24 15090 0x10e0010e0008e0014e000ce001ce0020700047180019c0049c0006700151c,
  dupChunk 42858 47 24 15380 0x64e0008e0008e0010e0008e0048e0020e000ce0070e0010e0008e00ace0024e0010e0028e0078e0030e0064e006ce]
def group56 := [
  dupChunk 42906 47 24 15906 0x470007380019c000059c0021c0021c0011c0029c0019c,
  dupChunk 42954 47 24 16018 0x4700043818003380038e0010e0008e0008e0008e00067,
  dupChunk 43002 47 24 16130 0x670001470006700067000a700049c0021c0011c0011c0029c0024e000ce0014e000ce001ce,
  dupChunk 43050 47 24 16304 0x4700039c0011c0029c000338003070004760008e000ce0,
  dupChunk 43098 47 24 16450 0x28e0008e0020e00101c0000ce00,
  dupChunk 43146 47 24 16598 0x6700019c0011c0029c0019c0049c000538001a7000670000a700067,
  dupChunk 43194 47 24 16740 0xe700010e0008e0004380023800538003ce00019c0010e0008e0008e,
  dupChunk 43242 47 24 16866 0x1a70004380019c000ce001ce00121c00]
def group57 := [
  dupChunk 43290 47 24 17042 0x127000470004700167000a7000338000ce000ce0014e0008e0048e000ce0028e00147000470004700107001a700067,
  dupChunk 43338 47 24 17296 0x19c001ce0008e0044e00023800238003870000670001e7,
  dupChunk 43386 47 24 17486 0xa7001a70002380071c000d380019c0040e00023800338000a7,
  dupChunk 43434 47 24 17674 0xa9c0008e000ce000e380049d80079c300020e,
  dupChunk 43482 47 24 17872 0x9180e00187001038002670004700047,
  dupChunk 43530 47 24 36634 0x0,
  dupChunk 43578 47 24 36682 0x0,
  dupChunk 43626 47 24 36730 0x0]
def group58 := [
  dupChunk 43674 219 24 36778 0x670006700067000670006700067000670006700067000670006700067000670006700067000670006700067000670006700067000671425f,
  dupChunk 43894 93 24 31758 0x1348700067000670006700067000670006700067000670006700067000670006700067000670006700067000670006700067000670006700067,
  dupChunk 43988 93 24 36828 0x6e3c65e00000,
  dupChunk 44082 47 24 29147 0x370005700047000470002b8001b8002b800238002380015c000dc0015c0011c0011c000ae0006e000ae0008e0008e,
  dupChunk 44130 83 24 29239 0x3380033800338003380033800338003389a4f807721c0011c0011c000ae0006e000ae0008e0008e,
  dupChunk 44214 71 24 32016 0x2000ae0006e00037000374002dc0011c0011c000ae0006e4c6be013167000670006700067,
  dupChunk 44286 111 24 27198 0xdd00057000370001b8001ba0016e0008e0008e00057000370006700057000574000dc000dc0025d00037,
  dupChunk 44398 483 24 27287 0x8e0008e00057000371ddef097f38003380033800338984f825aa700057000574000dc000dc0025d]
def group59 := [
  dupChunk 44882 103 24 29346 0x6700067000b380043800438002380053800339af2f84b89c0019c0019c0019c4bb7c3b80e0008e0008e0005700037,
  dupChunk 44986 47 24 23268 0xce0008700047000e70001d3800538005380019c0019c0049c000ce000ce000a700067,
  dupChunk 45034 47 24 23460 0x10e0008e000ce0030e000ce0014e0006700107000a7000d380043800438002380053800338003380053b001e7,
  dupChunk 45082 47 24 23680 0x39c0021c0059c0010e000ce0020e00167000a38004380083800d38003380043800c38003380053800f1c,
  dupChunk 45130 110 24 23992 0xc4f8bc002548e000ce000ce000ce000ce000ce000ce000ce4014e001ce002ce,
  dupChunk 45241 62 24 31997 0x24d0e000ce000ce000ce000ce000ce000ce000ce000ce000ce000ce000ce000ce000ce000ce000ce01eeedb,
  dupChunk 45304 62 24 37090 0x1368f092f38003380033800338934f8efab800238002380015c000dc28ffdb6d89fe78,
  dupChunk 45367 54 24 32153 0x6e00037000374002dc0011c0011c000ae0006e2521ec4dbbc12447000670006700067000670006701037]
def group60 := [
  dupChunk 45422 142 24 27452 0x128ef091338003380033800338015b892e7891c380033891cf896c9c0015c0015d0003700037000974000dc000dd,
  dupChunk 45565 90 24 32411 0xae0006e63f5ec4863c4849c0019c0013c483bc4869c0019c486fc77f5c0011c0011c000ae0006e1753edb,
  dupChunk 45656 47 24 19762 0xaa003ae000ae000ae8001b8001b8004ba0006e0006e8002b8001b8000dc000dd000b700047,
  dupChunk 45704 47 24 19862 0x37000574000dc0021c0015d000d700047000470002b8001b8001b8002b800338007b8001b8001ba0008e00077,
  dupChunk 45752 47 24 19980 0x874002dd000a70004700087000d7000370004760006e000ae800f3aaa0008e00037,
  dupChunk 45800 47 24 20111 0x15555550061700077000b740029c001dc0011c002dd00047,
  dupChunk 45848 47 24 20278 0x1b8001b8003baaa0010e0001875555,
  dupChunk 45896 47 24 20349 0x555000b7540015c0011c0011c000ae0006e0006e800238000dd00077]
def group61 := [
  dupChunk 45944 47 24 20414 0xdd000b700047000470002b8001b80006e0006e80015c000dc0011d4000dd0003700097,
  dupChunk 45992 47 24 20493 0x12eaaa800eb8002b8002ba0006e0006e0012e8001b8001ba000ae0006e,
  dupChunk 46040 47 24 20588 0x2b8001b8001ba000370001b80015c000dc0011d4000dd000470003700037000374000dd,
  dupChunk 46088 47 24 20650 0xdd000770003700037000370003740011d0005754002dd5000570004700047,
  dupChunk 46136 47 24 20720 0x155555555540021c,
  dupChunk 46184 47 24 20753 0x554000dc000ae0006e000ae8003ba0008e000d755401b9d,
  dupChunk 46232 47 24 20921 0x374000ceaa0016e0008e0008e000570003700047000674000dc001dd4004dd,
  dupChunk 46280 47 24 21011 0x1ba0006e8002baa000ce0006e800238001b8001b80023a80011d40011d]
def group62 := [
  dupChunk 46328 47 24 21068 0xae0006e000ee8002ba0012ea0008e0007740081d55500047,
  dupChunk 46376 47 24 21163 0xae0006e000ae001ae0008e0006e000ee80123aaa000ee8002380015c003dd,
  dupChunk 46424 47 24 21285 0x8006ba000ae8005baa0008e000b7540045d54000dc0011d,
  dupChunk 46472 243 24 21379 0xf819c0021c0035d000b750008750003700057000d740019d0004700037,
  dupChunk 46716 141 24 37350 0x67000670006700067000670006711d1f0000,
  dupChunk 46858 79 24 32862 0x5700047000470002b8001b8f37f80118a70006700067000670006700067000670006700067,
  dupChunk 46938 103 24 29648 0x8e00057000372631f08b5380033800338003388baf845e9c0019c0019c0019c4617c3ca2e0008e0008e00057,
  dupChunk 47042 117 24 27682 0x8aaf822b0e000ce2928e000ae000ae8001b8001b8004ba0006e0006e8002b8001b8000dc000dd000b7]
def group63 := [
  dupChunk 47160 195 24 33030 0xdc000dd000b700047000470002b8001b9301f82260e000ce000ce000ce000ce000ce228be114a70006700067,
  dupChunk 47356 203 24 27788 0x47000470002b8001b8f35f88923800338892f89709c0015c0015d0003700037000974000dc000dd0005700037,
  dupChunk 47584 153 24 37508 0x23800538003398a4f843d9c0019c0019c0019c4407c4421c0019c4427c221ce000ce1a7ae0008e0008e00057000371e5af,
  dupChunk 47738 47 24 24940 0x3a7000a7000a700033800338009380019c0019c0014e000ce0008e000ce000ce0016700087,
  dupChunk 47786 47 24 25140 0x19c0029c000ce0020e0014e001a7000870008700047000a70006700067000a76003ce000ce000ce0008700047000e7,
  dupChunk 47834 47 24 25376 0x107000b380051c0021c0041c0069c0019c0021c0061c0019c0029c0078e0000870004700067,
  dupChunk 47882 101 24 25638 0x42e1c0019c0019c0019c0019c0019c0019c0019c7569c0039c0059c0028e001ce0010e002ce00087,
  dupChunk 47984 64 24 37598 0x1bac7810a47000670006700067000670006700067000672697701bb278]
def group64 := [
  dupChunk 48052 61 24 33360 0x47000470002b8001b889ab9b94784229c0019c0019c0019c9a6dcdcc3c3cf8e0008e0008e00057000370de7f00067,
  dupChunk 48114 111 24 27951 0x2dc0011c0011c000ae0006e000ce000ae000ae8001b8001b8004ba0006e0006e8002b8001b8000dc000dd,
  dupChunk 48226 241 24 28038 0x19c0019c0019c41d7c12b438002b8002ba0006e0006e0012e8001b8001ba000ae0006e0003700037,
  dupChunk 48480 55 24 37676 0x57000370005700047000470002b8001b8002b800238002380015c000dc0015c0011c0011c000ae0006e3cf5e,
  dupChunk 48536 83 24 29958 0x3380033800338820f807841c0011c0011c000ae0006e000ae0008e0008e00057000370005700047,
  dupChunk 48620 47 24 33576 0x6700067000670006700067000670006700067000670006700067000670006700067000670006700067000670006700067000670006700067,
  dupChunk 48668 93 24 33720 0xf6470006700067000670006700067000670006700067000670006700067000670006700067000670006700067,
  dupChunk 48762 47 24 37774 0x0]
def group65 := [
  dupChunk 48810 47 24 37822 0x0,
  dupChunk 48858 47 24 37870 0x0,
  dupChunk 48906 48 24 37918 0x45d0780,
  dupChunk 48955 47 24 2219 0x0,
  dupChunk 49003 47 24 2267 0x0,
  dupChunk 49051 47 24 2315 0x60e00000,
  dupChunk 49099 47 24 2409 0x1a700000,
  dupChunk 49147 47 24 2481 0x80e000670005380019c000d3800039c]
def group66 := [
  dupChunk 49195 47 24 2643 0x338002380041c00087000338005380001270,
  dupChunk 49243 47 24 2749 0x11870004700047,
  dupChunk 49291 47 24 3079 0x21c000ce000d380019c000ce000a7000024e,
  dupChunk 49339 47 24 3201 0x438000a700001a380019c0011c000ce0010e000ce,
  dupChunk 49387 47 24 3333 0xc1c00034e0006700034e00067,
  dupChunk 49435 47 24 3483 0x3380029c0001ce000,
  dupChunk 49483 47 24 3559 0x42700047000338003380010e000049c0019c0011c001ce,
  dupChunk 49531 47 24 3721 0x1c700029c0011c00087000738002380019c0011c00039c]
def group67 := [
  dupChunk 49579 47 24 3849 0xa70003380001270005380019c0014e00029c,
  dupChunk 49627 47 24 3953 0xe70003380029c0019c000ce0010e0008e000e70003380019c00087,
  dupChunk 49675 47 24 4067 0x5383000a700021c0011c0011c0024e0008e0008e0008e000ce00067,
  dupChunk 49723 47 24 4189 0x4380010e000ce0008e0006700033800238003380019c000ce0006700014e,
  dupChunk 49771 47 24 4289 0x2b9c0011c0011c000ce,
  dupChunk 49819 47 24 4517 0x0,
  dupChunk 49867 47 24 4565 0x0,
  dupChunk 49915 46 24 4613 0x4101b80000]
def group68 := [
  dupChunk 49962 48 24 37942 0x20743c0000,
  dupChunk 50011 47 24 4755 0x60e0000,
  dupChunk 50059 46 24 4849 0x670006700067000670006700067711370000,
  dupChunk 50106 60 24 33870 0xe7001022de01002700067000670006700067,
  dupChunk 50167 46 24 4993 0x30bc3800039c101b5e080eb70,
  dupChunk 50214 64 24 30016 0x1ff7bc07fd38003380033800338802f87c89c0011c0011c000ae0006e000ae0008e0008e00057,
  dupChunk 50279 47 24 5309 0x0,
  dupChunk 50327 47 24 5357 0x0]
def group69 := [
  dupChunk 50375 47 24 5405 0x0,
  dupChunk 50423 47 24 5453 0xe1c00000,
  dupChunk 50471 47 24 5555 0x0,
  dupChunk 50519 46 24 5603 0x6700067000676e737000024e01fa7bcfd66e,
  dupChunk 50570 47 24 38048 0x37573570005387e2ef3f1db8000a700fcade,
  dupChunk 50618 119 24 28102 0x7f4f89a99c0015c0015d0003700037000974000dc000dd00057000370001b8001ba0016e0008e0008e,
  dupChunk 50738 113 24 34002 0xce000ce000ce000ce000ce000ce000ce000ce000ce000ce000ce000ce000ce000ce1fb7e3e58e0008e0008e00057000371f37f0fe87,
  dupChunk 50852 168 24 34110 0xfb39e000f947]
def group70 := [
  dupChunk 51021 47 24 5985 0x2ce000,
  dupChunk 51068 60 24 38118 0x24e000a703e9b780,
  dupChunk 51128 74 24 34116 0x871f373c7ce77000339f3bbcf9eee0008e7cfaf0f9a70006700067000670006700067,
  dupChunk 51203 73 24 6201 0x1f28bc1f18e000ce000ce000ce1f2fe3ec2e0008e0008e00057000375d607,
  dupChunk 51277 55 24 6277 0x3e2679f15dc0011df163df17dc00002ce0,
  dupChunk 51333 59 24 6359 0xf7f5ef806e0008ef809ef816e000438002387c1ef0f8c7000676c9f706,
  dupChunk 51393 46 24 6445 0xa700033800338009380019c0019c0014e000ce0008e000ce000ce00167000870008700047000a7000674b79700067,
  dupChunk 51440 47 24 25932 0x34e0010e0010e0008e0014e000ce000ce0014ec0079c0019c0019c0010e0008e001ce0003a7]
def group71 := [
  dupChunk 51488 47 24 26172 0x83800d38003380043800c38003380053800f1c00010e0008e000ce0030e000ce0014e0006700107,
  dupChunk 51536 100 24 26430 0x4947e2925e02d607000e700167000a38007380043800b380021c0019c0041c002ce00147,
  dupChunk 51637 62 24 23591 0x5376e720de1ea4e000ce53a6e2487f14a0f00f52700067000670006700067000670006700067000670006729b97,
  dupChunk 51700 61 24 34350 0x67294373868f0fcc3800238002380015c000dc41cfc0019ca56dce23bc3ce9c0019ca5d5c7165e0f4070006700067,
  dupChunk 51762 62 24 34416 0x6f65e077838003380033800338003380033947fb9c02787863800338273b921d38e0c3c0f107000670006700067,
  dupChunk 51825 48 24 33191 0x15c0015d0003700037000974000dc000dd00057000370001b8001ba0016e0008e0008e0005700037133cf,
  dupChunk 51878 113 24 34512 0x1000370003740015c000dc0006e0006e8005b800238002380015c000dc6087c0019c3b77c0ee0700067,
  dupChunk 51992 157 24 28415 0x1d5ce000ce000ce000ce09c2ec139bc0019c0019c0019c121dd89b0782732ec4c55c0015c0015d0003700037]
def group72 := [
  dupChunk 52150 71 24 38362 0xae0006e1d1fec451bc1d24e000ce000ce000ce0536ec4513c1d44e000ce000ce000ce0962ec4dabc,
  dupChunk 52222 67 24 30253 0x19c0019c0019c0019c0019c0019c0019c0019c0019c0019c0019c0019c3a07c3f58e0008e0008e0005700037000570004700047,
  dupChunk 52290 67 24 34758 0xe3a70006700067,
  dupChunk 52358 48 24 38454 0xf34de,
  dupChunk 52407 47 24 7357 0x0,
  dupChunk 52455 47 24 7405 0x0,
  dupChunk 52503 47 24 7453 0x0,
  dupChunk 52551 47 24 7501 0x2438]
def group73 := [
  dupChunk 52599 47 24 7619 0x1a700f0dde01e1cdc,
  dupChunk 52647 53 24 7691 0xefd5e77fb70003387806f07323800338003380033b4d4b8000167,
  dupChunk 52701 50 24 7787 0x8e0008e00057000370005700047000470002b8001babdb380021c77caf3be9b80049c,
  dupChunk 52756 70 24 38498 0x3bc9781c8ce000ce000ce000ce000ce000ce1cb7e,
  dupChunk 52827 46 24 7927 0x1dc45c0024e01dcc3ceeb2e00020e0,
  dupChunk 52874 52 24 38520 0x3b32783909c0019c0019c0019da185c001870006700edbde,
  dupChunk 52927 47 24 8229 0x0,
  dupChunk 52975 46 24 8277 0x3380033b3d2b80010e000671d7fbcec0ee0000167]
def group74 := [
  dupChunk 53022 54 24 34902 0x180eb49e75bb700014e00067075d8f0e367,
  dupChunk 53077 46 24 8455 0x16e0008e0008e00057000374dc17000838002380014e3ab479d5d5c0029ceafdeeb12e,
  dupChunk 53124 223 24 28468 0x57000372013f0e307000670e31f139f38002b8002ba0006e0006e0012e8001b8001ba000ae0006e0003700037,
  dupChunk 53348 58 24 30368 0xe969e000e1870006700067000670e23f200870004700047,
  dupChunk 53407 47 24 8735 0x16700000,
  dupChunk 53455 49 24 8803 0x3a1c7838a9c0019d9835c0005380029ce8ade1d16dc0,
  dupChunk 53505 54 24 8875 0x8039c0011c0011c000ae0006e000ae0008e0008e000570003753e470003380033ba0f79d08dc000ce,
  dupChunk 53564 52 24 35016 0x89c003984780e127000670006700067]
def group75 := [
  dupChunk 53616 59 24 38644 0x6f138003380033800338003380033800338003380033800338003380033b248b80039ce571e,
  dupChunk 53677 46 24 9369 0x72497000073800,
  dupChunk 53724 48 24 38684 0x7216f0000,
  dupChunk 53773 47 24 9523 0x20538000,
  dupChunk 53821 47 24 10603 0x0,
  dupChunk 53869 47 24 10651 0x0,
  dupChunk 53917 47 24 10699 0x0,
  dupChunk 53965 47 24 10747 0xbce0]
def group76 := [
  dupChunk 54013 47 24 10887 0xd3800099c0d93de06caf70,
  dupChunk 54061 51 24 11007 0x7e39b06bcd846e000670d85de0e1470006700067000675e2170,
  dupChunk 54113 55 24 11325 0x3549783841c0019c3847c81c5c0011c0011c000ae0006e9484e00127000b39abb3cd5eae00227,
  dupChunk 54169 47 24 11477 0x6a46f6a57700008e0010700003380,
  dupChunk 54217 49 24 11565 0x69eef00d41ee0004381a88bc3831c0019d709dc,
  dupChunk 54267 47 24 11661 0x307000,
  dupChunk 54315 47 24 11755 0x2e70000263800,
  dupChunk 54363 46 24 11921 0x33ad3eb80024e000a718346978d1c2e0]
def group77 := [
  dupChunk 54412 48 24 38788 0x93800338000670001538d0e9e687f7000338688af,
  dupChunk 54461 46 24 12145 0x2b8001b8000dc000dd000b700047000470002b8001b9fe2b800538003380011c0041cd015ed026e00047,
  dupChunk 54508 279 24 28571 0x1c03e1c10e000ce05c6e0030e0060e2269e22b2e0090e0721e000ce1c23e27dc700057000574000dc000dc0025d0003700037,
  dupChunk 54788 187 24 35238 0x2380015c000dc3eb7db6db113ef0457ddb038af0006703b5703aef0006700067,
  dupChunk 54976 134 24 30491 0x19dd3c020ceedb02d0f0006700067000670006700067000670006700067000670de3f20997,
  dupChunk 55111 47 24 12377 0xe700000,
  dupChunk 55159 49 24 12437 0x8ece0de1f06eaf14e0caef7eaf0ce33977819ccdc,
  dupChunk 55208 68 24 38874 0xcde1e108976d817d780033800338003380033800338003380033ac8cb80023b3777b37ab80019ccdf9e]
def group78 := [
  dupChunk 55281 51 24 12551 0x2b76380029d9aebc335db80023b35e7b361b80010e000ce66d4f19b6dc000ce,
  dupChunk 55335 70 24 12627 0xce000ce000ce000ce000ce1b63e20bb700047000470002b8001b8002b800238002380015c000dc44ebd5c11c,
  dupChunk 55410 69 24 35448 0x6641700020700199ebc0d92700067,
  dupChunk 55481 49 24 12859 0x11c0059c0008e0010732d47865bd700051c0,
  dupChunk 55531 105 24 12979 0x32a0783619c0019c0019c0019d5f05c000ce655cf32b2b80019ccad9e0d92700067000670006757d17,
  dupChunk 55637 47 24 13047 0x7a38019463c0329ab80019c,
  dupChunk 55685 47 24 13365 0x5ce00000,
  dupChunk 55733 63 24 13457 0x31b6783629c0019c0019c0019d5775cc001ce000e718e93cc75ae0]
def group79 := [
  dupChunk 55797 54 24 13543 0x3168b80034e001670002e706342f18d55c000ce000e7,
  dupChunk 55852 47 24 39004 0x8e000570003740f57000a3800438002380059c0059c625af3131b80049c00a0e62c8f,
  dupChunk 55900 60 24 30560 0x3092786bf3800338003380033a9d1b80123b0a87b0ddb80039c0c3a5e0d8c7000670d8df21067,
  dupChunk 55961 47 24 14165 0x1b04f79828dc000938000131cc231e61217,
  dupChunk 56009 51 24 14325 0x53800227302f79819dc000ce181cbc1ae8e000ce000ce000cea60ae,
  dupChunk 56060 48 24 39050 0x853800099c0c035e0,
  dupChunk 56109 46 24 14793 0xbcfae0002670000,
  dupChunk 56156 50 24 39064 0x1c1c0051d77a3d77bdc0039c005cebc55ebc62e0008e5e34f0d8270006750bb70007380049c001ce5e74f]
def group80 := [
  dupChunk 56207 80 24 15165 0x1af7e4262e0008e0008e00057000373bb070010700143b5d32f5d39700071c0,
  dupChunk 56288 70 24 35634 0x99c00004380b999e0d66700067000670006700067,
  dupChunk 56359 53 24 15409 0x16f13c5bd7700173800239702bd709dc0011c00a9c000ce0010eb8c5eb8eae000047,
  dupChunk 56413 67 24 15611 0x16cd3c3559c0019c0019c0019c0019c0019d3725c00058e004ce0003380081c,
  dupChunk 56481 55 24 15763 0x5ae0f05af3700033931afd31c9c19315fd3169c00147,
  dupChunk 56537 47 24 15857 0x1c70001e380001270,
  dupChunk 56585 53 24 16005 0x39c0008380010e05a22f0b466e000ce000a74c5df4c647,
  dupChunk 56639 56 24 16111 0x599b700021c0b35de0d5670006700067000674c63700028e000ce]
def group81 := [
  dupChunk 56696 48 24 39140 0xc38002ce00011380b315e,
  dupChunk 56744 48 24 39144 0x738b181e58cd70007380029c0001ce000670b219e,
  dupChunk 56793 47 24 16449 0x89c001070b04de58377000a38000547,
  dupChunk 56841 65 24 16667 0x180089c0021caf11e579170006700093abd47abd7b8002395ecbc3591c0019d295dc002ce,
  dupChunk 56906 53 24 39166 0xce920eec0071c0029c0021d5aabd5ac5c0024e0005470009380039cae8de,
  dupChunk 56974 52 24 39174 0x54e05638f03b35d1de9c00053a3acfa3af38002385662f,
  dupChunk 57027 51 24 17165 0x559cf156adc0002380081c0014e001ce000067,
  dupChunk 57079 47 24 17303 0x14715363ca9cae000b9cc00047001b380019c0006700047]
def group82 := [
  dupChunk 57127 49 24 17495 0x227000838001ce000a72a0e7aa12b80081c0040e002270002c7,
  dupChunk 57177 43 22 17759 0x54e0034e002470002380173800023801738002380011c0051c53acf53bb7]

def groups := [group0, group1, group2, group3, group4, group5, group6, group7, group8, group9, group10, group11, group12, group13, group14, group15, group16, group17, group18, group19, group20, group21, group22, group23, group24, group25, group26, group27, group28, group29, group30, group31, group32, group33, group34, group35, group36, group37, group38, group39, group40, group41, group42, group43, group44, group45, group46, group47, group48, group49, group50, group51, group52, group53, group54, group55, group56, group57, group58, group59, group60, group61, group62, group63, group64, group65, group66, group67, group68, group69, group70, group71, group72, group73, group74, group75, group76, group77, group78, group79, group80, group81, group82]
def chunks := groups.flatten

end FaroRootW7
end

section
open A394819 FaroRootW7 FaroNineRecursiveChildrenW7
namespace FaroVerifyW7
def valid := checkOrdinalJoinDuplicatesWith fields 9 eval
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group_checked : ∀ group ∈ groups, group.all valid = true := by
  intro group member
  unfold groups at member
  repeat' first
    | rcases List.mem_cons.mp member with same | member
      · subst group
        simp only [group0, group1, group2, group3, group4, group5, group6, group7,
          group8, group9, group10, group11, group12, group13, group14, group15,
          group16, group17, group18, group19, group20, group21, group22, group23,
          group24, group25, group26, group27, group28, group29, group30, group31,
          group32, group33, group34, group35, group36, group37, group38, group39,
          group40, group41, group42, group43, group44, group45, group46, group47,
          group48, group49, group50, group51, group52, group53, group54, group55,
          group56, group57, group58, group59, group60, group61, group62, group63,
          group64, group65, group66, group67, group68, group69, group70, group71,
          group72, group73, group74, group75, group76, group77, group78, group79,
          group80, group81, group82,
          List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
        repeat' first | apply And.intro | decide +kernel
    | exact False.elim (List.not_mem_nil member)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chunk_checked : ∀ chunk ∈ chunks, valid chunk = true := by
  intro chunk member
  obtain ⟨group, inGroups, inGroup⟩ := List.mem_flatten.mp member
  exact List.all_eq_true.mp (group_checked group inGroups) chunk inGroup
def duplicates := chunks.flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked : checkDuplicateJoinOrdinals eval duplicates = true :=
  checkDuplicateJoinOrdinals_flatten _ _ (fun chunk member =>
    checkOrdinalJoinDuplicatesWith_sound 7 9 fields eval (FaroWidthSevenSparseCache.join_eq 9) chunk
      (chunk_checked chunk member))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sources : joinOrdinalMask (duplicates.map Prod.fst) = sourceMask := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def targets : duplicates.all (fun p => decide (p.2 < 57220) && !sourceMask.testBit p.2) = true := by decide +kernel

private def retainedChunk (mask start len : Nat) :
    (List.range' start len).countP (fun o => !mask.testBit o) =
      (List.range len).countP (fun o => !((mask >>> start) % 2^len).testBit o) := by
  have mapped : (List.range len).map (start + ·) = List.range' start len := by
    rw [List.range_eq_range', List.map_add_range', Nat.add_zero]
  rw [← mapped, List.countP_map]
  apply List.countP_congr
  intro i hi
  simp [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, List.mem_range.mp hi]

private def retainedSplit (mask start m n : Nat) :
    (List.range' start (m + n)).countP (fun o => !mask.testBit o) =
      (List.range' start m).countP (fun o => !mask.testBit o) +
        (List.range' (start + m) n).countP (fun o => !mask.testBit o) := by
  rw [← List.range'_append_1, List.countP_append]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def retainedPart0 :
    (List.range' 0 14305).countP (fun o => !sourceMask.testBit o) = 14305 := by
  rw [retainedChunk]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def retainedPart1 :
    (List.range' 14305 14305).countP (fun o => !sourceMask.testBit o) = 10111 := by
  rw [retainedChunk]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def retainedPart2 :
    (List.range' 28610 14305).countP (fun o => !sourceMask.testBit o) = 7742 := by
  rw [retainedChunk]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def retainedPart3 :
    (List.range' 42915 14305).countP (fun o => !sourceMask.testBit o) = 9272 := by
  rw [retainedChunk]
  decide +kernel

def retained : ((List.range 57220).filter (fun o => !sourceMask.testBit o)).length = 41430 := by
  rw [← List.countP_eq_length_filter, List.range_eq_range']
  change (List.range' 0 (14305 + (14305 + (14305 + 14305)))).countP _ = _
  rw [retainedSplit, retainedSplit, retainedSplit, retainedPart0, retainedPart1,
    retainedPart2, retainedPart3]

end FaroVerifyW7
end

section
open A394819 FaroNineRecursiveChildrenW6
namespace FaroNineRecursiveChildrenW6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def inputs_sound (blocks : Nat) (positive : 0 < blocks) (bounded : blocks ≤ 8) :
    ((ordinalEncodedRows 6 fields)[blocks]!).toList ⊆ (packedJoinTable 6 blocks)[blocks]! := by
  apply ordinalEncodedRows_sound 6 8 fields (by decide) _ blocks positive bounded
  intro b lo hi ordinal member
  have verified (b : Nat) (lo : 1 < b) (hi : b ≤ 8) :
      (decodeOrdinalFields (fields[b]!).2.1 (fields[b]!).1 (fields[b]!).2.2).all
        (fun o => decide (o < packedJoinSplitOffset b (ordinalEncodedRows 6 fields) 1 (b-1))) =
      true := by
    interval_cases b <;>
      simp only [packedJoinSplitOffset, packedJoinSplitSize, ordinalEncodedRows_entry,
        List.size_toArray, ordinalEncodedRow, List.length_map, List.length_range] <;>
      decide +kernel
  exact List.mem_range.mpr (of_decide_eq_true (List.all_eq_true.mp (verified b lo hi) ordinal member))
end FaroNineRecursiveChildrenW6
end

section
open A394819 FaroNineRecursiveChildrenW7
namespace FaroW7Data
def rowReps (b : Nat) := decodeOrdinalFields (fields[b]!).2.1 (fields[b]!).1 (fields[b]!).2.2
def chunks2 : List (List (Nat × Nat)) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def masks2 :
    (joinOrdinalMask (rowReps 2) ||| joinOrdinalMask (chunks2.flatten.map Prod.fst)) = 0x3 ∧
    (joinOrdinalMask (rowReps 2) ||| joinOrdinalMask (chunks2.flatten.map Prod.snd)) = joinOrdinalMask (rowReps 2) := by decide +kernel
def pairs3_0 := (decodeOrdinalFields 6 2 0x7c4).map fun code => (code % 8, code >>> 3)
def chunks3 : List (List (Nat × Nat)) := [pairs3_0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def masks3 :
    (joinOrdinalMask (rowReps 3) ||| joinOrdinalMask (chunks3.flatten.map Prod.fst)) = 0xff ∧
    (joinOrdinalMask (rowReps 3) ||| joinOrdinalMask (chunks3.flatten.map Prod.snd)) = joinOrdinalMask (rowReps 3) := by decide +kernel
def pairs4_0 := (decodeOrdinalFields 10 9 0x17f2f61a358145cdb21380c).map fun code => (code % 32, code >>> 5)
def chunks4 : List (List (Nat × Nat)) := [pairs4_0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def masks4 :
    (joinOrdinalMask (rowReps 4) ||| joinOrdinalMask (chunks4.flatten.map Prod.fst)) = 0xffffffff ∧
    (joinOrdinalMask (rowReps 4) ||| joinOrdinalMask (chunks4.flatten.map Prod.snd)) = joinOrdinalMask (rowReps 4) := by decide +kernel
def pairs5_0 := (decodeOrdinalFields 14 30 0x5bcd1f137bcced89a89e91f9c6e58589bdc6969f564940e4e293084a0d200466b05a402cf4a3c04ec03a14cc4320cc423004bc02e).map fun code => (code % 128, code >>> 7)
def chunks5 : List (List (Nat × Nat)) := [pairs5_0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def masks5 :
    (joinOrdinalMask (rowReps 5) ||| joinOrdinalMask (chunks5.flatten.map Prod.fst)) = 0xfffffffffffffffffffffffffffff ∧
    (joinOrdinalMask (rowReps 5) ||| joinOrdinalMask (chunks5.flatten.map Prod.snd)) = joinOrdinalMask (rowReps 5) := by decide +kernel
def pairs6_0 := (decodeOrdinalFields 20 96 0x4cdaa405a927da73cd9f4b59e3c59d5199a51198185974e98a4e1883658343d8234d813157f3c17e30d7d3b97c3717a52179369784897248170219662116419962191601395e1315c1115a10958059564a955051540095249151001502ad4f30d4e2954d3054c1854924d432bd42245412b54016d3d391363893438132379303712e3692c1591e1511c1491a141184191713916401151311402912021100190e0110c3c90b0090a3c109001082ad072a50524cfd12ced0b0d80a8d60a0d4098d2090d0088ce080cc078ca070c8068c6060c4058c2050c0048be040bc038ba030b8028b6020b4018b2010b0008ae000ac).map fun code => (code % 1024, code >>> 10)
def pairs6_96 := (decodeOrdinalFields 20 74 0x2ae5727e552565324e512264f6a24c20e4b1f6491ee471a6456924218e411863f16e3d1663b682386723652a325123012e2f11e2d6522a106290fe270e6250de230d6210ce1f0c61d0be1b64218632164fa124e2104ae0d6120a60208496073fa023da003b9fe3a9fc381fa369f85ddf75d1f4499f0481ee5b1e85a1e6281d8259d6231d4229d2211d01f9ce1b1cc1a9ca191c8179c6171c4149c2131c0121be109bc0f1ba0e9b8091b6071b4051b2041b0019ae001ac2adab).map fun code => (code % 1024, code >>> 10)
def chunks6 : List (List (Nat × Nat)) := [pairs6_0, pairs6_96]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def masks6 :
    (joinOrdinalMask (rowReps 6) ||| joinOrdinalMask (chunks6.flatten.map Prod.fst)) = 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff ∧
    (joinOrdinalMask (rowReps 6) ||| joinOrdinalMask (chunks6.flatten.map Prod.snd)) = joinOrdinalMask (rowReps 6) := by decide +kernel
def pairs7_0 := (decodeOrdinalFields 24 96 0x1241101041000e40f00c40e00a40d00840c00640b00440a0024090004080aa3b10a83b00a63af0a43ae0a23ad0a03ac09e3ab09c3aa09a3a90983a80963a70943a60923a50903a408e3a308c3a208a3a10883a008639f08439e08239d08039c07e39b07c39a07a39907839807639707439607239507039406e39306c39206a39106839006638f06438e06238d06038c05e38b05c38a05a38905838805638705438605238505038404e38304c38204a38104838004637f04437e04237d04037c03e37b03c37a03a37903837803637703437603237503037402e37302c37202a37102837002636f02436e02236d02036c01e36b01c36a01a36901836801636701436601236501036400e36300c36200a36100836000635f00435e00235d00035c).map fun code => (code % 4096, code >>> 12)
def pairs7_96 := (decodeOrdinalFields 24 96 0x4364c22644b52624b42604b325e4b225c4b125a4b01bc4af1ba4ae1b84ad1b64ac1b44ab1b24aa1504a914e4a814c4a714a4a61484a51464a41104a310e4a210c4a110a4a010849f10649e05649d05449c05249b05049a04e49904c49800a4970084960064950044940024930004923c84633c74623c64613c54603c445f3c345e3c245d3c145c3c045b3bf45a3be4593bd4583bc4573bb4563ba4553b94543b84533b74523b64513b54503b444f3b344e3b244d17243517043416e43316c43216a43116843016642f16442e16242d16042c15e42b15c42a15a42915842815642715442615242515042414e42314c42214a42114842014641f02c41e02a41d02841c02641b02441a02241902041801e41701c41601a415018414016413014412).map fun code => (code % 4096, code >>> 12)
def pairs7_192 := (decodeOrdinalFields 24 96 0x3f45723e55713e45703d956f3d856e3d456d3d356c3bd56b3bc56a3b35693b25684c95654c856444156144056043755f43655e4bd5594bc5584b75574b65563005492fe5482d25472d054629454529254428c54328a54225c54125a54023653f23453e1dc53d1da53c1d853b1d653a1b45391b25381a25371a053619253519053415c53315a53214853114653013852f13652e10852d10652c0f852b0f652a0f45290f252808652708452606652506452404e52304c52204452104252001651f01451e00251d00051c48050347f50247e50147d50047c4ff47b4fe4694eb4684ea4674e94664e84654e74644e63dd4d93dc4d83db4d73da4d63d94d53d84d43b74d33b64d23b54d13b44d03b34cf3b24ce43b4c743a4c64394c54384c44374c3).map fun code => (code % 4096, code >>> 12)
def pairs7_288 := (decodeOrdinalFields 24 96 0x27a65026064e25a64c25264a23a64823464622a6442286421ec6401ea63e1e863c1e663a1e46381e26361da6341d66321d06301b862e1b262c1a862a1a66281a062619062418662218462016a61e16261c15a61a15661814c61614661414061213661012a60e10c60c10660a1006080fe6060f66040f26020e46000e25fe0e05fc0de5fa0dc5f80da5f60a05f40965f208c5f008a5ee0845ec07e5ea06c5e806a5e60645e405e5e205c5e00525de04c5dc0485da0425d803c5d603a5d40245d201c5d00145ce0105cc0065ca0005c85175bd5165bc5115b35105b250b5a950a5a85055a75045a64865a34855a247c5a147b5a04f959b4f859a4f35894f25884ed5874ec58646f58346e5824655814645804e157b4e057a4db5794da5783f5573).map fun code => (code % 4096, code >>> 12)
def pairs7_384 := (decodeOrdinalFields 24 96 0xbd7c70bb7c50b97c30b77c10b57bf0b37bd0b17bb0af7b90ad7b75947b45927b25907b058e7ae58c7ac58a7aa4f57a44f27a24ef7a04ec79e58479847678447278246e78046c77e46777c46477a57e77057c76e4e376a4e07684dd75a4da75857674e57474c40273a3fd7383f87363f77343f47323f17303e872e3e772c3e472a3e17283e07263db7243d87223d67203d371e3d071c3cf71a3c47183c07163bc7143ba7123b57103b270e5667084cb7004c86fe5626f24486d84446d64406d443e6d24396d04366ce55c6c855a6c64bf6c04bc6be4b96bc4b66ba5546ac5526aa5506a854e6a654c6a454a6a234667233867032266e32066c30c66a2fe6682f66662e06642de6622d66602d065e2c065c2be65a2a86582a665629265428a652).map fun code => (code % 4096, code >>> 12)
def pairs7_480 := (decodeOrdinalFields 24 96 0x2518c32398c15ba8be2338bd2318bb2278b92258b72238b52218b321f8b121d8af1e18ad1df8ab5b88a85b68a61d58a51cd8a31cb8a15b489e51389a5108981b18971af8951a589319f88f19d88d19b88b5b08885ae88618f88518d88318388118187f17f87d17d87b17b8791798771778751758735ac8705aa86e50d85c50a85a5078545048525a484248d82c48982a48582848382647e82447b82214582113f81f13d81d59e81a13581913381713181512981312781112580f12380d12180b11f80911d80711b80559c8024fb7fe4f87fc1057fb1037f90fd7f70fb7f55987f25967f00f17ef0ef7ed0ed7eb0eb7e90e97e70e77e50d97e30d77e10d57df0d37dd0d17db0cf7d90cd7d70cb7d50c97d30c77d10c57cf0c37cd0c17cb0bf7c9).map fun code => (code % 4096, code >>> 12)
def pairs7_576 := (decodeOrdinalFields 24 40 0x35b92334592133791f33591d31f91b31d91931991730b9153099133079115c690e2fd90d2f590b2f39092dd9072d59035c49002cf8ff2cd8fd2bd8fb2bb8f92a58f72a38f529d8f329b8f12998ef2978ed5c28ea5c08e82898e52878e32858e126f8dd26d8db2698d92678d75be8d45198c85168c62598c5).map fun code => (code % 4096, code >>> 12)
def chunks7 : List (List (Nat × Nat)) := [pairs7_0, pairs7_96, pairs7_192, pairs7_288, pairs7_384, pairs7_480, pairs7_576]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def masks7 :
    (joinOrdinalMask (rowReps 7) ||| joinOrdinalMask (chunks7.flatten.map Prod.fst)) = 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff ∧
    (joinOrdinalMask (rowReps 7) ||| joinOrdinalMask (chunks7.flatten.map Prod.snd)) = joinOrdinalMask (rowReps 7) := by decide +kernel
def pairs8_0 := (decodeOrdinalFields 28 96 0x2f8e3602f0e3402e8e3202e0e3002d8e2e02d0e2c02c8e2a02c0e2802b8e2602b0e2402a8e2202a0e200298e1e0290e1c0288e1a0280e180278e160270e140268e120260e100258e0e0250e0c0248e0a0240e080238e060230e040228e020220e000218dfe0210dfc0208dfa0200df801f8df601f0df401e8df201e0df001d8dee01d0dec01c8dea01c0de801b8de601b0de401a8de201a0de00198dde0190ddc0188dda0180dd80178dd60170dd40168dd20160dd00158dce0150dcc0148dca0140dc80138dc60130dc40128dc20120dc00118dbe0110dbc0108dba0100db800f8db600f0db400e8db200e0db000d8dae00d0dac00c8daa00c0da800b8da600b0da400a8da200a0da00098d9e0090d9c0088d9a0080d980078d960070d940068d920060d900058d8e0050d8c0048d8a0040d880038d860030d840028d820020d800018d7e0010d7c0008d7a0000d78).map fun code => (code % 16384, code >>> 14)
def pairs8_96 := (decodeOrdinalFields 28 96 0x5f8ef605f0ef405e8ef205e0ef005d8eee05d0eec05c8eea05c0ee805b8ee605b0ee405a8ee205a0ee00598ede0590edc0588eda0580ed80578ed60570ed40568ed20560ed00558ece0550ecc0548eca0540ec80538ec60530ec40528ec20520ec00518ebe0510ebc0508eba0500eb804f8eb604f0eb404e8eb204e0eb004d8eae04d0eac04c8eaa04c0ea804b8ea604b0ea404a8ea204a0ea00498e9e0490e9c0488e9a0480e980478e960470e940468e920460e900458e8e0450e8c0448e8a0440e880438e860430e840428e820420e800418e7e0410e7c0408e7a0400e7803f8e7603f0e7403e8e7203e0e7003d8e6e03d0e6c03c8e6a03c0e6803b8e6603b0e6403a8e6203a0e600398e5e0390e5c0388e5a0380e580378e560370e540368e520360e500358e4e0350e4c0348e4a0340e480338e460330e440328e420320e400318e3e0310e3c0308e3a0300e38).map fun code => (code % 16384, code >>> 14)
def pairs8_192 := (decodeOrdinalFields 28 96 0x8f8fb608f0fb408e8fb208e0fb008d8fae08d0fac08c8faa08c0fa808b8fa608b0fa408a8fa208a0fa00898f9e0890f9c0888f9a0880f980878f960870f940868f920860f900858f8e0850f8c0848f8a0840f880838f860830f840828f820820f800818f7e0810f7c0808f7a0800f7807f8f7607f0f7407e8f7207e0f7007d8f6e07d0f6c07c8f6a07c0f6807b8f6607b0f6407a8f6207a0f600798f5e0790f5c0788f5a0780f580778f560770f540768f520760f500758f4e0750f4c0748f4a0740f480738f460730f440728f420720f400718f3e0710f3c0708f3a0700f3806f8f3606f0f3406e8f3206e0f3006d8f2e06d0f2c06c8f2a06c0f2806b8f2606b0f2406a8f2206a0f200698f1e0690f1c0688f1a0680f180678f160670f140668f120660f100658f0e0650f0c0648f0a0640f080638f060630f040628f020620f000618efe0610efc0608efa0600ef8).map fun code => (code % 16384, code >>> 14)
def pairs8_288 := (decodeOrdinalFields 28 96 0xbf90760bf10740be90720be10700bd906e0bd106c0bc906a0bc10680bb90660bb10640ba90620ba10600b9905e0b9105c0b8905a0b810580b790560b710540b690520b610500b5904e0b5104c0b4904a0b410480b390460b310440b290420b210400b1903e0b1103c0b0903a0b010380af90360af10340ae90320ae10300ad902e0ad102c0ac902a0ac10280ab90260ab10240aa90220aa10200a9901e0a9101c0a8901a0a810180a790160a710140a690120a610100a5900e0a5100c0a4900a0a410080a390060a310040a290020a210000a18ffe0a10ffc0a08ffa0a00ff809f8ff609f0ff409e8ff209e0ff009d8fee09d0fec09c8fea09c0fe809b8fe609b0fe409a8fe209a0fe00998fde0990fdc0988fda0980fd80978fd60970fd40968fd20960fd00958fce0950fcc0948fca0940fc80938fc60930fc40928fc20920fc00918fbe0910fbc0908fba0900fb8).map fun code => (code % 16384, code >>> 14)
def pairs8_384 := (decodeOrdinalFields 28 96 0x81440007943f007143e006943d006143c005943b005143a004943900414380039437003143600294350021434001943300114320009431000143035dd42f35d542d35cd42b35c5429357d4193575417356d41534cd40b34b5409345d3f132ed3d1322d3c932253c731e53b1314d3a331453a130ad39130a538f25fd32d25dd3252585307257d30525352fb252d2f925252f7251d2f525152f3250d2f11bdd2851bd52831625219136d1d913651d70d690d20d610d00d590ce0d510cc0d490ca0d410c80d390c60d310c40d290c20d210c00d190be0d110bc0d090ba0d010b80cf90b60cf10b40ce90b20ce10b00cd90ae0cd10ac0cc90aa0cc10a80cb90a60cb10a40ca90a20ca10a00c9909e0c9109c0c8909a0c810980c790960c710940c690920c610900c5908e0c5108c0c4908a0c410880c390860c310840c290820c210800c1907e0c1107c0c0907a0c01078).map fun code => (code % 16384, code >>> 14)
def pairs8_480 := (decodeOrdinalFields 28 96 0x16f94a016f149f16e949e16e149d16d949c16d149b16c949a16c149916b949816b149716a949616a149516994941691493168949216814911679490167148f166948e166148d165948c165148b164948a164148916394881631487162948602a948502a14840299483029148202894810281480027947f027147e026947d026147c025947b025147a024947902414780239477023147602294750221474021947302114720209471020147001f946f01f146e01e946d01e146c01d946b01d146a01c946901c146801b946701b146601a946501a14640199463019146201894610181460017945f017145e016945d016145c015945b015145a014945901414580139457013145601294550121454011945301114520109451010145000f944f00f144e00e944d00e144c00d944b00d144a00c944900c144800b944700b144600a944500a1444009944300914420089441).map fun code => (code % 16384, code >>> 14)
def pairs8_576 := (decodeOrdinalFields 28 96 0x4471556446955544615544459553445155244495514441550443954f443154e442954d442154c441954b441154a4409549440154843f954743f154643e954543e154443d954343d154243c954143c154043b953f43b153e43a953d43a153c439953b439153a4389539438153843795374371536436953543615344359533435153218d14db18c94da18c14d918b94d818b14d718a94d618a14d518994d418914d318894d218814d118794d018714cf18694ce18614cd18594cc18514cb18494ca18414c918394c818314c718294c618214c518194c418114c318094c218014c117f94c017f14bf17e94be17e14bd17d94bc17d14bb17c94ba17c14b917b94b817b14b717a94b617a14b517994b417914b317894b217814b117794b017714af17694ae17614ad17594ac17514ab17494aa17414a917394a817314a717294a617214a517194a417114a317094a217014a1).map fun code => (code % 16384, code >>> 14)
def pairs8_672 := (decodeOrdinalFields 28 96 0x5716780569676056167405596720551670054966e49c166d054166c49b166b053966a49a1669053166849296670529666491966505216644901663051966200b166000a965e00a165c009965a00916580089656008165400796520071650006964e006164c005964a0051648004964600416440039642003164049b963f002963e49a963d002163c499963b001963a4921639001163848c9637000963648c1635000163445f958745f158645e958545e158445d958345d158245c958145c158045b957f45b157e45a957d45a157c459957b459157a4589579458157845795774571576456957545615744559573455157245495714541570453956f453156e452956d452156c451956b451156a4509569450156844f956744f156644e956544e156444d956344d156244c956144c156044b955f44b155e44a955d44a155c449955b449155a448955944815584479557).map fun code => (code % 16384, code >>> 14)
def pairs8_768 := (decodeOrdinalFields 28 96 0x1c817141c797121c717101c6970e1c6170c1c5970a1c517081c497061c417041c397021c317001c296fe1c216fc1c196fa1c116f850216f71c096f650196f51c016f44ff16f31bf96f24e416f11bf16f04e016ef1be96ee4df96ed1be16ec16d96ea16d16e816c96e616c16e416b96e216b16e016a96de16a16dc16996da16916d816896d616816d416796d216716d016696ce16616cc16596ca4f796c916516c84f616c716496c64f516c516416c44db96c316396c24d896c116316c04d816bf16296be14216bc14196ba14116b814096b614016b413f96b213f16b013e96ae13e16ac13d96aa13d16a813c96a613c16a413b96a213b16a013a969e13a169c4a0969b139969a4a01699139169849f9697138969649896951381694497969313796924971691137169005c968e05c168c05b968a05b168805a968605a168405996820591680058967e058167c057967a).map fun code => (code % 16384, code >>> 14)
def pairs8_864 := (decodeOrdinalFields 28 96 0x48e984e48e184c48d984a48d18483f8584748c98463f7584548c184448b984248b184048a983e48a183c489983a48918384889836488183448798324871830486982e440182c43f982a43f182843e982643e182443d982243d182043c981e43c181c43b981a43b181843a981643a181443998124391810438980e438180c437980a4371808436980643618044359802435180053c97d053c57ce53c17cc53bd7ca53b97c853b57c653b17c453ad7c253a97c053a57be53a17bc539d7ba53997b853957b653917b4538d7b253897b053857ae53817ac537d7aa53797a853757a653717a426b174626a974426a17422699740269173e268973c268173a26797382671736266973426617322659730265172e264972c264172a2639728263172650b9725262972450a17232621722508172126197204e8171f261171e4e6171d260971c4e5971b260171a1c917181c89716).map fun code => (code % 16384, code >>> 14)
def pairs8_960 := (decodeOrdinalFields 28 96 0x578d97a578997857859765781974577d97257799702bc596f3a2596e2bbd96d3a1d96c2bb596b3a1596a2ad59653a0d9642ac59633a059622abd96139fd96028e595d1a7d95519dd95119d594f2b55941373d9402b4593f373593e2b3593d372d93c2a6593737259362a55935371d9342a3d9333715932285d92f1a5d927198d923193d9212b4d913360d9122b3d91136059102b2d90f35fd90e2a5d90935f59082a0590735ed90629fd90535e590428559011a558f919758f519358f356798e456758e256718e0566d8de56698dc56658da56618d8565d8d656598d456558d256518d0564d8ce56498cc56458ca56418c8563d8c656398c456358c256318c0562d8be56298bc56258ba56218b8434d88959e58884335887431d88359dd88241d587f3ff5875592d8743fd587359258723c9d86f424585b491985a491185849098564225855490185448f985248f1850).map fun code => (code % 16384, code >>> 14)
def pairs8_1056 := (decodeOrdinalFields 28 96 0x439a660431a650429a640421a630419a620159a610151a600149a5f0141a5e0139a5d0131a5c0029a5b0021a5a0019a590011a580009a570001a5635dda553f75a5435c5a533f6da5235a5a513f65a50508da4f610da4e32eda4b3f5da4a32cda493f55a4832c5a473f4da46302da434d65a41605da404d45a3f6055a3e1bd5a3b1b15a371b0da353535a273cd5a26352da253ccda243505a233cc5a22329da1d3cbda1c325da1b3cb5a1a3255a193cada182ffda151bbda0d1aeda091ae5a0734659f93b259f8344d9f73b1d9f6343d9f53b159f431f59ef3b0d9ee31c59ed3b059ec31bd9eb3afd9ea2fdd9e71bad9df1acd9db1ac59d94fb59cb60c59ca4f959c560bd9c44cf59b7600d9b64ce59b560059b457d199c57cd99a57c999857c599657c199457bd99257b999057b598e57b198c57ad98a57a998857a598657a1984579d9825799980579597e579197c).map fun code => (code % 16384, code >>> 14)
def pairs8_1152 := (decodeOrdinalFields 28 96 0x2621ac62619ac52611ac42609ac32601ac22439ac12431ac02429abf2421abe2419abd2411abc1de9abb1de1aba1dd9ab91dd1ab81dc9ab71dc1ab61db9ab51db1ab41da9ab31da1ab21d99ab11d91ab01c09aaf1c01aae1bf9aad1bf1aac1be9aab1be1aaa1b49aa91b41aa81b39aa71b31aa61b29aa51b21aa41aa9aa31aa1aa21a99aa11a91aa01a89a9f1a81a9e1781a9d1779a9c1771a9b1769a9a1761a991759a981651a971649a961641a951639a941631a931629a9215a9a9115a1a901599a8f1591a8e1589a8d1581a8c1399a8b1391a8a1389a891381a881379a871371a8612d9a8512d1a8412c9a8312c1a8212b9a8112b1a8012a9a7f12a1a7e1299a7d1291a7c1289a7b1281a7a0991a790989a780981a770979a760971a750969a7406f1a7306e9a7206e1a7106d9a7006d1a6f06c9a6e0541a6d0539a6c0531a6b0529a6a0521a690519a680441a67).map fun code => (code % 16384, code >>> 14)
def pairs8_1248 := (decodeOrdinalFields 28 96 0x6191b6e6189b6d6181b6c6179b6b6171b6a4ce1b5d4cd9b5c4cd1b5b4cc9b5a4cc1b594cb9b584a41b574a39b564a31b554a29b544a21b534a19b524891b514889b504881b4f4879b4e4871b4d4869b4c4791b4b4789b4a4781b494779b484771b474769b4644a9b4544a1b444499b434491b424489b414481b404379b3f4371b3e4369b3d4361b3c4359b3b4351b3a5f71b335f69b325f61b315f59b305f51b2f5f49b2e541db275419b265415b255411b24540db235409b225385b215381b20537db1f5379b1e5375b1d5371b1c5e01b0f5df9b0e5df1b0d5de9b0c5de1b0b5dd9b0a5d49b095d41b085d39b075d31b065d29b055d21b042fc9adf2fc1ade2fb9add2fb1adc2fa9adb2fa1ada2bf9ad92bf1ad82be9ad72be1ad62bd9ad52bd1ad42891ad32889ad22881ad12879ad02871acf2869ace2839acd2831acc2829acb2821aca2819ac92811ac82629ac7).map fun code => (code % 16384, code >>> 14)
def pairs8_1344 := (decodeOrdinalFields 28 96 0x419c7a03e1c7803d9c7603d1c7403c9c720219c705dd1c6f0211c6e0199c6c5da9c6b0191c6a0139c685d89c670131c660111c645d69c630109c620059c605d59c5f0051c5e0009c5c5d51c5b0001c5a68c9c3b68c1c3a68b9c3968b1c3868a9c3768a1c366811c1d6809c1c6801c1b67f9c1a67f1c1967e9c186759bff6751bfe6749bfd6741bfc6739bfb6731bfa66a1bf96699bf86691bf76689bf66681bf56679bf45825bed5821bec581dbeb5819bea5815be95811be8578dbe75789be65785be55781be4577dbe35779be26531bd56529bd46521bd36519bd26511bd16509bd06479b9f6471b9e6469b9d6461b9c6459b9b6451b9a63c1b9963b9b9863b1b9763a9b9663a1b956399b9456cdb8d56c9b8c56c5b8b56c1b8a56bdb8956b9b885635b875631b86562db855629b845625b835621b826251b756249b746241b736239b726231b716229b706199b6f).map fun code => (code % 16384, code >>> 14)
def pairs8_1440 := (decodeOrdinalFields 28 96 0x1d91d2e1d59d2c1d51d2a1c39d281c31d261be9d241be1d221b91d201b89d1e1b79d1c1b71d1a1b29d181b21d161a89d141a81d121a29d101a21d0e1a19d0c1a11d0a1841d085e89d071839d0617c1d045e61d0317b9d021761d005e41cff1759cfe1739cfc5e21cfb1731cfa1681cf85e11cf71679cf61631cf45e09cf31629cf215f9cf015f1cee1589cec1581cea1521ce81519ce613c9ce413c1ce21379ce01371cde1339cdc1331cda1329cd81321cd612b9cd412b1cd21289cd01281cce11e9ccc11e1cca11d9cc811d1cc611c9cc411c1cc211b9cc011b1cbe11a9cbc11a1cba1199cb81191cb60c01cb40bf9cb20b49cb00b41cae0a51cac0a49caa0a31ca80a29ca60971ca40969ca208d9ca008d1c9e0771c9c0769c9a0761c980759c9606d1c9406c9c920689c900681c8e0649c8c0641c8a0571c880569c860521c840519c8204e1c8004d9c7e0421c7c).map fun code => (code % 16384, code >>> 14)
def pairs8_1536 := (decodeOrdinalFields 28 96 0x53f5e6e539de6c5f81e6b5399e6a5375e685f79e675371e666c5de5c6c59e5a6c45e586c41e565e31e4c5e29e4a5de1e485dd9e465d79e445d71e425d29e405d21e3e6bfde246bf9e226be5e206be1e1e6bcde1c6bc9e1a6bb5e186bb1e166b9de146b99e126b85e106b81e0e3409db03401dae3301dac32f9daa3179da83171da63169da43161da23039da03031d9e2fa9d9c2fa1d9a2ee1d982ed9d962cf9d942cf1d922ce9d902ce1d8e2c29d8c2c21d8a2bd9d882bd1d862af1d842ae9d822ae1d802ad9d7e2949d7c2941d7a2939d782931d762871d742869d722819d702811d6e2789d6c2781d6a2659d682651d662609d642601d622599d602591d5e2469d5c2461d5a2419d582411d562389d542381d522379d502371d4e1e89d4c1e81d4a1e79d481e71d461e69d441e61d421e59d401e51d3e1e49d3c1e41d3a1e39d381e31d361dc9d341dc1d321d99d30).map fun code => (code % 16384, code >>> 14)
def pairs8_1632 := (decodeOrdinalFields 28 96 0x6df1faa6dddfa86dd9fa66281fa06279f9e6231f9c6229f9a5b8df945965f905b6df8c5945f885b4df845925f8061c1f7e6179f7c6171f7a5ed5f785eadf705e95f6c6d95f686d91f666d7df646d79f625b3df485915f444f51f404f49f3e4e99f3c4e91f3a4da1f384d99f364d81f344d79f324cc1f304cb9f2e4c29f2c4c21f2a4ac1f284ab9f264ab1f244aa9f224a21f204a19f1e49d9f1c49d1f1a4999f184991f1648c1f1448b9f124871f104869f0e4831f0c4829f0a4771f084769f064731f044729f024721f004719efe4569efc62d9efb4561efa44e9ef862b1ef744e1ef64489ef46291ef34481ef24461ef06271eef4459eee43a9eec6261eeb43a1eea4359ee86259ee74351ee66cd5edc6cd1eda5fa1ecc5f99eca5f51ec85f49ec66ca5eb06ca1eae547de7c5ff9e7b5479e7a543de785fd1e775439e76540de745fb1e735409e7253f9e705f91e6f).map fun code => (code % 16384, code >>> 14)
def pairs8_1728 := (decodeOrdinalFields 28 96 0x48160f548060f347e60e947b60e747de0e547ae0e347d60e147a60df47ce0dd479e0db47c60d947960d747be0d5477e0d36f5e0d06f5a0ce65620c8655a0c665120c4650a0c215760c1156e0bd6f2e0b06f2a0ae6f160ac6f120aa15060a914fe0a514f60a114ee09d14e609914de0956efe0346efa0326ee60306ee202e6ece02c6eca02a6eb60286eb20266e9e0246e9a0226e860206e8201e64aa01464a2012645a010645200e63f200c63ea00a63a2008639a0063af60013aedfff6e3dffc6e39ffa3addff93acdff73aadfed3a9dfeb3aa5fe93a95fe73a75fe53a45fe33a6dfe13a3dfdf3a65fdd3a35fdb3a5dfd93a2dfd73a55fd5572dfd43a25fd35729fd23a4dfd156edfd03a0dfcf56e9fce56bdfcc6571fcb56b9fca56a9fc86551fc756a5fc6564dfc46541fc35649fc25625fc06539fbf5621fbe5ffdfb95f25fb85fe5fb75f05fb45ee5fb06df5fac).map fun code => (code % 16384, code >>> 14)
def pairs8_1824 := (decodeOrdinalFields 28 96 0x70c624870c2246292e245292624170ae21c70aa21a7096218709221628d6215707e208707a2066842200683a1fe67f21fc67ea1fa28061f927fe1f566061f465de1e465c61e0704e1dc704a1da70361d870321d6271e1d563261d427161d162fe1b462e61b0701e1ac701a1aa70061a870021a66046190678a1846782182673a180673217e601e178600617466ca1726682170667a16e434e165431e16342f616142d615f425e159423e157424615542261536fbe1506fba14e420614d41ee14b4116149410614740761454066143406e141405e13f403e13d402613b3ffe1313fe612f3ff612d3fd612b3f8612558861243f7612358821223f7e12158461203f5e11f584211e581611c690a11b581211a580211868ea11757fe11657a611468da11357a2112577e11068d210f577a10e162610d485e10b484e109483e1076f761006f720fe15ee0fd481e0f9480e0f7).map fun code => (code % 16384, code >>> 14)
def pairs8_1920 := (decodeOrdinalFields 28 96 0x4da35a04aa3580432356041a354040235203fa35003da34e03ca34c039234a038a3480382346037a3440372342036a340028233e025a33c023233a022a338021233601fa33401b233201aa330019232e017a32c017232a014a32801323260122324010a32200f232000ea31e009231c007231a00523180042316001a314000231235de3116656310508e30f357e30d504630b353e3093536305663630468863034fce3014fae2ff4fb62f94f962f766162f44f762f14f5e2ef71562e871522e633fe2e533d62e133ce2dd713e2cc713a2ca315e2c931462c563762c44e762c330ee2c163562c04de62b94dd62b74dde2b54dce2b363362ac4dae2a54d962a371262a0712229e710e29c710a29a30262954d6e2914d5628f4d6628d4d4628b4cf627d4ce627b4cee2794cce27770f627470f227260962706076264605625c68f225a68aa25868a22562bc625565a6253).map fun code => (code % 16384, code >>> 14)
def pairs8_2016 := (decodeOrdinalFields 28 96 0x138a41a1372418135a416135241413324121322410130a40e130240c12ca40a12b2408129a4061282404124a4021242400123a3fe12323fc122a3fa12223f811e23f611d23f411c23f211b23f011a23ee11923ec10d23ea10ca3e810c23e610ba3e410b23e210aa3e010a23de109a3dc10923da108a3d810823d6107a3d410723d2106a3d010623ce105a3cc10523ca104a3c810423c6103a3c410323c2102a3c010223be0d1a3bc0ce23ba0c8a3b80c823b60c323b40bfa3b20bda3b00b823ae0b7a3ac0b5a3aa0b423a80b023a60afa3a40aa23a20a9a3a00a4a39e0a2a39c09ea39a0982398096a396094a39408ea39208d239008aa38e08a238c07b238a07aa38807a2386079a3840792382078a380076a37e075a37c074237a06e237806ca37606a2374069a3720682370064236e061a36c061236a05aa368058a366056a364055a3620532360051a35e050235c).map fun code => (code % 16384, code >>> 14)
def pairs8_2112 := (decodeOrdinalFields 28 96 0x1d124da1d0a4d81cb24d61caa4d41ca24d21c9a4d01c724ce1c524cc1c324ca1c224c81bfa4c61be24c41bca4c21bc24c01bb24be1b9a4bc1b8a4ba1b724b81b624b61b3a4b41b224b21b024b01afa4ae1af24ac1ada4aa1ad24a81ab24a61a9a4a41a824a21a6a4a01a6249e1a4a49c1a4249a1a224981a1249619ca49419c249219ba49019b248e19aa48c19a248a199a488199248618aa4841882482185a480185247e183a47c182247a17da47817d247617ba47417a2472179a470177246e175a46c174a46a1732468171a466171246416ba462169a460167a45e166a45c164245a162a458161a456160a45415f245215da45015d244e15c244c159a44a15824481562446155a4441552442153a440153243e151a43c14d243a14ca43814c243614ba43414b243214aa43014a242e149a42c144242a143a4281432426142a424140242213e242013c241e13b241c).map fun code => (code % 16384, code >>> 14)
def pairs8_2208 := (decodeOrdinalFields 28 96 0x27f259a27ea59827e259627d259427b259227aa59027a258e278258c277a58a276a5882752586274a584273a582270a580270257e26fa57c26f257a26ea5782692576267257426525722642570261a56e260256c25e256a25b256825aa5662592564255a5622552560254a55e24b255c24aa55a24a2558249a5562492554248a5522482550247a54e246254c245254a242a548241254623ea54423e254223aa54023a253e238253c237253a230a538230253622fa53422f253222ea53022e252e1f7252c1f6a52a1f625281f5a5261f525241f4a5221f425201f3a51e1f3251c1f2a51a1f225181f1a5161f125141f0a5121f025101efa50e1ef250c1eea50a1ee25081eda5061ed25041eca5021ec25001e824fe1e724fc1e624fa1e524f81e424f61e324f41e1a4f21e124f01dda4ee1dc24ec1daa4ea1d924e81d7a4e61d724e41d524e21d4a4e01d224de1d1a4dc).map fun code => (code % 16384, code >>> 14)
def pairs8_2304 := (decodeOrdinalFields 28 96 0x341a65a340265833da6563372654336a652333a650333264e331264c32fa64a32aa64832a2646323a6443232642320a640320263e31aa63c31a263a319a638319263631726343162632310a630310262e30fa62c30f262a306a6283062626305a6243052622304a620303261e301261c300a61a30026182ff26162fe26142fba6122fa26102f7a60e2f1260c2ef260a2eda6082ea26062e9a6042d7a6022d726002d6a5fe2d625fc2d5a5fa2d525f82d1a5f62d125f42cf25f22ce25f02cba5ee2c425ec2c3a5ea2c225e82c125e62bea5e42bd25e22b9a5e02b925de2b6a5dc2b625da2b1a5d82b125d62b0a5d42aea5d22ada5d02aa25ce2a9a5cc299a5ca29925c8298a5c629825c4297a5c229725c0296a5be29625bc29425ba29325b8291a5b629125b428fa5b228f25b028ca5ae28c25ac28ba5aa28b25a828825a6286a5a428625a228425a0282a59e281259c).map fun code => (code % 16384, code >>> 14)
def pairs8_2400 := (decodeOrdinalFields 28 96 0x79fa81c54b281a549e818548a8165486814547a812546e810544a80e544680c543a80a542e808542a8065416804540a802540280053f67fe53ea7fc53e67fa53ba7f853aa7f6539a7f453927f2537e7f053727ee79967ed79867eb798a7e8797a7e66c667e06c5a7de6c4e7dc6c427da794a7d4793a7d25e6a7c85e4a7c65e2a7c45e1a7c25df27c05dda7be5db27bc5d927ba5d727b85d627b65d3a7b45d227b278ea7a478da7a278ca7a078ba79e78aa79c789a79a6c0678c6bfa78a6bee7886be27866bd67846bca7826bbe7806bb277e6ba677c6b9a77a6b8e7786b82776782a746781a744780a74277fa74077ea73e77da73c77ca73a77ba73877aa736779a734778a732777a730776a72e775a72c774a72a773a728772a726771a724770a72276fa72076ea71e76da71c76ca71a358266c354266a34da66834d2666347a6643472662346a660342a65e342265c).map fun code => (code % 16384, code >>> 14)
def pairs8_2496 := (decodeOrdinalFields 28 96 0x4c2291a4bfa9184bf29164b029144afa9124af29104aea90e4ae290c4ada90a4aba9084aaa9064a929044a329024a1a90049f28fe49ea8fc49d28fa49928f8496a8f649628f448fa8f248da8f048ba8ee48aa8ec48828ea486a8e848528e6482a8e447fa8e247828e0476a8de47528dc474a8da472a8d8471a8d646e28d446da8d246d28d046ca8ce46c28cc46ba8ca45d28c845aa8c645828c4457a8c245628c0454a8be45028bc44fa8ba44e28b844ca8b644c28b4449a8b244828b044728ae445a8ac44428aa443a8a843e28a643c28a443a28a243928a0436a89e435289c7b9689b7b8a8987b7a8946cde8906cd288e7b5a8887b4a8867b3a8825fda87c5fba87a5f9a8785f8a8765f628745f4a8727b0a86a7afa8687aea8667ada8607aca85e6cae85a6ca28587aaa8467a9a8447a8a8427a7a8407a6a83e7a5a83c7a4a83a7a3a8387a2a8227a1a8207a0a81e).map fun code => (code % 16384, code >>> 14)
def pairs8_2592 := (decodeOrdinalFields 28 96 0x56c6a2056baa1e56b2a1c56a6a1a569aa185696a16566aa14565aa12564aa105642a0e562ea0c5622a0a7ef6a095ffea077eeaa047edaa025fd6a017eca9fe5fb69fd7eba9f86dfe9f66df29f46de69f06dda9ee7e8a9ea62ba9e4629a9e2627a9e0626a9de62429dc622a9da5e8e9d75dd69d57e5a9d27e4a9d07e3a9ce5e669cd5dae9cb7e2a9c87e1a9c65e469c55d8e9c37e0a9be62029bc61e29ba61c29b861b29b6618a9b461729b25f969b17dda9ac7dca9aa5f869a95f7e9a77dba9a47daa9a26d9e99c6d9299a6d869986d7a9965e269895d6e9877d7a9847d6a9827d5a9807d4a97e7d3a97c7d2a97a7d1a9787d0a9765e169755e0e96f5d5e9615d5695f506a94650329444fda9424fd29404f8293e4f4a93c4f2a93a4ed29384eca9364eaa9344e929324e529304e4a92e4df292c4dea92a4d9a9284d7a9264d3a9244cd29224cba9204c9a91e4c3a91c).map fun code => (code % 16384, code >>> 14)
def pairs8_2688 := (decodeOrdinalFields 28 96 0xe26b1d0e1eb1b0e16b190e0eb170e06b150dfeb130df6b110deeb0f0de6b0d0ddeb0b0dd6b090dceb070dc6b050dbeb030db6b010daeaff0da6afd0d9eafb0d96af90d8eaf70d86af50d7eaf30d76af1823aaee822aaec821aaea820aae881faae681eaae481daae281caae081baade81aaadc819aada818aad8817aad6816aad4815aad2814aad0813aace812aacc811aaca810aac880faac680eaac480daac26f06ab46efaab26eeeab06ee2aae6ed6aac6ecaaaa6ebeaa86eb2aa66ea6aa46e9aaa26e8eaa06e82a9e806aa98805aa9664e2a8c64c2a8a64a2a886492a86646aa846452a82642aa80640aa7e63eaa7c63daa7a63b2a78639aa76800aa707ffaa6e6e46a686e3aa667fdaa647fcaa5a7fbaa587faaa567f9aa547f8aa3e7f7aa3c7f6aa3a7f5aa385762a36574ea34573aa325736a30572aa2e571ea2c56faa2a56f6a2856eaa2656dea2456daa22).map fun code => (code % 16384, code >>> 14)
def pairs8_2784 := (decodeOrdinalFields 28 96 0x120ebdd1206bdb11febd911f6bd7829abd4828abd2827abd0826abce825abcc824abca118ebc91186bc7117ebc51176bc3116ebc11166bbf115ebbd1156bbb114ebb91146bb7113ebb51136bb3112ebb11126baf111ebad1116bab110eba91106ba710feba510f6ba310eeba110e6b9f10deb9d101eb9b1016b99100eb971006b950ffeb930ff6b910feeb8f0fe6b8d0fdeb8b0fd6b890fceb870fc6b850fbeb830fb6b810faeb7f0fa6b7d0f9eb7b0f96b790f8eb770f86b750f7eb730f76b710f6eb6f0f66b6d0f5eb6b0f56b690f4eb670f46b650f3eb630f36b610f2eb5f0f26b5d0f1eb5b0f16b590f0eb570f06b550efeb530ef6b510eeeb4f0ee6b4d0edeb4b0ed6b490eceb470ec6b450ebeb430eb6b410eaeb3f0ea6b3d0e9eb3b0e96b390e8eb370e86b350e7eb330e76b310e6eb2f0e66b2d0e5eb2b0e56b290e4eb270e46b250e3eb230e36b210e2eb1f).map fun code => (code % 16384, code >>> 14)
def pairs8_2880 := (decodeOrdinalFields 28 96 0x5832caa581eca85812ca6580aca457feca257f2ca057eec9e57c2c9c57b2c9a57a2c98579ac965786c94577ac921626c911616c8f1606c8d842ac8a15eec8915e6c8715cec8515bec8315b6c81841ac7e840ac7c6f7ec786f72c76157ec751576c73156ec71154ec6f1546c6d152ec6b83eac6883dac6683cac641516c63150ec611506c5f14fec5d14f6c5b14eec5914e6c5714dec551496c53148ec511486c4f147ec4d1476c4b146ec491466c47145ec451456c43144ec4183bac3e83aac3c839ac3a838ac38837ac36836ac34835ac32834ac306f66c2c6f5ac2a832ac26659ac20657ac1e655ac1c654ac1a6522c18650ac16136ec151366c13134ec111346c0f82fac0c82eac0a131ec091316c0712fec0512f6c0312eec0112e6bff82dabfc82cabfa6f36bf46f2abf26f1ebf06f12bee127ebed1276beb126ebe91266be7125ebe51256be3121ebe11216bdf).map fun code => (code % 16384, code >>> 14)
def pairs8_2976 := (decodeOrdinalFields 28 96 0x1a06db519fedb319f6db119eedaf19e6dad19dedab19d6da9198eda71986da5197eda31976da1196ed9f1966d9d195ed9b1956d99194ed971946d95193ed931936d91192ed8f1926d8d191ed8b1916d89190ed871906d8518fed8318f6d8118eed7f18e6d7d18ded7b872ad78871ad76870ad7486fad7286ead7086dad6e86cad6c86bad6a7026d64701ad62700ed607002d5e868ad58867ad56866ad50865ad4e6276d4b864ad44863ad42862ad40861ad3e67c2d3667a2d346782d326772d30674ad2e6732d2c85ead2a6266d29625ed2785dad22670ad2066ead1e66cad1c66bad1a6692d18667ad1685aad0e859ad0c858ad0a857ad06856acfe855acfc854acfa6fc6cf46fbacf2852acf0851acec850ace684face484eace084dacd484cacd284bacd084aacce849accc58bacbe58a6cbc5892cba588ecb85882cb65876cb45852cb2584ecb05842cae5836cac).map fun code => (code % 16384, code >>> 14)
def pairs8_3072 := (decodeOrdinalFields 28 96 0x2246e85223ee832236e81222ee7f1ebee7d1eb6e7b1eaee791ea6e771e9ee751e96e7388eae7088dae6e88cae6c88bae6a88aae68889ae661e2ee651e26e631e0ee611e06e5f1dfee5d1df6e5b888ae58887ae5670b6e5070aae4e709ee4c7092e4a1d8ee491d86e471d6ee451d66e43884ae401d46e3f1d3ee3d1d36e3b1d2ee391d06e371cfee351cf6e331ceee311ce6e2f1cdee2d1cd6e2b1ccee291cc6e271cbee25883ae22882ae207086e1c707ae1a880ae16687ae10685ae0e683ae0c682ae0a6802e0867eae061bdee051bd6e031bbee011baedff1ba6dfd1b86dfb87dadf887cadf61b6edf5498edf31b5edf11b56def87badec87aadea1b1ede91b16de71b0ede51aeede31ae6de11aceddf1ac6ddd1abeddb879add8878add6877add47056dce704adcc703edca7032dc81a7edc71a76dc51a5edc31a56dc11a3edbf1a36dbd874adba873adb81a0edb7).map fun code => (code % 16384, code >>> 14)
def pairs8_3168 := (decodeOrdinalFields 28 96 0x8a4af528a3af508a2af4e2776f4d2766f4b275ef492746f472736f43272ef412726f3f271ef3d2716f3b26e6f3926def3726d6f3526cef3326c6f3126bef2f8a1af2c8a0af2a89faf2889eaf2689daf2470fef2070f2f1e62def1d89baf1689aaf14899af1262b6f11898af0e897af0a6296f096932f046912f0268f2f0068e2efe68baefc68a2efa25feef925deef725d6ef525a6ef3894aef0258eeef2586eed257eeeb2546ee9253eee72536ee5252eee32526ee1251eedf2516edd250eedb2476ed9893aed6245eed5244eed32446ed1892aece70ceeca70c2ec8240eec72406ec523deec323d6ec1239eebf2396ebd890aeba88faeb8236eeb72366eb5235eeb32356eb1234eeaf2346ead22deeab22d6ea922ceea722c6ea522beea322b6ea122aee9f22a6e9d229ee9b2296e99228ee972286e95227ee932276e91226ee8f2266e8d225ee8b2256e89224ee87).map fun code => (code % 16384, code >>> 14)
def pairs8_3264 := (decodeOrdinalFields 28 96 0x8bcb01c8bbb01a8bab018715f01471530122f9f0112f7700f2f0f00d2eef00b8b8b0082ed70072ecf0052e970032e8f0012e86fff2e7effd2e76ffb2e6eff92d4eff72d46ff52d0eff32d06ff18b7afee8b6afec2cdefeb2cd6fe92cb6fe72caefe52c36fe38b5afe08b4afde2c1efdd2c0efdb2c06fd98b3afd67146fd2713afd02bcefcf2bc6fcd2b8efcb2b86fc92b5efc72b56fc52b4efc32b06fc12afefbf8b1afbc8b0afba2ad6fb92acefb72a96fb52a8efb32a86fb12a7efaf2a76fad2a6efab2a66fa92a5efa7295efa52956fa38afafa08aeaf9e292ef9d2926f9b290ef992906f978adaf948acaf9228eef9128e6f8f28def8d28d6f8b28aef8928a6f87289ef85285ef832856f81284ef7f8abaf7c8aaaf7a8a9af788a8af76712ef707122f6e7116f6c710af6a280ef672806f6527fef6327def6127cef5f27c6f5d27bef5b279ef592796f578a5af54).map fun code => (code % 16384, code >>> 14)
def pairs8_3360 := (decodeOrdinalFields 28 54 0x35df089357f087353f085353708334cf08134c707f34b707d346707b345f079345707734170758c3b07233ff07133d706f33cf06d336706b335f069332f067330f0658c2b06232f706132ef05f329f05d329705b322f059322705731ff05531f705331ef05131e704f318f04d318704b8c1b0488c0b046315f0453157043314f041314703f30cf03d30c703b30bf03930af03730a703530470338bfb0308beb02e8bdb02c302f02b3027029301f0272fff0252fef0232fdf0212fd701f).map fun code => (code % 16384, code >>> 14)
def chunks8 : List (List (Nat × Nat)) := [pairs8_0, pairs8_96, pairs8_192, pairs8_288, pairs8_384, pairs8_480, pairs8_576, pairs8_672, pairs8_768, pairs8_864, pairs8_960, pairs8_1056, pairs8_1152, pairs8_1248, pairs8_1344, pairs8_1440, pairs8_1536, pairs8_1632, pairs8_1728, pairs8_1824, pairs8_1920, pairs8_2016, pairs8_2112, pairs8_2208, pairs8_2304, pairs8_2400, pairs8_2496, pairs8_2592, pairs8_2688, pairs8_2784, pairs8_2880, pairs8_2976, pairs8_3072, pairs8_3168, pairs8_3264, pairs8_3360]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def masks8 :
    (joinOrdinalMask (rowReps 8) ||| joinOrdinalMask (chunks8.flatten.map Prod.fst)) = 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff ∧
    (joinOrdinalMask (rowReps 8) ||| joinOrdinalMask (chunks8.flatten.map Prod.snd)) = joinOrdinalMask (rowReps 8) := by decide +kernel
end FaroW7Data
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B3C0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 3 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 2)) pairs3_0 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 3)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 3 fields _ (FaroWidthSevenCache.join_eq 3)
    pairs3_0 (by decide +kernel)
end FaroW7B3C0
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B4C0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 4 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 3)) pairs4_0 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 4)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 4 fields _ (FaroWidthSevenCache.join_eq 4)
    pairs4_0 (by decide +kernel)
end FaroW7B4C0
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B5C0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 5 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 4)) pairs5_0 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 5)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 5 fields _ (FaroWidthSevenCache.join_eq 5)
    pairs5_0 (by decide +kernel)
end FaroW7B5C0
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B6C0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 6 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 5)) pairs6_0 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 6)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 6 fields _ (FaroWidthSevenCache.join_eq 6)
    pairs6_0 (by decide +kernel)
end FaroW7B6C0
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B6C96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 6 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 5)) pairs6_96 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 6)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 6 fields _ (FaroWidthSevenCache.join_eq 6)
    pairs6_96 (by decide +kernel)
end FaroW7B6C96
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B7C0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 7 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 6)) pairs7_0 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 7)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 7 fields _ (FaroWidthSevenCache.join_eq 7)
    pairs7_0 (by decide +kernel)
end FaroW7B7C0
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B7C96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 7 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 6)) pairs7_96 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 7)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 7 fields _ (FaroWidthSevenCache.join_eq 7)
    pairs7_96 (by decide +kernel)
end FaroW7B7C96
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B7C192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 7 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 6)) pairs7_192 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 7)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 7 fields _ (FaroWidthSevenCache.join_eq 7)
    pairs7_192 (by decide +kernel)
end FaroW7B7C192
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B7C288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 7 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 6)) pairs7_288 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 7)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 7 fields _ (FaroWidthSevenCache.join_eq 7)
    pairs7_288 (by decide +kernel)
end FaroW7B7C288
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B7C384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 7 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 6)) pairs7_384 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 7)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 7 fields _ (FaroWidthSevenCache.join_eq 7)
    pairs7_384 (by decide +kernel)
end FaroW7B7C384
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B7C480
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 7 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 6)) pairs7_480 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 7)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 7 fields _ (FaroWidthSevenCache.join_eq 7)
    pairs7_480 (by decide +kernel)
end FaroW7B7C480
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B7C576
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 7 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 6)) pairs7_576 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 7)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 7 fields _ (FaroWidthSevenCache.join_eq 7)
    pairs7_576 (by decide +kernel)
end FaroW7B7C576
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B8C0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 8 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 7)) pairs8_0 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 8)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 8 fields _ (FaroWidthSevenCache.join_eq 8)
    pairs8_0 (by decide +kernel)
end FaroW7B8C0
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B8C96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 8 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 7)) pairs8_96 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 8)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 8 fields _ (FaroWidthSevenCache.join_eq 8)
    pairs8_96 (by decide +kernel)
end FaroW7B8C96
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B8C192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 8 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 7)) pairs8_192 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 8)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 8 fields _ (FaroWidthSevenCache.join_eq 8)
    pairs8_192 (by decide +kernel)
end FaroW7B8C192
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B8C288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 8 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 7)) pairs8_288 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 8)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 8 fields _ (FaroWidthSevenCache.join_eq 8)
    pairs8_288 (by decide +kernel)
end FaroW7B8C288
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B8C384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 8 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 7)) pairs8_384 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 8)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 8 fields _ (FaroWidthSevenCache.join_eq 8)
    pairs8_384 (by decide +kernel)
end FaroW7B8C384
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B8C480
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 8 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 7)) pairs8_480 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 8)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 8 fields _ (FaroWidthSevenCache.join_eq 8)
    pairs8_480 (by decide +kernel)
end FaroW7B8C480
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B8C576
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 8 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 7)) pairs8_576 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 8)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 8 fields _ (FaroWidthSevenCache.join_eq 8)
    pairs8_576 (by decide +kernel)
end FaroW7B8C576
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B8C672
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 8 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 7)) pairs8_672 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 8)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 8 fields _ (FaroWidthSevenCache.join_eq 8)
    pairs8_672 (by decide +kernel)
end FaroW7B8C672
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B8C768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 8 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 7)) pairs8_768 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 8)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 8 fields _ (FaroWidthSevenCache.join_eq 8)
    pairs8_768 (by decide +kernel)
end FaroW7B8C768
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B8C864
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 8 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 7)) pairs8_864 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 8)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 8 fields _ (FaroWidthSevenCache.join_eq 8)
    pairs8_864 (by decide +kernel)
end FaroW7B8C864
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B8C960
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 8 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 7)) pairs8_960 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 8)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 8 fields _ (FaroWidthSevenCache.join_eq 8)
    pairs8_960 (by decide +kernel)
end FaroW7B8C960
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B8C1056
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 8 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 7)) pairs8_1056 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 8)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 8 fields _ (FaroWidthSevenCache.join_eq 8)
    pairs8_1056 (by decide +kernel)
end FaroW7B8C1056
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B8C1152
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 8 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 7)) pairs8_1152 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 8)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 8 fields _ (FaroWidthSevenCache.join_eq 8)
    pairs8_1152 (by decide +kernel)
end FaroW7B8C1152
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B8C1248
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 8 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 7)) pairs8_1248 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 8)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 8 fields _ (FaroWidthSevenCache.join_eq 8)
    pairs8_1248 (by decide +kernel)
end FaroW7B8C1248
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B8C1344
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 8 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 7)) pairs8_1344 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 8)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 8 fields _ (FaroWidthSevenCache.join_eq 8)
    pairs8_1344 (by decide +kernel)
end FaroW7B8C1344
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B8C1440
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 8 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 7)) pairs8_1440 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 8)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 8 fields _ (FaroWidthSevenCache.join_eq 8)
    pairs8_1440 (by decide +kernel)
end FaroW7B8C1440
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B8C1536
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 8 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 7)) pairs8_1536 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 8)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 8 fields _ (FaroWidthSevenCache.join_eq 8)
    pairs8_1536 (by decide +kernel)
end FaroW7B8C1536
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B8C1632
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 8 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 7)) pairs8_1632 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 8)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 8 fields _ (FaroWidthSevenCache.join_eq 8)
    pairs8_1632 (by decide +kernel)
end FaroW7B8C1632
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B8C1728
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 8 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 7)) pairs8_1728 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 8)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 8 fields _ (FaroWidthSevenCache.join_eq 8)
    pairs8_1728 (by decide +kernel)
end FaroW7B8C1728
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B8C1824
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 8 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 7)) pairs8_1824 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 8)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 8 fields _ (FaroWidthSevenCache.join_eq 8)
    pairs8_1824 (by decide +kernel)
end FaroW7B8C1824
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B8C1920
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 8 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 7)) pairs8_1920 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 8)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 8 fields _ (FaroWidthSevenCache.join_eq 8)
    pairs8_1920 (by decide +kernel)
end FaroW7B8C1920
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B8C2016
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 8 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 7)) pairs8_2016 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 8)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 8 fields _ (FaroWidthSevenCache.join_eq 8)
    pairs8_2016 (by decide +kernel)
end FaroW7B8C2016
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B8C2112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 8 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 7)) pairs8_2112 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 8)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 8 fields _ (FaroWidthSevenCache.join_eq 8)
    pairs8_2112 (by decide +kernel)
end FaroW7B8C2112
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B8C2208
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 8 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 7)) pairs8_2208 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 8)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 8 fields _ (FaroWidthSevenCache.join_eq 8)
    pairs8_2208 (by decide +kernel)
end FaroW7B8C2208
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B8C2304
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 8 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 7)) pairs8_2304 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 8)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 8 fields _ (FaroWidthSevenCache.join_eq 8)
    pairs8_2304 (by decide +kernel)
end FaroW7B8C2304
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B8C2400
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 8 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 7)) pairs8_2400 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 8)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 8 fields _ (FaroWidthSevenCache.join_eq 8)
    pairs8_2400 (by decide +kernel)
end FaroW7B8C2400
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B8C2496
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 8 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 7)) pairs8_2496 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 8)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 8 fields _ (FaroWidthSevenCache.join_eq 8)
    pairs8_2496 (by decide +kernel)
end FaroW7B8C2496
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B8C2592
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 8 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 7)) pairs8_2592 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 8)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 8 fields _ (FaroWidthSevenCache.join_eq 8)
    pairs8_2592 (by decide +kernel)
end FaroW7B8C2592
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B8C2688
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 8 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 7)) pairs8_2688 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 8)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 8 fields _ (FaroWidthSevenCache.join_eq 8)
    pairs8_2688 (by decide +kernel)
end FaroW7B8C2688
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B8C2784
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 8 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 7)) pairs8_2784 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 8)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 8 fields _ (FaroWidthSevenCache.join_eq 8)
    pairs8_2784 (by decide +kernel)
end FaroW7B8C2784
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B8C2880
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 8 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 7)) pairs8_2880 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 8)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 8 fields _ (FaroWidthSevenCache.join_eq 8)
    pairs8_2880 (by decide +kernel)
end FaroW7B8C2880
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B8C2976
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 8 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 7)) pairs8_2976 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 8)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 8 fields _ (FaroWidthSevenCache.join_eq 8)
    pairs8_2976 (by decide +kernel)
end FaroW7B8C2976
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B8C3072
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 8 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 7)) pairs8_3072 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 8)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 8 fields _ (FaroWidthSevenCache.join_eq 8)
    pairs8_3072 (by decide +kernel)
end FaroW7B8C3072
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B8C3168
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 8 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 7)) pairs8_3168 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 8)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 8 fields _ (FaroWidthSevenCache.join_eq 8)
    pairs8_3168 (by decide +kernel)
end FaroW7B8C3168
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B8C3264
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 8 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 7)) pairs8_3264 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 8)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 8 fields _ (FaroWidthSevenCache.join_eq 8)
    pairs8_3264 (by decide +kernel)
end FaroW7B8C3264
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7B8C3360
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked :
    checkDuplicateJoinOrdinals
      (packedJoinAtOrdinalWith 7 8 (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields 7)) pairs8_3360 = true := by
  have equal := funext (FaroWidthSevenCache.join_eq 8)
  rw [← equal]
  exact checkOrdinalJoinDuplicatesWith_sound 7 8 fields _ (FaroWidthSevenCache.join_eq 8)
    pairs8_3360 (by decide +kernel)
end FaroW7B8C3360
end

section
open A394819 FaroNineRecursiveChildrenW7 FaroW7Data
namespace FaroW7
def duplicates (b : Nat) : List (Nat × Nat) := match b with
  | 2 => chunks2.flatten
  | 3 => chunks3.flatten
  | 4 => chunks4.flatten
  | 5 => chunks5.flatten
  | 6 => chunks6.flatten
  | 7 => chunks7.flatten
  | 8 => chunks8.flatten
  | _ => []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def count2 : packedJoinSplitOffset 2 (ordinalEncodedRows 7 fields) 1 1 = 2 := by
  simp only [packedJoinSplitOffset, packedJoinSplitSize, ordinalEncodedRows_entry,
    List.size_toArray, ordinalEncodedRow, List.length_map, List.length_range] <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked2 : checkDuplicateJoinOrdinals
    (packedJoinAtOrdinal 7 2 (ordinalEncodedRows 7 fields)) (duplicates 2) = true := by
  have evalEq : (packedJoinAtOrdinalWith 7 2 (ordinalEncodedRowSize fields)
      (ordinalEncodedKeyAt 7 fields 1)) = (packedJoinAtOrdinal 7 2 (ordinalEncodedRows 7 fields)) :=
    funext fun ordinal => packedJoinAtOrdinalWith_encodedRows _ _ _ ordinal fields (by decide)
  rw [← evalEq]
  apply checkDuplicateJoinOrdinals_flatten _ chunks2
  intro chunk mem
  simp only [chunks2, List.mem_cons, List.not_mem_nil, or_false] at mem
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def partition2 := joinOrdinalPartition_of_masks 2 (rowReps 2) (duplicates 2)
  (masks2.1.trans (by decide +kernel : _ = 2^2 - 1)) masks2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def count3 : packedJoinSplitOffset 3 (ordinalEncodedRows 7 fields) 1 2 = 8 := by
  simp only [packedJoinSplitOffset, packedJoinSplitSize, ordinalEncodedRows_entry,
    List.size_toArray, ordinalEncodedRow, List.length_map, List.length_range] <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked3 : checkDuplicateJoinOrdinals
    (packedJoinAtOrdinal 7 3 (ordinalEncodedRows 7 fields)) (duplicates 3) = true := by
  have evalEq : (packedJoinAtOrdinalWith 7 3 (ordinalEncodedRowSize fields)
      (ordinalEncodedKeyAt 7 fields 2)) = (packedJoinAtOrdinal 7 3 (ordinalEncodedRows 7 fields)) :=
    funext fun ordinal => packedJoinAtOrdinalWith_encodedRows _ _ _ ordinal fields (by decide)
  rw [← evalEq]
  apply checkDuplicateJoinOrdinals_flatten _ chunks3
  intro chunk mem
  simp only [chunks3, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl
  · exact FaroW7B3C0.checked
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def partition3 := joinOrdinalPartition_of_masks 8 (rowReps 3) (duplicates 3)
  (masks3.1.trans (by decide +kernel : _ = 2^8 - 1)) masks3.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def count4 : packedJoinSplitOffset 4 (ordinalEncodedRows 7 fields) 1 3 = 32 := by
  simp only [packedJoinSplitOffset, packedJoinSplitSize, ordinalEncodedRows_entry,
    List.size_toArray, ordinalEncodedRow, List.length_map, List.length_range] <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked4 : checkDuplicateJoinOrdinals
    (packedJoinAtOrdinal 7 4 (ordinalEncodedRows 7 fields)) (duplicates 4) = true := by
  have evalEq : (packedJoinAtOrdinalWith 7 4 (ordinalEncodedRowSize fields)
      (ordinalEncodedKeyAt 7 fields 3)) = (packedJoinAtOrdinal 7 4 (ordinalEncodedRows 7 fields)) :=
    funext fun ordinal => packedJoinAtOrdinalWith_encodedRows _ _ _ ordinal fields (by decide)
  rw [← evalEq]
  apply checkDuplicateJoinOrdinals_flatten _ chunks4
  intro chunk mem
  simp only [chunks4, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl
  · exact FaroW7B4C0.checked
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def partition4 := joinOrdinalPartition_of_masks 32 (rowReps 4) (duplicates 4)
  (masks4.1.trans (by decide +kernel : _ = 2^32 - 1)) masks4.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def count5 : packedJoinSplitOffset 5 (ordinalEncodedRows 7 fields) 1 4 = 116 := by
  simp only [packedJoinSplitOffset, packedJoinSplitSize, ordinalEncodedRows_entry,
    List.size_toArray, ordinalEncodedRow, List.length_map, List.length_range] <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked5 : checkDuplicateJoinOrdinals
    (packedJoinAtOrdinal 7 5 (ordinalEncodedRows 7 fields)) (duplicates 5) = true := by
  have evalEq : (packedJoinAtOrdinalWith 7 5 (ordinalEncodedRowSize fields)
      (ordinalEncodedKeyAt 7 fields 4)) = (packedJoinAtOrdinal 7 5 (ordinalEncodedRows 7 fields)) :=
    funext fun ordinal => packedJoinAtOrdinalWith_encodedRows _ _ _ ordinal fields (by decide)
  rw [← evalEq]
  apply checkDuplicateJoinOrdinals_flatten _ chunks5
  intro chunk mem
  simp only [chunks5, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl
  · exact FaroW7B5C0.checked
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def partition5 := joinOrdinalPartition_of_masks 116 (rowReps 5) (duplicates 5)
  (masks5.1.trans (by decide +kernel : _ = 2^116 - 1)) masks5.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def count6 : packedJoinSplitOffset 6 (ordinalEncodedRows 7 fields) 1 5 = 600 := by
  simp only [packedJoinSplitOffset, packedJoinSplitSize, ordinalEncodedRows_entry,
    List.size_toArray, ordinalEncodedRow, List.length_map, List.length_range] <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked6 : checkDuplicateJoinOrdinals
    (packedJoinAtOrdinal 7 6 (ordinalEncodedRows 7 fields)) (duplicates 6) = true := by
  have evalEq : (packedJoinAtOrdinalWith 7 6 (ordinalEncodedRowSize fields)
      (ordinalEncodedKeyAt 7 fields 5)) = (packedJoinAtOrdinal 7 6 (ordinalEncodedRows 7 fields)) :=
    funext fun ordinal => packedJoinAtOrdinalWith_encodedRows _ _ _ ordinal fields (by decide)
  rw [← evalEq]
  apply checkDuplicateJoinOrdinals_flatten _ chunks6
  intro chunk mem
  simp only [chunks6, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact FaroW7B6C0.checked
  · exact FaroW7B6C96.checked
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def partition6 := joinOrdinalPartition_of_masks 600 (rowReps 6) (duplicates 6)
  (masks6.1.trans (by decide +kernel : _ = 2^600 - 1)) masks6.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def count7 : packedJoinSplitOffset 7 (ordinalEncodedRows 7 fields) 1 6 = 2340 := by
  simp only [packedJoinSplitOffset, packedJoinSplitSize, ordinalEncodedRows_entry,
    List.size_toArray, ordinalEncodedRow, List.length_map, List.length_range] <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked7 : checkDuplicateJoinOrdinals
    (packedJoinAtOrdinal 7 7 (ordinalEncodedRows 7 fields)) (duplicates 7) = true := by
  have evalEq : (packedJoinAtOrdinalWith 7 7 (ordinalEncodedRowSize fields)
      (ordinalEncodedKeyAt 7 fields 6)) = (packedJoinAtOrdinal 7 7 (ordinalEncodedRows 7 fields)) :=
    funext fun ordinal => packedJoinAtOrdinalWith_encodedRows _ _ _ ordinal fields (by decide)
  rw [← evalEq]
  apply checkDuplicateJoinOrdinals_flatten _ chunks7
  intro chunk mem
  simp only [chunks7, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FaroW7B7C0.checked
  · exact FaroW7B7C96.checked
  · exact FaroW7B7C192.checked
  · exact FaroW7B7C288.checked
  · exact FaroW7B7C384.checked
  · exact FaroW7B7C480.checked
  · exact FaroW7B7C576.checked
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def partition7 := joinOrdinalPartition_of_masks 2340 (rowReps 7) (duplicates 7)
  (masks7.1.trans (by decide +kernel : _ = 2^2340 - 1)) masks7.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def count8 : packedJoinSplitOffset 8 (ordinalEncodedRows 7 fields) 1 7 = 12426 := by
  simp only [packedJoinSplitOffset, packedJoinSplitSize, ordinalEncodedRows_entry,
    List.size_toArray, ordinalEncodedRow, List.length_map, List.length_range] <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked8 : checkDuplicateJoinOrdinals
    (packedJoinAtOrdinal 7 8 (ordinalEncodedRows 7 fields)) (duplicates 8) = true := by
  have evalEq : (packedJoinAtOrdinalWith 7 8 (ordinalEncodedRowSize fields)
      (ordinalEncodedKeyAt 7 fields 7)) = (packedJoinAtOrdinal 7 8 (ordinalEncodedRows 7 fields)) :=
    funext fun ordinal => packedJoinAtOrdinalWith_encodedRows _ _ _ ordinal fields (by decide)
  rw [← evalEq]
  apply checkDuplicateJoinOrdinals_flatten _ chunks8
  intro chunk mem
  simp only [chunks8, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FaroW7B8C0.checked
  · exact FaroW7B8C96.checked
  · exact FaroW7B8C192.checked
  · exact FaroW7B8C288.checked
  · exact FaroW7B8C384.checked
  · exact FaroW7B8C480.checked
  · exact FaroW7B8C576.checked
  · exact FaroW7B8C672.checked
  · exact FaroW7B8C768.checked
  · exact FaroW7B8C864.checked
  · exact FaroW7B8C960.checked
  · exact FaroW7B8C1056.checked
  · exact FaroW7B8C1152.checked
  · exact FaroW7B8C1248.checked
  · exact FaroW7B8C1344.checked
  · exact FaroW7B8C1440.checked
  · exact FaroW7B8C1536.checked
  · exact FaroW7B8C1632.checked
  · exact FaroW7B8C1728.checked
  · exact FaroW7B8C1824.checked
  · exact FaroW7B8C1920.checked
  · exact FaroW7B8C2016.checked
  · exact FaroW7B8C2112.checked
  · exact FaroW7B8C2208.checked
  · exact FaroW7B8C2304.checked
  · exact FaroW7B8C2400.checked
  · exact FaroW7B8C2496.checked
  · exact FaroW7B8C2592.checked
  · exact FaroW7B8C2688.checked
  · exact FaroW7B8C2784.checked
  · exact FaroW7B8C2880.checked
  · exact FaroW7B8C2976.checked
  · exact FaroW7B8C3072.checked
  · exact FaroW7B8C3168.checked
  · exact FaroW7B8C3264.checked
  · exact FaroW7B8C3360.checked
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def partition8 := joinOrdinalPartition_of_masks 12426 (rowReps 8) (duplicates 8)
  (masks8.1.trans (by decide +kernel : _ = 2^12426 - 1)) masks8.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def inputs_cover : ∀ blocks, 0 < blocks → blocks ≤ 8 →
    (packedJoinTable 7 blocks)[blocks]! ⊆ ((ordinalEncodedRows 7 fields)[blocks]!).toList := by
  apply ordinalEncodedRows_cover 7 8 fields (by decide) duplicates
  · intro b lo hi
    interval_cases b
    · exact checked2
    · exact checked3
    · exact checked4
    · exact checked5
    · exact checked6
    · exact checked7
    · exact checked8
  · intro b lo hi
    interval_cases b
    · rw [count2]; exact partition2.1
    · rw [count3]; exact partition3.1
    · rw [count4]; exact partition4.1
    · rw [count5]; exact partition5.1
    · rw [count6]; exact partition6.1
    · rw [count7]; exact partition7.1
    · rw [count8]; exact partition8.1
  · intro b lo hi
    interval_cases b
    · exact partition2.2.1
    · exact partition3.2.1
    · exact partition4.2.1
    · exact partition5.2.1
    · exact partition6.2.1
    · exact partition7.2.1
    · exact partition8.2.1
end FaroW7
end

section
open A394819

namespace FaroCompactRootRefutation

open FaroNineRecursiveChildrenW6 FaroRootW6 FaroVerifyW6 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def lower : 41430 ≤ packedJoinCount 9 6 := by
  rw [← length_checked]
  apply le_packedJoinCount_of_sound_ordinals (ordinalEncodedRows 6 fields) 7 6
  · intro b positive bounded key member
    rw [packedJoinTable_entry 6 8 b bounded] at ⊢
    exact inputs_sound b positive bounded member
  · have count : packedJoinSplitOffset 9 (ordinalEncodedRows 6 fields) 1 8 = 56876 := by
      simp only [packedJoinSplitOffset, packedJoinSplitSize, ordinalEncodedRows_entry,
        List.size_toArray, ordinalEncodedRow, List.length_map, List.length_range]
      decide +kernel
    intro o member
    exact List.mem_range.mpr (count.symm ▸ of_decide_eq_true (List.all_eq_true.mp bounds o member))
  · have h : eval = packedJoinAtOrdinal 6 9 (ordinalEncodedRows 6 fields) := by
      funext ordinal
      exact (FaroWidthSixCache.eval_eq ordinal).trans
        (packedJoinAtOrdinalWith_encodedRows _ _ _ ordinal fields (by decide))
    apply List.Nodup.of_map (packedLexKey 54)
    rw [List.map_map, ← h]
    exact (List.isChain_iff_pairwise.mp (ordered inputs_sound)).nodup

open FaroNineRecursiveChildrenW7 FaroRootW7 FaroVerifyW7 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def upper : packedJoinCount 9 7 ≤ 41430 := by
  have count : packedJoinSplitOffset 9 (ordinalEncodedRows 7 fields) 1 8 = 57220 := by
    simp only [packedJoinSplitOffset, packedJoinSplitSize, ordinalEncodedRows_entry,
      List.size_toArray, ordinalEncodedRow, List.length_map, List.length_range]
    decide +kernel
  rw [← retained, ← count]
  refine packedJoinCount_le_of_duplicate_targets_of_covering_children _ 7 7 _ ?_ duplicates ?_ ?_ ?_
  · intro b positive bounded key member
    rw [packedJoinTable_entry 7 8 b bounded] at member
    exact FaroW7.inputs_cover b positive bounded member
  · have h : eval = packedJoinAtOrdinal 7 9 (ordinalEncodedRows 7 fields) := by
      funext ordinal
      exact (FaroWidthSevenSparseCache.join_eq 9 ordinal).trans
        (packedJoinAtOrdinalWith_encodedRows _ _ _ ordinal fields (by decide))
    rw [← h]
    exact checked
  · exact sources
  · intro o member
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp member
    have checks := List.all_eq_true.mp targets p hp
    simp only [Bool.and_eq_true] at checks
    rw [count]
    exact ⟨of_decide_eq_true checks.1, by simpa using checks.2⟩

end FaroCompactRootRefutation

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a394819.main) :=
  A394819.refute_pending_statement_of_le
    (FaroCompactRootRefutation.upper.trans FaroCompactRootRefutation.lower)
end
