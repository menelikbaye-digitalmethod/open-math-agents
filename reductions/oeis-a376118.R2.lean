import OMAStatements.S_oeis_a376118
import Mathlib

/-!
# Counting cryptarithmically unique palindromic primes by digit pattern

Credit: @mariebks. Source: https://oeis.org/A376118

The two eights in 88 and the two ones in 11 have the same equality pattern.
More generally, two words of the same pattern differ by an injective renaming
of their letters. For palindromes it suffices to enumerate partitions of the
outside-to-center half-word, then assign distinct decimal digits to its
classes. A round trip through decimal representation discards leading zeros.
A class contributes its unique prime if it has one. Two different certified
prime assignments suffice to discard it.

H1 checks the odd lengths through 9. H2 counts the remaining singleton
classes using at most three digits. H3 rules out singleton classes using
four or more digits through length 23. Every even-length palindromic prime
is 11. The algorithm and its equivalence to the original unbounded
same-pattern test are proved below. See desk notes 905747 and 906333 for
two independent exhaustive computations of the residual finite counts.
-/

namespace OMA.R_oeis_a376118_R2
open OMA.S_oeis_a376118

/-- Equality of the equivalence relations on positions of two words. -/
private def Similar (a b : List ℕ) : Prop :=
  a.length = b.length ∧ ∀ i j, i < a.length → j < a.length →
    (a.getD i 0 = a.getD j 0 ↔ b.getD i 0 = b.getD j 0)

private theorem sim_symm {a b : List ℕ} (h : Similar a b) : Similar b a :=
  ⟨h.1.symm, fun i j hi hj => (h.2 i j (h.1 ▸ hi) (h.1 ▸ hj)).symm⟩

private theorem sim_trans {a b c : List ℕ} (h : Similar a b) (t : Similar b c) : Similar a c :=
  ⟨h.1.trans t.1, fun i j hi hj => (h.2 i j hi hj).trans (t.2 i j (h.1 ▸ hi) (h.1 ▸ hj))⟩

private theorem sim_map (a : List ℕ) (f : ℕ → ℕ)
    (hf : ∀ x ∈ a, ∀ y ∈ a, f x = f y → x = y) : Similar a (a.map f) := by
  refine ⟨by simp, fun i j hi hj => ?_⟩
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj,
    List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hj)]
  simp only [List.getElem_map]
  exact ⟨congrArg f, hf _ (List.getElem_mem hi) _ (List.getElem_mem hj)⟩

private theorem sim_paint {a b : List ℕ} (h : Similar a b) :
    ∃ f : ℕ → ℕ, (∀ x ∈ a, ∀ y ∈ a, f x = f y → x = y) ∧ a.map f = b := by
  let f := fun x => b.getD (a.idxOf x) 0
  have at_idx {x : ℕ} (hx : x ∈ a) :
      a.getD (a.idxOf x) 0 = x := by
    have hi := List.idxOf_lt_length_iff.mpr hx
    rw [List.getD_eq_getElem _ _ hi, List.getElem_idxOf hi]
  refine ⟨f, ?_, ?_⟩
  · intro x hx y hy hxy
    have eq := (h.2 _ _ (List.idxOf_lt_length_iff.mpr hx) (List.idxOf_lt_length_iff.mpr hy)).mpr hxy
    simpa only [at_idx hx, at_idx hy] using eq
  · apply List.ext_getElem (by simpa using h.1)
    intro i hi hib
    have hia : i < a.length := by simpa using hi
    have hx := List.getElem_mem hia
    have eq := (h.2 (a.idxOf a[i]) i (List.idxOf_lt_length_iff.mpr hx) hia).mp
      ((at_idx hx).trans (List.getD_eq_getElem a 0 hia).symm)
    simpa only [List.getElem_map, f, List.getD_eq_getElem b 0 hib] using eq

/-- Ordered choices without replacement from a finite alphabet. -/
private def assignments : ℕ → Finset ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | n+1, alphabet => alphabet.biUnion fun d =>
      (assignments n (alphabet.erase d)).image (List.cons d)

private theorem mem_assignments (w : List ℕ) (alphabet : Finset ℕ) :
    w ∈ assignments w.length alphabet ↔ w.Nodup ∧ ∀ d ∈ w, d ∈ alphabet := by
  induction w generalizing alphabet with
  | nil => simp [assignments]
  | cons d l ih =>
    simp only [List.length_cons, assignments, Finset.mem_biUnion, Finset.mem_image,
      List.cons.injEq, List.nodup_cons, List.forall_mem_cons]
    constructor
    · rintro ⟨e, he, t, ht, rfl, rfl⟩
      obtain ⟨hn, ha⟩ := (ih _).mp ht
      exact ⟨⟨fun hd => (Finset.mem_erase.mp (ha _ hd)).1 rfl, hn⟩, he,
        fun k hk => (Finset.mem_erase.mp (ha k hk)).2⟩
    · rintro ⟨⟨hn, hnd⟩, hd, hsub⟩
      exact ⟨d, hd, l, (ih _).mpr ⟨hnd, fun k hk => Finset.mem_erase.mpr
        ⟨fun he => hn (he ▸ hk), hsub k hk⟩⟩, rfl, rfl⟩

private def colour (a t : List ℕ) (d : ℕ) : ℕ := t.getD (a.dedup.idxOf d) 0

/-- Prime values represented by a single digit-equality pattern. The digit
round trip removes substitutions giving zero in the leading position. -/
private def primeClass (a : List ℕ) : Finset ℕ :=
  (assignments a.dedup.length (Finset.range 10)).biUnion fun t =>
    let word := a.map (colour a t)
    let n := Nat.ofDigits 10 word
    if n.Prime ∧ Nat.digits 10 n = word then {n} else ∅

theorem mem_primeClass (a : List ℕ) (p : ℕ) :
    p ∈ primeClass a ↔ p.Prime ∧ Similar a (Nat.digits 10 p) := by
  simp only [primeClass, Finset.mem_biUnion]
  constructor
  · rintro ⟨t, ht, hp⟩
    have len {n : ℕ} {s : Finset ℕ} {w : List ℕ} (hm : w ∈ assignments n s) : w.length = n := by
      induction n generalizing w s with
      | zero => simpa [assignments] using congrArg List.length (Finset.mem_singleton.mp hm)
      | succ n ih =>
        obtain ⟨d, _, hh⟩ := Finset.mem_biUnion.mp hm
        obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hh
        simp [ih hw']
    have hlen := len ht
    have hnd := ((mem_assignments t _).mp (hlen.symm ▸ ht)).1
    split at hp
    next h =>
      simp only [Finset.mem_singleton] at hp
      subst p
      refine ⟨h.1, ?_⟩
      rw [h.2]
      apply sim_map
      intro x hx y hy hxy
      have ix := List.idxOf_lt_length_iff.mpr (List.mem_dedup.mpr hx)
      have iy := List.idxOf_lt_length_iff.mpr (List.mem_dedup.mpr hy)
      unfold colour at hxy
      rw [List.getD_eq_getElem _ _ (hlen ▸ ix), List.getD_eq_getElem _ _ (hlen ▸ iy)] at hxy
      exact (List.idxOf_inj (List.mem_dedup.mpr hx)).mp (hnd.getElem_inj_iff.mp hxy)
    next => simp at hp
  · rintro ⟨hp, h⟩
    obtain ⟨f, hf, hmap⟩ := sim_paint h
    let table := a.dedup.map f
    have htlen : table.length = a.dedup.length := by simp [table]
    have htmem : table ∈ assignments table.length (Finset.range 10) := by
      apply (mem_assignments _ _).mpr
      refine ⟨List.Nodup.map_on (fun x hx y hy => hf x (List.mem_dedup.mp hx) y (List.mem_dedup.mp hy))
        (List.nodup_dedup a), ?_⟩
      intro d hd
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hd
      apply Finset.mem_range.mpr
      apply Nat.digits_lt_base (by decide : 1 < 10)
      rw [← hmap]
      exact List.mem_map_of_mem (List.mem_dedup.mp hx)
    refine ⟨table, htlen ▸ htmem, ?_⟩
    have same : a.map (colour a table) = a.map f := by
      apply List.map_congr_left
      intro x hx
      have hi := List.idxOf_lt_length_iff.mpr (List.mem_dedup.mpr hx)
      simp only [colour, List.getD_eq_getElem _ _ (htlen ▸ hi), table, List.getElem_map,
        List.getElem_idxOf hi]
    simp only [same, hmap, Nat.ofDigits_digits, hp, and_self, if_true, Finset.mem_singleton]

/-- Any previous class can be used again, or a new one can be introduced.
Patterns with more than ten classes have no admissible digit assignments. -/
private def shapes : ℕ → ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | n+1, k => (Finset.range (k+1)).biUnion fun j =>
      (shapes n (max k (j+1))).image (List.cons j)

private theorem shape_exists (w names : List ℕ) (hn : names.Nodup) :
    ∃ t ∈ shapes w.length names.length, ∃ extra : List ℕ,
      (names ++ extra).Nodup ∧ (∀ j ∈ t, j < (names ++ extra).length) ∧
        t.map (fun j => (names ++ extra).getD j 0) = w := by
  induction w generalizing names with
  | nil => exact ⟨[], by simp [shapes], [], by simpa using hn, by simp, by simp⟩
  | cons x xs ih =>
    by_cases h : x ∈ names
    · obtain ⟨t, ht, extra, hnd, hb, hm⟩ := ih names hn
      let j := names.idxOf x
      have hj : j < names.length := List.idxOf_lt_length_iff.mpr h
      refine ⟨j::t, Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega),
        Finset.mem_image.mpr ⟨t, ?_, rfl⟩⟩, extra, hnd, ?_, ?_⟩
      · simpa [Nat.max_eq_left (show j+1 ≤ names.length by omega)] using ht
      · exact List.forall_mem_cons.mpr ⟨by simp; omega, hb⟩
      · have eq : (names++extra).getD j 0 = x := by
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hj]
          exact List.getElem_idxOf hj
        rw [List.map_cons, eq, hm]
    · have hnd : (names ++ [x]).Nodup := by
        rw [List.nodup_append_comm]; simpa using (List.nodup_cons.mpr ⟨h, hn⟩)
      obtain ⟨t, ht, extra, hn', hb, hm⟩ := ih (names ++ [x]) hnd
      let j := names.length
      refine ⟨j::t, Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by simp [j]),
        Finset.mem_image.mpr ⟨t, ?_, rfl⟩⟩, x::extra, ?_, ?_, ?_⟩
      · simpa [j] using ht
      · simpa using hn'
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · simp [j]
        · simpa using hb i hi
      · have eq : (names++x::extra).getD j 0 = x := by
          rw [List.getD_eq_getElem _ _ (by simp [j]), List.getElem_append_right (by simp [j])]
          simp [j]
        rw [List.map_cons, eq]
        exact congrArg (List.cons x) (by simpa only [List.append_assoc, List.singleton_append] using hm)

private theorem shape_similar (w : List ℕ) : ∃ t ∈ shapes w.length 0, Similar t w := by
  obtain ⟨t, ht, table, hnd, hb, hm⟩ := shape_exists w [] (by simp)
  simp only [List.nil_append, List.length_nil] at *
  refine ⟨t, ht, hm ▸ sim_map t _ ?_⟩
  intro i hi j hj h
  rw [List.getD_eq_getElem _ _ (hb i hi), List.getD_eq_getElem _ _ (hb j hj)] at h
  exact hnd.getElem_inj_iff.mp h

/-- Expand an outside-to-center half-word around its final digit. -/
private def mirror (w : List ℕ) : List ℕ := w ++ w.dropLast.reverse

private theorem map_mirror (f : ℕ → ℕ) (w : List ℕ) : (mirror w).map f = mirror (w.map f) := by
  simp [mirror, List.map_reverse, List.dropLast_eq_take, List.map_take]

private theorem mirror_similar {a b : List ℕ} (h : Similar a b) :
    Similar (mirror a) (mirror b) := by
  obtain ⟨f, hf, rfl⟩ := sim_paint h
  rw [← map_mirror]
  apply sim_map
  have sub {d : ℕ} (hd : d ∈ mirror a) : d ∈ a := by
    rcases List.mem_append.mp hd with hl | hr
    · exact hl
    · exact List.dropLast_subset _ (List.mem_reverse.mp hr)
  exact fun x hx y hy => hf x (sub hx) y (sub hy)

private theorem reconstruct {w : List ℕ} {h : ℕ} (hpal : w.reverse = w)
    (hsize : w.length = 2*h+1) : mirror (w.take (h+1)) = w := by
  have dl : (w.take (h+1)).dropLast = w.take h := by
    rw [List.dropLast_eq_take, List.length_take, Nat.min_eq_left (by omega), List.take_take]
    simp
  have rev : (w.take h).reverse = w.drop (h+1) := by
    rw [List.reverse_take, hpal, hsize, show 2*h+1-h=h+1 by omega]
  rw [mirror, dl, rev, List.take_append_drop]

private theorem mirror_reverse (w : List ℕ) : (mirror w).reverse = mirror w := by
  induction w using List.reverseRecOn <;> simp [mirror, List.reverse_append, List.append_assoc]

private theorem shapes_length {n k : ℕ} {t : List ℕ} (ht : t ∈ shapes n k) : t.length = n := by
  induction n generalizing k t with
  | zero => have h := Finset.mem_singleton.mp ht; rw [h]; rfl
  | succ n ih =>
    obtain ⟨j, _, h⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h
    simp [ih hs]

/-- Only a class containing exactly one prime contributes a term. -/
private def singletonPrimes (t : List ℕ) : Finset ℕ :=
  let c := primeClass (mirror t)
  if c.card = 1 then c else ∅

private theorem mem_singleton {t : List ℕ} {p : ℕ} :
    p ∈ singletonPrimes t ↔ IsTerm p ∧ Similar (mirror t) (Nat.digits 10 p) := by
  simp only [singletonPrimes]
  constructor
  · intro h
    split at h
    next size =>
      obtain ⟨hp, hs⟩ := (mem_primeClass _ _).mp h
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp size
      obtain ⟨f, _, hf⟩ := sim_paint hs
      have hpal : (Nat.digits 10 p).reverse = Nat.digits 10 p := by
        rw [← hf, ← List.map_reverse, mirror_reverse]
      refine ⟨⟨hp, hpal, fun q hq hsame => ?_⟩, hs⟩
      have hq' := (mem_primeClass _ q).mpr ⟨hq, sim_trans hs hsame⟩
      rw [ha, Finset.mem_singleton] at h hq'
      exact hq'.trans h.symm
    next => simp at h
  · rintro ⟨⟨hp, _, hu⟩, hs⟩
    have hm := (mem_primeClass _ _).mpr ⟨hp, hs⟩
    have eq : primeClass (mirror t) = {p} := by
      ext q
      simp only [Finset.mem_singleton]
      constructor
      · intro hq
        obtain ⟨hq',hs'⟩ := (mem_primeClass _ _).mp hq
        exact hu q hq' (sim_trans (sim_symm hs) hs')
      · rintro rfl; exact hm
    simp [eq]

/-- Terms having 2h+1 digits. The only shapes visited are partitions of an
outside-to-center half-word; no primality search over all integers is needed. -/
private def oddTerms (h : ℕ) : Finset ℕ :=
  (shapes (h+1) 0).biUnion singletonPrimes

theorem mem_oddTerms (h p : ℕ) :
    p ∈ oddTerms h ↔ IsTerm p ∧ (Nat.digits 10 p).length = 2*h+1 := by
  constructor
  · intro hp
    obtain ⟨t, ht, hsing⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨term, hs⟩ := mem_singleton.mp hsing
    have len := shapes_length ht
    refine ⟨term, hs.1.symm.trans ?_⟩
    simp [mirror, len]; omega
  · rintro ⟨term, len⟩
    let w := (Nat.digits 10 p).take (h+1)
    have wlen : w.length = h+1 := by simp only [w, List.length_take, len]; omega
    obtain ⟨t, ht, hs⟩ := shape_similar w
    have hm := mirror_similar hs
    rw [show mirror w = Nat.digits 10 p from reconstruct term.2.1 len] at hm
    exact Finset.mem_biUnion.mpr ⟨t, wlen ▸ ht, mem_singleton.mpr ⟨term, hm⟩⟩

private theorem eleven_term : IsTerm 11 := by
  have hc : primeClass [1,1] = {11} := by decide +kernel
  refine ⟨by decide, by decide, fun q hq hs => ?_⟩
  have hsim : Similar [1,1] (Nat.digits 10 q) := by
    change Similar (Nat.digits 10 11) (Nat.digits 10 q)
    exact hs
  have h := (mem_primeClass _ _).mpr ⟨hq, hsim⟩
  rwa [hc, Finset.mem_singleton] at h

private def total : ℕ → Finset ℕ
  | 0 => {11}
  | n+1 => total n ∪ oddTerms n

private theorem mem_total (h p : ℕ) :
    p ∈ total h ↔ p = 11 ∨ ∃ j < h, IsTerm p ∧ (Nat.digits 10 p).length = 2*j+1 := by
  induction h with
  | zero => simp [total]
  | succ h ih =>
    rw [total, Finset.mem_union, ih, mem_oddTerms]
    constructor
    · rintro ((h' | ⟨j, hj, hj'⟩) | hh)
      · exact Or.inl h'
      · exact Or.inr ⟨j, by omega, hj'⟩
      · exact Or.inr ⟨h, by omega, hh⟩
    · rintro (h' | ⟨j, hj, hj'⟩)
      · exact Or.inl (Or.inl h')
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with ht | rfl
        · exact Or.inl (Or.inr ⟨j, ht, hj'⟩)
        · exact Or.inr hj'

private theorem total_card_succ (h : ℕ) :
    (total (h+1)).card = (total h).card + (oddTerms h).card := by
  apply Finset.card_union_of_disjoint
  rw [Finset.disjoint_left]
  intro p hp ho
  obtain ⟨_, l⟩ := (mem_oddTerms h p).mp ho
  rcases (mem_total h p).mp hp with rfl | ⟨j,hj,_,lj⟩
  · have hd : (Nat.digits 10 11).length = 2 := by decide
    omega
  · omega

private theorem count_below (h : ℕ) (hh : 0 < h) :
    Set.ncard {p : ℕ | IsTerm p ∧ p < 100^h} = (total h).card := by
  have ten : 100^h = 10^(2*h) := by rw [pow_mul]; rfl
  have eq : {p : ℕ | IsTerm p ∧ p < 100^h} = (total h : Set ℕ) := by
    ext p
    change (IsTerm p ∧ p < 100^h) ↔ p ∈ total h
    rw [mem_total, ten, ← Nat.digits_length_le_iff (by decide : 1 < 10)]
    constructor
    · rintro ⟨term, bound⟩
      rcases Nat.even_or_odd (Nat.digits 10 p).length with even | odd
      · have hd := Nat.eleven_dvd_of_palindrome (List.Palindrome.of_reverse_eq term.2.1) even
        rcases term.1.eq_one_or_self_of_dvd _ hd with h1 | hs
        · norm_num at h1
        · exact Or.inl hs.symm
      · obtain ⟨j,hj⟩ := odd
        exact Or.inr ⟨j, by omega, term, by omega⟩
    · rintro (rfl | ⟨j,hj,term,hl⟩)
      · exact ⟨eleven_term, by change 2 ≤ 2*h; omega⟩
      · exact ⟨term, by omega⟩
  rw [eq, Set.ncard_coe_finset]

/-- Singleton prime classes with at most three distinct digits. -/
private def fewDigits (h : ℕ) : Finset ℕ :=
  ((shapes (h+1) 0).filter fun t => t.dedup.length ≤ 3).biUnion singletonPrimes

/-- First five odd lengths, from one to nine digits. -/
def H1 : Prop := ∀ h : Fin 5, oddTerms h.val = ∅

/-- Counts for patterns using at most three digits, by odd length 11 through 23. -/
def H2 : Prop := ∀ j : Fin 7, (fewDigits (j.val+5)).card =
    ([3,12,3,73,157,167,677] : List ℕ)[j.val]!

/-- Any remaining pattern represents either no prime or at least two. -/
def H3 : Prop := ∀ h : ℕ, 5 ≤ h → h ≤ 11 → ∀ t ∈ shapes (h+1) 0,
    3 < t.dedup.length → (primeClass (mirror t)).card ≠ 1

section FiniteCounts

private theorem few_eq {h : ℕ}
    (hb : ∀ t ∈ shapes (h+1) 0, 3 < t.dedup.length → (primeClass (mirror t)).card ≠ 1) :
    oddTerms h = fewDigits h := by
  ext p
  constructor
  · intro hp
    obtain ⟨t,ht,hp⟩ := Finset.mem_biUnion.mp hp
    refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, ?_⟩, hp⟩
    by_contra! h
    simp [singletonPrimes, hb t ht h] at hp
  · intro hp
    obtain ⟨t,ht,hp⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_biUnion.mpr ⟨t, (Finset.mem_filter.mp ht).1, hp⟩

end FiniteCounts

private def matchPattern (a b : List ℕ) : Bool :=
  a.length == b.length && (List.range a.length).all fun i =>
    (List.range a.length).all fun j =>
      (a.getD i 0 == a.getD j 0) == (b.getD i 0 == b.getD j 0)

private theorem similar_of_match (a b : List ℕ) (h : matchPattern a b = true) : Similar a b := by
  simp [matchPattern, List.all_eq_true] at h
  exact ⟨h.1, fun i j hi hj => h.2 i hi j hj⟩

private def validPair (r : List ℕ × ℕ × ℕ) : Bool :=
  r.2.1 != r.2.2 &&
    matchPattern (mirror r.1) (Nat.digits 10 r.2.1) &&
    matchPattern (mirror r.1) (Nat.digits 10 r.2.2)

private theorem empty_of_pair {t : List ℕ} {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hh : validPair (t,p,q) = true) :
    singletonPrimes t = ∅ := by
  simp only [validPair, Bool.and_eq_true, bne_iff_ne] at hh
  rcases hh with ⟨⟨hne,hsp⟩,hsq⟩
  have pm := (mem_primeClass (mirror t) p).mpr ⟨hp, similar_of_match _ _ hsp⟩
  have qm := (mem_primeClass (mirror t) q).mpr ⟨hq, similar_of_match _ _ hsq⟩
  have hs : (primeClass (mirror t)).card ≠ 1 := by
    intro h
    obtain ⟨a,ha⟩ := Finset.card_eq_one.mp h
    rw [ha,Finset.mem_singleton] at pm qm
    exact hne (pm.trans qm.symm)
  simp [singletonPrimes,hs]
/-- A common divisor certificate for every leading-zero-free painting. -/
private def properDivisor (z : List ℕ × ℕ) : Bool :=
  let a := mirror z.1
  decide (1 < z.2 ∧ ∀ t ∈ assignments a.dedup.length (Finset.range 10),
    let w := a.map (colour a t)
    let n := Nat.ofDigits 10 w
    Nat.digits 10 n ≠ w ∨ z.2 < n ∧ z.2 ∣ n)

private theorem empty_of_divisor {t : List ℕ} {d : ℕ} (hd : properDivisor (t,d) = true) :
    singletonPrimes t = ∅ := by
  simp only [properDivisor, decide_eq_true_eq] at hd
  have hc : primeClass (mirror t) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨table,ht,hm⟩ := Finset.mem_biUnion.mp hp
    dsimp only at hm
    split at hm
    next hs =>
      have cut := hd.2 table ht
      rcases cut with bad | ⟨hlt,hdiv⟩
      · exact bad hs.2
      · rcases hs.1.eq_one_or_self_of_dvd _ hdiv with h | h <;> omega
    next => simp at hm
  simp [singletonPrimes, hc]


/-- A certificate for the short patterns consists of a pair of primes for
each class that has several, and a short list of directly exhausted classes.
The coverage test checks the entire pattern generator through half-length 5. -/
theorem verify_short (twins : List (List ℕ × ℕ × ℕ)) (zeroShapes : List (List ℕ × ℕ))
    (pr : ∀ r ∈ twins, r.2.1.Prime ∧ r.2.2.Prime)
    (verified : twins.all validPair = true)
    (cover : ∀ j : Fin 5, ∀ s ∈ shapes (j.val+1) 0,
      (zeroShapes.any (fun z => z.1 == s) || twins.any (fun r => r.1 == s)) = true)
    (empty : zeroShapes.all properDivisor = true) : H1 := by
  intro h
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨t,ht,hs⟩ := Finset.mem_biUnion.mp hp
  have hh := cover h t ht
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hh
  rcases hh with ⟨⟨s,d⟩,hz,rfl⟩ | ⟨⟨s,q,r⟩,hm,rfl⟩
  · have he := empty_of_divisor (List.all_eq_true.mp empty _ hz)
    rw [he] at hs
    exact Finset.notMem_empty _ hs
  · have hv := List.all_eq_true.mp verified _ hm
    rw [empty_of_pair (pr _ hm).1 (pr _ hm).2 hv] at hs
    exact Finset.notMem_empty _ hs

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a376118.main := by
  intro h1 h2 h3
  have small (j : Fin 5) : (oddTerms j.val).card = 0 := by rw [h1 j]; rfl
  have large (j : Fin 7) : (oddTerms (j.val+5)).card = ([3,12,3,73,157,167,677] : List ℕ)[j.val]! := by
    rw [few_eq (h3 (j.val+5) (by omega) (by have := j.isLt; omega))]
    exact h2 j
  have base : (total 0).card = 1 := by rfl
  have additions := total_card_succ
  rw [count_below 9 (by decide), count_below 10 (by decide), count_below 11 (by decide),
    count_below 12 (by decide)]
  -- The small list of length counts is summed at the four requested cutoffs.
  have hs0 : (oddTerms 0).card = 0 := small 0
  have hs1 : (oddTerms 1).card = 0 := small 1
  have hs2 : (oddTerms 2).card = 0 := small 2
  have hs3 : (oddTerms 3).card = 0 := small 3
  have hs4 : (oddTerms 4).card = 0 := small 4
  have hs5 : (oddTerms 5).card = 3 := large 0
  have hs6 : (oddTerms 6).card = 12 := large 1
  have hs7 : (oddTerms 7).card = 3 := large 2
  have hs8 : (oddTerms 8).card = 73 := large 3
  have hs9 : (oddTerms 9).card = 157 := large 4
  have hs10 : (oddTerms 10).card = 167 := large 5
  have hs11 : (oddTerms 11).card = 677 := large 6
  have ha0 : (total 1).card = (total 0).card + (oddTerms 0).card := additions 0
  have ha1 : (total 2).card = (total 1).card + (oddTerms 1).card := additions 1
  have ha2 : (total 3).card = (total 2).card + (oddTerms 2).card := additions 2
  have ha3 : (total 4).card = (total 3).card + (oddTerms 3).card := additions 3
  have ha4 : (total 5).card = (total 4).card + (oddTerms 4).card := additions 4
  have ha5 : (total 6).card = (total 5).card + (oddTerms 5).card := additions 5
  have ha6 : (total 7).card = (total 6).card + (oddTerms 6).card := additions 6
  have ha7 : (total 8).card = (total 7).card + (oddTerms 7).card := additions 7
  have ha8 : (total 9).card = (total 8).card + (oddTerms 8).card := additions 8
  have ha9 : (total 10).card = (total 9).card + (oddTerms 9).card := additions 9
  have ha10 : (total 11).card = (total 10).card + (oddTerms 10).card := additions 10
  have ha11 : (total 12).card = (total 11).card + (oddTerms 11).card := additions 11
  omega


end OMA.R_oeis_a376118_R2
