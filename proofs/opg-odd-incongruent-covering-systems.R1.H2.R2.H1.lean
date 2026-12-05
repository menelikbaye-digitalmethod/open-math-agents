import OMAReductions.R_opg_odd_incongruent_covering_systems_R1_H2_R2
import Mathlib

/-!
After excluding the at most one forbidden singleton residue per prime,
restrict to the sizes given by the twelve smallest odd primes. Every
larger support forbids at most one cylinder. The counting bound trims
each cylinder against earlier cylinders on disjoint coordinates. Among
the first three cylinders, two necessarily agree at their shared
binary coordinate, giving an additional overlap.
-/

open Finset

namespace OMA.OddCoverTwelve

private abbrev Coord := Fin 12
private def width (i : Coord) : ℕ := ![2, 4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40] i
private abbrev Value (i : Coord) := Fin (width i)
private abbrev Assignment := (i : Coord) → Value i
private abbrev Mask := Fin 4096

private def support (m : Mask) : Finset Coord := univ.filter fun i => m.val.testBit i.val
private def mass (S : Finset Coord) : ℕ := ∏ i ∈ S, width i
private def total : ℕ := mass univ

private noncomputable def allAssignments : Finset Assignment := @univ _ (Fintype.ofFinite Assignment)

private theorem mem_assignments (x : Assignment) : x ∈ allAssignments :=
  @mem_univ _ (Fintype.ofFinite Assignment) x

private noncomputable def event (S : Finset Coord) (v : Assignment) : Finset Assignment :=
  allAssignments.filter fun x => ∀ i ∈ S, x i = v i

private def DependsOn (S : Finset Coord) (F : Finset Assignment) : Prop :=
  ∀ x y : Assignment, (∀ i ∈ S, x i = y i) → (x ∈ F ↔ y ∈ F)

private theorem event_depends (S : Finset Coord) (v : Assignment) : DependsOn S (event S v) := by
  intro x y h
  simp only [event, mem_filter, mem_assignments, true_and]
  exact forall₂_congr fun i hi => by rw [h i hi]

private theorem card_inside (S : Finset Coord) :
    Fintype.card ((i : S) → Value i.1) = mass S := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  exact prod_attach S width

private theorem mass_pos (S : Finset Coord) : 0 < mass S := by
  apply prod_pos
  have width_pos : ∀ i, 0 < width i := by decide
  exact fun i _ => width_pos i

private theorem card_assignments : allAssignments.card = total := by
  change @Fintype.card Assignment (Fintype.ofFinite Assignment) = total
  rw [@Fintype.card_congr Assignment Assignment (Fintype.ofFinite Assignment) inferInstance (Equiv.refl _)]
  simp [Fintype.card_pi, total, mass]

/-- If `F` depends only on coordinates outside `S`, fixing the values in `S`
shrinks its cardinality by the size of the product on `S`. -/
private theorem card_inter_event (S U : Finset Coord) (v : Assignment) (F : Finset Assignment)
    (hF : DependsOn U F) (hUS : Disjoint U S) :
    (F ∩ event S v).card = F.card / mass S := by
  classical
  let Inside := (i : {i : Coord // i ∈ S}) → Value i.1
  let Outside := (i : {i : Coord // i ∉ S}) → Value i.1
  let e : Assignment ≃ Inside × Outside := Equiv.piEquivPiSubtypeProd (· ∈ S) Value
  let a : Inside := fun i => v i.1
  let rest : Finset Outside := univ.filter fun y => e.symm (a, y) ∈ F
  have hmem (x : Assignment) : x ∈ F ↔ (e x).2 ∈ rest := by
    have hF' := hF x (e.symm (a, (e x).2)) (fun i hi => by
      have hn := (disjoint_left.mp hUS hi : i ∉ S)
      simp [e, Equiv.piEquivPiSubtypeProd, hn])
    simpa [rest] using hF'
  have hevent (x : Assignment) : x ∈ event S v ↔ (e x).1 = a := by
    simp only [event, mem_filter, mem_assignments, true_and]
    exact ⟨fun h => funext (fun ⟨i, hi⟩ => h i hi), fun h i hi => congrFun h ⟨i, hi⟩⟩
  have hmap : F.map e.toEmbedding = (univ : Finset Inside) ×ˢ rest := by
    ext x
    have := hmem (e.symm x)
    simpa [mem_map_equiv] using this
  have hmapInter : (F ∩ event S v).map e.toEmbedding = {a} ×ˢ rest := by
    ext x
    have hm := hmem (e.symm x)
    have he := hevent (e.symm x)
    simp only [mem_map_equiv, mem_inter, hm, he, Equiv.apply_symm_apply, mem_product,
      mem_singleton, and_comm]
  have h₁ := congrArg Finset.card hmap
  have h₂ := congrArg Finset.card hmapInter
  rw [card_map, card_product, card_univ, card_inside S] at h₁
  simp only [card_map, card_product, card_singleton, one_mul] at h₂
  rw [h₂, h₁, Nat.mul_comm, Nat.mul_div_cancel _ (mass_pos S)]

private theorem card_event (S : Finset Coord) (v : Assignment) :
    (event S v).card = total / mass S := by
  have d : DependsOn ∅ allAssignments :=
    fun x y _ => iff_of_true (mem_assignments x) (mem_assignments y)
  have hs : event S v ⊆ allAssignments := filter_subset _ _
  have h := card_inter_event S ∅ v allAssignments d (by simp)
  rwa [inter_eq_right.mpr hs, card_assignments] at h

private noncomputable def trim (b : Mask → Assignment) (U : Finset Coord) (F : Finset Assignment) :
    List Mask → Finset Assignment
  | [] => F
  | t :: ts =>
    if Disjoint U (support t) then trim b (U ∪ support t) (F \ event (support t) (b t)) ts
    else trim b U F ts

private def trimCount (U : Finset Coord) (n : ℕ) : List Mask → ℕ
  | [] => n
  | t :: ts =>
    if Disjoint U (support t) then trimCount (U ∪ support t) (n - n / mass (support t)) ts
    else trimCount U n ts

private theorem trim_keeps (b : Mask → Assignment) (U : Finset Coord) (F : Finset Assignment)
    (ts : List Mask) (x : Assignment) (hx : x ∈ F)
    (avoid : ∀ t ∈ ts, x ∉ event (support t) (b t)) : x ∈ trim b U F ts := by
  induction ts generalizing U F with
  | nil => exact hx
  | cons t ts ih =>
    rw [trim]
    have ha : ∀ t ∈ ts, x ∉ event (support t) (b t) := fun q hq => avoid q (by simp [hq])
    split
    · exact ih _ _ (mem_sdiff.mpr ⟨hx, avoid t (by simp)⟩) ha
    · exact ih _ _ hx ha

private theorem card_trim (b : Mask → Assignment) (U : Finset Coord) (F : Finset Assignment)
    (ts : List Mask) (hF : DependsOn U F) : (trim b U F ts).card = trimCount U F.card ts := by
  induction ts generalizing U F with
  | nil => rfl
  | cons t ts ih =>
    rw [trim, trimCount]
    split_ifs with hd
    · have hdep : DependsOn (U ∪ support t) (F \ event (support t) (b t)) := by
        intro x y hxy
        simp only [mem_sdiff]
        rw [hF x y (fun i hi => hxy i (mem_union_left _ hi)),
          event_depends _ _ x y (fun i hi => hxy i (mem_union_right _ hi))]
      rw [ih _ _ hdep, card_sdiff, inter_comm (event _ _), card_inter_event _ _ _ _ hF hd]
    · exact ih _ _ hF

private def anchors : List Mask := [3, 5, 9, 6, 10, 12]
private def largeMasks : Finset Mask := univ.filter fun m =>
  2 ≤ (support m).card ∧ m ≠ 3 ∧ m ≠ 5 ∧ m ≠ 9
private def prior (s : Mask) := anchors.takeWhile (· != s)
private noncomputable def events (b : Mask → Assignment) (s : Mask) := event (support s) (b s)
private noncomputable def smallUnion (b : Mask → Assignment) := events b 3 ∪ events b 5 ∪ events b 9
private noncomputable def remaining (b : Mask → Assignment) (s : Mask) : Finset Assignment :=
  trim b (support s) (events b s) (prior s)
private def remainingCount (s : Mask) : ℕ :=
  trimCount (support s) (total / mass (support s)) (prior s)

private theorem card_remaining (b : Mask → Assignment) (s : Mask) :
    (remaining b s).card = remainingCount s := by
  unfold remaining remainingCount events
  rw [card_trim _ _ _ _ (event_depends _ _), card_event]

set_option maxRecDepth 12000 in
private theorem compatible_overlap (b : Mask → Assignment) (s t : Mask)
    (h : b s 0 = b t 0)
    (hcoord : ∀ i ∈ support s, i ∈ support t → i = 0)
    (hsize : total / 120 ≤ total / mass (support s ∪ support t)) :
    total / 120 ≤ (events b s ∩ events b t).card := by
  let w : Assignment := fun i => if i ∈ support s then b s i else b t i
  have hs : event (support s ∪ support t) w ⊆ events b s ∩ events b t := by
    intro x hx
    simp only [event, mem_filter, mem_assignments, true_and] at hx
    simp only [events, event, mem_inter, mem_filter, mem_assignments, true_and]
    constructor
    · intro i hi
      simpa [w, hi] using hx i (mem_union_left _ hi)
    · intro i hi
      have hh := hx i (mem_union_right _ hi)
      by_cases hm : i ∈ support s
      · have e := hcoord i hm hi
        subst i
        simpa [w, hm, h] using hh
      · simpa [w, hm] using hh
  have hcard := card_le_card hs
  rw [card_event] at hcard
  exact hsize.trans hcard

set_option maxRecDepth 12000 in
private theorem card_smallUnion (b : Mask → Assignment) :
    (smallUnion b).card + total / 120 ≤ total / mass (support 3) +
      total / mass (support 5) + total / mass (support 9) := by
  have bound (A B C : Finset Assignment) (h : total / 120 ≤ (A ∩ B).card) :
      (A ∪ B ∪ C).card + total / 120 ≤ A.card + B.card + C.card := by
    have hu := card_union_add_card_inter A B
    have hv := card_union_le (A ∪ B) C
    omega
  have hcases : b 3 0 = b 5 0 ∨ b 3 0 = b 9 0 ∨ b 5 0 = b 9 0 := by
    have hex : ∀ a b c : Value 0, a = b ∨ a = c ∨ b = c := by decide
    exact hex _ _ _
  unfold smallUnion
  have e3 : (events b 3).card = total / mass (support 3) := card_event _ _
  have e5 : (events b 5).card = total / mass (support 5) := card_event _ _
  have e9 : (events b 9).card = total / mass (support 9) := card_event _ _
  rw [← e3, ← e5, ← e9]
  rcases hcases with h | h | h
  · exact bound _ _ _ (compatible_overlap b 3 5 h (by decide) (by decide))
  · have h' := bound (events b 3) (events b 9) (events b 5)
      (compatible_overlap b 3 9 h (by decide) (by decide))
    rw [union_assoc, union_comm (events b 9) (events b 5), ← union_assoc] at h'
    omega
  · have h' := bound (events b 5) (events b 9) (events b 3)
      (compatible_overlap b 5 9 h (by decide) (by decide))
    rw [union_comm (events b 5 ∪ events b 9) (events b 3), ← union_assoc] at h'
    omega

private theorem first_match (P : Mask → Prop) (l : List Mask) (h : ∃ s ∈ l, P s) :
    ∃ s ∈ l, P s ∧ ∀ t ∈ l.takeWhile (· != s), ¬ P t := by
  classical
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : P a
    · exact ⟨a, by simp, ha, by simp⟩
    · have ht : ∃ s ∈ l, P s := by
        obtain ⟨s, hs, hp⟩ := h
        rcases List.mem_cons.mp hs with rfl | hs
        · exact (ha hp).elim
        · exact ⟨s, hs, hp⟩
      obtain ⟨s, hs, hp, earlier⟩ := ih ht
      have hne : a ≠ s := fun e => ha (e.symm ▸ hp)
      refine ⟨s, by simp [hs], hp, ?_⟩
      have htest : (a != s) = true := by simpa using hne
      rw [List.takeWhile_cons_of_pos (p := fun (x : Mask) => x != s) (a := a) (l := l) htest]
      simp only [List.mem_cons]
      intro t ht
      rcases ht with rfl | ht
      · exact ha
      · exact earlier t ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem count_bound :
    total / mass (support 3) + total / mass (support 5) + total / mass (support 9) +
      (∑ s ∈ largeMasks, remainingCount s) < total + total / 120 := by
  decide +kernel

private def Hits (b : Mask → Assignment) (s : Mask) (x : Assignment) : Prop :=
  ∀ i ∈ support s, x i = b s i

private theorem mem_events (b : Mask → Assignment) (s : Mask) (x : Assignment) :
    x ∈ events b s ↔ Hits b s x := by
  simp only [events, event, Hits, mem_filter, mem_assignments, true_and]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem avoid_all  (b : Mask → Assignment) :
    ∃ x : Assignment, ∀ s : Mask, 2 ≤ (support s).card → ¬ Hits b s x := by
  classical
  let cover := smallUnion b ∪ largeMasks.biUnion (remaining b)
  have hcover (x : Assignment) (hx : ∃ s : Mask, 2 ≤ (support s).card ∧ Hits b s x) : x ∈ cover := by
    refine (Classical.em (∃ s ∈ anchors, Hits b s x)).elim ?_ ?_
    · intro ha
      obtain ⟨s, hs, hit, avoids⟩ := first_match (fun s => Hits b s x) anchors ha
      have hit' : x ∈ events b s := (mem_events b s x).mpr hit
      by_cases hs0 : s = 3 ∨ s = 5 ∨ s = 9
      · change x ∈ smallUnion b ∪ largeMasks.biUnion (remaining b)
        apply mem_union_left (largeMasks.biUnion (remaining b))
        rcases hs0 with e | e | e
        · exact mem_union_left _ (mem_union_left _ (e ▸ hit'))
        · exact mem_union_left _ (mem_union_right _ (e ▸ hit'))
        · exact mem_union_right _ (e ▸ hit')
      · change x ∈ smallUnion b ∪ largeMasks.biUnion (remaining b)
        apply mem_union_right (smallUnion b)
        apply mem_biUnion.mpr
        have hcard : 2 ≤ (support s).card := by
          simp only [anchors, List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hl : s ∈ largeMasks :=
          mem_filter.mpr ⟨mem_univ _, hcard, fun e => hs0 (.inl e),
            fun e => hs0 (.inr (.inl e)), fun e => hs0 (.inr (.inr e))⟩
        exact ⟨s, hl, trim_keeps b (support s) (events b s) (prior s) x hit'
          (fun t ht e => avoids t ht ((mem_events b t x).mp e))⟩
    · intro ha
      obtain ⟨s, hs, hit⟩ := hx
      change x ∈ smallUnion b ∪ largeMasks.biUnion (remaining b)
      apply mem_union_right (smallUnion b)
      apply mem_biUnion.mpr
      have avoid (t : Mask) (ht : t ∈ anchors) : ¬ Hits b t x := fun ht' => ha ⟨t, ht, ht'⟩
      have hm : s ∉ anchors := fun hs => avoid s hs hit
      have hl : s ∈ largeMasks :=
        mem_filter.mpr ⟨mem_univ _, hs,
          fun e => hm (e.symm ▸ (by decide : (3 : Mask) ∈ anchors)),
          fun e => hm (e.symm ▸ (by decide : (5 : Mask) ∈ anchors)),
          fun e => hm (e.symm ▸ (by decide : (9 : Mask) ∈ anchors))⟩
      exact ⟨s, hl, trim_keeps b (support s) (events b s) (prior s) x ((mem_events b s x).mpr hit)
        (fun t ht e => avoid t (List.takeWhile_subset _ ht) ((mem_events b t x).mp e))⟩
  have hbound : cover.card < allAssignments.card := by
    have hu := card_union_le (smallUnion b) (largeMasks.biUnion (remaining b))
    have hb := card_biUnion_le (s := largeMasks) (t := remaining b)
    simp only [card_remaining] at hb
    have hc := card_smallUnion b
    have hn := count_bound 
    rw [card_assignments]
    dsimp only [cover]
    omega
  obtain ⟨x, _, hnot⟩ := exists_mem_notMem_of_card_lt_card hbound
  refine ⟨x, ?_⟩
  intro s hs he
  exact hnot (hcover x ⟨s, hs, he⟩)
private def encodeBits : (n : ℕ) → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | n+1, f => Nat.bit (f 0) (encodeBits n (fun i => f (i+1)))

private theorem encode_lt (n : ℕ) (f : ℕ → Bool) : encodeBits n f < 2^n := by
  induction n generalizing f with
  | zero => simp [encodeBits]
  | succ n ih => simpa [encodeBits] using ih (fun i => f (i+1))

private theorem encode_bit {n i : ℕ} (f : ℕ → Bool) (h : i < n) :
    (encodeBits n f).testBit i = f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [encodeBits]
    | succ i => rw [encodeBits, Nat.testBit_bit_succ, ih _ (by omega)]

private theorem support_surj (S : Finset Coord) : ∃ s : Mask, support s = S := by
  let f (i : ℕ) : Bool := if h : i < 12 then decide ((⟨i, h⟩ : Coord) ∈ S) else false
  let s : Mask := ⟨encodeBits 12 f, encode_lt _ _⟩
  refine ⟨s, ?_⟩
  ext i
  simp only [support, mem_filter, mem_univ, true_and]
  change (encodeBits 12 f).testBit i.val = true ↔ i ∈ S
  rw [encode_bit f i.isLt]
  simp [f, i.isLt]

private theorem width_prime_bound (P : Finset ℕ) (hcard : P.card ≤ 12)
    (hprime : ∀ p ∈ P, p.Prime ∧ Odd p) (i : Fin P.card) :
    width (i.castLE hcard) + 1 ≤ P.orderEmbOfFin rfl i := by
  let j := i.castLE hcard
  have htable : ∀ t : Coord, ((range (width t + 1)).filter
      (fun p : ℕ => p.Prime ∧ Odd p)).card = t.val := by decide
  by_contra! h
  let bound := (range (width j + 1)).filter (fun p : ℕ => p.Prime ∧ Odd p)
  let e (t : Fin (i.val+1)) := P.orderEmbOfFin rfl (t.castLE (Nat.succ_le_of_lt i.isLt))
  have hinj : Function.Injective e := (P.orderEmbOfFin rfl).injective.comp (Fin.castLE_injective _)
  have hsub (t : Fin (i.val+1)) : e t ∈ bound := by
    have ht : t.castLE (Nat.succ_le_of_lt i.isLt) ≤ i := by exact Nat.le_of_lt_succ t.isLt
    have le := (P.orderEmbOfFin rfl).monotone ht
    exact mem_filter.mpr ⟨mem_range.mpr (le.trans_lt h), hprime _ (P.orderEmbOfFin_mem rfl _)⟩
  have hle := card_le_card_of_injOn e (s := (univ : Finset (Fin (i.val+1))))
    (t := bound) (fun t _ => hsub t) hinj.injOn
  have hb : bound.card = i.val := htable j
  rw [card_univ, Fintype.card_fin, hb] at hle
  omega

private theorem nonempty_values : ∀ i : Coord, 0 < width i := by decide

private def defaultAssignment : Assignment := fun i => ⟨0, nonempty_values i⟩

private def residue (p : ℕ) (hp : 0 < p) (a : ℤ) : Fin p :=
  ⟨(a % (p : ℤ)).toNat, by
    have hn : 0 ≤ a % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp.ne')
    have hlt : a % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hp)
    exact_mod_cast (show ((a % (p : ℤ)).toNat : ℤ) < (p : ℤ) from
      (Int.toNat_of_nonneg hn).symm ▸ hlt)⟩

private theorem residue_val (p : ℕ) (hp : 0 < p) (a : ℤ) :
    ((residue p hp a).val : ℤ) = a % (p : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne'))

private theorem equal_residue (p : ℕ) (hp : 0 < p) (a : ℤ) (b : Fin p)
    (h : (b.val : ℤ) ≡ a [ZMOD p]) : b = residue p hp a := by
  have he : (b.val : ℤ) < p := by exact_mod_cast b.isLt
  change (b.val : ℤ) % p = a % p at h
  rw [Int.emod_eq_of_lt (by positivity) he, ← residue_val p hp a] at h
  exact Fin.ext (Int.ofNat_inj.mp h)

private theorem no_cover
    (avoid : ∀ b : Mask → Assignment, ∃ x : Assignment,
      ∀ s : Mask, 2 ≤ (support s).card → ¬ ∀ i ∈ support s, x i = b s i) :
    ¬ ∃ (k : ℕ) (a : Fin k → ℤ) (n : Fin k → ℕ) (P : Finset ℕ),
      P.card ≤ 12 ∧
      (∀ i, Odd (n i) ∧ 1 < n i ∧ Squarefree (n i) ∧ (n i).primeFactors ⊆ P) ∧
      Function.Injective n ∧ (∀ x : ℤ, ∃ i, x ≡ a i [ZMOD (n i : ℤ)]) := by
  classical
  rintro ⟨k, a, n, P, hP, data, unique, covers⟩
  let primes := P.filter fun p => p.Prime ∧ Odd p
  have hsize : primes.card ≤ 12 := (card_filter_le _ _).trans hP
  let I := Fin primes.card
  let p : I ↪o ℕ := primes.orderEmbOfFin rfl
  let idx : I ↪ Coord := ⟨Fin.castLE hsize, Fin.castLE_injective hsize⟩
  have hmem (r : ℕ) (hr : r ∈ primes) : ∃ j : I, p j = r := by
    let iso := primes.orderIsoOfFin rfl
    refine ⟨iso.symm ⟨r, hr⟩, ?_⟩
    change (iso (iso.symm ⟨r, hr⟩)).val = r
    simp
  have hprime (j : I) : (p j).Prime :=
    (mem_filter.mp (primes.orderEmbOfFin_mem rfl j)).2.1
  have hpos (j : I) : 0 < p j := (hprime j).pos
  have hwidth (j : I) : width (idx j) ≤ p j - 1 := by
    have h := width_prime_bound primes hsize (fun r hr => (mem_filter.mp hr).2) j
    change width (idx j) + 1 ≤ p j at h
    omega
  have support_primes (i : Fin k) : (n i).primeFactors ⊆ primes := by
    intro r hr
    have facts := Nat.mem_primeFactors.mp hr
    have hodd := facts.1.odd_of_ne_two fun e => (data i).1.not_two_dvd_nat (e ▸ facts.2.1)
    exact mem_filter.mpr ⟨(data i).2.2.2 hr, facts.1, hodd⟩
  let T (i : Fin k) : Finset I := univ.filter fun j => p j ∈ (n i).primeFactors
  let S (i : Fin k) : Finset Coord := (T i).map idx
  have factors (i : Fin k) : (T i).map p.toEmbedding = (n i).primeFactors := by
    ext r
    simp only [mem_map, T, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, hjr⟩
      exact hjr ▸ hj
    · intro hr
      obtain ⟨j, rfl⟩ := hmem r (support_primes i hr)
      exact ⟨j, hr, rfl⟩
  have S_inj : Function.Injective S := by
    intro i j he
    have hT : T i = T j := map_injective idx he
    have pf : (n i).primeFactors = (n j).primeFactors := by rw [← factors i, ← factors j, hT]
    apply unique
    rw [← Nat.prod_primeFactors_of_squarefree (data i).2.2.1,
      ← Nat.prod_primeFactors_of_squarefree (data j).2.2.1, pf]
  have S_card (i) : (S i).card = (n i).primeFactors.card := by
    rw [← factors i, card_map]
    exact (card_map _).symm

  let forbidden (j : I) : Fin (p j) :=
    if h : ∃ i, n i = p j then residue (p j) (hpos j) (a h.choose) else ⟨0, hpos j⟩
  have forbidden_eq (j : I) (i : Fin k) (h : n i = p j) :
      forbidden j = residue (p j) (hpos j) (a i) := by
    have hex : ∃ i, n i = p j := ⟨i, h⟩
    have hi : hex.choose = i := unique (hex.choose_spec.trans h.symm)
    simp only [forbidden, dif_pos hex, hi]
  let allowed (j : I) : Finset (Fin (p j)) := univ.erase (forbidden j)
  have allowed_card (j : I) : (allowed j).card = p j - 1 := by simp [allowed]
  let enc (j : I) (v : Value (idx j)) : Fin (p j) :=
    (allowed j).orderEmbOfFin rfl (v.castLE ((hwidth j).trans (allowed_card j).ge))
  have enc_inj (j : I) : Function.Injective (enc j) :=
    ((allowed j).orderEmbOfFin rfl).injective.comp (Fin.castLE_injective _)
  have enc_allowed (j : I) (v : Value (idx j)) : enc j v ≠ forbidden j :=
    (mem_erase.mp ((allowed j).orderEmbOfFin_mem rfl _)).1

  let fits (s : Mask) (v : Assignment) : Prop :=
    ∃ i, S i = support s ∧ ∀ j ∈ T i, enc j (v (idx j)) = residue (p j) (hpos j) (a i)
  let bad (s : Mask) : Assignment :=
    if h : ∃ v, fits s v then h.choose else defaultAssignment
  obtain ⟨x, good⟩ := avoid bad
  let rem (j : I) : ℕ := (enc j (x (idx j))).val
  have coprime : Set.Pairwise (↑(univ : Finset I) : Set I) (fun j l => Nat.Coprime (p j) (p l)) := by
    intro j _ l _ hjl
    exact (Nat.coprime_primes (hprime j) (hprime l)).mpr (fun e => hjl (p.injective e))
  let z := Nat.chineseRemainderOfFinset rem p (univ : Finset I)
    (fun j _ => (hprime j).ne_zero) coprime
  obtain ⟨i, hit⟩ := covers z.val
  have hits (j : I) (hj : j ∈ T i) : enc j (x (idx j)) = residue (p j) (hpos j) (a i) := by
    have pf : p j ∈ (n i).primeFactors := (mem_filter.mp hj).2
    have dvdNat := (Nat.mem_primeFactors.mp pf).2.1
    have dvdInt : (p j : ℤ) ∣ (n i : ℤ) := by exact_mod_cast dvdNat
    have eq₁ := hit.of_dvd dvdInt
    have eq₂ := Int.natCast_modEq_iff.mpr (z.property j (mem_univ j))
    exact equal_residue _ _ _ _ (eq₂.symm.trans eq₁)

  have hlarge : 2 ≤ (S i).card := by
    by_contra! hsmall
    have hc : (n i).primeFactors.card ≤ 1 := by rw [← S_card i]; omega
    have hne : (n i).primeFactors.Nonempty := by
      by_contra h
      have hf : (n i).primeFactors = ∅ := not_nonempty_iff_eq_empty.mp h
      have hp := Nat.prod_primeFactors_of_squarefree (data i).2.2.1
      rw [hf, prod_empty] at hp
      have := (data i).2.1
      omega
    obtain ⟨r, hr⟩ := hne
    have heq : (n i).primeFactors = {r} := by
      ext s
      simp only [mem_singleton]
      exact ⟨fun hs => card_le_one.mp hc s hs r hr, fun e => e.symm ▸ hr⟩
    obtain ⟨j, rfl⟩ := hmem r (support_primes i hr)
    have hi : n i = p j := by
      rw [← Nat.prod_primeFactors_of_squarefree (data i).2.2.1, heq, prod_singleton]
    have hj : j ∈ T i := mem_filter.mpr ⟨mem_univ _, hr⟩
    exact enc_allowed j _ ((hits j hj).trans (forbidden_eq j i hi).symm)

  obtain ⟨s, hs⟩ := support_surj (S i)
  have hex : ∃ v, fits s v := ⟨x, i, hs.symm, hits⟩
  have hm : fits s (bad s) := by
    simpa only [bad, dif_pos hex] using hex.choose_spec
  obtain ⟨i', hs', hb⟩ := hm
  have hi' : i' = i := S_inj (hs'.trans hs)
  subst i'
  refine good s (hs.symm ▸ hlarge) ?_
  intro j hj
  rw [hs] at hj
  obtain ⟨l, hl, rfl⟩ := mem_map.mp hj
  exact enc_inj l ((hits l hl).trans (hb l hl).symm)

end OMA.OddCoverTwelve

open OMA.OddCoverTwelve in
theorem OMA.solution : OMA.R_opg_odd_incongruent_covering_systems_R1_H2_R2.H1 := by
  exact no_cover avoid_all
