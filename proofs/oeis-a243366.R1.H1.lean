import OMAReductions.R_oeis_a243366_R1

/-!
# Occurrences of UDUUDU in Dyck paths

This is the specialization of Proposition 7 of Manes, Sapounakis, Tasoulas and Tsikouras,
*General Results on the Enumeration of Strings in Dyck Paths* (2011), doi:10.37236/561.
The registered reduction by @minimumnz gives a marked-cluster interpretation.
Here the first-return split uses the two prefixes UDU and UUDU.
-/

namespace Dyck243

abbrev WordN (n : ℕ) := {p : DyckWord // p.semilength = n}

def bits (a : DyckWord) : List Bool := a.toList.map (fun s => decide (s = DyckStep.U))

def occ (a : DyckWord) : ℕ :=
  ((Finset.range ((bits a).length - 5)).filter
    (fun i => ((bits a).drop i).take 6 = [true,false,true,true,false,true])).card

def prefB (a : DyckWord) : Prop := [true,false,true] <+: bits a
def prefC (a : DyckWord) : Prop := [true,true,false,true] <+: bits a

/-- The outer variable records semilength. The inner coefficient ring records the statistic. -/
noncomputable def series (f : DyckWord → PowerSeries ℚ) : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.mk fun n => ∑ w : WordN n, f w.1

noncomputable def weight (p : DyckWord) : PowerSeries ℚ := PowerSeries.X ^ occ p

noncomputable def emptyWeight (p : DyckWord) : PowerSeries ℚ := if p = 0 then 1 else 0

noncomputable def split (f g : DyckWord → PowerSeries ℚ) (w : DyckWord) : PowerSeries ℚ :=
  if w = 0 then 0 else f w.insidePart * g w.outsidePart

end Dyck243

namespace Dyck243

lemma bits_zero : bits 0 = [] := rfl

lemma bits_pair (a b : DyckWord) :
    bits (a.nest + b) = true :: bits a ++ false :: bits b := by
  unfold bits
  change List.map _ ((DyckStep.U :: a.toList ++ [DyckStep.D]) ++ b.toList) = _
  simp

lemma bits_of_ne_zero {a : DyckWord} (ha : a ≠ 0) :
    ∃ l : List Bool, bits a = true :: l := by
  rw [← DyckWord.nest_insidePart_add_outsidePart ha, bits_pair]
  exact ⟨_, rfl⟩

lemma not_prefB_zero : ¬ prefB 0 := by simp [prefB, bits_zero]
lemma not_prefC_zero : ¬ prefC 0 := by simp [prefC, bits_zero]

lemma prefB_pair (a b : DyckWord) : prefB (a.nest + b) ↔ a = 0 ∧ b ≠ 0 := by
  rw [prefB, bits_pair]
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · simp [hb, bits_zero]
    · obtain ⟨l, hl⟩ := bits_of_ne_zero hb
      simp [bits_zero, hl, hb]
  · obtain ⟨l, hl⟩ := bits_of_ne_zero ha
    simp [hl, ha]

lemma prefC_pair (a b : DyckWord) : prefC (a.nest + b) ↔ prefB a := by
  by_cases ha : a = 0
  · simp [ha, prefC, prefB, bits_pair, bits_zero]
  · obtain ⟨x, y, rfl⟩ : ∃ x y : DyckWord, a = x.nest + y :=
      ⟨_, _, (DyckWord.nest_insidePart_add_outsidePart ha).symm⟩
    rw [prefB_pair, prefC, bits_pair, bits_pair]
    by_cases hx : x = 0
    · subst x
      by_cases hy : y = 0
      · simp [hy, bits_zero]
      · obtain ⟨l, hl⟩ := bits_of_ne_zero hy
        simp [bits_zero, hl, hy]
    · obtain ⟨l, hl⟩ := bits_of_ne_zero hx
      simp [hl, hx]

end Dyck243

namespace Dyck243

open scoped Classical

def listOcc : List Bool → ℕ
  | [] => 0
  | z :: zs =>
    (if (z :: zs).take 6 = [true, false, true, true, false, true] then 1 else 0) + listOcc zs

lemma listOcc_eq_card (w : List Bool) :
    listOcc w = ((Finset.range (w.length - 5)).filter
      (fun i => (w.drop i).take 6 = [true, false, true, true, false, true])).card := by
  induction w with
  | nil => simp [listOcc]
  | cons z zs ih =>
    by_cases h : 5 ≤ zs.length
    · have hlen : (z :: zs).length - 5 = (zs.length - 5) + 1 := by
        simp only [List.length_cons]
        omega
      rw [listOcc, ih, hlen]
      simp only [Finset.card_filter, Finset.sum_range_succ', List.drop_succ_cons, List.drop_zero]
      omega
    · have hn : (z :: zs).take 6 ≠ [true, false, true, true, false, true] := by
        intro heq
        have he := congrArg List.length heq
        simp only [List.length_take, List.length_cons, List.length_nil] at he
        omega
      have h₁ : (z :: zs).length - 5 = 0 := by
        simp only [List.length_cons]
        omega
      have h₂ : zs.length - 5 = 0 := by omega
      rw [listOcc, if_neg hn, ih, h₁, h₂]
      simp

private lemma doubleD_take (w b : List Bool) :
    (w ++ false :: false :: b).take 6 = [true,false,true,true,false,true] ↔
      (w ++ [false]).take 6 = [true,false,true,true,false,true] := by
  rcases w with _ | ⟨a, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, w⟩⟩⟩⟩⟩⟩ <;>
    simp [List.take]

private lemma doubleD_listOcc (w b : List Bool) :
    listOcc (w ++ false :: false :: b) = listOcc (w ++ [false]) + listOcc b := by
  induction w with
  | nil => simp [listOcc, List.take]
  | cons z zs ih =>
    change (if ((z :: zs) ++ false :: false :: b).take 6 = _ then _ else _) +
        listOcc (zs ++ false :: false :: b) =
      ((if ((z :: zs) ++ [false]).take 6 = _ then _ else _) + listOcc (zs ++ [false])) + listOcc b
    rw [if_congr (doubleD_take (z :: zs) b) rfl rfl, ih]
    omega

private lemma bits_lastD_occ {a : DyckWord} (ha : a ≠ 0) : ∃ t, bits a = t ++ [false] := by
  have hn := DyckWord.toList_ne_nil.mpr ha
  refine ⟨a.toList.dropLast.map (fun s => decide (s = DyckStep.U)), ?_⟩
  have h := a.toList.dropLast_append_getLast hn
  rw [a.getLast_eq_D hn] at h
  simpa [bits] using congrArg (List.map (fun s => decide (s = DyckStep.U))) h.symm

/-- In U a D b, a nonempty interior starts with U and ends with D. The initial UU and the
    final DD rule out all new occurrences. An empty interior adds one precisely for prefix UUDU in b. -/
lemma occ_pair (a b : DyckWord) :
    occ (a.nest + b) = occ a + occ b + (if a = 0 ∧ prefC b then 1 else 0) := by
  simp only [occ, ← listOcc_eq_card, bits_pair, List.cons_append]
  by_cases ha : a = 0
  · subst a
    change listOcc (true :: false :: bits b) = listOcc [] + listOcc (bits b) + _
    have hc : (bits b).take 4 = [true,true,false,true] ↔ prefC b := by
      change _ ↔ [true,true,false,true] <+: bits b
      rw [List.prefix_iff_eq_take]
      exact eq_comm
    simp [listOcc, List.take_succ_cons, hc, Nat.add_comm]
  · obtain ⟨s, hs⟩ := bits_of_ne_zero ha
    obtain ⟨t, ht⟩ := bits_lastD_occ ha
    have hn : (true :: (bits a ++ false :: bits b)).take 6 ≠
        [true,false,true,true,false,true] := by simp [hs, List.take]
    simp only [listOcc, if_neg hn, zero_add, ha, false_and, if_false, Nat.add_zero]
    rw [ht]
    simpa only [List.append_assoc, List.singleton_append] using doubleD_listOcc t (bits b)

end Dyck243

namespace Dyck243

open OMA.S_oeis_a243366

private def readStep (b : Bool) : DyckStep := if b then .U else .D

private theorem encode_read (l : List Bool) :
    (l.map readStep).map (fun s => decide (s = DyckStep.U)) = l := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [readStep, ih]

private theorem read_encode (l : List DyckStep) :
    (l.map (fun s => decide (s = DyckStep.U))).map readStep = l := by
  induction l with
  | nil => rfl
  | cons s l ih => cases s <;> simp [readStep, ih]

private theorem height_encode (l : List DyckStep) :
    height (l.map (fun s => decide (s = DyckStep.U))) =
      (l.count .U : ℤ) - l.count .D := by
  induction l with
  | nil => simp [height]
  | cons s l ih =>
    cases s <;> simp [height] at ih ⊢ <;> omega

private abbrev Official (n k : ℕ) := {w : Fin (2*n) → Bool //
    let l := List.ofFn w
    height l = 0 ∧ (∀ i : ℕ, 0 ≤ height (l.take i)) ∧ occurrences l = k}

private def packBits {n : ℕ} (p : WordN n) : Fin (2*n) → Bool :=
  fun i => (bits p.val)[i.val]'(by
    have := p.val.two_mul_semilength_eq_length
    simp only [bits, List.length_map]
    omega)

private theorem ofFn_packBits {n : ℕ} (p : WordN n) :
    List.ofFn (packBits p) = bits p.val := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, bits, List.length_map, ← DyckWord.two_mul_semilength_eq_length, p.property]
  · intro i hi hj
    simp [packBits]

private def toOfficial {n k : ℕ} (p : {w : WordN n // occ w.val = k}) : Official n k := by
  refine ⟨packBits p.val, ?_⟩
  dsimp only
  rw [ofFn_packBits]
  refine ⟨?_, ?_, p.property⟩
  · simp [bits, height_encode, p.val.val.count_U_eq_count_D]
  · intro i
    rw [bits, ← List.map_take, height_encode]
    exact sub_nonneg.mpr (by exact_mod_cast p.val.val.count_D_le_count_U i)

private def readWord {n k : ℕ} (w : Official n k) : DyckWord where
  toList := (List.ofFn w.val).map readStep
  count_U_eq_count_D := by
    have h := height_encode ((List.ofFn w.val).map readStep)
    rw [encode_read, w.property.1] at h
    omega
  count_D_le_count_U i := by
    have h := height_encode (((List.ofFn w.val).take i).map readStep)
    rw [encode_read] at h
    rw [← List.map_take]
    have h' := w.property.2.1 i
    omega

private theorem bits_readWord {n k : ℕ} (w : Official n k) : bits (readWord w) = List.ofFn w.val :=
  encode_read _

private def fromOfficial {n k : ℕ} (w : Official n k) : {p : WordN n // occ p.val = k} := by
  refine ⟨⟨readWord w, ?_⟩, ?_⟩
  · have h := (readWord w).two_mul_semilength_eq_length
    have hl : (readWord w).toList.length = 2*n := by simp [readWord]
    omega
  · change occurrences (bits (readWord w)) = k
    rw [bits_readWord]
    exact w.property.2.2

private def occEquivOfficial (n k : ℕ) :
    {p : WordN n // occ p.val = k} ≃ Official n k where
  toFun := toOfficial
  invFun := fromOfficial
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    apply DyckWord.ext
    change (List.ofFn (packBits p.val)).map readStep = p.val.val.toList
    rw [ofFn_packBits]
    exact read_encode _
  right_inv w := by
    apply Subtype.ext
    apply List.ofFn_injective
    change List.ofFn (packBits (fromOfficial w).val) = _
    rw [ofFn_packBits]
    exact bits_readWord w

/-- The two coefficients of the weighted Dyck series recover the registered count T(n,k). -/
theorem series_weight_eq :
    series weight = PowerSeries.mk (fun n : ℕ => PowerSeries.mk (fun k : ℕ => (T n k : ℚ))) := by
  classical
  apply PowerSeries.ext
  intro n
  simp only [series, PowerSeries.coeff_mk]
  apply PowerSeries.ext
  intro k
  simp only [map_sum, weight, PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  have hc := Fintype.card_congr (occEquivOfficial n k)
  change _ = (Fintype.card (Official n k) : ℚ)
  rw [← hc, Fintype.card_subtype]
  simp [Finset.sum_boole, eq_comm]

end Dyck243

namespace Dyck243

noncomputable section

private abbrev WordPairs (n : ℕ) :=
  (i : ↥(Finset.HasAntidiagonal.antidiagonal n)) × (WordN i.val.1 × WordN i.val.2)

private def joinWords (n : ℕ) (p : WordPairs n) : WordN (n+1) :=
  ⟨p.2.1.val.nest + p.2.2.val, by
    have ht := Finset.HasAntidiagonal.mem_antidiagonal.mp p.1.property
    simp only [DyckWord.semilength_add, DyckWord.semilength_nest, p.2.1.property, p.2.2.property]
    omega⟩

private theorem nonemptyWord {n : ℕ} (p : WordN (n+1)) : p.val ≠ 0 := by
  intro h
  have hp := p.property
  simp [h] at hp

private def divideWord (n : ℕ) (p : WordN (n+1)) : WordPairs n :=
  ⟨⟨(p.val.insidePart.semilength, p.val.outsidePart.semilength), by
    apply Finset.HasAntidiagonal.mem_antidiagonal.mpr
    have h := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one (nonemptyWord p)
    rw [p.property] at h
    exact Nat.add_right_cancel h⟩, ⟨p.val.insidePart, rfl⟩, ⟨p.val.outsidePart, rfl⟩⟩

private theorem wordPairs_ext {n : ℕ} {x y : WordPairs n}
    (ha : x.2.1.val = y.2.1.val) (hb : x.2.2.val = y.2.2.val) : x = y := by
  rcases x with ⟨⟨⟨i,j⟩, hi⟩, ⟨a, ea⟩, ⟨b, eb⟩⟩
  rcases y with ⟨⟨⟨k,l⟩, hj⟩, ⟨c, ec⟩, ⟨d, ed⟩⟩
  change a = c at ha
  change b = d at hb
  subst c d
  change a.semilength = i at ea
  change b.semilength = j at eb
  change a.semilength = k at ec
  change b.semilength = l at ed
  subst i j k l
  rfl

private def firstReturnEquiv (n : ℕ) : WordPairs n ≃ WordN (n+1) where
  toFun := joinWords n
  invFun := divideWord n
  left_inv := by
    intro p
    apply wordPairs_ext <;> simp [joinWords, divideWord]
  right_inv := by
    intro p
    apply Subtype.ext
    exact DyckWord.nest_insidePart_add_outsidePart (nonemptyWord p)

/-- A nonempty word splits at its first return into an ordered pair, costing one up-step. -/
theorem series_split (f g : DyckWord → PowerSeries ℚ) :
    series (split f g) = PowerSeries.X * (series f * series g) := by
  classical
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    rw [series, PowerSeries.coeff_mk, PowerSeries.coeff_zero_X_mul]
    apply Finset.sum_eq_zero
    intro w _
    have hw : w.val = 0 := by
      by_contra h
      have hlen := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one h
      rw [w.property] at hlen
      omega
    simp [split, hw]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul]
    simp only [series, PowerSeries.coeff_mk]
    rw [← (firstReturnEquiv n).sum_comp]
    change ∑ p : WordPairs n, split f g (joinWords n p).val = _
    rw [Fintype.sum_sigma]
    rw [← (Finset.HasAntidiagonal.antidiagonal n).sum_coe_sort]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    simp [joinWords, split]

end

end Dyck243

namespace Dyck243

theorem series_emptyWeight : series emptyWeight = 1 := by
  classical
  apply PowerSeries.ext
  intro n
  simp only [series, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  cases n with
  | zero =>
    let z : WordN 0 := ⟨0, rfl⟩
    rw [if_pos rfl, Finset.sum_eq_single z]
    · simp [emptyWeight, z]
    · intro b _ hb
      have h : b.val ≠ 0 := fun h => hb (Subtype.ext h)
      simp [emptyWeight, h]
    · simp
  | succ n =>
    rw [if_neg (Nat.succ_ne_zero n)]
    apply Finset.sum_eq_zero
    intro w _
    have h : w.val ≠ 0 := by
      intro he
      have hl := w.property
      rw [he] at hl
      simp at hl
    simp [emptyWeight, h]

theorem series_add (f g : DyckWord → PowerSeries ℚ) : series (f + g) = series f + series g := by
  apply PowerSeries.ext
  intro n
  simp [series, Finset.sum_add_distrib]

theorem series_sub (f g : DyckWord → PowerSeries ℚ) : series (f - g) = series f - series g := by
  apply PowerSeries.ext
  intro n
  simp [series, Finset.sum_sub_distrib]

theorem series_scale (r : PowerSeries ℚ) (f : DyckWord → PowerSeries ℚ) :
    series (fun p => r * f p) = PowerSeries.C r * series f := by
  apply PowerSeries.ext
  intro n
  simp [series, PowerSeries.coeff_C_mul, Finset.mul_sum]

/-- Eliminate the series for the two prefix classes by a polynomial identity valid in any commutative ring. -/
theorem eliminate {S : Type*} [CommRing S] (E B C x v : S)
    (hE : E = 1+x*(E*E)+v*(x*C)) (hB : B = x*(E-1)+v*(x*C)) (hC : C = x*(B*E)) :
    (E-1-x*E^2)*(1-v*(x^2+x^3)*E)=v*x^4*E^3 := by
  linear_combination (1 - v*x^2*E)*hE + (v*x^2*E)*hB + (v*x)*hC

end Dyck243

namespace Dyck243
open scoped Classical

noncomputable def bWeight (p : DyckWord) : PowerSeries ℚ := if prefB p then weight p else 0
noncomputable def cWeight (p : DyckWord) : PowerSeries ℚ := if prefC p then weight p else 0

private theorem pair_ne_zero (a b : DyckWord) : a.nest + b ≠ 0 := by
  intro h
  have := congrArg DyckWord.semilength h
  simp at this

private theorem split_at_pair (f g : DyckWord → PowerSeries ℚ) (a b : DyckWord) :
    split f g (a.nest + b) = f a * g b := by
  simp [split, DyckWord.insidePart_add DyckWord.nest_ne_zero,
    DyckWord.outsidePart_add DyckWord.nest_ne_zero]

private theorem word_ext_by_pair {f g : DyckWord → PowerSeries ℚ}
    (hzero : f 0 = g 0) (hpair : ∀ a b : DyckWord, f (a.nest + b) = g (a.nest + b)) : f = g := by
  funext w
  by_cases h : w = 0
  · simpa [h] using hzero
  · simpa only [DyckWord.nest_insidePart_add_outsidePart h] using hpair w.insidePart w.outsidePart

private theorem weight_zero' : weight 0 = 1 := by
  change (PowerSeries.X : PowerSeries ℚ) ^ 0 = 1
  exact pow_zero _

private theorem cWeight_zero' : cWeight 0 = 0 := by simp [cWeight, not_prefC_zero]

private theorem weight_at_pair (a b : DyckWord) :
    weight (a.nest + b) = weight a * weight b *
      (if a = 0 ∧ prefC b then PowerSeries.X else 1) := by
  classical
  unfold weight
  rw [occ_pair, pow_add, pow_add]
  split <;> simp_all

theorem weight_recurrence : weight =
    emptyWeight + split weight weight +
    (fun p => (PowerSeries.X - 1) * split emptyWeight cWeight p) := by
  apply word_ext_by_pair
  · simp [emptyWeight, split, weight_zero']
  intro a b
  simp only [Pi.add_apply, weight_at_pair, split_at_pair, emptyWeight, pair_ne_zero, if_false,
    zero_add, cWeight]
  by_cases ha : a = 0
  · subst a
    by_cases h : prefC b <;> (simp [h, weight_zero']; first | done | ring)
  · simp [ha]

theorem bWeight_recurrence :
    bWeight = split emptyWeight (weight - emptyWeight) +
      (fun p => (PowerSeries.X - 1) * split emptyWeight cWeight p) := by
  apply word_ext_by_pair
  · have hb : ¬ prefB 0 := not_prefB_zero
    simp [bWeight, hb, split]
  intro a b
  simp only [Pi.add_apply, split_at_pair, Pi.sub_apply, bWeight, prefB_pair, weight_at_pair]
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      simp [emptyWeight, weight_zero', cWeight_zero']
    · by_cases hc : prefC b <;> (simp [cWeight, emptyWeight, hc, hb, weight_zero']; first | done | ring)
  · simp [ha, emptyWeight]

theorem cWeight_recurrence :
    cWeight = split bWeight weight := by
  apply word_ext_by_pair
  · simp [cWeight_zero', split]
  intro a b
  simp only [split_at_pair, cWeight, prefC_pair, weight_at_pair, bWeight]
  by_cases h : prefB a
  · have ha : a ≠ 0 := by
      rintro rfl
      exact not_prefB_zero h
    simp [h, ha]
  · simp [h]

end Dyck243

open Dyck243 in
theorem OMA.solution : OMA.R_oeis_a243366_R1.H1 := by
  classical
  unfold OMA.R_oeis_a243366_R1.H1
  dsimp only
  rw [← series_weight_eq]
  apply eliminate (series weight) (series bWeight) (series cWeight)
  · have h := congrArg series weight_recurrence
    simpa only [series_add, series_scale, series_split, series_emptyWeight, one_mul] using h
  · have h := congrArg series bWeight_recurrence
    simpa only [series_add, series_scale, series_split, series_sub, series_emptyWeight, one_mul] using h
  · have h := congrArg series cWeight_recurrence
    simpa only [series_split] using h
