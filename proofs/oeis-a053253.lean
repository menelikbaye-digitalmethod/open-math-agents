import OMAStatements.S_oeis_a053253
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
The parity bijection turns the partition into an odd Ferrers diagram. Assign weight zero to
its corner, weight one to each other cell in the first row or column, and weight two to the
remaining cells. The Durfee square and its two arms give the omega summand.

The odd Durfee diagram construction is from George E. Andrews, *Partitions, Durfee Symbols,
and the Atkin-Garvan Moments of Ranks*, Section 8, equations (8.1) and (8.3)–(8.4).
https://georgeandrews1.github.io/pdf/263.pdf
-/

namespace OMA.A053253

open PowerSeries

/-- Weight of a vector of multiplicities. -/
def multiplicityWeight {k : ℕ} (w : Fin k → ℕ) (c : Fin k → ℕ) : ℕ :=
  ∑ i, w i * c i

abbrev WeightedMultiplicity {k : ℕ} (w : Fin k → ℕ) (m : ℕ) :=
  {c : Fin k → ℕ // multiplicityWeight w c = m}

private theorem weightedMultiplicity_finite {k : ℕ}
    (w : Fin k → ℕ) (hw : ∀ i, 0 < w i) (m : ℕ) :
    Finite (WeightedMultiplicity w m) := by
  let encode (c : WeightedMultiplicity w m) (i : Fin k) : Fin (m + 1) :=
    ⟨c.val i, by
      have h₁ : c.val i ≤ w i * c.val i := by
        simpa using Nat.mul_le_mul_right (c.val i) (show 1 ≤ w i from hw i)
      have h₂ : w i * c.val i ≤ multiplicityWeight w c.val :=
        Finset.single_le_sum (f := fun j : Fin k => w j * c.val j)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      rw [c.property] at h₂
      omega⟩
  refine Finite.of_injective encode ?_
  intro f g h
  apply Subtype.ext
  funext i
  exact congrArg (fun f : Fin k → Fin (m + 1) => (f i).val) h

private noncomputable def geometric (w : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if w ∣ n then 1 else 0

private theorem geometric_eq_inv {w : ℕ} (hw : 0 < w) :
    geometric w = (1 - (X : PowerSeries ℚ) ^ w)⁻¹ := by
  refine (PowerSeries.eq_inv_iff_mul_eq_one (by
    simp [PowerSeries.constantCoeff_X, zero_pow hw.ne'])).mpr ?_
  rw [mul_comm, sub_mul, one_mul]
  apply PowerSeries.ext
  intro n
  simp only [map_sub, geometric, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_one]
  by_cases hn : n = 0
  · subst n
    simp [show ¬ w ≤ 0 by omega]
  · by_cases hle : w ≤ n
    · have hd : w ∣ n - w ↔ w ∣ n := by
        constructor
        · intro h
          simpa only [Nat.sub_add_cancel hle] using (dvd_add h (dvd_refl w))
        · intro h
          exact Nat.dvd_sub h (dvd_refl w)
      simp [hn, hle, hd]
    · have hnDiv : ¬ w ∣ n := fun h => hle (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h)
      simp [hn, hle, hnDiv]

private abbrev SingleWeight (w m : ℕ) := {r : ℕ // w * r = m}

private theorem singleWeight_finite {w : ℕ} (hw : 0 < w) (m : ℕ) :
    Finite (SingleWeight w m) := by
  have hs : Subsingleton (SingleWeight w m) := by
    constructor
    intro a b
    apply Subtype.ext
    exact Nat.mul_left_cancel hw (a.property.trans b.property.symm)
  infer_instance

private theorem singleWeight_card {w : ℕ} (hw : 0 < w) (m : ℕ) :
    Nat.card (SingleWeight w m) = if w ∣ m then 1 else 0 := by
  by_cases hd : w ∣ m
  · rw [if_pos hd, Nat.card_eq_one_iff_unique]
    have hs : Subsingleton (SingleWeight w m) := by
      constructor
      intro a b
      apply Subtype.ext
      exact Nat.mul_left_cancel hw (a.property.trans b.property.symm)
    obtain ⟨r, hr⟩ := hd
    exact ⟨hs, ⟨⟨r, hr.symm⟩⟩⟩
  · rw [if_neg hd, Nat.card_eq_zero]
    exact Or.inl ⟨fun c => hd ⟨c.val, c.property.symm⟩⟩

private def splitHead {k : ℕ} (w : Fin (k + 1) → ℕ) (m : ℕ) :
    WeightedMultiplicity w m ≃
      Σ p : ↥((Finset.HasAntidiagonal.antidiagonal (m : ℕ) : Finset (ℕ × ℕ))),
        SingleWeight (w 0) p.val.1 × WeightedMultiplicity (fun i : Fin k => w i.succ) p.val.2 where
  toFun c :=
    let r := w 0 * c.val 0
    let s := multiplicityWeight (fun i : Fin k => w i.succ) (fun i => c.val i.succ)
    ⟨⟨(r, s), by
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      simpa only [r, s, multiplicityWeight, Fin.sum_univ_succ] using c.property⟩,
      ⟨⟨c.val 0, rfl⟩, ⟨fun i => c.val i.succ, rfl⟩⟩⟩
  invFun p := ⟨Fin.cons p.2.1.val p.2.2.val, by
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp p.1.property
    rw [multiplicityWeight, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    change w 0 * p.2.1.val + multiplicityWeight (fun i : Fin k => w i.succ) p.2.2.val = m
    rw [p.2.1.property, p.2.2.property]
    exact h⟩
  left_inv c := by
    apply Subtype.ext
    exact Fin.cons_self_tail _
  right_inv p := by
    rcases p with ⟨⟨⟨r, s⟩, hp⟩, ⟨⟨a, ha⟩, ⟨b, hb⟩⟩⟩
    dsimp only at ha hb
    subst r
    subst s
    apply Sigma.ext
    · apply Subtype.ext
      change (w 0 * (Fin.cons (α := fun _ => ℕ) a b) 0,
        multiplicityWeight (fun i : Fin k => w i.succ) (fun i =>
          (Fin.cons (α := fun _ => ℕ) a b) i.succ)) =
        (w 0 * a, multiplicityWeight (fun i : Fin k => w i.succ) b)
      simp only [Fin.cons_zero, Fin.cons_succ]
    · simp only [Fin.cons_zero, Fin.cons_succ]
      rfl

/-- The product of geometric series counts multiplicity vectors. -/
theorem coeff_weightedProduct {k : ℕ} (w : Fin k → ℕ) (hw : ∀ i, 0 < w i) (m : ℕ) :
    PowerSeries.coeff m (∏ i, (1 - (X : PowerSeries ℚ) ^ (w i))⁻¹) =
      (Nat.card (WeightedMultiplicity w m) : ℚ) := by
  induction k generalizing m with
  | zero =>
    have weight (c : Fin 0 → ℕ) : multiplicityWeight w c = 0 := by
      simp [multiplicityWeight]
    have hs : Subsingleton (WeightedMultiplicity w m) := by
      constructor
      intro a b
      exact Subtype.ext (funext fun i => Fin.elim0 i)
    by_cases hm : m = 0
    · subst m
      have hcard : Nat.card (WeightedMultiplicity w 0) = 1 :=
        Nat.card_eq_one_iff_unique.mpr ⟨hs, ⟨⟨Fin.elim0, weight _⟩⟩⟩
      rw [hcard]
      simp [PowerSeries.coeff_one]
    · have hcard : Nat.card (WeightedMultiplicity w m) = 0 :=
        Nat.card_eq_zero.mpr (Or.inl ⟨fun c => hm (c.property.symm.trans (weight _))⟩)
      rw [hcard]
      simp [PowerSeries.coeff_one, hm]
  | succ k ih =>
    rw [Fin.prod_univ_succ, PowerSeries.coeff_mul]
    let _ (p : ↥((Finset.HasAntidiagonal.antidiagonal (m : ℕ) : Finset (ℕ × ℕ)))) :
        Finite (SingleWeight (w 0) p.val.1 ×
          WeightedMultiplicity (fun i : Fin k => w i.succ) p.val.2) := by
      let _ : Finite (SingleWeight (w 0) p.val.1) := singleWeight_finite (hw 0) _
      let _ : Finite (WeightedMultiplicity (fun i : Fin k => w i.succ) p.val.2) :=
        weightedMultiplicity_finite _ (fun i => hw i.succ) _
      infer_instance
    rw [Nat.card_congr (splitHead w m), Nat.card_sigma, Nat.cast_sum]
    simp only [Nat.card_prod, Nat.cast_mul]
    rw [Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal (m : ℕ)) (fun p =>
      (Nat.card (SingleWeight (w 0) p.1) : ℚ) *
        (Nat.card (WeightedMultiplicity (fun i : Fin k => w i.succ) p.2) : ℚ))]
    apply Finset.sum_congr rfl
    intro p hp
    rw [ih (fun i : Fin k => w i.succ) (fun i => hw i.succ)]
    rw [← geometric_eq_inv (hw 0), geometric, PowerSeries.coeff_mk, singleWeight_card (hw 0)]
    split_ifs <;> simp

end OMA.A053253


namespace OMA.A053253

open PowerSeries

private abbrev WeightedPair {k : ℕ} (w : Fin k → ℕ) (m : ℕ) :=
  { p : (Fin k → ℕ) × (Fin k → ℕ) // multiplicityWeight w p.1 + multiplicityWeight w p.2 = m }

private def splitPair {k : ℕ} (w : Fin k → ℕ) (m : ℕ) :
    WeightedPair w m ≃
      Σ p : ↥(Finset.HasAntidiagonal.antidiagonal (m : ℕ) : Finset (ℕ × ℕ)),
        WeightedMultiplicity w p.val.1 × WeightedMultiplicity w p.val.2 where
  toFun x := ⟨⟨(multiplicityWeight w x.val.1, multiplicityWeight w x.val.2),
    Finset.HasAntidiagonal.mem_antidiagonal.mpr x.property⟩, ⟨⟨x.val.1, rfl⟩, ⟨x.val.2, rfl⟩⟩⟩
  invFun x := ⟨(x.2.1.val, x.2.2.val), by
    rw [x.2.1.property, x.2.2.property]
    exact Finset.HasAntidiagonal.mem_antidiagonal.mp x.1.property⟩
  left_inv x := by rcases x with ⟨⟨a, b⟩, h⟩; rfl
  right_inv x := by
    rcases x with ⟨⟨⟨r, s⟩, h⟩, ⟨⟨a, ha⟩, ⟨b, hb⟩⟩⟩
    dsimp only at ha hb
    subst r
    subst s
    rfl

private theorem weightedPair_finite {k : ℕ} (w : Fin k → ℕ) (hw : ∀ i, 0 < w i) (m : ℕ) :
    Finite (WeightedPair w m) := by
  let _ (p : ↥(Finset.HasAntidiagonal.antidiagonal (m : ℕ) : Finset (ℕ × ℕ))) :
      Finite (WeightedMultiplicity w p.val.1 × WeightedMultiplicity w p.val.2) := by
    let _ : Finite (WeightedMultiplicity w p.val.1) := weightedMultiplicity_finite w hw _
    let _ : Finite (WeightedMultiplicity w p.val.2) := weightedMultiplicity_finite w hw _
    infer_instance
  exact Finite.of_injective (splitPair w m) (splitPair w m).injective

private theorem coeff_weightedPair {k : ℕ} (w : Fin k → ℕ) (hw : ∀ i, 0 < w i) (m : ℕ) :
    PowerSeries.coeff m ((∏ i, (1 - (X : PowerSeries ℚ) ^ (w i))⁻¹) ^ 2) =
      (Nat.card (WeightedPair w m) : ℚ) := by
  rw [pow_two, PowerSeries.coeff_mul]
  let _ (p : ↥(Finset.HasAntidiagonal.antidiagonal (m : ℕ) : Finset (ℕ × ℕ))) :
      Finite (WeightedMultiplicity w p.val.1 × WeightedMultiplicity w p.val.2) := by
    let _ : Finite (WeightedMultiplicity w p.val.1) := weightedMultiplicity_finite w hw _
    let _ : Finite (WeightedMultiplicity w p.val.2) := weightedMultiplicity_finite w hw _
    infer_instance
  rw [Nat.card_congr (splitPair w m), Nat.card_sigma, Nat.cast_sum]
  simp only [Nat.card_prod, Nat.cast_mul]
  rw [Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal (m : ℕ)) (fun p =>
    (Nat.card (WeightedMultiplicity w p.1) : ℚ) * (Nat.card (WeightedMultiplicity w p.2) : ℚ))]
  apply Finset.sum_congr rfl
  intro p hp
  rw [coeff_weightedProduct w hw, coeff_weightedProduct w hw]

/-- The ordinary weight of an arm entry of index i. -/
def oddArmWeight (k : ℕ) (i : Fin (k + 1)) : ℕ := 2 * i.val + 1

/-- Two bounded arm multiplicity vectors with the Durfee square included in their total weight. -/
abbrev DurfeeArms (n k : ℕ) :=
  { p : (Fin (k + 1) → ℕ) × (Fin (k + 1) → ℕ) //
    2*k*(k+1) + multiplicityWeight (oddArmWeight k) p.1 +
      multiplicityWeight (oddArmWeight k) p.2 = n }

private def removeSquare (n k : ℕ) (h : 2*k*(k+1) ≤ n) :
    DurfeeArms n k ≃ WeightedPair (oddArmWeight k) (n - 2*k*(k+1)) where
  toFun x := ⟨x.val, by have h := x.property; omega⟩
  invFun x := ⟨x.val, by have h' := x.property; omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem arms_empty (n k : ℕ) (h : n < 2*k*(k+1)) : IsEmpty (DurfeeArms n k) :=
  ⟨fun a => by have ha := a.property; omega⟩

theorem durfeeArms_finite (n k : ℕ) : Finite (DurfeeArms n k) := by
  by_cases h : 2*k*(k+1) ≤ n
  · let _ : Finite (WeightedPair (oddArmWeight k) (n - 2*k*(k+1))) :=
      weightedPair_finite _ (fun i => by simp [oddArmWeight]) _
    exact Finite.of_injective (removeSquare n k h) (removeSquare n k h).injective
  · let _ : IsEmpty (DurfeeArms n k) := arms_empty n k (by omega)
    infer_instance

private theorem inv_prod {α : Type*} (s : Finset α) (f : α → PowerSeries ℚ) :
    (∏ i ∈ s, f i)⁻¹ = ∏ i ∈ s, (f i)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact (PowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr (by simp) |>.symm
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, PowerSeries.mul_inv_rev, ih, mul_comm]

private theorem odd_denominator_inverse (k : ℕ) :
    ((∏ j ∈ Finset.range (k + 1), (1 - (X : PowerSeries ℚ) ^ (2 * j + 1))) ^ 2)⁻¹ =
      (∏ i : Fin (k + 1), (1 - (X : PowerSeries ℚ) ^ (oddArmWeight k i))⁻¹) ^ 2 := by
  rw [pow_two, PowerSeries.mul_inv_rev, inv_prod, ← pow_two]
  congr 1
  symm
  exact Fin.prod_univ_eq_prod_range (fun j : ℕ => (1 - (X : PowerSeries ℚ) ^ (2*j+1))⁻¹) _

theorem omegaTerm_count (n k : ℕ) :
    PowerSeries.coeff n (OMA.S_oeis_a053253.omegaTerm k) =
      (Nat.card (DurfeeArms n k) : ℚ) := by
  rw [OMA.S_oeis_a053253.omegaTerm, PowerSeries.coeff_X_pow_mul']
  by_cases h : 2*k*(k+1) ≤ n
  · rw [if_pos h, odd_denominator_inverse, coeff_weightedPair _ (fun i => by simp [oddArmWeight]),
      Nat.card_congr (removeSquare n k h)]
  · let _ : IsEmpty (DurfeeArms n k) := arms_empty n k (by omega)
    simp [h]

theorem exact_omega_count (n : ℕ) :
    OMA.S_oeis_a053253.a n =
      (Nat.card (Σ k : Fin (n + 1), DurfeeArms n k.val) : ℚ) := by
  let _ (k : Fin (n + 1)) : Finite (DurfeeArms n k.val) := durfeeArms_finite n k.val
  rw [Nat.card_sigma, Nat.cast_sum]
  unfold OMA.S_oeis_a053253.a
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (Nat.card (DurfeeArms n k) : ℚ)) _]
  exact Finset.sum_congr rfl (fun k _ => omegaTerm_count n k)

end OMA.A053253

namespace OMA.A053253

/-- A multiset of bounded indices is the vector of its multiplicities. -/
noncomputable def multisetMultiplicity (k : ℕ) :
    Multiset (Fin k) ≃ (Fin k → ℕ) :=
  (Multiset.toFinsupp : Multiset (Fin k) ≃+ (Fin k →₀ ℕ)).toEquiv.trans
    Finsupp.equivFunOnFinite

@[simp] theorem multisetMultiplicity_apply (k : ℕ) (s : Multiset (Fin k)) (i : Fin k) :
    multisetMultiplicity k s i = s.count i := rfl

theorem multiplicityWeight_multiset {k : ℕ} (w : Fin k → ℕ) (s : Multiset (Fin k)) :
    multiplicityWeight w (multisetMultiplicity k s) = (s.map w).sum := by
  simp only [multiplicityWeight, multisetMultiplicity_apply]
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hc (i : Fin k) : (a ::ₘ s).count i = (if i = a then 1 else 0) + s.count i := by
      by_cases h : i = a
      · subst i
        simp [Nat.add_comm]
      · simp [h]
    simp_rw [hc, mul_add, Finset.sum_add_distrib]
    have hone : (∑ i : Fin k, w i * (if i = a then 1 else 0)) = w a := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro i _ hi
        simp [hi]
      · simp
    rw [hone, ih, Multiset.map_cons, Multiset.sum_cons]

/-- The two arms as multisets of indices at most k. -/
abbrev DurfeeMultisets (n k : ℕ) :=
  {p : Multiset (Fin (k + 1)) × Multiset (Fin (k + 1)) //
    2*k*(k+1) + (p.1.map (oddArmWeight k)).sum + (p.2.map (oddArmWeight k)).sum = n}

/-- Encoding both arms by their multiplicity vectors preserves total weight. -/
noncomputable def durfeeMultisetsEquiv (n k : ℕ) : DurfeeMultisets n k ≃ DurfeeArms n k :=
  ((multisetMultiplicity (k + 1)).prodCongr (multisetMultiplicity (k + 1))).subtypeEquiv
    (fun p => by
      change 2*k*(k+1) + (p.1.map (oddArmWeight k)).sum +
          (p.2.map (oddArmWeight k)).sum = n ↔
        2*k*(k+1) + multiplicityWeight (oddArmWeight k) (multisetMultiplicity (k + 1) p.1) +
          multiplicityWeight (oddArmWeight k) (multisetMultiplicity (k + 1) p.2) = n
      simp only [multiplicityWeight_multiset])

end OMA.A053253

namespace OMA.A053253

open scoped BigOperators

private abbrev BoundedHeight (k : ℕ) :=
  {D : YoungDiagram // ∀ p ∈ D, p.1 < k + 1}

private abbrev BoundedRowList (k : ℕ) :=
  {l : List ℕ // l.SortedGE ∧ ∀ x ∈ l, 0 < x ∧ x ≤ k + 1}

private theorem bound_iff_transpose_rows (k : ℕ) (D : YoungDiagram) :
    (∀ p ∈ D, p.1 < k + 1) ↔ ∀ x ∈ D.transpose.rowLens, x ≤ k + 1 := by
  constructor
  · intro h x hx
    rw [YoungDiagram.rowLens, List.mem_map] at hx
    obtain ⟨j, _, rfl⟩ := hx
    by_contra! hlarge
    have hp : (j, k + 1) ∈ D.transpose := YoungDiagram.mem_iff_lt_rowLen.mpr hlarge
    exact (Nat.lt_irrefl (k + 1)) (h (k + 1, j) (YoungDiagram.mem_transpose.mp hp))
  · rintro h ⟨i, j⟩ hp
    have hs : (j, i) ∈ D.transpose := YoungDiagram.mem_transpose.mpr hp
    have hs0 : (j, 0) ∈ D.transpose := D.transpose.up_left_mem le_rfl (Nat.zero_le i) hs
    have hmem : D.transpose.rowLen j ∈ D.transpose.rowLens :=
      List.mem_map.mpr ⟨j, List.mem_range.mpr (YoungDiagram.mem_iff_lt_colLen.mp hs0), rfl⟩
    exact (YoungDiagram.mem_iff_lt_rowLen.mp hs).trans_le (h _ hmem)

private def heightListEquiv (k : ℕ) : BoundedHeight k ≃ BoundedRowList k where
  toFun D := ⟨D.val.transpose.rowLens, D.val.transpose.rowLens_sorted,
    fun x hx => ⟨D.val.transpose.pos_of_mem_rowLens x hx,
      (bound_iff_transpose_rows k D.val).mp D.property x hx⟩⟩
  invFun L := ⟨(YoungDiagram.ofRowLens L.val L.property.1).transpose, by
    apply (bound_iff_transpose_rows k _).mpr
    rw [YoungDiagram.transpose_transpose, YoungDiagram.rowLens_ofRowLens_eq_self
      (fun x hx => (L.property.2 x hx).1)]
    exact fun x hx => (L.property.2 x hx).2⟩
  left_inv D := by
    apply Subtype.ext
    change (YoungDiagram.ofRowLens _ (YoungDiagram.rowLens_sorted D.val.transpose)).transpose =
      D.val
    rw [YoungDiagram.ofRowLens_to_rowLens_eq_self, YoungDiagram.transpose_transpose]
  right_inv L := by
    apply Subtype.ext
    change (YoungDiagram.ofRowLens L.val L.property.1).transpose.transpose.rowLens = L.val
    rw [YoungDiagram.transpose_transpose, YoungDiagram.rowLens_ofRowLens_eq_self
      (fun x hx => (L.property.2 x hx).1)]

private def positiveLength {k : ℕ} (i : Fin (k + 1)) : ℕ := i.val + 1

private def decodeRows (k : ℕ) (s : Multiset (Fin (k + 1))) : BoundedRowList k :=
  ⟨(s.map positiveLength).sort (· ≥ ·), (Multiset.pairwise_sort _ _).sortedGE, by
    intro x hx
    rw [Multiset.mem_sort, Multiset.mem_map] at hx
    obtain ⟨i, _, rfl⟩ := hx
    have := i.isLt
    simp only [positiveLength]
    omega⟩

private theorem decodeRows_injective (k : ℕ) : Function.Injective (decodeRows k) := by
  intro s t h
  apply Multiset.map_injective (f := @positiveLength k) (fun i j hij => by
    apply Fin.ext
    simpa [positiveLength] using hij)
  have h' := congrArg (fun L : BoundedRowList k => (L.val : Multiset ℕ)) h
  simpa [decodeRows] using h'

private theorem exists_lengths_multiset (k : ℕ) (l : List ℕ)
    (h : ∀ x ∈ l, 0 < x ∧ x ≤ k + 1) :
    ∃ s : Multiset (Fin (k + 1)), s.map positiveLength = (l : Multiset ℕ) := by
  induction l with
  | nil => exact ⟨0, rfl⟩
  | cons x xs ih =>
    have hx := h x (by simp)
    obtain ⟨s, hs⟩ := ih fun y hy => h y (by simp [hy])
    let i : Fin (k + 1) := ⟨x - 1, by omega⟩
    refine ⟨i ::ₘ s, ?_⟩
    rw [Multiset.map_cons, hs]
    change positiveLength i ::ₘ (xs : Multiset ℕ) = x ::ₘ (xs : Multiset ℕ)
    have hi : positiveLength i = x := by simp only [positiveLength, i]; omega
    rw [hi]

private theorem decodeRows_surjective (k : ℕ) : Function.Surjective (decodeRows k) := by
  intro L
  obtain ⟨s, hs⟩ := exists_lengths_multiset k L.val L.property.2
  refine ⟨s, Subtype.ext ?_⟩
  have hp : (decodeRows k s).val.Perm L.val := Multiset.coe_eq_coe.mp (by
    simpa [decodeRows] using hs)
  exact hp.eq_of_sortedGE (decodeRows k s).property.1 L.property.1

private noncomputable def rowsMultisetEquiv (k : ℕ) :
    Multiset (Fin (k + 1)) ≃ BoundedRowList k :=
  Equiv.ofBijective (decodeRows k) ⟨decodeRows_injective k, decodeRows_surjective k⟩

noncomputable def tail_multiset_equiv (k : ℕ) :
    {D : YoungDiagram // ∀ p ∈ D, p.1 < k + 1} ≃ Multiset (Fin (k + 1)) :=
  (heightListEquiv k).trans (rowsMultisetEquiv k).symm

private theorem tail_map_positiveLength (k : ℕ) (D : BoundedHeight k) :
    (tail_multiset_equiv k D).map positiveLength = (D.val.transpose.rowLens : Multiset ℕ) := by
  have h := (rowsMultisetEquiv k).apply_symm_apply (heightListEquiv k D)
  have h' := congrArg (fun L : BoundedRowList k => (L.val : Multiset ℕ)) h
  change ↑(((tail_multiset_equiv k D).map positiveLength).sort (· ≥ ·)) =
    (D.val.transpose.rowLens : Multiset ℕ) at h'
  simpa only [Multiset.sort_eq] using h'

private theorem row_weight_cells_card (D : YoungDiagram) :
    (∑ p ∈ D.cells, ((if p.1 = 0 then 0 else 1) + 1 : ℕ)) +
      D.rowLen 0 = 2 * D.cells.card := by
  have hrow : (∑ p ∈ D.cells, if p.1 = 0 then (1 : ℕ) else 0) = D.rowLen 0 := calc
    _ = ∑ p ∈ D.row 0, (1 : ℕ) := by rw [YoungDiagram.row, Finset.sum_filter]
    _ = (D.row 0).card := by simp
    _ = _ := D.rowLen_eq_card.symm
  rw [← hrow, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _ ∈ D.cells, (2 : ℕ) := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : p.1 = 0 <;> simp [hp]
    _ = _ := by simp [Nat.mul_comm]

private theorem cellsOfRowLens_card (l : List ℕ) :
    (YoungDiagram.cellsOfRowLens l).card = l.sum := by
  induction l with
  | nil => rfl
  | cons w ws ih =>
    let shift : (ℕ × ℕ) ↪ (ℕ × ℕ) :=
      Function.Embedding.prodMap ⟨Nat.succ, Nat.succ_injective⟩ (Function.Embedding.refl ℕ)
    have hd : Disjoint (({0} : Finset ℕ) ×ˢ Finset.range w)
        ((YoungDiagram.cellsOfRowLens ws).map shift) := by
      refine Finset.disjoint_left.mpr ?_
      intro p hp hq
      obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hq
      have h := (Finset.mem_product.mp hp).1
      change q.1.succ ∈ ({0} : Finset ℕ) at h
      simp at h
    change ((({0} : Finset ℕ) ×ˢ Finset.range w) ∪
      (YoungDiagram.cellsOfRowLens ws).map shift).card = (w :: ws).sum
    rw [Finset.card_union_of_disjoint hd, Finset.card_product, Finset.card_map, ih]
    simp

private theorem rowLens_sum_card (D : YoungDiagram) : D.rowLens.sum = D.cells.card := calc
  _ = (YoungDiagram.cellsOfRowLens D.rowLens).card := (cellsOfRowLens_card _).symm
  _ = _ := congrArg (fun E : YoungDiagram => E.cells.card)
    (YoungDiagram.ofRowLens_to_rowLens_eq_self (μ := D))

private theorem transpose_card (D : YoungDiagram) : D.transpose.cells.card = D.cells.card := by
  simp [YoungDiagram.transpose]

private theorem weighted_lengths_sum (l : List ℕ) (h : ∀ x ∈ l, 0 < x) :
    (l.map fun x => 2 * x - 1).sum + l.length = 2 * l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs := ih fun y hy => h y (by simp [hy])
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem tail_multiset_weight (k : ℕ)
    (D : {D : YoungDiagram // ∀ p ∈ D, p.1 < k + 1}) :
    (∑ p ∈ D.val.cells, ((if p.1 = 0 then 0 else 1) + 1 : ℕ)) =
      ((tail_multiset_equiv k D).map (oddArmWeight k)).sum := by
  have hmap : (tail_multiset_equiv k D).map (oddArmWeight k) =
      ((tail_multiset_equiv k D).map positiveLength).map (fun x => 2 * x - 1) := by
    rw [Multiset.map_map]
    congr 1
  rw [hmap, tail_map_positiveLength, Multiset.map_coe, Multiset.sum_coe]
  have hl := weighted_lengths_sum _ D.val.transpose.pos_of_mem_rowLens
  rw [YoungDiagram.length_rowLens, YoungDiagram.colLen_transpose, rowLens_sum_card,
    transpose_card] at hl
  have hc := row_weight_cells_card D.val
  omega


end OMA.A053253

namespace OMA.A053253

open S_oeis_a053253

/-- An odd Ferrers diagram with its corner of weight zero. `height` is the first
column's height minus one, and `extra` records the other column heights minus one. -/
structure WeightedColumns (n : ℕ) where
  height : ℕ
  extra : Multiset ℕ
  inside : ∀ j ∈ extra, j ≤ height
  weight : height + (extra.map (fun j => 2 * j + 1)).sum = n

private theorem WeightedColumns.ext {n : ℕ} {A B : WeightedColumns n}
    (h : A.height = B.height) (h' : A.extra = B.extra) : A = B := by
  cases A
  cases B
  simp_all

private theorem col_succ_count {N : ℕ} (μ : Nat.Partition N) (c : ℕ) :
    colLen μ c = colLen μ (c + 1) + μ.parts.count (c + 1) := by
  unfold colLen
  induction μ.parts using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
    by_cases h : x = c + 1
    · subst x
      simp [ih, Nat.add_assoc, Nat.add_comm]
    · by_cases h' : c + 1 < x
      · have hc : c < x := by omega
        simp [h', hc, ih, Ne.symm h, Nat.add_comm, Nat.add_left_comm]
      · have hc : ¬ c < x := by omega
        simp [h', hc, ih, Ne.symm h]

private theorem col_pos_of_lt_part {N : ℕ} {μ : Nat.Partition N} {c m : ℕ}
    (hm : m ∈ μ.parts) (h : c < m) : 0 < colLen μ c := by
  have hmem : m ∈ μ.parts.filter (fun p => c < p) := Multiset.mem_filter.mpr ⟨hm,h⟩
  have hne : μ.parts.filter (fun p => c < p) ≠ 0 := by
    intro he
    simp [he] at hmem
  have hcard : (μ.parts.filter (fun p => c < p)).card ≠ 0 := fun he =>
    hne (Multiset.card_eq_zero.mp he)
  exact Nat.pos_of_ne_zero hcard

private theorem col_zero_of_bound {N : ℕ} {μ : Nat.Partition N} {c : ℕ}
    (h : ∀ m ∈ μ.parts, m ≤ c) : colLen μ c = 0 := by
  unfold colLen
  rw [Multiset.card_eq_zero]
  exact Multiset.filter_eq_nil.mpr (fun m hm => Nat.not_lt.mpr (h m hm))

private noncomputable def halfRows (parts : Multiset ℕ) : Multiset ℕ :=
  Finsupp.toMultiset (parts.toFinsupp.mapRange (fun m => m / 2) (by decide))

private theorem count_halfRows (parts : Multiset ℕ) (c : ℕ) :
    (halfRows parts).count c = parts.count c / 2 := by
  simp [halfRows, Finsupp.count_toMultiset, Finsupp.mapRange_apply]

private theorem halfRows_subset (parts : Multiset ℕ) : halfRows parts ⊆ parts := by
  intro c hc
  have hh := Multiset.count_pos.mpr hc
  rw [count_halfRows] at hh
  exact Multiset.count_pos.mp (by omega)

private theorem split_largest {N : ℕ} {μ : Nat.Partition N} (hμ : OddRowsCols μ)
    (m : ℕ) (hm : m ∈ μ.parts) (hmax : ∀ x ∈ μ.parts, x ≤ m) :
    μ.parts = {m} + 2 • halfRows μ.parts := by
  ext p
  rw [Multiset.count_add, Multiset.count_nsmul, count_halfRows]
  by_cases hpm : p = m
  · subst p
    have hmpos := μ.parts_pos hm
    obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hmpos.ne'
    have hzero : colLen μ (c + 1) = 0 := col_zero_of_bound hmax
    have hpos : 0 < colLen μ c := col_pos_of_lt_part hm (by omega)
    have hpar := Nat.odd_iff.mp (hμ.2 c hpos.ne')
    have he := col_succ_count μ c
    simp only [Multiset.count_singleton_self]
    simp only [Nat.succ_eq_add_one] at *
    omega
  · simp only [Multiset.count_singleton, if_neg hpm, zero_add]
    by_cases hmem : p ∈ μ.parts
    · have hp := μ.parts_pos hmem
      have hp' : p < m := lt_of_le_of_ne (hmax p hmem) hpm
      obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
      have h₁ : 0 < colLen μ c := col_pos_of_lt_part hm (by omega)
      have h₂ : 0 < colLen μ (c + 1) := col_pos_of_lt_part hm hp'
      have h₃ := Nat.odd_iff.mp (hμ.2 c h₁.ne')
      have h₄ := Nat.odd_iff.mp (hμ.2 (c + 1) h₂.ne')
      have he := col_succ_count μ c
      simp only [Nat.succ_eq_add_one] at *
      omega
    · have hz : μ.parts.count p = 0 := Multiset.count_eq_zero.mpr hmem
      rw [hz]

private def restoreRows {n : ℕ} (D : WeightedColumns n) : Multiset ℕ :=
  {2 * D.height + 1} + 2 • D.extra.map (fun j => 2 * j + 1)

private theorem mem_restoreRows {n p : ℕ} {D : WeightedColumns n} :
    p ∈ restoreRows D ↔ p = 2 * D.height + 1 ∨ ∃ j ∈ D.extra, 2 * j + 1 = p := by
  simp [restoreRows, two_nsmul, Multiset.mem_map, eq_comm]

private theorem restoreRows_le {n p : ℕ} {D : WeightedColumns n} (hp : p ∈ restoreRows D) :
    p ≤ 2 * D.height + 1 := by
  rcases mem_restoreRows.mp hp with rfl | ⟨j,hj,rfl⟩
  · exact le_rfl
  · have := D.inside j hj
    omega

private def restorePartition {n : ℕ} (D : WeightedColumns n) : Nat.Partition (2 * n + 1) where
  parts := restoreRows D
  parts_pos hp := by
    rcases mem_restoreRows.mp hp with rfl | ⟨_,_,rfl⟩ <;> omega
  parts_sum := by
    have hw := D.weight
    simp only [restoreRows, two_nsmul, Multiset.sum_add, Multiset.sum_singleton]
    omega

private theorem restored_odd {n : ℕ} (D : WeightedColumns n) : OddRowsCols (restorePartition D) := by
  constructor
  · intro p hp
    change p ∈ restoreRows D at hp
    rcases mem_restoreRows.mp hp with rfl | ⟨_,_,rfl⟩ <;> exact Nat.odd_iff.mpr (by omega)
  · intro c hc
    have hb : c < 2 * D.height + 1 := by
      by_contra h
      exact hc (col_zero_of_bound (fun p hp => (restoreRows_le hp).trans (Nat.le_of_not_gt h)))
    apply Nat.odd_iff.mpr
    unfold colLen restorePartition restoreRows
    simp [two_nsmul, Multiset.filter_add, Multiset.card_add, hb]
    omega

private def restore {n : ℕ} (D : WeightedColumns n) :
    {μ : Nat.Partition (2 * n + 1) // OddRowsCols μ} := ⟨restorePartition D, restored_odd D⟩

private theorem restore_injective {n : ℕ} : Function.Injective (@restore n) := by
  intro D E he
  have hs : restoreRows D = restoreRows E := congrArg (fun μ => μ.val.parts) he
  have dmem : 2 * D.height + 1 ∈ restoreRows D := mem_restoreRows.mpr (Or.inl rfl)
  have emem : 2 * E.height + 1 ∈ restoreRows E := mem_restoreRows.mpr (Or.inl rfl)
  have hd := restoreRows_le (hs ▸ dmem)
  have he := restoreRows_le (hs.symm ▸ emem)
  have hh : D.height = E.height := by omega
  apply WeightedColumns.ext hh
  apply Multiset.map_injective (f := fun j : ℕ => 2 * j + 1) (fun i j h => by
    change 2 * i + 1 = 2 * j + 1 at h
    omega)
  rw [restoreRows, restoreRows, hh, two_nsmul, two_nsmul] at hs
  have he' := add_left_cancel hs
  ext p
  have hcount := congrArg (Multiset.count p) he'
  simp only [Multiset.count_add] at hcount
  omega

private theorem restore_surjective {n : ℕ} : Function.Surjective (@restore n) := by
  rintro ⟨μ,hμ⟩
  have hne : μ.parts.toFinset.Nonempty := by
    by_contra h
    have hzero : μ.parts = 0 := by
      simpa [Multiset.toFinset_eq_empty] using (Finset.not_nonempty_iff_eq_empty.mp h)
    have hs := μ.parts_sum
    rw [hzero, Multiset.sum_zero] at hs
    omega
  let m := μ.parts.toFinset.max' hne
  have hm : m ∈ μ.parts := Multiset.mem_toFinset.mp (Finset.max'_mem _ _)
  have hmax (p : ℕ) (hp : p ∈ μ.parts) : p ≤ m := Finset.le_max' _ _ (Multiset.mem_toFinset.mpr hp)
  obtain ⟨k,hk⟩ := (hμ.1 m hm).exists_bit1
  let hs := halfRows μ.parts
  let extra := hs.map (· / 2)
  have hrestore : extra.map (fun j => 2 * j + 1) = hs := by
    rw [Multiset.map_map]
    convert (Multiset.map_id hs) using 1
    exact Multiset.map_congr rfl (fun p hp => Nat.odd_iff.mp (hμ.1 p (halfRows_subset _ hp)) |> fun h => by
      simp only [Function.comp_apply, id_eq]
      omega)
  have hsplit := split_largest hμ m hm hmax
  have hsize : k + (extra.map (fun j => 2 * j + 1)).sum = n := by
    rw [hrestore]
    have hrow := congrArg Multiset.sum hsplit
    simp only [μ.parts_sum, Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_nsmul, nsmul_eq_mul] at hrow
    change _ = m + 2 * hs.sum at hrow
    omega
  refine ⟨⟨k, extra, ?_, hsize⟩, ?_⟩
  · intro j hj
    obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hj
    have := hmax p (halfRows_subset _ hp)
    omega
  · apply Subtype.ext
    apply Nat.Partition.ext
    change {2 * k + 1} + 2 • (extra.map (fun j => 2 * j + 1)) = μ.parts
    rw [hrestore, ← hk]
    exact hsplit.symm

noncomputable def odd_partition_equiv (n : ℕ) :
    WeightedColumns n ≃ {μ : Nat.Partition (2 * n + 1) // OddRowsCols μ} :=
  Equiv.ofBijective restore ⟨restore_injective, restore_surjective⟩


end OMA.A053253

namespace OMA.A053253

open Finset
open scoped BigOperators

private def axis (i : ℕ) : ℕ := if i = 0 then 0 else 1
private def cellWeight (p : ℕ × ℕ) : ℕ := axis p.1 + axis p.2
private def diagramWeight (D : YoungDiagram) : ℕ := ∑ p ∈ D.cells, cellWeight p
private def tailWeight (D : YoungDiagram) : ℕ := ∑ p ∈ D.cells, (axis p.1 + 1)

private def box (d : ℕ) : Finset (ℕ × ℕ) := range d ×ˢ range d

private lemma mem_box {d : ℕ} {p : ℕ × ℕ} : p ∈ box d ↔ p.1 < d ∧ p.2 < d := by
  simp [box]

private def moveRight (d : ℕ) : (ℕ × ℕ) ↪ (ℕ × ℕ) :=
  ⟨fun p => (p.1,p.2+d), by intro a b h; simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h; exact Prod.ext h.1 h.2⟩

private def moveDown (d : ℕ) : (ℕ × ℕ) ↪ (ℕ × ℕ) :=
  (moveRight d).trans (Equiv.prodComm _ _).toEmbedding

private lemma mem_shift_right {d : ℕ} {A : Finset (ℕ × ℕ)} {p : ℕ × ℕ} :
    p ∈ A.map (moveRight d) ↔ d ≤ p.2 ∧ (p.1,p.2-d) ∈ A := by
  constructor
  · rintro h
    obtain ⟨q,hq,rfl⟩ := mem_map.mp h
    rcases q with ⟨i,j⟩
    change d ≤ j+d ∧ (i,j+d-d) ∈ A
    exact ⟨by omega, by simpa only [Nat.add_sub_cancel] using hq⟩
  · rintro ⟨h,hp⟩
    exact mem_map.mpr ⟨(p.1,p.2-d),hp,Prod.ext rfl (Nat.sub_add_cancel h)⟩

private lemma mem_shift_down {d : ℕ} {A : Finset (ℕ × ℕ)} {p : ℕ × ℕ} :
    p ∈ A.map (moveDown d) ↔ d ≤ p.1 ∧ (p.2,p.1-d) ∈ A := by
  constructor
  · rintro h
    obtain ⟨q,hq,rfl⟩ := mem_map.mp h
    rcases q with ⟨i,j⟩
    change d ≤ j+d ∧ (i,j+d-d) ∈ A
    exact ⟨by omega, by simpa only [Nat.add_sub_cancel] using hq⟩
  · rintro ⟨h,hp⟩
    exact mem_map.mpr ⟨(p.2,p.1-d),hp,Prod.ext (Nat.sub_add_cancel h) rfl⟩

private def rightTail (D : YoungDiagram) (d : ℕ) : YoungDiagram where
  cells := (D.cells.filter (fun p => d ≤ p.2)).image (fun p => (p.1,p.2-d))
  isLowerSet := by
    rintro ⟨r,c⟩ ⟨i,j⟩ h hc
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_filter] at hc ⊢
    obtain ⟨⟨s,t⟩,⟨hp,hd⟩,he⟩ := hc
    change (s,t-d) = (r,c) at he
    have hrs : s = r := congrArg Prod.fst he
    have hcs : t-d = c := congrArg Prod.snd he
    refine ⟨(i,j+d),⟨D.up_left_mem ?_ ?_ hp,by omega⟩,by simp⟩
    · exact h.1.trans (by omega)
    · have := h.2
      omega

private lemma mem_rightTail {D : YoungDiagram} {d : ℕ} {p : ℕ × ℕ} :
    p ∈ rightTail D d ↔ (p.1,p.2+d) ∈ D := by
  rcases p with ⟨i,j⟩
  change (i,j) ∈ (D.cells.filter (fun p => d ≤ p.2)).image (fun p => (p.1,p.2-d)) ↔ _
  simp only [mem_image, mem_filter, YoungDiagram.mem_cells]
  constructor
  · rintro ⟨⟨r,c⟩,⟨hp,hd⟩,he⟩
    change (r,c-d) = (i,j) at he
    have hr : r = i := congrArg Prod.fst he
    have hc : c-d = j := congrArg Prod.snd he
    obtain rfl : r = i := hr
    obtain rfl : c = j+d := by omega
    exact hp
  · intro h
    exact ⟨(i,j+d),⟨h,by omega⟩,by simp⟩

private def rowBound (D : YoungDiagram) (d : ℕ) : Prop := ∀ p ∈ D, p.1 < d

private lemma rightTail_bound {D : YoungDiagram} {d : ℕ} (h : (d,d) ∉ D) :
    rowBound (rightTail D d) d := by
  intro p hp
  by_contra hlt
  exact h (D.up_left_mem (Nat.le_of_not_gt hlt) (by omega) (mem_rightTail.mp hp))

private def assemble (d : ℕ) (A B : YoungDiagram) (ha : rowBound A d) (hb : rowBound B d) :
    YoungDiagram where
  cells := box d ∪ A.cells.map (moveRight d) ∪ B.cells.map (moveDown d)
  isLowerSet := by
    rintro ⟨r,c⟩ ⟨i,j⟩ h
    simp only [Finset.mem_coe, mem_union, mem_box, mem_shift_right, mem_shift_down,
      YoungDiagram.mem_cells]
    have hi : i ≤ r := h.1
    have hj : j ≤ c := h.2
    rintro ((⟨hr,hc⟩ | ⟨hc,hp⟩) | ⟨hr,hp⟩)
    · exact Or.inl (Or.inl ⟨by omega,by omega⟩)
    · have hr : r < d := ha _ hp
      by_cases hd : j < d
      · exact Or.inl (Or.inl ⟨by omega,hd⟩)
      · exact Or.inl (Or.inr ⟨by omega,A.up_left_mem hi (by omega) hp⟩)
    · have hc : c < d := hb _ hp
      by_cases hd : i < d
      · exact Or.inl (Or.inl ⟨hd,by omega⟩)
      · exact Or.inr ⟨by omega,B.up_left_mem hj (by omega) hp⟩

private lemma mem_assemble {d : ℕ} {A B : YoungDiagram} {ha hb} {p : ℕ × ℕ} :
    p ∈ assemble d A B ha hb ↔
      (p.1 < d ∧ p.2 < d) ∨ (d ≤ p.2 ∧ (p.1,p.2-d) ∈ A) ∨
        (d ≤ p.1 ∧ (p.2,p.1-d) ∈ B) := by
  change p ∈ box d ∪ A.cells.map (moveRight d) ∪ B.cells.map (moveDown d) ↔ _
  simp only [mem_union, mem_box, mem_shift_right, mem_shift_down, YoungDiagram.mem_cells]
  tauto

private lemma assemble_dissection {D : YoungDiagram} {k : ℕ}
    (hin : (k,k) ∈ D) (hout : (k+1,k+1) ∉ D) :
    assemble (k+1) (rightTail D (k+1)) (rightTail D.transpose (k+1))
      (rightTail_bound hout) (rightTail_bound (by simpa using hout)) = D := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  rw [mem_assemble]
  constructor
  · rintro (⟨hi,hj⟩ | ⟨hj,h⟩ | ⟨hi,h⟩)
    · exact D.up_left_mem (by omega) (by omega) hin
    · have hp := mem_rightTail.mp h
      simpa only [Prod.fst, Prod.snd, Nat.sub_add_cancel hj] using hp
    · have hp := mem_rightTail.mp h
      simpa only [Prod.fst, Prod.snd, Nat.sub_add_cancel hi, YoungDiagram.mem_transpose, Prod.swap_prod_mk] using hp
  · intro hp
    by_cases hi : i < k+1
    · by_cases hj : j < k+1
      · exact Or.inl ⟨hi,hj⟩
      · right
        left
        refine ⟨by omega,mem_rightTail.mpr ?_⟩
        simpa only [Prod.fst,Prod.snd,Nat.sub_add_cancel (Nat.le_of_not_gt hj)] using hp
    · right
      right
      refine ⟨by omega,mem_rightTail.mpr ?_⟩
      simpa only [Prod.fst,Prod.snd,Nat.sub_add_cancel (Nat.le_of_not_gt hi),YoungDiagram.mem_transpose,Prod.swap_prod_mk] using hp

private lemma on_diag_assemble {k : ℕ} {A B : YoungDiagram} {ha hb} :
    (k,k) ∈ assemble (k+1) A B ha hb :=
  mem_assemble.mpr (Or.inl ⟨Nat.lt_succ_self _,Nat.lt_succ_self _⟩)

private lemma off_diag_assemble {k : ℕ} {A B : YoungDiagram} {ha hb} :
    (k+1,k+1) ∉ assemble (k+1) A B ha hb := by
  intro h
  rcases mem_assemble.mp h with h | h | h
  · exact Nat.lt_irrefl _ h.1
  · exact Nat.lt_irrefl _ (ha _ h.2)
  · exact Nat.lt_irrefl _ (hb _ h.2)

private lemma tail_assemble_right {d : ℕ} {A B : YoungDiagram} {ha hb} :
    rightTail (assemble d A B ha hb) d = A := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  rw [mem_rightTail, mem_assemble]
  simp only [Nat.add_sub_cancel]
  constructor
  · rintro (⟨hi,hj⟩ | ⟨hj,hp⟩ | ⟨hi,hp⟩)
    · omega
    · exact hp
    · have hh := hb _ hp
      omega
  · intro h
    exact Or.inr (Or.inl ⟨by omega,h⟩)

private lemma tail_assemble_down {d : ℕ} {A B : YoungDiagram} {ha hb} :
    rightTail (assemble d A B ha hb).transpose d = B := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  rw [mem_rightTail, YoungDiagram.mem_transpose, Prod.swap_prod_mk, mem_assemble]
  simp only [Nat.add_sub_cancel]
  constructor
  · rintro (⟨hi,hj⟩ | ⟨hi,hp⟩ | ⟨hi,hp⟩)
    · omega
    · have hh := ha _ hp
      omega
    · exact hp
  · intro h
    exact Or.inr (Or.inr ⟨by omega,h⟩)

private lemma axis_sum (k : ℕ) : (∑ i ∈ range (k+1), axis i) = k := by
  rw [Finset.sum_range_succ']
  simp [axis]

private lemma box_weight (k : ℕ) : (∑ p ∈ box (k+1), cellWeight p) = 2*k*(k+1) := by
  unfold box
  rw [Finset.sum_product]
  simp only [cellWeight, Finset.sum_add_distrib, Finset.sum_const, card_range, nsmul_eq_mul,
    axis_sum, ← Finset.mul_sum]
  simp only [Nat.cast_id]
  ring

private lemma assemble_weight {k : ℕ} {A B : YoungDiagram} {ha hb} :
    diagramWeight (assemble (k+1) A B ha hb) = 2*k*(k+1) + tailWeight A + tailWeight B := by
  have hA : Disjoint (box (k+1)) (A.cells.map (moveRight (k+1))) := by
    apply Finset.disjoint_left.mpr
    intro p hp hA
    exact (Nat.not_lt_of_ge (mem_shift_right.mp hA).1) (mem_box.mp hp).2
  have hB : Disjoint (box (k+1) ∪ A.cells.map (moveRight (k+1)))
      (B.cells.map (moveDown (k+1))) := by
    apply Finset.disjoint_left.mpr
    intro p hp hB
    obtain ⟨h₁,h₂⟩ := mem_shift_down.mp hB
    rcases mem_union.mp hp with hbox | hright
    · exact (Nat.not_lt_of_ge h₁) (mem_box.mp hbox).1
    · exact (Nat.not_lt_of_ge h₁) (ha (p.1,p.2-(k+1)) (mem_shift_right.mp hright).2)
  have hRight : (∑ p ∈ A.cells.map (moveRight (k+1)), cellWeight p) = tailWeight A := by
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro p _
    change axis p.1 + axis (p.2 + (k+1)) = axis p.1 + 1
    simp only [axis, show p.2 + (k+1) ≠ 0 by omega, if_false]
  have hDown : (∑ p ∈ B.cells.map (moveDown (k+1)), cellWeight p) = tailWeight B := by
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro p _
    change axis (p.2 + (k+1)) + axis p.1 = axis p.1 + 1
    rw [Nat.add_comm (axis (p.2+(k+1)))]
    simp only [axis, show p.2 + (k+1) ≠ 0 by omega, if_false]
  change (∑ p ∈ (box (k+1) ∪ A.cells.map (moveRight (k+1))) ∪ B.cells.map (moveDown (k+1)),
    cellWeight p) = _
  rw [Finset.sum_union hB, Finset.sum_union hA, hRight, hDown, box_weight]

private lemma sum_rows (D : YoungDiagram) (f : (ℕ × ℕ) → ℕ) :
    (∑ p ∈ D.cells, f p) = ∑ i ∈ range (D.colLen 0), ∑ j ∈ range (D.rowLen i), f (i,j) := by
  have h (p : ℕ × ℕ) (hp : p ∈ D.cells) : p.1 ∈ range (D.colLen 0) := by
    rcases p with ⟨i,j⟩
    exact mem_range.mpr (YoungDiagram.mem_iff_lt_colLen.mp (D.up_left_mem le_rfl (Nat.zero_le j) hp))
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) h f]
  change (∑ i ∈ range (D.colLen 0), ∑ p ∈ D.row i, f p) = _
  simp only [YoungDiagram.row_eq_prod, Finset.sum_product, Finset.sum_singleton]

private lemma row_weight (i n : ℕ) : (∑ j ∈ range n, cellWeight (i,j)) =
    if i = 0 then n-1 else 2*n-1 := by
  cases n with
  | zero => by_cases hi : i = 0 <;> simp [hi]
  | succ k =>
    simp only [cellWeight, Finset.sum_add_distrib, Finset.sum_const, card_range,
      nsmul_eq_mul, axis_sum]
    by_cases hi : i = 0
    · simp [axis,hi]
    · simp [axis,hi]
      omega

private lemma list_sum_range (f : ℕ → ℕ) (k : ℕ) :
    ((List.range k).map f).sum = ∑ i ∈ range k, f i := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private def rowsWeight : List ℕ → ℕ
  | [] => 0
  | r :: rs => r-1 + (rs.map (fun l => 2*l-1)).sum

private lemma weight_eq_rows (D : YoungDiagram) : diagramWeight D = rowsWeight D.rowLens := by
  unfold diagramWeight
  rw [sum_rows]
  simp only [row_weight]
  cases h : D.colLen 0 with
  | zero => simp [YoungDiagram.rowLens, h, rowsWeight]
  | succ k =>
    rw [Finset.sum_range_succ']
    simp only [YoungDiagram.rowLens, h, List.range_succ_eq_map, List.map_cons, List.map_map,
      rowsWeight, Nat.succ_ne_zero, if_true, if_false]
    rw [list_sum_range, Nat.add_comm]
    rfl

private def diagramRows {n : ℕ} (W : WeightedColumns n) : List ℕ :=
  (W.height+1) :: (W.extra.sort (· ≥ ·)).map (·+1)

private lemma diagramRows_sorted {n : ℕ} (W : WeightedColumns n) : (diagramRows W).SortedGE := by
  apply List.Pairwise.sortedGE
  rw [diagramRows, List.pairwise_cons]
  constructor
  · intro p hp
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact Nat.add_le_add_right (W.inside j (Multiset.mem_sort _ |>.mp hj)) 1
  · exact (Multiset.pairwise_sort _ _).map _ (fun _ _ h => Nat.add_le_add_right h 1)

private lemma diagramRows_pos {n : ℕ} (W : WeightedColumns n) : ∀ l ∈ diagramRows W, 0 < l := by
  intro l hl
  rcases List.mem_cons.mp hl with rfl | hl
  · omega
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hl
    omega

private lemma weight_diagramRows {n : ℕ} (W : WeightedColumns n) : rowsWeight (diagramRows W) = n := by
  simp only [diagramRows, rowsWeight, List.map_map, Nat.add_sub_cancel]
  have hw : ((fun x : ℕ => 2*x-1) ∘ (fun x => x+1)) = (fun x : ℕ => 2*x+1) := by
    funext x
    change 2*(x+1)-1 = 2*x+1
    omega
  rw [hw]
  have hh : ((W.extra.sort (· ≥ ·) : List ℕ) : Multiset ℕ) = W.extra := Multiset.sort_eq _ _
  have hs := congrArg (fun s : Multiset ℕ => (s.map (fun x => 2*x+1)).sum) hh
  simp only [Multiset.map_coe, Multiset.sum_coe] at hs
  rw [hs, W.weight]

private def DiagramShape (n : ℕ) := {D : YoungDiagram // (0,0) ∈ D ∧ diagramWeight D = n}

private def toDiagram {n : ℕ} (W : WeightedColumns n) : DiagramShape n := by
  let D := YoungDiagram.ofRowLens (diagramRows W) (diagramRows_sorted W)
  have lengths : D.rowLens = diagramRows W := YoungDiagram.rowLens_ofRowLens_eq_self (diagramRows_pos W)
  refine ⟨D, ?_, ?_⟩
  · have h := congrArg List.length lengths
    simp only [YoungDiagram.length_rowLens, diagramRows, List.length_cons] at h
    apply YoungDiagram.mem_iff_lt_colLen.mpr
    omega
  · rw [weight_eq_rows, lengths, weight_diagramRows]

private lemma toDiagram_rows {n : ℕ} (W : WeightedColumns n) :
    (toDiagram W).val.rowLens = diagramRows W :=
  YoungDiagram.rowLens_ofRowLens_eq_self (hw := diagramRows_sorted W) (diagramRows_pos W)

private lemma toDiagram_injective {n : ℕ} : Function.Injective (@toDiagram n) := by
  intro W V h
  have he := congrArg (fun D : DiagramShape n => D.val.rowLens) h
  rw [toDiagram_rows, toDiagram_rows] at he
  obtain ⟨hh,ht⟩ := List.cons.inj he
  apply WeightedColumns.ext (by omega)
  have hh := congrArg (List.map (· - 1)) ht
  have he : ((fun x : ℕ => x-1) ∘ (fun x => x+1)) = id := by
    funext x
    exact Nat.add_sub_cancel x 1
  simp only [List.map_map, he, List.map_id] at hh
  simpa only [Multiset.sort_eq] using congrArg (fun s : List ℕ => (s : Multiset ℕ)) hh

private lemma toDiagram_surjective {n : ℕ} : Function.Surjective (@toDiagram n) := by
  rintro ⟨D, hzero, hweight⟩
  cases hrows : D.rowLens with
  | nil =>
    have hp := YoungDiagram.mem_iff_lt_colLen.mp hzero
    have he := congrArg List.length hrows
    simp only [YoungDiagram.length_rowLens, List.length_nil] at he
    omega
  | cons h rs =>
    have hsorted : (h :: rs).Pairwise (· ≥ ·) := by
      rw [← hrows]
      exact (YoungDiagram.rowLens_sorted D).pairwise
    have hp (p : ℕ) (hm : p ∈ h :: rs) : 0 < p :=
      YoungDiagram.pos_of_mem_rowLens D p (hrows.symm ▸ hm)
    have hh : 0 < h := hp h (by simp)
    let s := rs.map (· - 1)
    let ex : Multiset ℕ := s
    have hind : ∀ j ∈ ex, j ≤ h-1 := by
      intro j hj
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hj)
      exact Nat.sub_le_sub_right ((List.pairwise_cons.mp hsorted).1 p hp) 1
    have sh : (ex.sort (· ≥ ·)) = s := by
      change (Multiset.sort (↑s) (· ≥ ·)) = s
      rw [Multiset.coe_sort]
      exact List.mergeSort_eq_self _ ((List.pairwise_cons.mp hsorted).2.map _
        (fun _ _ h => Nat.sub_le_sub_right h 1))
    have split : (h-1)+1 = h := by omega
    have tail_eq : s.map (·+1) = rs := by
      calc
        _ = rs.map id := by
          dsimp only [s]
          rw [List.map_map]
          apply List.map_congr_left
          intro p hm
          have hp' := hp p (List.mem_cons_of_mem h hm)
          change p-1+1 = p
          omega
        _ = _ := List.map_id _
    have data_weight : h-1 + (ex.map (fun j => 2*j+1)).sum = n := by
      rw [weight_eq_rows,hrows] at hweight
      change h-1 + ((s.map (fun j => 2*j+1)).sum) = n
      have hs : (s.map (fun j => 2*j+1)).sum = (rs.map (fun j => 2*j-1)).sum := by
        have hstep : ((fun j : ℕ => 2*j-1) ∘ (fun j => j+1)) = (fun j => 2*j+1) := by
          funext x
          change 2*(x+1)-1 = 2*x+1
          omega
        calc
          _ = (s.map ((fun j : ℕ => 2*j-1) ∘ (fun j => j+1))).sum := by rw [hstep]
          _ = ((s.map (·+1)).map (fun j => 2*j-1)).sum := by simp only [List.map_map]
          _ = _ := by rw [tail_eq]
      rw [hs]
      exact hweight
    refine ⟨⟨h-1,ex,hind,data_weight⟩,Subtype.ext ?_⟩
    have hlen : (toDiagram ⟨h-1,ex,hind,data_weight⟩).val.rowLens = D.rowLens := by
      rw [toDiagram_rows, hrows]
      change (((h-1)+1) :: (ex.sort (· ≥ ·)).map (·+1)) = h::rs
      rw [split, sh, tail_eq]
    exact YoungDiagram.equivListRowLens.injective (Subtype.ext hlen)

private noncomputable def diagramEquiv (n : ℕ) : WeightedColumns n ≃ DiagramShape n :=
  Equiv.ofBijective toDiagram ⟨toDiagram_injective, toDiagram_surjective⟩

private structure DiagramArms (n k : ℕ) where
  right : {D : YoungDiagram // rowBound D (k+1)}
  below : {D : YoungDiagram // rowBound D (k+1)}
  weight : 2*k*(k+1) + tailWeight right.val + tailWeight below.val = n

private theorem DiagramArms.ext {n k : ℕ} {A B : DiagramArms n k}
    (h : A.right = B.right) (h' : A.below = B.below) : A = B := by
  cases A
  cases B
  simp_all

private def diagonal (D : YoungDiagram) : Finset ℕ :=
  (D.cells.filter (fun p => p.1 = p.2)).image Prod.fst

private lemma mem_diagonal {D : YoungDiagram} {k : ℕ} : k ∈ diagonal D ↔ (k,k) ∈ D := by
  simp only [diagonal, mem_image, mem_filter, YoungDiagram.mem_cells]
  constructor
  · rintro ⟨⟨i,j⟩,⟨h,hij⟩,hi⟩
    change i = j at hij
    change i = k at hi
    subst j
    subst i
    exact h
  · exact fun h => ⟨(k,k),⟨h,rfl⟩,rfl⟩

private def assembleShape {n : ℕ} (A : Σ k : Fin (n+1), DiagramArms n k.val) : DiagramShape n :=
  ⟨assemble (A.1.val+1) A.2.right.val A.2.below.val A.2.right.property A.2.below.property,
    mem_assemble.mpr (Or.inl ⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩),
    assemble_weight.trans A.2.weight⟩

private lemma assembleShape_injective {n : ℕ} : Function.Injective (@assembleShape n) := by
  rintro ⟨k,A⟩ ⟨l,B⟩ he
  have hs := congrArg Subtype.val he
  change assemble (k.val+1) A.right.val A.below.val A.right.property A.below.property =
    assemble (l.val+1) B.right.val B.below.val B.right.property B.below.property at hs
  have hkl : k = l := by
    apply Fin.ext
    rcases lt_trichotomy k.val l.val with h | h | h
    · have h₁ : (l.val,l.val) ∈
          assemble (k.val+1) A.right.val A.below.val A.right.property A.below.property :=
        hs.symm ▸ on_diag_assemble
      have h₂ := (assemble (k.val+1) A.right.val A.below.val A.right.property A.below.property).up_left_mem h h h₁
      exact (off_diag_assemble h₂).elim
    · exact h
    · have h₁ : (k.val,k.val) ∈
          assemble (l.val+1) B.right.val B.below.val B.right.property B.below.property :=
        hs ▸ on_diag_assemble
      have h₂ := (assemble (l.val+1) B.right.val B.below.val B.right.property B.below.property).up_left_mem h h h₁
      exact (off_diag_assemble h₂).elim
  subst l
  congr 1
  apply DiagramArms.ext
  · apply Subtype.ext
    have hr := congrArg (fun D => rightTail D (k.val+1)) hs
    simpa only [tail_assemble_right] using hr
  · apply Subtype.ext
    have hb := congrArg (fun D : YoungDiagram => rightTail D.transpose (k.val+1)) hs
    simpa only [tail_assemble_down] using hb

private lemma assembleShape_surjective {n : ℕ} : Function.Surjective (@assembleShape n) := by
  rintro ⟨D,hzero,hweight⟩
  have dne : (diagonal D).Nonempty := ⟨0,mem_diagonal.mpr hzero⟩
  let k := (diagonal D).max' dne
  have hk : (k,k) ∈ D := mem_diagonal.mp (Finset.max'_mem _ _)
  have hnext : (k+1,k+1) ∉ D := by
    intro hp
    have hn := Finset.le_max' _ _ (mem_diagonal.mpr hp)
    exact (Nat.not_succ_le_self k) hn
  have eq := assemble_dissection hk hnext
  have hsplit : 2*k*(k+1) + tailWeight (rightTail D (k+1)) + tailWeight (rightTail D.transpose (k+1)) = n := by
    rw [← assemble_weight (ha := rightTail_bound hnext) (hb := rightTail_bound (by simpa using hnext)), eq]
    exact hweight
  have hk' : k ≤ 2*k*(k+1) := calc
    k = k*1 := by rw [Nat.mul_one]
    _ ≤ k*(2*(k+1)) := Nat.mul_le_mul_left k (by omega)
    _ = _ := by ac_rfl
  have bound : k < n+1 := by omega
  refine ⟨⟨⟨k,bound⟩,⟨⟨_,rightTail_bound hnext⟩,⟨_,rightTail_bound (by simpa using hnext)⟩,hsplit⟩⟩,?_⟩
  exact Subtype.ext eq

private noncomputable def diagramArmsEquiv (n : ℕ) :
    (Σ k : Fin (n+1), DiagramArms n k.val) ≃ DiagramShape n :=
  Equiv.ofBijective assembleShape ⟨assembleShape_injective,assembleShape_surjective⟩

private noncomputable def diagramMultisetsEquiv (n k : ℕ)
    (e : {D : YoungDiagram // rowBound D (k+1)} ≃ Multiset (Fin (k+1)))
    (hw : ∀ D, tailWeight D.val = ((e D).map (oddArmWeight k)).sum) :
    DiagramArms n k ≃ DurfeeMultisets n k where
  toFun A := ⟨(e A.right,e A.below), by
    rw [← hw A.right, ← hw A.below]
    exact A.weight⟩
  invFun A := ⟨e.symm A.val.1,e.symm A.val.2, by
    rw [hw (e.symm A.val.1), hw (e.symm A.val.2), e.apply_symm_apply, e.apply_symm_apply]
    exact A.property⟩
  left_inv A := by
    apply DiagramArms.ext <;> exact e.symm_apply_apply _
  right_inv A := Subtype.ext (Prod.ext (e.apply_symm_apply _) (e.apply_symm_apply _))

/-- Split an odd Ferrers diagram into its Durfee square and its two arms. -/
noncomputable def durfee_equiv (n : ℕ) :
    WeightedColumns n ≃ Σ k : Fin (n+1), DurfeeArms n k.val :=
  (diagramEquiv n).trans <| (diagramArmsEquiv n).symm.trans <| Equiv.sigmaCongrRight fun k =>
    (diagramMultisetsEquiv n k (tail_multiset_equiv k) (tail_multiset_weight k)).trans
      (durfeeMultisetsEquiv n k)


end OMA.A053253

theorem OMA.solution : type_of% @OMA.S_oeis_a053253.main := by
  intro n
  rw [OMA.A053253.exact_omega_count n,
    Nat.card_congr ((OMA.A053253.durfee_equiv n).symm.trans
      (OMA.A053253.odd_partition_equiv n))]
