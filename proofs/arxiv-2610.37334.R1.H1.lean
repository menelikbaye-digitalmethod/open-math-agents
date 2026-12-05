import OMAReductions.R_arxiv_2610_37334_R1
import Mathlib

/-!
# Rational conjugacy growth in virtually abelian groups

The target is the cumulative form of Theorem 5.1 of Alex Evetts,
*Rational growth in virtually abelian groups* (2019), arXiv:1808.06371.

Words give weighted walks on the finite quotient by a normal abelian subgroup.
Their endpoints and lengths give semilinear sets in abelian coordinates.
Affine conjugacy equations allow lexicographic selection of one representative per
class and length bound. Weighted counting gives the resulting rational series.
-/

open OMA.S_arxiv_2610_37334 OMA.R_arxiv_2610_37334_R1
open Set Pointwise
open scoped BigOperators

namespace OMA.ConjugacyGrowth

/-! ## Counting weighted down-sets -/

private def layer {A : Type*} (w : A → ℕ) (s : Set A) (n : ℕ) : Set A :=
  {x | x ∈ s ∧ w x = n}

private noncomputable def countSeries {A : Type*} (w : A → ℕ) (s : Set A) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (layer w s n).ncard

private theorem coeff_countSeries {A : Type*} (w : A → ℕ) (s : Set A) (n : ℕ) :
    PowerSeries.coeff n (countSeries w s) = (layer w s n).ncard :=
  PowerSeries.coeff_mk _ _

private theorem countSeries_union {A : Type*} {w : A → ℕ} {s t : Set A}
    (hs : ∀ n, (layer w s n).Finite) (ht : ∀ n, (layer w t n).Finite) :
    countSeries w (s ∪ t) =
      countSeries w s + countSeries w t - countSeries w (s ∩ t) := by
  ext n
  simp only [map_sub, map_add, coeff_countSeries]
  have hu : layer w (s ∪ t) n = layer w s n ∪ layer w t n := by
    ext x; simp [layer, or_and_right]
  have hi : layer w (s ∩ t) n = layer w s n ∩ layer w t n := by
    ext x; simp [layer]
  rw [hu, hi]
  have h := Set.ncard_union_add_ncard_inter (layer w s n) (layer w t n) (hs n) (ht n)
  have hq : ((layer w s n ∪ layer w t n).ncard : ℚ) +
      (layer w s n ∩ layer w t n).ncard = (layer w s n).ncard + (layer w t n).ncard := by
    exact_mod_cast h
  linarith

private theorem countSeries_empty {A : Type*} (w : A → ℕ) : countSeries w ∅ = 0 := by
  ext n
  simp [coeff_countSeries, layer]

private theorem countSeries_image {A B : Type*} (w : B → ℕ) (s : Set A) (f : A → B)
    (hf : Set.InjOn f s) (d : ℕ) (v : A → ℕ) (hw : ∀ x ∈ s, w (f x) = d + v x) :
    countSeries w (f '' s) = PowerSeries.X ^ d * countSeries v s := by
  ext n
  simp only [coeff_countSeries, PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · rw [← Set.InjOn.ncard_image (s := layer v s (n - d)) (f := f) (hf.mono fun _ hx => hx.1)]
    apply congrArg (fun t : Set B => (t.ncard : ℚ))
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      change w (f x) = n at hy
      rw [hw x hx] at hy
      omega
    · rintro ⟨x, ⟨hx, hv⟩, rfl⟩
      refine ⟨⟨x, hx, rfl⟩, ?_⟩
      change v x = n - d at hv
      rw [hw x hx]
      omega
  · have he : layer w (f '' s) n = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨⟨x, hx, rfl⟩, hy⟩
      change w (f x) = n at hy
      rw [hw x hx] at hy
      omega
    simp [he]

private def weightSum {k : ℕ} (w : Fin k → ℕ) (x : Fin k → ℕ) : ℕ := ∑ i, w i * x i

private theorem weightSum_cons {k : ℕ} (w : Fin (k + 1) → ℕ) (j : ℕ) (u : Fin k → ℕ) :
    weightSum w (Fin.cons j u) = w 0 * j + weightSum (Fin.tail w) u := by
  simp [weightSum, Fin.sum_univ_succ, Fin.tail]

private theorem finite_layer_weight {k : ℕ} (w : Fin k → ℕ) (hw : ∀ i, 0 < w i)
    (s : Set (Fin k → ℕ)) (n : ℕ) : (layer (weightSum w) s n).Finite := by
  refine (Set.finite_Iic (fun _ : Fin k => n)).subset ?_
  intro x hx i
  change x i ≤ n
  have hn := hx.2
  change (∑ j, w j * x j) = n at hn
  calc
    x i = 1 * x i := (one_mul _).symm
    _ ≤ w i * x i := Nat.mul_le_mul_right _ (hw i)
    _ ≤ n := hn ▸ Finset.single_le_sum (fun j _ => Nat.zero_le (w j * x j)) (Finset.mem_univ i)

private def headSlice {k : ℕ} (D : Set (Fin (k + 1) → ℕ)) (j : ℕ) : Set (Fin k → ℕ) :=
  {u | Fin.cons j u ∈ D}

private def dropSlice {k : ℕ} (D : Set (Fin (k + 1) → ℕ)) : Set (Fin (k + 1) → ℕ) :=
  {x | Fin.cons (x 0 + 1) (Fin.tail x) ∈ D}

private theorem countSeries_cons {k : ℕ} (w : Fin (k + 1) → ℕ) (hw : ∀ i, 0 < w i)
    (D : Set (Fin (k + 1) → ℕ)) :
    countSeries (weightSum w) D = countSeries (weightSum (Fin.tail w)) (headSlice D 0) +
      PowerSeries.X ^ w 0 * countSeries (weightSum w) (dropSlice D) := by
  let f : (Fin k → ℕ) → (Fin (k + 1) → ℕ) := fun x => Fin.cons 0 x
  let g : (Fin (k + 1) → ℕ) → (Fin (k + 1) → ℕ) :=
    fun x => Fin.cons (x 0 + 1) (Fin.tail x)
  have he : D = f '' headSlice D 0 ∪ g '' dropSlice D := by
    ext x
    constructor
    · intro hx
      cases h : x 0 with
      | zero => exact Or.inl ⟨Fin.tail x, by simpa [headSlice, ← h] using hx,
          by simp [f, ← h]⟩
      | succ j =>
        have hg : g (Fin.cons j (Fin.tail x)) = x := by
          simp [g, ← h]
        refine Or.inr ⟨Fin.cons j (Fin.tail x), ?_, hg⟩
        change g (Fin.cons j (Fin.tail x)) ∈ D
        rwa [hg]
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · exact hu
      · exact hu
  have hd : f '' headSlice D 0 ∩ g '' dropSlice D = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨⟨x, _, rfl⟩, y, _, hy⟩
    have := congrFun hy 0
    simp [f, g] at this
  have hf : Function.Injective f := fun x y h => by
    simpa [f] using congrArg Fin.tail h
  have hg : Function.Injective g := fun x y h => by
    have h₀ : x 0 = y 0 := by simpa [g] using congrFun h 0
    have ht : Fin.tail x = Fin.tail y := by simpa [g] using congrArg Fin.tail h
    rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, h₀, ht]
  conv_lhs => rw [he, countSeries_union (finite_layer_weight w hw _) (finite_layer_weight w hw _)]
  rw [hd, countSeries_empty, sub_zero, countSeries_image _ _ f hf.injOn 0 (weightSum (Fin.tail w)),
    countSeries_image _ _ g hg.injOn (w 0) (weightSum w), pow_zero, one_mul]
  · intro x _
    rw [show g x = Fin.cons (x 0 + 1) (Fin.tail x) from rfl, weightSum_cons,
      ← Fin.cons_self_tail x, weightSum_cons]
    simp only [Nat.mul_succ, Fin.cons_zero, Fin.tail_cons]
    omega
  · intro x _
    simp [f, weightSum_cons]

private theorem rational_weight_downset : ∀ {k : ℕ} (w : Fin k → ℕ), (∀ i, 0 < w i) →
    ∀ D : Set (Fin k → ℕ), (∀ ⦃x y⦄, x ≤ y → y ∈ D → x ∈ D) →
      RationalSeries (countSeries (weightSum w) D) := by
  intro k
  induction k with
  | zero =>
    intro w _ D _
    apply rationalSeries_mk_of_finite_support _ 0
    intro n hn
    have he : layer (weightSum w) D n = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have : 0 = n := by simpa [weightSum] using hx.2
      omega
    simp [he]
  | succ k ih =>
    intro w hw D hD
    have hdown (j : ℕ) (x y : Fin k → ℕ) (h : x ≤ y) (hy : y ∈ headSlice D j) :
        x ∈ headSlice D j := hD (Fin.cons_le_cons.mpr ⟨le_rfl, h⟩) hy
    have hanti (j : ℕ) : headSlice D (j + 1) ⊆ headSlice D j :=
      fun _ hx => hD (Fin.cons_le_cons.mpr ⟨Nat.le_succ _, le_rfl⟩) hx
    obtain ⟨J, hJ⟩ := downsets_stabilize k (headSlice D) hdown hanti
    suffices h : ∀ (j : ℕ) (E : Set (Fin (k + 1) → ℕ)),
        (∀ l, j ≤ l → headSlice E l = headSlice E j) →
        (∀ l, ∀ ⦃x y⦄, x ≤ y → y ∈ headSlice E l → x ∈ headSlice E l) →
        RationalSeries (countSeries (weightSum w) E) by
      exact h J D hJ (fun j _ _ => hdown j _ _)
    intro j
    induction j with
    | zero =>
      intro E hE hdownE
      have he : dropSlice E = E := by
        ext x
        change Fin.tail x ∈ headSlice E (x 0 + 1) ↔ x ∈ E
        rw [hE _ (Nat.zero_le _), ← hE (x 0) (Nat.zero_le _)]
        simp [headSlice]
      have hrat := ih (Fin.tail w) (fun i => hw i.succ) (headSlice E 0) (hdownE 0)
      apply rationalSeries_of_polynomial_mul (1 - Polynomial.X ^ w 0)
      · intro h
        have h₀ := congrArg (Polynomial.eval 0) h
        simp [zero_pow (hw 0).ne'] at h₀
      · rw [map_sub, map_one, map_pow, algebraMap_X, sub_mul, one_mul]
        have hrec := countSeries_cons w hw E
        rw [he] at hrec
        rw [sub_eq_of_eq_add hrec]
        exact hrat
    | succ j hj =>
      intro E hE hdownE
      rw [countSeries_cons w hw E]
      refine rationalSeries_add (ih _ (fun i => hw i.succ) _ (hdownE 0))
        (rationalSeries_X_pow_mul _ (hj (dropSlice E) ?_ ?_))
      · intro l hl
        have hs (a : ℕ) : headSlice (dropSlice E) a = headSlice E (a + 1) := by
          ext x; simp [headSlice, dropSlice]
        rw [hs, hs, hE _ (Nat.succ_le_succ hl)]
      · intro l x y h hy
        apply hdownE (l + 1) h
        simpa [headSlice, dropSlice] using hy

/-! ## Counting semilinear sets -/

/-- A fibre of an affine equation is a finite union of translates of its homogeneous solutions. -/
private theorem affine_fibre {X M : Type*} [AddCommMonoid X] [AddMonoid.FG X]
    [AddCancelCommMonoid M] (f g : X →+ M) :
    (f.eqLocusM g).FG ∧ ∀ a b : M, ∃ B : Set X, B.Finite ∧
      {x | a + f x = b + g x} = B + (f.eqLocusM g : Set X) := by
  obtain ⟨k, e, he⟩ := AddSubmonoid.fg_iff_exists_fin_addMonoidHom.mp
    (AddMonoid.FG.fg_top (M := X))
  have hes : Function.Surjective e := AddMonoidHom.mrange_eq_top.mp he
  let F := f.comp e
  let G := g.comp e
  let K := F.eqLocusM G
  have hmap : K.map e = f.eqLocusM g := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · intro hx
      obtain ⟨v, rfl⟩ := hes x
      exact ⟨v, hx, rfl⟩
  have finite_min (p : (Fin k → ℕ) → Prop) :
      {x | Minimal p x}.Finite := by
    apply WellQuasiOrderedLE.finite_of_isAntichain
    intro x hx y hy hne hxy
    exact hne (le_antisymm hxy (hy.2 hx.1 hxy))
  have hsplit {a b : M} {x y : Fin k → ℕ}
      (hx : a + F x = b + G x) (hxy : a + F (x + y) = b + G (x + y)) :
      y ∈ K := by
    change F y = G y
    simpa only [map_add, ← add_assoc, hx, add_left_cancel_iff] using hxy
  have hk : K.FG := by
    let B : Set (Fin k → ℕ) := {x | Minimal (fun x => x ∈ K ∧ x ≠ 0) x}
    refine (AddSubmonoid.fg_iff K).mpr ⟨B, le_antisymm ?_ ?_, finite_min _⟩
    · exact AddSubmonoid.closure_le.mpr fun x hx => hx.1.1
    · intro x
      induction x using (wellFounded_lt (α := Fin k → ℕ)).induction with | h x ih =>
      intro hx
      by_cases h0 : x = 0
      · simp [h0]
      obtain ⟨y, hyx, hy⟩ := exists_minimal_le_of_wellFoundedLT (fun x => x ∈ K ∧ x ≠ 0) x
        ⟨hx, h0⟩
      obtain ⟨z, rfl⟩ := exists_add_of_le hyx
      have hy' : F y = G y := hy.1.1
      have hx' : F (y + z) = G (y + z) := hx
      have hz := hsplit (a := 0) (b := 0) (by simpa using hy') (by simpa using hx')
      have hzy : z < y + z := by
        apply lt_of_le_of_ne (le_add_self : z ≤ y + z)
        intro h
        exact hy.1.2 (by simpa using add_right_cancel (show y + z = 0 + z by simpa using h.symm))
      exact (AddSubmonoid.closure B).add_mem (AddSubmonoid.mem_closure_of_mem hy) (ih z hzy hz)
  refine ⟨hmap ▸ hk.map e, ?_⟩
  intro a b
  let p : (Fin k → ℕ) → Prop := fun x => a + F x = b + G x
  let B : Set (Fin k → ℕ) := {x | Minimal p x}
  have hB : {x | p x} = B + (K : Set (Fin k → ℕ)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hyx, hy⟩ := exists_minimal_le_of_wellFoundedLT p x hx
      obtain ⟨z, rfl⟩ := exists_add_of_le hyx
      exact Set.mem_add.mpr ⟨y, hy, z, hsplit hy.1 hx, rfl⟩
    · rintro ⟨y, hy, z, hz, rfl⟩
      change F z = G z at hz
      have hy' : a + F y = b + G y := hy.1
      change a + F (y + z) = b + G (y + z)
      simp only [map_add, ← add_assoc, hy', hz]
  refine ⟨e '' B, (finite_min p).image e, ?_⟩
  have hE : {x | a + f x = b + g x} = e '' {x | p x} := by
    exact (Set.image_preimage_eq {x | a + f x = b + g x} hes).symm
  rw [hE, hB, ← hmap, AddSubmonoid.coe_map]
  ext x
  constructor
  · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
    exact Set.mem_add.mpr ⟨e u, ⟨u, hu, rfl⟩, e v, ⟨v, hv, rfl⟩, (map_add e u v).symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨u + v, Set.mem_add.mpr ⟨u, hu, v, hv, rfl⟩, map_add e u v⟩

private def commonPeriods {M : Type*} [AddCommMonoid M] (s : Set M) : Prop :=
  ∃ (B : Set M) (P : AddSubmonoid M), B.Finite ∧ P.FG ∧ s = B + (P : Set M)

private theorem common_of_linear {M : Type*} [AddCommMonoid M] {s : Set M}
    (h : IsLinearSet s) : commonPeriods s := by
  obtain ⟨a, P, hP, rfl⟩ := isLinearSet_iff_exists_fg_eq_vadd.mp h
  exact ⟨{a}, P, Set.finite_singleton _, hP, by rw [Set.singleton_add]; rfl⟩

private theorem common_inter {M : Type*} [AddCancelCommMonoid M] {s t : Set M}
    (hs : commonPeriods s) (ht : commonPeriods t) : commonPeriods (s ∩ t) := by
  obtain ⟨B, P, hB, hP, rfl⟩ := hs
  obtain ⟨C, Q, hC, hQ, rfl⟩ := ht
  let : AddMonoid.FG P := (AddMonoid.fg_iff_addSubmonoid_fg P).mpr hP
  let : AddMonoid.FG Q := (AddMonoid.fg_iff_addSubmonoid_fg Q).mpr hQ
  let f : P × Q →+ M := P.subtype.comp (AddMonoidHom.fst P Q)
  let g : P × Q →+ M := Q.subtype.comp (AddMonoidHom.snd P Q)
  obtain ⟨hK, hdecomp⟩ := affine_fibre f g
  choose D hD hEq using hdecomp
  let E : Set M := ⋃ a ∈ B, ⋃ b ∈ C, (fun x => a + f x) '' D a b
  have hE : E.Finite := hB.biUnion fun a _ => hC.biUnion fun b _ => (hD a b).image _
  refine ⟨E, (f.eqLocusM g).map f, hE, hK.map f, ?_⟩
  ext x
  constructor
  · rintro ⟨⟨a, ha, p, hp, rfl⟩, b, hb, q, hq, heq⟩
    let y : P × Q := (⟨p, hp⟩, ⟨q, hq⟩)
    have hy : y ∈ {y | a + f y = b + g y} := heq.symm
    rw [hEq] at hy
    obtain ⟨u, hu, v, hv, huv⟩ := Set.mem_add.mp hy
    refine Set.mem_add.mpr ⟨a + f u, ?_, f v, ⟨v, hv, rfl⟩, ?_⟩
    · exact Set.mem_iUnion₂.mpr ⟨a, ha, Set.mem_iUnion₂.mpr ⟨b, hb, u, hu, rfl⟩⟩
    · rw [add_assoc, ← map_add, huv]
      rfl
  · rintro ⟨z, hz, _, ⟨v, hv, rfl⟩, rfl⟩
    obtain ⟨a, ha, hz⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨b, hb, u, hu, rfl⟩ := Set.mem_iUnion₂.mp hz
    have huv : u + v ∈ {y | a + f y = b + g y} := by
      rw [hEq]
      exact Set.mem_add.mpr ⟨u, hu, v, hv, rfl⟩
    change a + f (u + v) = b + g (u + v) at huv
    change (a + f u) + f v ∈ (B + (P : Set M)) ∩ (C + (Q : Set M))
    rw [add_assoc, ← map_add]
    exact ⟨⟨a, ha, f (u + v), (u + v).1.2, rfl⟩,
      b, hb, g (u + v), (u + v).2.2, huv.symm⟩

private def periodEval {M : Type*} [AddCommMonoid M] {k : ℕ} (p : Fin k → M) :
    (Fin k → ℕ) →+ M where
  toFun x := ∑ i, x i • p i
  map_zero' := by simp
  map_add' x y := by simp [add_nsmul, Finset.sum_add_distrib]

private theorem range_periodEval {M : Type*} [AddCommMonoid M] {k : ℕ} (p : Fin k → M) :
    Set.range (periodEval p) = (AddSubmonoid.closure (Set.range p) : Set M) := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    change (∑ i, v i • p i) ∈ AddSubmonoid.closure (Set.range p)
    exact AddSubmonoid.sum_mem _ fun i _ =>
      (AddSubmonoid.closure (Set.range p)).nsmul_mem
        (AddSubmonoid.mem_closure_of_mem (Set.mem_range_self i)) _
  · intro hx
    induction hx using AddSubmonoid.closure_induction with
    | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        refine ⟨Pi.single i (1 : ℕ), ?_⟩
        change (∑ j, (Pi.single i 1 : Fin k → ℕ) j • p j) = p i
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          simp [Pi.single_eq_of_ne hj]
        · simp
    | zero => exact ⟨0, map_zero _⟩
    | add x y _ _ hx hy =>
        obtain ⟨u, rfl⟩ := hx
        obtain ⟨v, rfl⟩ := hy
        exact ⟨u + v, map_add _ _ _⟩

private theorem finite_layer_mono {A : Type*} {w : A → ℕ} {s t : Set A}
    (h : ∀ n, (layer w t n).Finite) (hst : s ⊆ t) : ∀ n, (layer w s n).Finite :=
  fun n => (h n).subset fun _ hx => ⟨hst hx.1, hx.2⟩

private theorem rational_difference_translate {M : Type*} [AddCancelCommMonoid M]
    {k : ℕ} (p : Fin k → M) (w : M →+ ℕ) (hw : ∀ i, 0 < w (p i)) (b : M)
    (t : Set M) (ht : ∀ x ∈ t, ∀ v, x + periodEval p v ∈ t) :
    RationalSeries (countSeries w (((fun x => b + periodEval p x) '' Set.univ) \ t)) := by
  let f : (Fin k → ℕ) → M := fun x => b + periodEval p x
  obtain ⟨D, hdown, hex, huniq⟩ := exists_normalForms k f (by
    intro x y z h
    simpa [f, map_add, ← add_assoc] using congrArg (· + periodEval p z) h)
  let E := {x ∈ D | f x ∉ t}
  have hE : f '' E = (f '' Set.univ) \ t := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, Set.mem_univ _, rfl⟩, hx.2⟩
    · rintro ⟨⟨x, _, rfl⟩, hx⟩
      obtain ⟨z, hz, he⟩ := hex x
      exact ⟨z, ⟨hz, he ▸ hx⟩, he⟩
  change RationalSeries (countSeries w ((f '' Set.univ) \ t))
  rw [← hE, countSeries_image _ E f (fun _ hx _ hy he => huniq _ hx.1 _ hy.1 he)
    (w b) (weightSum fun i => w (p i))]
  · apply rationalSeries_X_pow_mul
    apply rational_weight_downset _ hw E
    intro x y hxy hy
    refine ⟨hdown x y hxy hy.1, ?_⟩
    obtain ⟨z, rfl⟩ := exists_add_of_le hxy
    intro hx
    have hh := ht (f x) hx z
    exact hy.2 (by simpa [f, map_add, ← add_assoc] using hh)
  · intro x _
    simp [f, periodEval, weightSum, map_sum, Nat.mul_comm]

private theorem rational_common {k : ℕ} (w : (Fin k → ℕ) →+ ℕ)
    (s : Set (Fin k → ℕ)) (hs : commonPeriods s) (hfinite : ∀ n, (layer w s n).Finite) :
    RationalSeries (countSeries w s) := by
  classical
  obtain ⟨B, P, hB, hP, rfl⟩ := hs
  by_cases hB0 : B = ∅
  · simpa [hB0, countSeries_empty] using rationalSeries_zero
  have pos : ∀ p ∈ P, p ≠ 0 → 0 < w p := by
    intro p hp hp0
    by_contra hn
    have hw : w p = 0 := by omega
    obtain ⟨b, hb⟩ := Set.nonempty_iff_ne_empty.mpr hB0
    obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
      by_contra! h
      exact hp0 (funext h)
    let e : ℕ → (Fin k → ℕ) := fun j => b + j • p
    have he : Function.Injective e := by
      intro x y h
      have hh := congrFun h i
      change b i + x * p i = b i + y * p i at hh
      exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hi) (Nat.add_left_cancel hh)
    have hsub : Set.range e ⊆ layer w (B + (P : Set (Fin k → ℕ))) (w b) := by
      rintro _ ⟨j, rfl⟩
      exact ⟨Set.mem_add.mpr ⟨b, hb, j • p, P.nsmul_mem hp _, rfl⟩,
        by change w (b + j • p) = w b; rw [map_add, map_nsmul, hw, nsmul_zero, add_zero]⟩
    exact (Set.infinite_range_of_injective he) ((hfinite _).subset hsub)
  obtain ⟨T, hT, hTf⟩ := (AddSubmonoid.fg_iff P).mp hP
  let T' := T \ {0}
  have hT' : AddSubmonoid.closure T' = P := by
    apply le_antisymm
    · rw [← hT]
      exact AddSubmonoid.closure_mono Set.sdiff_subset
    · rw [← hT, AddSubmonoid.closure_le]
      intro x hx
      by_cases h : x = 0
      · simp [h]
      · exact AddSubmonoid.mem_closure_of_mem ⟨hx, h⟩
  let : Finite T' := (hTf.subset Set.sdiff_subset : T'.Finite)
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin T'
  let p : Fin m → (Fin k → ℕ) := fun i => (e.symm i).1
  have hp : Set.range p = T' := by
    ext x
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (e.symm i).2, fun hx => ⟨e ⟨x, hx⟩, by simp [p]⟩⟩
  have hrange : Set.range (periodEval p) = (P : Set (Fin k → ℕ)) := by
    rw [range_periodEval, hp, hT']
  have hpos : ∀ i, 0 < w (p i) := fun i =>
    pos _ (hT ▸ AddSubmonoid.mem_closure_of_mem (e.symm i).2.1) (e.symm i).2.2
  rw [← hB.coe_toFinset] at hfinite ⊢
  generalize hB.toFinset = Bs at hfinite ⊢
  clear hB0 hB
  induction Bs using Finset.induction_on with
  | empty => simpa [countSeries_empty] using rationalSeries_zero
  | insert b Bs _ ih =>
    let t := (Bs : Set (Fin k → ℕ)) + (P : Set (Fin k → ℕ))
    let r := (fun x => b + periodEval p x) '' (Set.univ : Set (Fin m → ℕ))
    have ht : ∀ x ∈ t, ∀ v, x + periodEval p v ∈ t := by
      rintro _ ⟨a, ha, q, hq, rfl⟩ v
      have hv : periodEval p v ∈ P := by rw [← SetLike.mem_coe, ← hrange]; exact ⟨v, rfl⟩
      exact Set.mem_add.mpr ⟨a, ha, _, P.add_mem hq hv, (add_assoc _ _ _).symm⟩
    have he : ((↑(insert b Bs) : Set (Fin k → ℕ)) + (P : Set (Fin k → ℕ))) =
        t ∪ (r \ t) := by
      have hr : r = {b} + (P : Set (Fin k → ℕ)) := by
        rw [Set.singleton_add, ← hrange, ← Set.image_univ, Set.image_image]
      rw [Set.union_sdiff_self, Finset.coe_insert, ← Set.singleton_union, Set.union_add,
        ← hr, Set.union_comm]
    rw [he] at hfinite ⊢
    rw [countSeries_union (finite_layer_mono hfinite Set.subset_union_left)
      (finite_layer_mono hfinite Set.subset_union_right)]
    have hd : t ∩ (r \ t) = ∅ := by ext x; simp
    rw [hd, countSeries_empty, sub_zero]
    exact rationalSeries_add (ih (finite_layer_mono hfinite Set.subset_union_left))
      (rational_difference_translate p w hpos b t ht)

private theorem rational_semilinear {k : ℕ} (w : (Fin k → ℕ) →+ ℕ)
    (s : Set (Fin k → ℕ)) (hs : IsSemilinearSet s) (hfinite : ∀ n, (layer w s n).Finite) :
    RationalSeries (countSeries w s) := by
  classical
  obtain ⟨L, hL, rfl⟩ := isSemilinearSet_iff.mp hs
  suffices hh : ∀ t, commonPeriods t →
      (∀ n, (layer w (t ∩ ⋃₀ (L : Set (Set (Fin k → ℕ)))) n).Finite) →
        RationalSeries (countSeries w (t ∩ ⋃₀ (L : Set (Set (Fin k → ℕ))))) by
    have ht : commonPeriods (Set.univ : Set (Fin k → ℕ)) :=
      common_of_linear IsLinearSet.univ
    simpa using hh Set.univ ht (by simpa using hfinite)
  clear hfinite hs
  induction L using Finset.induction_on with
  | empty => simp [countSeries_empty, rationalSeries_zero]
  | insert a L _ ih =>
    intro t ht hfin
    have hr : commonPeriods (t ∩ a) := common_inter ht (common_of_linear (hL a (by simp)))
    let u : Set (Fin k → ℕ) := ⋃₀ (L : Set (Set (Fin k → ℕ)))
    have he : t ∩ ⋃₀ (↑(insert a L) : Set (Set (Fin k → ℕ))) = (t ∩ a) ∪ (t ∩ u) := by
      rw [Finset.coe_insert, Set.sUnion_insert, Set.inter_union_distrib_left]
    rw [he] at hfin ⊢
    have ha := finite_layer_mono hfin Set.subset_union_left
    have hu := finite_layer_mono hfin Set.subset_union_right
    have h' : ∀ b ∈ L, IsLinearSet b := fun b hb => hL b (Finset.mem_insert_of_mem hb)
    rw [countSeries_union ha hu, show (t ∩ a) ∩ (t ∩ u) = (t ∩ a) ∩ u by
      ext x; simp; tauto]
    exact rationalSeries_sub (rationalSeries_add (rational_common w _ hr ha) (ih h' t ht hu))
      (ih h' (t ∩ a) hr (finite_layer_mono ha Set.inter_subset_left))

/-! ## Selecting representatives across linear parametrisations -/

private theorem semilinear_lt {M : Type*} [AddCommMonoid M] [AddMonoid.FG M]
    (f g : M →+ ℕ) : IsSemilinearSet {x | f x < g x} := by
  let fst := AddMonoidHom.fst M ℕ
  let snd := AddMonoidHom.snd M ℕ
  have h := isSemilinearSet_setOfPred_eq (1 : ℕ) 0 (f.comp fst + snd) (g.comp fst)
  convert h.image fst using 1
  ext x
  constructor
  · intro hx
    refine ⟨(x, g x - (f x + 1)), ?_, rfl⟩
    change 1 + (f x + (g x - (f x + 1))) = 0 + g x
    change f x < g x at hx
    omega
  · rintro ⟨⟨y, j⟩, hj, rfl⟩
    change 1 + (f y + j) = 0 + g y at hj
    change f y < g y
    omega

private theorem semilinear_lex (k : ℕ) :
    IsSemilinearSet {p : (Fin k → ℕ) × (Fin k → ℕ) | toLex p.2 < toLex p.1} := by
  let X := Fin k → ℕ
  let f (i : Fin k) : X × X →+ ℕ :=
    (Pi.evalAddMonoidHom (fun _ : Fin k => ℕ) i).comp (AddMonoidHom.fst X X)
  let g (i : Fin k) : X × X →+ ℕ :=
    (Pi.evalAddMonoidHom (fun _ : Fin k => ℕ) i).comp (AddMonoidHom.snd X X)
  have he : {p : X × X | toLex p.2 < toLex p.1} =
      ⋃ i : Fin k, {p | g i p < f i p} ∩ ⋂ j : {j : Fin k // j < i}, {p | f j p = g j p} := by
    ext p
    change (∃ i : Fin k, (∀ j, j < i → p.2 j = p.1 j) ∧ p.2 i < p.1 i) ↔ _
    simp [f, g, eq_comm, and_comm]
  rw [he]
  refine IsSemilinearSet.iUnion fun i => (semilinear_lt (g i) (f i)).inter
    (IsSemilinearSet.iInter fun j => ?_)
  simpa only [zero_add] using isSemilinearSet_setOfPred_eq 0 0 (f j) (g j)

/-- Lexicographic minimisation in a finite family of parametrisations gives semilinear
sets of representatives when equality of images at equal degree is semilinear. -/
private theorem rational_charts {Y : Type*} {m : ℕ} (k : Fin m → ℕ)
    (b : Fin m → ℕ) (w : ∀ i, (Fin (k i) → ℕ) →+ ℕ)
    (f : ∀ i, (Fin (k i) → ℕ) → Y)
    (hrel : ∀ i j, IsSemilinearSet {p : (Fin (k i) → ℕ) × (Fin (k j) → ℕ) |
      f i p.1 = f j p.2 ∧ b i + w i p.1 = b j + w j p.2})
    (hfinite : ∀ n, {y : Y | ∃ i x, f i x = y ∧ b i + w i x = n}.Finite) :
    RationalSeries (PowerSeries.mk fun n =>
      ({y : Y | ∃ i x, f i x = y ∧ b i + w i x = n}.ncard : ℚ)) := by
  classical
  let X (i : Fin m) := Fin (k i) → ℕ
  let deg (i : Fin m) (x : X i) := b i + w i x
  let R (i j : Fin m) : Set (X i × X j) :=
    {p | f i p.1 = f j p.2 ∧ deg i p.1 = deg j p.2}
  let good (i : Fin m) : Set (X i) :=
    Set.univ \ ((Prod.fst '' (R i i ∩ {p | toLex p.2 < toLex p.1})) ∪
      ⋃ j : {j : Fin m // j < i}, Prod.fst '' R i j)
  have hgood (i : Fin m) : IsSemilinearSet (good i) :=
    IsSemilinearSet.univ.sdiff (((hrel i i).inter (semilinear_lex _)).image
      (AddMonoidHom.fst (X i) (X i)) |>.union
      (IsSemilinearSet.iUnion fun j => (hrel i j).image (AddMonoidHom.fst (X i) (X j))))
  have hmem {i : Fin m} {x : X i} : x ∈ good i ↔
      (∀ y, f i x = f i y → deg i x = deg i y → ¬ toLex y < toLex x) ∧
      (∀ j, j < i → ∀ y, f i x = f j y → deg i x ≠ deg j y) := by
    simp only [good, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_union, not_or,
      Set.mem_image, Set.mem_inter_iff, Set.mem_iUnion, Prod.exists, R, Set.mem_ofPred_eq,
      not_exists, not_and, Subtype.forall]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨fun y hy hd hl => h₁ x y ⟨⟨hy, hd⟩, hl⟩ rfl,
        fun j hj y hy hd => h₂ j hj x y ⟨hy, hd⟩ rfl⟩
    · rintro ⟨h₁, h₂⟩
      refine ⟨?_, ?_⟩
      · rintro a y ⟨⟨hf, hd⟩, hl⟩ rfl
        exact h₁ y hf hd hl
      · rintro j hj a y ⟨hf, hd⟩ rfl
        exact h₂ j hj y hf hd
  have hunique {i j : Fin m} {x : X i} {y : X j} (hx : x ∈ good i) (hy : y ∈ good j)
      (hf : f i x = f j y) (hd : deg i x = deg j y) : (⟨i, x⟩ : Σ l, X l) = ⟨j, y⟩ := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact False.elim ((hmem.mp hy).2 i hij x hf.symm hd.symm)
    · have hxy : toLex (α := X i) x = toLex y :=
        le_antisymm (le_of_not_gt ((hmem.mp hx).1 y hf hd))
          (le_of_not_gt ((hmem.mp hy).1 x hf.symm hd.symm))
      exact congrArg (Sigma.mk i) (congrArg ofLex hxy)
    · exact False.elim ((hmem.mp hx).2 j hji y hf hd)
  let T (n : ℕ) : Set Y := {y | ∃ i x, f i x = y ∧ deg i x = n}
  let V (n : ℕ) (i : Fin m) := layer (deg i) (good i) n
  let toT (n : ℕ) (z : Σ i, V n i) : T n := ⟨f z.1 z.2.1, z.1, z.2.1, rfl, z.2.2.2⟩
  have hinj (n : ℕ) : Function.Injective (toT n) := by
    rintro ⟨i, x, hx, hxn⟩ ⟨j, y, hy, hyn⟩ he
    have hh := hunique hx hy (congrArg Subtype.val he) (hxn.trans hyn.symm)
    cases hh
    rfl
  have hsurj (n : ℕ) : Function.Surjective (toT n) := by
    rintro ⟨y, hy⟩
    let I : Set (Fin m) := {i | ∃ x, f i x = y ∧ deg i x = n}
    obtain ⟨i, hi, hmin⟩ := wellFounded_lt.has_min I hy
    let U : Set (Lex (X i)) := {x | f i (ofLex x) = y ∧ deg i (ofLex x) = n}
    obtain ⟨x, hx, hxMin⟩ := wellFounded_lt.has_min U hi
    have hx' : ofLex x ∈ good i := by
      apply hmem.mpr
      refine ⟨?_, ?_⟩
      · intro z hz hzn
        exact hxMin (toLex z) ⟨hz.symm.trans hx.1, hzn.symm.trans hx.2⟩
      · intro j hij z hz hzn
        exact hmin j ⟨z, hz.symm.trans hx.1, hzn.symm.trans hx.2⟩ hij
    exact ⟨⟨i, ofLex x, hx', hx.2⟩, Subtype.ext hx.1⟩
  have hV (n : ℕ) (i : Fin m) : (V n i).Finite := by
    have : Finite (T n) := hfinite n
    have hi : Function.Injective (Sigma.mk (β := fun j => ↥(V n j)) i) :=
      fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2
    exact Finite.of_injective _ ((hinj n).comp hi)
  have hr (i : Fin m) : RationalSeries (countSeries (deg i) (good i)) := by
    have he := countSeries_image (deg i) (good i) id (fun _ _ _ _ h => h) (b i) (w i)
      (fun _ _ => rfl)
    rw [Set.image_id] at he
    rw [he]
    apply rationalSeries_X_pow_mul
    apply rational_semilinear _ _ (hgood i)
    intro n
    apply (hV (b i + n) i).subset
    rintro x ⟨hx, hxn⟩
    exact ⟨hx, congrArg (b i + ·) hxn⟩
  have he : (PowerSeries.mk fun n => ((T n).ncard : ℚ)) =
      ∑ i : Fin m, countSeries (deg i) (good i) := by
    ext n
    simp only [PowerSeries.coeff_mk, map_sum, coeff_countSeries]
    let (i : Fin m) : Finite (V n i) := hV n i
    have hc := Nat.card_congr (Equiv.ofBijective (toT n) ⟨hinj n, hsurj n⟩)
    rw [Nat.card_sigma] at hc
    exact_mod_cast hc.symm
  change RationalSeries (PowerSeries.mk fun n => ((T n).ncard : ℚ))
  rw [he]
  exact rationalSeries_sum _ _ fun i _ => hr i

/-! ## Weighted walks on a finite graph -/

/-- A weighted walk whose internal vertices belong to a prescribed set. -/
private inductive Walk {Q M : Type*} [AddZeroClass M] (E : Q → Q → Set M) (U : Set Q) :
    Q → Q → M → Prop
  | nil (i : Q) : Walk E U i i 0
  | edge {i j : Q} {a : M} : a ∈ E i j → Walk E U i j a
  | join {i j k : Q} {a b : M} :
      j ∈ U → Walk E U i j a → Walk E U j k b → Walk E U i k (a + b)

private def walkSet {Q M : Type*} [AddZeroClass M] (E : Q → Q → Set M) (U : Set Q)
    (i j : Q) : Set M := {a | Walk E U i j a}

private theorem walk_mono {Q M : Type*} [AddZeroClass M] {E : Q → Q → Set M}
    {U V : Set Q} (h : U ⊆ V) {i j : Q} {a : M} (ha : Walk E U i j a) :
    Walk E V i j a := by
  induction ha with
  | nil i => exact .nil i
  | edge ha => exact .edge ha
  | join ht _ _ ha hb => exact .join (h ht) ha hb

private theorem walk_insert {Q M : Type*} [AddCommMonoid M] (E : Q → Q → Set M)
    (U : Set Q) (k i j : Q) :
    walkSet E (insert k U) i j =
      walkSet E U i j ∪
        ((walkSet E U i k + (AddSubmonoid.closure (walkSet E U k k) : Set M)) + walkSet E U k j) := by
  let P := walkSet E U
  let L := AddSubmonoid.closure (P k k)
  let T (a b : Q) := (P a k + (L : Set M)) + P k b
  have asLeft {a : Q} {x : M} (h : x ∈ P a k ∪ T a k) : x ∈ P a k + (L : Set M) := by
    rcases h with hx | ⟨_, ⟨u, hu, v, hv, rfl⟩, w, hw, rfl⟩
    · exact Set.mem_add.mpr ⟨x, hx, 0, L.zero_mem, add_zero _⟩
    · exact Set.mem_add.mpr ⟨u, hu, v + w, L.add_mem hv (AddSubmonoid.mem_closure_of_mem hw),
        (add_assoc _ _ _).symm⟩
  have asRight {b : Q} {x : M} (h : x ∈ P k b ∪ T k b) : x ∈ (L : Set M) + P k b := by
    rcases h with hx | ⟨_, ⟨u, hu, v, hv, rfl⟩, w, hw, rfl⟩
    · exact Set.mem_add.mpr ⟨0, L.zero_mem, x, hx, zero_add _⟩
    · exact Set.mem_add.mpr ⟨u + v, L.add_mem (AddSubmonoid.mem_closure_of_mem hu) hv, w, hw, rfl⟩
  change walkSet E (insert k U) i j = P i j ∪ T i j
  ext x
  constructor
  · intro hx
    change Walk E (insert k U) i j x at hx
    induction hx with
    | nil i => exact Or.inl (Walk.nil i)
    | edge ha => exact Or.inl (Walk.edge ha)
    | @join i t j a b ht _ _ ha hb =>
      rcases Set.mem_insert_iff.mp ht with rfl | ht
      · obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_add.mp (asLeft ha)
        obtain ⟨w, hw, z, hz, rfl⟩ := Set.mem_add.mp (asRight hb)
        exact Or.inr (Set.mem_add.mpr ⟨u + (v + w),
          Set.mem_add.mpr ⟨u, hu, v + w, L.add_mem hv hw, rfl⟩, z, hz, by ac_rfl⟩)
      · rcases ha with ha | ⟨_, ⟨a₁, h₁, a₂, h₂, rfl⟩, a₃, h₃, rfl⟩ <;>
          rcases hb with hb | ⟨_, ⟨b₁, g₁, b₂, g₂, rfl⟩, b₃, g₃, rfl⟩
        · exact Or.inl (Walk.join ht ha hb)
        · exact Or.inr (Set.mem_add.mpr ⟨(a + b₁) + b₂,
            Set.mem_add.mpr ⟨a + b₁, Walk.join ht ha g₁, b₂, g₂, rfl⟩, b₃, g₃, by ac_rfl⟩)
        · exact Or.inr (Set.mem_add.mpr ⟨a₁ + a₂, Set.mem_add.mpr ⟨a₁, h₁, a₂, h₂, rfl⟩,
            a₃ + b, Walk.join ht h₃ hb, by ac_rfl⟩)
        · have hl : a₃ + b₁ ∈ L := AddSubmonoid.mem_closure_of_mem (Walk.join ht h₃ g₁)
          exact Or.inr (Set.mem_add.mpr ⟨a₁ + (a₂ + (a₃ + b₁) + b₂),
            Set.mem_add.mpr ⟨a₁, h₁, _, L.add_mem (L.add_mem h₂ hl) g₂, rfl⟩,
            b₃, g₃, by ac_rfl⟩)
  · have hs : U ⊆ insert k U := Set.subset_insert _ _
    have hl {a : M} (ha : a ∈ L) : Walk E (insert k U) k k a := by
      induction ha using AddSubmonoid.closure_induction with
      | mem _ hx => exact walk_mono hs hx
      | zero => exact Walk.nil k
      | add _ _ _ _ hx hy => exact Walk.join (Set.mem_insert k U) hx hy
    rintro (hx | ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩)
    · exact walk_mono hs hx
    · have hk := Set.mem_insert k U
      exact Walk.join hk (Walk.join hk (walk_mono hs ha) (hl hb)) (walk_mono hs hc)

private theorem semilinear_walks {Q M : Type*} [Finite Q] [AddCommMonoid M]
    (E : Q → Q → Set M) (hE : ∀ i j, (E i j).Finite) (i j : Q) :
    IsSemilinearSet (walkSet E Set.univ i j) := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  suffices h : ∀ (U : Finset Q) (i j : Q), IsSemilinearSet (walkSet E (U : Set Q) i j) by
    simpa using h Finset.univ i j
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro i j
    apply IsSemilinearSet.of_finite
    refine ((hE i j).union (Set.finite_singleton 0)).subset ?_
    intro x hx
    change Walk E (↑(∅ : Finset Q)) i j x at hx
    cases hx with
    | nil => exact Or.inr rfl
    | edge hx => exact Or.inl hx
    | join h => simp at h
  | insert k U _ ih =>
    intro i j
    rw [Finset.coe_insert, walk_insert]
    exact (ih i j).union (((ih i k).add (ih k k).closure).add (ih k j))

/-! ## Words and conjugacy in abelian coordinates -/

section GroupCoordinates

variable {G : Type} [Group G] (N : Subgroup G) [N.Normal]

private noncomputable def rep (q : (G ⧸ N)) : G := by
  classical
  exact if q = 1 then 1 else q.out

private theorem rep_one : rep N 1 = 1 := by
  classical
  simp [rep]

private theorem quotient_rep (q : (G ⧸ N)) : (QuotientGroup.mk' N) (rep N q) = q := by
  classical
  by_cases h : q = 1
  · subst q
    rw [rep_one, map_one]
  · simpa only [rep, if_neg h, QuotientGroup.mk'_apply] using QuotientGroup.out_eq' q

private noncomputable def coordinate (x : G) : (Additive N) :=
  Additive.ofMul ⟨x * (rep N ((QuotientGroup.mk' N) x))⁻¹, (QuotientGroup.eq_one_iff _).mp (by
    change (QuotientGroup.mk' N) (x * (rep N ((QuotientGroup.mk' N) x))⁻¹) = 1
    rw [map_mul, map_inv, quotient_rep, mul_inv_cancel])⟩

private noncomputable def element (q : (G ⧸ N)) (a : (Additive N)) : G := (a.toMul : G) * rep N q

private theorem element_coordinate (x : G) : element N ((QuotientGroup.mk' N) x) (coordinate N x) = x := by
  change x * (rep N ((QuotientGroup.mk' N) x))⁻¹ * rep N ((QuotientGroup.mk' N) x) = x
  group

private theorem quotient_element (q : (G ⧸ N)) (a : (Additive N)) : (QuotientGroup.mk' N) (element N q a) = q := by
  have ha : (QuotientGroup.mk' N) (a.toMul : G) = 1 := (QuotientGroup.eq_one_iff _).mpr a.toMul.2
  rw [element, map_mul, ha, quotient_rep, one_mul]

private theorem element_zero (q : (G ⧸ N)) : element N q 0 = rep N q := one_mul _

private theorem element_add (q : (G ⧸ N)) (a b : (Additive N)) :
    element N q (a + b) = (a.toMul : G) * element N q b := mul_assoc _ _ _

private theorem element_eq {p q : (G ⧸ N)} {a b : (Additive N)} :
    element N p a = element N q b ↔ p = q ∧ a = b := by
  constructor
  · intro h
    have hp : p = q := by simpa only [quotient_element] using congrArg ((QuotientGroup.mk' N) : G → (G ⧸ N)) h
    subst q
    exact ⟨rfl, Subtype.ext (mul_right_cancel h)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private noncomputable def act (p : (G ⧸ N)) : (Additive N) →+ (Additive N) where
  toFun a := Additive.ofMul ⟨rep N p * a.toMul * (rep N p)⁻¹,
    Subgroup.Normal.conj_mem inferInstance _ a.toMul.2 _⟩
  map_zero' := by
    apply Subtype.ext
    change rep N p * 1 * (rep N p)⁻¹ = 1
    group
  map_add' a b := by
    apply Subtype.ext
    change rep N p * ((a.toMul : G) * b.toMul) * (rep N p)⁻¹ =
      (rep N p * a.toMul * (rep N p)⁻¹) * (rep N p * b.toMul * (rep N p)⁻¹)
    group

private noncomputable def twist (p q : (G ⧸ N)) : (Additive N) := coordinate N (rep N p * rep N q)

private theorem element_mul (p q : (G ⧸ N)) (a b : (Additive N)) :
    element N p a * element N q b = element N (p * q) (a + act N p b + twist N p q) := by
  have hpq : (QuotientGroup.mk' N) (rep N p * rep N q) = p * q := by
    rw [map_mul, quotient_rep, quotient_rep]
  have h := element_coordinate N (rep N p * rep N q)
  rw [hpq] at h
  have hc : ((twist N p q).toMul : G) * rep N (p * q) = rep N p * rep N q := h
  have ha : ((act N p b).toMul : G) = rep N p * b.toMul * (rep N p)⁻¹ := rfl
  change (a.toMul : G) * rep N p * ((b.toMul : G) * rep N q) =
    ((a.toMul : G) * (act N p b).toMul * (twist N p q).toMul) * rep N (p * q)
  rw [ha, mul_assoc ((a.toMul : G) * _) _ _, hc]
  group

variable [IsMulCommutative N]

local instance : CommGroup N :=
  { (inferInstance : Group N) with mul_comm := IsMulCommutative.is_comm.comm }

private noncomputable def edges (S : Finset G) (i j : (G ⧸ N)) : Set (Additive N × ℕ) :=
  {a | ∃ s ∈ S, (QuotientGroup.mk' N) (rep N i * s) = j ∧ a = (coordinate N (rep N i * s), 1)}

omit [IsMulCommutative N] in
private theorem edges_finite (S : Finset G) (i j : (G ⧸ N)) : (edges N S i j).Finite := by
  refine (S.finite_toSet.image (fun s => (coordinate N (rep N i * s), 1))).subset ?_
  rintro _ ⟨s, hs, _, rfl⟩
  exact ⟨s, hs, rfl⟩

omit [IsMulCommutative N] in
private theorem word_of_walk {S : Finset G} {i j : (G ⧸ N)} {a : (Additive N × ℕ)}
    (h : Walk (edges N S) Set.univ i j a) :
    ∃ l : List G, (∀ s ∈ l, s ∈ S) ∧ l.length = a.2 ∧
      rep N i * l.prod = element N j a.1 := by
  induction h with
  | nil i => exact ⟨[], by simp, rfl, by simp [element_zero]⟩
  | @edge i j a ha =>
    obtain ⟨s, hs, hq, rfl⟩ := ha
    exact ⟨[s], by simpa, rfl, by
      rw [List.prod_singleton, ← hq, element_coordinate]⟩
  | @join i j k a b _ _ _ ha hb =>
    obtain ⟨l, hl, hla, hlp⟩ := ha
    obtain ⟨m, hm, hmb, hmp⟩ := hb
    refine ⟨l ++ m, ?_, by simp [hla, hmb], ?_⟩
    · intro s hs
      exact (List.mem_append.mp hs).elim (hl s) (hm s)
    · rw [List.prod_append, ← mul_assoc, hlp]
      change element N j a.1 * m.prod = element N k (a.1 + b.1)
      rw [element_add, element, mul_assoc, hmp]

private theorem walk_of_word {S : Finset G} (l : List G) (hl : ∀ s ∈ l, s ∈ S)
    {i j : (G ⧸ N)} {a : (Additive N)} (h : rep N i * l.prod = element N j a) :
    Walk (edges N S) Set.univ i j (a, l.length) := by
  induction l generalizing i j a with
  | nil =>
    have he : element N i 0 = element N j a := by
      simpa only [List.prod_nil, mul_one, element_zero] using h
    obtain ⟨rfl, rfl⟩ := element_eq N |>.mp he
    exact Walk.nil i
  | cons s l ih =>
    let t := (QuotientGroup.mk' N) (rep N i * s)
    let c := coordinate N (rep N i * s)
    have hc : element N t c = rep N i * s := element_coordinate _ _
    have he : c + (a - c) = a := by abel
    have ht : rep N t * l.prod = element N j (a - c) := by
      apply mul_left_cancel (a := (c.toMul : G))
      rw [← mul_assoc, ← show element N t c = (c.toMul : G) * rep N t from rfl, hc,
        mul_assoc, ← List.prod_cons, h, ← element_add, he]
    have h₁ : Walk (edges N S) Set.univ i t (c, 1) :=
      Walk.edge ⟨s, hl s List.mem_cons_self, rfl, rfl⟩
    have h₂ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) ht
    have hh := Walk.join (Set.mem_univ t) h₁ h₂
    simpa [he, Nat.add_comm] using hh

private noncomputable def reachable (S : Finset G) (q : (G ⧸ N)) : Set (Additive N × ℕ) :=
  walkSet (edges N S) Set.univ 1 q +
    (AddSubmonoid.closure ({(0, 1)} : Set (Additive N × ℕ)) : Set (Additive N × ℕ))

private theorem reachable_semilinear [Finite (G ⧸ N)] (S : Finset G) (q : (G ⧸ N)) :
    IsSemilinearSet (reachable N S q) :=
  (semilinear_walks _ (edges_finite N S) 1 q).add
    (IsSemilinearSet.closure_of_finite (Set.finite_singleton _))

private theorem reachable_iff (S : Finset G) (q : (G ⧸ N)) (a : (Additive N)) (n : ℕ) :
    (a, n) ∈ reachable N S q ↔
      ∃ l : List G, l.length ≤ n ∧ (∀ s ∈ l, s ∈ S) ∧ l.prod = element N q a := by
  constructor
  · rintro ⟨⟨b, m⟩, hw, u, hu, he⟩
    obtain ⟨j, rfl⟩ := AddSubmonoid.mem_closure_singleton.mp hu
    change (b, m) + j • (0, 1) = (a, n) at he
    have he' : b = a ∧ m + j = n := by simpa using he
    obtain ⟨l, hl, hlen, hlp⟩ := word_of_walk N hw
    exact ⟨l, by omega, hl, by simpa [rep_one, he'.1] using hlp⟩
  · rintro ⟨l, hl, hs, hp⟩
    refine Set.mem_add.mpr ⟨(a, l.length), walk_of_word N l hs (by simpa [rep_one] using hp),
      (n - l.length) • (0, 1), AddSubmonoid.mem_closure_singleton.mpr ⟨_, rfl⟩, ?_⟩
    simpa using Nat.add_sub_of_le hl

omit [IsMulCommutative N] in
/-- For each possible coset of a conjugator, conjugacy is an affine equation in the
coordinates in the abelian subgroup. -/
private theorem conjugacy_coordinates (p q : (G ⧸ N)) (a b : (Additive N)) :
    IsConj (element N p a) (element N q b) ↔
      ∃ z : (G ⧸ N), z * p = q * z ∧ ∃ c : (Additive N),
        c + act N z a + twist N z p = b + act N q c + twist N q z := by
  rw [isConj_iff]
  constructor
  · rintro ⟨g, hg⟩
    let z := (QuotientGroup.mk' N) g
    let c := coordinate N g
    have hc : element N z c = g := element_coordinate _ _
    have h : element N z c * element N p a = element N q b * element N z c := by
      rw [hc, ← hg]
      group
    rw [element_mul, element_mul, element_eq] at h
    exact ⟨z, h.1, c, h.2⟩
  · rintro ⟨z, hz, c, hc⟩
    let g := element N z c
    have h : g * element N p a = element N q b * g := by
      dsimp only [g]
      rw [element_mul, element_mul, element_eq]
      exact ⟨hz, hc⟩
    exact ⟨g, by rw [h, mul_inv_cancel_right]⟩

private theorem semilinear_conjugate [Finite (G ⧸ N)] [AddMonoid.FG (Additive N)]
    {X Y : Type} [AddCommMonoid X] [AddCommMonoid Y] [AddMonoid.FG X] [AddMonoid.FG Y]
    (p q : (G ⧸ N)) (a b : (Additive N)) (f : X →+ (Additive N)) (g : Y →+ (Additive N)) :
    IsSemilinearSet {xy : X × Y |
      IsConj (element N p (a + f xy.1)) (element N q (b + g xy.2))} := by
  let Z := {z : (G ⧸ N) // z * p = q * z}
  let pr := AddMonoidHom.fst (X × Y) (Additive N)
  let c := AddMonoidHom.snd (X × Y) (Additive N)
  let F (z : Z) := ((act N z).comp (f.comp ((AddMonoidHom.fst X Y).comp pr))) + c
  let H := g.comp ((AddMonoidHom.snd X Y).comp pr) + (act N q).comp c
  let E (z : Z) : Set ((X × Y) × (Additive N)) :=
    {v | (act N z a + twist N z p) + F z v = (b + twist N q z) + H v}
  have he : {xy : X × Y | IsConj (element N p (a + f xy.1)) (element N q (b + g xy.2))} =
      ⋃ z : Z, pr '' E z := by
    ext xy
    rw [Set.mem_ofPred_eq, conjugacy_coordinates]
    constructor
    · rintro ⟨z, hz, u, hu⟩
      refine Set.mem_iUnion.mpr ⟨⟨z, hz⟩, (xy, u), ?_, rfl⟩
      simpa [E, F, H, c, pr, map_add, add_assoc, add_comm, add_left_comm] using hu
    · intro hx
      obtain ⟨z, ⟨⟨_, u⟩, hu, rfl⟩⟩ := Set.mem_iUnion.mp hx
      refine ⟨z, z.2, u, ?_⟩
      simpa [E, F, H, c, pr, map_add, add_assoc, add_comm, add_left_comm] using hu
  rw [he]
  exact IsSemilinearSet.iUnion fun z =>
    (isSemilinearSet_setOfPred_eq (act N z a + twist N z p) (b + twist N q z)
      (F z) H).image pr

private theorem rationality [Finite (G ⧸ N)] [AddMonoid.FG (Additive N)] (S : Finset G) :
    RationalSeries (conjugacyGrowth S) := by
  classical
  choose L hL hcover using fun q : (G ⧸ N) => isSemilinearSet_iff.mp (reachable_semilinear N S q)
  let I := Σ q : (G ⧸ N), ↥(L q)
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  let q (i : Fin m) : (G ⧸ N) := (e.symm i).1
  let piece (i : Fin m) : Set (Additive N × ℕ) := (e.symm i).2.1
  have hp (i : Fin m) : IsLinearSet (piece i) := hL _ _ (e.symm i).2.2
  choose a k v hv using fun i => isLinearSet_iff_exists_fin_addMonoidHom.mp (hp i)
  let d (i : Fin m) : (Fin (k i) → ℕ) →+ ℕ := (AddMonoidHom.snd (Additive N) ℕ).comp (v i)
  let f (i : Fin m) (x : Fin (k i) → ℕ) : ConjClasses G :=
    ConjClasses.mk (element N (q i) ((a i).1 + (v i x).1))
  have hrel (i j : Fin m) :
      IsSemilinearSet {p : (Fin (k i) → ℕ) × (Fin (k j) → ℕ) |
        f i p.1 = f j p.2 ∧ (a i).2 + d i p.1 = (a j).2 + d j p.2} := by
    let X := Fin (k i) → ℕ
    let Y := Fin (k j) → ℕ
    let fst := AddMonoidHom.fst X Y
    let snd := AddMonoidHom.snd X Y
    have hc := semilinear_conjugate N (q i) (q j) (a i).1 (a j).1
      ((AddMonoidHom.fst (Additive N) ℕ).comp (v i)) ((AddMonoidHom.fst (Additive N) ℕ).comp (v j))
    have hg := isSemilinearSet_setOfPred_eq (a i).2 (a j).2 ((d i).comp fst) ((d j).comp snd)
    convert hc.inter hg using 1
    ext xy
    simp only [f, ConjClasses.mk_eq_mk_iff_isConj, Set.mem_ofPred_eq, Set.mem_inter_iff]
    rfl
  let C (n : ℕ) : Set (ConjClasses G) :=
    {c | ∃ l : List G, l.length ≤ n ∧ (∀ s ∈ l, s ∈ S) ∧ ConjClasses.mk l.prod = c}
  let D (n : ℕ) : Set (ConjClasses G) := {c | ∃ i x, f i x = c ∧ (a i).2 + d i x = n}
  have hC (n : ℕ) : C n = ↑((Finset.range (n + 1)).biUnion (classesOfWords S)) := by
    ext c
    simp only [C, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range,
      mem_classesOfWords]
    constructor
    · rintro ⟨l, hl, hs, hc⟩
      exact ⟨l.length, by omega, l, rfl, hs, hc⟩
    · rintro ⟨r, hr, l, rfl, hs, hc⟩
      exact ⟨l, by omega, hs, hc⟩
  have hD (n : ℕ) : D n = C n := by
    ext c
    constructor
    · rintro ⟨i, x, rfl, hn⟩
      have hm : a i + v i x ∈ piece i := by
        rw [hv]
        exact Set.mem_vadd_set.mpr ⟨v i x, ⟨x, rfl⟩, rfl⟩
      have hr : a i + v i x ∈ reachable N S (q i) := by
        rw [hcover]
        exact Set.mem_sUnion.mpr ⟨piece i, (e.symm i).2.2, hm⟩
      have he : (a i).2 + (v i x).2 = n := hn
      change ((a i).1 + (v i x).1, (a i).2 + (v i x).2) ∈ reachable N S (q i) at hr
      rw [he, reachable_iff] at hr
      obtain ⟨l, hl, hs, hprod⟩ := hr
      exact ⟨l, hl, hs, congrArg ConjClasses.mk hprod⟩
    · rintro ⟨l, hl, hs, rfl⟩
      let q₀ := (QuotientGroup.mk' N) l.prod
      let a₀ := coordinate N l.prod
      have he : element N q₀ a₀ = l.prod := element_coordinate _ _
      have hr : (a₀, n) ∈ reachable N S q₀ :=
        (reachable_iff N S q₀ a₀ n).mpr ⟨l, hl, hs, he.symm⟩
      rw [hcover] at hr
      obtain ⟨t, ht, hm⟩ := Set.mem_sUnion.mp hr
      let i := e ⟨q₀, t, ht⟩
      have hi : e.symm i = ⟨q₀, t, ht⟩ := e.symm_apply_apply _
      have hqi : q i = q₀ := congrArg Sigma.fst hi
      have hpi : piece i = t := congrArg (fun z : I => z.2.1) hi
      rw [← hpi, hv] at hm
      obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Set.mem_vadd_set.mp hm
      change a i + v i x = (a₀, n) at hx
      refine ⟨i, x, ?_, congrArg Prod.snd hx⟩
      change ConjClasses.mk (element N (q i) ((a i).1 + (v i x).1)) = ConjClasses.mk l.prod
      rw [hqi, show (a i).1 + (v i x).1 = a₀ from congrArg Prod.fst hx, he]
  have h := rational_charts k (fun i => (a i).2) d f hrel (fun n => by
    change (D n).Finite
    rw [hD, hC]
    exact Finset.finite_toSet _)
  have he : conjugacyGrowth S = PowerSeries.mk fun n => ((D n).ncard : ℚ) := by
    ext n
    rw [PowerSeries.coeff_mk, hD, coeff_conjugacyGrowth]
  rw [he]
  exact h

end GroupCoordinates

end OMA.ConjugacyGrowth

theorem OMA.solution : OMA.R_arxiv_2610_37334_R1.H1 := by
  intro G _ hva _ _ S _ hgen
  obtain ⟨H, hH, hc⟩ := hva
  let N := H.normalCore
  have : Group.FG G := Group.fg_def.mpr ⟨S, hgen⟩
  have : N.FiniteIndex := inferInstanceAs H.normalCore.FiniteIndex
  have : IsMulCommutative N := ⟨⟨fun a b => by
    apply Subtype.ext
    exact congrArg (fun x : H => (x : G))
      (hc ⟨a.1, H.normalCore_le a.2⟩ ⟨b.1, H.normalCore_le b.2⟩)⟩⟩
  exact OMA.ConjugacyGrowth.rationality N S
