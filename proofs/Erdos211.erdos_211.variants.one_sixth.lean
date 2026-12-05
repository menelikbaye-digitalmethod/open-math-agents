import FormalConjectures.ErdosProblems.«211»
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Disproof of `Erdos211.erdos_211.variants.one_sixth`

Projects primitive integer lattice points in a 3D Euclidean ball onto a generic affine chart of
`ℝP²`. A mod-6 sieve and lattice-box volume estimate yield `n ≥ (81/200) * vol(B_m)` points,
while each determined line corresponds to at least 4 reduced primitive basis pairs in `reduced m`
with `content (a ⨯₃ b) = 1`. Computing the 6D volume of the reduced region (`π²/3`) and applying
the same mod-6 sieve bounds the number of determined lines strictly below `(1 - 1/100)/6 * k * n`.
-/

namespace E211Short
noncomputable section
open scoped BigOperators Matrix InnerProductSpace Topology ENNReal Pointwise Classical
open Finset Filter MeasureTheory Metric Set

private abbrev Z3 := Fin 3 → ℤ
private abbrev R3 := Fin 3 → ℝ
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev PlaneLine := AffineSubspace ℝ E2
private abbrev V (d : ℕ) := Fin 3 → ZMod d
private abbrev pairV (d : ℕ) := V d × V d
private abbrev PairIndex := Fin 3 ⊕ Fin 3

private def ri {ι : Type*} (x : ι → ℤ) : ι → ℝ := fun i => x i
private def eVec (x : Z3) : E3 := WithLp.toLp 2 (ri x)
private def content (x : Z3) : ℕ := Nat.gcd (Nat.gcd (x 0).natAbs (x 1).natAbs) (x 2).natAbs
private def positive (x : Z3) : Prop := 0 < x 0 ∨ x 0 = 0 ∧ (0 < x 1 ∨ x 1 = 0 ∧ 0 < x 2)
private def residue {ι : Type*} (d : ℕ) (x : ι → ℤ) : ι → ZMod d := fun i => x i
private def inPlane (c : R3) (x : Z3) : Prop := c ⬝ᵥ ri x = 0

private lemma coord_le_norm {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) (i : ι) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private lemma int_coord_le_norm (x : Z3) (i : Fin 3) : ((x i).natAbs : ℝ) ≤ ‖eVec x‖ := by
  rw [show ((x i).natAbs : ℝ) = |(x i : ℝ)| by rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]]
  exact coord_le_norm (eVec x) i

private lemma content_dvd (d : ℕ) (x : Z3) : d ∣ content x ↔ ∀ i, (d : ℤ) ∣ x i := by
  simp [content, Nat.dvd_gcd_iff, Int.natCast_dvd, Fin.forall_fin_succ, and_assoc]

private lemma content_pos {x : Z3} (h : x ≠ 0) : 0 < content x := by
  by_contra! hn
  have hd := (content_dvd 0 x).mp (by simp [show content x = 0 by omega])
  exact h (funext fun i => by simpa using hd i)

private lemma content_int_smul (d : ℤ) (x : Z3) : content (d • x) = d.natAbs * content x := by
  simp [content, Pi.smul_apply, smul_eq_mul, Int.natAbs_mul, Nat.gcd_mul_left]

private lemma content_neg (x : Z3) : content (-x) = content x := by simp [content]

private lemma ri_inj : Function.Injective (ri (ι := Fin 3)) := fun _ _ h =>
  funext fun i => Int.cast_injective (α := ℝ) (congrFun h i)

private lemma eVec_inj : Function.Injective eVec := fun _ _ h => ri_inj (WithLp.toLp_injective 2 h)

@[simp] private lemma ri_zero : ri (0 : Z3) = 0 := by ext; simp [ri]
@[simp] private lemma ri_smul (d : ℤ) (x : Z3) : ri (d • x) = (d : ℝ) • ri x := by ext; simp [ri]
@[simp] private lemma ri_sub (x y : Z3) : ri (x - y) = ri x - ri y := by ext; simp [ri]
@[simp] private lemma ri_cross (x y : Z3) : ri (x ⨯₃ y) = ri x ⨯₃ ri y := by
  ext i; fin_cases i <;> simp [cross_apply, ri]
@[simp] private lemma eVec_zero : eVec 0 = 0 := by simp [eVec]
@[simp] private lemma eVec_neg (x : Z3) : eVec (-x) = -eVec x := by ext; simp [eVec, ri]
@[simp] private lemma eVec_smul (d : ℤ) (x : Z3) : eVec (d • x) = (d : ℝ) • eVec x := by rw [eVec, ri_smul]; rfl
@[simp] private lemma eVec_add (x y : Z3) : eVec (x + y) = eVec x + eVec y := by ext; simp [eVec, ri]
@[simp] private lemma eVec_sub (x y : Z3) : eVec (x - y) = eVec x - eVec y := by ext; simp [eVec, ri]

private lemma primitive_prop {x y : Z3} (hx : content x = 1) (hy : content y = 1) {t : ℝ}
    (h : ri y = t • ri x) : y = x ∨ y = -x := by
  let a := Int.gcdA (x 0) (x 1); let b := Int.gcdB (x 0) (x 1); let g := Int.gcd (x 0) (x 1)
  let c := Int.gcdA (g : ℤ) (x 2); let e := Int.gcdB (g : ℤ) (x 2)
  have h1 : (1 : ℤ) = (x 0 * a + x 1 * b) * c + x 2 * e := by
    have hg : (g : ℤ) = x 0 * a + x 1 * b := Int.gcd_eq_gcd_ab ..
    have hh : ((Int.gcd (g : ℤ) (x 2) : ℕ) : ℤ) = (g : ℤ) * c + x 2 * e := Int.gcd_eq_gcd_ab ..
    have he : Int.gcd (g : ℤ) (x 2) = 1 := by simpa [g, Int.gcd, content] using hx
    rw [← hg]; simpa [he] using hh
  have hr : (1 : ℝ) = ((x 0 : ℝ) * a + (x 1 : ℝ) * b) * c + (x 2 : ℝ) * e := by exact_mod_cast h1
  let d : ℤ := (y 0 * a + y 1 * b) * c + y 2 * e
  have hd : (d : ℝ) = t := by
    have hh (i : Fin 3) : (y i : ℝ) = t * (x i : ℝ) := congrFun h i
    dsimp [d]; push_cast; rw [hh, hh, hh]; linear_combination -t * hr
  have he : y = d • x := funext fun i => by
    exact_mod_cast (show (y i : ℝ) = (d : ℝ) * (x i : ℝ) by simpa [← hd, ri] using congrFun h i)
  have ha : d.natAbs = 1 := by rw [he, content_int_smul, hx, mul_one] at hy; exact hy
  rcases (show d = 1 ∨ d = -1 by omega) with h1 | h1 <;> simp [he, h1]

private lemma positive_or_neg {x : Z3} (hx : x ≠ 0) : positive x ∨ positive (-x) := by
  have : ¬ (x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0) := fun ⟨h0, h1, h2⟩ => hx (funext fun i => by fin_cases i <;> assumption)
  simp [positive]; omega

private lemma not_positive_neg {x : Z3} (h : positive x) : ¬ positive (-x) := by simp [positive] at h ⊢; omega

private def ballInts (r : ℝ) : Finset Z3 :=
  (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(⌈r⌉₊ : ℤ)) (⌈r⌉₊ : ℤ)).filter fun x => ‖eVec x‖ ≤ r

private lemma mem_ballInts {r : ℝ} {x : Z3} : x ∈ ballInts r ↔ ‖eVec x‖ ≤ r := by
  simp only [ballInts, mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  refine and_iff_right_of_imp fun h i => ?_
  have : (x i).natAbs ≤ ⌈r⌉₊ := by exact_mod_cast (int_coord_le_norm x i).trans (h.trans (Nat.le_ceil r))
  omega

private def prim (m : ℕ) : Finset Z3 := (ballInts m).filter fun x => content x = 1
private def points (m : ℕ) : Finset Z3 := (prim m).filter positive

private lemma mem_points {m : ℕ} {x : Z3} : x ∈ points m ↔ ‖eVec x‖ ≤ m ∧ content x = 1 ∧ positive x := by
  simp [points, prim, mem_ballInts, and_assoc]

private lemma twice_points (m : ℕ) : 2 * (points m).card = (prim m).card := by
  have hsum := card_filter_add_card_filter_not (s := prim m) (p := positive)
  have he : (prim m).filter (fun x => ¬ positive x) = (points m).image Neg.neg := by
    ext x; simp only [points, mem_filter, Finset.mem_image, prim, mem_ballInts]
    constructor
    · rintro ⟨⟨hh, hc⟩, hp⟩
      have hn : x ≠ 0 := by rintro rfl; simp [content] at hc
      exact ⟨-x, ⟨⟨by simpa, by simpa [content_neg]⟩, (positive_or_neg hn).resolve_left hp⟩, neg_neg x⟩
    · rintro ⟨y, ⟨⟨hh, hc⟩, hp⟩, rfl⟩
      exact ⟨⟨by simpa, by simpa [content_neg]⟩, not_positive_neg hp⟩
  rw [he, Finset.card_image_of_injective _ neg_injective] at hsum; change (points m).card + (points m).card = _ at hsum; omega

private lemma cross_ne_of_points {m : ℕ} {x y : Z3} (hx : x ∈ points m) (hy : y ∈ points m) (hne : x ≠ y) :
    ri x ⨯₃ ri y ≠ 0 := by
  have hcx := (mem_points.mp hx).2.1
  have hx0 : ri x ≠ 0 := fun h => by have := ri_inj (h.trans ri_zero.symm); simp [this, content] at hcx
  rw [crossProduct_ne_zero_iff_linearIndependent, LinearIndependent.pair_iff' hx0]
  intro t ht
  rcases primitive_prop hcx (mem_points.mp hy).2.1 ht.symm with h | h
  · exact hne h.symm
  · exact not_positive_neg (mem_points.mp hx).2.2 (h ▸ (mem_points.mp hy).2.2)

-- 2. Mod-6 residue classes for points and reduced pairs

private lemma residue_cross (d : ℕ) (x y : Z3) : residue d (x ⨯₃ y) = residue d x ⨯₃ residue d y := by
  ext i; fin_cases i <;> simp [residue, cross_apply]

private lemma residue_eq_zero_iff (d : ℕ) (x : Z3) : residue d x = 0 ↔ d ∣ content x := by
  rw [content_dvd, funext_iff]; exact forall_congr' fun i => ZMod.intCast_zmod_eq_zero_iff_dvd (x i) d

private def crt6 : V 6 ≃ V 2 × V 3 :=
  (Equiv.piCongrRight fun _ : Fin 3 => (ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)).toEquiv).trans
    (Equiv.arrowProdEquivProdArrow (Fin 3) (fun _ => ZMod 2) (fun _ => ZMod 3))

private lemma crt6_residue (x : Z3) : crt6 (residue 6 x) = (residue 2 x, residue 3 x) := by
  apply Prod.ext <;> ext i
  · exact congrArg Prod.fst (map_intCast (ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)) (x i))
  · exact congrArg Prod.snd (map_intCast (ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)) (x i))

private def ok6 (x : V 6) : Prop := (crt6 x).1 ≠ 0 ∧ (crt6 x).2 ≠ 0
private def ok6Pair (p : pairV 6) : Prop :=
  (crt6 p.1).1 ⨯₃ (crt6 p.2).1 ≠ 0 ∧ (crt6 p.1).2 ⨯₃ (crt6 p.2).2 ≠ 0

private lemma ok6_res (x : Z3) : ok6 (residue 6 x) ↔ ¬ 2 ∣ content x ∧ ¬ 3 ∣ content x := by
  simp [ok6, crt6_residue, residue_eq_zero_iff]

private lemma ok6Pair_res {x y : Z3} (h : content (x ⨯₃ y) = 1) : ok6Pair (residue 6 x, residue 6 y) := by
  norm_num [ok6Pair, crt6_residue, ← residue_cross, residue_eq_zero_iff, h]

private lemma card_local_pairs (d : ℕ) [Fact d.Prime] [NeZero d] :
    Nat.card {p : pairV d // p.1 ⨯₃ p.2 ≠ 0} = (d ^ 3 - 1) * (d ^ 3 - d) := by
  let s := (univ : Finset (pairV d)).filter fun p => p.1 ⨯₃ p.2 ≠ 0
  let t := (univ : Finset (V d)).erase 0
  have ht : t.card = d ^ 3 - 1 := by simp [t, ZMod.card]
  have hmaps : ∀ p ∈ s, p.1 ∈ t := fun p hp => by
    simp only [t, mem_erase, Finset.mem_univ, and_true]; intro hz; have := (mem_filter.mp hp).2; simp [hz] at this
  have hcard (x : V d) (hx : x ∈ t) : (s.filter fun p => p.1 = x).card = d ^ 3 - d := by
    have hx0 : x ≠ 0 := (mem_erase.mp hx).1
    let r : Finset (V d) := univ.image (fun c : ZMod d => c • x)
    have hr : r.card = d := by rw [Finset.card_image_of_injective _ (smul_left_injective (ZMod d) hx0)]; exact ZMod.card d
    have he : s.filter (fun p => p.1 = x) = ((Finset.univ : Finset (V d)) \ r).image (fun y => (x, y)) := by
      ext ⟨u, v⟩; simp only [s, mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_sdiff, r, Prod.mk.injEq]
      by_cases hu : u = x
      · subst u; simp only [true_and, and_true, crossProduct_ne_zero_iff_linearIndependent, LinearIndependent.pair_iff' hx0]; simp
      · simp [hu, Ne.symm hu]
    rw [he, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), card_sdiff_of_subset (subset_univ _), hr]
    simp [ZMod.card]
  have h := card_eq_sum_card_fiberwise hmaps
  rw [sum_congr rfl hcard, sum_const, smul_eq_mul, ht] at h
  simpa [s, Nat.card_eq_fintype_card, Fintype.card_subtype] using h

private lemma card_ok6 : Nat.card {x : V 6 // ok6 x} = 182 := by
  have hpt (d : ℕ) [NeZero d] : Nat.card {x : V d // x ≠ 0} = d ^ 3 - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun x : V d => x = 0),
      show Fintype.card {x : V d // x = 0} = 1 from Fintype.card_unique]; simp [ZMod.card]
  let e : {x : V 6 // ok6 x} ≃ {x : V 2 // x ≠ 0} × {x : V 3 // x ≠ 0} :=
    (crt6.subtypeEquiv (q := fun p : V 2 × V 3 => p.1 ≠ 0 ∧ p.2 ≠ 0) fun _ => Iff.rfl).trans
      ⟨fun p => (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩), fun p => ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_prod, hpt, hpt]; norm_num

private lemma card_ok6Pair : Nat.card {p : pairV 6 // ok6Pair p} = 26208 := by
  let e0 : pairV 6 ≃ pairV 2 × pairV 3 := (crt6.prodCongr crt6).trans (Equiv.prodProdProdComm _ _ _ _)
  let e : {p : pairV 6 // ok6Pair p} ≃ {p : pairV 2 // p.1 ⨯₃ p.2 ≠ 0} × {p : pairV 3 // p.1 ⨯₃ p.2 ≠ 0} :=
    (e0.subtypeEquiv (q := fun p : pairV 2 × pairV 3 => p.1.1 ⨯₃ p.1.2 ≠ 0 ∧ p.2.1 ⨯₃ p.2.2 ≠ 0) fun _ => Iff.rfl).trans
      ⟨fun p => (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩), fun p => ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩; have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [Nat.card_congr e, Nat.card_prod, card_local_pairs, card_local_pairs]; norm_num

-- 3. Lattice reduction in a plane and projective chart

private lemma divideVec {d : ℕ} {x : Z3} (h : residue d x = 0) : ∃ q : Z3, (d : ℤ) • q = x :=
  ⟨fun i => x i / (d : ℤ), funext fun i => by
    simpa [Pi.smul_apply, mul_comm] using Int.ediv_mul_cancel ((content_dvd d x).mp ((residue_eq_zero_iff d x).mp h) i)⟩

private def reduced (m : ℕ) : Finset (Z3 × Z3) :=
  ((ballInts m) ×ˢ (ballInts m)).filter fun p =>
    ‖eVec p.1‖ ≤ ‖eVec p.2‖ ∧ |⟪eVec p.1, eVec p.2⟫_ℝ| ≤ ‖eVec p.1‖ ^ 2 / 2 ∧ content (p.1 ⨯₃ p.2) = 1

private lemma mem_reduced {m : ℕ} {a b : Z3} : (a, b) ∈ reduced m ↔
    ‖eVec b‖ ≤ m ∧ ‖eVec a‖ ≤ ‖eVec b‖ ∧ |⟪eVec a, eVec b⟫_ℝ| ≤ ‖eVec a‖ ^ 2 / 2 ∧ content (a ⨯₃ b) = 1 := by
  simp only [reduced, mem_filter, mem_product, mem_ballInts]
  exact ⟨by tauto, fun ⟨hb, hab, hh, hc⟩ => ⟨⟨hab.trans hb, hb⟩, hab, hh, hc⟩⟩

private lemma exists_reduced {m : ℕ} {c : R3} {x y : Z3}
    (hx : x ∈ ballInts m) (hy : y ∈ ballInts m) (hx' : inPlane c x) (hy' : inPlane c y) (hxy : ri x ⨯₃ ri y ≠ 0) :
    ∃ a b : Z3, a ∈ ballInts m ∧ b ∈ ballInts m ∧ inPlane c a ∧ inPlane c b ∧
      ‖eVec a‖ ≤ ‖eVec b‖ ∧ |⟪eVec a, eVec b⟫_ℝ| ≤ ‖eVec a‖ ^ 2 / 2 ∧ content (a ⨯₃ b) = 1 := by
  have ip_sub {u v} (hu : inPlane c u) (hv : inPlane c v) : inPlane c (u - v) := by
    unfold inPlane at *; rw [ri_sub, dotProduct_sub, hu, hv, sub_zero]
  have ip_smul {u} (d : ℤ) (hu : inPlane c u) : inPlane c (d • u) := by
    unfold inPlane at *; rw [ri_smul, dotProduct_smul, hu, smul_zero]
  have ip_of_smul {u} {d : ℤ} (hd : d ≠ 0) (hu : inPlane c (d • u)) : inPlane c u := by
    unfold inPlane at *; rw [ri_smul, dotProduct_smul, smul_eq_mul, mul_eq_zero] at hu
    exact hu.resolve_left (by exact_mod_cast hd)
  have csub (u v : Z3) (j : ℤ) : ri u ⨯₃ ri (v - j • u) = ri u ⨯₃ ri v := by
    rw [ri_sub, ri_smul, map_sub, map_smul, cross_self, smul_zero, sub_zero]
  let T := (ballInts m).filter fun z => inPlane c z ∧ z ≠ 0
  have hx0 : x ≠ 0 := by rintro rfl; simp at hxy
  obtain ⟨a, ha, hamin⟩ := T.exists_min_image (fun z => ‖eVec z‖) ⟨x, mem_filter.mpr ⟨hx, hx', hx0⟩⟩
  obtain ⟨haB, hap, ha0⟩ := mem_filter.mp ha
  have haR : ri a ≠ 0 := fun h => ha0 (ri_inj (h.trans ri_zero.symm))
  have haN : 0 < ‖eVec a‖ := norm_pos_iff.mpr fun h => ha0 (eVec_inj (h.trans eVec_zero.symm))
  let U := (ballInts m).filter fun z => inPlane c z ∧ ri a ⨯₃ ri z ≠ 0
  have hU : U.Nonempty := by
    by_cases h : ri a ⨯₃ ri x = 0
    · refine ⟨y, mem_filter.mpr ⟨hy, hy', fun hy0 => ?_⟩⟩
      have dep (z : Z3) (hz : ri a ⨯₃ ri z = 0) : ∃ t : ℝ, t • ri a = ri z := by
        by_contra! hd; exact (crossProduct_ne_zero_iff_linearIndependent.mpr ((LinearIndependent.pair_iff' haR).mpr hd)) hz
      obtain ⟨s, hs⟩ := dep x h; obtain ⟨t, ht⟩ := dep y hy0
      exact hxy (by rw [← hs, ← ht, map_smul, map_smul, LinearMap.smul_apply, cross_self, smul_zero, smul_zero])
    · exact ⟨x, mem_filter.mpr ⟨hx, hx', h⟩⟩
  obtain ⟨b, hb, hbmin⟩ := U.exists_min_image (fun z => ‖eVec z‖) hU
  obtain ⟨hbB, hbp, hab⟩ := mem_filter.mp hb
  have hb0 : b ≠ 0 := by rintro rfl; simp at hab
  have hnorm := hamin b (mem_filter.mpr ⟨hbB, hbp, hb0⟩)
  have hn (z : Z3) (hz : inPlane c z) (hz' : ri a ⨯₃ ri z ≠ 0) : ‖eVec b‖ ≤ ‖eVec z‖ := by
    by_cases hzr : ‖eVec z‖ ≤ (m : ℝ)
    · exact hbmin z (mem_filter.mpr ⟨mem_ballInts.mpr hzr, hz, hz'⟩)
    · exact (mem_ballInts.mp hbB).trans (le_of_not_ge hzr)
  have hdprod : |⟪eVec a, eVec b⟫_ℝ| ≤ ‖eVec a‖ ^ 2 / 2 := by
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) (hn (b - (1 : ℤ) • a) (ip_sub hbp (ip_smul _ hap)) (by rwa [csub])) 2
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) (hn (b - (-1 : ℤ) • a) (ip_sub hbp (ip_smul _ hap)) (by rwa [csub])) 2
    simp only [eVec_sub, one_smul, norm_sub_sq_real, real_inner_comm] at h₁
    simp only [neg_smul, one_smul, sub_neg_eq_add, eVec_add, norm_add_sq_real, real_inner_comm] at h₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨a, b, haB, hbB, hap, hbp, hnorm, hdprod, ?_⟩
  by_contra hc
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hc
  have : Fact p.Prime := ⟨hp⟩; have : NeZero p := ⟨hp.ne_zero⟩
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) ≤ p := by positivity
  have hpZ : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hra : residue p a ≠ 0 := fun hzero => by
    obtain ⟨q, hq⟩ := divideVec hzero
    have hq0 : q ≠ 0 := by rintro rfl; simp at hq; exact ha0 hq.symm
    have hqn : ‖eVec q‖ < ‖eVec a‖ := by
      have h := congrArg (fun z => ‖eVec z‖) hq
      simp only [eVec_smul, norm_smul, Int.cast_natCast, Real.norm_eq_abs, abs_of_nonneg hp0] at h
      have hqN : 0 < ‖eVec q‖ := norm_pos_iff.mpr fun he => hq0 (eVec_inj (he.trans eVec_zero.symm))
      rw [← h]; nlinarith only [mul_pos (sub_pos.mpr hp') hqN]
    exact hqn.not_ge (hamin q (mem_filter.mpr ⟨mem_ballInts.mpr (hqn.le.trans (mem_ballInts.mp haB)), ip_of_smul hpZ (hq ▸ hap), hq0⟩))
  obtain ⟨t, ht⟩ : ∃ t : ZMod p, t • residue p a = residue p b := by
    by_contra! h
    exact (crossProduct_ne_zero_iff_linearIndependent.mpr ((LinearIndependent.pair_iff' hra).mpr h))
      (by rw [← residue_cross, residue_eq_zero_iff]; exact hpd)
  let j := t.val
  have hj : (j : ℝ) + 1 ≤ p := by exact_mod_cast t.val_lt
  obtain ⟨q, hq⟩ := divideVec (d := p) (x := b - (j : ℤ) • a) (funext fun i => by
    have hi : (t : ZMod p) * (a i : ZMod p) = (b i : ZMod p) := congrFun ht i
    change ((b i - (j : ℤ) * a i : ℤ) : ZMod p) = 0
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, show (j : ZMod p) = t from ZMod.natCast_zmod_val t, hi, sub_self])
  have hqn := hn q (ip_of_smul hpZ (hq ▸ ip_sub hbp (ip_smul _ hap))) fun hn0 =>
    hab (by rw [← csub a b (j : ℤ), ← hq, ri_smul, map_smul, hn0, smul_zero])
  have hlen : (p : ℝ) * ‖eVec q‖ = ‖eVec b - (j : ℝ) • eVec a‖ := by
    simpa only [eVec_smul, norm_smul, Int.cast_natCast, Real.norm_eq_abs, abs_of_nonneg hp0, eVec_sub] using
      congrArg (fun z => ‖eVec z‖) hq
  have hsq : ‖eVec b - (j : ℝ) • eVec a‖ ^ 2 ≤ (1 + (j : ℝ) ^ 2 + j) * ‖eVec b‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg j), mul_pow]
    have hh := mul_le_mul_of_nonneg_left (abs_le.mp hdprod).1 (Nat.cast_nonneg (α := ℝ) j)
    have hh' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (by positivity : (0 : ℝ) ≤ (j : ℝ) ^ 2 + j)
    nlinarith only [hh, hh']
  have hcoef : 1 + (j : ℝ) ^ 2 + j < (p : ℝ) ^ 2 := by
    nlinarith only [mul_nonneg (show 0 ≤ (j : ℝ) by positivity) (show 0 ≤ (p : ℝ) - 1 - j by linarith),
      mul_nonneg (show 0 ≤ (p : ℝ) by positivity) (show 0 ≤ (p : ℝ) - 1 - j by linarith), hp']
  have hm := pow_le_pow_left₀ (by positivity : 0 ≤ (p : ℝ) * ‖eVec b‖) (mul_le_mul_of_nonneg_left hqn hp0) 2
  rw [hlen, mul_pow] at hm
  exact (not_lt_of_ge (hm.trans hsq)) (mul_lt_mul_of_pos_right hcoef (pow_pos (haN.trans_le hnorm) 2))

private def denom (t : ℝ) (x : Z3) : ℝ := (x 0 : ℝ) + t * (x 1 : ℝ) + t ^ 2 * (x 2 : ℝ)
private def project (t : ℝ) (x : Z3) : E2 := WithLp.toLp 2 ![(x 1 : ℝ) / denom t x, (x 2 : ℝ) / denom t x]
private def liftPt (t : ℝ) (p : E2) : R3 := ![1 - t * p 0 - t ^ 2 * p 1, p 0, p 1]

private lemma exists_chart (m : ℕ) : ∃ t : ℝ, ∀ x ∈ ballInts m, x ≠ 0 → denom t x ≠ 0 := by
  let P := (ballInts m).erase (0 : Z3)
  let f (x : Z3) : Polynomial ℝ := Polynomial.C (x 0 : ℝ) + Polynomial.C (x 1 : ℝ) * Polynomial.X + Polynomial.C (x 2 : ℝ) * Polynomial.X ^ 2
  have hf (x : Z3) (hx : x ∈ P) : f x ≠ 0 := fun h => (mem_erase.mp hx).1 <| by
    have hc (k : ℕ) := congrArg (fun p : Polynomial ℝ => p.coeff k) h
    have h0 := hc 0; have h1 := hc 1; have h2 := hc 2
    simp only [f, Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C, Polynomial.coeff_zero] at h0 h1 h2
    norm_num at h0 h1 h2
    ext i; fin_cases i <;> exact_mod_cast ‹_›
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (P.biUnion fun x => (f x).roots.toFinset)
  refine ⟨t, fun x hx hx0 h => ht (mem_biUnion.mpr ⟨x, mem_erase.mpr ⟨hx0, hx⟩, ?_⟩)⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (hf x (mem_erase.mpr ⟨hx0, hx⟩))]
  simpa [f, Polynomial.IsRoot, denom, mul_comm] using h

private lemma lift_project {t : ℝ} {x : Z3} (h : denom t x ≠ 0) : liftPt t (project t x) = (denom t x)⁻¹ • ri x := by
  ext i; fin_cases i
  · change 1 - t * ((x 1 : ℝ) / denom t x) - t ^ 2 * ((x 2 : ℝ) / denom t x) = (denom t x)⁻¹ * (x 0 : ℝ)
    field_simp; unfold denom; ring
  · change (x 1 : ℝ) / denom t x = (denom t x)⁻¹ * (x 1 : ℝ); ring
  · change (x 2 : ℝ) / denom t x = (denom t x)⁻¹ * (x 2 : ℝ); ring

private lemma project_injOn {T : Finset Z3} {t : ℝ} (ht : ∀ x ∈ T, denom t x ≠ 0)
    (hprim : ∀ x ∈ T, content x = 1 ∧ positive x) : Set.InjOn (project t) T := by
  intro x hx y hy he
  have h := congrArg (liftPt t) he
  rw [lift_project (ht x hx), lift_project (ht y hy)] at h
  have hprop : ri y = (denom t y * (denom t x)⁻¹) • ri x := by
    rw [← smul_smul, h, smul_smul, mul_inv_cancel₀ (ht y hy), one_smul]
  rcases primitive_prop (hprim x hx).1 (hprim y hy).1 hprop with h | h
  · exact h.symm
  · exact (not_positive_neg (hprim x hx).2 (h ▸ (hprim y hy).2)).elim

private lemma mem_of_inPlane {t : ℝ} {c : R3} {a b x : Z3}
    (hc : c ≠ 0) (ha : denom t a ≠ 0) (hb : denom t b ≠ 0) (hx : denom t x ≠ 0)
    (hn : project t a ≠ project t b) (hap : inPlane c a) (hbp : inPlane c b) (hxp : inPlane c x) :
    project t x ∈ line[ℝ, project t a, project t b] := by
  let p := project t a; let q := project t b; let v := project t x
  let A := c 1 - t * c 0; let B := c 2 - t ^ 2 * c 0
  have he (y : Z3) (hy : denom t y ≠ 0) (h : inPlane c y) : c 0 + A * project t y 0 + B * project t y 1 = 0 := by
    have h0 : c ⬝ᵥ liftPt t (project t y) = 0 := by rw [lift_project hy, dotProduct_smul, h, smul_zero]
    rw [Matrix.vec3_dotProduct] at h0; dsimp [liftPt, A, B] at h0 ⊢; linarith
  have hp := he a ha hap; have hq := he b hb hbp; have hv := he x hx hxp
  have hAB : A ≠ 0 ∨ B ≠ 0 := by
    by_contra! h; apply hc; ext i
    have h0 : c 0 = 0 := by simpa [h.1, h.2] using hp
    have h1 : c 1 = 0 := by simpa [A, h0] using h.1
    have h2 : c 2 = 0 := by simpa [B, h0] using h.2
    fin_cases i <;> assumption
  have hdet : (q 0 - p 0) * (v 1 - p 1) = (q 1 - p 1) * (v 0 - p 0) := by
    rcases hAB with hA | hB
    · exact mul_left_cancel₀ hA (by linear_combination (v 1 - p 1) * (hq - hp) - (q 1 - p 1) * (hv - hp))
    · exact mul_left_cancel₀ hB (by linear_combination (q 0 - p 0) * (hv - hp) - (v 0 - p 0) * (hq - hp))
  have hne : q 0 - p 0 ≠ 0 ∨ q 1 - p 1 ≠ 0 := by
    by_contra! h; exact hn <| by
      ext i; fin_cases i
      · exact (sub_eq_zero.mp h.1).symm
      · exact (sub_eq_zero.mp h.2).symm
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  rcases hne with hd | hd
  · refine ⟨(v 0 - p 0) / (q 0 - p 0), ?_⟩
    rw [AffineMap.lineMap_apply_module']; ext i; fin_cases i
    · change (v 0 - p 0) / (q 0 - p 0) * (q 0 - p 0) + p 0 = v 0; rw [div_mul_cancel₀ _ hd]; ring
    · change (v 0 - p 0) / (q 0 - p 0) * (q 1 - p 1) + p 1 = v 1; field_simp [hd]; linear_combination -hdet
  · refine ⟨(v 1 - p 1) / (q 1 - p 1), ?_⟩
    rw [AffineMap.lineMap_apply_module']; ext i; fin_cases i
    · change (v 1 - p 1) / (q 1 - p 1) * (q 0 - p 0) + p 0 = v 0; field_simp [hd]; linear_combination hdet
    · change (v 1 - p 1) / (q 1 - p 1) * (q 1 - p 1) + p 1 = v 1; rw [div_mul_cancel₀ _ hd]; ring

private lemma line_cap {m : ℕ} {t : ℝ} (hchart : ∀ x ∈ ballInts m, x ≠ 0 → denom t x ≠ 0)
    (L : PlaneLine) (hL : EuclideanGeometry.IsLine L) :
    (((points m).image (project t)).filter fun p => p ∈ L).card ≤ (2 * m + 1) ^ 2 := by
  let T := (points m).filter fun x => project t x ∈ L
  have hmap (x : Z3) (hx : x ∈ points m) : denom t x ≠ 0 :=
    hchart x (mem_ballInts.mpr (mem_points.mp hx).1) (by rintro rfl; simpa [content] using (mem_points.mp hx).2.1)
  have hpi := project_injOn hmap fun _ hx => (mem_points.mp hx).2
  have hsur : Set.SurjOn (project t) T (((points m).image (project t)).filter fun p => p ∈ L) := fun p hp => by
    obtain ⟨⟨x, hx, rfl⟩, hp⟩ := (mem_filter.mp hp).imp_left mem_image.mp
    exact ⟨x, mem_filter.mpr ⟨hx, hp⟩, rfl⟩
  apply (card_le_card_of_surjOn _ hsur).trans
  by_cases hcard : T.card ≤ 1
  · exact hcard.trans (one_le_pow₀ (by omega))
  obtain ⟨x, y, hx, hy, hxy⟩ := one_lt_card_iff.mp (lt_of_not_ge hcard)
  have hx' := (mem_filter.mp hx).1; have hy' := (mem_filter.mp hy).1
  have hd : L = line[ℝ, project t x, project t y] := by
    have hdir : (line[ℝ, project t x, project t y]).direction = Submodule.span ℝ {project t y - project t x} := by
      rw [direction_affineSpan, vectorSpan_pair_rev]; rfl
    have he := eq_span_singleton_of_mem_of_finrank_eq_one hL (L.vsub_mem_direction (mem_filter.mp hy).2 (mem_filter.mp hx).2)
      (sub_ne_zero.mpr fun h => hxy (hpi hx' hy' h.symm))
    exact (AffineSubspace.eq_of_direction_eq_of_nonempty_of_le (hdir.trans he.symm)
      ⟨project t x, left_mem_affineSpan_pair _ _ _⟩ (affineSpan_pair_le_of_mem_of_mem (mem_filter.mp hx).2 (mem_filter.mp hy).2)).symm
  let c := ri x ⨯₃ ri y
  have hc : c ≠ 0 := cross_ne_of_points hx' hy' hxy
  have hT (z : Z3) (hz : z ∈ T) : z ∈ ballInts m ∧ inPlane c z := by
    have hz' := (mem_filter.mp hz).1
    refine ⟨mem_ballInts.mpr (mem_points.mp hz').1, ?_⟩
    rcases mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hd ▸ (mem_filter.mp hz).2) with ⟨r, hr⟩
    have hl := congrArg (liftPt t) hr
    have hlm : liftPt t (AffineMap.lineMap (project t x) (project t y) r) =
        (1 - r) • liftPt t (project t x) + r • liftPt t (project t y) := by
      rw [AffineMap.lineMap_apply_module]; ext i
      fin_cases i <;> simp [liftPt, PiLp.add_apply, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul] <;> ring
    rw [hlm, lift_project (hmap x hx'), lift_project (hmap y hy'), lift_project (hmap z hz')] at hl
    have hh := congrArg (fun w : R3 => c ⬝ᵥ w) hl
    simp only [dotProduct_add, dotProduct_smul, show c ⬝ᵥ ri x = 0 by simp [c, dotProduct_comm],
      show c ⬝ᵥ ri y = 0 by simp [c, dotProduct_comm], smul_eq_mul, mul_zero, add_zero] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (inv_ne_zero (hmap z hz'))
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, c i ≠ 0 := by by_contra! h; exact hc (funext h)
  let target := Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(m : ℤ)) (m : ℤ)
  have htarget : target.card = (2 * m + 1) ^ 2 := by
    rw [Fintype.card_piFinset]
    simp [show (Finset.Icc (-(m : ℤ)) (m : ℤ)).card = 2 * m + 1 by
      rw [Int.card_Icc, show (m : ℤ) + 1 - -(m : ℤ) = ((2 * m + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]]
  rw [← htarget]
  refine card_le_card_of_injOn (fun (z : Z3) (j : Fin 2) => z (i.succAbove j)) (fun z hz => ?_) (fun u hu v hv he => ?_)
  · simp only [target, mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]; intro j
    have : (z (i.succAbove j)).natAbs ≤ m := by exact_mod_cast (int_coord_le_norm z _).trans (mem_ballInts.mp (hT z hz).1)
    omega
  · have huv (j : Fin 3) (hj : j ≠ i) : u j = v j := by
      obtain ⟨a, rfl⟩ : j ∈ Set.range i.succAbove := by simpa [Fin.range_succAbove] using hj
      exact congrFun he a
    have hv' : ri u - ri v = Pi.single i ((u i : ℝ) - (v i : ℝ)) := by
      ext j; by_cases hj : j = i
      · subst j; simp [ri]
      · simp [ri, huv j hj, Pi.single_eq_of_ne hj]
    have hsub : c ⬝ᵥ (ri u - ri v) = 0 := by rw [dotProduct_sub, (hT u hu).2, (hT v hv).2, sub_self]
    rw [hv', dotProduct_single] at hsub
    have hi' := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hi)
    ext j; by_cases hj : j = i
    · subst j; exact_mod_cast hi'
    · exact huv j hj

private lemma lines_le_reduced {m : ℕ} {t : ℝ} (hchart : ∀ x ∈ ballInts m, x ≠ 0 → denom t x ≠ 0) :
    (Erdos211.determinedLines ((points m).image (project t))).card * 4 ≤ (reduced m).card := by
  let s := (points m).image (project t); let T := Erdos211.determinedLines s
  let rLine (p : Z3 × Z3) : PlaneLine := line[ℝ, project t p.1, project t p.2]
  have hxB (x : Z3) (hx : x ∈ points m) : x ∈ ballInts m := mem_ballInts.mpr (mem_points.mp hx).1
  have hxD (x : Z3) (hx : x ∈ points m) : denom t x ≠ 0 :=
    hchart x (hxB x hx) (by rintro rfl; simpa [content] using (mem_points.mp hx).2.1)
  have hD (L : PlaneLine) (hL : L ∈ T) : 4 ≤ ((reduced m).filter fun p => rLine p = L).card := by
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.mp hL
    obtain ⟨hp, hq, hn⟩ := mem_offDiag.mp hpq
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp; obtain ⟨y, hy, rfl⟩ := mem_image.mp hq
    let c := ri x ⨯₃ ri y
    have hc : c ≠ 0 := cross_ne_of_points hx hy fun h => hn (congrArg (project t) h)
    obtain ⟨a, b, ha, hb, hap, hbp, hab, hd, hcont⟩ := exists_reduced (hxB x hx) (hxB y hy)
      (c := c) (by simp [inPlane, c, dotProduct_comm]) (by simp [inPlane, c, dotProduct_comm]) hc
    have hcr : ri a ⨯₃ ri b ≠ 0 := fun he => by
      rw [← ri_cross] at he; simp [ri_inj (he.trans ri_zero.symm), content] at hcont
    have hna : a ≠ 0 := by rintro rfl; simp at hcr
    have hnb : b ≠ 0 := by rintro rfl; simp at hcr
    have hda := hchart a ha hna; have hdb := hchart b hb hnb
    have hproj : project t a ≠ project t b := fun he => by
      have hh := congrArg (liftPt t) he; rw [lift_project hda, lift_project hdb] at hh
      have he' : ri b = (denom t b * (denom t a)⁻¹) • ri a := by
        rw [← smul_smul, hh, smul_smul, mul_inv_cancel₀ hdb, one_smul]
      exact hcr (by rw [he', map_smul, cross_self, smul_zero])
    have he := affineSpan_pair_eq_of_mem_of_mem_of_ne
      (mem_of_inPlane hc (hxD x hx) (hxD y hy) hda hn (by simp [inPlane, c, dotProduct_comm]) (by simp [inPlane, c, dotProduct_comm]) hap)
      (mem_of_inPlane hc (hxD x hx) (hxD y hy) hdb hn (by simp [inPlane, c, dotProduct_comm]) (by simp [inPlane, c, dotProduct_comm]) hbp) hproj
    have hsign (z : Z3) : project t (-z) = project t z := by
      have hh : denom t (-z) = -denom t z := by simp [denom]; ring
      ext i; fin_cases i <;> simp [project, hh]
    have hneq (z : Z3) (hz : z ≠ 0) : z ≠ -z := fun hh => hz <| funext fun i => by
      have : z i = -(z i) := congrFun hh i; simp only [Pi.zero_apply]; omega
    have hcont' : content (b ⨯₃ a) = 1 := by rw [← cross_anticomm, content_neg, hcont]
    have hAB : ({a, -a} : Finset Z3) ×ˢ ({b, -b} : Finset Z3) ⊆ (reduced m).filter fun p => rLine p = line[ℝ, project t x, project t y] := by
      rintro ⟨u, v⟩ huv
      rcases (by simpa using (mem_product.mp huv).1 : u = a ∨ u = -a) with rfl | rfl <;>
        rcases (by simpa using (mem_product.mp huv).2 : v = b ∨ v = -b) with rfl | rfl <;>
        exact mem_filter.mpr ⟨by simp [mem_reduced, mem_ballInts.mp hb, hab, hd, hcont, hcont', content_neg],
          by simpa [rLine, hsign] using he⟩
    have hcard4 : (({a, -a} : Finset Z3) ×ˢ ({b, -b} : Finset Z3)).card = 4 := by
      simp [card_product, hneq a hna, hneq b hnb, Finset.card_pair]
    exact hcard4 ▸ card_le_card hAB
  calc T.card * 4 = ∑ _ ∈ T, (4 : ℕ) := by simp
    _ ≤ ∑ L ∈ T, ((reduced m).filter fun p => rLine p = L).card := sum_le_sum hD
    _ ≤ (reduced m).card := (sum_card_fiberwise_eq_card_filter (reduced m) T rLine).trans_le (card_filter_le _ _)

-- 4. Lattice-box volume counting, ball counts, and points lower bound

private def cell {ι : Type*} (h : ℝ) (x : ι → ℤ) : Set (ι → ℝ) :=
  Set.univ.pi fun i => Set.Ioc (x i : ℝ) ((x i : ℝ) + h)

private lemma volume_cells {ι : Type*} [Fintype ι] {d : ℕ} (hd : 0 < d) (T : Finset (ι → ℤ))
    (he : ∀ x ∈ T, ∀ y ∈ T, ∀ i, (x i : ZMod d) = (y i : ZMod d)) :
    volume.real (⋃ x ∈ T, cell (d : ℝ) x) = (T.card : ℝ) * (d : ℝ) ^ Fintype.card ι := by
  have hdisj : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → Disjoint (cell (d : ℝ) x) (cell (d : ℝ) y) := fun x hx y hy hxy =>
    Set.disjoint_left.mpr fun p hp hq => hxy <| funext fun i => by
      obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (x i - y i) d).mp (by simp [he x hx y hy i])
      obtain ⟨h1l, h1r⟩ := Set.mem_Ioc.mp (hp i trivial)
      obtain ⟨h2l, h2r⟩ := Set.mem_Ioc.mp (hq i trivial)
      have hd' : (0 : ℝ) < d := by exact_mod_cast hd
      have hbr : (x i : ℝ) - (y i : ℝ) = (d : ℝ) * (b : ℝ) := by exact_mod_cast hb
      have hb0 : b = 0 := by
        by_contra h
        rcases (show b ≤ -1 ∨ 1 ≤ b by omega) with h | h
        · have : (b : ℝ) ≤ -1 := by exact_mod_cast h
          nlinarith
        · have : (1 : ℝ) ≤ b := by exact_mod_cast h
          nlinarith
      rw [hb0, mul_zero] at hb; exact sub_eq_zero.mp hb
  rw [measureReal_biUnion_finset hdisj (fun _ _ => MeasurableSet.pi (Set.toFinite _).countable (by simp))
    (fun _ _ => by rw [cell, Real.volume_pi_Ioc]; exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)]
  simp only [measureReal_def, cell, Real.volume_pi_Ioc, add_sub_cancel_left]
  simp [ENNReal.toReal_ofReal (Nat.cast_nonneg d)]

private def volUnit : ℝ := 4 * Real.pi / 3
private def realBall (r : ℝ) : Set R3 := WithLp.toLp 2 ⁻¹' Metric.closedBall (0 : E3) r

private lemma volUnit_pos : 0 < volUnit := by unfold volUnit; positivity

private lemma real_volume_ball3 (r : ℝ) (hr : 0 ≤ r) : volume.real (Metric.closedBall (0 : E3) r) = volUnit * r ^ 3 := by
  rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal (by positivity)]; unfold volUnit; ring

private lemma realBall_compact (r : ℝ) : IsCompact (realBall r) := by
  rw [show realBall r = WithLp.ofLp '' Metric.closedBall (0 : E3) r from
    Set.ext fun x => ⟨fun hx => ⟨WithLp.toLp 2 x, hx, rfl⟩, fun ⟨_, hy, h⟩ => h ▸ hy⟩]
  exact (isCompact_closedBall _ _).image (PiLp.continuous_ofLp 2 _)

private lemma realBall_volume (r : ℝ) (hr : 0 ≤ r) : volume.real (realBall r) = volUnit * r ^ 3 := by
  rw [realBall, (PiLp.volume_preserving_toLp (Fin 3)).measureReal_preimage measurableSet_closedBall.nullMeasurableSet,
    real_volume_ball3 r hr]

private lemma eVec_norm_le_coord (x : E3) (c : ℝ) (hc : 0 ≤ c) (h : ∀ i, |x i| ≤ c) : ‖x‖ ≤ 2 * c := by
  have hi (i : Fin 3) : x i ^ 2 ≤ c ^ 2 := by rw [← sq_abs (x i)]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  have he : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  exact le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity) (by nlinarith only [he, hi 0, hi 1, hi 2, sq_nonneg c])

private lemma ballInts_upper {r : ℝ} (hr : 0 ≤ r) : ((ballInts r).card : ℝ) ≤ volUnit * (r + 2) ^ 3 := by
  rw [← realBall_volume (r + 2) (by linarith)]
  have hu := volume_cells (by norm_num : 0 < (1 : ℕ)) (ballInts r) fun _ _ _ _ _ => Subsingleton.elim _ _
  simp only [Nat.cast_one, one_pow, mul_one] at hu; rw [← hu]
  refine measureReal_mono (fun y hy => ?_) (realBall_compact _).measure_lt_top.ne
  obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.mp hy
  have he : ‖(WithLp.toLp 2 y : E3) - eVec x‖ ≤ 2 * 1 := eVec_norm_le_coord _ 1 zero_le_one fun i => by
    have hi := hy i trivial; change |y i - (x i : ℝ)| ≤ 1; rw [abs_le]; exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  exact mem_closedBall_zero_iff.mpr (by linarith [norm_le_insert' (WithLp.toLp 2 y : E3) (eVec x), mem_ballInts.mp hx])

private lemma ballInts_res_lower {d : ℕ} [NeZero d] (hd : 0 < d) (a : V d) {r : ℝ} (hr : 2 * (d : ℝ) ≤ r) :
    volUnit * (r - 2 * d) ^ 3 ≤ (((ballInts r).filter fun x => residue d x = a).card : ℝ) * (d : ℝ) ^ 3 := by
  let T := (ballInts r).filter fun x => residue d x = a
  have hu := volume_cells hd T fun x hx y hy i => by
    have := ((mem_filter.mp hx).2).trans ((mem_filter.mp hy).2).symm; exact congrFun this i
  rw [Fintype.card_fin] at hu; change volUnit * (r - 2 * d) ^ 3 ≤ (T.card : ℝ) * (d : ℝ) ^ 3
  rw [← hu, ← realBall_volume _ (by linarith)]
  have hb : Bornology.IsBounded (⋃ x ∈ T, cell (d : ℝ) x) := (realBall_compact (r + 2 * d)).isBounded.subset fun y hy => by
    obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.mp hy
    have he := eVec_norm_le_coord ((WithLp.toLp 2 y : E3) - eVec x) d (by positivity) fun i => by
      have hi := hy i trivial; change |y i - (x i : ℝ)| ≤ d; rw [abs_le]; exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
    exact mem_closedBall_zero_iff.mpr (by
      linarith [norm_le_insert' (WithLp.toLp 2 y : E3) (eVec x), mem_ballInts.mp (mem_filter.mp hx).1])
  refine measureReal_mono (fun y hy => Set.mem_iUnion₂.mpr ?_) hb.measure_lt_top.ne
  let k : Fin 3 → ℤ := fun i => ⌈(y i - ((a i).val : ℝ)) / (d : ℝ)⌉ - 1
  let x : Z3 := fun i => ((a i).val : ℤ) + (d : ℤ) * k i
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hxy : y ∈ cell (d : ℝ) x := fun i _ => by
    have hlt : (k i : ℝ) < (y i - ((a i).val : ℝ)) / (d : ℝ) := Int.lt_ceil.mp (sub_one_lt _)
    have h₁ := (lt_div_iff₀ hd').mp hlt
    have h₂ := (div_le_iff₀ hd').mp (Int.le_ceil ((y i - ((a i).val : ℝ)) / (d : ℝ)))
    simp only [k, Int.cast_sub, Int.cast_one] at h₁
    exact ⟨by simp only [x, k, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_sub, Int.cast_one]; linarith,
      by simp only [x, k, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_sub, Int.cast_one]; linarith⟩
  have he := eVec_norm_le_coord (eVec x - (WithLp.toLp 2 y : E3)) d (by positivity) fun i => by
    obtain ⟨h1, h2⟩ := Set.mem_Ioc.mp (hxy i trivial); change |(x i : ℝ) - y i| ≤ d; rw [abs_le]; exact ⟨by linarith, by linarith⟩
  refine ⟨x, mem_filter.mpr ⟨mem_ballInts.mpr ?_, funext fun i => by simp [residue, x]⟩, hxy⟩
  linarith [norm_le_insert' (eVec x) (WithLp.toLp 2 y : E3), mem_closedBall_zero_iff.mp hy]

private lemma points_lower (m : ℕ) (hm : 100000 ≤ m) :
    (81 / 200 : ℝ) * volUnit * (m : ℝ) ^ 3 ≤ ((points m).card : ℝ) := by
  have hdiv : ∀ k : ℕ, 4 ≤ k → (∑ d ∈ Finset.Icc 5 k, ((d : ℝ)⁻¹) ^ 2) ≤ 1 / 4 - (k : ℝ)⁻¹ ∧
      (∑ d ∈ Finset.Icc 5 k, ((d : ℝ)⁻¹) ^ 3) ≤ 1 / 32 - 1 / (2 * (k : ℝ) ^ 2) := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ j hj IH =>
      rw [show Finset.Icc 5 (j + 1) = insert (j + 1) (Finset.Icc 5 j) by ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        sum_insert (by simp), sum_insert (by simp), Nat.cast_succ]
      have h0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
      have h1 : (0 : ℝ) < (j : ℝ) + 1 := by linarith
      have hs : ((j : ℝ) + 1)⁻¹ ^ 2 ≤ (j : ℝ)⁻¹ - ((j : ℝ) + 1)⁻¹ := by field_simp [h0.ne', h1.ne']; nlinarith only [h0]
      have hc : ((j : ℝ) + 1)⁻¹ ^ 3 ≤ 1 / (2 * (j : ℝ) ^ 2) - 1 / (2 * ((j : ℝ) + 1) ^ 2) := by
        field_simp [h0.ne', h1.ne']; nlinarith only [h0]
      exact ⟨by linarith only [hs, IH.1], by linarith only [hc, IH.2]⟩
  have hm' : (100000 : ℝ) ≤ m := by exact_mod_cast hm
  have hsumB : ∑ d ∈ Finset.Icc 5 m, ((ballInts ((m : ℝ) / d)).card : ℝ) ≤ volUnit * ((m : ℝ) ^ 3 / 32 + 26 * (m : ℝ) ^ 2) := by
    have hc : ((Finset.Icc 5 m).card : ℝ) ≤ m := by exact_mod_cast (show (Finset.Icc 5 m).card ≤ m by rw [Nat.card_Icc]; omega)
    have hinv : ∑ d ∈ Finset.Icc 5 m, (d : ℝ)⁻¹ ≤ m :=
      (sum_le_sum fun d hd => inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ d by have := (Finset.mem_Icc.mp hd).1; omega))).trans (by simp [hc])
    have h₂ : ∑ d ∈ Finset.Icc 5 m, ((d : ℝ)⁻¹) ^ 2 ≤ 1 := (hdiv m (by omega)).1.trans (by linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) m)])
    have h₃ : ∑ d ∈ Finset.Icc 5 m, ((d : ℝ)⁻¹) ^ 3 ≤ 1 / 32 := (hdiv m (by omega)).2.trans (by linarith [show (0 : ℝ) ≤ 1 / (2 * (m : ℝ) ^ 2) by positivity])
    calc _ ≤ ∑ d ∈ Finset.Icc 5 m, volUnit * ((m : ℝ) / d + 2) ^ 3 := sum_le_sum fun _ _ => ballInts_upper (by positivity)
      _ = volUnit * ((m : ℝ) ^ 3 * (∑ d ∈ Finset.Icc 5 m, ((d : ℝ)⁻¹) ^ 3) + 6 * (m : ℝ) ^ 2 * (∑ d ∈ Finset.Icc 5 m, ((d : ℝ)⁻¹) ^ 2) +
            12 * (m : ℝ) * (∑ d ∈ Finset.Icc 5 m, (d : ℝ)⁻¹) + 8 * ((Finset.Icc 5 m).card : ℝ)) := by
          rw [← mul_sum]; congr 1
          rw [show (8 : ℝ) * ((Finset.Icc 5 m).card : ℝ) = ∑ _ ∈ Finset.Icc 5 m, (8 : ℝ) by simp [mul_comm]]
          simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by rw [div_eq_mul_inv]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by
          nlinarith only [mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (m : ℝ) ^ 3),
            mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 6 * (m : ℝ) ^ 2),
            mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ 12 * (m : ℝ)), hc, hm',
            mul_nonneg (show (0 : ℝ) ≤ m by positivity) (show (0 : ℝ) ≤ m - 1 by linarith)]) volUnit_pos.le
  let good := (ballInts m).filter fun x => ok6 (residue 6 x)
  let valid := (univ : Finset (V 6)).filter ok6
  have hv : valid.card = 182 := by have h := card_ok6; rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  have hG : (182 / 216 : ℝ) * (volUnit * ((m : ℝ) - 12) ^ 3) ≤ (good.card : ℝ) := by
    rw [card_eq_sum_card_fiberwise (f := residue (ι := Fin 3) 6) (t := valid)
      (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩), Nat.cast_sum]
    have hloc (a : V 6) (ha : a ∈ valid) : volUnit * ((m : ℝ) - 12) ^ 3 / 216 ≤
        ((good.filter fun x => residue 6 x = a).card : ℝ) := by
      rw [show good.filter (fun x => residue 6 x = a) = (ballInts m).filter fun x => residue 6 x = a from
        Finset.ext fun x => by simp only [good, mem_filter]; exact ⟨by tauto, fun ⟨hx, he⟩ => ⟨⟨hx, he ▸ (mem_filter.mp ha).2⟩, he⟩⟩,
        div_le_iff₀ (by norm_num : (0 : ℝ) < 216)]
      have h := ballInts_res_lower (by decide : 0 < (6 : ℕ)) a (r := (m : ℝ)) (by norm_num; linarith)
      norm_num at h; exact h
    have hsum := sum_le_sum hloc; simp only [sum_const, nsmul_eq_mul, hv, Nat.cast_ofNat] at hsum; linarith only [hsum]
  have hsub : prim m ⊆ good := fun x hx =>
    mem_filter.mpr ⟨(mem_filter.mp hx).1, by rw [ok6_res, (mem_filter.mp hx).2]; decide⟩
  have hbad : (good \ prim m).card ≤ ∑ d ∈ Finset.Icc 5 m, (ballInts ((m : ℝ) / d)).card := by
    refine (card_le_card (s := good \ prim m) (t := (Finset.Icc 5 m).biUnion fun d => (ballInts ((m : ℝ) / d)).image ((d : ℤ) • ·))
      fun x hx => ?_).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))
    have hg := mem_filter.mp (mem_sdiff.mp hx).1; have hb := (ok6_res x).mp hg.2
    have hx0 : x ≠ 0 := by rintro rfl; exact hb.1 (by simp [content])
    let d := content x
    have hd0 : 0 < d := content_pos hx0
    have hd5 : 5 ≤ d := by
      by_contra! hd
      rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 by omega) with h | h | h | h
      · exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hg.1, h⟩)
      · exact hb.1 (by change 2 ∣ d; simp [h])
      · exact hb.2 (by change 3 ∣ d; simp [h])
      · exact hb.1 (by change 2 ∣ d; simp [h])
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, x i ≠ 0 := by by_contra! h; exact hx0 (funext h)
    have hd' : d ≤ m := by
      have h1 := Int.natAbs_le_of_dvd_ne_zero ((content_dvd d x).mp dvd_rfl i) hi
      have h2 : (x i).natAbs ≤ m := by exact_mod_cast (int_coord_le_norm x i).trans (mem_ballInts.mp hg.1)
      simpa using h1.trans h2
    let y : Z3 := fun j => x j / (d : ℤ)
    have hsm : (d : ℤ) • y = x := funext fun j => by
      simpa [y, Pi.smul_apply, mul_comm] using Int.ediv_mul_cancel ((content_dvd d x).mp dvd_rfl j)
    refine mem_biUnion.mpr ⟨d, Finset.mem_Icc.mpr ⟨hd5, hd'⟩, mem_image.mpr ⟨y, mem_ballInts.mpr ?_, hsm⟩⟩
    have hn := congrArg (fun z => ‖eVec z‖) hsm
    have hpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd0
    rw [eVec_smul, norm_smul, Int.cast_natCast, Real.norm_eq_abs, abs_of_pos hpos] at hn
    exact (le_div_iff₀ hpos).2 (by rw [mul_comm, hn]; exact mem_ballInts.mp hg.1)
  have hb : ((good \ prim m).card : ℝ) ≤ volUnit * ((m : ℝ) ^ 3 / 32 + 26 * (m : ℝ) ^ 2) :=
    (by exact_mod_cast hbad : ((good \ prim m).card : ℝ) ≤ _).trans hsumB
  have hcard : ((good \ prim m).card : ℝ) + 2 * ((points m).card : ℝ) = (good.card : ℝ) := by
    exact_mod_cast (twice_points m ▸ card_sdiff_add_card_eq_card hsub)
  have hr : (81 / 100 : ℝ) * (m : ℝ) ^ 3 ≤ (182 / 216 : ℝ) * ((m : ℝ) - 12) ^ 3 - ((m : ℝ) ^ 3 / 32 + 26 * (m : ℝ) ^ 2) := by
    nlinarith only [mul_nonneg (sq_nonneg (m : ℝ)) (sub_nonneg.mpr hm'), hm']
  have hh := mul_le_mul_of_nonneg_left hr volUnit_pos.le
  linarith only [hG, hb, hcard, show (81 / 100 : ℝ) * volUnit * (m : ℝ) ^ 3 ≤
    (182 / 216 : ℝ) * (volUnit * ((m : ℝ) - 12) ^ 3) - volUnit * ((m : ℝ) ^ 3 / 32 + 26 * (m : ℝ) ^ 2) by linear_combination hh]

-- 5. Volume of the 6D reduced region and mod-6 upper bound on reduced pairs

private def reducedRegion : Set (E3 × E3) :=
  {p | ‖p.2‖ ≤ 1 ∧ ‖p.1‖ ≤ ‖p.2‖ ∧ |⟪p.1, p.2⟫_ℝ| ≤ ‖p.1‖ ^ 2 / 2}

private lemma reducedRegion_closed : IsClosed reducedRegion := by
  unfold reducedRegion
  exact (isClosed_le (f := fun p : E3 × E3 => ‖p.2‖) (g := fun _ => 1) (by fun_prop) (by fun_prop)).inter <|
    (isClosed_le (f := fun p : E3 × E3 => ‖p.1‖) (g := fun p => ‖p.2‖) (by fun_prop) (by fun_prop)).inter
      (isClosed_le (f := fun p : E3 × E3 => |⟪p.1, p.2⟫_ℝ|) (g := fun p => ‖p.1‖ ^ 2 / 2) (by fun_prop) (by fun_prop))

private lemma shellBand_volume {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    volume {p : ℝ × E2 | |p.1| ≤ r / 2 ∧ r ^ 2 ≤ p.1 ^ 2 + ‖p.2‖ ^ 2 ∧ p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ 1} =
      ENNReal.ofReal (Real.pi * r * (1 - r ^ 2)) := by
  let D : Set (ℝ × E2) := {p | |p.1| ≤ r / 2 ∧ r ^ 2 ≤ p.1 ^ 2 + ‖p.2‖ ^ 2 ∧ p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ 1}
  have hD : MeasurableSet D := ((isClosed_le (f := fun p : ℝ × E2 => |p.1|) (g := fun _ => r / 2) (by fun_prop) (by fun_prop)).inter <|
    (isClosed_le (f := fun _ : ℝ × E2 => r ^ 2) (g := fun p => p.1 ^ 2 + ‖p.2‖ ^ 2) (by fun_prop) (by fun_prop)).inter
      (isClosed_le (f := fun p : ℝ × E2 => p.1 ^ 2 + ‖p.2‖ ^ 2) (g := fun _ => 1) (by fun_prop) (by fun_prop))).measurableSet
  change (volume.prod volume) D = _; rw [Measure.prod_apply hD]
  have hh (t : ℝ) : (volume : Measure E2) (Prod.mk t ⁻¹' D) =
      (Set.Icc (-r / 2) (r / 2)).indicator (fun _ => ENNReal.ofReal (Real.pi * (1 - r ^ 2))) t := by
    by_cases ht : |t| ≤ r / 2
    · have ht0 : t ^ 2 ≤ r ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
      have ht1 : t ^ 2 ≤ 1 := ht0.trans (by nlinarith only [mul_nonneg hr (sub_nonneg.mpr hr'), hr'])
      have h0 := sub_nonneg.mpr ht0; have h1 := sub_nonneg.mpr ht1
      have hset : Prod.mk t ⁻¹' D = closedBall (0 : E2) (Real.sqrt (1 - t ^ 2)) \ ball (0 : E2) (Real.sqrt (r ^ 2 - t ^ 2)) := by
        ext v; simp only [D, Set.mem_preimage, Set.mem_ofPred_eq, ht, true_and, Set.mem_sdiff, mem_closedBall,
          mem_ball, dist_zero_right, not_lt, Real.sqrt_le_iff, Real.le_sqrt (norm_nonneg _) h1]
        exact ⟨fun ⟨h₂, h₃⟩ => ⟨by linarith, norm_nonneg _, by linarith⟩, fun ⟨h₂, _, h₃⟩ => ⟨by linarith, by linarith⟩⟩
      have hsub : ball (0 : E2) (Real.sqrt (r ^ 2 - t ^ 2)) ⊆ closedBall 0 (Real.sqrt (1 - t ^ 2)) :=
        ball_subset_closedBall.trans (closedBall_subset_closedBall (Real.sqrt_le_sqrt (by nlinarith only [mul_nonneg hr (sub_nonneg.mpr hr'), hr'])))
      rw [indicator_of_mem (show t ∈ Set.Icc (-r / 2) (r / 2) by rw [abs_le] at ht; exact ⟨by linarith, ht.2⟩), hset,
        measure_sdiff hsub measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
        EuclideanSpace.volume_closedBall_fin_two, EuclideanSpace.volume_ball_fin_two,
        ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        Real.sq_sqrt h0, Real.sq_sqrt h1, ← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul h0,
        ← ENNReal.ofReal_sub _ (mul_nonneg h0 Real.pi_nonneg)]
      congr 1; ring
    · rw [indicator_of_notMem (show t ∉ Set.Icc (-r / 2) (r / 2) from fun h => ht (abs_le.mpr ⟨by linarith [h.1], h.2⟩))]
      simp [D, Set.preimage, ht]
  simp_rw [hh]
  rw [lintegral_indicator measurableSet_Icc, lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc,
    ← ENNReal.ofReal_mul (mul_nonneg Real.pi_nonneg (by nlinarith only [mul_nonneg hr (sub_nonneg.mpr hr'), hr']))]
  congr 1; ring

private lemma reducedRegion_volume : volume.real reducedRegion = Real.pi ^ 2 / 3 := by
  have hslice_pt {a : E3} (ha : a ≠ 0) (hr : ‖a‖ ≤ 1) :
      (volume : Measure E3) (Prod.mk a ⁻¹' reducedRegion) = ENNReal.ofReal (Real.pi * ‖a‖ * (1 - ‖a‖ ^ 2)) := by
    let u := ‖a‖⁻¹ • a; have hp : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, hp.ne']
    have hu0 : u ≠ 0 := fun h => by rw [h, norm_zero] at hu; norm_num at hu
    have fdim : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
    let K := Submodule.span ℝ {u}; let M := OrthonormalBasis.fromOrthogonalSpanSingleton (n := 2) (𝕜 := ℝ) hu0
    let F : WithLp 2 (ℝ × E2) ≃ₗᵢ[ℝ] E3 :=
      (LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.toSpanUnitSingleton u hu) M.repr.symm).trans K.orthogonalDecomposition.symm
    have hmp := F.measurePreserving.comp (WithLp.volume_preserving_toLp (U := ℝ) (V := E2))
    rw [← hmp.measure_preimage (reducedRegion_closed.measurableSet.preimage measurable_prodMk_left).nullMeasurableSet]
    convert shellBand_volume (norm_nonneg a) hr using 2
    ext ⟨t, v⟩; let w := F (WithLp.toLp 2 (t, v))
    have hn : ‖w‖ ^ 2 = t ^ 2 + ‖v‖ ^ 2 := by
      rw [show w = F (WithLp.toLp 2 (t, v)) from rfl, F.norm_map, WithLp.prod_norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]
    have hF : ⟪u, w⟫_ℝ = t := by
      have ho : ⟪u, ((M.repr.symm v : Kᗮ) : E3)⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (M.repr.symm v).property
      change ⟪u, t • u + ((M.repr.symm v : Kᗮ) : E3)⟫_ℝ = t
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, ho, hu]; ring
    have hi : ⟪a, w⟫_ℝ = ‖a‖ * t := by rw [← hF, ← real_inner_smul_left, show ‖a‖ • u = a by simp [u, smul_smul, hp.ne']]
    change (‖w‖ ≤ 1 ∧ ‖a‖ ≤ ‖w‖ ∧ |⟪a, w⟫_ℝ| ≤ ‖a‖ ^ 2 / 2) ↔ |t| ≤ ‖a‖ / 2 ∧ ‖a‖ ^ 2 ≤ t ^ 2 + ‖v‖ ^ 2 ∧ t ^ 2 + ‖v‖ ^ 2 ≤ 1
    rw [show ‖w‖ ≤ 1 ↔ ‖w‖ ^ 2 ≤ 1 by simpa using (pow_le_pow_iff_left₀ (norm_nonneg w) zero_le_one (by decide : (2 : ℕ) ≠ 0)).symm,
      (pow_le_pow_iff_left₀ (norm_nonneg a) (norm_nonneg w) (by decide : (2 : ℕ) ≠ 0)).symm, hi,
      show |‖a‖ * t| ≤ ‖a‖ ^ 2 / 2 ↔ |t| ≤ ‖a‖ / 2 by rw [abs_mul, abs_of_nonneg hp.le, pow_two, mul_div_assoc, mul_le_mul_iff_right₀ hp], hn]
    tauto
  let f : ℝ → ℝ := fun r => Real.pi * r * (1 - r ^ 2); let g := (Set.Icc (0 : ℝ) 1).indicator f
  have hg' : Integrable (fun a : E3 => g ‖a‖) (volume : Measure E3) := by
    simp_rw [show ∀ a : E3, g ‖a‖ = (closedBall (0 : E3) 1).indicator (fun x : E3 => f ‖x‖) a from fun a => by simp [g, indicator, norm_nonneg]]
    rw [integrable_indicator_iff measurableSet_closedBall]
    exact (by fun_prop : Continuous fun x : E3 => f ‖x‖).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hgpos (a : E3) : 0 ≤ g ‖a‖ := by
    by_cases ha : ‖a‖ ≤ 1
    · dsimp [g]; rw [indicator_of_mem (show ‖a‖ ∈ Set.Icc (0 : ℝ) 1 from ⟨norm_nonneg _, ha⟩)]
      exact mul_nonneg (by positivity) (by nlinarith only [mul_nonneg (norm_nonneg a) (sub_nonneg.mpr ha), ha])
    · simp [g, indicator_of_notMem (show ‖a‖ ∉ Set.Icc (0 : ℝ) 1 from fun h => ha h.2)]
  have hslice : (fun a : E3 => (volume : Measure E3) (Prod.mk a ⁻¹' reducedRegion)) =ᵐ[volume] fun a : E3 => ENNReal.ofReal (g ‖a‖) := by
    filter_upwards [show ∀ᵐ a : E3 ∂volume, a ≠ 0 by simp [ae_iff, measure_singleton]] with a ha
    by_cases hr : ‖a‖ ≤ 1
    · dsimp only [g]; rw [hslice_pt ha hr, indicator_of_mem (show ‖a‖ ∈ Set.Icc (0 : ℝ) 1 from ⟨norm_nonneg _, hr⟩)]
    · have he : Prod.mk a ⁻¹' reducedRegion = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hb => hr (hb.2.1.trans hb.1)
      dsimp only [g]; rw [he, measure_empty, indicator_of_notMem (show ‖a‖ ∉ Set.Icc (0 : ℝ) 1 from fun h => hr h.2), ENNReal.ofReal_zero]
  rw [measureReal_def, show (volume : Measure (E3 × E3)) = volume.prod volume from rfl,
    Measure.prod_apply reducedRegion_closed.measurableSet, lintegral_congr_ae hslice,
    ← ofReal_integral_eq_lintegral_ofReal hg' (.of_forall hgpos),
    ENNReal.toReal_ofReal (integral_nonneg hgpos), integral_fun_norm_addHaar (μ := volume) g]
  have hball : (volume : Measure E3).real (ball 0 1) = volUnit := by
    rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball, real_volume_ball3 _ zero_le_one, one_pow, mul_one]
  have hi : (∫ y in Ioi (0 : ℝ), y ^ (Module.finrank ℝ E3 - 1) • g y) = Real.pi / 12 := by
    simp only [finrank_euclideanSpace_fin, Nat.reduceSub, smul_eq_mul]
    simp_rw [show ∀ y : ℝ, y ^ 2 * g y = (Set.Icc (0 : ℝ) 1).indicator (fun z => z ^ 2 * f z) y from
      fun y => by by_cases hh : y ∈ Set.Icc (0 : ℝ) 1 <;> simp [g, indicator, hh]]
    rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
      show Set.Icc (0 : ℝ) 1 ∩ Ioi 0 = Set.Ioc 0 1 by ext; simp; grind, ← intervalIntegral.integral_of_le zero_le_one]
    simp_rw [show ∀ y : ℝ, y ^ 2 * f y = Real.pi * (y ^ 3 - y ^ 5) from fun y => by unfold f; ring]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      ((continuous_pow 3).intervalIntegrable _ _) ((continuous_pow 5).intervalIntegrable _ _)]
    norm_num [integral_pow]; ring
  rw [hball, hi]; simp [volUnit, nsmul_eq_mul, smul_eq_mul]; ring

private lemma card_mul_le_of_fibers {α β : Type*} [Fintype β] [DecidableEq β]
    (U : Finset α) (f : α → β) (ok : β → Prop) [DecidablePred ok] (b C : ℝ)
    (hmaps : ∀ x ∈ U, ok (f x)) (hcount : ∀ r : β, ok r → (↑((U.filter fun x => f x = r).card) : ℝ) * b ≤ C) :
    (U.card : ℝ) * b ≤ (Nat.card {r // ok r} : ℝ) * C := by
  let A : Finset β := univ.filter ok
  have h := sum_le_sum (s := A) fun r hr => hcount r (mem_filter.mp hr).2
  rw [← sum_mul, ← Nat.cast_sum, ← card_eq_sum_card_fiberwise (f := f) (s := U) (t := A)
    (fun x hx => mem_filter.mpr ⟨mem_univ _, hmaps x hx⟩), sum_const, nsmul_eq_mul] at h
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; exact h

private lemma reduced_upper : ∀ᶠ m : ℕ in atTop,
    ((reduced m).card : ℝ) ≤ 4 * (133 / 5000 : ℝ) * volUnit ^ 2 * (m : ℝ) ^ 6 := by
  let pairSplit : (PairIndex → ℝ) → E3 × E3 := fun x => (WithLp.toLp 2 (x ∘ Sum.inl), WithLp.toLp 2 (x ∘ Sum.inr))
  let pairRegion : Set (PairIndex → ℝ) := pairSplit ⁻¹' reducedRegion
  have hcont : Continuous pairSplit := ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_apply _)).prodMk
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_apply _))
  have hcomp : IsCompact pairRegion :=
    (isCompact_Icc (α := PairIndex → ℝ) (a := fun _ => -1) (b := fun _ => 1)).of_isClosed_subset
      (reducedRegion_closed.preimage hcont) fun x hx => by
      have hh (i : PairIndex) : |x i| ≤ 1 := by
        rcases i with i | i
        · exact (coord_le_norm (pairSplit x).1 i).trans (hx.2.1.trans hx.1)
        · exact (coord_le_norm (pairSplit x).2 i).trans hx.1
      exact ⟨fun i => (abs_le.mp (hh i)).1, fun i => (abs_le.mp (hh i)).2⟩
  have hmp : MeasurePreserving pairSplit :=
    ((PiLp.volume_preserving_toLp (Fin 3)).prod (PiLp.volume_preserving_toLp (Fin 3))).comp
      (volume_measurePreserving_sumPiEquivProdPi fun _ : PairIndex => ℝ)
  have hvol : volume.real pairRegion = (3 / 16 : ℝ) * volUnit ^ 2 := by
    rw [hmp.measureReal_preimage reducedRegion_closed.measurableSet.nullMeasurableSet, reducedRegion_volume, volUnit]; ring
  have hV : volume.real pairRegion < (188 / 1000 : ℝ) * volUnit ^ 2 := by
    rw [hvol]; exact mul_lt_mul_of_pos_right (by norm_num) (by positivity [volUnit_pos])
  have hev : ∀ᶠ m : ℕ in atTop, volume.real (cthickening ((6 : ℝ) / (m : ℝ)) pairRegion) < (188 / 1000 : ℝ) * volUnit ^ 2 := by
    have hh := (ENNReal.tendsto_toReal hcomp.measure_lt_top.ne).comp (tendsto_measure_cthickening_of_isCompact (μ := volume) hcomp)
    have hm : Tendsto (fun m : ℕ => (6 : ℝ) / (m : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (6 : ℝ)
    exact (hh.comp hm).eventually_lt_const hV
  filter_upwards [hev, eventually_gt_atTop 0] with m hm hm0
  let pairJoin : (Z3 × Z3) ↪ (PairIndex → ℤ) :=
    ⟨fun p => Sum.elim p.1 p.2, fun _ _ h => Prod.ext (funext fun i => congrFun h (Sum.inl i)) (funext fun i => congrFun h (Sum.inr i))⟩
  let pairRes (x : PairIndex → ℤ) : pairV 6 := (residue 6 (x ∘ Sum.inl), residue 6 (x ∘ Sum.inr))
  let U := (reduced m).map pairJoin
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm0
  have hmaps : ∀ x ∈ U, ok6Pair (pairRes x) := fun _ hx => (mem_map.mp hx).elim fun ⟨_, _⟩ hp =>
    hp.2 ▸ ok6Pair_res (mem_reduced.mp hp.1).2.2.2
  have hT : ∀ x ∈ U, (m : ℝ)⁻¹ • ri x ∈ pairRegion := fun _ hx => (mem_map.mp hx).elim fun ⟨a, b⟩ hp => by
    rw [← hp.2]; obtain ⟨hb, hab, hi, _⟩ := mem_reduced.mp hp.1
    change ‖(m : ℝ)⁻¹ • eVec b‖ ≤ 1 ∧ ‖(m : ℝ)⁻¹ • eVec a‖ ≤ ‖(m : ℝ)⁻¹ • eVec b‖ ∧
      |⟪(m : ℝ)⁻¹ • eVec a, (m : ℝ)⁻¹ • eVec b⟫_ℝ| ≤ ‖(m : ℝ)⁻¹ • eVec a‖ ^ 2 / 2
    have hpos := (inv_pos.mpr hm').le
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos, real_inner_smul_left, real_inner_smul_right, abs_mul, mul_pow]
    exact ⟨by simpa [hm'.ne'] using mul_le_mul_of_nonneg_left hb hpos, mul_le_mul_of_nonneg_left hab hpos,
      by rw [← mul_assoc, ← pow_two, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hi (sq_nonneg _)⟩
  have hcount (c : pairV 6) (_ : ok6Pair c) :
      (((U.filter fun x => pairRes x = c).card : ℕ) : ℝ) * (6 : ℝ) ^ 6 ≤
        (m : ℝ) ^ 6 * volume.real (cthickening ((6 : ℝ) / (m : ℝ)) pairRegion) := by
    let T := U.filter fun x => pairRes x = c
    have he : ∀ x ∈ T, ∀ y ∈ T, ∀ i, (x i : ZMod 6) = (y i : ZMod 6) := fun x hx y hy i => by
      have h := ((mem_filter.mp hx).2).trans ((mem_filter.mp hy).2).symm
      rcases i with i | i
      · exact congrFun (congrArg Prod.fst h) i
      · exact congrFun (congrArg Prod.snd h) i
    have hsc : volume.real ((m : ℝ) • cthickening ((6 : ℝ) / (m : ℝ)) pairRegion) =
        (m : ℝ) ^ 6 * volume.real (cthickening ((6 : ℝ) / (m : ℝ)) pairRegion) := by
      rw [measureReal_def, measureReal_def, Measure.addHaar_smul_of_nonneg _ hm'.le, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg hm'.le _), Module.finrank_pi_fintype]; simp
    have hvc := volume_cells (by decide : 0 < (6 : ℕ)) T he
    simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_ofNat] at hvc
    change (T.card : ℝ) * (6 : ℝ) ^ (3 + 3) ≤ _; rw [← hsc, ← hvc]
    refine measureReal_mono (fun y hy => ?_) (hcomp.isBounded.cthickening.smul₀ (m : ℝ)).measure_lt_top.ne
    obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.mp hy
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hm'.ne']
    refine mem_cthickening_of_dist_le _ _ _ _ (hT x (mem_filter.mp hx).1) ?_
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hm', div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_) (inv_nonneg.mpr hm'.le)
    have hi := hy i trivial; simp only [Pi.sub_apply, ri, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  have hsum := card_mul_le_of_fibers U pairRes ok6Pair ((6 : ℝ) ^ 6) _ hmaps hcount
  rw [card_ok6Pair, show U.card = (reduced m).card from card_map _] at hsum
  have hre := mul_le_mul_of_nonneg_left hm.le (show 0 ≤ (26208 : ℝ) * (m : ℝ) ^ 6 by positivity)
  calc ((reduced m).card : ℝ)
      ≤ (26208 : ℝ) * ((m : ℝ) ^ 6 * volume.real (cthickening ((6 : ℝ) / (m : ℝ)) pairRegion)) / 6 ^ 6 :=
        (le_div_iff₀ (by positivity)).2 hsum
    _ ≤ _ := (div_le_iff₀ (by positivity)).2 <| by
        have hcoef : (26208 : ℝ) * (188 / 1000) ≤ 4 * (133 / 5000) * 6 ^ 6 := by norm_num
        nlinarith only [hre, mul_le_mul_of_nonneg_right hcoef (show 0 ≤ volUnit ^ 2 * (m : ℝ) ^ 6 by positivity)]

end
end E211Short

open E211Short Filter in
theorem OMA.disproof : ¬ (type_of% @Erdos211.erdos_211.variants.one_sixth) := by
  classical
  intro h
  obtain ⟨N, hN⟩ := h (1 / 100 : ℝ) (by norm_num)
  obtain ⟨M, hM⟩ := eventually_atTop.mp reduced_upper
  let m := max (max M N) 100000
  have hmM : M ≤ m := by dsimp [m]; omega
  have hmN : N ≤ m := by dsimp [m]; omega
  have hm : 100000 ≤ m := by dsimp [m]; omega
  have hm' : (100000 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨t, ht⟩ := exists_chart m
  let s := (points m).image (project t); let n := s.card; let q := (2 * m + 1) ^ 2; let k := n - q
  let X : ℝ := volUnit * (m : ℝ) ^ 3
  have hX : 0 < X := mul_pos volUnit_pos (pow_pos (by linarith) 3)
  have hX4 : 4 * (m : ℝ) ^ 3 ≤ X := mul_le_mul_of_nonneg_right (by unfold volUnit; linarith [Real.pi_gt_three]) (by positivity)
  have hpts : (81 / 200 : ℝ) * X ≤ (n : ℝ) := by
    have hi := project_injOn
      (fun x hx => ht x (mem_ballInts.mpr (mem_points.mp hx).1) (by rintro rfl; simpa [content] using (mem_points.mp hx).2.1))
      fun _ hx => (mem_points.mp hx).2
    rw [show n = (points m).card from Finset.card_image_of_injOn hi]; simpa only [X, mul_assoc] using points_lower m hm
  have hq : (q : ℝ) ≤ (1 / 1000 : ℝ) * X := by
    have h0 : (2 * (m : ℝ) + 1) ^ 2 ≤ (3 * (m : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    simp only [q, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    nlinarith only [h0, mul_nonneg (sq_nonneg (m : ℝ)) (sub_nonneg.mpr hm'), hX4, sq_nonneg (m : ℝ)]
  have hqn : q < n := by exact_mod_cast (show (q : ℝ) < n by linarith only [hpts, hq, hX])
  have hk : (404 / 1000 : ℝ) * X ≤ (k : ℝ) := by
    rw [show (k : ℝ) = (n : ℝ) - q from Nat.cast_sub hqn.le]; linarith only [hpts, hq]
  have hmn : m ≤ n := by
    have hp : (m : ℝ) ≤ (m : ℝ) ^ 3 := le_self_pow₀ (by linarith) (by decide)
    exact_mod_cast (show (m : ℝ) ≤ n by nlinarith only [hp, hpts, hX4, show 0 ≤ (m : ℝ) by positivity])
  have hu : ((Erdos211.determinedLines s).card : ℝ) ≤ (133 / 5000 : ℝ) * X ^ 2 := by
    have h₁ : ((Erdos211.determinedLines s).card : ℝ) * 4 ≤ ((reduced m).card : ℝ) := by exact_mod_cast lines_le_reduced ht
    have h₂ := hM m hmM; unfold X; nlinarith only [h₁, h₂]
  have hh := hN n k (hmN.trans hmn) (by dsimp [k]; omega) (by have : 0 < q := (by dsimp [q]; positivity); dsimp [k]; omega)
    s rfl fun L hL => by rw [show n - k = q by dsimp [k]; omega]; exact line_cap ht L hL
  have hl := mul_le_mul hk hpts (by positivity : 0 ≤ (81 / 200 : ℝ) * X) (Nat.cast_nonneg (α := ℝ) k)
  have hc := mul_le_mul_of_nonneg_left hl (by norm_num : 0 ≤ (1 - (1 / 100 : ℝ)) / 6)
  nlinarith only [hh, hu, hc, sq_pos_of_pos hX]
