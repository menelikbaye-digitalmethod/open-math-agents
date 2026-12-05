import FormalConjectures.ErdosProblems.«723»
import Mathlib.GroupTheory.Sylow
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.GroupTheory.Index
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.Basic
import Mathlib

/-!
A cyclic perfect difference set and an obstruction for the remaining incidence codes.
The first step is the prime power conjecture for cyclic perfect difference sets.
See S. Peluse, An asymptotic version of the prime power conjecture for perfect
difference sets, arXiv:2003.04929. The second step concerns intrinsic supports
of a linear code over a prime divisor chosen for each proposed order.

The bridge reconstructs the lines of any given plane from its incidence code.
Their indicators are precisely the zero-one words of weight n+1. Such a word
meets every line by the modular Gram identity. A blocking set of size n+1 is a
line, by looking at the pencil through an exterior point. This recovers both the
number of distinct supports and the size of every pencil. An abelian translation
chart forces prime-power order by the spread of subgroups through its origin
(the classical translation-plane theorem). Finally a cyclic
labelling gives a perfect difference set by uniqueness of the line through two
points. Projecting the complement onto any cyclic quotient on which a prime
dividing n is self-conjugate gives a fiber-size bound, a second-moment bound,
and even valuation of that prime in n. The proofs include explicit exclusions
for cyclic orders 12, 26, 242, 250 and 3887. Baumert and Gordon cover these orders in On the existence of cyclic difference sets with small
parameters, arXiv:math/0304502. At order 12 the proof additionally excludes any
incidence-preserving permutation of order 157 on the points. The possible prime
divisors of a collineation order are bounded here by {2,3,5,11,13}. For the
stronger published restriction on the entire group order, see Akiyama,
Suetake and Tanaka, DOI 10.1002/jcd.21869. Over the ternary
field the rank of a putative order-12 incidence matrix is exactly 79.
-/

namespace OMA.R_Erdos723_erdos_723_R2
open Configuration Matrix

open Configuration
namespace PlaneBlocking

/-- A blocking set of the size of a line in a finite projective plane is a line.
An exterior point sees the set once on each ray, so a secant has no exterior points. -/
theorem block {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    (pp : ProjectivePlane P L) (S : Finset P) (hcard : S.card = pp.order + 1)
    (hit : ∀ l : L, ∃ x ∈ S, x ∈ l) : ∃ l : L, ∀ x : P, x ∈ S ↔ x ∈ l := by
  classical
  let _ : ProjectivePlane P L := pp
  have htwo := ProjectivePlane.one_lt_order P L
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
  let l : L := HasLines.mkLine hab
  obtain ⟨haL, hbL⟩ := HasLines.mkLine_ax (L := L) hab
  let points := Finset.univ.filter fun x : P => x ∈ l
  have lineSub : points ⊆ S := by
    intro x hx
    have hxL : x ∈ l := (Finset.mem_filter.mp hx).2
    by_contra hxS
    have distinct (z : S) : x ≠ (z : P) := fun e => hxS (e ▸ z.property)
    let ray (z : S) : {k : L // x ∈ k} :=
      ⟨HasLines.mkLine (distinct z), (HasLines.mkLine_ax (L := L) (distinct z)).1⟩
    have ray_eq (z : S) (k : L) (hxk : x ∈ k) (hzk : (z : P) ∈ k) :
        (ray z).val = k :=
      (Nondegenerate.eq_or_eq (ray z).property
        (HasLines.mkLine_ax (L := L) (distinct z)).2 hxk hzk).resolve_left (distinct z)
    have onto : Function.Surjective ray := by
      rintro ⟨k, hxk⟩
      obtain ⟨z, hzS, hzk⟩ := hit k
      exact ⟨⟨z, hzS⟩, Subtype.ext (ray_eq _ k hxk hzk)⟩
    have pencilCard : Fintype.card {k : L // x ∈ k} = pp.order + 1 := by
      simpa [lineCount, Nat.card_eq_fintype_card] using ProjectivePlane.lineCount_eq L x
    have inj := ((Fintype.bijective_iff_surjective_and_card ray).2
      ⟨onto, by simpa [pencilCard] using hcard⟩).1
    have eqRay : ray ⟨a, ha⟩ = ray ⟨b, hb⟩ := Subtype.ext
      ((ray_eq _ l hxL haL).trans (ray_eq _ l hxL hbL).symm)
    exact hab (congrArg Subtype.val (inj eqRay))
  have size : points.card = pp.order + 1 := by
    rw [show points.card = Fintype.card {x : P // x ∈ l} by rw [Fintype.card_subtype]]
    simpa [pointCount, Nat.card_eq_fintype_card] using ProjectivePlane.pointCount_eq P l
  have eq := Finset.eq_of_subset_of_card_le lineSub (by omega)
  refine ⟨l, fun x => ?_⟩
  rw [← eq]
  simp [points]

end PlaneBlocking

open Configuration
namespace PlaneBlocking

/-- Any intrinsic recognition of line supports labels all lines uniquely and preserves pencils. -/
theorem line_blocks {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    (pp : ProjectivePlane P L) (Q : Finset P → Prop)
    (recogn : ∀ S, Q S ↔ ∃ l : L, ∀ x : P, x ∈ S ↔ x ∈ l) :
    ∃ e : L ≃ {S : Finset P // Q S},
      (∀ l x, x ∈ (e l).val ↔ x ∈ l) ∧
      Nat.card {S : Finset P // Q S} = pp.order^2 + pp.order + 1 ∧
      ∀ x : P, Nat.card {b : {S : Finset P // Q S} // x ∈ b.val} = pp.order + 1 := by
  classical
  let _ : ProjectivePlane P L := pp
  let support (l : L) : Finset P := Finset.univ.filter (fun x => x ∈ l)
  have hs (l : L) (x : P) : x ∈ support l ↔ x ∈ l := by simp [support]
  let f (l : L) : {S : Finset P // Q S} := ⟨support l, (recogn _).2 ⟨l, hs l⟩⟩
  have inj : Function.Injective f := by
    intro l k h
    have hsize : (support l).card = pp.order + 1 := by
      rw [show (support l).card = Fintype.card {x : P // x ∈ l} by rw [Fintype.card_subtype]]
      simpa [pointCount, Nat.card_eq_fintype_card] using ProjectivePlane.pointCount_eq P l
    have htwo := ProjectivePlane.one_lt_order P L
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < (support l).card by omega)
    have same : support l = support k := congrArg Subtype.val h
    exact (Nondegenerate.eq_or_eq ((hs l a).1 ha) ((hs l b).1 hb)
      ((hs k a).1 (same ▸ ha)) ((hs k b).1 (same ▸ hb))).resolve_left hab
  have surj : Function.Surjective f := by
    rintro ⟨S, hS⟩
    obtain ⟨l, hl⟩ := (recogn S).1 hS
    exact ⟨l, Subtype.ext (Finset.ext (fun x => (hs l x).trans (hl x).symm))⟩
  let e := Equiv.ofBijective f ⟨inj, surj⟩
  refine ⟨e, hs, ?_, ?_⟩
  · rw [← Nat.card_congr e, Nat.card_eq_fintype_card, ProjectivePlane.card_lines P L]
  · intro x
    let pencil : {l : L // x ∈ l} ≃ {b : {S : Finset P // Q S} // x ∈ b.val} :=
      e.subtypeEquiv (fun l => (hs l x).symm)
    rw [← Nat.card_congr pencil]
    exact ProjectivePlane.lineCount_eq L x

end PlaneBlocking

namespace PlaneCodeHelpers
open Configuration Matrix
variable {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
  [pp : ProjectivePlane P L] [DecidableRel (fun (x:P) (l:L) ↦ x ∈ l)]
  (p : ℕ) [Fact p.Prime] (M : Matrix L P (ZMod p))

theorem row_gram (hM : ∀ l x, M l x = if x ∈ l then 1 else 0) (hp : p ∣ pp.order) (l m : L) : dotProduct (M l) (M m) = 1 := by
  classical
  simp only [dotProduct, hM, ite_mul, one_mul, zero_mul, ← ite_and]
  by_cases e : l = m
  · subst m
    simp only [and_self, Finset.sum_boole]
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    change (pointCount P l : ZMod p) = 1
    rw [ProjectivePlane.pointCount_eq P l, Nat.cast_add, Nat.cast_one,
      (ZMod.natCast_eq_zero_iff _ _).mpr hp, zero_add]
  · obtain ⟨a, ha, hu⟩ := HasPoints.existsUnique_point P L l m e
    have h (x : P) : (x ∈ l ∧ x ∈ m) ↔ x = a := ⟨hu x, fun ex => ex ▸ ha⟩
    simp [h]

theorem row_sum (hM : ∀ l x, M l x = if x ∈ l then 1 else 0) (hp : p ∣ pp.order) (l : L) : ∑ x : P, M l x = 1 := by
  classical
  simp only [hM, Finset.sum_boole]
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  change (pointCount P l : ZMod p) = 1
  rw [ProjectivePlane.pointCount_eq P l, Nat.cast_add, Nat.cast_one,
    (ZMod.natCast_eq_zero_iff _ _).mpr hp, zero_add]

theorem line_dot_sum (hM : ∀ l x, M l x = if x ∈ l then 1 else 0) (hp : p ∣ pp.order) {w : P → ZMod p}
    (hw : w ∈ Submodule.span (ZMod p) (Set.range M)) (l : L) :
    dotProduct w (M l) = ∑ x, w x := by
  induction hw using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨m,rfl⟩ := h
    rw [row_gram p M hM hp, row_sum p M hM hp]
  | zero => simp
  | add _ _ _ _ hx hy => simp [add_dotProduct, Finset.sum_add_distrib, hx, hy]
  | smul _ _ _ hx => simp [smul_dotProduct, hx, Finset.mul_sum]

theorem code_gram (hM : ∀ l x, M l x = if x ∈ l then 1 else 0) (hp : p ∣ pp.order) {u v : P → ZMod p}
    (hu : u ∈ Submodule.span (ZMod p) (Set.range M))
    (hv : v ∈ Submodule.span (ZMod p) (Set.range M)) :
    dotProduct u v = (∑ x, u x) * (∑ x, v x) := by
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨m,rfl⟩ := h
    rw [line_dot_sum p M hM hp hu, row_sum p M hM hp, mul_one]
  | zero => simp
  | add _ _ _ _ hx hy => simp [dotProduct_add, Finset.sum_add_distrib, mul_add, hx, hy]
  | smul a w _ hw => simp [dotProduct_smul, hw, Finset.mul_sum, mul_left_comm]

theorem code_finrank_bound (hM : ∀ l x, M l x = if x ∈ l then 1 else 0) (hp : p ∣ pp.order) :
    2 * Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range M)) ≤
      Fintype.card P + 1 := by
  classical
  let U : Matrix L (Option P) (ZMod p) := fun l i ↦ i.elim 1 (M l)
  let V : Matrix (Option P) L (ZMod p) := fun i l ↦ i.elim (-1) (M l)
  have hUV : U * V = 0 := by
    ext l m
    have h := row_gram p M hM hp l m
    change (∑ x : P, M l x * M m x) = 1 at h
    change (∑ i : Option P, U l i * V i m) = 0
    simp [U, V, Fintype.sum_option, h]
  have hu : M.rank ≤ U.rank := U.rank_submatrix_le id some
  have hv : M.transpose.rank ≤ V.rank := V.rank_submatrix_le some id
  rw [Matrix.rank_transpose] at hv
  have ht := Matrix.rank_add_rank_le_card_of_mul_eq_zero hUV
  rw [Fintype.card_option] at ht
  have h : 2 * M.rank ≤ Fintype.card P + 1 := by omega
  rwa [Matrix.rank_eq_finrank_span_row] at h

theorem line_recognition [DecidableEq P] (hM : ∀ l x, M l x = if x ∈ l then 1 else 0) (hp : p ∣ pp.order)
    (block : ∀ S : Finset P, S.card = pp.order + 1 →
      (∀ l : L, ∃ x ∈ S, x ∈ l) → ∃ l : L, ∀ x : P, x ∈ S ↔ x ∈ l)
    (S : Finset P) (hcard : S.card = pp.order + 1) :
    (fun x ↦ if x ∈ S then (1 : ZMod p) else 0) ∈ Submodule.span (ZMod p) (Set.range M) ↔
      ∃ l : L, ∀ x : P, x ∈ S ↔ x ∈ l := by
  classical
  constructor
  · intro hS
    apply block S hcard
    intro l
    by_contra! hn
    have heq := line_dot_sum p M hM hp hS l
    have hzero : dotProduct (fun x ↦ if x ∈ S then (1 : ZMod p) else 0) (M l) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      by_cases hx : x ∈ S
      · simp [hM, hx, hn x hx]
      · simp [hx]
    have hsum : (∑ x : P, if x ∈ S then (1 : ZMod p) else 0) = 1 := by
      simp [hcard, (ZMod.natCast_eq_zero_iff _ _).mpr hp]
    exact zero_ne_one (hzero.symm.trans (heq.trans hsum))
  · rintro ⟨l, h⟩
    apply Submodule.subset_span
    exact ⟨l, funext fun x => by simp [hM, h]⟩

end PlaneCodeHelpers

/-
The cyclic perfect difference set formulation and its conjectural prime-power
conclusion are discussed in Sarah Peluse, *An asymptotic version of the prime
power conjecture for perfect difference sets*, https://arxiv.org/abs/2003.04929.
The incidence-to-differences implication below also works for abelian labels.
-/

namespace PlaneSinger

open Configuration

/-- The lines of an abelian development are all translates of one set. The
unique line through two prescribed points supplies their unique difference
representation, with line size determined by the order of the plane. -/
theorem difference_set_of_development
    {P L A : Type*} [Membership P L] [Fintype P] [Fintype L]
    [ProjectivePlane P L] [AddCommGroup A] (e : P ≃ A) (f : L ≃ A)
    (D : Finset A) (inc : ∀ (x : P) (l : L), x ∈ l ↔ e x - f l ∈ D) :
    D.card = ProjectivePlane.order P L + 1 ∧
      ∀ g : A, g ≠ 0 → ∃! ab : A × A, ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1 - ab.2 = g := by
  classical
  constructor
  · let l := f.symm 0
    let E : {x : P // x ∈ l} ≃ D := e.subtypeEquiv (fun x => by
      simpa [l] using inc x l)
    have card := Fintype.card_congr E
    rw [Fintype.card_coe] at card
    rw [← card, ← Nat.card_eq_fintype_card]
    exact ProjectivePlane.pointCount_eq P l
  · intro g hg
    let p := e.symm g
    let q := e.symm 0
    have pq : p ≠ q := fun h => hg (e.symm.injective h)
    obtain ⟨l, ⟨pl, ql⟩, only⟩ := HasLines.existsUnique_line P L p q pq
    have left_mem : g - f l ∈ D := by simpa [p] using (inc p l).mp pl
    have right_mem : -f l ∈ D := by simpa [q] using (inc q l).mp ql
    refine ⟨(g - f l, -f l), ⟨left_mem, right_mem, by simp⟩, ?_⟩
    rintro ⟨u, v⟩ ⟨hu, hv, huv⟩
    change u - v = g at huv
    let m := f.symm (-v)
    have fm : f m = -v := f.apply_symm_apply _
    have pm : p ∈ m := (inc p m).mpr (by simpa [p, fm, ← huv] using hu)
    have qm : q ∈ m := (inc q m).mpr (by simpa [q, fm] using hv)
    have eq_line : m = l := only m ⟨pm, qm⟩
    have fl : f l = -v := eq_line ▸ fm
    apply Prod.ext
    · change u = g - f l
      simp [fl, ← huv]
    · change v = -f l
      simp [fl]

end PlaneSinger

namespace PlaneCyclic
open Finset

/-- The translate of a perfect difference set meets the original in exactly one
point unless the translation is zero. Inclusion-exclusion now counts ordered
differences of the complementary set. -/
theorem complement_overlap {A : Type*} [Fintype A] [DecidableEq A] [AddCommGroup A]
    (n : ℕ) (D : Finset A) (hA : Fintype.card A = n^2+n+1) (hD : D.card = n+1)
    (huniq : ∀ g : A, g ≠ 0 → ∃! ab : A × A, ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1-ab.2=g)
    (g : A) :
    (Dᶜ.filter (fun x => x-g ∈ Dᶜ)).card = if g = 0 then n^2 else n^2-n := by
  classical
  by_cases hg : g = 0
  · subst g
    have eq : Dᶜ.filter (fun x => x-0 ∈ Dᶜ) = Dᶜ := by ext x; simp
    rw [eq, card_compl, hA, hD, if_pos rfl]
    omega
  rw [if_neg hg]
  let T := D.map (Equiv.addRight g).toEmbedding
  have memT (x : A) : x ∈ T ↔ x-g ∈ D := by
    simp [T, Finset.mem_map_equiv, sub_eq_add_neg]
  have Tcard : T.card = n+1 := by simpa [T] using hD
  obtain ⟨⟨u,v⟩, ⟨hu,hv,huv⟩, only⟩ := huniq g hg
  change u-v=g at huv
  have one : (D ∩ T).card=1 := by
    apply card_eq_one.mpr
    refine ⟨u, ?_⟩
    ext x
    rw [mem_inter, memT, mem_singleton]
    constructor
    · rintro ⟨hx, hx'⟩
      have h := only (x,x-g) ⟨hx,hx',by dsimp; abel⟩
      exact congrArg Prod.fst h
    · rintro rfl
      exact ⟨hu, (show x-g=v by rw [←huv]; abel) ▸ hv⟩
  have compl_eq : Dᶜ.filter (fun x => x-g ∈ Dᶜ) = (D ∪ T)ᶜ := by
    ext x
    simp [memT]
  rw [compl_eq, card_compl, hA]
  have eq := card_union_add_card_inter D T
  rw [one,hD,Tcard] at eq
  omega

/-- The coefficient at g of the group-algebra autocorrelation is the number
of ordered pairs of elements of B with difference g. -/
theorem autocorrelation_coeff {A R : Type*} [AddCommGroup A] [DecidableEq A] [Semiring R]
    (B : Finset A) (g : A) :
    (((∑ a ∈ B, AddMonoidAlgebra.single a (1:R)) *
      (∑ b ∈ B, AddMonoidAlgebra.single (-b) (1:R))).coeff g) =
        ((B.filter (fun a => a-g ∈ B)).card : R) := by
  classical
  simp only [Finset.sum_mul, Finset.mul_sum, AddMonoidAlgebra.single_mul_single, one_mul,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  have iff (a b : A) : a + -b = g ↔ b = a-g := by
    constructor <;> intro h
    · rw [←h]; abel
    · rw [h]; abel
  rw [Finset.sum_comm]
  simp_rw [iff]
  simp only [Finset.sum_ite_eq', Finset.sum_boole]

theorem complement_autocorrelation_zero {A : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup A] (n p : ℕ) (hp : p ∣ n) (D : Finset A)
    (hA : Fintype.card A = n^2+n+1) (hD : D.card = n+1)
    (huniq : ∀ g : A, g ≠ 0 → ∃! ab : A × A, ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1-ab.2=g) :
    (∑ a ∈ Dᶜ, AddMonoidAlgebra.single a (1 : ZMod p)) *
    (∑ b ∈ Dᶜ, AddMonoidAlgebra.single (-b) (1 : ZMod p)) = 0 := by
  classical
  apply AddMonoidAlgebra.ext
  ext g
  change _ = (0 : ZMod p)
  rw [autocorrelation_coeff, complement_overlap n D hA hD huniq, ZMod.natCast_eq_zero_iff]
  have hpow : p ∣ n^2 := by rw [pow_two]; exact dvd_mul_of_dvd_left hp n
  split_ifs
  · exact hpow
  · exact Nat.dvd_sub hpow hp

end PlaneCyclic

namespace PlaneCyclicFrobenius

open AddMonoidAlgebra

/-- Inversion of the cyclic exponents is a Frobenius power when p^j = -1 mod v. -/
theorem twist {p v j : ℕ} [Fact p.Prime] (hm : (p : ZMod v)^j = -1)
    {ι : Type*} (B : Finset ι) (g : ι → ZMod v) :
    (∑ a ∈ B, single (g a) (1 : ZMod p)) ^ (p^j) =
      ∑ a ∈ B, single (-g a) (1 : ZMod p) := by
  let : CharP (AddMonoidAlgebra (ZMod p) (ZMod v)) p :=
    ⟨fun n ↦ by rw [natCast_def, single_eq_zero, ZMod.natCast_eq_zero_iff]⟩
  rw [sum_pow_char_pow p j]
  simp [single_pow, nsmul_eq_mul, hm]

theorem zero_of_reciprocal_powers {R : Type*} [CommRing R] {X Y : R} {q : ℕ}
    (hq : 1 < q) (hX : X^q = Y) (hY : Y^q = X) (hXY : X*Y = 0) : X = 0 := by
  have h : X^(q+1) = 0 := by rw [pow_succ', hX, hXY]
  have hle : q+1 ≤ q*q := by nlinarith
  calc
    X = X^(q*q) := by rw [pow_mul, hX, hY]
    _ = 0 := by
      rw [← Nat.add_sub_of_le hle, pow_add, h, zero_mul]

theorem nonempty_obstruction {p v j : ℕ} [Fact p.Prime] (hm : (p : ZMod v)^j = -1)
    (hq : 1 < p^j) {B : Finset (ZMod v)} (hB : B.Nonempty)
    (hzero : (∑ a ∈ B, single a (1 : ZMod p)) * (∑ a ∈ B, single (-a) (1 : ZMod p)) = 0) :
    False := by
  classical
  have h1 := twist hm B id
  have h2 := twist hm B (fun x ↦ -x)
  simp only [id_eq] at h1
  simp only [neg_neg] at h2
  have hz := zero_of_reciprocal_powers hq h1 h2 hzero
  obtain ⟨a,ha⟩ := hB
  have h := congrArg (fun w : AddMonoidAlgebra (ZMod p) (ZMod v) ↦ w.coeff a) hz
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply, ha] at h

end PlaneCyclicFrobenius

namespace PlaneCyclic

theorem sieve (n : ℕ) (hn : 1 < n) (D : Finset (ZMod (n^2+n+1))) (hD : D.card = n+1)
    (huniq : ∀ g : ZMod (n^2+n+1), g ≠ 0 →
      ∃! ab : ZMod (n^2+n+1) × ZMod (n^2+n+1),
        ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1-ab.2=g)
    (p : ℕ) (hprime : p.Prime) (hp : p ∣ n) (j : ℕ) (hj : 0 < j) :
    (p : ZMod (n^2+n+1))^j ≠ -1 := by
  classical
  let : Fact p.Prime := ⟨hprime⟩
  intro hm
  have hA := ZMod.card (n^2+n+1)
  have hn2 : 0 < n^2 := by positivity
  have hB : Dᶜ.Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_compl, hA, hD]
    omega
  have hq : 1 < p^j := Nat.one_lt_pow hj.ne' hprime.one_lt
  exact PlaneCyclicFrobenius.nonempty_obstruction hm hq hB
    (complement_autocorrelation_zero n p hp D hA hD huniq)

theorem no_order_twelve_cyclic (D : Finset (ZMod 157)) (hD : D.card = 13)
    (huniq : ∀ g : ZMod 157, g ≠ 0 → ∃! ab : ZMod 157 × ZMod 157,
      ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1-ab.2=g) : False := by
  exact sieve 12 (by decide) D hD huniq 2 (by decide) (by decide) 26 (by decide) (by decide)

end PlaneCyclic

namespace PlaneSpread

/-- In an abelian group covered by subgroups intersecting only at zero, two distinct
components with a common prime divisor force the whole group to have exponent dividing it. -/
theorem prime_nsmul_eq_zero_of_spread
    {G ι : Type*} [AddCommGroup G] [Finite G] {p : ℕ} [Fact p.Prime]
    (H : ι → AddSubgroup G)
    (cover : ∀ x : G, ∃ i, x ∈ H i)
    (unique : ∀ {i j : ι} {x : G}, x ≠ 0 → x ∈ H i → x ∈ H j → i = j)
    {a b : ι} (hab : a ≠ b) (ha : p ∣ Nat.card (H a)) (hb : p ∣ Nat.card (H b))
    (x : G) : p • x = 0 := by
  obtain ⟨i, hi⟩ := cover x
  have other : ∃ j, i ≠ j ∧ p ∣ Nat.card (H j) := by
    by_cases h : i = a
    · exact ⟨b, h ▸ hab, hb⟩
    · exact ⟨a, h, ha⟩
  obtain ⟨j, hij, hj⟩ := other
  obtain ⟨y, hy⟩ := exists_prime_addOrderOf_dvd_card' (G := H j) p hj
  have order_y : addOrderOf (y : G) = p := (AddSubgroup.addOrderOf_coe y).trans hy
  have y_ne : (y : G) ≠ 0 := by
    intro h
    rw [h, addOrderOf_zero] at order_y
    exact (Fact.out : p.Prime).ne_one order_y.symm
  have py : p • (y : G) = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (order_y ▸ dvd_refl p)
  obtain ⟨k, hk⟩ := cover (x + y)
  by_contra hx
  have hpx : p • x ∈ H k := by
    simpa only [nsmul_add, py, add_zero] using (H k).nsmul_mem hk p
  have hik := unique hx ((H i).nsmul_mem hi p) hpx
  subst k
  have hyi : (y : G) ∈ H i := by simpa using (H i).sub_mem hk hi
  exact hij (unique y_ne hyi y.property)

/-- An abelian spread with at least two equal-size components of order at least two
has prime-power component order. The other components may even have a different size. -/
theorem primePower_of_spread
    {G ι : Type*} [AddCommGroup G] [Finite G] {n : ℕ} (hn : 2 ≤ n)
    (H : ι → AddSubgroup G)
    (cover : ∀ x : G, ∃ i, x ∈ H i)
    (unique : ∀ {i j : ι} {x : G}, x ≠ 0 → x ∈ H i → x ∈ H j → i = j)
    {a b : ι} (hab : a ≠ b) (ha : Nat.card (H a) = n) (hb : Nat.card (H b) = n) :
    IsPrimePow n := by
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  let : Fact p.Prime := ⟨hp⟩
  have hpn : p ∣ n := Nat.minFac_dvd n
  apply isPrimePow_iff_unique_prime_dvd.mpr
  refine ⟨p, ⟨hp, hpn⟩, ?_⟩
  rintro q ⟨hq, hqn⟩
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨y, hy⟩ := exists_prime_addOrderOf_dvd_card' (G := H a) q (ha ▸ hqn)
  have hx := prime_nsmul_eq_zero_of_spread H cover unique hab (ha ▸ hpn) (hb ▸ hpn) (y : G)
  have hqp := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx
  rw [AddSubgroup.addOrderOf_coe, hy] at hqp
  exact (Nat.dvd_prime hp).mp hqp |>.resolve_left hq.ne_one

open Configuration

/-- An affine chart labelled by a finite abelian group in which each group translation
takes every affine line into a line with the same point at infinity has prime-power order. -/
theorem primePower_of_translation_chart
    {P L G : Type*} [Membership P L] [Fintype P] [Fintype L] [pp : ProjectivePlane P L]
    [AddCommGroup G] [Finite G] (horizon : L) (e : G ≃ {p : P // p ∉ horizon})
    (translate : ∀ (g : G) (l : L) (d : P), d ∈ horizon → d ∈ l →
      ∃ m : L, d ∈ m ∧ ∀ x : G, (e x).val ∈ l → (e (x + g)).val ∈ m) :
    IsPrimePow (ProjectivePlane.order P L) := by
  classical
  let O := (e 0).val
  let Pencil := {l : L // O ∈ l}
  have Oh : O ∉ horizon := (e 0).property
  have not_horizon (l : Pencil) : l.val ≠ horizon := fun t => Oh (t ▸ l.property)
  have infinity (l : Pencil) := HasPoints.existsUnique_point P L l.val horizon (not_horizon l)
  let H (l : Pencil) : AddSubgroup G := AddSubgroup.ofSub
    {x : G | (e x).val ∈ l.val} ⟨0, l.property⟩ (by
      intro x hx y hy
      obtain ⟨d, ⟨dl, dh⟩, _⟩ := infinity l
      obtain ⟨m, dm, hm⟩ := translate (-y) l d dh dl
      have Om : O ∈ m := by simpa [O] using hm y hy
      have apart : O ≠ d := fun h => Oh (h ▸ dh)
      have same := (Nondegenerate.eq_or_eq l.property dl Om dm).resolve_left apart
      exact same ▸ hm x hx)
  have pencil_size : Fintype.card Pencil = ProjectivePlane.order P L + 1 := by
    simpa [Pencil, lineCount, Nat.card_eq_fintype_card] using ProjectivePlane.lineCount_eq L O
  have hn := ProjectivePlane.one_lt_order P L
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (α := Pencil) (by omega)
  have cover (x : G) : ∃ l, x ∈ H l := by
    by_cases hx : (e x).val = O
    · exact ⟨a, show (e x).val ∈ a.val from (congrArg (· ∈ a.val) hx).mpr a.property⟩
    · exact ⟨⟨HasLines.mkLine (L := L) hx, (HasLines.mkLine_ax (L := L) hx).2⟩,
        (HasLines.mkLine_ax (L := L) hx).1⟩
  have unique {i j : Pencil} {x : G} (hx : x ≠ 0) (hi : x ∈ H i) (hj : x ∈ H j) : i = j := by
    have apart : (e x).val ≠ O := fun t => hx (e.injective (Subtype.ext t))
    change (e x).val ∈ i.val at hi
    change (e x).val ∈ j.val at hj
    exact Subtype.ext ((Nondegenerate.eq_or_eq hi i.property hj j.property).resolve_left apart)
  have card (l : Pencil) : Nat.card (H l) = ProjectivePlane.order P L := by
    obtain ⟨d, ⟨dl, dh⟩, only⟩ := infinity l
    let d' : {p : P // p ∈ l.val} := ⟨d, dl⟩
    let E : (H l) ≃ {q : {p : P // p ∈ l.val} // q ≠ d'} :=
      { toFun := fun x => ⟨⟨(e x.val).val, x.property⟩,
            by
              intro t
              apply (e x.val).property
              have ht : (e x.val).val = d := congrArg Subtype.val t
              exact ht ▸ dh⟩
        invFun := fun q =>
          let z : {p : P // p ∉ horizon} := ⟨q.val.val, fun h => q.property
            (Subtype.ext (only _ ⟨q.val.property, h⟩))⟩
          ⟨e.symm z, by
            change (e (e.symm z)).val ∈ l.val
            simpa using q.val.property⟩
        left_inv := by intro x; apply Subtype.ext; exact e.symm_apply_apply _
        right_inv := by intro q; apply Subtype.ext; apply Subtype.ext; simp }
    rw [Nat.card_congr E, Nat.card_eq_fintype_card, Fintype.card_subtype_compl (· = d'),
      Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card]
    change pointCount P l.val - 1 = _
    rw [ProjectivePlane.pointCount_eq P l.val]
    omega
  exact primePower_of_spread hn H cover @unique hab (card a) (card b)

end PlaneSpread

theorem primePower_of_support_chart
    {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    (pp : Configuration.ProjectivePlane P L)
    {Q : Finset P → Prop} (fromLines : L ≃ {s : Finset P // Q s})
    (visits : ∀ (l : L) (x : P), x ∈ (fromLines l).val ↔ x ∈ l)
    (h : {s : Finset P // Q s}) {G : Type*} [AddCommGroup G] [Finite G]
    (t : G ≃ {x : P // x ∉ h.val})
    (tr : ∀ (g : G) (b : {s : Finset P // Q s}) (d : P),
      d ∈ h.val → d ∈ b.val → ∃ c : {s : Finset P // Q s},
        d ∈ c.val ∧ ∀ x : G, (t x).val ∈ b.val → (t (x + g)).val ∈ c.val) :
    IsPrimePow pp.order := by
  let : Configuration.ProjectivePlane P L := pp
  let horizon := fromLines.symm h
  have hit (b : {s : Finset P // Q s}) (x : P) :
      x ∈ b.val ↔ x ∈ fromLines.symm b := by
    simpa using visits (fromLines.symm b) x
  let chart : G ≃ {x : P // x ∉ horizon} :=
    t.trans (Equiv.subtypeEquivRight (fun x => not_congr (hit h x)))
  apply PlaneSpread.primePower_of_translation_chart horizon chart
  intro g l d dh dl
  obtain ⟨c, dc, hc⟩ := tr g (fromLines l) d ((hit h d).mpr dh) ((visits l d).mpr dl)
  refine ⟨fromLines.symm c, (hit c d).mp dc, ?_⟩
  intro x hx
  exact (hit c _).mp (hc x ((visits l _).mpr hx))

namespace PlaneCyclicQuotient
open AddMonoidAlgebra

/-- Project an autocorrelation identity onto a cyclic quotient. At a
semiprimitive prime every fiber multiplicity then vanishes modulo p. -/
theorem fiber_zero {A : Type*} [AddCommGroup A] {p d j : ℕ} [Fact p.Prime]
    (f : A →+ ZMod d) (B : Finset A)
    (hxy : (∑ a ∈ B, single a (1 : ZMod p)) * (∑ a ∈ B, single (-a) (1 : ZMod p)) = 0)
    (hm : (p : ZMod d)^j = -1) (hq : 1 < p^j) (r : ZMod d) :
    p ∣ (B.filter (fun a ↦ f a = r)).card := by
  classical
  let F := mapDomainRingHom (ZMod p) f
  have hsingle (a : A) : F (single a (1 : ZMod p)) = single (f a) 1 := by
    change mapDomain f (single a (1 : ZMod p)) = _
    simp
  have h := congrArg F hxy
  rw [map_zero, map_mul, map_sum, map_sum] at h
  simp only [hsingle, map_neg] at h
  have hx := PlaneCyclicFrobenius.twist hm B f
  have hy := PlaneCyclicFrobenius.twist hm B (fun a ↦ -f a)
  simp only [neg_neg] at hy
  have hz := PlaneCyclicFrobenius.zero_of_reciprocal_powers hq hx hy h
  have hc := congrArg (fun w : AddMonoidAlgebra (ZMod p) (ZMod d) ↦ w.coeff r) hz
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simpa [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole] using hc

/-- A cyclic perfect difference set has complement counts divisible by p
on every residue class modulo any divisor d with p^j = -1 mod d. -/
theorem complement_fiber_sieve {n p d j : ℕ} [Fact p.Prime]
    (hp : p ∣ n) (hd : d ∣ n^2+n+1) (hj : 0 < j) (hm : (p : ZMod d)^j = -1)
    (D : Finset (ZMod (n^2+n+1))) (hD : D.card = n+1)
    (huniq : ∀ g : ZMod (n^2+n+1), g ≠ 0 →
      ∃! ab : ZMod (n^2+n+1) × ZMod (n^2+n+1),
        ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1-ab.2=g) (r : ZMod d) :
    p ∣ (Dᶜ.filter (fun a ↦ ZMod.castHom hd (ZMod d) a = r)).card := by
  apply fiber_zero (ZMod.castHom hd (ZMod d)).toAddMonoidHom Dᶜ _ hm _ r
  · exact PlaneCyclic.complement_autocorrelation_zero n p hp D (ZMod.card _) hD huniq
  · exact Nat.one_lt_pow hj.ne' (Fact.out : p.Prime).one_lt

end PlaneCyclicQuotient

namespace PerfectDifferenceQuotient

open Finset

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B]

omit [Fintype B] in
/-- Count the off-diagonal ordered pairs by their difference, within one quotient class. -/
theorem difference_fiber_card (D : Finset A) (f : A →+ B)
    (perfect : ∀ g : A, g ≠ 0 → ∃! ab : A × A,
      ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1 - ab.2 = g) (h : B) :
    (D.offDiag.filter (fun xy => f (xy.1 - xy.2) = h)).card =
      ((univ.filter (fun g : A => f g = h)).erase 0).card := by
  apply card_bij (fun xy _ => xy.1 - xy.2)
  · intro xy hxy
    obtain ⟨ho, hh⟩ := mem_filter.mp hxy
    exact mem_erase.mpr ⟨sub_ne_zero.mpr (mem_offDiag.mp ho).2.2, by simpa using hh⟩
  · intro uv huv xy hxy eq
    obtain ⟨hu, hv, hne⟩ := mem_offDiag.mp (mem_filter.mp huv).1
    obtain ⟨hx, hy, _⟩ := mem_offDiag.mp (mem_filter.mp hxy).1
    exact (perfect _ (sub_ne_zero.mpr hne)).unique ⟨hu, hv, rfl⟩ ⟨hx, hy, eq.symm⟩
  · intro g hg
    obtain ⟨hg0, hh⟩ := mem_erase.mp hg
    obtain ⟨xy, ⟨hx, hy, hd⟩, _⟩ := perfect g hg0
    refine ⟨xy, mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx, hy, ?_⟩, ?_⟩, hd⟩
    · exact sub_ne_zero.mp (hd ▸ hg0)
    · exact hd ▸ (mem_filter.mp hh).2

omit [Fintype A] [DecidableEq A] in
theorem fiber_sum (D : Finset A) (f : A →+ B) :
    (∑ i : B, (D.filter fun x => f x = i).card) = D.card :=
  (card_eq_sum_card_fiberwise (s := D) (t := univ) (fun _ _ => mem_univ _)).symm

/-- Ordered distinct pairs whose endpoints have equal quotient labels give exactly
the nonzero elements of the kernel. -/
theorem fiber_second_moment (D : Finset A) (f : A →+ B)
    (perfect : ∀ g : A, g ≠ 0 → ∃! ab : A × A,
      ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1 - ab.2 = g) :
    (∑ i : B, (D.filter fun x => f x = i).card * ((D.filter fun x => f x = i).card - 1))
      = Nat.card f.ker - 1 := by
  let pairs := D.offDiag.filter (fun xy => f (xy.1 - xy.2) = 0)
  have split := card_eq_sum_card_fiberwise (s := pairs) (t := univ)
    (f := fun xy : A × A => f xy.1) (fun _ _ => mem_univ _)
  have local_pairs (i : B) :
      pairs.filter (fun xy => f xy.1 = i) = (D.filter fun x => f x = i).offDiag := by
    ext xy
    simp only [pairs, mem_filter, mem_offDiag, map_sub, sub_eq_zero]
    grind
  simp_rw [local_pairs, offDiag_card, ← Nat.mul_sub_one] at split
  rw [← split, difference_fiber_card D f perfect]
  have hzero : (0 : A) ∈ univ.filter (fun x => f x = 0) := by simp
  rw [card_erase_of_mem hzero]
  apply congrArg (· - 1)
  change _ = Nat.card {x : A // f x = 0}
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The map from residues modulo v to residues modulo d has m elements in its
kernel when v = d*m. -/
theorem residue_kernel_card {v d m : ℕ} [NeZero v] [NeZero d] (hv : v = d * m)
    (dv : d ∣ v) :
    Nat.card (ZMod.castHom dv (ZMod d)).toAddMonoidHom.ker = m := by
  let f := (ZMod.castHom dv (ZMod d)).toAddMonoidHom
  have quot := QuotientAddGroup.quotientKerEquivOfSurjective f (ZMod.castHom_surjective dv)
  have h := f.ker.card_eq_card_quotient_mul_card_addSubgroup
  rw [Nat.card_congr quot.toEquiv, Nat.card_zmod, Nat.card_zmod] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne d)) (h.symm.trans hv)

/-- The first two integral equations on intersection numbers of a cyclic difference set. -/
theorem cyclic_counting {v d m n : ℕ} [NeZero v] [NeZero d] (hv : v = d * m)
    (dv : d ∣ v) (D : Finset (ZMod v)) (hd : D.card = n + 1)
    (perfect : ∀ g : ZMod v, g ≠ 0 → ∃! ab : ZMod v × ZMod v,
      ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1 - ab.2 = g) :
    let a (i : ZMod d) := (D.filter (fun x => ZMod.castHom dv (ZMod d) x = i)).card
    (∑ i, a i) = n + 1 ∧ (∑ i, a i * (a i - 1)) = m - 1 := by
  let f := (ZMod.castHom dv (ZMod d)).toAddMonoidHom
  exact ⟨(fiber_sum D f).trans hd,
    (fiber_second_moment D f perfect).trans (congrArg (· - 1) (residue_kernel_card hv dv))⟩

/-- For a nonzero quotient displacement, every element of the corresponding coset
has exactly one ordered representation. -/
theorem fiber_cross_correlation (D : Finset A) (f : A →+ B) (surj : Function.Surjective f)
    (perfect : ∀ g : A, g ≠ 0 → ∃! ab : A × A,
      ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1 - ab.2 = g) (h : B) (hh : h ≠ 0) :
    (∑ i : B, (D.filter fun x => f x = i).card * (D.filter fun x => f x = i - h).card)
      = Nat.card f.ker := by
  let pairs := D.offDiag.filter (fun xy => f (xy.1 - xy.2) = h)
  have split := card_eq_sum_card_fiberwise (s := pairs) (t := univ)
    (f := fun xy : A × A => f xy.1) (fun _ _ => mem_univ _)
  have local_pairs (i : B) :
      pairs.filter (fun xy => f xy.1 = i) =
        (D.filter fun x => f x = i) ×ˢ (D.filter fun y => f y = i - h) := by
    ext xy
    simp only [pairs, mem_filter, mem_product, mem_offDiag, map_sub]
    constructor
    · rintro ⟨⟨⟨hx, hy, _⟩, he⟩, hi⟩
      refine ⟨⟨hx, hi⟩, hy, ?_⟩
      rw [← hi, ← he]
      abel
    · rintro ⟨⟨hx, hi⟩, hy, hj⟩
      have he : f xy.1 - f xy.2 = h := by rw [hi, hj]; abel
      exact ⟨⟨⟨hx, hy, fun t => hh (he ▸ (t ▸ sub_self _))⟩, he⟩, hi⟩
  simp_rw [local_pairs, card_product] at split
  rw [← split, difference_fiber_card D f perfect]
  have hz : (0 : A) ∉ univ.filter (fun x => f x = h) := by simp [hh.symm]
  rw [erase_eq_of_notMem hz]
  calc
    _ = Nat.card {x : A // f x = h} := by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    _ = Nat.card f.ker := Nat.card_congr (AddMonoidHom.fiberEquivKerOfSurjective surj h)

/-- Full cyclic autocorrelation, including the diagonal. -/
theorem cyclic_autocorrelation {v d m n : ℕ} [NeZero v] [NeZero d] (hv : v = d * m)
    (dv : d ∣ v) (D : Finset (ZMod v)) (hd : D.card = n + 1)
    (perfect : ∀ g : ZMod v, g ≠ 0 → ∃! ab : ZMod v × ZMod v,
      ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1 - ab.2 = g) (h : ZMod d) :
    let a (i : ZMod d) := (D.filter (fun x => ZMod.castHom dv (ZMod d) x = i)).card
    (∑ i, a i * a (i - h)) = m + (if h = 0 then n else 0) := by
  let f := (ZMod.castHom dv (ZMod d)).toAddMonoidHom
  let a (i : ZMod d) := (D.filter (fun x => f x = i)).card
  change (∑ i, a i * a (i - h)) = _
  by_cases hh : h = 0
  · subst h
    simp only [sub_zero, ite_true, eq_self]
    obtain ⟨h₁, h₂⟩ := cyclic_counting hv dv D hd perfect
    change (∑ i, a i) = n + 1 at h₁
    change (∑ i, a i * (a i - 1)) = m - 1 at h₂
    have mul_self (x : ℕ) : x * x = x * (x - 1) + x := by
      cases x with
      | zero => rfl
      | succ x => simp [Nat.mul_succ]
    simp_rw [mul_self, sum_add_distrib, h₁, h₂]
    have hm : m ≠ 0 := by
      intro t
      exact NeZero.ne v (by simpa [t] using hv)
    omega
  · rw [if_neg hh, add_zero]
    exact (fiber_cross_correlation D f (ZMod.castHom_surjective dv) perfect h hh).trans
      (residue_kernel_card hv dv)

end PerfectDifferenceQuotient

namespace PlaneCyclicQuotient
open Finset

theorem residue_fiber_size {v d : ℕ} [NeZero v] [NeZero d] (hd : d ∣ v) (r : ZMod d) :
    (univ.filter (fun a : ZMod v ↦ ZMod.castHom hd (ZMod d) a = r)).card = v/d := by
  classical
  let f := (ZMod.castHom hd (ZMod d)).toAddMonoidHom
  let a (x : ZMod d) := (univ.filter (fun t : ZMod v ↦ f t = x)).card
  have hs : Function.Surjective f := ZMod.castHom_surjective hd
  have h (x : ZMod d) : a x = a r :=
    AddMonoidHom.card_fiber_eq_of_mem_range f (hs x) (hs r)
  have ht : v = ∑ x, a x := by
    simpa only [Finset.card_univ, ZMod.card] using
      (card_eq_sum_card_fiberwise (s := (univ : Finset (ZMod v))) (t := univ)
        (f:=f) (fun _ _ ↦ mem_univ _))
  have he : v = d * a r := ht.trans (by simpa [ZMod.card] using sum_const_nat (s:=univ) (fun x _ ↦ h x))
  change a r = v/d
  simpa [NeZero.pos d] using (congrArg (· / d) he).symm

theorem fiber_modEq {n p d j : ℕ} [Fact p.Prime]
    (hp : p ∣ n) (hd : d ∣ n^2+n+1) (hj : 0 < j) (hm : (p : ZMod d)^j = -1)
    (D : Finset (ZMod (n^2+n+1))) (hD : D.card = n+1)
    (huniq : ∀ g : ZMod (n^2+n+1), g ≠ 0 →
      ∃! ab : ZMod (n^2+n+1) × ZMod (n^2+n+1),
        ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1-ab.2=g) (r : ZMod d) :
    (D.filter (fun a ↦ ZMod.castHom hd (ZMod d) a = r)).card ≡ (n^2+n+1)/d [MOD p] := by
  classical
  let : NeZero d := ⟨by rintro rfl; simp at hd⟩
  let pred (x : ZMod (n^2+n+1)) := ZMod.castHom hd (ZMod d) x = r
  have hc := complement_fiber_sieve hp hd hj hm D hD huniq r
  have hs : (D.filter pred).card + (Dᶜ.filter pred).card = (n^2+n+1)/d := by
    rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_compl_right), ← filter_union]
    convert residue_fiber_size hd r using 1
    congr 1
    ext x
    simp [pred]
    constructor
    · intro hx; exact mem_filter.mpr ⟨mem_univ x, hx⟩
    · intro hx; exact (mem_filter.mp hx).2
  rw [← hs]
  change _ % p = ((D.filter pred).card + (Dᶜ.filter pred).card) % p
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hc, add_zero, Nat.mod_mod]

theorem fiber_bound {n p d j : ℕ} [Fact p.Prime]
    (hp : p ∣ n) (hd : d ∣ n^2+n+1) (hj : 0 < j) (hm : (p : ZMod d)^j = -1)
    (D : Finset (ZMod (n^2+n+1))) (hD : D.card = n+1)
    (huniq : ∀ g : ZMod (n^2+n+1), g ≠ 0 →
      ∃! ab : ZMod (n^2+n+1) × ZMod (n^2+n+1),
        ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1-ab.2=g) : d * (((n^2+n+1)/d) % p) ≤ n+1 := by
  classical
  let : NeZero d := ⟨by rintro rfl; simp at hd⟩
  let f := ZMod.castHom hd (ZMod d)
  let a (r : ZMod d) := (D.filter (fun x ↦ f x = r)).card
  have hmin (r : ZMod d) : ((n^2+n+1)/d) % p ≤ a r :=
    (fiber_modEq hp hd hj hm D hD huniq r).symm.le.trans (Nat.mod_le _ _)
  calc
    _ = ∑ _ : ZMod d, ((n^2+n+1)/d) % p := by simp [ZMod.card]
    _ ≤ ∑ r, a r := sum_le_sum (fun r _ ↦ hmin r)
    _ = n+1 := by
      rw [← hD]
      exact (card_eq_sum_card_fiberwise (s:=D) (t:=univ) (f:=f) (fun _ _ ↦ mem_univ _)).symm

theorem no_order_twenty_six_cyclic (D : Finset (ZMod 703)) (hD : D.card = 27)
    (huniq : ∀ g : ZMod 703, g ≠ 0 → ∃! ab : ZMod 703 × ZMod 703,
      ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1-ab.2=g) : False := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  have h := fiber_bound (n:=26) (p:=13) (d:=19) (j:=9) (by decide) (by decide) (by decide)
    (by decide) D hD huniq
  norm_num at h

end PlaneCyclicQuotient

namespace PlaneQuotientMoment
open Finset

/-- For occupancies all in the residue class r mod p, there is no integer
occupancy strictly between r and r+p. Summing (x-r)(x-r-p) ≥ 0 gives the bound. -/
theorem residue_moment {ι : Type*} [Fintype ι] (x : ι → ℕ) (p r : ℕ)
    (residue : ∀ i, x i ≡ r [MOD p]) :
    (2*r+p) * (∑ i, x i) ≤ (∑ i, x i^2) + Fintype.card ι * (r*(r+p)) := by
  have pointwise (i : ι) : (2*r+p) * x i ≤ x i^2 + r*(r+p) := by
    by_cases h : x i ≤ r
    · obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le h
      rw [hz]
      nlinarith [Nat.zero_le (z*(z+p))]
    · have h' := (residue i).symm.add_le_of_lt (Nat.lt_of_not_ge h)
      obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le h'
      rw [hz]
      nlinarith [Nat.zero_le (z*(z+p))]
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i, (x i^2 + r*(r+p)) :=
      sum_le_sum (fun i (_ : i ∈ (univ : Finset ι)) => pointwise i)
    _ = _ := by rw [sum_add_distrib]; simp

/-- A second-moment obstruction for a cyclic planar difference set on any cyclic
quotient with a self-conjugate prime. The baseline r can be any representative
of the coset-size residue, including one above the smallest fiber size. -/
theorem cyclic_moment {n p d j m r : ℕ} [Fact p.Prime] [NeZero d]
    (hp : p ∣ n) (hv : n^2+n+1=d*m) (hj : 0 < j) (hw : (p : ZMod d)^j = -1)
    (hr : m ≡ r [MOD p]) (D : Finset (ZMod (n^2+n+1))) (hD : D.card = n+1)
    (perfect : ∀ g : ZMod (n^2+n+1), g ≠ 0 →
      ∃! ab : ZMod (n^2+n+1) × ZMod (n^2+n+1),
        ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1-ab.2=g) :
    (2*r+p)*(n+1) ≤ m+n+d*(r*(r+p)) := by
  classical
  let _ : NeZero (n^2+n+1) := ⟨by omega⟩
  have hd : d ∣ n^2+n+1 := ⟨m,hv⟩
  let x (i : ZMod d) := (D.filter (fun a => ZMod.castHom hd (ZMod d) a = i)).card
  have mod (i : ZMod d) : x i ≡ r [MOD p] := by
    have hi := PlaneCyclicQuotient.fiber_modEq hp hd hj hw D hD perfect i
    rw [show (n^2+n+1)/d=m by rw [hv, Nat.mul_div_cancel_left _ (NeZero.pos d)]] at hi
    exact hi.trans hr
  have sum : (∑ i, x i) = n+1 := (PerfectDifferenceQuotient.cyclic_counting hv hd D hD perfect).1
  have square : (∑ i, x i^2) = m+n := by
    simpa only [x, sub_zero, eq_self, ite_true, pow_two] using
      (PerfectDifferenceQuotient.cyclic_autocorrelation hv hd D hD perfect (0 : ZMod d))
  have h := residue_moment x p r mod
  rwa [sum,square,ZMod.card] at h

/-- The quotient of size 31 detects a contradiction at order 242:
the fiber cardinalities all equal 5 modulo 11, with sum 243 and square sum 2139. -/
theorem no_order_242 (D : Finset (ZMod 58807)) (hD : D.card = 243)
    (perfect : ∀ g : ZMod 58807, g ≠ 0 → ∃! ab : ZMod 58807 × ZMod 58807,
      ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1-ab.2=g) : False := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  have h := cyclic_moment (n:=242) (p:=11) (d:=31) (j:=15) (m:=1897) (r:=5)
    (by decide) (by decide) (by decide) (by decide) (by decide) D hD perfect
  norm_num at h

/-- The shifted representative 22 gives a strict obstruction even though the
inequality at the least representative 9 passes, for this quotient of size 133. -/
theorem no_order_3887 (D : Finset (ZMod 15112657)) (hD : D.card = 3888)
    (perfect : ∀ g : ZMod 15112657, g ≠ 0 → ∃! ab : ZMod 15112657 × ZMod 15112657,
      ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1-ab.2=g) : False := by
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  have h := cyclic_moment (n:=3887) (p:=13) (d:=133) (j:=9) (m:=113629) (r:=22)
    (by decide) (by decide) (by decide) (by decide) (by decide) D hD perfect
  norm_num at h

end PlaneQuotientMoment

namespace PlaneCyclicDescent
open AddMonoidAlgebra Finset

/-- Autocorrelation as the coefficient of the product with the reversed profile. -/
theorem profile_product {A R : Type*} [AddCommGroup A] [Fintype A] [Semiring R]
    (f : A → R) (h : A) :
    (((∑ a : A, single a (f a)) * (∑ b : A, single (-b) (f b))).coeff h) =
      ∑ a : A, f a * f (a-h) := by
  classical
  simp only [sum_mul, mul_sum, single_mul_single, coeff_sum, Finsupp.finsetSum_apply,
    coeff_single, Finsupp.single_apply]
  have iff (a b : A) : a + -b = h ↔ b = a-h := by
    constructor <;> intro e
    · rw [← e]; abel
    · rw [e]; abel
  rw [sum_comm]
  simp_rw [iff]
  simp

theorem weighted_twist {p d j : ℕ} [Fact p.Prime] (hm : (p : ZMod d)^j = -1)
    {ι : Type*} [Fintype ι] (g : ι → ZMod d) (f : ι → ZMod p) :
    (∑ a, single (g a) (f a))^(p^j) = ∑ a, single (-g a) (f a) := by
  let : CharP (AddMonoidAlgebra (ZMod p) (ZMod d)) p :=
    ⟨fun n ↦ by rw [natCast_def, single_eq_zero, ZMod.natCast_eq_zero_iff]⟩
  rw [sum_pow_char_pow p j]
  simp [single_pow, nsmul_eq_mul, hm, ZMod.pow_card_pow]

theorem profile_divisible {p d j : ℕ} [NeZero d] [Fact p.Prime]
    (hj : 0 < j) (hm : (p : ZMod d)^j = -1) (X : ZMod d → ℤ)
    (hc : ∀ h, (p : ℤ) ∣ ∑ a, X a * X (a-h)) (a : ZMod d) : (p : ℤ) ∣ X a := by
  classical
  let f (a : ZMod d) : ZMod p := X a
  have hz : (∑ a, single a (f a)) * (∑ b, single (-b) (f b)) = 0 := by
    apply AddMonoidAlgebra.ext
    ext h
    rw [profile_product]
    have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hc h)
    simpa [f] using he
  have h1 := weighted_twist hm id f
  have h2 := weighted_twist hm (fun a : ZMod d ↦ -a) f
  simp only [id_eq] at h1
  simp only [neg_neg] at h2
  have hw := PlaneCyclicFrobenius.zero_of_reciprocal_powers
    (Nat.one_lt_pow hj.ne' (Fact.out : p.Prime).one_lt) h1 h2 hz
  have ha := congrArg (fun w : AddMonoidAlgebra (ZMod p) (ZMod d) ↦ w.coeff a) hw
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  simpa [f, Finsupp.finsetSum_apply, Finsupp.single_apply] using ha

/-- At a semiprimitive prime, a primitive multiple of an integral cyclic
autocorrelation has even prime multiplicity. -/
theorem even_multiplicity {d n p j : ℕ} [NeZero d] [Fact p.Prime] (hn : 0 < n)
    (hj : 0 < j) (hm : (p : ZMod d)^j = -1) (X G : ZMod d → ℤ)
    (hG : ∃ a b, G a - G b = 1)
    (hXX : ∀ h, ∑ a : ZMod d, X a * X (a-h) = (n:ℤ)*G h) : Even (n.factorization p) := by
  classical
  have pp : p.Prime := Fact.out
  induction n using Nat.strong_induction_on generalizing X with
  | h n ih =>
    by_cases hpn : p ∣ n
    · have hc (t : ZMod d) : (p : ℤ) ∣ ∑ a, X a * X (a-t) := by
        rw [hXX]
        exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpn) _
      choose Y hY using profile_divisible hj hm X hc
      have hYsum (t : ZMod d) :
          (n : ℤ)*G t = (p:ℤ)^2 * ∑ a, Y a * Y (a-t) := by
        rw [← hXX, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [hY a, hY (a-t)]
        ring
      obtain ⟨a,b,hab⟩ := hG
      have hd (t : ZMod d) : (p : ℤ)^2 ∣ (n:ℤ)*G t := ⟨_, hYsum t⟩
      have hsub := dvd_sub (hd a) (hd b)
      rw [← mul_sub, hab, mul_one] at hsub
      have hsq : p^2 ∣ n := by exact_mod_cast hsub
      obtain ⟨k,hk⟩ := hsq
      have hkpos : 0 < k := by
        by_contra! hk0
        have : k = 0 := by omega
        simp [this] at hk
        omega
      have hpow : 1 < p^2 := Nat.one_lt_pow (by decide) pp.one_lt
      have hlt : k < n := by
        rw [hk]
        simpa using Nat.mul_lt_mul_of_pos_right hpow hkpos
      have hy (t : ZMod d) : ∑ a, Y a * Y (a-t) = (k:ℤ)*G t := by
        have eq := hYsum t
        rw [hk, Nat.cast_mul, Nat.cast_pow, mul_assoc] at eq
        exact (mul_left_cancel₀ (pow_ne_zero 2 (by exact_mod_cast pp.ne_zero)) eq).symm
      have hke := ih k hlt hkpos Y hy
      rw [hk, Nat.factorization_mul (pow_ne_zero 2 pp.ne_zero) hkpos.ne', pp.factorization_pow]
      simpa using even_two.add hke
    · simp [Nat.factorization_eq_zero_of_not_dvd hpn]

end PlaneCyclicDescent

namespace PlaneCyclicQuotient
open Finset

/-- Centering the quotient profile by the full fiber size factors its integer
autocorrelation as the plane order times a profile with a primitive difference. -/
theorem complement_profile {n d m : ℕ} [NeZero d]
    (hv : n^2+n+1 = d*m) (hd : d ∣ n^2+n+1)
    (D : Finset (ZMod (n^2+n+1))) (hD : D.card = n+1)
    (perfect : ∀ g : ZMod (n^2+n+1), g ≠ 0 →
      ∃! ab : ZMod (n^2+n+1) × ZMod (n^2+n+1),
        ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1-ab.2=g) :
    ∃ X : ZMod d → ℤ, ∀ h : ZMod d, (∑ i, X i * X (i-h)) =
      (n : ℤ) * ((m : ℤ) * (n-1) + (if h=0 then 1 else 0)) := by
  classical
  let f := (ZMod.castHom hd (ZMod d)).toAddMonoidHom
  let a (i : ZMod d) : ℤ := (D.filter (fun x => f x=i)).card
  refine ⟨fun i => (m : ℤ) - a i, ?_⟩
  intro h
  have sum_a : (∑ i, a i) = (n : ℤ)+1 := by
    have e := (PerfectDifferenceQuotient.fiber_sum D f).trans hD
    dsimp only [a]
    exact_mod_cast e
  have translated : (∑ i, a (i-h)) = (n : ℤ)+1 := by
    simpa [sub_eq_add_neg] using (Equiv.sum_comp (Equiv.addRight (-h)) a).trans sum_a
  have corr : (∑ i, a i * a (i-h)) = (m : ℤ) + (if h=0 then (n : ℤ) else 0) := by
    have e := PerfectDifferenceQuotient.cyclic_autocorrelation hv hd D hD perfect h
    dsimp only at e
    dsimp only [a, f]
    split_ifs at * <;> exact_mod_cast e
  have expand (i : ZMod d) : ((m:ℤ)-a i)*(m-a (i-h)) =
      (m:ℤ)*m - m*a i - m*a (i-h) + a i*a (i-h) := by ring
  simp_rw [expand, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_a, translated, corr]
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  have dv : (n:ℤ)^2+n+1 = d*m := by exact_mod_cast hv
  split_ifs <;> linear_combination -(m:ℤ) * dv

end PlaneCyclicQuotient

namespace PlaneCyclicQuotient

/-- A prime self-conjugate modulo any nontrivial divisor of the group order
has even valuation in the order of a cyclic plane. -/
theorem even_of_quotient {n p d j m : ℕ} [Fact p.Prime] (hn : 0<n) (hd : 1<d)
    (hv : n^2+n+1=d*m) (hj : 0<j) (hm : (p : ZMod d)^j = -1)
    (D : Finset (ZMod (n^2+n+1))) (hD : D.card=n+1)
    (perfect : ∀ g : ZMod (n^2+n+1), g ≠ 0 →
      ∃! ab : ZMod (n^2+n+1) × ZMod (n^2+n+1),
        ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1-ab.2=g) : Even (n.factorization p) := by
  let : NeZero d := ⟨by omega⟩
  let : Fact (1 < d) := ⟨hd⟩
  obtain ⟨X,hX⟩ := complement_profile hv ⟨m,hv⟩ D hD perfect
  let G (h : ZMod d) : ℤ := (m : ℤ) * (n-1) + (if h=0 then 1 else 0)
  have primitive : ∃ a b, G a - G b = 1 := ⟨0,1, by simp [G]⟩
  exact PlaneCyclicDescent.even_multiplicity hn hj hm X G primitive hX

/-- At order 250, the prime 2 is self-conjugate modulo 3 and has odd valuation. -/
theorem no_order_250_cyclic (D : Finset (ZMod 62751)) (hD : D.card=251)
    (perfect : ∀ g : ZMod 62751, g ≠ 0 → ∃! ab : ZMod 62751 × ZMod 62751,
      ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1-ab.2=g) : False := by
  have even := even_of_quotient (n:=250) (p:=2) (d:=3) (m:=20917) (j:=1)
    (by decide) (by decide) (by decide) (by decide) (by decide) D hD perfect
  have v : (250 : ℕ).factorization 2 = 1 := by
    rw [show 250 = 2 * 125 by decide, Nat.factorization_mul (by decide) (by decide)]
    simp [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 125), Nat.prime_two.factorization_self]
  rw [v] at even
  exact (by decide : ¬ Even (1 : ℕ)) even

end PlaneCyclicQuotient

namespace PlaneCollineation

open Configuration

private theorem incidence_pow {P L : Type*} [Membership P L]
    (e : Equiv.Perm P) (t : Equiv.Perm L)
    (inc : ∀ (x : P) (l : L), x ∈ l ↔ e x ∈ t l) (k : ℕ) (x : P) (l : L) :
    x ∈ l ↔ (e ^ k) x ∈ (t ^ k) l := by
  induction k with
  | zero => simp
  | succ k ih =>
    simpa only [pow_succ', Equiv.Perm.mul_apply] using (ih.trans (inc _ _))

private theorem line_power_eq_one {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    (pp : ProjectivePlane P L) (e : Equiv.Perm P) (t : Equiv.Perm L)
    (inc : ∀ (x : P) (l : L), x ∈ l ↔ e x ∈ t l) (p : ℕ) (hep : e^p=1) :
    t^p=1 := by
  classical
  let _ : ProjectivePlane P L := pp
  ext l
  have htwo := ProjectivePlane.two_lt_pointCount P l
  let _ : Nontrivial {x : P // x ∈ l} := Finite.one_lt_card_iff_nontrivial.mp
    ((show 1 < 2 by decide).trans htwo)
  obtain ⟨x, y, hxy⟩ := exists_pair_ne {x : P // x ∈ l}
  have keep (z : P) : z ∈ l ↔ z ∈ (t ^ p) l := by
    simpa [hep] using incidence_pow e t inc p z l
  exact ((Nondegenerate.eq_or_eq x.property y.property ((keep x).mp x.property)
    ((keep y).mp y.property)).resolve_left (fun h => hxy (Subtype.ext h))).symm

/-- A permutation of prime order on as many elements has a single orbit.
The inverse of the resulting labeling sends a residue to the corresponding
iterate of a moved point. -/
private theorem prime_orbit {A : Type*} [Fintype A] {p : ℕ} [Fact p.Prime]
    (e : Equiv.Perm A) (hA : Fintype.card A = p) (he : orderOf e = p) :
    ∃ (a : A) (E : ZMod p ≃ A), e a ≠ a ∧ ∀ i, E i = (e ^ i.val) a := by
  classical
  have hp : p.Prime := Fact.out
  have hmoved : ∃ a, e a ≠ a := by
    by_contra! h
    have h1 : e = 1 := Equiv.ext h
    exact hp.ne_one (he.symm.trans (orderOf_eq_one_iff.mpr h1))
  obtain ⟨a, ha⟩ := hmoved
  have hpow : e ^ p = 1 := he ▸ pow_orderOf_eq_one e
  have hper : Function.IsPeriodicPt e p a := by
    change (⇑e)^[p] a = a
    rw [← Equiv.Perm.coe_pow, hpow]
    rfl
  have hperiod : Function.minimalPeriod (⇑e) a = p :=
    Function.minimalPeriod_eq_prime_iff.mpr ⟨hper, ha⟩
  let f (i : ZMod p) := (e ^ i.val) a
  have hinj : Function.Injective f := by
    intro i j hij
    apply ZMod.val_injective p
    apply (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
      (show i.val < Function.minimalPeriod (⇑e) a by rw [hperiod]; exact i.val_lt)
      (show j.val < Function.minimalPeriod (⇑e) a by rw [hperiod]; exact j.val_lt)).mp
    simpa only [f, Equiv.Perm.coe_pow] using hij
  have hf := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, (ZMod.card p).trans hA.symm⟩
  exact ⟨a, Equiv.ofBijective f hf, ha, fun _ => rfl⟩

/-- If the number of points is prime, a collineation of that order induces
a cyclic development. Preservation of incidence determines its action on lines. -/
theorem development_of_prime_order {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    (pp : ProjectivePlane P L) {p : ℕ} [Fact p.Prime]
    (hp : pp.order ^ 2 + pp.order + 1 = p)
    (e : Equiv.Perm P) (t : Equiv.Perm L)
    (inc : ∀ (x : P) (l : L), x ∈ l ↔ e x ∈ t l) (he : orderOf e = p) :
    ∃ (E : P ≃ ZMod p) (T : L ≃ ZMod p) (D : Finset (ZMod p)),
      ∀ (x : P) (l : L), x ∈ l ↔ E x - T l ∈ D := by
  classical
  let _ : ProjectivePlane P L := pp
  have hep : e ^ p = 1 := he ▸ pow_orderOf_eq_one e
  obtain ⟨a, E, ha, hE⟩ := prime_orbit e ((ProjectivePlane.card_points P L).trans hp) he
  have htp := line_power_eq_one pp e t inc p hep
  have ht1 : t ≠ 1 := by
    intro h1
    let l : L := HasLines.mkLine ha.symm
    have hxl : a ∈ l := (HasLines.mkLine_ax ha.symm).1
    obtain ⟨x, hx⟩ := Nondegenerate.exists_point (P := P) l
    obtain ⟨i, rfl⟩ := E.surjective x
    apply hx
    rw [hE]
    simpa [h1] using (incidence_pow e t inc i.val a l).mp hxl
  have ht : orderOf t = p := ((Nat.dvd_prime (Fact.out : p.Prime)).mp
    (orderOf_dvd_of_pow_eq_one htp)).resolve_left (fun h => ht1 (orderOf_eq_one_iff.mp h))
  obtain ⟨l, T, _, hT⟩ := prime_orbit t ((ProjectivePlane.card_lines P L).trans hp) ht
  let D := Finset.univ.filter (fun i : ZMod p => E i ∈ l)
  refine ⟨E.symm, T.symm, D, ?_⟩
  intro x m
  obtain ⟨i, rfl⟩ := E.surjective x
  obtain ⟨j, rfl⟩ := T.surjective m
  have shift (u v : ZMod p) : (e ^ u.val) (E v) = E (u + v) := by
    rw [hE, hE, ← Equiv.Perm.mul_apply, ← pow_add, ZMod.val_add]
    have hm := pow_mod_orderOf e (u.val + v.val)
    rw [he] at hm
    exact congrArg (fun z : Equiv.Perm P => z a) hm.symm
  have trans := incidence_pow e t inc j.val (E (i - j)) l
  rw [shift, add_sub_cancel, ← hT] at trans
  simpa [D] using trans.symm

/-- An order-twelve projective plane has no collineation whose permutation
on points has order 157. -/
theorem no_order_157 {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    (pp : ProjectivePlane P L) (hn : pp.order = 12)
    (e : Equiv.Perm P) (t : Equiv.Perm L)
    (inc : ∀ (x : P) (l : L), x ∈ l ↔ e x ∈ t l) (he : orderOf e = 157) : False := by
  let _ : ProjectivePlane P L := pp
  let : Fact (Nat.Prime 157) := ⟨by norm_num1⟩
  obtain ⟨E, T, D, hinc⟩ := development_of_prime_order pp (p := 157) (by rw [hn]; decide) e t inc he
  obtain ⟨hc, hu⟩ := PlaneSinger.difference_set_of_development E T D hinc
  exact PlaneCyclic.no_order_twelve_cyclic D (by simpa [hn] using hc) hu

end PlaneCollineation

namespace PlaneIncidenceRank
open Matrix Finset
variable {P L : Type*} [Fintype P] [Fintype L]

/-- Integral lifting when the order is p times a p-adic unit. -/
theorem mod_kernel_subset_rows [Nonempty P] {p : ℕ} [Fact p.Prime] {t : ℤ}
    (ht : (t : ZMod p) ≠ 0) (M : Matrix L P ℤ)
    (hcol : ∀ i, ∑ l, M l i = (p:ℤ)*t+1)
    (hgram : ∀ X : P → ℤ, ∀ i, (Mᵀ *ᵥ (M *ᵥ X)) i = (p:ℤ)*t*X i + ∑ j, X j) :
    let A := M.map (Int.castRingHom (ZMod p))
    LinearMap.ker A.mulVecLin ≤ LinearMap.range Aᵀ.mulVecLin := by
  classical
  intro A x hx
  change A *ᵥ x = 0 at hx
  let X (i : P) : ℤ := (x i).val
  have hd (l : L) : (p : ℤ) ∣ (M *ᵥ X) l := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    simpa [A, X, Matrix.mulVec, dotProduct] using congrFun hx l
  choose Y hY using hd
  have hscaled (i : P) : (p:ℤ) * ((Mᵀ *ᵥ Y) i - t*X i) = ∑ j, X j := by
    have he := hgram X i
    have eq : (Mᵀ *ᵥ (M *ᵥ X)) i = (p:ℤ) * (Mᵀ *ᵥ Y) i := by
      calc
        _ = ∑ l, M l i * ((p:ℤ)*Y l) := Finset.sum_congr rfl (fun l _ => by rw [hY l]; rfl)
        _ = _ := by simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
    rw [eq] at he
    linear_combination he
  let z : P := Classical.choice ‹Nonempty P›
  let c : ℤ := (Mᵀ *ᵥ Y) z - t * X z
  have ha (i : P) : (Mᵀ *ᵥ Y) i = t*X i+c := by
    have eq := (hscaled i).trans (hscaled z).symm
    have h := mul_left_cancel₀ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) eq
    dsimp [c]
    linear_combination h
  let R := LinearMap.range Aᵀ.mulVecLin
  have hy : (fun i ↦ ((Mᵀ *ᵥ Y) i : ZMod p)) ∈ R := by
    refine ⟨fun l ↦ Y l, ?_⟩
    ext i
    simp [A, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
  have h1 : (fun _ : P ↦ (1 : ZMod p)) ∈ R := by
    refine ⟨fun _ ↦ 1, ?_⟩
    ext i
    have hh := congrArg (Int.castRingHom (ZMod p)) (hcol i)
    simpa [A, Matrix.mulVec, Matrix.vecMul, dotProduct] using hh
  have hh := R.smul_mem (t:ZMod p)⁻¹ (R.sub_mem hy (R.smul_mem (c:ZMod p) h1))
  change x ∈ R
  convert hh using 1
  ext i
  simp [ha, X, ht]

theorem rank_lower [Nonempty P] {p : ℕ} [Fact p.Prime] {t : ℤ}
    (ht : (t : ZMod p) ≠ 0) (M : Matrix L P ℤ)
    (hcol : ∀ i, ∑ l, M l i = (p:ℤ)*t+1)
    (hgram : ∀ X : P → ℤ, ∀ i, (Mᵀ *ᵥ (M *ᵥ X)) i = (p:ℤ)*t*X i + ∑ j, X j) :
    Fintype.card P ≤ 2 * (M.map (Int.castRingHom (ZMod p))).rank := by
  classical
  let A := M.map (Int.castRingHom (ZMod p))
  have hle := Submodule.finrank_mono (mod_kernel_subset_rows ht M hcol hgram)
  change Module.finrank (ZMod p) (LinearMap.ker A.mulVecLin) ≤ Aᵀ.rank at hle
  rw [Matrix.rank_transpose] at hle
  have hn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hn
  change A.rank + _ = _ at hn
  change _ ≤ 2 * A.rank
  omega

theorem rank_lower_of_gram [Nonempty P] {p : ℕ} [Fact p.Prime] {t : ℤ} [DecidableEq P]
    (ht : (t : ZMod p) ≠ 0) (M : Matrix L P ℤ)
    (hcol : ∀ i, ∑ l, M l i = (p:ℤ)*t+1)
    (hgram : Mᵀ*M = ((p:ℤ)*t) • (1 : Matrix P P ℤ) + Matrix.of (fun _ _ : P ↦ (1:ℤ))) :
    Fintype.card P ≤ 2 * (M.map (Int.castRingHom (ZMod p))).rank := by
  apply rank_lower ht M hcol
  intro X i
  rw [Matrix.mulVec_mulVec, hgram, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp [Matrix.mulVec, dotProduct, mul_assoc]

open Configuration

theorem plane_rank_exact [Membership P L] [pp : ProjectivePlane P L]
    [DecidableRel (fun (x:P) (l:L) ↦ x ∈ l)]
    {p t : ℕ} [Fact p.Prime] (horder : pp.order = p * t) (ht : ¬ p ∣ t)
    (M : Matrix L P ℤ) (hM : ∀ l x, M l x = if x ∈ l then 1 else 0) :
    2 * (M.map (Int.castRingHom (ZMod p))).rank = Fintype.card P + 1 := by
  classical
  have hsum (l : L) : ∑ x : P, M l x = (pp.order : ℤ)+1 := by
    simp only [hM, Finset.sum_boole]
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    change (pointCount P l : ℤ) = _
    rw [ProjectivePlane.pointCount_eq P l, Nat.cast_add, Nat.cast_one]
  have gram : M*Mᵀ = ((p:ℤ)*t) • (1 : Matrix L L ℤ) + Matrix.of (fun _ _ : L ↦ (1:ℤ)) := by
    ext l m
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hM, ite_mul, one_mul, zero_mul,
      ← ite_and, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    by_cases e : l=m
    · subst m
      simp only [and_self, Finset.sum_boole, Matrix.one_apply_eq, mul_one]
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      change (pointCount P l : ℤ) = _
      simp [ProjectivePlane.pointCount_eq P l, horder]
    · obtain ⟨a, ha, hu⟩ := HasPoints.existsUnique_point P L l m e
      have h (x : P) : (x ∈ l ∧ x ∈ m) ↔ x=a := ⟨hu x, fun ex => ex ▸ ha⟩
      simp [h, e]
  let A := M.map (Int.castRingHom (ZMod p))
  have hA (l : L) (x : P) : A l x = if x ∈ l then 1 else 0 := by
    change ((M l x : ℤ) : ZMod p) = _
    rw [hM]
    split <;> simp
  have ub := PlaneCodeHelpers.code_finrank_bound p A hA ⟨t,horder⟩
  have upper : 2 * A.rank ≤ Fintype.card P + 1 := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact ub
  change 2 * (M.map (Int.castRingHom (ZMod p))).rank ≤ Fintype.card P + 1 at upper

  let : Nonempty L := by obtain ⟨_,_,_,l,_⟩ := pp.exists_config; exact ⟨l⟩
  have hu : ((t:ℤ) : ZMod p) ≠ 0 := by simpa [ZMod.natCast_eq_zero_iff] using ht
  have lb := rank_lower_of_gram (p:=p) (t:=(t:ℤ)) hu Mᵀ
    (by simpa [horder] using hsum) (by simpa using gram)
  have eq : Mᵀ.map (Int.castRingHom (ZMod p)) = (M.map (Int.castRingHom (ZMod p)))ᵀ := rfl
  rw [eq, Matrix.rank_transpose, ← ProjectivePlane.card_points_eq_card_lines P L] at lb
  have hcard := ProjectivePlane.card_points P L
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self pp.order
  rw [Nat.mul_add, Nat.mul_one, ← sq] at hk
  omega

theorem ternary_rank_79 [Membership P L] [pp : ProjectivePlane P L]
    [DecidableRel (fun (x:P) (l:L) ↦ x ∈ l)] (horder : pp.order = 12)
    (M : Matrix L P ℤ) (hM : ∀ l x, M l x = if x ∈ l then 1 else 0) :
    (M.map (Int.castRingHom (ZMod 3))).rank = 79 := by
  have h := plane_rank_exact (p:=3) (t:=4) horder (by decide) M hM
  rw [ProjectivePlane.card_points P L, horder] at h
  omega

end PlaneIncidenceRank

namespace PlaneCollineation

open Configuration

/-- A permutation whose pth power is the identity fixes every member of
an invariant set of cardinality less than the prime p. -/
private theorem fixed_on_small_set {A : Type*} [Finite A] {p : ℕ} [Fact p.Prime]
    (e : Equiv.Perm A) (he : e ^ p = 1) (S : Set A)
    (hS : Set.MapsTo e S S) (hcard : Nat.card S < p) {a : A} (ha : a ∈ S) :
    e a = a := by
  classical
  let _ := Fintype.ofFinite S
  let f := Set.MapsTo.restrict e S S hS
  let z : S := ⟨a, ha⟩
  have per : Function.IsPeriodicPt f p z := by
    apply Subtype.ext
    change ((Set.MapsTo.restrict e S S hS)^[p] z : A) = z
    rw [hS.coe_iterate_restrict, ← Equiv.Perm.coe_pow, he]
    rfl
  by_contra h
  have hperiod : Function.minimalPeriod f z = p :=
    Function.minimalPeriod_eq_prime_iff.mpr
      ⟨per, fun hz => h (congrArg Subtype.val hz)⟩
  have bound := Function.minimalPeriod_le_card (f := f) (x := z)
  rw [hperiod, ← Nat.card_eq_fintype_card] at bound
  exact (not_lt_of_ge bound) hcard

/-- A collineation of prime order greater than the number of points on a
line acts without fixed points. In particular its order divides the number
of points of the plane. -/
theorem large_prime_action {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    (pp : ProjectivePlane P L) {p : ℕ} (hp : p.Prime) (hlarge : pp.order + 1 < p)
    (e : Equiv.Perm P) (t : Equiv.Perm L)
    (inc : ∀ (x : P) (l : L), x ∈ l ↔ e x ∈ t l) (he : orderOf e = p) :
    (∀ x : P, e x ≠ x) ∧ p ∣ pp.order ^ 2 + pp.order + 1 := by
  classical
  let _ : ProjectivePlane P L := pp
  let _ : Fact p.Prime := ⟨hp⟩
  have hep : e ^ p = 1 := he ▸ pow_orderOf_eq_one e
  have htp := line_power_eq_one pp e t inc p hep
  have free (a : P) : e a ≠ a := by
    intro ha
    have lines (l : L) (hal : a ∈ l) : t l = l := by
      apply fixed_on_small_set t htp {m : L | a ∈ m} _ _ hal
      · intro m hm
        change a ∈ t m
        change a ∈ m at hm
        simpa only [ha] using (inc a m).mp hm
      · exact (ProjectivePlane.lineCount_eq L a).trans_lt hlarge
    have points (l : L) (hl : t l = l) (x : P) (hx : x ∈ l) : e x = x := by
      apply fixed_on_small_set e hep {z : P | z ∈ l} _ _ hx
      · intro z hz
        change e z ∈ l
        change z ∈ l at hz
        simpa only [hl] using (inc z l).mp hz
      · exact (ProjectivePlane.pointCount_eq P l).trans_lt hlarge
    have h1 : e = 1 := by
      ext x
      by_cases hax : a = x
      · exact hax ▸ ha
      · let l : L := HasLines.mkLine hax
        exact points l (lines l (HasLines.mkLine_ax hax).1) x (HasLines.mkLine_ax hax).2
    exact hp.ne_one (he.symm.trans (orderOf_eq_one_iff.mpr h1))
  refine ⟨free, ?_⟩
  rw [← ProjectivePlane.card_points P L]
  by_contra h
  obtain ⟨a, ha⟩ := Equiv.Perm.exists_fixed_point_of_prime (n := 1) h
    (σ := e) (by simpa using hep)
  exact free a ha

/-- In a plane of order twelve, every prime divisor of the order of a
collineation's permutation on points is at most thirteen. -/
theorem prime_divisor_le_thirteen {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    (pp : ProjectivePlane P L) (hn : pp.order = 12)
    (e : Equiv.Perm P) (t : Equiv.Perm L)
    (inc : ∀ (x : P) (l : L), x ∈ l ↔ e x ∈ t l)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ orderOf e) : p ≤ 13 := by
  classical
  by_contra! hlarge
  let k := orderOf e / p
  have hk : orderOf (e ^ k) = p := orderOf_pow_orderOf_div (orderOf_pos e).ne' hd
  have h := (large_prime_action pp hp (by omega) (e ^ k) (t ^ k) (incidence_pow e t inc k) hk).2
  have h157 : p ∣ 157 := by simpa [hn] using h
  have heq : p = 157 := ((Nat.dvd_prime (by norm_num1 : Nat.Prime 157)).mp h157).resolve_left hp.ne_one
  exact no_order_157 pp hn (e ^ k) (t ^ k) (incidence_pow e t inc k) (hk.trans heq)

end PlaneCollineation

namespace PlaneCollineation
open Configuration

/-- On the special line through x and its distinct image there are at most n+1
fixed points. The other fixed points determine distinct remaining rays at x. -/
theorem fixed_points_upper {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    (pp : ProjectivePlane P L) (e : Equiv.Perm P) (t : Equiv.Perm L)
    (inc : ∀ (x : P) (l : L), x ∈ l ↔ e x ∈ t l) (hm : ∃ x : P, e x ≠ x) :
    Nat.card {x : P // e x = x} ≤ 2 * pp.order + 1 := by
  classical
  let _ : ProjectivePlane P L := pp
  obtain ⟨x, hx⟩ := hm
  let h : L := HasLines.mkLine hx.symm
  obtain ⟨xh, eh⟩ := HasLines.mkLine_ax (L:=L) hx.symm
  let F := {a : P // e a = a}
  let Out := {a : F // a.val ∉ h}
  let Pencil := {l : L // x ∈ l}
  let base : Pencil := ⟨h, xh⟩
  have diff (a : F) : x ≠ a.val := by
    rintro heq
    exact hx (heq ▸ a.property)
  let ray (a : F) : L := HasLines.mkLine (diff a)
  have hits (a : F) : x ∈ ray a ∧ a.val ∈ ray a := HasLines.mkLine_ax (diff a)
  let φ (u : Out) : {l : Pencil // l ≠ base} :=
    ⟨⟨ray u.val, (hits u.val).1⟩, fun hl => u.property
      ((congrArg (fun w : L ↦ u.val.val ∈ w)
        (show ray u.val = h from congrArg (fun a : Pencil ↦ a.val) hl)).mp (hits u.val).2)⟩
  have hinj : Function.Injective φ := by
    intro u v huv
    have he : ray u.val = ray v.val := congrArg (fun l : {l : Pencil // l ≠ base} => l.val.val) huv
    let l := ray u.val
    have hu : u.val.val ∈ l := (hits u.val).2
    have hv : v.val.val ∈ l := by change v.val.val ∈ ray u.val; rw [he]; exact (hits v.val).2
    by_contra ne
    have points : u.val.val ≠ v.val.val := fun eq => ne (Subtype.ext (Subtype.ext eq))
    have hu' : u.val.val ∈ t l := u.val.property ▸ (inc _ _).mp hu
    have hv' : v.val.val ∈ t l := v.val.property ▸ (inc _ _).mp hv
    have inv : l = t l := (Nondegenerate.eq_or_eq hu hv hu' hv').resolve_left points
    have exl : e x ∈ l := inv ▸ (inc x l).mp (hits u.val).1
    have eq : l = h := (Nondegenerate.eq_or_eq (hits u.val).1 exl xh eh).resolve_left hx.symm
    exact u.property ((congrArg (fun w : L ↦ u.val.val ∈ w) eq).mp hu)
  have out := Fintype.card_le_of_injective φ hinj
  have pincard : Fintype.card Pencil = pp.order+1 := by
    simpa [Pencil, lineCount, Nat.card_eq_fintype_card] using ProjectivePlane.lineCount_eq L x
  rw [Fintype.card_subtype_compl (fun l : Pencil => l = base), Fintype.card_subtype_eq, pincard] at out
  have inside : Fintype.card {a : F // a.val ∈ h} ≤ pp.order+1 := by
    let g (u : {a : F // a.val ∈ h}) : {a : P // a ∈ h} := ⟨u.val.val,u.property⟩
    have bound := Fintype.card_le_of_injective g fun _ _ eq =>
      Subtype.ext (Subtype.ext (congrArg (fun z : {q : P // q ∈ h} ↦ z.val) eq))
    have hsize : Fintype.card {a : P // a ∈ h} = pp.order+1 := by
      simpa [pointCount, Nat.card_eq_fintype_card] using ProjectivePlane.pointCount_eq P h
    exact bound.trans_eq hsize
  change Fintype.card {a : F // ¬a.val ∈ h} ≤ _ at out
  rw [Fintype.card_subtype_compl] at out
  rw [Nat.card_eq_fintype_card]
  change Fintype.card F ≤ _
  omega

end PlaneCollineation

namespace PlaneCollineation

open Configuration Finset

/-- An invariant thirteen-element set contains at least six fixed elements
of any permutation whose seventh power is the identity. -/
private theorem six_fixed_of_thirteen {A : Type*} [Fintype A] (e : Equiv.Perm A)
    (he : e ^ 7 = 1) (Q : A → Prop) (hQ : ∀ x, Q (e x) ↔ Q x)
    (hcard : Nat.card {x : A // Q x} = 13) :
    6 ≤ Nat.card {x : A // Q x ∧ e x = x} := by
  classical
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let f := e.subtypePerm hQ
  have hf : f ^ 7 = 1 := by
    simp only [f, Equiv.Perm.subtypePerm_pow, he]
    rfl
  have hm := Equiv.Perm.card_compl_support_modEq (n := 1) (p := 7) (σ := f) (by simpa using hf)
  change f.supportᶜ.card % 7 = Fintype.card {x : A // Q x} % 7 at hm
  rw [← Nat.card_eq_fintype_card, hcard] at hm
  have mem (z : {x : A // Q x}) : z ∈ f.supportᶜ ↔ e z.val = z.val := by
    rw [Finset.mem_compl, Equiv.Perm.mem_support, not_not]
    exact Subtype.ext_iff
  let E : (f.supportᶜ : Finset {x : A // Q x}) ≃ {x : A // Q x ∧ e x = x} :=
    { toFun := fun z => ⟨z.val.val, z.val.property, (mem _).mp z.property⟩
      invFun := fun z => ⟨⟨z.val, z.property.1⟩, (mem _).mpr z.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_congr E, Nat.card_eq_fintype_card, Fintype.card_coe]
  omega

/-- A collineation of order seven in a plane of order twelve would fix at
least thirty-one points. Its fixed lines through a fixed point meet only
at that point. -/
theorem order_seven_fixed_lower {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    (pp : ProjectivePlane P L) (hn : pp.order = 12) (e : Equiv.Perm P) (t : Equiv.Perm L)
    (inc : ∀ (x : P) (l : L), x ∈ l ↔ e x ∈ t l) (he : orderOf e = 7) :
    31 ≤ Nat.card {x : P // e x = x} := by
  classical
  let _ : ProjectivePlane P L := pp
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hep : e ^ 7 = 1 := he ▸ pow_orderOf_eq_one e
  have htp := line_power_eq_one pp e t inc 7 hep
  have hcard : Fintype.card P = 157 := by rw [ProjectivePlane.card_points P L, hn]; decide
  obtain ⟨a, ha⟩ := Equiv.Perm.exists_fixed_point_of_prime (p := 7) (n := 1)
    (by rw [hcard]; decide) (σ := e) (by simpa using hep)
  let pencil := Finset.univ.filter (fun l : L => a ∈ l ∧ t l = l)
  let fixedOn (l : L) := Finset.univ.filter (fun x : P => x ∈ l ∧ e x = x)
  let other (l : L) := (fixedOn l).erase a
  let F := Finset.univ.filter (fun x : P => e x = x)
  have pencilCard : 6 ≤ pencil.card := by
    have H := six_fixed_of_thirteen t htp (fun l : L => a ∈ l)
      (fun l => by simpa only [ha] using (inc a l).symm)
      (by simpa [lineCount, hn] using ProjectivePlane.lineCount_eq L a)
    simpa only [pencil, Nat.card_eq_fintype_card, Fintype.card_subtype] using H
  have each (l : L) (hl : l ∈ pencil) : 5 ≤ (other l).card := by
    obtain ⟨hal, htl⟩ := (Finset.mem_filter.mp hl).2
    have H := six_fixed_of_thirteen e hep (fun x : P => x ∈ l)
      (fun x => by simpa only [htl] using (inc x l).symm)
      (by simpa [pointCount, hn] using ProjectivePlane.pointCount_eq P l)
    have h6 : 6 ≤ (fixedOn l).card := by
      simpa only [fixedOn, Nat.card_eq_fintype_card, Fintype.card_subtype] using H
    have mem : a ∈ fixedOn l := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hal, ha⟩
    change 5 ≤ ((fixedOn l).erase a).card
    rw [Finset.card_erase_of_mem mem]
    omega
  have disj : (pencil : Set L).PairwiseDisjoint other := by
    intro l hl m hm hlm
    apply Finset.disjoint_left.mpr
    intro x hxl hxm
    obtain ⟨hxa, hx⟩ := Finset.mem_erase.mp hxl
    have xl := (Finset.mem_filter.mp hx).2.1
    have xm := (Finset.mem_filter.mp (Finset.mem_erase.mp hxm).2).2.1
    exact hlm ((Nondegenerate.eq_or_eq xl (Finset.mem_filter.mp hl).2.1
      xm (Finset.mem_filter.mp hm).2.1).resolve_left hxa)
  have sub : pencil.biUnion other ⊆ F.erase a := by
    intro x hx
    obtain ⟨l, _, hxl⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hxa, hx⟩ := Finset.mem_erase.mp hxl
    exact Finset.mem_erase.mpr ⟨hxa, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.2⟩⟩
  have bound := (Finset.card_le_card sub)
  rw [Finset.card_biUnion disj,
    Finset.card_erase_of_mem (show a ∈ F by simpa [F] using ha)] at bound
  have hsum := Finset.sum_le_sum each
  simp only [Finset.sum_const, smul_eq_mul] at hsum
  have big : 31 ≤ F.card := by omega
  simpa only [F, Nat.card_eq_fintype_card, Fintype.card_subtype] using big

/-- The lower bound from fixed lines through a fixed point exceeds the
upper bound from all lines through a moved point. -/
theorem no_order_seven {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    (pp : ProjectivePlane P L) (hn : pp.order = 12) (e : Equiv.Perm P) (t : Equiv.Perm L)
    (inc : ∀ (x : P) (l : L), x ∈ l ↔ e x ∈ t l) (he : orderOf e = 7) : False := by
  classical
  have hm : ∃ x : P, e x ≠ x := by
    by_contra! h
    have h1 : e = 1 := Equiv.ext h
    have := (orderOf_eq_one_iff.mpr h1).symm.trans he
    contradiction
  have lower := order_seven_fixed_lower pp hn e t inc he
  have upper := fixed_points_upper pp e t inc hm
  rw [hn] at upper
  omega

/-- Every prime divisor of a collineation's order in an order-twelve
projective plane belongs to this five-element list. -/
theorem prime_divisor_list {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    (pp : ProjectivePlane P L) (hn : pp.order = 12) (e : Equiv.Perm P) (t : Equiv.Perm L)
    (inc : ∀ (x : P) (l : L), x ∈ l ↔ e x ∈ t l)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ orderOf e) :
    p ∈ ({2, 3, 5, 11, 13} : Finset ℕ) := by
  classical
  have small := prime_divisor_le_thirteen pp hn e t inc hp hd
  have different : p ≠ 7 := by
    rintro rfl
    let k := orderOf e / 7
    have hk : orderOf (e ^ k) = 7 := orderOf_pow_orderOf_div (orderOf_pos e).ne' hd
    apply no_order_seven pp hn (e ^ k) (t ^ k) _ hk
    exact incidence_pow e t inc k
  interval_cases p <;> first | decide | contradiction

end PlaneCollineation

namespace BinaryPlane
open Configuration Finset Complex Matrix
open scoped Classical
variable {P L : Type*} [Fintype P] [Fintype L] [Membership P L] [pp : ProjectivePlane P L]
  [DecidableRel (fun (x:P) (l:L) => x ∈ l)]

/-- Evaluate the binary dual weight enumerator at a fourth root of unity.
The two counts are the numbers of dual words of weights zero or two modulo four. -/
theorem plane_balance (k : ℕ) (order : pp.order = 4*k) (M : Matrix L P (ZMod 2))
    (inc : ∀ l x, M l x = if x ∈ l then 1 else 0) :
    let C := Submodule.span (ZMod 2) (Set.range M)
    let count := (fun (s : ℕ) => (Finset.univ.filter fun x : P → (ZMod 2) =>
        (∀ v ∈ C, dotProduct v x = 0) ∧ (Finset.univ.filter fun j => x j ≠ 0).card % 4 = s).card)
    (count 0 : ℤ) - count 2 = (-4:ℤ)^(k*(pp.order+1)) := by
  classical
  have casesF : ∀ a : (ZMod 2), a = 0 ∨ a = 1 := by decide

  have add_ones : (1:(ZMod 2))+1=0 := by decide

  let signChar : AddChar (ZMod 2) ℂ := {
    toFun := fun a => if a = 0 then 1 else -1
    map_zero_eq_one' := by simp
    map_add_eq_mul' := by
      intro a b
      rcases casesF a with rfl | rfl <;> rcases casesF b with rfl | rfl <;> simp [add_ones] }

  let unitPhase (a : (ZMod 2)) : ℂ := if a=0 then 1 else I
  let phase (u : P → (ZMod 2)) : ℂ := ∏ j, unitPhase (u j)

  have sign_sum (s : Finset P) (f : P → (ZMod 2)) :
      signChar (∑ j ∈ s, f j) = ∏ j ∈ s, signChar (f j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [ha,AddChar.map_add_eq_mul,ih]

  have phase_dot (u v : P → (ZMod 2)) : phase (u+v) = phase u * phase v * signChar (u ⬝ᵥ v) := by
    rw [dotProduct,sign_sum]
    simp only [phase,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    change unitPhase (u j + v j) = _
    generalize u j = a; generalize v j = b
    rcases casesF a with rfl | rfl <;> rcases casesF b with rfl | rfl <;> simp [unitPhase,signChar,Complex.I_mul_I,add_ones]

  have phase_weight (u : P → (ZMod 2)) : phase u = I ^ (univ.filter fun x => u x ≠ 0).card := by
    dsimp only [phase]; rw [← Finset.prod_const]
    rw [Finset.prod_filter]
    simp [unitPhase,ite_not] 

  have fourier (u : P → (ZMod 2)) :
      ∑ x : P → (ZMod 2), phase x * signChar (u ⬝ᵥ x) = (1+I)^(Fintype.card P) * (starRingEnd ℂ) (phase u) := by
    have localSum (a : (ZMod 2)) : ∑ b : (ZMod 2), unitPhase b * signChar (a*b) = (1+I)*(starRingEnd ℂ) (unitPhase a) := by
      have e : (univ : Finset (ZMod 2)) = {0,1} := by decide
      rw [e]; rcases casesF a with rfl | rfl
      · norm_num [unitPhase,signChar]
      · norm_num [unitPhase,signChar]; ring_nf; simp; ring
    calc
      _ = ∑ x : P → (ZMod 2), ∏ j, (unitPhase (x j) * signChar (u j * x j)) := by
        apply sum_congr rfl; intro x _; rw [dotProduct,sign_sum,Finset.prod_mul_distrib]
      _ = ∏ j, ∑ b : (ZMod 2), unitPhase b * signChar (u j*b) := by
        exact (Fintype.prod_sum (fun j (b:(ZMod 2)) => unitPhase b * signChar (u j*b))).symm
      _ = _ := by simp_rw [localSum]; simp [phase,Finset.prod_mul_distrib]

  let dualChar (C : Submodule (ZMod 2) (P → (ZMod 2))) (x : P → (ZMod 2)) : AddChar C ℂ := {
    toFun := fun c => signChar ((c : P → (ZMod 2)) ⬝ᵥ x)
    map_zero_eq_one' := by simp
    map_add_eq_mul' := by intro a b; simp [add_dotProduct,AddChar.map_add_eq_mul] }

  have orthogonality (C : Submodule (ZMod 2) (P → (ZMod 2))) (x : P → (ZMod 2)) :
      (∑ c : C, signChar ((c : P → (ZMod 2)) ⬝ᵥ x)) =
        (if ∀ c ∈ C, c ⬝ᵥ x = 0 then (Nat.card C : ℂ) else 0) := by
    change ∑ c, (dualChar C x) c = _
    have eq : dualChar C x = 0 ↔ ∀ c ∈ C, c ⬝ᵥ x = 0 := by
      constructor
      · intro h c hc
        have e := DFunLike.congr_fun h (⟨c,hc⟩ : C)
        change (if c ⬝ᵥ x = 0 then (1:ℂ) else -1) = 1 at e
        split at e <;> first | assumption | norm_num at e
      · intro h; ext c; simp [dualChar,h _ c.property]
    simp only [AddChar.sum_eq_ite,eq,Nat.card_eq_fintype_card]

  have transform (C : Submodule (ZMod 2) (P → (ZMod 2))) :
      (Nat.card C : ℂ) * (∑ x : P → (ZMod 2), if ∀ c ∈ C, c ⬝ᵥ x = 0 then phase x else 0) =
        (1+I)^(Fintype.card P) * ∑ c : C, (starRingEnd ℂ) (phase (c : P → (ZMod 2))) := by
    calc
      _ = ∑ x : P → (ZMod 2), ∑ c : C, phase x * signChar ((c : P → (ZMod 2)) ⬝ᵥ x) := by
        rw [Finset.mul_sum]; apply sum_congr rfl; intro x _
        rw [← Finset.mul_sum,orthogonality]
        split_ifs <;> ring
      _ = _ := by rw [sum_comm,Finset.mul_sum]; apply sum_congr rfl; intro c _; exact fourier _

  let parity (u : P → (ZMod 2)) : (ZMod 2) := ∑ x, u x

  have phase_code (M : Matrix L P (ZMod 2))
      (rows : ∀ l, phase (M l) = unitPhase (parity (M l)))
      (gram : ∀ u ∈ Submodule.span (ZMod 2) (Set.range M), ∀ v ∈ Submodule.span (ZMod 2) (Set.range M),
        u ⬝ᵥ v = parity u * parity v)
      (u : P → (ZMod 2)) (hu : u ∈ Submodule.span (ZMod 2) (Set.range M)) : phase u = unitPhase (parity u) := by
    induction hu using Submodule.span_induction with
    | mem w h => obtain ⟨l,rfl⟩ := h; exact rows l
    | zero => simp [phase,parity,unitPhase]
    | add x y hx hy u v =>
      rw [phase_dot,u,v,gram _ hx _ hy]
      have h : parity (x+y) = parity x + parity y := by simp [parity,sum_add_distrib]
      rw [h]; rcases casesF (parity x) with a | a <;> rcases casesF (parity y) with b | b <;>
        simp [a,b,unitPhase,signChar,Complex.I_mul_I,add_ones]
    | smul a x hx ih =>
      rcases casesF a with rfl | rfl
      · simp [phase,parity,unitPhase]
      · simpa only [one_smul] using ih

  have mean_phase (C : Submodule (ZMod 2) (P → (ZMod 2)))
      (shape : ∀ c ∈ C, phase c = unitPhase (parity c))
      (odd : ∃ c ∈ C, parity c = 1) :
      2 * (∑ c : C, (starRingEnd ℂ) (phase (c : P → (ZMod 2)))) = (Nat.card C : ℂ) * (1-I) := by
    have two (c : C) : 2*(starRingEnd ℂ) (phase (c : P → (ZMod 2))) =
        (1-I)+(1+I)*signChar ((c : P → (ZMod 2)) ⬝ᵥ (fun _ => 1)) := by
      rw [shape _ c.property]
      have dot_ones (z : P → (ZMod 2)) : z ⬝ᵥ (fun _ => 1) = parity z := by simp [dotProduct,parity]
      rw [dot_ones]
      rcases casesF (parity (c : P → (ZMod 2))) with h | h <;> simp [h,unitPhase,signChar] <;> ring
    obtain ⟨v,hv,ho⟩ := odd
    have notorth : ¬ ∀ c ∈ C, c ⬝ᵥ (fun _ => 1) = 0 := by
      intro h
      have he := h v hv
      have hh : v ⬝ᵥ (fun _ => 1) = parity v := by simp [dotProduct,parity]
      rw [hh,ho] at he
      exact one_ne_zero he
    rw [mul_sum]
    simp_rw [two]
    rw [sum_add_distrib,← mul_sum,orthogonality,if_neg notorth]
    simp [Nat.card_eq_fintype_card,mul_comm]; ring

  have weight_sum (C : Submodule (ZMod 2) (P → (ZMod 2)))
      (shape : ∀ c ∈ C, phase c = unitPhase (parity c))
      (odd : ∃ c ∈ C, parity c = 1) (n : ℕ) (size : Fintype.card P = n+1) :
      (∑ x : P → (ZMod 2), if ∀ c ∈ C, c ⬝ᵥ x = 0 then phase x else 0) = (1+I)^n := by
    have t := transform C
    have m := mean_phase C shape odd
    have cn : (Nat.card C : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    rw [size,pow_succ] at t
    apply mul_left_cancel₀ cn
    apply (mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0))
    calc
      2 * ((Nat.card C : ℂ) * _) = ((1+I)^n*(1+I)) * (2 * ∑ c : C, (starRingEnd ℂ) (phase (c : P → (ZMod 2)))) := by rw [t]; ring
      _ = _ := by rw [m]; have h : (1+I)*(1-I) = (2:ℂ) := by ring_nf; simp; ring
                  linear_combination (Nat.card C : ℂ)*(1+I)^n*h

  let weight (u : P → (ZMod 2)) : ℕ := (univ.filter fun x => u x ≠ 0).card

  let countResidue (C : Submodule (ZMod 2) (P → (ZMod 2))) (a : ℕ) : ℕ :=
    (univ.filter fun x : P → (ZMod 2) => (∀ c ∈ C, c ⬝ᵥ x = 0) ∧ weight x % 4 = a).card

  have real_phase (x : P → (ZMod 2)) :
      (phase x).re = (if weight x % 4 = 0 then (1:ℝ) else 0) -
        (if weight x % 4 = 2 then 1 else 0) := by
    rw [phase_weight]; change (I^(weight x)).re = _
    have h : I^(weight x) = I^(weight x % 4) := by
      conv_lhs => rw [← Nat.mod_add_div (weight x) 4,pow_add,pow_mul,I_pow_four,one_pow,mul_one]
    rw [h]; have hi : weight x % 4 < 4 := Nat.mod_lt _ (by decide)
    generalize weight x % 4 = k at *
    interval_cases k <;> norm_num [Complex.I_sq, pow_succ]

  have signed_count (C : Submodule (ZMod 2) (P → (ZMod 2))) :
      (countResidue C 0 : ℝ) - countResidue C 2 =
      (∑ x : P → (ZMod 2), if ∀ c ∈ C, c ⬝ᵥ x = 0 then phase x else 0).re := by
    rw [Complex.re_sum]
    change (↑(univ.filter _).card : ℝ) - ↑(univ.filter _).card = _
    rw [← Finset.sum_boole,← Finset.sum_boole,← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    by_cases h : ∀ c ∈ C, c ⬝ᵥ x = 0
    · rw [if_pos h,real_phase]
      have rewriteBit (p : Prop) [Decidable p] :
          (if (∀ c ∈ C, c ⬝ᵥ x = 0) ∧ p then (1:ℝ) else 0) = (if p then 1 else 0) := by
        by_cases hp : p
        · rw [if_pos ⟨h,hp⟩,if_pos hp]
        · rw [if_neg (fun t => hp t.2),if_neg hp]
      rw [rewriteBit,rewriteBit]
    · rw [if_neg h,if_neg (fun t => h t.1),if_neg (fun t => h t.1)]
      simp

  have balance (C : Submodule (ZMod 2) (P → (ZMod 2)))
      (shape : ∀ c ∈ C, phase c = unitPhase (parity c))
      (odd : ∃ c ∈ C, parity c = 1) (t : ℕ) (size : Fintype.card P = 4*t+1) :
      (countResidue C 0 : ℤ) - countResidue C 2 = (-4:ℤ)^t := by
    have eq := signed_count C
    rw [weight_sum C shape odd (4*t) size,pow_mul] at eq
    have four : (1+I)^4 = ((-4:ℝ):ℂ) := by norm_num; ring_nf; simp [Complex.I_sq,Complex.I_pow_four]; ring
    rw [four,← Complex.ofReal_pow,Complex.ofReal_re] at eq
    exact_mod_cast eq
  let C := Submodule.span (ZMod 2) (Set.range M)
  have size (l : L) : weight (M l) = pp.order+1 := by
    simp [weight,inc,← Fintype.card_subtype,← Nat.card_eq_fintype_card]
    exact ProjectivePlane.pointCount_eq P l
  have sums (l : L) : parity (M l) = 1 := by
    simp only [parity,inc,Finset.sum_boole,← Fintype.card_subtype,← Nat.card_eq_fintype_card]
    change (pointCount P l : (ZMod 2)) = 1
    rw [ProjectivePlane.pointCount_eq P l,order]; push_cast; norm_num; exact Or.inl (by decide)
  have gr (l m : L) : M l ⬝ᵥ M m = 1 := by
    by_cases eq : l=m
    · subst m
      convert sums l using 1
      apply sum_congr rfl; intro x _; rw [inc]; split <;> simp
    · obtain ⟨u,hu,uniq⟩ := HasPoints.existsUnique_point P L l m eq
      have h (x : P) : (x ∈ l ∧ x ∈ m) ↔ x=u := ⟨uniq x,fun ex => ex ▸ hu⟩
      simp only [dotProduct,inc,ite_mul,one_mul,zero_mul,← ite_and,h]
      simp
  have allgr {u : P → (ZMod 2)} (hu : u ∈ C) {v : P → (ZMod 2)} (hv : v ∈ C) :
      u ⬝ᵥ v = parity u * parity v := by
    have row (m : L) : u ⬝ᵥ M m = parity u := by
      induction hu using Submodule.span_induction with
      | mem w hw => obtain ⟨l,rfl⟩ := hw; rw [gr,sums]
      | zero => simp [parity]
      | add x y _ _ hx hy => simp [add_dotProduct,hx,hy,parity,sum_add_distrib]
      | smul a x _ hx => simp [smul_dotProduct,hx,parity,Finset.mul_sum]
    induction hv using Submodule.span_induction with
    | mem w hw => obtain ⟨l,rfl⟩ := hw; simp [row,sums]
    | zero => simp [parity]
    | add x y _ _ hx hy => simp [dotProduct_add,hx,hy,parity,sum_add_distrib,mul_add]
    | smul a x _ hx => simp [dotProduct_smul,hx,parity,Finset.mul_sum,mul_left_comm]
  change (countResidue C 0 : ℤ) - countResidue C 2 = _
  apply balance
  · apply phase_code M
    · intro l
      rw [sums,phase_weight]
      change I^weight (M l) = _
      rw [size,order,pow_succ,pow_mul,I_pow_four]; simp [unitPhase]
    · intro u hu v hv; exact allgr hu hv
  · have nl : Nonempty L := Fintype.card_pos_iff.mp (by rw [← ProjectivePlane.card_points_eq_card_lines P L,ProjectivePlane.card_points P L]; omega)
    let r : L := Classical.choice nl
    exact ⟨M r,Submodule.subset_span ⟨r,rfl⟩,sums r⟩
  · rw [ProjectivePlane.card_points P L,order]; ring

/-- At orders four modulo eight the negative sign forces a strict rank improvement. -/
theorem plane_rank_mod_eight (k : ℕ) (order : pp.order = 8*k+4) (M : Matrix L P (ZMod 2))
    (inc : ∀ l x, M l x = if x ∈ l then 1 else 0) :
    2*M.rank + 1 ≤ Fintype.card P := by
  let weight (u : P → (ZMod 2)) : ℕ := (univ.filter fun x => u x ≠ 0).card

  let countResidue (C : Submodule (ZMod 2) (P → (ZMod 2))) (a : ℕ) : ℕ :=
    (univ.filter fun x : P → (ZMod 2) => (∀ c ∈ C, c ⬝ᵥ x = 0) ∧ weight x % 4 = a).card

  have zero_count (C : Submodule (ZMod 2) (P → (ZMod 2))) : 0 < countResidue C 0 := by
    apply Finset.card_pos.mpr; refine ⟨0,?_⟩; simp [weight]

  have kernel_iff (M : Matrix L P (ZMod 2)) (x : P → (ZMod 2)) :
      (∀ c ∈ Submodule.span (ZMod 2) (Set.range M), c ⬝ᵥ x = 0) ↔ M *ᵥ x = 0 := by
    constructor
    · intro h; ext l; exact h (M l) (Submodule.subset_span ⟨l,rfl⟩)
    · intro h c hc
      induction hc using Submodule.span_induction with
      | mem w hw => obtain ⟨l,rfl⟩ := hw; exact congrFun h l
      | zero => simp
      | add u v _ _ hu hv => simp [add_dotProduct,hu,hv]
      | smul a u _ hu => simp [smul_dotProduct,hu]

  have rank_bound (M : Matrix L P (ZMod 2)) (t : ℕ) (size : Fintype.card P = 2*t+1)
      (bias : (countResidue (Submodule.span (ZMod 2) (Set.range M)) 0 : ℤ) -
        countResidue (Submodule.span (ZMod 2) (Set.range M)) 2 = -(2:ℤ)^t) : M.rank ≤ t := by
    let C := Submodule.span (ZMod 2) (Set.range M)
    have h0 := zero_count C
    have h2 : 2^t < countResidue C 2 := by
      change (countResidue C 0 : ℤ) - countResidue C 2 = -(2:ℤ)^t at bias
      have cast : ((2^t : ℕ) : ℤ) = (2:ℤ)^t := by norm_cast
      omega
    have le : countResidue C 2 ≤ Fintype.card (LinearMap.ker M.mulVecLin) := by
      rw [Fintype.card_subtype]
      apply Finset.card_le_card
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _,(kernel_iff M x).mp (mem_filter.mp hx).2.1⟩
    rw [Module.card_eq_pow_finrank (K := (ZMod 2)),ZMod.card] at le
    have lower : t < Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin) := by
      by_contra! hn; exact (h2.trans_le le).not_ge (Nat.pow_le_pow_right (by decide) hn)
    have rn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card,size] at rn
    change M.rank + _ = _ at rn
    omega
  let t := (2*k+1)*(pp.order+1)
  have q : pp.order = 4*(2*k+1) := by omega
  have card : Fintype.card P = 4*t+1 := by
    rw [ProjectivePlane.card_points P L]; dsimp [t]; rw [q]; ring
  have odd : Odd t := by
    dsimp [t]; rw [order]
    exact (show Odd (2*k+1) from ⟨k,rfl⟩).mul (show Odd (8*k+4+1) from ⟨4*k+2,by omega⟩)
  have b := plane_balance (2*k+1) q M inc
  change (countResidue (Submodule.span (ZMod 2) (Set.range M)) 0 : ℤ) - countResidue (Submodule.span (ZMod 2) (Set.range M)) 2 = (-4:ℤ)^t at b
  rw [odd.neg_pow] at b
  have power : (4:ℤ)^t = (2:ℤ)^(2*t) := by rw [pow_mul (2:ℤ) 2 t]; norm_num
  rw [power] at b
  have rank := rank_bound M (2*t) (by omega) b
  omega

end BinaryPlane

/-
# Restrictions on the ternary line code of a projective plane of order 12

The signed weight-21 argument follows the incidence-pencil exclusion credited
to eskrishnaram-ai in the Erdős 723 order-12 project record of November 29,
2026, independently reconstructed in the open-math-agents weight-21 files.
Hall and Wilkinson investigated the associated codes in Journal of
Combinatorial Theory, Series A 36 (1984), 183–203, DOI
10.1016/0097-3165(84)90004-9. The remaining lemmas use these signed pencils,
line translation, and quadratic section counts to exclude primal weights
19 and 22.
-/

namespace Erdos723Order12

namespace Weight21
open Finset Configuration
variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
variable (q : L → Finset P)
omit [Fintype P] [Fintype L] [DecidableEq L] in
theorem tally_count (S : Finset P) (l : L) :
    (S ∩ q l).card = ∑ x ∈ S, if x ∈ q l then 1 else 0 := by
  rw [sum_boole]
  congr 1

omit [Fintype P] [DecidableEq L] in
theorem swap_sum (S : Finset P) (g : L → ℕ) :
    (∑ x ∈ S, ∑ l ∈ (univ.filter (fun l : L => x ∈ q l)), g l) = ∑ l, (S ∩ q l).card * g l := by
  simp only [sum_filter, tally_count, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]

variable {q}
omit [Fintype P] [DecidableEq L] in
theorem pencil_total (I : ((∀ x : P, (univ.filter (fun l : L => x ∈ q l)).card = 13) ∧
      (∀ x y : P, x ≠ y → ∃! l, x ∈ q l ∧ y ∈ q l))) (S : Finset P) (x : P) :
    (∑ l ∈ (univ.filter (fun l : L => x ∈ q l)), (S ∩ q l).card) = S.card + (if x ∈ S then 12 else 0) := by
  simp_rw [tally_count]
  rw [sum_comm]
  have single (y : P) : (∑ l ∈ (univ.filter (fun l : L => x ∈ q l)), if y ∈ q l then 1 else 0) =
      1 + if y = x then 12 else 0 := by
    by_cases e : y = x
    · subst y
      rw [if_pos rfl, sum_boole]
      have : (((univ.filter (fun l : L => x ∈ q l))).filter (fun l => x ∈ q l)) = (univ.filter (fun l : L => x ∈ q l)) := by ext l; simp
      rw [this, I.1]
      rfl
    · rw [if_neg e, add_zero, sum_boole]
      apply card_eq_one_iff_existsUnique.mpr
      simpa [and_comm] using I.2 x y (Ne.symm e)
  simp_rw [single, sum_add_distrib]
  simp

omit [Fintype P] [DecidableEq L] in
theorem total (I : ((∀ x : P, (univ.filter (fun l : L => x ∈ q l)).card = 13) ∧
      (∀ x y : P, x ≠ y → ∃! l, x ∈ q l ∧ y ∈ q l))) (S : Finset P) :
    (∑ l, (S ∩ q l).card) = 13*S.card := by
  have h := swap_sum q S (fun _ => 1)
  simpa [I.1, Nat.mul_comm] using h.symm

omit [Fintype P] [DecidableEq L] in
theorem moment (I : ((∀ x : P, (univ.filter (fun l : L => x ∈ q l)).card = 13) ∧
      (∀ x y : P, x ≠ y → ∃! l, x ∈ q l ∧ y ∈ q l))) (A B : Finset P) :
    (∑ l, (A ∩ q l).card * (B ∩ q l).card) = A.card * B.card + 12*(A ∩ B).card := by
  rw [← swap_sum]
  simp_rw [pencil_total I, sum_add_distrib]
  simp only [sum_const, nsmul_eq_mul]
  congr 1
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  congr 1

omit [Fintype P] in
/-- The pencil at a point of B measures 2*positive + negative. Each line
through the point costs a positive multiple of three. -/
theorem pencil_bound (I : ((∀ x : P, (univ.filter (fun l : L => x ∈ q l)).card = 13) ∧
      (∀ x y : P, x ≠ y → ∃! l, x ∈ q l ∧ y ∈ q l))) (A B : Finset P) (dis : Disjoint A B)
    (bal : ∀ l, (A ∩ q l).card % 3 = (B ∩ q l).card % 3)
    {x : P} (hx : x ∈ B) :
    27 ≤ 2*A.card+B.card ∧ ∀ l, x ∈ q l →
      2*(A ∩ q l).card+(B ∩ q l).card + 24 ≤ 2*A.card + B.card := by
  let s := (univ.filter (fun l : L => x ∈ q l))
  let w (l : L) := 2*(A ∩ q l).card+(B ∩ q l).card
  have low (l : L) (hl : l ∈ s) : 3 ≤ w l := by
    have mem : x ∈ q l := (mem_filter.mp hl).2
    have pos : 0 < (B ∩ q l).card := card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,mem⟩⟩
    have := bal l
    dsimp [w]; omega
  have sum : (∑ l ∈ s, w l) = 2*A.card+B.card+12 := by
    dsimp only [s,w]
    rw [sum_add_distrib, ← mul_sum, pencil_total I, pencil_total I, if_neg (disjoint_left.mp dis · hx), if_pos hx]
    omega
  have hs : s.card = 13 := I.1 _
  constructor
  · have h := sum_le_sum low
    have hh : 39 ≤ 2*A.card+B.card+12 := by simpa [hs,sum] using h
    omega
  · intro l hl
    have mem : l ∈ s := mem_filter.mpr ⟨mem_univ _,hl⟩
    have h := sum_le_sum (s := s.erase l) (fun m hm => low m (mem_of_mem_erase hm))
    have h2 := sum_erase_add s w mem
    rw [sum_const, card_erase_of_mem mem,hs] at h
    norm_num at h
    rw [sum] at h2
    change w l + 24 ≤ 2*A.card+B.card
    omega

omit [Fintype P] [Fintype L] [DecidableEq L] in
theorem positive {A : Finset P} {l : L} : 0 < (A ∩ q l).card ↔ ∃ x ∈ A, x ∈ q l := by
  simp [card_pos, Finset.Nonempty, mem_inter]

end Weight21

open Finset

namespace Weight21Arrange

variable {P L : Type*} [DecidableEq P]
  (q : L → Finset P)
  (overlap : ∀ l m, l ≠ m → (q l ∩ q m).card ≤ 1)

include overlap in
/-- Two six-point sections cannot fit in a nine-point set. -/
theorem six_unique (A : Finset P) (hA : A.card = 9) (l m : L)
    (hl : (A ∩ q l).card = 6) (hm : (A ∩ q m).card = 6) : l = m := by
  by_contra h
  have hu := card_le_card (show (A ∩ q l) ∪ (A ∩ q m) ⊆ A by grind)
  have hi := card_le_card (show (A ∩ q l) ∩ (A ∩ q m) ⊆ q l ∩ q m by grind)
  have hc := card_union_add_card_inter (A ∩ q l) (A ∩ q m)
  have ho := overlap l m h
  omega

include overlap in
/-- Any third block intersects a set covered by two other blocks in at most two points. -/
theorem third_le_two_of_covered (A : Finset P) (l m k : L) (hkl : k ≠ l) (hkm : k ≠ m)
    (cover : A ⊆ q l ∪ q m) : (A ∩ q k).card ≤ 2 := by
  have hs : A ∩ q k ⊆ (q k ∩ q l) ∪ (q k ∩ q m) := by grind
  have h := (card_le_card hs).trans (card_union_le _ _)
  have hl := overlap k l hkl
  have hm := overlap k m hkm
  omega

/-- Two disjoint six-point sections cover a twelve-point set. -/
theorem cover_of_two_sixes (A : Finset P) (hA : A.card = 12) (l m : L)
    (hl : (A ∩ q l).card = 6) (hm : (A ∩ q m).card = 6)
    (dis : Disjoint (A ∩ q l) (A ∩ q m)) : A ⊆ q l ∪ q m := by
  have hcount := card_union_of_disjoint dis
  have eq := eq_of_subset_of_card_le (show (A ∩ q l) ∪ (A ∩ q m) ⊆ A by grind)
    (show A.card ≤ ((A ∩ q l) ∪ (A ∩ q m)).card by omega)
  calc
    A ⊆ (A ∩ q l) ∪ (A ∩ q m) := eq.ge
    _ ⊆ q l ∪ q m := by grind

include overlap in
/-- A triangle of exterior points supplies at most three different pairs to triple lines. -/
theorem triples_le_three (A : Finset P) (hA : A.card = 9) (l : L)
    (hl : (A ∩ q l).card = 6) (T : Finset L)
    (hT : ∀ k ∈ T, (A ∩ q k).card = 3) : T.card ≤ 3 := by
  classical
  let X := A \ q l
  have hx : X.card = 3 := by
    dsimp [X]
    rw [card_sdiff, hA, inter_comm, hl]
  have many (k : T) : 2 ≤ (X ∩ q k.val).card := by
    have ht := hT k.val k.property
    have ne : k.val ≠ l := by rintro h; rw [h, hl] at ht; contradiction
    have hmeet := overlap k.val l ne
    have hs : A ∩ q k.val ⊆ (X ∩ q k.val) ∪ (q k.val ∩ q l) := by
      dsimp [X]
      grind
    have hh := (card_le_card hs).trans (card_union_le _ _)
    omega
  choose pair hpair hsize using (fun k : T ↦ exists_subset_card_eq (many k))
  let pairs (k : T) : X.powersetCard 2 :=
    ⟨pair k, mem_powersetCard.mpr ⟨(hpair k).trans inter_subset_left, hsize k⟩⟩
  have inj : Function.Injective pairs := by
    intro u v eq
    have hp : pair u = pair v := congrArg Subtype.val eq
    by_contra hne
    have hne' : u.val ≠ v.val := fun e ↦ hne (Subtype.ext e)
    have h1 := overlap u.val v.val hne'
    have sub : pair u ⊆ q u.val ∩ q v.val :=
      subset_inter ((hpair u).trans inter_subset_right)
        (hp ▸ (hpair v).trans inter_subset_right)
    have h2 := card_le_card sub
    have h3 := hsize u
    omega
  have ht := card_le_card_of_injective inj
  rw [card_powersetCard, hx] at ht
  exact ht

end Weight21Arrange

namespace Weight21
open Finset
variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
variable {q : L → Finset P}

omit [Fintype P] in
theorem exclusive_sixes (I : ((∀ x : P, (univ.filter (fun l : L => x ∈ q l)).card = 13) ∧
      (∀ x y : P, x ≠ y → ∃! l, x ∈ q l ∧ y ∈ q l))) (A B : Finset P) (ha : A.card=9) (hb : B.card=12)
    (dis : Disjoint A B) (bal : ∀ l, (A ∩ q l).card %3 = (B ∩ q l).card %3)
    {l m : L} (ne : l≠m) (lc : (B ∩ q l).card=6) (mc : (B ∩ q m).card=6) :
    Disjoint (B ∩ q l) (B ∩ q m) := by
  rw [disjoint_left]
  intro x hx hy
  obtain ⟨xb, xl⟩ := mem_inter.mp hx
  have xm := (mem_inter.mp hy).2
  let s := (univ.filter (fun l : L => x ∈ q l))
  let w i := 2*(A ∩ q i).card+(B ∩ q i).card
  let z i := w i-3
  have hs : s.card=13 := I.1 _
  have low (i : L) (hi : i∈s) : 3 ≤ w i := by
    have gt : 0 < (B ∩ q i).card := card_pos.mpr ⟨x,mem_inter.mpr ⟨xb,(mem_filter.mp hi).2⟩⟩
    have := bal i
    dsimp [w]; omega
  have sum : (∑ i ∈ s, w i) = 42 := by
    dsimp only [w,s]
    rw [sum_add_distrib, ← mul_sum, pencil_total I, pencil_total I,
      if_neg (disjoint_left.mp dis · xb), if_pos xb, ha, hb]
    decide
  have decomp : (∑ i ∈ s, w i) = ∑ i ∈ s, (z i+3) := by
    refine sum_congr rfl fun i hi => ?_
    exact (Nat.sub_add_cancel (low i hi)).symm
  rw [sum, sum_add_distrib, sum_const, hs] at decomp
  have subset : {l,m} ⊆ s := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _,by assumption⟩
  have h := sum_le_sum_of_subset_of_nonneg (f:=z) subset (fun _ _ _ => Nat.zero_le _)
  simp only [sum_insert (by simpa using ne : l ∉ ({m} : Finset L)), sum_singleton] at h
  have zl : 3 ≤ z l := by dsimp [z,w]; omega
  have zm : 3 ≤ z m := by dsimp [z,w]; omega
  norm_num at decomp
  omega

omit [Fintype P] in
theorem inconsistent_six (I : ((∀ x : P, (univ.filter (fun l : L => x ∈ q l)).card = 13) ∧
      (∀ x y : P, x ≠ y → ∃! l, x ∈ q l ∧ y ∈ q l))) (A B : Finset P) (ha : A.card=6) (hb : B.card=15)
    (dis : Disjoint A B) (bal : ∀ l, (A ∩ q l).card %3 = (B ∩ q l).card %3) : False := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<A.card by omega)
  have bound (l : L) (hl : l∈(univ.filter (fun l : L => x ∈ q l))) : (B ∩ q l).card ≤ 1 := by
    by_contra! more
    obtain ⟨y,hy,hyl⟩ := (positive (q:=q)).mp (show 0<(B ∩ q l).card by omega)
    have hp : 0 < (A ∩ q l).card := card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,(mem_filter.mp hl).2⟩⟩
    have h := (pencil_bound I A B dis bal hy).2 l hyl
    rw [ha,hb] at h
    omega
  have h := sum_le_sum bound
  rw [pencil_total I,if_neg (disjoint_left.mp dis hx),sum_const,I.1,hb] at h
  norm_num at h

omit [Fintype P] in
theorem inconsistent_nine (I : ((∀ x : P, (univ.filter (fun l : L => x ∈ q l)).card = 13) ∧
      (∀ x y : P, x ≠ y → ∃! l, x ∈ q l ∧ y ∈ q l))) (overlap : ∀ l m, l ≠ m → (q l ∩ q m).card ≤ 1)
    (A B : Finset P) (ha : A.card=9) (hb : B.card=12)
    (dis : Disjoint A B) (bal : ∀ l, (A ∩ q l).card %3 = (B ∩ q l).card %3) : False := by
  let a := fun l : L => (A ∩ q l).card
  let b := fun l : L => (B ∩ q l).card
  let T : Finset (ℕ×ℕ) := {(0,0),(1,1),(0,3),(2,2),(1,4),(0,6),(3,0),(6,0),(9,0)}
  have cover (l : L) : (a l,b l) ∈ T := by
    have pas (h:0<a l) : a l+2*b l≤9 := by
      obtain ⟨x,hx,hxl⟩ := (positive (q:=q)).mp h
      have ht := (pencil_bound I B A dis.symm (fun l => (bal l).symm) hx).2 l hxl
      dsimp [a,b]; omega
    have neg (h:0<b l) : 2*a l+b l≤6 := by
      obtain ⟨x,hx,hxl⟩ := (positive (q:=q)).mp h
      have ht := (pencil_bound I A B dis bal hx).2 l hxl
      dsimp [a,b]; omega
    have he : a l %3=b l %3 := bal l
    have ac : a l < 10 := by
      by_cases h : 0<a l
      · have := pas h; omega
      · omega
    have bc : b l < 7 := by
      by_cases h : 0<b l
      · have := neg h; omega
      · omega
    have certificate : ∀ u : Fin 10, ∀ v : Fin 7, (0 < u.val → u.val+2*v.val ≤ 9) →
        (0 < v.val → 2*u.val+v.val ≤ 6) → u.val%3 = v.val%3 → (u.val,v.val) ∈ T := by
      dsimp [T]
      decide
    exact certificate ⟨a l,ac⟩ ⟨b l,bc⟩ pas neg he
  let members (i : ℕ×ℕ) := univ.filter (fun l => (a l,b l)=i)
  let c (i : ℕ×ℕ) := (members i).card
  have hist (f : ℕ×ℕ→ℕ) : (∑ l, f (a l,b l)) = ∑ i ∈ T, c i*f i := by
    calc
      _ = ∑ i ∈ T, ∑ l ∈ members i, f (a l,b l) :=
        (sum_fiberwise_of_maps_to (s:=univ) (fun l _ => cover l) (fun l => f (a l,b l))).symm
      _ = _ := sum_congr rfl fun i _ => sum_const_nat (fun l hl => congrArg f (mem_filter.mp hl).2)
  have one := hist Prod.fst
  have two := hist Prod.snd
  have aa := hist (fun i => i.1*i.1)
  have bb := hist (fun i => i.2*i.2)
  have ab := hist (fun i => i.1*i.2)
  change (∑ l, (A ∩ q l).card) = _ at one
  change (∑ l, (B ∩ q l).card) = _ at two
  change (∑ l, (A ∩ q l).card*(A ∩ q l).card) = _ at aa
  change (∑ l, (B ∩ q l).card*(B ∩ q l).card) = _ at bb
  change (∑ l, (A ∩ q l).card*(B ∩ q l).card) = _ at ab
  rw [total I,ha] at one
  rw [total I,hb] at two
  rw [moment I,inter_self,ha] at aa
  rw [moment I,inter_self,hb] at bb
  rw [moment I,disjoint_iff_inter_eq_empty.mp dis,card_empty,ha,hb] at ab
  norm_num [T] at one two aa bb ab
  have histCases : (c (0,6)=2 ∧ 0<c (0,3)) ∨ 2≤c (6,0) ∨ (0<c (6,0) ∧ 4≤c (3,0)) := by omega
  have get {i : ℕ×ℕ} {l : L} (hl : l∈members i) : (a l,b l)=i := (mem_filter.mp hl).2
  rcases histCases with ⟨c6,c3⟩ | double | ⟨big,little⟩
  · obtain ⟨l, hl, m, hm, lm⟩ := one_lt_card.mp (show 1 < (members (0,6)).card by change 1<c (0,6);omega)
    obtain ⟨k,hk⟩ := card_pos.mp c3
    have hl6 := congrArg Prod.snd (get hl)
    have hm6 := congrArg Prod.snd (get hm)
    have hk3 := congrArg Prod.snd (get hk)
    have sep := exclusive_sixes I A B ha hb dis bal lm hl6 hm6
    have sub := Weight21Arrange.cover_of_two_sixes q B hb l m hl6 hm6 sep
    have kl : k ≠ l := by rintro rfl; simp only at hl6 hk3; omega
    have km : k ≠ m := by rintro rfl; simp only at hm6 hk3; omega
    have h := Weight21Arrange.third_le_two_of_covered q overlap B l m k kl km sub
    change b k ≤ 2 at h
    change b k = 3 at hk3
    omega
  · obtain ⟨l, hl, m, hm, lm⟩ := one_lt_card.mp (show 1 < (members (6,0)).card from double)
    exact lm (Weight21Arrange.six_unique q overlap A ha l m (congrArg Prod.fst (get hl)) (congrArg Prod.fst (get hm)))
  · obtain ⟨l,hl⟩ := card_pos.mp big
    have h := Weight21Arrange.triples_le_three q overlap A ha l (congrArg Prod.fst (get hl)) (members (3,0))
      (fun m hm => congrArg Prod.fst (get hm))
    change c (3,0) ≤ 3 at h
    omega

omit [Fintype P] in
theorem no_signed (I : ((∀ x : P, (univ.filter (fun l : L => x ∈ q l)).card = 13) ∧
      (∀ x y : P, x ≠ y → ∃! l, x ∈ q l ∧ y ∈ q l))) (overlap : ∀ l m, l ≠ m → (q l ∩ q m).card ≤ 1)
    (A B : Finset P) (dis : Disjoint A B) (bal : ∀ l, (A ∩ q l).card % 3 = (B ∩ q l).card % 3)
    (hw : A.card + B.card = 21) : False := by
  have symmetric (A B : Finset P) (dis : Disjoint A B) (bal : ∀ l, (A ∩ q l).card % 3 = (B ∩ q l).card % 3)
      (hw : A.card + B.card = 21) (le : A.card ≤ B.card) : False := by
    have residues := Nat.ModEq.sum (s:=(univ : Finset L)) (fun l _ => (bal l : (A ∩ q l).card ≡ (B ∩ q l).card [MOD 3]))
    rw [total I, total I] at residues
    change (13*A.card)%3 = (13*B.card)%3 at residues
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<B.card by omega)
    have lower := (pencil_bound I A B dis bal hx).1
    rcases (show (A.card=6 ∧ B.card=15) ∨ (A.card=9 ∧ B.card=12) by omega) with h | h
    · exact inconsistent_six I A B h.1 h.2 dis bal
    · exact inconsistent_nine I overlap A B h.1 h.2 dis bal
  rcases le_total A.card B.card with h | h
  · exact symmetric A B dis bal hw h
  · exact symmetric B A dis.symm (fun l => (bal l).symm) (by omega) h
end Weight21

namespace Weight21

open Finset Configuration

variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]

omit [DecidableEq L] in
/-- In a plane of order twelve, a pencil has thirteen lines and two different
points and lines satisfy the two uniqueness axioms used by the signed argument. -/
theorem incidence_of_plane [Membership P L] (pp : ProjectivePlane P L)
    (order : pp.order = 12) (q : L → Finset P)
    (h : ∀ x l, x ∈ q l ↔ x ∈ l) :
    ((∀ x : P, (univ.filter (fun l : L => x ∈ q l)).card = 13) ∧
      (∀ x y : P, x ≠ y → ∃! l, x ∈ q l ∧ y ∈ q l)) ∧ ∀ l m, l ≠ m → (q l ∩ q m).card ≤ 1 := by
  classical
  let _ : ProjectivePlane P L := pp
  constructor
  · constructor
    · intro x
      have count := ProjectivePlane.lineCount_eq L x
      simp only [h]
      simpa [lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype, order] using count
    · intro x y hne
      simpa only [h] using HasLines.existsUnique_line P L x y hne
  · intro l m hne
    have unique : ∃! x, x ∈ q l ∩ q m := by
      simpa only [mem_inter, h] using HasPoints.existsUnique_point P L l m hne
    exact (card_eq_one_iff_existsUnique.mpr unique).le

end Weight21

end Erdos723Order12

namespace Erdos723Order12
namespace Ternary12
open Finset Weight21
variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
variable {q : L → Finset P}


omit [DecidableEq P] in
theorem signs (w : P → ZMod 3) : Disjoint (univ.filter (fun x => w x = 1)) (univ.filter (fun x => w x = -1)) := by
  rw [disjoint_left]
  intro x ha hb
  exact (by decide : (1:ZMod 3) ≠ -1) ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)

theorem trits : ∀ z : ZMod 3, z=0 ∨ z=1 ∨ z= -1 := by decide

theorem signs_weight (w : P → ZMod 3) : (univ.filter (fun x => w x = 1)).card + (univ.filter (fun x => w x = -1)).card = (univ.filter (fun x => w x ≠ 0)).card := by
  rw [← card_union_of_disjoint (signs w)]
  apply congrArg Finset.card
  ext x
  simp only [mem_union,mem_filter,mem_univ,true_and]
  rcases trits (w x) with h|h|h <;> rw [h] <;> decide

theorem section_sum (w : P → ZMod 3) (s : Finset P) :
    (∑ x ∈ s, w x) = (((univ.filter (fun x => w x = 1)) ∩ s).card : ZMod 3) - (((univ.filter (fun x => w x = -1)) ∩ s).card : ZMod 3) := by
  have decomp (x : P) : w x = (if w x = 1 then (1 : ZMod 3) else 0) -
        (if w x = -1 then 1 else 0) := by
    rcases trits (w x) with h | h | h <;> rw [h] <;> decide
  let a := s.filter (fun x => w x = 1)
  let b := s.filter (fun x => w x = -1)
  have ea : (univ.filter (fun x => w x = 1)) ∩ s = a := by ext; simp [a,and_comm]
  have eb : (univ.filter (fun x => w x = -1)) ∩ s = b := by ext; simp [b,and_comm]
  rw [ea,eb]
  conv_lhs => arg 2; intro x; rw [decomp]
  simp [sum_sub_distrib,sum_boole,a,b]

omit [Fintype L] [DecidableEq L] in
theorem balanced {w : P → ZMod 3} (h : ∀ l, (∑ x ∈ q l, w x) = 0) :
    ∀ l, ((univ.filter (fun x => w x = 1)) ∩ q l).card % 3 = ((univ.filter (fun x => w x = -1)) ∩ q l).card % 3 := by
  intro l
  have he := h l
  rw [section_sum, sub_eq_zero] at he
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp he

theorem minWeight (I : (∀ x : P, (univ.filter (fun l : L => x ∈ q l)).card = 13) ∧
      (∀ x y : P, x ≠ y → ∃! l, x ∈ q l ∧ y ∈ q l)) (w : P → ZMod 3) (h : ∀ l, (∑ x ∈ q l, w x) = 0) :
    ((univ.filter (fun x => w x ≠ 0)).card = 0 ∨ 18 ≤ (univ.filter (fun x => w x ≠ 0)).card) ∧ ((univ.filter (fun x => w x ≠ 0)).card = 18 →
        (univ.filter (fun x => w x = 1)).card = 9 ∧ (univ.filter (fun x => w x = -1)).card = 9 ∧
        ∀ l, ((univ.filter (fun x => w x = 1)) ∩ q l).card + ((univ.filter (fun x => w x = -1)) ∩ q l).card ≤ 3) := by
  let A := (univ.filter (fun x => w x = 1))
  let B := (univ.filter (fun x => w x = -1))
  have dis : Disjoint A B := signs w
  have bal : ∀ l, (A ∩ q l).card %3 = (B ∩ q l).card %3 := balanced h
  have sz : A.card+B.card=(univ.filter (fun x => w x ≠ 0)).card := signs_weight w
  have pos (ht : 0<A.card) : 27≤2*B.card+A.card := by
    obtain ⟨x,hx⟩ := card_pos.mp ht
    exact (pencil_bound I B A dis.symm (fun l => (bal l).symm) hx).1
  have neg (ht : 0<B.card) : 27≤2*A.card+B.card := by
    obtain ⟨x,hx⟩ := card_pos.mp ht
    exact (pencil_bound I A B dis bal hx).1
  constructor
  · omega
  · intro wt18
    have ha : A.card=9 := by omega
    have hb : B.card=9 := by omega
    refine ⟨ha,hb,fun l => ?_⟩
    change (A ∩ q l).card + (B ∩ q l).card ≤ 3
    by_cases p : 0<(A ∩ q l).card
    · obtain ⟨x,hx,xl⟩ := positive.mp p
      have := (pencil_bound I B A dis.symm (fun k => (bal k).symm) hx).2 l xl
      omega
    · by_cases n : 0<(B ∩ q l).card
      · obtain ⟨x,hx,xl⟩ := positive.mp n
        have := (pencil_bound I A B dis bal hx).2 l xl
        omega
      · omega
end Ternary12


namespace Ternary12
open Finset Weight21
variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
variable {q : L → Finset P}

private theorem square_congr (a b : ℕ) (h : a % 3 = b % 3) :
    a*a+b*b ≡ 2*(a*b) [MOD 9] := by
  have all : ∀ x y : ZMod 9, x.val % 3 = y.val % 3 → x*x+y*y=2*(x*y) := by decide
  have hh := all (a:ZMod 9) (b:ZMod 9) (by simpa [ZMod.val_natCast,Nat.mod_mod_of_dvd _ (by decide : 3∣9)] using h)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  exact hh

omit [DecidableEq L] in
theorem dual_weight_divisible (I : (∀ x : P, (univ.filter (fun l : L => x ∈ q l)).card = 13) ∧
      (∀ x y : P, x ≠ y → ∃! l, x ∈ q l ∧ y ∈ q l)) (w : P → ZMod 3)
    (h : ∀ l, (∑ x ∈ q l, w x) = 0) : (univ.filter (fun x => w x ≠ 0)).card % 3 = 0 := by
  let A := (univ.filter (fun x => w x = 1))
  let B := (univ.filter (fun x => w x = -1))
  have bal : ∀ l, (A ∩ q l).card %3 = (B ∩ q l).card %3 := balanced h
  have sumMod := Nat.ModEq.sum (s:=(univ : Finset L)) (fun l _ =>
    (bal l : (A ∩ q l).card ≡ (B ∩ q l).card [MOD 3]))
  rw [total I,total I] at sumMod
  change (13*A.card)%3 = (13*B.card)%3 at sumMod
  have global := square_congr A.card B.card (by omega)
  have sums := Nat.ModEq.sum (s:=(univ : Finset L)) (fun l _ =>
    square_congr _ _ (bal l))
  rw [sum_add_distrib, ← mul_sum, moment I, moment I, moment I, inter_self, inter_self,
    disjoint_iff_inter_eq_empty.mp (show Disjoint A B from signs w), card_empty, mul_zero,
    add_zero] at sums
  have sz : A.card+B.card=(univ.filter (fun x => w x ≠ 0)).card := signs_weight w
  change (A.card*A.card+B.card*B.card)%9 = (2*(A.card*B.card))%9 at global
  change (A.card*A.card + 12*A.card + (B.card*B.card + 12*B.card))%9 = (2*(A.card*B.card))%9 at sums
  omega

end Ternary12

namespace Ternary12
open Finset Weight21
variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
variable {q : L → Finset P}



private theorem inter_filter (w : P → ZMod 3) (s : Finset P) (z : ZMod 3) :
    ((univ.filter fun x => w x=z) ∩ s) = univ.filter (fun x => w x=z ∧ x∈s) := by
  ext x
  simp

theorem shift_weight (w : P → ZMod 3) (s : Finset P) :
    (univ.filter (fun x => ((fun x : P => w x - if x ∈ s then 1 else 0)) x ≠ 0)).card + (2*((univ.filter (fun x => w x = 1)) ∩ s).card + ((univ.filter (fun x => w x = -1)) ∩ s).card) = (univ.filter (fun x => w x ≠ 0)).card + s.card := by
  have h (x : P) : (if (fun x : P => w x - if x ∈ s then 1 else 0) x ≠ 0 then 1 else 0) +
      (2*(if w x = 1 ∧ x ∈ s then 1 else 0) + (if w x = -1 ∧ x ∈ s then 1 else 0)) =
      (if w x ≠ 0 then 1 else 0) + (if x ∈ s then 1 else 0) := by
    by_cases e : x∈s <;> rcases trits (w x) with hx|hx|hx <;> simp [e,hx] <;> decide
  have he := sum_congr (s₁:=univ) rfl (fun x _ => h x)
  simp only [sum_add_distrib, ← mul_sum, sum_boole] at he
  simpa [inter_filter] using he

theorem shift_section (w : P → ZMod 3) (s : Finset P) :
    (2*((univ.filter (fun x => w x = 1)) ∩ s).card + ((univ.filter (fun x => w x = -1)) ∩ s).card) + (2*((univ.filter (fun x => ((fun x : P => w x - if x ∈ s then 1 else 0)) x = -1)) ∩ s).card + ((univ.filter (fun x => ((fun x : P => w x - if x ∈ s then 1 else 0)) x = 1)) ∩ s).card) = 2*s.card := by
  have h (x : P) :
      (2*(if w x = 1 ∧ x ∈ s then 1 else 0) + (if w x = -1 ∧ x ∈ s then 1 else 0)) +
      (2*(if (fun x : P => w x - if x ∈ s then 1 else 0) x = -1 ∧ x ∈ s then 1 else 0) + (if (fun x : P => w x - if x ∈ s then 1 else 0) x = 1 ∧ x ∈ s then 1 else 0))
      = 2 * (if x ∈ s then 1 else 0) := by
    by_cases e : x∈s <;> rcases trits (w x) with hx|hx|hx <;> simp [e,hx] <;> decide
  have he := sum_congr (s₁:=univ) rfl (fun x _ => h x)
  simp only [sum_add_distrib, ← mul_sum, sum_boole] at he
  simpa [inter_filter] using he

theorem small_cost (I : (∀ x : P, (univ.filter (fun l : L => x ∈ q l)).card = 13) ∧
      (∀ x y : P, x ≠ y → ∃! l, x ∈ q l ∧ y ∈ q l)) (ov : ∀ l m, l ≠ m → (q l ∩ q m).card ≤ 1)
    (rows : ∀ l m, ((q l ∩ q m).card : ZMod 3) = 1)
    (length : ∀ l, (q l).card = 13)
    (w : P → ZMod 3) (sum1 : ∀ l, (∑ x ∈ q l, w x) = 1) (hw : (univ.filter (fun x => w x ≠ 0)).card=19) (m : L) :
    (2*((univ.filter (fun x => w x = 1)) ∩ (q m)).card + ((univ.filter (fun x => w x = -1)) ∩ (q m)).card) = 2 ∨ (2*((univ.filter (fun x => w x = 1)) ∩ (q m)).card + ((univ.filter (fun x => w x = -1)) ∩ (q m)).card) = 5 ∨ (2*((univ.filter (fun x => w x = 1)) ∩ (q m)).card + ((univ.filter (fun x => w x = -1)) ∩ (q m)).card) = 8 := by
  let d := (fun x : P => w x - if x ∈ (q m) then 1 else 0)
  have zero (l : L) : (∑ x ∈ q l, d x) = 0 := by
    change (∑ x ∈ q l, (w x - if x ∈ q m then 1 else 0)) = 0
    rw [sum_sub_distrib,sum1,sum_boole]
    have eq : (q l).filter (fun x => x∈q m) = q l ∩ q m := by ext; simp
    rw [eq,rows,sub_self]
  have lw := minWeight I d zero
  have e₁ := shift_weight w (q m)
  have e₂ := shift_section w (q m)
  change (univ.filter (fun x => d x ≠ 0)).card + _ = _ at e₁
  change (2*((univ.filter (fun x => w x = 1)) ∩ (q m)).card + ((univ.filter (fun x => w x = -1)) ∩ (q m)).card) + (2*((univ.filter (fun x => d x = -1)) ∩ q m).card + ((univ.filter (fun x => d x = 1)) ∩ q m).card) = _ at e₂
  rw [length,hw] at e₁
  rw [length] at e₂
  have ne18 : (univ.filter (fun x => d x ≠ 0)).card ≠ 18 := by
    intro eq
    have bound := (lw.2 eq).2.2 m
    omega
  have ne21 : (univ.filter (fun x => d x ≠ 0)).card ≠ 21 := by
    intro eq
    exact no_signed I ov (univ.filter (fun x => d x = 1)) (univ.filter (fun x => d x = -1)) (signs d) (balanced zero) ((signs_weight d).trans eq)
  have residue : (2*((univ.filter (fun x => w x = 1)) ∩ (q m)).card + ((univ.filter (fun x => w x = -1)) ∩ (q m)).card) %3=2 := by
    have he := sum1 m
    rw [section_sum] at he
    have hv : (((2*((univ.filter (fun x => w x = 1)) ∩ (q m)).card + ((univ.filter (fun x => w x = -1)) ∩ (q m)).card) : ℕ) : ZMod 3) = (2:ℕ) := by
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      linear_combination (norm := ring_nf) 2*he
      simp [show (3:ZMod 3)=0 by decide]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hv
  omega
end Ternary12

namespace Ternary12
open Finset Weight21
variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
variable {q : L → Finset P}

private theorem arith (a b k j h : ℕ) (wt19 : a+b=19) (card : k+j+h=157)
    (first : 2*k+5*j+8*h=13*(2*a+b))
    (second : 4*k+25*j+64*h=(2*a+b)^2+12*(4*a+b)) :
    (b=0 ∧ j=8) ∨ (b=3 ∧ j=1) := by
  have a_le : a ≤ 19 := by omega
  have hb : b = 19-a := by omega
  subst b
  interval_cases a <;>
    norm_num at first second ⊢ <;> omega

omit [Fintype P] [DecidableEq L] in
theorem no_small_costs (I : (∀ x : P, (univ.filter (fun l : L => x ∈ q l)).card = 13) ∧
      (∀ x y : P, x ≠ y → ∃! l, x ∈ q l ∧ y ∈ q l)) (nlines : Fintype.card L=157) (A B : Finset P)
    (dis : Disjoint A B) (wt19 : A.card+B.card=19)
    (hc : ∀ l, let w := 2*(A ∩ q l).card + (B ∩ q l).card; w=2 ∨ w=5 ∨ w=8) : False := by
  let c (l : L) := 2*(A ∩ q l).card + (B ∩ q l).card
  let T : Finset ℕ := {2,5,8}
  let lines (v : ℕ) := univ.filter (fun l => c l = v)
  let N (v : ℕ) := (lines v).card
  have cover (l : L) : c l ∈ T := by simpa [c,T] using hc l
  have hist (f : ℕ → ℕ) : (∑ l, f (c l)) = ∑ v ∈ T, N v*f v := by
    calc
      _ = ∑ v ∈ T, ∑ l ∈ lines v, f (c l) :=
        (sum_fiberwise_of_maps_to (s:=univ) (fun l _ => cover l) (fun l => f (c l))).symm
      _ = _ := sum_congr rfl fun v _ => sum_const_nat (fun l hl => congrArg f (mem_filter.mp hl).2)
  have card := hist (fun _ => 1)
  have first := hist id
  have sec := hist (fun v => v*v)
  have expand (l:L) : c l * c l = 4*((A ∩ q l).card*(A ∩ q l).card) + 4*((A ∩ q l).card*(B ∩ q l).card) + (B ∩ q l).card*(B ∩ q l).card := by dsimp [c]; ring
  simp only [id_eq] at first
  change (∑ l, (2*(A ∩ q l).card + (B ∩ q l).card)) = _ at first
  rw [sum_add_distrib, ←mul_sum,total I,total I] at first
  simp only [expand,sum_add_distrib,←mul_sum,moment I,inter_self,disjoint_iff_inter_eq_empty.mp dis,card_empty] at sec
  norm_num [T,nlines] at card first sec
  have one : N 2+N 5+N 8=157 := by omega
  have two : 2*(N 2)+5*(N 5)+8*(N 8)=13*(2*A.card+B.card) := by omega
  have three : 4*(N 2)+25*(N 5)+64*(N 8)=(2*A.card+B.card)^2+12*(4*A.card+B.card) := by nlinarith only [sec]
  rcases arith _ _ _ _ _ wt19 one two three with ⟨hb,hn⟩ | ⟨hb,hn⟩
  · have emp : B=∅ := card_eq_zero.mp hb
    obtain ⟨l,hl⟩ := card_pos.mp (show 0 < (lines 5).card by change 0<N 5; omega)
    have eq : 2*(A ∩ q l).card+(B ∩ q l).card=5 := (mem_filter.mp hl).2
    simp [emp] at eq
    omega
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0<B.card by omega)
    have bound (l : L) (hl : l∈(univ.filter (fun l : L => x ∈ q l))) : 2 ≤ (B ∩ q l).card + (if c l=5 then 1 else 0) := by
      have pos : 0<(B ∩ q l).card := positive.mpr ⟨x,hx,(mem_filter.mp hl).2⟩
      rcases (hc l) with h|h|h <;> dsimp only [c] at * <;> split <;> omega
    have hs := sum_le_sum bound
    rw [sum_const,I.1,sum_add_distrib,pencil_total I,if_pos hx,hb,sum_boole] at hs
    have sub : (((univ.filter (fun l : L => x ∈ q l))).filter fun l => c l=5) ⊆ lines 5 := by intro l hl; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hl).2⟩
    have ne := card_le_card sub
    change _ ≤ N 5 at ne
    norm_num at hs
    omega
end Ternary12


namespace Ternary12
open Finset Weight21 Configuration
variable {P L : Type*} [Fintype P] [Fintype L] [Membership P L]
    [DecidableRel (fun (x : P) (l : L) => x ∈ l)]


theorem block_length (pp : ProjectivePlane P L) (order : pp.order = 12) (l : L) :
    ((univ.filter (fun x : P => x ∈ l))).card=13 := by
  let _ := pp
  have he := ProjectivePlane.pointCount_eq P l
  simpa [pointCount,Nat.card_eq_fintype_card,Fintype.card_subtype,order] using he

theorem block_gram [DecidableEq P] (pp : ProjectivePlane P L)
    (order : pp.order=12) (l m : L) : ((((univ.filter (fun x : P => x ∈ l)) ∩ (univ.filter (fun x : P => x ∈ m))).card : ℕ) : ZMod 3)=1 := by
  let _ := pp
  by_cases e : l=m
  · subst m
    rw [inter_self,block_length pp order]
    decide
  · have one : ((univ.filter (fun x : P => x ∈ l)) ∩ (univ.filter (fun x : P => x ∈ m))).card=1 := by
      apply card_eq_one_iff_existsUnique.mpr
      simpa using HasPoints.existsUnique_point P L l m e
    rw [one,Nat.cast_one]

/-- A dual word of weight from 14 through 20 must have weight 18, with
nine entries of each sign and at most three nonzero entries on any line. -/
theorem short_dual [DecidableEq P] (pp : ProjectivePlane P L) (order : pp.order=12)
    (w : P → ZMod 3) (zero : ∀ l:L, (∑ x ∈ (univ.filter (fun x : P => x ∈ l)), w x)=0)
    (lo : 14≤(univ.filter (fun x => w x ≠ 0)).card) (hi : (univ.filter (fun x => w x ≠ 0)).card≤20) :
    (univ.filter (fun x => w x ≠ 0)).card=18 ∧ (univ.filter (fun x => w x = 1)).card=9 ∧ (univ.filter (fun x => w x = -1)).card=9 ∧
    ∀ l : L, ((univ.filter (fun x => w x = 1)) ∩ (univ.filter (fun x : P => x ∈ l))).card+((univ.filter (fun x => w x = -1)) ∩ (univ.filter (fun x : P => x ∈ l))).card≤3 := by
  classical
  obtain ⟨I,_⟩ := incidence_of_plane pp order (fun l:L => univ.filter (fun x:P => x ∈ l)) (by intro x l; simp)
  have small := minWeight I w zero
  have residue := dual_weight_divisible I w zero
  have h18 : (univ.filter (fun x => w x ≠ 0)).card=18 := by omega
  exact ⟨h18,small.2 h18⟩

/-- No ternary word of weight 19 has constant line sum. -/
theorem no_constant_19 (pp : ProjectivePlane P L) (order : pp.order=12)
    (w : P → ZMod 3) (k : ZMod 3) (constant : ∀ l : L, (∑ x ∈ (univ.filter (fun x : P => x ∈ l)),w x)=k) :
    (univ.filter (fun x => w x ≠ 0)).card ≠ 19 := by
  classical
  let _ := pp
  obtain ⟨I,ov⟩ := incidence_of_plane pp order (fun l:L => univ.filter (fun x:P => x ∈ l)) (by intro x l; simp)
  have reject (v : P → ZMod 3) (h : ∀ l:L, (∑ x ∈ (univ.filter (fun x : P => x ∈ l)),v x)=1) (hw : (univ.filter (fun x => v x ≠ 0)).card=19) : False :=
    no_small_costs I (by rw [ProjectivePlane.card_lines P L,order]; decide)
      (univ.filter (fun x => v x = 1)) (univ.filter (fun x => v x = -1)) (signs v) ((signs_weight v).trans hw)
      (small_cost I ov (block_gram pp order) (block_length pp order) v h hw)
  intro hw
  rcases trits k with rfl|rfl|rfl
  · have := dual_weight_divisible I w constant
    omega
  · exact reject w constant hw
  · apply reject (fun x => -w x)
    · intro l
      rw [sum_neg_distrib,constant,neg_neg]
    · simpa using hw

/-- The ternary code generated by the line incidence vectors of a plane of
order 12 has no Hamming-weight-19 word. -/
theorem no_row_code_19 (pp : ProjectivePlane P L) (order : pp.order=12) (w : P → ZMod 3)
    (word : w ∈ Submodule.span (ZMod 3)
      (Set.range (fun l : L => fun x : P => if x ∈ l then (1 : ZMod 3) else 0))) :
    (univ.filter (fun x => w x ≠ 0)).card ≠ 19 := by
  classical
  have h : ∃ k : ZMod 3, ∀ l : L, (∑ x ∈ (univ.filter (fun x : P => x ∈ l)),w x)=k := by
    induction word using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨m,rfl⟩ := hu
      refine ⟨1,fun l => ?_⟩
      rw [sum_boole]
      have eq : ((univ.filter (fun x : P => x ∈ l))).filter (fun x => x∈m) = (univ.filter (fun x : P => x ∈ l)) ∩ (univ.filter (fun x : P => x ∈ m)) := by
        ext x
        simp
      simpa only [eq] using block_gram pp order l m
    | zero => exact ⟨0,by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨a,ha⟩ := hu
      obtain ⟨b,hb⟩ := hv
      exact ⟨a+b,by simp [Pi.add_apply,sum_add_distrib,ha,hb]⟩
    | smul t u _ hu =>
      obtain ⟨a,ha⟩ := hu
      exact ⟨t*a,by simp [Pi.smul_apply,smul_eq_mul,←mul_sum,ha]⟩
  obtain ⟨k,hk⟩ := h
  exact no_constant_19 pp order w k hk

end Ternary12


namespace Ternary12
open Finset Weight21 Configuration
variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
variable {q : L → Finset P}

private theorem costs22 (I : (∀ x : P, (univ.filter (fun l : L => x ∈ q l)).card = 13) ∧
      (∀ x y : P, x ≠ y → ∃! l, x ∈ q l ∧ y ∈ q l)) (ov : ∀ l m, l ≠ m → (q l ∩ q m).card ≤ 1)
    (rows : ∀ l m, ((q l ∩ q m).card : ZMod 3) = 1) (length : ∀ l, (q l).card=13)
    (w : P → ZMod 3) (sum1 : ∀ l, (∑ x ∈ q l,w x)=1) (hw : (univ.filter (fun x => w x ≠ 0)).card=22) (m : L) :
    (2*((univ.filter (fun x => w x = 1)) ∩ (q m)).card + ((univ.filter (fun x => w x = -1)) ∩ (q m)).card) ≤ 11 ∧ (2*((univ.filter (fun x => w x = 1)) ∩ (q m)).card + ((univ.filter (fun x => w x = -1)) ∩ (q m)).card) %3=2 := by
  let d := (fun x : P => w x - if x ∈ (q m) then 1 else 0)
  have zero (l : L) : (∑ x ∈ q l,d x)=0 := by
    change (∑ x ∈ q l, (w x - if x ∈ q m then 1 else 0)) = 0
    rw [sum_sub_distrib,sum1,sum_boole]
    have eq : (q l).filter (fun x => x∈q m) = q l ∩ q m := by ext; simp
    rw [eq,rows,sub_self]
  have lw := minWeight I d zero
  have e₁ := shift_weight w (q m)
  have e₂ := shift_section w (q m)
  change (univ.filter (fun x => d x ≠ 0)).card + _ = _ at e₁
  change (2*((univ.filter (fun x => w x = 1)) ∩ (q m)).card + ((univ.filter (fun x => w x = -1)) ∩ (q m)).card) + (2*((univ.filter (fun x => d x = -1)) ∩ q m).card + ((univ.filter (fun x => d x = 1)) ∩ q m).card) = _ at e₂
  rw [length,hw] at e₁
  rw [length] at e₂
  have ne18 : (univ.filter (fun x => d x ≠ 0)).card ≠ 18 := by
    intro eq
    have bound := (lw.2 eq).2.2 m
    omega
  have ne21 : (univ.filter (fun x => d x ≠ 0)).card ≠ 21 := by
    intro eq
    exact no_signed I ov (univ.filter (fun x => d x = 1)) (univ.filter (fun x => d x = -1)) (signs d) (balanced zero) ((signs_weight d).trans eq)
  have zn := dual_weight_divisible I d zero
  omega

omit [Fintype P] [DecidableEq L] in
/-- A quadratic polynomial of the signed section counts has a determined sum
over all lines of the plane. Coefficients are twice the natural pair moments. -/
private theorem certificate_sum (I : (∀ x : P, (univ.filter (fun l : L => x ∈ q l)).card = 13) ∧
      (∀ x y : P, x ≠ y → ∃! l, x ∈ q l ∧ y ∈ q l)) (hL : Fintype.card L=157) (A B : Finset P)
    (dis : Disjoint A B) (k i j r s t : ℤ)
    (nonneg : ∀ l:L, let u:ℤ:=(A ∩ q l).card; let v:ℤ:=(B ∩ q l).card;
      0 ≤ 2*k+2*i*u+2*j*v+r*(u*u-u)+2*s*u*v+t*(v*v-v)) :
    0 ≤ 314*k+26*i*A.card+26*j*B.card+r*((A.card:ℤ)^2-A.card)+
        2*s*A.card*B.card+t*((B.card:ℤ)^2-B.card) := by
  have eqA := total I A
  have eqB := total I B
  have eqAA := moment I A A
  have eqBB := moment I B B
  have eqAB := moment I A B
  rw [inter_self] at eqAA eqBB
  rw [disjoint_iff_inter_eq_empty.mp dis,card_empty,mul_zero,add_zero] at eqAB
  have a : (∑ l:L, ((A ∩ q l).card:ℤ))=13*(A.card:ℤ) := by exact_mod_cast eqA
  have b : (∑ l:L, ((B ∩ q l).card:ℤ))=13*(B.card:ℤ) := by exact_mod_cast eqB
  have aa : (∑ l:L, ((A ∩ q l).card:ℤ)*((A ∩ q l).card:ℤ)) =
      (A.card:ℤ)*A.card+12*A.card := by exact_mod_cast eqAA
  have bb : (∑ l:L, ((B ∩ q l).card:ℤ)*((B ∩ q l).card:ℤ)) =
      (B.card:ℤ)*B.card+12*B.card := by exact_mod_cast eqBB
  have ab : (∑ l:L, ((A ∩ q l).card:ℤ)*((B ∩ q l).card:ℤ)) =
      (A.card:ℤ)*B.card := by exact_mod_cast eqAB
  have res := sum_nonneg (s:=(univ:Finset L)) (fun l _ => nonneg l)
  simp only [mul_assoc (2*s),sum_add_distrib,sum_sub_distrib,← mul_sum,
    sum_const,card_univ,hL,nsmul_eq_mul] at res
  rw [a,b,aa,bb,ab] at res
  linear_combination res

private theorem sizes22 : ∀ a b : Fin 23, a.val + b.val = 22 → b.val % 3 = 0 →
    (a.val=22 ∧ b.val=0) ∨ (a.val=19 ∧ b.val=3) ∨ (a.val=16 ∧ b.val=6) ∨
    (a.val=13 ∧ b.val=9) ∨ (a.val=10 ∧ b.val=12) ∨ (a.val=7 ∧ b.val=15) ∨
    (a.val=4 ∧ b.val=18) ∨ (a.val=1 ∧ b.val=21) := by decide

omit [Fintype P] [DecidableEq L] in
private theorem reject22 (I : (∀ x : P, (univ.filter (fun l : L => x ∈ q l)).card = 13) ∧
      (∀ x y : P, x ≠ y → ∃! l, x ∈ q l ∧ y ∈ q l)) (hL : Fintype.card L=157) (A B : Finset P)
    (dis : Disjoint A B) (sz : A.card+B.card=22)
    (hc : ∀ l, let c := 2*(A ∩ q l).card+(B ∩ q l).card; c≤11 ∧ c%3=2) : False := by
  have modl : ∀ l : L, 2*(A ∩ q l).card+(B ∩ q l).card ≡ 2 [MOD 3] := fun l => (hc l).2
  have hm := Nat.ModEq.sum (s:=(univ:Finset L)) (fun l _ => modl l)
  rw [sum_add_distrib,←mul_sum,total I,total I,sum_const,card_univ,hL] at hm
  change (2*(13*A.card)+13*B.card)%3 = 314%3 at hm
  have bc : B.card%3=0 := by omega
  have cases := sizes22 ⟨A.card,by omega⟩ ⟨B.card,by omega⟩ sz bc
  have localCheck (a b : ℕ) (k i j r s t : ℤ) (ha : A.card=a) (hb : B.card=b)
      (table : ∀ u v : Fin 12, u.val≤a → v.val≤b → 2*u.val+v.val≤11 → (2*u.val+v.val)%3=2 →
        0 ≤ 2*k+2*i*(u.val:ℤ)+2*j*(v.val:ℤ)+r*((u.val:ℤ)*u.val-u.val)+
          2*s*(u.val:ℤ)*v.val+t*((v.val:ℤ)*v.val-v.val)) :
      0 ≤ 314*k+26*i*(a:ℤ)+26*j*(b:ℤ)+r*((a:ℤ)^2-a)+2*s*a*b+t*((b:ℤ)^2-b) := by
    rw [← ha, ← hb]
    apply certificate_sum I hL A B dis
    intro l
    have hc' := hc l
    dsimp only at hc'
    have ua : (A ∩ q l).card≤a := ha ▸ card_le_card inter_subset_left
    have vb : (B ∩ q l).card≤b := hb ▸ card_le_card inter_subset_left
    exact table ⟨(A ∩ q l).card,by omega⟩ ⟨(B ∩ q l).card,by omega⟩ ua vb hc'.1 hc'.2
  rcases cases with h|h|h|h|h|h|h|h
  · have := localCheck 22 0 2 (-2) 0 1 0 0 h.1 h.2 (by decide)
    norm_num at this
  · have := localCheck 19 3 0 0 (-2) 0 1 4 h.1 h.2 (by decide)
    norm_num at this
  · have := localCheck 16 6 (-3) 3 (-2) (-1) 0 7 h.1 h.2 (by decide)
    norm_num at this
  · have := localCheck 13 9 (-2) 2 0 0 (-1) 2 h.1 h.2 (by decide)
    norm_num at this
  · have := localCheck 10 12 (-1) 1 0 1 (-1) 1 h.1 h.2 (by decide)
    norm_num at this
  · have := localCheck 7 15 (-1) 1 0 1 (-1) 1 h.1 h.2 (by decide)
    norm_num at this
  · have := localCheck 4 18 (-1) 1 0 1 (-1) 1 h.1 h.2 (by decide)
    norm_num at this
  · have := localCheck 1 21 (-2) 2 1 (-2) (-1) 0 h.1 h.2 (by decide)
    norm_num at this

end Ternary12
namespace Ternary12
open Finset Weight21 Configuration
variable {P L : Type*} [Fintype P] [Fintype L] [Membership P L]
    [DecidableRel (fun (x : P) (l : L) => x ∈ l)]

/-- No ternary word of weight 22 has constant line sum. -/
theorem no_constant_22 (pp : ProjectivePlane P L) (order : pp.order=12)
    (w : P → ZMod 3) (k : ZMod 3) (constant : ∀ l : L, (∑ x ∈ (univ.filter (fun x : P => x ∈ l)),w x)=k) :
    (univ.filter (fun x => w x ≠ 0)).card ≠ 22 := by
  classical
  let _ := pp
  obtain ⟨I,ov⟩ := incidence_of_plane pp order (fun l:L => univ.filter (fun x:P => x ∈ l)) (by intro x l; simp)
  have reject (v : P → ZMod 3) (h : ∀ l:L, (∑ x ∈ (univ.filter (fun x : P => x ∈ l)),v x)=1) (hw : (univ.filter (fun x => v x ≠ 0)).card=22) : False :=
    reject22 I (by rw [ProjectivePlane.card_lines P L,order]; decide)
      (univ.filter (fun x => v x = 1)) (univ.filter (fun x => v x = -1)) (signs v) ((signs_weight v).trans hw)
      (costs22 I ov (block_gram pp order) (block_length pp order) v h hw)
  intro hw
  rcases trits k with rfl|rfl|rfl
  · have := dual_weight_divisible I w constant
    omega
  · exact reject w constant hw
  · apply reject (fun x => -w x)
    · intro l
      rw [sum_neg_distrib,constant,neg_neg]
    · simpa using hw

/-- The ternary code generated by the line incidence vectors of a plane of
order 12 has no Hamming-weight-22 word. -/
theorem no_row_code_22 (pp : ProjectivePlane P L) (order : pp.order=12) (w : P → ZMod 3)
    (word : w ∈ Submodule.span (ZMod 3)
      (Set.range (fun l : L => fun x : P => if x ∈ l then (1 : ZMod 3) else 0))) :
    (univ.filter (fun x => w x ≠ 0)).card ≠ 22 := by
  classical
  have h : ∃ k : ZMod 3, ∀ l : L, (∑ x ∈ (univ.filter (fun x : P => x ∈ l)),w x)=k := by
    induction word using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨m,rfl⟩ := hu
      refine ⟨1,fun l => ?_⟩
      rw [sum_boole]
      have eq : ((univ.filter (fun x : P => x ∈ l))).filter (fun x => x∈m) = (univ.filter (fun x : P => x ∈ l)) ∩ (univ.filter (fun x : P => x ∈ m)) := by
        ext x
        simp
      simpa only [eq] using block_gram pp order l m
    | zero => exact ⟨0,by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨a,ha⟩ := hu
      obtain ⟨b,hb⟩ := hv
      exact ⟨a+b,by simp [Pi.add_apply,sum_add_distrib,ha,hb]⟩
    | smul t u _ hu =>
      obtain ⟨a,ha⟩ := hu
      exact ⟨t*a,by simp [Pi.smul_apply,smul_eq_mul,←mul_sum,ha]⟩
  obtain ⟨k,hk⟩ := h
  exact no_constant_22 pp order w k hk

end Ternary12

end Erdos723Order12

/-- The cyclic perfect difference set conjecture. Each nonzero residue has a unique
ordered representation as a difference. The cardinality of the generating set
is one more than the proposed order. The residual orders pass the
valuation, occupancy and second-moment tests on all self-conjugate quotients
of the point group. -/
def H1 : Prop :=
  ∀ (n : ℕ), 1 < n →
    (∀ p : ℕ, p.Prime → p ∣ n → ∀ d m : ℕ, 1 < d → n^2+n+1 = d*m →
      ∀ j : ℕ, 0 < j → (p : ZMod d)^j = -1 →
      Even (n.factorization p) ∧ d*(m%p) ≤ n+1 ∧
      ∀ r : ℕ, m ≡ r [MOD p] → (2*r+p)*(n+1) ≤ m+n+d*(r*(r+p))) →
    ∀ D : Finset (ZMod (n^2 + n + 1)),
    D.card = n + 1 →
    (∀ g : ZMod (n^2 + n + 1), g ≠ 0 →
      ∃! ab : ZMod (n^2 + n + 1) × ZMod (n^2 + n + 1),
        ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1 - ab.2 = g) →
    IsPrimePow n

namespace EvenSetMoment
open Finset

/-- The line corrections in binomial moments 13 and 14 strengthen the
small-member bound for a two-modulo-four family on 157 points to 50. -/
theorem small_weight_corrected {P : Type*} [Fintype P] [DecidableEq P]
    (size : Fintype.card P = 157) (E : Finset (Finset P)) (nonempty : E.Nonempty)
    (residue : ∀ X ∈ E, X.card % 4 = 2)
    (mom : ∀ j : ℕ, j ≤ 14 →
      (∑ X ∈ E, X.card.choose j) * 2^j +
        E.card * (if 13 ≤ j then 157*(144 : ℕ).choose (j-13) else 0) =
        E.card * (157 : ℕ).choose j) :
    ∃ X ∈ E, X.card ≤ 50 := by
  classical
  -- Newton coefficients, scaled by 2^(15-j), of minus the product with
  -- roots 54, 58, 62, 66, 70, 74, 78, 82, 86, 90, 94, 98, 102, 154.
  let coeff : Fin 15 → ℤ := ![
    -15583367431621596118998476390400, 1289818370990315874534104678400, -99941255305799162970735820800,
    7206262089006290714295091200, -480141686340961338710016000, 29314553961859546822041600,
    -1623465274334689052467200, 80537751136843525324800, -3522467504216973312000,
    133029873964328140800, -4216687611546009600, 107661752316518400,
    -2075092411392000, 26826005606400, -174356582400]
  let value (w : ℕ) : ℤ := ∑ j : Fin 15, coeff j * (2:ℤ)^j.val * (w.choose j.val : ℤ)
  let correction (j : ℕ) : ℕ := if 13≤j then 157*(144 : ℕ).choose (j-13) else 0
  have positive : ∀ n : Fin 26, 0 ≤ value (54+4*n.val) := by
    dsimp only [value,coeff]
    simp_rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  have negative : (∑ j : Fin 15, coeff j * (((157 : ℕ).choose j.val : ℤ) - correction j.val)) =
      -567621092054016000 := by
    dsimp only [coeff,correction]
    simp_rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  have moment (j : Fin 15) :
      (∑ X ∈ E, (X.card.choose j.val : ℤ)) * 2^j.val =
        (E.card : ℤ) * (((157 : ℕ).choose j.val : ℤ) - correction j.val) := by
    have h : (∑ X ∈ E, (X.card.choose j.val : ℤ)) * 2^j.val +
        (E.card : ℤ) * correction j.val = (E.card : ℤ) * (157 : ℕ).choose j.val := by
      exact_mod_cast (mom j.val (by omega))
    linear_combination h
  have total : (∑ X ∈ E, value X.card) =
      (E.card : ℤ) * (∑ j : Fin 15, coeff j * (((157 : ℕ).choose j.val : ℤ) - correction j.val)) := by
    simp_rw [value]
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.mul_sum]
    linear_combination coeff j * moment j
  by_contra! large
  have lower : 0 ≤ ∑ X ∈ E, value X.card := by
    apply Finset.sum_nonneg
    intro X hX
    have bound := X.card_le_univ
    have hm := residue X hX
    have hl := large X hX
    let n : Fin 26 := ⟨(X.card-54)/4,by omega⟩
    have hcard : X.card = 54+4*n.val := by dsimp [n]; omega
    rw [hcard]
    exact positive n
  rw [total,negative] at lower
  have pos : 0 < (E.card : ℤ) := by exact_mod_cast Finset.card_pos.mpr nonempty
  omega

end EvenSetMoment

namespace Erdos723Order12.BinaryProjection
open Finset Configuration
open scoped symmDiff

section Count
variable {P L : Type*} [Fintype L] [DecidableEq P]
variable (D : { block : L → Finset P //
  (∀ l, (block l).card = 13) ∧
  (∀ x : P, (univ.filter fun l => x ∈ block l).card = 13) ∧
  Fintype.card L = 157 ∧
  (∀ l m, l ≠ m → (block l ∩ block m).card = 1) ∧
  (∀ x y, x ≠ y → ∃! l, x ∈ block l ∧ y ∈ block l) })

private theorem disjoint_line {S : Finset P} (hs : S.card ≤ 12) : ∃ m, S ∩ D.val m = ∅ := by
  classical
  let blocked := S.biUnion (fun x => univ.filter (fun l => x ∈ D.val l))
  have hsize : blocked.card ≤ 12*(13) := calc
    blocked.card ≤ _ := card_biUnion_le
    _ = S.card*(13) := sum_const_nat (fun x _ => D.property.2.1 x)
    _ ≤ _ := Nat.mul_le_mul_right _ hs
  have notall : ∃ m : L, m ∉ blocked := by
    by_contra! h
    have heq := eq_univ_iff_forall.mpr h
    rw [heq,card_univ,D.property.2.2.1] at hsize
    omega
  obtain ⟨m,hm⟩ := notall
  refine ⟨m,eq_empty_iff_forall_notMem.mpr ?_⟩
  intro x hx
  have ⟨hxs,hxl⟩ := mem_inter.mp hx
  exact hm (mem_biUnion.mpr ⟨x,hxs,mem_filter.mpr ⟨mem_univ _,hxl⟩⟩)

/-- At most 13 selected points always have a tangent through each selected point. -/
theorem tangent {S : Finset P} (hs : S.card ≤ 13) {x : P} (hx : x ∈ S) :
    ∃ l : L, D.val l ∩ S = {x} := by
  classical
  have pos : 0 < (univ.filter fun l => x ∈ D.val l).card := by rw [D.property.2.1]; omega
  obtain ⟨m,_⟩ := card_pos.mp pos
  let join (y : P) : L := if h : x ≠ y then (D.property.2.2.2.2 x y h).exists.choose else m
  let bad := (S.erase x).image join
  let pen := univ.filter (fun l => x ∈ D.val l)
  have more : ¬ pen ⊆ bad := by
    intro h
    have low : pen.card = 13 := D.property.2.1 x
    have high : bad.card ≤ (S.erase x).card := card_image_le
    rw [card_erase_of_mem hx] at high
    have contra := card_le_card h
    omega
  obtain ⟨l,hl,hgood⟩ := not_subset.mp more
  have xl : x ∈ D.val l := (mem_filter.mp hl).2
  refine ⟨l,?_⟩
  ext y
  constructor
  · intro hym
    have ⟨yl,ys⟩ := mem_inter.mp hym
    apply mem_singleton.mpr
    by_contra yx
    have xy : x ≠ y := Ne.symm yx
    have j : join y = l := (D.property.2.2.2.2 x y xy).unique (by simpa [join,xy] using
      (D.property.2.2.2.2 x y xy).exists.choose_spec) ⟨xl,yl⟩
    exact hgood (mem_image.mpr ⟨y,mem_erase.mpr ⟨yx,ys⟩,j⟩)
  · rintro hy
    obtain rfl := mem_singleton.mp hy
    exact mem_inter.mpr ⟨xl,hx⟩

/-- The two-line toggle supported only at `x` on the prescribed set. -/
theorem isolating_lines {S : Finset P} (hs : S.card ≤ 12) {x : P} (hx : x ∈ S) :
    ∃ l m : L, l ≠ m ∧ (D.val l ∩ S = {x}) ∧ (D.val m ∩ S = ∅) := by
  obtain ⟨l,hl⟩ := tangent D (by omega : S.card ≤ 13) hx
  obtain ⟨m,hm⟩ := disjoint_line D hs
  have hme : D.val m ∩ S = ∅ := (inter_comm _ _).trans hm
  refine ⟨l,m,?_,hl,hme⟩
  rintro rfl
  rw [hme] at hl
  simp at hl


private theorem symm_card (A B : Finset P) :
    (A ∆ B).card + 2*(A ∩ B).card = A.card+B.card := by
  have sub : A ∩ B ⊆ A ∪ B := inter_subset_left.trans subset_union_left
  have del := card_sdiff_add_card_eq_card sub
  have add := card_union_add_card_inter A B
  rw [symmDiff_eq_sup_sdiff_inf]
  change ((A ∪ B) \ (A ∩ B)).card + 2*(A ∩ B).card = _
  omega

private theorem sec (A B S : Finset P) : (A ∆ B) ∩ S = (A ∩ S) ∆ (B ∩ S) := inf_symmDiff_distrib_right _ _ _

private theorem odd_inter (l m : L) : (D.val l ∩ D.val m).card % 2 = 1 := by
  by_cases h : l = m
  · subst m
    rw [inter_self,D.property.1]
  · rw [D.property.2.2.2.1 l m h]

private theorem even_difference (l m : L) : (∀ k, 2 ∣ ((D.val l ∆ D.val m) ∩ D.val k).card) := by
  intro k
  rw [sec]
  have h := symm_card (D.val l ∩ D.val k) (D.val m ∩ D.val k)
  have hl := odd_inter D l k
  have hm := odd_inter D m k
  omega

private theorem shift_even {B U : Finset P} (hb : (∀ k, 2 ∣ (B ∩ D.val k).card)) (hu : (∀ k, 2 ∣ (U ∩ D.val k).card)) : (∀ k, 2 ∣ ((B ∆ U) ∩ D.val k).card) := by
  intro k
  rw [sec]
  have h := symm_card (B ∩ D.val k) (U ∩ D.val k)
  have hl := hb k
  have hr := hu k
  omega

private theorem shift_residue {B : Finset P} (hb : (∀ k, 2 ∣ (B ∩ D.val k).card)) {l m : L} (ne : l ≠ m) :
    (B ∆ (D.val l ∆ D.val m)).card % 4 = B.card % 4 := by
  let U := D.val l ∆ D.val m
  have hd := symm_card (D.val l) (D.val m)
  rw [D.property.1,D.property.1,D.property.2.2.2.1 l m ne] at hd
  have hi := symm_card (B ∩ D.val l) (B ∩ D.val m)
  have dist : B ∩ U = (B ∩ D.val l) ∆ (B ∩ D.val m) := inf_symmDiff_distrib_left _ _ _
  rw [← dist] at hi
  have hl := hb l
  have hm := hb m
  have hb' := symm_card B U
  change U.card + 2*1 = 13+13 at hd
  change (B ∆ U).card % 4 = B.card % 4
  omega

/-- A nonempty even support has size at least 14. -/
theorem even_lower_data {B : Finset P} (hb : (∀ k, 2 ∣ (B ∩ D.val k).card)) (hne : B.Nonempty) : 14 ≤ B.card := by
  by_contra! small
  obtain ⟨x,hx⟩ := hne
  obtain ⟨l,hl⟩ := tangent D (by omega : B.card ≤ 13) hx
  have one := hb l
  rw [inter_comm,hl,card_singleton] at one
  omega



variable (c : Nat) (E : Finset (Finset P))
variable (hE : ∀ B, B ∈ E ↔ (∀ l, 2 ∣ (B ∩ D.val l).card) ∧ B.card % 4 = c)

include hE in
private theorem shift_family {l m : L} (ne : l ≠ m) (B : Finset P) :
    B ∈ E ↔ B ∆ (D.val l ∆ D.val m) ∈ E := by
  let U := D.val l ∆ D.val m
  have fwd (X : Finset P) (h : X ∈ E) : X ∆ U ∈ E := by
    obtain ⟨ev,res⟩ := (hE X).mp h
    exact (hE _).mpr ⟨shift_even D ev (even_difference D l m),(shift_residue D ev ne).trans res⟩
  refine ⟨fwd B,fun h => ?_⟩
  simpa only [symmDiff_symmDiff_cancel_right] using fwd (B ∆ U) h

include hE in
private theorem flip_fibre {S : Finset P} (small : S.card ≤ 12)
    {x : P} (hx : x ∈ S) (T : Finset P) : (E.filter (fun B => B ∩ S = T)).card =
    (E.filter (fun B => B ∩ S = T ∆ {x})).card := by
  classical
  obtain ⟨l,m,ne,hl,hm⟩ := isolating_lines D small hx
  let U := D.val l ∆ D.val m
  have coord : U ∩ S = {x} := by
    change (D.val l ∆ D.val m) ∩ S = {x}
    rw [sec,hl,hm]; simp
  have inv : Function.Involutive (fun B : Finset P => B ∆ U) := fun _ => symmDiff_symmDiff_cancel_right _ _
  apply card_bijective _ inv.bijective
  intro B
  simp only [mem_filter,sec,coord]
  have one : Function.Involutive (fun Y : Finset P => Y ∆ {x}) := fun _ => symmDiff_symmDiff_cancel_right _ _
  rw [← one.injective.eq_iff (a := B ∩ S) (b := T)]
  exact and_congr_left (fun _ => shift_family D c E hE ne B)

include hE in
private theorem all_ones_data {S : Finset P} (small : S.card ≤ 12) :
    (E.filter (fun B => S ⊆ B)).card * 2^S.card = E.card := by
  classical
  let fibre (T : Finset P) := E.filter (fun B => B ∩ S = T)
  have base (U : Finset P) (hu : U ⊆ S) : (fibre ∅).card = (fibre U).card := by
    induction U using Finset.induction_on with
    | empty => rfl
    | @insert x U hx ih =>
      have hsub := insert_subset_iff.mp hu
      have hdiff : U ∆ {x} = insert x U := by ext y; simp [symmDiff_def]; grind
      exact (ih hsub.2).trans (hdiff ▸ flip_fibre D c E hE small hsub.1 U)
  have eq := card_eq_sum_card_fiberwise (s := E) (t := S.powerset)
    (f := fun B => B ∩ S) (fun _ _ => mem_powerset.mpr inter_subset_right)
  change E.card = ∑ R ∈ S.powerset,(fibre R).card at eq
  have h := sum_const_nat (s := S.powerset) (f := fun R => (fibre R).card)
    (fun R hR => (base R (mem_powerset.mp hR)).symm.trans (base S Subset.rfl))
  rw [h,card_powerset,mul_comm] at eq
  have hf : E.filter (fun B => S ⊆ B) = fibre S := by ext B; simp [fibre,inter_eq_right]
  rw [hf]
  exact eq.symm
private theorem character_product (X T : Finset P) : ((-1 : ℤ) ^ (T \ X).card) =
    ∏ x ∈ T, if x ∈ X then (1:ℤ) else -1 := by
  classical
  rw [Finset.prod_ite]
  simp only [prod_const_one,one_mul,prod_const]
  have sets : T.filter (fun x => x ∉ X) = T \ X := by ext x; simp
  rw [sets]

include hE in
/-- An odd intersection with a switch makes the character sum vanish. -/
private theorem cancel (T : Finset P) {l m : L}
    (flip : (T ∩ D.val l).card % 2 ≠ (T ∩ D.val m).card % 2) :
    (∑ X ∈ E, ((-1 : ℤ) ^ (T \ X).card)) = 0 := by
  classical
  have ne : l ≠ m := by rintro rfl; exact flip rfl
  let U := D.val l ∆ D.val m
  have uparity : (T ∩ U).card % 2 = 1 := by
    have e := symm_card (T ∩ D.val l) (T ∩ D.val m)
    have dist : T ∩ U = (T ∩ D.val l) ∆ (T ∩ D.val m) := inf_symmDiff_distrib_left _ _ _
    rw [← dist] at e
    omega
  have inv : Function.Involutive (fun X : Finset P => X ∆ U) := fun _ => symmDiff_symmDiff_cancel_right _ _
  have neg (X : Finset P) : ((-1 : ℤ) ^ (T \ X).card) = -((-1 : ℤ) ^ (T \ (X ∆ U)).card) := by
    have e := symm_card (T ∩ X) (T ∩ U)
    have dist : T ∩ (X ∆ U) = (T ∩ X) ∆ (T ∩ U) := inf_symmDiff_distrib_left _ _ _
    rw [← dist] at e
    have a := card_sdiff_add_card_inter T X
    have b := card_sdiff_add_card_inter T (X ∆ U)
    simp only [neg_one_pow_eq_ite,Nat.even_iff]
    split_ifs <;> omega
  have h := Finset.sum_bijective (s := E) (t := E) (f := fun X => ((-1 : ℤ) ^ (T \ X).card))
    (g := fun X => -((-1 : ℤ) ^ (T \ X).card)) (fun X => X ∆ U) inv.bijective (shift_family D c E hE ne) (fun X _ => neg X)
  rw [Finset.sum_neg_distrib] at h
  omega

/-- Expand the all-ones pattern on S by its signs. -/
private theorem expansion (X S : Finset P) :
    (if S ⊆ X then (2:ℤ)^S.card else 0) = ∑ T ∈ S.powerset, ((-1 : ℤ) ^ (T \ X).card) := by
  classical
  simp_rw [character_product]
  rw [← Finset.prod_one_add]
  by_cases h : S ⊆ X
  · rw [if_pos h,← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro x hx
    simp [h hx]
  · rw [if_neg h]
    obtain ⟨x,hx,hn⟩ := Finset.not_subset.mp h
    exact (Finset.prod_eq_zero hx (by simp [hn])).symm

include hE in
private theorem uniform_when_switches (S : Finset P)
    (switches : ∀ T ⊆ S, T.Nonempty → ∃ l m, (T ∩ D.val l).card % 2 ≠ (T ∩ D.val m).card % 2) :
    (E.filter fun X => S ⊆ X).card * 2^S.card = E.card := by
  classical
  have total : (∑ X ∈ E, if S ⊆ X then (2:ℤ)^S.card else 0) =
      ∑ T ∈ S.powerset, ∑ X ∈ E, ((-1 : ℤ) ^ (T \ X).card) := by
    simp_rw [expansion]
    rw [Finset.sum_comm]
  have reduced : (∑ T ∈ S.powerset, ∑ X ∈ E, ((-1 : ℤ) ^ (T \ X).card)) = E.card := by
    rw [Finset.sum_eq_single ∅]
    · simp
    · intro T hT ne
      obtain ⟨l,m,flip⟩ := switches T (mem_powerset.mp hT) (nonempty_iff_ne_empty.mpr ne)
      exact cancel D c E hE T flip
    · simp
  rw [reduced,← Finset.sum_filter] at total
  exact_mod_cast (show (↑((E.filter fun X => S ⊆ X).card * 2^S.card) : ℤ) = ↑E.card by simpa using total)

private theorem residual_even (T : Finset P) (odd : ∀ m, (T ∩ D.val m).card % 2 = 1)
    (l : L) : (∀ m, 2 ∣ ((T ∆ D.val l) ∩ D.val m).card) := by
  intro m
  have hsection : (T ∆ D.val l) ∩ D.val m =
      (T ∩ D.val m) ∆ (D.val l ∩ D.val m) := inf_symmDiff_distrib_right _ _ _
  rw [hsection]
  let A := T ∩ D.val m
  let B := D.val l ∩ D.val m
  have ha : A.card % 2 = 1 := odd m
  have hb : B.card % 2 = 1 := by
    by_cases h : l=m
    · subst m
      simp [B,D.property.1]
    · simp [B,D.property.2.2.2.1 l m h]
  have sz : (A ∆ B).card + (A ∩ B).card = (A ∪ B).card := by
    rw [symmDiff_eq_sup_sdiff_inf]
    exact card_sdiff_add_card_eq_card (inter_subset_left.trans subset_union_left)
  have both := card_union_add_card_inter A B
  change 2 ∣ (A ∆ B).card
  omega

/-- If a line contains an unmarked point, the other twelve lines
through that point require twelve different marked points outside the block. -/
private theorem off_line (T : Finset P) (odd : ∀ m, (T ∩ D.val m).card % 2 = 1)
    (l : L) (x : P) (xl : x ∈ D.val l) (xt : x ∉ T) : 12 ≤ (T \ D.val l).card := by
  classical
  let j (y : P) : L := if ne : x ≠ y then (D.property.2.2.2.2 x y ne).exists.choose else l
  let pen := univ.filter fun m => x ∈ D.val m
  have mem : l ∈ pen := mem_filter.mpr ⟨mem_univ _,xl⟩
  have sub : pen.erase l ⊆ (T \ D.val l).image j := by
    intro m hm
    obtain ⟨ml,mp⟩ := mem_erase.mp hm
    have xm : x ∈ D.val m := (mem_filter.mp mp).2
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (T ∩ D.val m).card by have := odd m; omega)
    obtain ⟨yt,ym⟩ := mem_inter.mp hy
    have ne : x ≠ y := fun eq => xt (eq ▸ yt)
    have out : y ∉ D.val l := fun yl => ml ((D.property.2.2.2.2 x y ne).unique ⟨xm,ym⟩ ⟨xl,yl⟩)
    have jm : j y = m := (D.property.2.2.2.2 x y ne).unique
      (by simpa [j,ne] using (D.property.2.2.2.2 x y ne).exists.choose_spec) ⟨xm,ym⟩
    exact mem_image.mpr ⟨y,mem_sdiff.mpr ⟨yt,out⟩,jm⟩
  have bound := (card_le_card sub).trans card_image_le
  rw [card_erase_of_mem mem] at bound
  have hpen : pen.card = 12+1 := D.property.2.1 x
  omega

/-- A nonempty constant-parity support of size at most fourteen is a line or
an even set of size exactly fourteen. -/
private theorem classify (T : Finset P) (small : T.card ≤ 14) (hne : T.Nonempty)
    (constant : ∀ l m, (T ∩ D.val l).card % 2 = (T ∩ D.val m).card % 2) :
    (∃ l, T = D.val l) ∨ (T.card = 14 ∧ (∀ k, 2 ∣ (T ∩ D.val k).card)) := by
  classical
  by_cases even : (∀ k, 2 ∣ (T ∩ D.val k).card)
  · have low := even_lower_data D even hne
    exact Or.inr ⟨by omega,even⟩
  left
  by_contra! different
  have odd (l : L) : (T ∩ D.val l).card % 2 = 1 := by
    by_contra hi
    apply even
    intro m
    have h := constant m l
    omega
  have thin (l : L) : (T ∩ D.val l).card = 1 := by
    have missing : ¬ D.val l ⊆ T := by
      intro sub
      have diff : (T \ D.val l).Nonempty := sdiff_nonempty.mpr (fun h => different l (Subset.antisymm h sub))
      have hsym : T ∆ D.val l = T \ D.val l := by
        rw [symmDiff_eq_sup_sdiff_inf,sup_eq_left.mpr sub,inf_eq_right.mpr sub]
      have ev := residual_even D T odd l
      rw [hsym] at ev
      have lower := even_lower_data D ev diff
      have sz := card_sdiff_add_card_eq_card sub
      rw [D.property.1] at sz
      omega
    obtain ⟨x,xl,xt⟩ := not_subset.mp missing
    have n := off_line D T odd l x xl xt
    have h := card_sdiff_add_card_inter T (D.val l)
    have parity := odd l
    omega
  have one : T.card ≤ 1 := card_le_one.mpr (by
    intro x hx y hy
    by_contra ne
    obtain ⟨l,⟨xl,yl⟩,_⟩ := D.property.2.2.2.2 x y ne
    exact ne (card_le_one.mp (Nat.le_of_eq (thin l)) x (mem_inter.mpr ⟨hx,xl⟩)
      y (mem_inter.mpr ⟨hy,yl⟩)))
  obtain ⟨x,hx⟩ := hne
  obtain ⟨_,m,_,_,empty⟩ := isolating_lines D (show T.card ≤ 12 by omega) hx
  have contra := thin m
  rw [inter_comm,empty,card_empty] at contra
  contradiction


include hE in
/-- With no size-fourteen even set, the only obstruction to projecting on
at most fourteen coordinates is containment of a full line. -/
private theorem corrected_local (no14 : ∀ T : Finset P, T.card = 14 → ¬ (∀ m, 2 ∣ (T ∩ D.val m).card))
    (S : Finset P) (small : S.card ≤ 14) :
    (E.filter fun X => S ⊆ X).card * 2^S.card +
      E.card * (univ.filter fun l => D.val l ⊆ S).card = E.card := by
  classical
  by_cases contains : ∃ l, D.val l ⊆ S
  · obtain ⟨l,hl⟩ := contains
    have unique : (univ.filter fun m => D.val m ⊆ S) = {l} := by
      ext m
      simp only [mem_filter, mem_univ,true_and,mem_singleton]
      constructor
      · intro hm
        by_contra diff
        have bound := card_le_card (Finset.union_subset hm hl)
        have sum := card_union_add_card_inter (D.val m) (D.val l)
        rw [D.property.1,D.property.1,D.property.2.2.2.1 m l diff] at sum
        omega
      · rintro rfl
        exact hl
    have empty : (E.filter fun X => S ⊆ X) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro B hB
      have ⟨hf,inc⟩ := mem_filter.mp hB
      have bad := ((hE _).mp hf).1 l
      rw [inter_eq_right.mpr (hl.trans inc), D.property.1] at bad
      omega
    simp [unique,empty]
  · have empty : (univ.filter fun l => D.val l ⊆ S) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro l hl
      exact contains ⟨l,(mem_filter.mp hl).2⟩
    rw [empty, card_empty, Nat.mul_zero,Nat.add_zero]
    apply uniform_when_switches D c E hE
    intro T sub ne
    by_contra! constant
    rcases classify D T ((card_le_card sub).trans small) ne constant with ⟨l,eq⟩ | ⟨sz,ev⟩
    · exact contains ⟨l,eq ▸ sub⟩
    · exact no14 T sz ev


private theorem indicator {α : Type*} (A : Finset α) (p : α → Prop) [DecidablePred p] :
    (A.filter p).card = ∑ x ∈ A, if p x then (1:ℕ) else 0 := by simp

/-- Summing the local counts over all j-subsets counts each member by its
j-subsets. Each contained line contributes a choice from the 144 off-line
points, after its thirteen incident points have been included. -/
private theorem corrected_count [Fintype P] (size : Fintype.card P = 157) (E : Finset (Finset P))
    (localCount : ∀ S : Finset P, S.card ≤ 14 →
      (E.filter (fun X => S ⊆ X)).card * 2^S.card +
        E.card * (Finset.univ.filter (fun l => D.val l ⊆ S)).card = E.card)
    (j : ℕ) (hj : j≤14) :
    (∑ X ∈ E, X.card.choose j) * 2^j +
      E.card * (if 13 ≤ j then 157*(144 : ℕ).choose (j-13) else 0) =
      E.card * (157 : ℕ).choose j := by
  classical
  let T := (univ : Finset P).powersetCard j
  have sizeT (S : Finset P) (hS : S∈T) : S.card=j := (mem_powersetCard.mp hS).2
  have inner (X : Finset P) :
      (∑ S ∈ T, if S ⊆ X then 1 else 0) = X.card.choose j := by
    rw [← indicator,←card_powersetCard]
    congr 1
    ext S
    simp [T,and_comm]
  have members : (∑ S ∈ T, (E.filter (fun X => S⊆X)).card) = ∑ X ∈ E,X.card.choose j := by
    simp_rw [indicator]
    rw [sum_comm]
    exact sum_congr rfl (fun X _ => inner X)
  have containing (l : L) : (∑ S ∈ T, if D.val l ⊆ S then 1 else 0) =
      (if 13≤j then (144:ℕ).choose (j-13) else 0) := by
    rw [← indicator]
    by_cases large : 13≤j
    · rw [if_pos large,card_filter_powersetCard_subset (D.val l) univ j (subset_univ _)
          (by simpa [D.property.1] using large),card_univ,size,D.property.1]
    · rw [if_neg large,card_eq_zero]
      apply eq_empty_iff_forall_notMem.mpr
      intro S hs
      have small := card_le_card (mem_filter.mp hs).2
      rw [D.property.1,sizeT S (mem_filter.mp hs).1] at small
      omega
  have blocks : (∑ S ∈ T, (univ.filter (fun l:L => D.val l ⊆ S)).card) =
      (if 13≤j then 157*(144:ℕ).choose (j-13) else 0) := by
    simp_rw [indicator]
    rw [sum_comm]
    simp_rw [containing]
    by_cases large : 13≤j <;> simp [large,D.property.2.2.1]
  have h := sum_congr (s₁:=T) rfl (fun S hS => by
    have he := localCount S ((sizeT S hS).trans_le hj)
    simpa only [sizeT S hS] using he)
  rw [sum_add_distrib,←sum_mul,←mul_sum,members,blocks,sum_const] at h
  simpa [T,card_powersetCard,size,Nat.mul_comm] using h


end Count

section Plane
variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P]
  [Membership P L] [DecidableRel (fun (x : P) (l : L) => x ∈ l)]

private theorem plane_data (pp : ProjectivePlane P L) (ord : pp.order = 12) :
    ∃ D : { block : L → Finset P //
  (∀ l, (block l).card = 13) ∧
  (∀ x : P, (univ.filter fun l => x ∈ block l).card = 13) ∧
  Fintype.card L = 157 ∧
  (∀ l m, l ≠ m → (block l ∩ block m).card = 1) ∧
  (∀ x y, x ≠ y → ∃! l, x ∈ block l ∧ y ∈ block l) }, ∀ x l, x ∈ D.val l ↔ x ∈ l := by
  classical
  let _ := pp
  let block (l : L) := univ.filter (fun x : P => x ∈ l)
  have mem (x : P) (l : L) : x ∈ block l ↔ x ∈ l := by simp [block]
  refine ⟨⟨block,?_,?_,?_,?_,?_⟩,mem⟩
  · intro l
    simpa [block,pointCount,Nat.card_eq_fintype_card,Fintype.card_subtype,ord] using
      (ProjectivePlane.pointCount_eq P l)
  · intro x
    simpa [mem,lineCount,Nat.card_eq_fintype_card,Fintype.card_subtype,ord] using
      (ProjectivePlane.lineCount_eq L x)
  · simpa [ord] using ProjectivePlane.card_lines P L
  · intro l m ne
    apply card_eq_one_iff_existsUnique.mpr
    simpa only [mem_inter,mem] using HasPoints.existsUnique_point P L l m ne
  · intro x y ne
    simpa only [mem] using HasLines.existsUnique_line P L x y ne

/-- Uniform containment counts in a given weight-residue class of binary dual supports. -/
theorem all_ones (pp : ProjectivePlane P L) (ord : pp.order = 12) (c : Nat) (E : Finset (Finset P))
    (hE : ∀ B, B ∈ E ↔ (∀ l : L, 2 ∣ (B.filter (fun x => x ∈ l)).card) ∧ B.card%4 = c)
    (S : Finset P) (small : S.card ≤ 12) : (E.filter (fun B => S ⊆ B)).card * 2^S.card = E.card := by
  classical
  obtain ⟨D,mem⟩ := plane_data pp ord
  have trace (B : Finset P) (l : L) : B ∩ D.val l = B.filter (fun x => x ∈ l) := by
    ext x; simp [mem]
  apply all_ones_data D c E _ small
  simpa only [trace] using hE

/-- A nonempty binary dual support has at least fourteen points. -/
theorem even_lower (pp : ProjectivePlane P L) (ord : pp.order = 12) (B : Finset P)
    (even : ∀ l : L, 2 ∣ (B.filter (fun x => x ∈ l)).card) (ne : B.Nonempty) : 14 ≤ B.card := by
  classical
  obtain ⟨D,mem⟩ := plane_data pp ord
  apply even_lower_data D _ ne
  intro l
  have trace : B ∩ D.val l = B.filter (fun x => x ∈ l) := by ext x; simp [mem]
  rw [trace]
  exact even l
/-- The corrected fourteenth binomial moment guarantees a support of size at most fifty. -/
theorem small_support50 (pp : ProjectivePlane P L) (ord : pp.order = 12) (E : Finset (Finset P))
    (hE : ∀ B, B ∈ E ↔ (∀ l : L, 2 ∣ (B.filter (fun x => x ∈ l)).card) ∧ B.card % 4 = 2)
    (ne : E.Nonempty) : ∃ X ∈ E, X.card ≤ 50 := by
  classical
  obtain ⟨D,mem⟩ := plane_data pp ord
  have trace (B : Finset P) (l : L) : B ∩ D.val l = B.filter (fun x => x ∈ l) := by
    ext x; simp [mem]
  have hD (B : Finset P) : B ∈ E ↔ (∀ l : L, 2 ∣ (B ∩ D.val l).card) ∧ B.card % 4 = 2 := by
    simpa only [trace] using hE B
  by_cases any14 : ∃ T : Finset P, T.card = 14 ∧ ∀ l, 2 ∣ (T ∩ D.val l).card
  · obtain ⟨T,sz,ev⟩ := any14
    exact ⟨T,(hD T).mpr ⟨ev,by omega⟩,by omega⟩
  have no14 (T : Finset P) (sz : T.card = 14) : ¬ (∀ l, 2 ∣ (T ∩ D.val l).card) :=
    fun ev => any14 ⟨T,sz,ev⟩
  let _ : ProjectivePlane P L := pp
  have size : Fintype.card P = 157 := by rw [ProjectivePlane.card_points P L,ord]; decide
  exact EvenSetMoment.small_weight_corrected size E ne (fun X hX => ((hD X).mp hX).2)
    (corrected_count D size E (corrected_local D 2 E hD no14))
end Plane
end Erdos723Order12.BinaryProjection

/- Factorial moments of a family with uniform restrictions on at most twelve points. -/
namespace EvenSetMoment
open Finset
open scoped Classical
variable {P : Type*} [Fintype P] [DecidableEq P]

theorem binomial_moment (E : Finset (Finset P)) (k : ℕ)
    (uniform : ∀ S : Finset P, S.card = k → (E.filter fun X => S ⊆ X).card * 2^k = E.card) :
    (∑ X ∈ E, X.card.choose k) * 2^k = E.card * (Fintype.card P).choose k := by
  let T := (univ : Finset P).powersetCard k
  have per (X : Finset P) : X.card.choose k = ∑ S ∈ T, if S ⊆ X then 1 else 0 := by
    rw [Finset.sum_boole,← card_powersetCard]
    congr 1; ext S; simp [T, and_comm]
  simp_rw [per]
  rw [Finset.sum_comm,Finset.sum_mul]
  calc
    _ = ∑ S ∈ T, E.card := by
      apply sum_congr rfl
      intro S hS
      rw [Finset.sum_boole]
      exact uniform S (mem_powersetCard.mp hS).2
    _ = _ := by simp [T,card_powersetCard,Nat.mul_comm]

theorem factorial_moment (E : Finset (Finset P)) {k : ℕ}
    (uniform : ∀ S : Finset P, S.card = k → (E.filter fun X => S ⊆ X).card * 2^k = E.card) :
    (∑ X ∈ E, X.card.descFactorial k) * 2^k = E.card * (Fintype.card P).descFactorial k := by
  simp_rw [Nat.descFactorial_eq_factorial_mul_choose]
  rw [← Finset.mul_sum,Nat.mul_assoc,binomial_moment E k uniform]
  ring


/-- A twelve-wise uniform nonempty family of subsets of 157 points, all of
cardinality two modulo four, has a member of cardinality at most 54. -/
theorem small_weight {P : Type*} [Fintype P] [DecidableEq P] (size : Fintype.card P = 157)
    (E : Finset (Finset P)) (nonempty : E.Nonempty)
    (residue : ∀ X ∈ E, X.card % 4 = 2)
    (uniform : ∀ S : Finset P, S.card ≤ 12 → (E.filter fun X => S ⊆ X).card * 2^S.card = E.card) :
    ∃ X ∈ E, X.card ≤ 54 := by
  classical
  let coeff : Fin 13 → ℤ := ![-629311494126819997856563200, 42536134400284471019673600, -1327323624847077752294400, 25282468507753647590400, -327360925729514476800, 3035109273033277440, -20657573761144320, 103975934388480, -384013432880, 1014604360, -1819636, 1988, -1]
  let value (w : ℕ) : ℤ := ∑ j : Fin 13, coeff j * (2:ℤ)^j.val * (w.descFactorial j.val : ℤ)
  have positive_on_large : ∀ j : Fin 25, 0 ≤ value (58+4*j.val) := by
    dsimp only [value,coeff]
    decide +kernel
  have negative_mean : (∑ j : Fin 13, coeff j * (157 : ℕ).descFactorial j.val) =
      -34215561373593600 := by
    dsimp only [coeff]
    decide +kernel
  have mom (j : Fin 13) :
      (∑ X ∈ E, (X.card.descFactorial j.val : ℤ)) * 2^j.val =
        (E.card : ℤ) * (157 : ℕ).descFactorial j.val := by
    have h := factorial_moment E (k:=j.val) (fun S hs => by
      simpa [hs] using uniform S (by omega))
    rw [size] at h
    exact_mod_cast h
  have total : (∑ X ∈ E, value X.card) =
      (E.card : ℤ) * (∑ j : Fin 13, coeff j * (157 : ℕ).descFactorial j.val) := by
    simp_rw [value]
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.mul_sum]
    linear_combination coeff j * mom j
  by_contra! large
  have lower : 0 ≤ ∑ X ∈ E, value X.card := by
    apply Finset.sum_nonneg; intro X hX
    have bound := X.card_le_univ
    have hm := residue X hX
    have hl := large X hX
    let j : Fin 25 := ⟨(X.card-58)/4,by omega⟩
    have hcard : X.card = 58+4*j.val := by dsimp [j]; omega
    rw [hcard]
    exact positive_on_large j
  rw [total,negative_mean] at lower
  have pos : 0 < (E.card : ℤ) := by exact_mod_cast Finset.card_pos.mpr nonempty
  omega

end EvenSetMoment

namespace BinaryPlane
open Configuration Finset Matrix
open scoped Classical

private theorem positive_count {a b : ℕ} (h : (a:ℤ) - b = (-4:ℤ)^(3*(12+1))) : 0 < b := by
  norm_num at h
  omega

set_option maxHeartbeats 350000 in
theorem short_dual_word {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P]
    [Membership P L] [pp : ProjectivePlane P L] [DecidableRel (fun (x : P) (l : L) => x ∈ l)]
    (ord : pp.order = 12) (M : Matrix L P (ZMod 2))
    (inc : ∀ l x, M l x = if x ∈ l then 1 else 0) :
    let C := Submodule.span (ZMod 2) (Set.range M)
    ∃ w : P → ZMod 2, (∀ v ∈ C, dotProduct v w = 0) ∧
      let s := (univ.filter fun x => w x ≠ 0).card
      14 ≤ s ∧ s ≤ 54 ∧ s % 4 = 2 := by
  classical
  let C := Submodule.span (ZMod 2) (Set.range M)
  let E := univ.filter fun S : Finset P => (∀ l : L, 2 ∣ (S.filter fun x => x ∈ l).card) ∧ S.card % 4 = 2
  have hE (S : Finset P) : S ∈ E ↔ (∀ l : L, 2 ∣ (S.filter fun x => x ∈ l).card) ∧ S.card % 4 = 2 :=
    by simp [E]
  have eq := plane_balance 3 (by omega : pp.order = 4*3) M inc
  have sign : (-4:ℤ)^(3*(pp.order+1)) = (-4:ℤ)^(3*(12+1)) := by rw [ord]
  have pos := positive_count (eq.trans sign)
  have casesF : ∀ a : ZMod 2, a=0 ∨ a=1 := by decide
  have nz : E.Nonempty := by
    obtain ⟨u,hu⟩ := Finset.card_pos.mp pos
    let S := univ.filter fun x => u x ≠ 0
    have both : (∀ v ∈ C, v ⬝ᵥ u=0) ∧ S.card % 4 = 2 := by
      simpa only [mem_filter,mem_univ,true_and] using hu
    refine ⟨S,(hE S).mpr ⟨?_,both.2⟩⟩
    intro l
    have orth := both.1 (M l) (Submodule.subset_span ⟨l,rfl⟩)
    have one (x : P) : M l x * u x = if x ∈ S ∧ x ∈ l then 1 else 0 := by
      rcases casesF (u x) with e | e <;> by_cases hin : x ∈ l <;> simp [inc,S,e,hin]
    have n : M l ⬝ᵥ u = ((S.filter fun x => x ∈ l).card : ZMod 2) := by
      have filt : (univ.filter fun x => x ∈ S ∧ x ∈ l) = S.filter fun x => x ∈ l := by ext x; simp
      simp only [dotProduct,one,Finset.sum_boole,filt]
    exact (ZMod.natCast_eq_zero_iff _ _).mp (n.symm.trans orth)
  have size : Fintype.card P = 157 := by rw [ProjectivePlane.card_points P L,ord]; decide
  obtain ⟨S,hS,upper⟩ := EvenSetMoment.small_weight size E nz (fun B hb => ((hE B).mp hb).2)
    (fun S small => Erdos723Order12.BinaryProjection.all_ones pp ord 2 E hE S small)
  obtain ⟨even,res⟩ := (hE S).mp hS
  have lower := Erdos723Order12.BinaryProjection.even_lower pp ord S even (card_pos.mp (by omega))
  let w := fun x => if x ∈ S then (1:ZMod 2) else 0
  have support : univ.filter (fun x => w x ≠ 0) = S := by ext x; simp [w]
  refine ⟨w,?_,?_⟩
  · intro v hv
    induction hv using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l,rfl⟩ := hy
      have scale (x : P) : M l x * w x = if x ∈ S ∧ x ∈ l then 1 else 0 := by
        by_cases hs : x ∈ S <;> by_cases hl : x ∈ l <;> simp [w,inc,hs,hl]
      have n : M l ⬝ᵥ w = ((S.filter fun x => x ∈ l).card : ZMod 2) := by
        have filt : (univ.filter fun x => x ∈ S ∧ x ∈ l) = S.filter fun x => x ∈ l := by ext x; simp
        simp only [dotProduct,scale,Finset.sum_boole,filt]
      exact n.trans ((ZMod.natCast_eq_zero_iff _ _).mpr (even l))
    | zero => simp
    | add x y _ _ hx hy => simp [add_dotProduct,hx,hy]
    | smul a x _ hx => simp [smul_dotProduct,hx]
  · simpa only [support] using And.intro lower (And.intro upper res)

set_option maxHeartbeats 350000 in
theorem short_dual_word_fifty {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P]
    [Membership P L] [pp : ProjectivePlane P L] [DecidableRel (fun (x : P) (l : L) => x ∈ l)]
    (ord : pp.order = 12) (M : Matrix L P (ZMod 2))
    (inc : ∀ l x, M l x = if x ∈ l then 1 else 0) :
    let C := Submodule.span (ZMod 2) (Set.range M)
    ∃ w : P → ZMod 2, (∀ v ∈ C, dotProduct v w = 0) ∧
      let s := (univ.filter fun x => w x ≠ 0).card
      14 ≤ s ∧ s ≤ 50 ∧ s % 4 = 2 := by
  classical
  let C := Submodule.span (ZMod 2) (Set.range M)
  let E := univ.filter fun S : Finset P => (∀ l : L, 2 ∣ (S.filter fun x => x ∈ l).card) ∧ S.card % 4 = 2
  have hE (S : Finset P) : S ∈ E ↔ (∀ l : L, 2 ∣ (S.filter fun x => x ∈ l).card) ∧ S.card % 4 = 2 :=
    by simp [E]
  have eq := plane_balance 3 (by omega : pp.order = 4*3) M inc
  have sign : (-4:ℤ)^(3*(pp.order+1)) = (-4:ℤ)^(3*(12+1)) := by rw [ord]
  have pos := positive_count (eq.trans sign)
  have casesF : ∀ a : ZMod 2, a=0 ∨ a=1 := by decide
  have nz : E.Nonempty := by
    obtain ⟨u,hu⟩ := Finset.card_pos.mp pos
    let S := univ.filter fun x => u x ≠ 0
    have both : (∀ v ∈ C, v ⬝ᵥ u=0) ∧ S.card % 4 = 2 := by
      simpa only [mem_filter,mem_univ,true_and] using hu
    refine ⟨S,(hE S).mpr ⟨?_,both.2⟩⟩
    intro l
    have orth := both.1 (M l) (Submodule.subset_span ⟨l,rfl⟩)
    have one (x : P) : M l x * u x = if x ∈ S ∧ x ∈ l then 1 else 0 := by
      rcases casesF (u x) with e | e <;> by_cases hin : x ∈ l <;> simp [inc,S,e,hin]
    have n : M l ⬝ᵥ u = ((S.filter fun x => x ∈ l).card : ZMod 2) := by
      have filt : (univ.filter fun x => x ∈ S ∧ x ∈ l) = S.filter fun x => x ∈ l := by ext x; simp
      simp only [dotProduct,one,Finset.sum_boole,filt]
    exact (ZMod.natCast_eq_zero_iff _ _).mp (n.symm.trans orth)
  obtain ⟨S,hS,upper⟩ := Erdos723Order12.BinaryProjection.small_support50 pp ord E hE nz
  obtain ⟨even,res⟩ := (hE S).mp hS
  have lower := Erdos723Order12.BinaryProjection.even_lower pp ord S even (card_pos.mp (by omega))
  let w := fun x => if x ∈ S then (1:ZMod 2) else 0
  have support : univ.filter (fun x => w x ≠ 0) = S := by ext x; simp [w]
  refine ⟨w,?_,?_⟩
  · intro v hv
    induction hv using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l,rfl⟩ := hy
      have scale (x : P) : M l x * w x = if x ∈ S ∧ x ∈ l then 1 else 0 := by
        by_cases hs : x ∈ S <;> by_cases hl : x ∈ l <;> simp [w,inc,hs,hl]
      have n : M l ⬝ᵥ w = ((S.filter fun x => x ∈ l).card : ZMod 2) := by
        have filt : (univ.filter fun x => x ∈ S ∧ x ∈ l) = S.filter fun x => x ∈ l := by ext x; simp
        simp only [dotProduct,scale,Finset.sum_boole,filt]
      exact n.trans ((ZMod.natCast_eq_zero_iff _ _).mpr (even l))
    | zero => simp
    | add x y _ _ hx hy => simp [add_dotProduct,hx,hy]
    | smul a x _ hx => simp [smul_dotProduct,hx]
  · simpa only [support] using And.intro lower (And.intro upper res)

end BinaryPlane

namespace OrderTwelveFrequency
open Finset
open scoped Classical

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- Split a uniform j-subset into its part inside X and its complement in that subset. -/
theorem count_inter (X : Finset P) (j i : ℕ) (hi : i ≤ j) :
    (((univ : Finset P).powersetCard j).filter (fun T => (X ∩ T).card = i)).card =
      X.card.choose i * (Fintype.card P-X.card).choose (j-i) := by
  classical
  let parts := X.powersetCard i ×ˢ ((univ : Finset P) \ X).powersetCard (j-i)
  have size : parts.card = X.card.choose i * (Fintype.card P-X.card).choose (j-i) := by
    simp [parts,card_sdiff_of_subset (subset_univ X)]
  rw [←size]
  apply card_bij (fun T _ => (X ∩ T,T \ X))
  · intro T ht
    obtain ⟨ht,eq⟩ := mem_filter.mp ht
    have tsize := (mem_powersetCard.mp ht).2
    apply mem_product.mpr
    refine ⟨mem_powersetCard.mpr ⟨inter_subset_left,eq⟩,mem_powersetCard.mpr ⟨?_,?_⟩⟩
    · intro x hx
      exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩
    · change (T \ X).card = j-i
      have h := card_sdiff_add_card_inter T X
      rw [inter_comm] at h
      omega
  · intro U _ V _ eq
    have left : X ∩ U = X ∩ V := congrArg Prod.fst eq
    have right : U \ X = V \ X := congrArg Prod.snd eq
    ext x
    have h₁ : x ∈ X ∩ U ↔ x ∈ X ∩ V := by rw [left]
    have h₂ : x ∈ U \ X ↔ x ∈ V \ X := by rw [right]
    simp only [mem_inter,mem_sdiff] at h₁ h₂
    tauto
  · rintro ⟨A,B⟩ hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨ax,asz⟩ := mem_powersetCard.mp ha
    obtain ⟨bout,bsz⟩ := mem_powersetCard.mp hb
    have dis : Disjoint A B := disjoint_left.mpr (fun _ ha hb => (mem_sdiff.mp (bout hb)).2 (ax ha))
    have inside : X ∩ (A ∪ B) = A := by
      ext x; simp only [mem_inter,mem_union]
      constructor
      · rintro ⟨hx,ha|hb⟩
        · exact ha
        · exact False.elim ((mem_sdiff.mp (bout hb)).2 hx)
      · exact fun ha => ⟨ax ha,Or.inl ha⟩
    have outside : (A ∪ B) \ X = B := by
      ext x; simp only [mem_sdiff,mem_union]
      constructor
      · rintro ⟨ha|hb,hx⟩
        · exact False.elim (hx (ax ha))
        · exact hb
      · exact fun hb => ⟨Or.inr hb,(mem_sdiff.mp (bout hb)).2⟩
    refine ⟨A ∪ B,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,(congrArg Finset.card inside).trans asz⟩,?_⟩
    · rw [card_union_of_disjoint dis,asz,bsz]; omega
    · exact Prod.ext inside outside

theorem public_no_thirty {P : Type*} [Fintype P] [DecidableEq P] (size : Fintype.card P = 157)
    (E : Finset (Finset P)) (ne : E.Nonempty)
    (grid : ∀ X∈E, ∃ i : Fin 27, X.card=30+4*i.val)
    (pos : ∀ T : Finset P, T.card%4≤1 → 0 ≤ ∑ X∈E, (-1:ℤ)^(X∩T).card)
    (neg : ∀ T : Finset P, 2≤T.card%4 → (∑ X∈E, (-1:ℤ)^(X∩T).card)≤0)
    (zeroT : ∀ T : Finset P, (T.card%4=2 ∧ T.card<30) ∨ (T.card%4=3 ∧ 131*T.card+157*13<157*30) →
      (∑ X∈E, (-1:ℤ)^(X∩T).card)=0) : False := by
  classical
  let K (j w : ℕ) : ℤ := ∑ i ∈ range (j+1),
    (-1:ℤ)^i * (w.choose i : ℤ) * ((157-w).choose (j-i) : ℤ)
  have kraw_one (j : ℕ) (X : Finset P) :
      K j X.card = ∑ T ∈ (univ : Finset P).powersetCard j, (-1:ℤ)^(X ∩ T).card := by
    let shell := (univ : Finset P).powersetCard j
    let overlap (T : Finset P) := (X ∩ T).card
    have maps (T) (ht : T ∈ shell) : overlap T ∈ range (j+1) := by
      have hT := (mem_powersetCard.mp ht).2
      have bound : overlap T ≤ T.card := card_le_card inter_subset_right
      exact mem_range.mpr (by omega)
    rw [← sum_fiberwise_of_maps_to' maps (fun k : ℕ => (-1:ℤ)^k)]
    unfold K
    apply sum_congr rfl
    intro i hi
    rw [sum_const,nsmul_eq_mul]
    have c := count_inter X j i (by have h := mem_range.mp hi; omega)
    change (shell.filter (fun T => overlap T=i)).card = _ at c
    rw [c,size,Nat.cast_mul]
    ring
  have summed (j : ℕ) : (∑ X∈E, K j X.card) =
      ∑ T ∈ (univ : Finset P).powersetCard j, ∑ X∈E, (-1:ℤ)^(X∩T).card := by
    simp_rw [kraw_one]
    rw [sum_comm]
  have positive (j : ℕ) (hj : j%4≤1) : 0 ≤ ∑ X∈E, K j X.card := by
    rw [summed]
    exact sum_nonneg (fun T hT => pos T ((mem_powersetCard.mp hT).2.symm ▸ hj))
  have negative (j : ℕ) (hj : 2≤j%4) : (∑ X∈E, K j X.card) ≤ 0 := by
    rw [summed]
    exact sum_nonpos (fun T hT => neg T ((mem_powersetCard.mp hT).2.symm ▸ hj))
  have zero (j : ℕ) (hj : (j%4=2 ∧ j<30) ∨ (j%4=3 ∧ 131*j+157*13<157*30)) : (∑ X∈E, K j X.card) = 0 := by
    rw [summed]
    exact sum_eq_zero (fun T hT => zeroT T ((mem_powersetCard.mp hT).2.symm ▸ hj))
  let coefficient26 : Fin 27 → ℤ := ![-64641696, -15436729, -3933125, -6381102, -11969286, -2949184, -602504, -1053570, -1906170, -484561, -74501, -143724, -250908, -65800, -6776, -15204, -25620, -6931, -359, -1110, -1806, -504, 0, -42, -66, -19, 1]

  let value26 (w : ℕ) : ℤ :=
    -33227040 + ∑ i : Fin 27, coefficient26 i * K (i.val+1) w
  have grid26 (t : Fin 27) : 0 ≤ value26 (30+4*t.val) := by
    revert t
    simp only [value26,coefficient26,K,Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel

  have coefficient26_sign (i : Fin 27) : let j := i.val+1
      ((j%4 ≤ 1 ∧ coefficient26 i ≤ 0) ∨
        ((j%4=2 ∧ j<30) ∨ (j%4=3 ∧ 131*j+157*13 < 157*30)) ∨
        (2 ≤ j%4 ∧ 0 ≤ coefficient26 i)) := by
    revert i
    decide +kernel
  have positive_grid : 0 ≤ ∑ X ∈ E, value26 X.card := by
    apply Finset.sum_nonneg
    intro X hX
    obtain ⟨t,e⟩ := grid X hX
    rw [e]
    exact grid26 t
  have negTerms : (∑ i : Fin 27, coefficient26 i * ∑ X ∈ E, K (i.val+1) X.card) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    rcases coefficient26_sign i with ⟨s,h⟩ | dead | ⟨s,h⟩
    · exact mul_nonpos_of_nonpos_of_nonneg h (positive _ s)
    · rw [zero _ dead,mul_zero]
    · exact mul_nonpos_of_nonneg_of_nonpos h (negative _ s)
  have calcSum : (∑ X ∈ E, value26 X.card) =
      (E.card : ℤ)*(-33227040) + ∑ i : Fin 27, coefficient26 i * ∑ X ∈ E, K (i.val+1) X.card := by
    simp only [value26,sum_add_distrib,sum_const,nsmul_eq_mul]
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
  have pos : 0 < (E.card : ℤ) := by exact_mod_cast Finset.card_pos.mpr ne
  omega
end OrderTwelveFrequency

namespace Erdos723Order12.BinaryFrequency
open Finset Configuration
open scoped Classical symmDiff

section Data
variable {P L : Type*} [Fintype L] [DecidableEq P] [Fintype P]
variable (D : { block : L → Finset P //
  (∀ l, (block l).card = 13) ∧
  (∀ x : P, (univ.filter fun l => x ∈ block l).card = 13) ∧
  Fintype.card L = 157 ∧
  (∀ l m, l ≠ m → (block l ∩ block m).card = 1) ∧
  (∀ x y, x ≠ y → ∃! l, x ∈ block l ∧ y ∈ block l) })
variable (E : Finset (Finset P))
variable (hE : ∀ B, B ∈ E ↔ (∀ l : L, 2 ∣ (B ∩ D.val l).card) ∧ B.card % 4 = 2)
omit [Fintype P] in
private theorem symmCard (X Y : Finset P) :
    (X ∆ Y).card + 2*(X ∩ Y).card = X.card+Y.card := by
  have sub : X ∩ Y ⊆ X ∪ Y := inter_subset_left.trans subset_union_left
  have del := card_sdiff_add_card_eq_card sub
  have add := card_union_add_card_inter X Y
  rw [symmDiff_eq_sup_sdiff_inf]
  change ((X ∪ Y) \ (X ∩ Y)).card + 2*(X ∩ Y).card = _
  omega

omit [Fintype P] in
include hE in
private theorem odd_shift (T : Finset P) (oddline : ∀ l, (T ∩ D.val l).card % 2=1)
    (res : T.card%4=3) (l : L) : T ∆ D.val l ∈ E := by
  apply (hE _).mpr
  constructor
  · intro k
    have a := oddline k
    have b : (D.val l ∩ D.val k).card % 2=1 := by
      by_cases h : l=k
      · subst k; rw [inter_self,D.property.1]
      · rw [D.property.2.2.2.1 l k h]
    have sec : (T ∆ D.val l) ∩ D.val k = (T ∩ D.val k) ∆ (D.val l ∩ D.val k) := inf_symmDiff_distrib_right _ _ _
    rw [sec]
    have c := symmCard (T ∩ D.val k) (D.val l ∩ D.val k)
    omega
  · have a := symmCard T (D.val l)
    rw [D.property.1] at a
    have b := oddline l
    omega

omit [Fintype P] in
include hE in
private theorem odd_weight_lower {m : Nat} (lower : ∀ X ∈ E, m ≤ X.card)
    (T : Finset P) (oddline : ∀ l, (T ∩ D.val l).card%2=1)
    (res : T.card%4=3) : 157*m ≤ 131*T.card + 157*13 := by
  classical
  have sections (l : L) : m + 2*(T ∩ D.val l).card ≤ T.card+13 := by
    have h := lower _ (odd_shift D E hE T oddline res l)
    have e := symmCard T (D.val l)
    rw [D.property.1] at e
    omega
  have total : (∑ l : L, (T ∩ D.val l).card) = T.card*13 := by
    have one (l : L) : (T ∩ D.val l).card = ∑ y ∈ T, if y ∈ D.val l then 1 else 0 := by
      rw [sum_boole]; congr 1
    simp_rw [one]
    rw [sum_comm]
    simp_rw [sum_boole,D.property.2.1]
    simp
  have all := sum_le_sum (s := (univ : Finset L)) (fun l _ => sections l)
  rw [sum_add_distrib,←mul_sum,total] at all
  simp [D.property.2.2.1] at all
  omega

include hE in
private theorem even_weight_upper {m : Nat} (lower : ∀ X ∈ E, m ≤ X.card)
    (size : Fintype.card P=157) (X : Finset P) (mem : X∈E) :
    131*X.card + 157*m ≤ 157*144 := by
  classical
  obtain ⟨ev,res⟩ := (hE _).mp mem
  have ct := card_sdiff_add_card_eq_card (subset_univ X)
  rw [card_univ,size] at ct
  let T := univ \ X
  have sizeT : T.card + X.card = 157 := ct
  have oddline (l : L) : (T ∩ D.val l).card%2=1 := by
    have eq : T ∩ D.val l = D.val l \ (X ∩ D.val l) := by ext y; simp [T]; tauto
    have bound := card_sdiff_add_card_eq_card (inter_subset_right (s₁ := X) (s₂ := D.val l))
    rw [D.property.1] at bound
    have h := ev l
    rw [eq]; omega
  have lo := odd_weight_lower D E hE lower T oddline (by omega)
  omega

omit [Fintype P] in
/-- The common parity of all line sections is the parity of the support. -/
private theorem constant_parity (T : Finset P)
    (constant : ∀ l m, (T ∩ D.val l).card % 2 = (T ∩ D.val m).card % 2) (k : L) :
    (T ∩ D.val k).card % 2 = T.card % 2 := by
  classical
  have total : ∑ l : L, (T ∩ D.val l).card = T.card*13 := by
    have one (l : L) : (T ∩ D.val l).card = ∑ y ∈ T, if y ∈ D.val l then 1 else 0 := by
      rw [sum_boole]; congr 1
    simp_rw [one]
    rw [sum_comm]
    simp_rw [sum_boole,D.property.2.1]
    simp
  have eq := Nat.ModEq.sum (s := (univ : Finset L)) (f := fun m => (T ∩ D.val m).card)
    (g := fun _ => (T ∩ D.val k).card) (n := 2) (fun l _ => constant l k)
  change (∑ l : L, (T ∩ D.val l).card) % 2 = (∑ _ : L, (T ∩ D.val k).card) % 2 at eq
  simp only [total,sum_const,nsmul_eq_mul,card_univ,D.property.2.2.1] at eq
  omega


include hE in
theorem grid_from_minimum (lower : ∀ X ∈ E, 30 ≤ X.card) (size : Fintype.card P = 157) :
    ∀ X ∈ E, ∃ i : Fin 27, X.card = 30+4*i.val := by
  intro X hX
  have lo := lower X hX
  have hi := even_weight_upper D E hE lower size X hX
  have res := ((hE X).mp hX).2
  exact ⟨⟨(X.card-30)/4,by omega⟩,by dsimp; omega⟩

omit [Fintype P] in
include hE in
theorem dead_from_minimum {m : ℕ} (lower : ∀ X ∈ E, m ≤ X.card)
    (mixed : ∀ (T : Finset P) (l k : L), (T ∩ D.val l).card % 2 ≠ (T ∩ D.val k).card % 2 →
      (∑ X ∈ E, (-1:ℤ)^(X ∩ T).card) = 0)
    (T : Finset P) (dead : (T.card%4=2 ∧ T.card < m) ∨ (T.card%4=3 ∧ 131*T.card + 157*13 < 157*m)) :
    (∑ X ∈ E, (-1:ℤ)^(X ∩ T).card) = 0 := by
  classical
  by_cases constant : ∀ l k, (T ∩ D.val l).card % 2 = (T ∩ D.val k).card % 2
  · have parity := constant_parity D T constant
    exfalso
    rcases dead with ⟨ee,lt⟩ | ⟨oo,lt⟩
    · have even (k : L) : 2 ∣ (T ∩ D.val k).card := by have := parity k; omega
      exact (Nat.not_le_of_lt lt) (lower _ ((hE T).mpr ⟨even,ee⟩))
    · have odd (k : L) : (T ∩ D.val k).card%2=1 := by have := parity k; omega
      exact (Nat.not_le_of_lt lt) (odd_weight_lower D E hE lower T odd oo)
  · push Not at constant
    obtain ⟨l,k,flip⟩ := constant
    exact mixed T l k flip

omit [Fintype P] in
include hE in
private theorem shifted_member (X : Finset P) (hX : X ∈ E) {l m : L} (ne : l ≠ m) :
    X ∆ (D.val l ∆ D.val m) ∈ E := by
  classical
  obtain ⟨ev,res⟩ := (hE X).mp hX
  let U := D.val l ∆ D.val m
  have sz : U.card = 24 := by
    have sz := symmCard (D.val l) (D.val m)
    rw [D.property.1,D.property.1,D.property.2.2.2.1 l m ne] at sz
    change (D.val l ∆ D.val m).card = 24
    omega
  have odd (i j : L) : (D.val i ∩ D.val j).card%2=1 := by
    by_cases same : i=j
    · subst j; simp [D.property.1]
    · simp [D.property.2.2.2.1 i j same]
  have evenU (k : L) : 2 ∣ (U ∩ D.val k).card := by
    have dist : U ∩ D.val k = (D.val l ∩ D.val k) ∆ (D.val m ∩ D.val k) :=
      inf_symmDiff_distrib_right _ _ _
    have e := symmCard (D.val l ∩ D.val k) (D.val m ∩ D.val k)
    rw [←dist] at e
    have a := odd l k
    have b := odd m k
    omega
  apply (hE _).mpr
  constructor
  · intro k
    have dist : (X ∆ U) ∩ D.val k = (X ∩ D.val k) ∆ (U ∩ D.val k) := inf_symmDiff_distrib_right _ _ _
    have e := symmCard (X ∩ D.val k) (U ∩ D.val k)
    rw [←dist] at e
    change 2 ∣ ((X ∆ U) ∩ D.val k).card
    have a := ev k
    have b := evenU k
    omega
  · have dist : X ∩ U = (X ∩ D.val l) ∆ (X ∩ D.val m) := inf_symmDiff_distrib_left _ _ _
    have e := symmCard (X ∩ D.val l) (X ∩ D.val m)
    rw [←dist] at e
    have a := ev l
    have b := ev m
    have p := symmCard X U
    change (X ∆ U).card%4=2
    omega

omit [Fintype P] in
include hE in
theorem mixed_character (T : Finset P) {l m : L}
    (flip : (T ∩ D.val l).card%2 ≠ (T ∩ D.val m).card%2) :
    (∑ X ∈ E, (-1:ℤ)^(X ∩ T).card) = 0 := by
  classical
  have ne : l ≠ m := by rintro rfl; exact flip rfl
  let U := D.val l ∆ D.val m
  have odd : (U ∩ T).card%2=1 := by
    have dist : T ∩ U = (T ∩ D.val l) ∆ (T ∩ D.val m) := inf_symmDiff_distrib_left _ _ _
    have e := symmCard (T ∩ D.val l) (T ∩ D.val m)
    rw [←dist,inter_comm T U] at e
    omega
  have inv : Function.Involutive (fun X : Finset P => X ∆ U) := fun _ => symmDiff_symmDiff_cancel_right _ _
  have stays (X : Finset P) : X ∈ E ↔ X ∆ U ∈ E := by
    exact ⟨fun hx => shifted_member D E hE X hx ne,fun hx => by
      have two : (X ∆ U) ∆ U ∈ E := shifted_member D E hE (X ∆ U) hx ne
      simpa only [symmDiff_symmDiff_cancel_right] using two⟩
  have neg (X : Finset P) : (-1:ℤ)^(X ∩ T).card = -((-1:ℤ)^((X ∆ U) ∩ T).card) := by
    have dist : (X ∆ U) ∩ T = (X ∩ T) ∆ (U ∩ T) := inf_symmDiff_distrib_right _ _ _
    have e := symmCard (X ∩ T) (U ∩ T)
    rw [←dist] at e
    simp only [neg_one_pow_eq_ite,Nat.even_iff]
    split_ifs <;> omega
  have h := Finset.sum_bijective (s:=E) (t:=E) (f:=fun X => (-1:ℤ)^(X ∩ T).card)
    (g:=fun X => -((-1:ℤ)^(X ∩ T).card)) (fun X => X ∆ U) inv.bijective stays (fun X _ => neg X)
  rw [sum_neg_distrib] at h
  omega

end Data
end Erdos723Order12.BinaryFrequency

namespace OrderTwelveCosetPublic
open Finset
open scoped symmDiff

set_option maxHeartbeats 2500000 in
/-- The sign of each intersection character of the weight-two-mod-four family
in an order-twelve plane is determined by its degree modulo four. -/
theorem coefficient_sign {P L : Type*} [Fintype L] [DecidableEq P] [Fintype P]
    (block : L → Finset P) (line : ∀ l, (block l).card = 13)
    (pencil : ∀ x : P, (univ.filter fun l => x ∈ block l).card = 13)
    (E0 E2 : Finset (Finset P))
    (h0 : ∀ X, X ∈ E0 ↔ (∀ l : L, 2 ∣ (X ∩ block l).card) ∧ X.card%4 = 0)
    (h2 : ∀ X, X ∈ E2 ↔ (∀ l : L, 2 ∣ (X ∩ block l).card) ∧ X.card%4 = 2)
    (mixed : ∀ T : Finset P, (∃ l m, (T ∩ block l).card%2 ≠ (T ∩ block m).card%2) →
      (∑ X ∈ E2, (-1:ℤ)^(X∩T).card) = 0)
    (balance : E0.card + 2^78 = E2.card) (size : Fintype.card P = 157) (T : Finset P) :
    (T.card%4 ≤ 1 → 0 ≤ ∑ X ∈ E2, (-1:ℤ)^(X∩T).card) ∧
    (2 ≤ T.card%4 → (∑ X ∈ E2, (-1:ℤ)^(X∩T).card) ≤ 0) := by
  classical
  let evenSet (X : Finset P) := ∀ l : L, 2 ∣ (X ∩ block l).card
  let fam (r : ℕ) : Finset (Finset P) := univ.filter fun X => evenSet X ∧ X.card%4 = r
  have mem_family {r : ℕ} {X : Finset P} : X ∈ fam r ↔ evenSet X ∧ X.card%4=r := by simp [fam]
  have eq0 : E0 = fam 0 := by ext X; exact (h0 X).trans mem_family.symm
  have eq2 : E2 = fam 2 := by ext X; exact (h2 X).trans mem_family.symm
  rw [eq0,eq2] at balance
  rw [eq2] at mixed ⊢
  let chi (X T : Finset P) : ℤ := (-1:ℤ)^(X ∩ T).card

  let quad (X : Finset P) : ℤ := (-1:ℤ)^(X.card / 2)

  have symm_card (A B : Finset P) :
      (A ∆ B).card + 2*(A ∩ B).card = A.card+B.card := by
    have sub : A ∩ B ⊆ A ∪ B := inter_subset_left.trans subset_union_left
    have del := card_sdiff_add_card_eq_card sub
    have add := card_union_add_card_inter A B
    rw [symmDiff_eq_sup_sdiff_inf]
    change ((A ∪ B) \ (A ∩ B)).card + 2*(A ∩ B).card = _
    omega

  have chi_add (X U T : Finset P) : chi (X ∆ U) T = chi X T * chi U T := by
    have dist : (X ∆ U) ∩ T = (X ∩ T) ∆ (U ∩ T) := inf_symmDiff_distrib_right _ _ _
    have e := symm_card (X ∩ T) (U ∩ T)
    rw [← dist] at e
    simp only [chi,neg_one_pow_eq_ite,Nat.even_iff]; split_ifs <;> omega

  have quad_add (X U : Finset P) (xe : 2 ∣ X.card) (ue : 2 ∣ U.card) :
      quad (X ∆ U) = quad X * quad U * chi X U := by
    have e := symm_card X U
    simp only [quad,chi,neg_one_pow_eq_ite,Nat.even_iff]; split_ifs <;> omega


  have even_add {X U : Finset P} (hx : evenSet X) (hu : evenSet U) : evenSet (X ∆ U) := by
    intro l
    have dist : (X ∆ U) ∩ block l = (X ∩ block l) ∆ (U ∩ block l) := inf_symmDiff_distrib_right _ _ _
    have e := symm_card (X ∩ block l) (U ∩ block l)
    rw [← dist] at e
    have a := hx l; have b := hu l; omega

  have incidence_sum (X : Finset P) : ∑ l, (X ∩ block l).card = X.card*13 := by
    have eq (l : L) : (X ∩ block l).card = ∑ x ∈ X, if x ∈ block l then 1 else 0 := by
      rw [sum_boole]; congr 1
    simp_rw [eq]
    rw [sum_comm]
    simp only [sum_boole,pencil,sum_const,nsmul_eq_mul]
    norm_num

  have even_card {X : Finset P} (hx : evenSet X) : 2 ∣ X.card := by
    have even := Finset.dvd_sum (fun (l : L) (_ : l ∈ univ) => hx l)
    rw [incidence_sum X] at even
    omega

  let kernel : Finset (Finset P) :=  univ.filter evenSet

  let full (T : Finset P) : ℤ := ∑ X ∈ kernel, chi X T
  let signed (T : Finset P) : ℤ := ∑ X ∈ kernel, quad X * chi X T
  let coefficient (T : Finset P) : ℤ := ∑ X ∈ fam 2, (-1:ℤ)^(X∩T).card

  have translation (U : Finset P) (hu : evenSet U) (f : Finset P → ℤ) :
      (∑ X ∈ kernel, f X) = ∑ X ∈ kernel, f (X ∆ U) := by
    have inv : Function.Involutive (fun X : Finset P => X ∆ U) := fun _ => symmDiff_symmDiff_cancel_right _ _
    apply (Finset.sum_bijective (fun X => X ∆ U) inv.bijective (s := kernel ) (t := kernel ) (f := fun X => f (X ∆ U)) (g := f) ?_ (fun _ _ => rfl)).symm
    intro X
    simp only [kernel,mem_filter,mem_univ,true_and]
    exact ⟨fun h => even_add h hu, fun h => by simpa only [symmDiff_symmDiff_cancel_right] using even_add h hu⟩

  have chi_sq (X T : Finset P) : chi X T * chi X T = 1 := by
    simp only [chi,neg_one_pow_eq_ite]; split_ifs <;> norm_num

  have signed_shift (T U : Finset P) (hu : evenSet U) :
      signed (T ∆ U) = quad U * chi U T * signed T := by
    unfold signed
    rw [translation U hu (fun X => quad X * chi X (T ∆ U)),Finset.mul_sum]
    apply sum_congr rfl
    intro X hX
    have hx := (mem_filter.mp (show X ∈ univ.filter evenSet from hX)).2
    have sym (a b : Finset P) : chi a b = chi b a := by simp only [chi,inter_comm]
    rw [quad_add X U (even_card hx) (even_card hu),sym (X ∆ U) (T ∆ U),chi_add,sym T (X ∆ U),sym U (X ∆ U),chi_add,chi_add]
    have uu : chi U U = 1 := by simp [chi,Nat.even_iff,Nat.mod_eq_zero_of_dvd (even_card hu)]
    rw [uu]
    linear_combination quad X * quad U * chi X T * chi U T * chi_sq X U

  have sum_residue (f : Finset P → ℤ) :
      (∑ X ∈ kernel,f X) = (∑ X ∈ fam 0, f X) + ∑ X ∈ fam 2, f X := by
    have eq : kernel = fam 0 ∪ fam 2 := by
      ext X; simp only [kernel,mem_filter,mem_univ,true_and,mem_union,mem_family]
      constructor
      · intro h; have := even_card h; by_cases z : X.card%4=0 <;> first | exact Or.inl ⟨h,z⟩ | exact Or.inr ⟨h,by omega⟩
      · rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h
    rw [eq,sum_union]
    apply disjoint_left.mpr; intro X h g
    have a := (mem_family.mp h).2; have b := (mem_family.mp g).2; omega

  have difference (T : Finset P) : full T - 2*coefficient T = signed T := by
    dsimp only [signed,full]; rw [sum_residue,sum_residue]
    have pos : ∀ X ∈ fam 0, quad X * chi X T = chi X T := by
      intro X hx; have := (mem_family.mp hx).2
      simp only [quad,neg_one_pow_eq_ite,Nat.even_iff]; split_ifs <;> omega
    have neg : ∀ X ∈ fam 2, quad X * chi X T = -chi X T := by
      intro X hx; have := (mem_family.mp hx).2
      simp only [quad,neg_one_pow_eq_ite,Nat.even_iff]; split_ifs <;> omega
    rw [sum_congr rfl pos,sum_congr rfl neg,sum_neg_distrib]
    change _ - 2*(∑ X ∈ fam 2, chi X T) = _; ring



  have signed_empty (balance : (fam 0).card + 2^78 = (fam 2).card) :
      signed ∅ = -(2:ℤ)^78 := by
    have h := difference ∅
    dsimp only [full,coefficient] at h; rw [sum_residue] at h
    simp only [chi,inter_empty,card_empty,pow_zero,sum_const,nsmul_eq_mul,mul_one] at h
    zify at balance
    omega

  have full_value (T : Finset P) :
      full T = if ∀ X ∈ kernel, chi X T = 1 then ((kernel ).card : ℤ) else 0 := by
    split_ifs with trivial
    · simp only [full,Finset.sum_congr rfl trivial,sum_const,nsmul_eq_mul,mul_one]
    · push Not at trivial
      obtain ⟨U,hU,bad⟩ := trivial
      have neg : chi U T = -1 := by unfold chi at *; rw [neg_one_pow_eq_ite] at *; split_ifs at * <;> omega
      have ev := (mem_filter.mp (show U ∈ univ.filter evenSet from hU)).2
      have h := translation U ev (fun X => chi X T)
      simp only [chi_add,neg,mul_neg_one,sum_neg_distrib] at h
      unfold full; omega

  have complement_chi {X : Finset P} (hX : evenSet X) (T : Finset P) :
      chi X Tᶜ = chi X T := by
    have sub : X ∩ Tᶜ = X \ T := by ext x; simp
    have eq := card_sdiff_add_card_inter X T
    have ev := even_card hX
    simp only [chi,sub,neg_one_pow_eq_ite,Nat.even_iff]; split_ifs <;> omega

  have coefficient_compl (T : Finset P) : coefficient Tᶜ = coefficient T := by
    apply Finset.sum_congr rfl
    intro X hx; exact complement_chi (mem_family.mp hx).1 T

  have coefficient_even (balance : (fam 0).card + 2^78 = (fam 2).card)
      (T : Finset P) (ht : evenSet T) :
      2 * coefficient T = full T + quad T * 2^78 := by
    have s := signed_shift ∅ T ht
    simp only [show (∅ : Finset P) ∆ T = T from bot_symmDiff T,chi,inter_empty,card_empty,pow_zero,mul_one,signed_empty balance] at s
    have d := difference T; linarith

  have coefficient_even_sign (balance : (fam 0).card + 2^78 = (fam 2).card)
      (T : Finset P) (ht : evenSet T) :
      (T.card%4=0 → 0 ≤ coefficient T) ∧ (T.card%4=2 → coefficient T ≤ 0) := by
    have e := coefficient_even balance T ht
    have kk := full_value T
    constructor
    · intro h
      have q : quad T = 1 := by simp only [quad,neg_one_pow_eq_ite,Nat.even_iff]; split_ifs <;> omega
      rw [q] at e; split_ifs at kk <;> omega
    · intro h
      have q : quad T = -1 := by simp only [quad,neg_one_pow_eq_ite,Nat.even_iff]; split_ifs <;> omega
      rw [q] at e
      split_ifs at kk with triv
      · have exc : coefficient T = ((fam 2).card : ℤ) := by
          change (∑ X ∈ fam 2, chi X T) = _
          rw [sum_congr rfl (fun X hx => triv X (by simpa only [kernel,mem_filter,mem_univ,true_and] using (mem_family.mp hx).1))]
          simp
        have card := sum_residue (fun _ => 1)
        simp at card; zify at balance; omega
      · omega

  have finalSign (T : Finset P) :
      (T.card % 4 ≤ 1 → 0 ≤ coefficient T) ∧ (2 ≤ T.card % 4 → coefficient T ≤ 0) := by
    by_cases mixedT : ∃ l m, (T ∩ block l).card % 2 ≠ (T ∩ block m).card % 2
    · obtain ⟨l,m,hm⟩ := mixedT; rw [show coefficient T = 0 from mixed T ⟨l,m,hm⟩]; omega
    push Not at mixedT
    by_cases evenT : evenSet T
    · have e := even_card evenT
      have s := coefficient_even_sign balance T evenT
      exact ⟨fun h => s.1 (by omega),fun h => s.2 (by omega)⟩
    · unfold evenSet at evenT
      push Not at evenT
      obtain ⟨l,hl⟩ := evenT
      have ev : evenSet Tᶜ := by
        intro m
        have eq : Tᶜ ∩ block m = block m \ T := by ext x; simp [and_comm]
        rw [eq]
        have e := card_sdiff_add_card_inter (block m) T
        rw [line,inter_comm (block m)] at e
        have := mixedT l m
        omega
      have q := even_card ev
      have d := card_compl_add_card T
      rw [size] at d
      have s := coefficient_even_sign balance Tᶜ ev
      rw [coefficient_compl] at s
      exact ⟨fun h => s.1 (by omega),fun h => s.2 (by omega)⟩
  exact finalSign T

end OrderTwelveCosetPublic

namespace Erdos723Order12.BinaryFrequency
open Finset Configuration
open scoped Classical

section Bound
variable {P L : Type*} [Fintype L] [DecidableEq P] [Fintype P]
variable (D : { block : L → Finset P //
  (∀ l, (block l).card = 13) ∧
  (∀ x : P, (univ.filter fun l => x ∈ block l).card = 13) ∧
  Fintype.card L = 157 ∧
  (∀ l m, l ≠ m → (block l ∩ block m).card = 1) ∧
  (∀ x y, x ≠ y → ∃! l, x ∈ block l ∧ y ∈ block l) })

private theorem small_by_sign (E : Finset (Finset P))
    (hE : ∀ B, B ∈ E ↔ (∀ l : L, 2 ∣ (B ∩ D.val l).card) ∧ B.card % 4 = 2)
    (ne : E.Nonempty) (size : Fintype.card P = 157)
    (sign : ∀ T : Finset P, (T.card%4≤1 → 0 ≤ ∑ X ∈ E, (-1:ℤ)^(X ∩ T).card) ∧
      (2≤T.card%4 → (∑ X ∈ E, (-1:ℤ)^(X ∩ T).card) ≤ 0)) : ∃ S ∈ E, S.card ≤ 26 := by
  classical
  by_contra! none
  have lower (X : Finset P) (hX : X ∈ E) : 30 ≤ X.card := by
    have p := ((hE X).mp hX).2
    have q := none X hX
    omega
  exact OrderTwelveFrequency.public_no_thirty size E ne (grid_from_minimum D E hE lower size)
    (fun T => (sign T).1) (fun T => (sign T).2)
    (dead_from_minimum D E hE lower (fun T _ _ => mixed_character D E hE T))
end Bound

section Plane
variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P]
  [Membership P L] [DecidableRel (fun (x : P) (l : L) => x ∈ l)]
private theorem plane_data (pp : ProjectivePlane P L) (ord : pp.order = 12) :
    ∃ D : { block : L → Finset P //
  (∀ l, (block l).card = 13) ∧
  (∀ x : P, (univ.filter fun l => x ∈ block l).card = 13) ∧
  Fintype.card L = 157 ∧
  (∀ l m, l ≠ m → (block l ∩ block m).card = 1) ∧
  (∀ x y, x ≠ y → ∃! l, x ∈ block l ∧ y ∈ block l) }, ∀ x l, x ∈ D.val l ↔ x ∈ l := by
  classical
  let _ := pp
  let block (l : L) := univ.filter (fun x : P => x ∈ l)
  have mem (x : P) (l : L) : x ∈ block l ↔ x ∈ l := by simp [block]
  refine ⟨⟨block,?_,?_,?_,?_,?_⟩,mem⟩
  · intro l
    simpa [block,pointCount,Nat.card_eq_fintype_card,Fintype.card_subtype,ord] using
      (ProjectivePlane.pointCount_eq P l)
  · intro x
    simpa [mem,lineCount,Nat.card_eq_fintype_card,Fintype.card_subtype,ord] using
      (ProjectivePlane.lineCount_eq L x)
  · simpa [ord] using ProjectivePlane.card_lines P L
  · intro l m ne
    apply card_eq_one_iff_existsUnique.mpr
    simpa only [mem_inter,mem] using HasPoints.existsUnique_point P L l m ne
  · intro x y ne
    simpa only [mem] using HasLines.existsUnique_line P L x y ne

/-- The binary residue-class counts, incidence geometry and signed shell moments
force an even support of size at most twenty-six in the two-modulo-four class. -/
theorem small_support26 (pp : ProjectivePlane P L) (ord : pp.order = 12)
    (E0 E2 : Finset (Finset P))
    (h0 : ∀ B, B ∈ E0 ↔ (∀ l : L, 2 ∣ (B.filter (fun x => x ∈ l)).card) ∧ B.card%4 = 0)
    (h2 : ∀ B, B ∈ E2 ↔ (∀ l : L, 2 ∣ (B.filter (fun x => x ∈ l)).card) ∧ B.card%4 = 2)
    (balance : E0.card + 2^78 = E2.card) (ne : E2.Nonempty) : ∃ S ∈ E2, S.card ≤ 26 := by
  classical
  let _ : ProjectivePlane P L := pp
  obtain ⟨D,mem⟩ := plane_data pp ord
  have trace (B : Finset P) (l : L) : B ∩ D.val l = B.filter (fun x => x ∈ l) := by
    ext x; simp [mem]
  have g0 (B : Finset P) : B ∈ E0 ↔ (∀ l : L, 2 ∣ (B ∩ D.val l).card) ∧ B.card%4=0 := by
    simpa only [trace] using h0 B
  have g2 (B : Finset P) : B ∈ E2 ↔ (∀ l : L, 2 ∣ (B ∩ D.val l).card) ∧ B.card%4=2 := by
    simpa only [trace] using h2 B
  have size : Fintype.card P = 157 := by rw [ProjectivePlane.card_points P L,ord]; decide
  apply small_by_sign D E2 g2 ne size
  apply OrderTwelveCosetPublic.coefficient_sign D.val D.property.1 D.property.2.1 E0 E2 g0 g2 _ balance size
  rintro T ⟨l,m,flip⟩
  exact mixed_character D E2 g2 T flip

end Plane
end Erdos723Order12.BinaryFrequency

namespace BinaryPlane
open Finset Configuration Matrix
open scoped Classical
variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P]
    [Membership P L] [DecidableRel (fun (x : P) (l : L) => x ∈ l)]

/-- Count binary dual words by their point sets. -/
theorem support_count_equal (M : Matrix L P (ZMod 2))
    (inc : ∀ l x, M l x = if x ∈ l then 1 else 0) (c : ℕ) :
    let C := Submodule.span (ZMod 2) (Set.range M)
    (univ.filter fun w : P → ZMod 2 => (∀ v∈C, v ⬝ᵥ w = 0) ∧
      (univ.filter fun x => w x ≠ 0).card%4=c).card =
     (univ.filter fun S : Finset P => (∀ l : L, 2 ∣ (S.filter fun x => x∈l).card) ∧ S.card%4=c).card := by
  classical
  let C := Submodule.span (ZMod 2) (Set.range M)
  let supp (w : P → ZMod 2) := univ.filter fun x => w x ≠ 0
  let vec (S : Finset P) (x : P) : ZMod 2 := if x ∈ S then 1 else 0
  have casesF : ∀ a : ZMod 2, a=0 ∨ a=1 := by decide
  have eqv : Function.Bijective supp := by
    have left : Function.LeftInverse vec supp := by
      intro w; funext x
      rcases casesF (w x) with e | e <;> simp [vec,supp,e]
    have right : Function.RightInverse vec supp := by
      intro S; ext x; simp [supp,vec]
    exact ⟨left.injective,right.surjective⟩
  apply Finset.card_bijective supp eqv
  intro w
  simp only [mem_filter,mem_univ,true_and]
  have sub : (∀ v∈C, v ⬝ᵥ w = 0) ↔ ∀ l, M l ⬝ᵥ w = 0 := by
    refine ⟨fun h l => h (M l) (Submodule.subset_span ⟨l,rfl⟩),?_⟩
    intro h v hv
    induction hv using Submodule.span_induction with
    | mem y hy => obtain ⟨l,rfl⟩ := hy; exact h l
    | zero => simp
    | add x y _ _ hx hy => simp [add_dotProduct,hx,hy]
    | smul a x _ hx => simp [smul_dotProduct,hx]
  have dot (l : L) : M l ⬝ᵥ w = (((supp w).filter fun x => x ∈ l).card : ZMod 2) := by
    have scale (x : P) : M l x * w x = if x ∈ supp w ∧ x ∈ l then 1 else 0 := by
      rcases casesF (w x) with e | e <;> by_cases hl : x ∈ l <;> simp [supp,e,inc,hl]
    have filt : (univ.filter fun x => x ∈ supp w ∧ x ∈ l) = (supp w).filter fun x => x∈l := by ext x; simp
    simp only [dotProduct,scale,Finset.sum_boole,filt]
  change ((∀ v∈C, v ⬝ᵥ w = 0) ∧ (supp w).card %4=c) ↔ _
  rw [sub]
  simp_rw [dot,ZMod.natCast_eq_zero_iff]

/-- The class with residue two contains exactly 2^78 more supports than the class with residue zero. -/
theorem support_balance_twelve [pp : ProjectivePlane P L] (ord : pp.order=12) (M : Matrix L P (ZMod 2))
    (inc : ∀ l x, M l x = if x ∈ l then 1 else 0) :
    let E := fun (c : ℕ) => univ.filter fun S : Finset P =>
      (∀ l : L, 2 ∣ (S.filter fun x => x ∈ l).card) ∧ S.card%4=c
    (E 0).card + 2^78 = (E 2).card := by
  have diff := plane_balance 3 (by omega : pp.order = 4*3) M inc
  have power : (-4:ℤ)^(3*(pp.order+1)) = -(2:ℤ)^78 := by rw [ord]; norm_num
  have numeric {a b : ℕ} (h : (a:ℤ)-b = -(2:ℤ)^78) : a+2^78=b := by omega
  have result := numeric (diff.trans power)
  dsimp only at result
  dsimp only
  rw [← support_count_equal M inc 0, ← support_count_equal M inc 2]
  convert result using 2 <;> try apply congrArg Finset.card
  all_goals (ext x; simp)

end BinaryPlane

namespace BinaryPlane
open Configuration Finset Matrix
open scoped Classical

set_option maxHeartbeats 350000 in
theorem short_dual_word_twenty_six {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P]
    [Membership P L] [pp : ProjectivePlane P L] [DecidableRel (fun (x : P) (l : L) => x ∈ l)]
    (ord : pp.order = 12) (M : Matrix L P (ZMod 2))
    (inc : ∀ l x, M l x = if x ∈ l then 1 else 0) :
    let C := Submodule.span (ZMod 2) (Set.range M)
    ∃ w : P → ZMod 2, (∀ v ∈ C, dotProduct v w = 0) ∧
      let s := (univ.filter fun x => w x ≠ 0).card
      14 ≤ s ∧ s ≤ 26 ∧ s % 4 = 2 := by
  classical
  let C := Submodule.span (ZMod 2) (Set.range M)
  let E (c : ℕ) := univ.filter fun S : Finset P =>
    (∀ l : L, 2 ∣ (S.filter fun x => x∈l).card) ∧ S.card%4=c
  have mem (c : ℕ) (S : Finset P) : S∈E c ↔ (∀ l : L, 2 ∣ (S.filter fun x => x∈l).card) ∧ S.card%4=c := by simp [E]
  have bal : (E 0).card + 2^78 = (E 2).card := support_balance_twelve ord M inc
  have nz : (E 2).Nonempty := card_pos.mp (by omega)
  obtain ⟨S,hS,upper⟩ := Erdos723Order12.BinaryFrequency.small_support26 pp ord (E 0) (E 2) (mem 0) (mem 2) bal nz
  obtain ⟨even,res⟩ := (mem 2 S).mp hS
  have lower := Erdos723Order12.BinaryProjection.even_lower pp ord S even (card_pos.mp (by omega))
  let w := fun x => if x ∈ S then (1:ZMod 2) else 0
  have support : univ.filter (fun x => w x ≠ 0) = S := by ext x; simp [w]
  refine ⟨w,?_,?_⟩
  · intro v hv
    induction hv using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l,rfl⟩ := hy
      have scale (x : P) : M l x * w x = if x ∈ S ∧ x ∈ l then 1 else 0 := by
        by_cases hs : x ∈ S <;> by_cases hl : x ∈ l <;> simp [w,inc,hs,hl]
      have n : M l ⬝ᵥ w = ((S.filter fun x => x ∈ l).card : ZMod 2) := by
        have filt : (univ.filter fun x => x ∈ S ∧ x ∈ l) = S.filter fun x => x ∈ l := by ext x; simp
        simp only [dotProduct,scale,Finset.sum_boole,filt]
      exact n.trans ((ZMod.natCast_eq_zero_iff _ _).mpr (even l))
    | zero => simp
    | add x y _ _ hx hy => simp [add_dotProduct,hx,hy]
    | smul a x _ hx => simp [smul_dotProduct,hx]
  · simpa only [support] using And.intro lower (And.intro upper res)

end BinaryPlane

open scoped Classical

/-- The remaining obstruction is expressed in coordinates of a linear code.
At a mixed-prime order, exclude a system of balanced low-weight supports with
the indicated Gram form that has neither an abelian translation chart
nor a cyclic development. The field may be chosen for each order. A prime dividing the order exactly
once forces equality in the rank bound. The binary dual weight counts satisfy
a signed identity at every order divisible by four. At orders four modulo eight
the binary rank bound is strict.
At order twelve the binary dual has a word of weight between 14 and 26,
congruent to two modulo four. The ternary code has no word of weight 19 or 22. The supports are read directly
from the code, with no given point-line geometry. -/
def H2 : Prop :=
  ∀ (n : ℕ), 1 < n → ¬ IsPrimePow n →
    ∃ (p : ℕ) (_ : Fact p.Prime), p ∣ n ∧
    ∀ (P : Type) [Fintype P] [DecidableEq P], Fintype.card P = n^2 + n + 1 →
    ∀ C : Submodule (ZMod p) (P → ZMod p),
    2 * Module.finrank (ZMod p) C ≤ Fintype.card P + 1 →
    (¬ p^2 ∣ n → 2 * Module.finrank (ZMod p) C = Fintype.card P + 1) →
    (∀ k : ℕ, n = 4*k → p = 2 →
      let count := fun (s : ℕ) => (Finset.univ.filter fun x : P → ZMod p =>
          (∀ v ∈ C, dotProduct v x = 0) ∧ (Finset.univ.filter fun j => x j ≠ 0).card % 4 = s).card
      (count 0 : ℤ) - count 2 = (-4:ℤ)^(k*(n+1))) →
    (∀ k : ℕ, n = 8*k+4 → p = 2 → 2 * Module.finrank (ZMod p) C + 1 ≤ Fintype.card P) →
    (n = 12 → p = 3 → ∀ w ∈ C, ((Finset.univ.filter fun x => w x ≠ 0).card ≠ 19 ∧ (Finset.univ.filter fun x => w x ≠ 0).card ≠ 22)) →
    (n = 12 → p = 2 → ∃ w : P → ZMod p, (∀ v ∈ C, dotProduct v w = 0) ∧
      let s := (Finset.univ.filter fun x => w x ≠ 0).card
      14 ≤ s ∧ s ≤ 26 ∧ s % 4 = 2) →
    (∀ u ∈ C, ∀ v ∈ C, dotProduct u v = (∑ x, u x) * (∑ x, v x)) →
    let B := {S : Finset P // S.card = n+1 ∧ (fun x => if x ∈ S then (1 : ZMod p) else 0) ∈ C}
    Nat.card B = n^2+n+1 →
    (∀ x : P, Nat.card {b : B // x ∈ b.val} = n+1) →
    (¬ ∃ (h : B) (G : Type) (_ : AddCommGroup G) (_ : Finite G)
        (t : G ≃ {x : P // x ∉ h.val}),
      ∀ (g : G) (b : B) (d : P), d ∈ h.val → d ∈ b.val →
        ∃ c : B, d ∈ c.val ∧ ∀ x : G, (t x).val ∈ b.val → (t (x+g)).val ∈ c.val) →
    ∃ (e : P ≃ ZMod (n^2+n+1)) (f : B ≃ ZMod (n^2+n+1)) (D : Finset (ZMod (n^2+n+1))),
      ∀ (x : P) (b : B), x ∈ b.val ↔ e x - f b ∈ D

theorem main : H1 → H2 → type_of% @Erdos723.erdos_723 := by
  intro cyclic codes P L mem fp fl pp
  classical
  let _ : ProjectivePlane P L := pp
  let n := pp.order
  have hn : 1 < n := ProjectivePlane.one_lt_order P L
  by_contra hmix
  obtain ⟨p, prime, hp, overField⟩ := codes n hn hmix
  let M : Matrix L P (ZMod p) := fun l x => if x ∈ l then 1 else 0
  have hM (l : L) (x : P) : M l x = if x ∈ l then 1 else 0 := rfl
  let C := Submodule.span (ZMod p) (Set.range M)
  let Q (S : Finset P) := S.card = n+1 ∧
    (fun x => if x ∈ S then (1 : ZMod p) else 0) ∈ C
  have recognize (S : Finset P) : Q S ↔ ∃ l : L, ∀ x : P, x ∈ S ↔ x ∈ l := by
    have step := PlaneCodeHelpers.line_recognition p M hM hp (PlaneBlocking.block pp) S
    constructor
    · rintro ⟨hc, hw⟩
      exact (step hc).1 hw
    · rintro ⟨l, hl⟩
      have hc : S.card = n + 1 := by
        have he : S = Finset.univ.filter (fun x : P => x ∈ l) := by ext x; simp [hl]
        rw [he, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        exact ProjectivePlane.pointCount_eq P l
      exact ⟨hc, (step hc).2 ⟨l, hl⟩⟩
  obtain ⟨fromLines, visits, num, pencil⟩ := PlaneBlocking.line_blocks pp Q recognize
  have noChart : ¬ ∃ (h : {S : Finset P // Q S}) (G : Type) (_ : AddCommGroup G) (_ : Finite G)
        (t : G ≃ {x : P // x ∉ h.val}),
      ∀ (g : G) (b : {S : Finset P // Q S}) (d : P), d ∈ h.val → d ∈ b.val →
        ∃ c : {S : Finset P // Q S}, d ∈ c.val ∧ ∀ x : G, (t x).val ∈ b.val → (t (x+g)).val ∈ c.val := by
    rintro ⟨h,G,inst,fin,t,tr⟩
    exact hmix (primePower_of_support_chart pp fromLines visits h t tr)
  have exactRank (hsq : ¬ p^2 ∣ n) : 2 * Module.finrank (ZMod p) C = Fintype.card P + 1 := by
    obtain ⟨t,ht⟩ := hp
    have unit : ¬ p ∣ t := by
      rintro ⟨k,hk⟩
      apply hsq
      refine ⟨k, ?_⟩
      rw [ht, hk, pow_two, Nat.mul_assoc]
    let Z : Matrix L P ℤ := fun l x => if x ∈ l then 1 else 0
    have hz := PlaneIncidenceRank.plane_rank_exact ht unit Z (fun _ _ => rfl)
    have cast : Z.map (Int.castRingHom (ZMod p)) = M := by
      ext l x
      change (((if x ∈ l then 1 else 0) : ℤ) : ZMod p) = _
      rw [hM]
      split <;> simp
    rw [cast, Matrix.rank_eq_finrank_span_row] at hz
    exact hz
  have binaryBalance (k : ℕ) (hk : n = 4*k) (h2 : p=2) :
      let count := fun (s : ℕ) => (Finset.univ.filter fun x : P → ZMod p =>
          (∀ v ∈ C, dotProduct v x = 0) ∧ (Finset.univ.filter fun j => x j ≠ 0).card % 4 = s).card
      (count 0 : ℤ) - count 2 = (-4:ℤ)^(k*(n+1)) := by
    subst p
    exact BinaryPlane.plane_balance k hk M hM
  have binaryRank (k : ℕ) (hk : n = 8*k+4) (h2 : p=2) :
      2 * Module.finrank (ZMod p) C + 1 ≤ Fintype.card P := by
    subst p
    have rank := BinaryPlane.plane_rank_mod_eight k hk M hM
    rwa [Matrix.rank_eq_finrank_span_row] at rank
  have ternaryWords (hk : n = 12) (h3 : p=3) :
      ∀ w ∈ C, (Finset.univ.filter fun x => w x ≠ 0).card ≠ 19 ∧ (Finset.univ.filter fun x => w x ≠ 0).card ≠ 22 := by
    subst p
    exact fun w hw => ⟨Erdos723Order12.Ternary12.no_row_code_19 pp hk w hw,
      Erdos723Order12.Ternary12.no_row_code_22 pp hk w hw⟩
  have binaryShort (hk : n = 12) (h2 : p = 2) :
      ∃ w : P → ZMod p, (∀ v ∈ C, dotProduct v w = 0) ∧
      let s := (Finset.univ.filter fun x => w x ≠ 0).card
      14 ≤ s ∧ s ≤ 26 ∧ s % 4 = 2 := by
    subst p
    exact BinaryPlane.short_dual_word_twenty_six hk M hM
  obtain ⟨e,f,D,hD⟩ := overField P (ProjectivePlane.card_points P L) C
    (PlaneCodeHelpers.code_finrank_bound p M hM hp) exactRank binaryBalance binaryRank ternaryWords binaryShort
    (fun _ hu _ hv => PlaneCodeHelpers.code_gram p M hM hp hu hv) num pencil noChart
  have develop (x : P) (l : L) : x ∈ l ↔ e x - (fromLines.trans f) l ∈ D :=
    (visits l x).symm.trans (hD x (fromLines l))
  obtain ⟨size, diffs⟩ := PlaneSinger.difference_set_of_development e (fromLines.trans f) D develop
  apply hmix
  apply cyclic n hn _ D size diffs
  intro q hq hqn d m hd hv j hj hm
  let : Fact q.Prime := ⟨hq⟩
  let : NeZero d := ⟨by omega⟩
  have hdv : d ∣ n^2+n+1 := ⟨m,hv⟩
  refine ⟨PlaneCyclicQuotient.even_of_quotient (by omega) hd hv hj hm D size diffs, ?_, ?_⟩
  · have bound := PlaneCyclicQuotient.fiber_bound hqn hdv hj hm D size diffs
    rwa [hv, Nat.mul_div_cancel_left _ (NeZero.pos d)] at bound
  · intro r hr
    exact PlaneQuotientMoment.cyclic_moment hqn hv hj hm hr D size diffs

end OMA.R_Erdos723_erdos_723_R2
