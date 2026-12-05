import OMAReductions.R_Erdos101_erdos_101_R7_H2_R2_H2_R2
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fin.SuccPred
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
-- Credit: @sabinad2016
/-!
A dense four-line family supplies two centers with a positive density of common rich
neighbors. Putting both centers at infinity gives simultaneous triple rows and columns.
The projective parameter becomes the same affine division ratio in both directions.
The chart hypothesis is uniform over projectively stable patterns and their pole traces.
The algebraic transport, including relabeling the pole and taking the finite ratio at it,
and the quantitative two-pivot selection are proved here.
-/

namespace RatioPencil101

theorem difference (u v a b c d : ℝ) (h : c*u+d ≠ 0) (g : c*v+d ≠ 0) :
    (a*u+b)/(c*u+d) - (a*v+b)/(c*v+d) = (a*d-b*c)*(u-v)/((c*u+d)*(c*v+d)) := by
  rw [div_sub_div _ _ h g]
  congr 1
  ring

/-- Four finite coordinates retain their cross-ratio under a fractional linear map. -/
theorem cross_ratio_map (x : Fin 4 → ℝ) (r a b c d : ℝ)
    (nz : ∀ i, c*x i+d ≠ 0)
    (shape : (x 3-x 2)*(x 1-x 0) = r*((x 3-x 0)*(x 1-x 2))) :
    let y := fun i => (a*x i+b)/(c*x i+d)
    (y 3-y 2)*(y 1-y 0) = r*((y 3-y 0)*(y 1-y 2)) := by
  dsimp only
  rw [difference _ _ _ _ _ _ (nz 3) (nz 2),difference _ _ _ _ _ _ (nz 1) (nz 0),
      difference _ _ _ _ _ _ (nz 3) (nz 0),difference _ _ _ _ _ _ (nz 1) (nz 2),
      div_mul_div_comm,div_mul_div_comm,← mul_div_assoc]
  have perm : (((c*x 3+d)*(c*x 2+d))*((c*x 1+d)*(c*x 0+d))) =
      (((c*x 3+d)*(c*x 0+d))*((c*x 1+d)*(c*x 2+d))) := by ring
  rw [perm]
  congr 1
  linear_combination (a*d-b*c)^2 * shape

/-- When the fourth point goes to infinity, the same projective ratio becomes the
affine division ratio of the remaining three coordinates. -/
theorem cross_ratio_pole (x : Fin 4 → ℝ) (r a b c d : ℝ)
    (h0 : c*x 0+d ≠ 0) (h1 : c*x 1+d ≠ 0) (h2 : c*x 2+d ≠ 0) (pole : c*x 3+d = 0)
    (shape : (x 3-x 2)*(x 1-x 0) = r*((x 3-x 0)*(x 1-x 2))) :
    let y := fun i => (a*x i+b)/(c*x i+d)
    y 1-y 0 = r*(y 1-y 2) := by
  dsimp only
  have d_eq : d = -(c*x 3) := by linarith
  rw [difference _ _ _ _ _ _ h1 h0,difference _ _ _ _ _ _ h1 h2,← mul_div_assoc]
  apply (div_eq_div_iff (mul_ne_zero h1 h0) (mul_ne_zero h1 h2)).mpr
  have affine : (x 1-x 0)*(c*x 2+d) = r*(x 1-x 2)*(c*x 0+d) := by
    rw [d_eq]
    linear_combination -c * shape
  linear_combination (a*d-b*c)*(c*x 1+d) * affine

/-- The Klein four permutations preserve the ordered cross-ratio and can move any
chosen point into the fourth slot. -/
theorem fourth_slot (u : Fin 4) : ∃ e : Fin 4 ≃ Fin 4, e 3 = u ∧
    ∀ (x : Fin 4 → ℝ) (r : ℝ), (x 3-x 2)*(x 1-x 0) = r*((x 3-x 0)*(x 1-x 2)) →
      (x (e 3)-x (e 2))*(x (e 1)-x (e 0)) =
      r*((x (e 3)-x (e 0))*(x (e 1)-x (e 2))) := by
  fin_cases u
  · let e := (Equiv.swap (0:Fin 4) 3).trans (Equiv.swap 1 2)
    refine ⟨e,by decide,?_⟩
    intro x r h
    change (x 0-x 1)*(x 2-x 3) = r*((x 0-x 3)*(x 2-x 1))
    linear_combination h
  · let e := (Equiv.swap (0:Fin 4) 2).trans (Equiv.swap 1 3)
    refine ⟨e,by decide,?_⟩
    intro x r h
    change (x 1-x 0)*(x 3-x 2) = r*((x 1-x 2)*(x 3-x 0))
    linear_combination h
  · let e := (Equiv.swap (0:Fin 4) 1).trans (Equiv.swap 2 3)
    refine ⟨e,by decide,?_⟩
    intro x r h
    change (x 2-x 3)*(x 0-x 1) = r*((x 2-x 1)*(x 0-x 3))
    linear_combination h
  · exact ⟨Equiv.refl _,rfl,fun _ _ h => h⟩
/-- Any named point of an ordered four-point line may be the pole. The other three coordinates
are distinct and, in a suitable order, realize exactly the original parameter. -/
theorem triple_at_named_pole (x : Fin 4 → ℝ) (inj : Function.Injective x) (u : Fin 4)
    (r a b c d : ℝ) (det : a*d-b*c ≠ 0) (pole : c*x u+d=0)
    (finite : ∀ i, i ≠ u → c*x i+d ≠ 0)
    (shape : (x 3-x 2)*(x 1-x 0) = r*((x 3-x 0)*(x 1-x 2))) :
    ∃ s : Fin 3 → Fin 4, (∀ i, s i ≠ u) ∧
      let y := fun i => (a*x (s i)+b)/(c*x (s i)+d)
      Function.Injective y ∧ y 1-y 0 = r*(y 1-y 2) := by
  obtain ⟨e,eu,preserves⟩ := fourth_slot u
  let s := fun i : Fin 3 => e i.castSucc
  have other (i : Fin 3) : s i ≠ u := by
    rw [← eu]
    exact e.injective.ne (Fin.castSucc_ne_last i)
  refine ⟨s,other,?_,?_⟩
  · intro i j h
    by_contra ne
    have xn : x (s i) ≠ x (s j) := inj.ne (e.injective.ne ((Fin.castSucc_injective 3).ne ne))
    have nd := div_ne_zero (mul_ne_zero det (sub_ne_zero.mpr xn))
      (mul_ne_zero (finite _ (other i)) (finite _ (other j)))
    apply nd
    rw [← difference (x (s i)) (x (s j)) a b c d (finite _ (other i)) (finite _ (other j))]
    exact sub_eq_zero.mpr h
  · exact cross_ratio_pole (fun i => x (e i)) r a b c d (finite _ (other 0)) (finite _ (other 1))
      (finite _ (other 2)) (eu ▸ pole) (preserves x r shape)

end RatioPencil101

namespace RatioPencil101
open Finset
open scoped Classical BigOperators

/-- Average a real lower degree bound over both sides of a finite incidence graph. -/
theorem averaging {α β : Type*} (A : Finset α) (B : Finset β) (hB : B.Nonempty)
    (R : α → β → Prop) [DecidableRel R] (c : ℝ)
    (dense : ∀ x ∈ A, c * B.card ≤ ((B.filter (R x)).card : ℝ)) :
    ∃ y ∈ B, c * A.card ≤ ((A.filter (fun x => R x y)).card : ℝ) := by
  classical
  obtain ⟨y,hy,top⟩ := B.exists_max_image (fun y => (A.filter (fun x => R x y)).card) hB
  refine ⟨y,hy,?_⟩
  have left : (A.card : ℝ) * (c * B.card) ≤ ∑ x ∈ A, ((B.filter (R x)).card : ℝ) := by
    simpa using sum_le_sum dense
  have both := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A) (t := B) R
  have swap : (∑ x ∈ A, ((B.filter (R x)).card : ℝ)) =
      ∑ y ∈ B, ((A.filter (fun x => R x y)).card : ℝ) := by exact_mod_cast both
  have right : (∑ z ∈ B, ((A.filter (fun x => R x z)).card : ℝ)) ≤
      (B.card : ℝ) * ((A.filter (fun x => R x y)).card : ℝ) := by
    simpa using (sum_le_sum (fun z hz => (show ((A.filter (fun x => R x z)).card : ℝ) ≤
      ((A.filter (fun x => R x y)).card : ℝ) by exact_mod_cast top z hz)))
  have hpos : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr hB
  apply (le_of_mul_le_mul_left (a := (B.card : ℝ)) _ hpos)
  rw [← swap] at right
  calc
    _ = (A.card : ℝ) * (c * B.card) := by ring
    _ ≤ _ := left.trans right

/-- Many pivot pairs hit every surviving member, so one pair hits a fixed fraction. -/
theorem choose_pivots {α β : Type*} [DecidableEq α]
    (B : Finset β) (W : Finset α) (hW : W.Nonempty) (N : β → Finset α)
    (n : ℕ) (c : ℝ) (cpos : 0 < c) (big : 2 ≤ c*n) (small : W.card ≤ n)
    (neighbors : ∀ e ∈ B, N e ⊆ W ∧ c*n ≤ (N e).card) :
    ∃ ab ∈ W ×ˢ W, (c^2 / 2) * B.card ≤
      ((B.filter (fun e => ab ∈ (N e).offDiag)).card : ℝ) := by
  classical
  refine averaging B (W ×ˢ W) (hW.product hW) (fun e ab => ab ∈ (N e).offDiag) (c^2/2) ?_
  intro e he
  obtain ⟨sub,degree⟩ := neighbors e he
  have ins : (N e).offDiag ⊆ W ×ˢ W := by
    intro z hz
    exact mem_product.mpr ⟨sub (mem_offDiag.mp hz).1, sub (mem_offDiag.mp hz).2.1⟩
  have eq : (W ×ˢ W).filter (fun ab => ab ∈ (N e).offDiag) = (N e).offDiag := by
    ext z
    simp only [mem_filter]; exact and_iff_right_of_imp (fun hz => ins hz)
  rw [eq,offDiag_card,card_product]
  have two : 2 ≤ (N e).card := by exact_mod_cast big.trans degree
  have one : 1 ≤ (N e).card := by omega
  have tsub : (N e).card ≤ (N e).card * (N e).card := by nlinarith
  rw [Nat.cast_sub tsub,Nat.cast_mul,Nat.cast_mul]
  have s : (W.card : ℝ) ≤ n := by exact_mod_cast small
  have h0 : 0 ≤ c * (W.card : ℝ) := by positivity
  have s' := (mul_le_mul_of_nonneg_left s cpos.le).trans degree
  have sq := mul_self_le_mul_self h0 s'
  have td : (2:ℝ) ≤ (N e).card := by exact_mod_cast two
  nlinarith [sq, mul_nonneg (show 0 ≤ ((N e).card : ℝ) by positivity) (sub_nonneg.mpr td)]

/-- A dense linear family of four-point blocks has two pivots with a linear-size common
neighborhood of points, each of which is itself on linearly many blocks. -/
theorem common_centers {α β : Type*} [DecidableEq α] [DecidableEq β] [Inhabited α]
    (W : Finset α) (F : Finset β) (I : β → α → Prop) [DecidableRel I] (join : α → α → β)
    (n : ℕ) (t : ℝ) (tp : 0 < t) (big : 2 ≤ t*n) (wn : W.card ≤ n)
    (dense : t*(n:ℝ)^2 < F.card)
    (four : ∀ l ∈ F, (W.filter (I l)).card = 4)
    (unique : ∀ l ∈ F, ∀ x y, I l x → I l y → x ≠ y → join x y = l) :
    ∃ a ∈ W, ∃ b ∈ W, a ≠ b ∧ ∃ U ⊆ W, t^3/2*n ≤ (U.card : ℝ) ∧
      ∀ p ∈ U, (∃ l ∈ F, I l a ∧ I l p) ∧ (∃ l ∈ F, I l b ∧ I l p) ∧
        t*n ≤ ((F.filter (fun l => I l p)).card : ℝ) := by
  classical
  let K := fun p => F.filter (fun l => I l p)
  let N := fun p => W.filter (fun q => q ≠ p ∧ ∃ l ∈ F, I l q ∧ I l p)
  let deg := fun p => (K p).card
  let high := fun p => t*n ≤ (deg p : ℝ)
  let B := W.filter high
  have npos : (0:ℝ) < n := by
    by_contra! h
    have hn := le_antisymm h (Nat.cast_nonneg n)
    rw [hn,mul_zero] at big
    norm_num at big
  have neighbor_count (p) : deg p ≤ (N p).card := by
    have pick (l) (hl : l ∈ K p) : ∃ q ∈ W, I l q ∧ q ≠ p := by
      have three : 1 < (W.filter (I l)).card := by rw [four l (mem_filter.mp hl).1]; decide
      obtain ⟨q,hq,ne⟩ := exists_mem_ne three p
      exact ⟨q,(mem_filter.mp hq).1,(mem_filter.mp hq).2,ne⟩
    let f := fun l => if h : l ∈ K p then (pick l h).choose else default
    have info (l) (hl : l ∈ K p) : f l ∈ W ∧ I l (f l) ∧ f l ≠ p := by
      simpa only [f,dif_pos hl] using (pick l hl).choose_spec
    have src (l) (hl : l ∈ K p) : join (f l) p = l := unique _ (mem_filter.mp hl).1 _ _
      (info l hl).2.1 (mem_filter.mp hl).2 (info l hl).2.2
    apply card_le_card_of_injOn f
    · intro l hl
      exact mem_filter.mpr ⟨(info l hl).1,(info l hl).2.2,l,(mem_filter.mp hl).1,(info l hl).2.1,(mem_filter.mp hl).2⟩
    · intro l hl v hv eq
      exact (src l hl).symm.trans ((congrArg (fun x => join x p) eq).trans (src v hv))
  have degree_le (p) : deg p ≤ n := (neighbor_count p).trans ((card_le_card (filter_subset ..)).trans wn)
  have sumD : ∑ p ∈ W, deg p = 4*F.card := by
    change (∑ p ∈ W, (F.filter (fun l => I l p)).card) = _
    have swap := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := F) (t := W) I
    calc
      _ = ∑ l ∈ F, (W.filter (I l)).card := swap.symm
      _ = ∑ _l ∈ F, 4 := sum_congr rfl four
      _ = _ := by simp [Nat.mul_comm]
  have sumR : (∑ p ∈ W, (deg p : ℝ)) = 4*F.card := by exact_mod_cast sumD
  have high_sum : (∑ p ∈ B, (deg p : ℝ)) ≤ (B.card : ℝ)*n := by
    simpa using sum_le_sum (s := B) (fun p _ => (show (deg p : ℝ) ≤ n by exact_mod_cast degree_le p))
  let Z := W.filter (fun p => ¬ high p)
  have zero_sum : (∑ p ∈ Z, (deg p : ℝ)) ≤ (Z.card : ℝ)*(t*n) := by
    simpa using sum_le_sum (s := Z) (fun p hp => (lt_of_not_ge (mem_filter.mp hp).2).le)
  have zn : (Z.card : ℝ) ≤ n := by exact_mod_cast (card_le_card (filter_subset (fun p => ¬ high p) W)).trans wn
  have sumBound : 4* (F.card : ℝ) ≤ (B.card : ℝ)*n + (n:ℝ)*(t*n) := by
    have combine := Finset.sum_filter_add_sum_filter_not W high (fun p => (deg p : ℝ))
    change (∑ p ∈ B, (deg p : ℝ)) + (∑ p ∈ Z, (deg p : ℝ)) = _ at combine
    rw [← sumR,← combine]
    exact add_le_add high_sum (zero_sum.trans (mul_le_mul_of_nonneg_right zn (by positivity)))
  have mass : t*n ≤ (B.card : ℝ) := by
    apply le_of_mul_le_mul_right (a := (n : ℝ)) _ npos
    nlinarith [mul_nonneg tp.le (sq_nonneg (n:ℝ))]
  have bp : 0 < (B.card : ℝ) := (mul_pos tp npos).trans_le mass
  have bn := card_pos.mp (Nat.cast_pos.mp bp)
  have wnon := bn.mono (filter_subset ..)
  obtain ⟨ab,abw,hit⟩ := choose_pivots B W wnon N n t tp big wn (by
    intro p hp
    exact ⟨filter_subset ..,(mem_filter.mp hp).2.trans (Nat.cast_le.mpr (neighbor_count p))⟩)
  let U := B.filter (fun p => ab ∈ (N p).offDiag)
  change (t^2/2) * B.card ≤ (U.card : ℝ) at hit
  have um : t^3/2*n ≤ (U.card : ℝ) := by
    have h := mul_le_mul_of_nonneg_left mass (show 0 ≤ t^2/2 by positivity)
    nlinarith only [h,hit]
  have up : 0 < (U.card : ℝ) := (show 0 < t^3/2*(n:ℝ) by positivity).trans_le um
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.cast_pos.mp up)
  refine ⟨ab.1,(mem_product.mp abw).1,ab.2,(mem_product.mp abw).2,
    (mem_offDiag.mp (mem_filter.mp hp).2).2.2,U,fun p h => (mem_filter.mp (mem_filter.mp h).1).1,um,?_⟩
  intro p hp
  obtain ⟨bh,ah⟩ := mem_filter.mp hp
  obtain ⟨aa,bb,_⟩ := mem_offDiag.mp ah
  exact ⟨(mem_filter.mp aa).2.2,(mem_filter.mp bb).2.2,(mem_filter.mp bh).2⟩

end RatioPencil101
namespace OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H1_R2
open EuclideanGeometry
open scoped Classical
/-- Normalize a four-point line family at two prescribed pivots. Any four-point pattern
stable under fractional linear maps survives on the finite graphs. Its trace after sending
one point to infinity survives on both three-point fibers through each common neighbor. -/
def H1 : Prop :=
  let m := fun (a b c d z : ℝ) => (a*z+b)/(c*z+d)
  let J := fun (l p : ℝ × ℝ) => p.2=l.1*p.1+l.2
  ∀ (K : (Fin 4 → ℝ) → Prop) (V : (Fin 3 → ℝ) → Prop),
    (∀ x a b c d, a*d-b*c ≠ 0 → (∀ i, c*x i+d ≠ 0) → K x → K (fun i => m a b c d (x i))) →
    (∀ x, Function.Injective x → ∀ (u : Fin 4) a b c d, a*d-b*c ≠ 0 → c*x u+d=0 →
      (∀ i, i ≠ u → c*x i+d ≠ 0) → K x → ∃ s : Fin 3 → Fin 4, Function.Injective s ∧
        (∀ i, s i ≠ u) ∧ V (fun i => m a b c d (x (s i)))) →
  ∀ (W U : Finset ℝ²) (F : Finset (AffineSubspace ℝ ℝ²)) (a b : ℝ²) (D : ℕ),
    NonCollinearFor 5 (W : Set ℝ²) → a ∈ W → b ∈ W → a ≠ b → U ⊆ W →
    (∀ L ∈ F, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧ ∃ q : Fin 4 → ℝ²,
      (∀ i, q i ∈ W ∧ q i ∈ L) ∧ Function.Injective (fun i => q i 0) ∧ K (fun i => q i 0)) →
    (∀ p ∈ U, (∃ L ∈ F, a ∈ L ∧ p ∈ L) ∧ (∃ L ∈ F, b ∈ L ∧ p ∈ L) ∧
      D ≤ (F.filter (fun L => p ∈ L)).card) →
    ∃ P G T : Finset (ℝ × ℝ), P.card ≤ W.card ∧ U.card ≤ T.card+4 ∧ T ⊆ P ∧
      (∀ x : ℝ, (P.filter (fun p => p.1=x)).card ≤ 3 ∧ (P.filter (fun p => p.2=x)).card ≤ 3) ∧
      (∀ l, (P.filter (J l)).card ≤ 4) ∧
      (∀ l ∈ G, ∃ q : Fin 4 → ℝ × ℝ, (∀ i, q i ∈ P ∧ J l (q i)) ∧
        Function.Injective (fun i => (q i).1) ∧ K (fun i => (q i).1)) ∧
      ∀ p ∈ T, (∃ x y : Fin 3 → ℝ, V x ∧ V y ∧
        (∀ i, (x i,p.2) ∈ P ∧ (p.1,y i) ∈ P) ∧ p.1 ∈ Set.range x ∧ p.2 ∈ Set.range y) ∧
        D ≤ (G.filter (fun l => J l p)).card+4

/-- A positive density of points at intersections of matched fixed-ratio triple rows and
columns cannot each support a linear number of four-point affine graphs of that same ratio. -/
def H2 : Prop :=
  let shape := fun (r : ℝ) (x : Fin 4 → ℝ) => (x 3-x 2)*(x 1-x 0)=r*((x 3-x 0)*(x 1-x 2))
  let triple := fun (r : ℝ) (x : Fin 3 → ℝ) => Function.Injective x ∧ x 1-x 0=r*(x 1-x 2)
  let J := fun (l p : ℝ × ℝ) => p.2=l.1*p.1+l.2
  ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (r : ℝ) (P G T : Finset (ℝ × ℝ)),
    P.card ≤ n → T ⊆ P →
    (∀ x : ℝ, (P.filter (fun p => p.1=x)).card ≤ 3 ∧ (P.filter (fun p => p.2=x)).card ≤ 3) →
    (∀ l, (P.filter (J l)).card ≤ 4) →
    (∀ l ∈ G, ∃ q : Fin 4 → ℝ × ℝ, (∀ i, q i ∈ P ∧ J l (q i)) ∧
      Function.Injective (fun i => (q i).1) ∧ shape r (fun i => (q i).1)) →
    (∀ p ∈ T, (∃ x y : Fin 3 → ℝ, triple r x ∧ triple r y ∧
      (∀ i, (x i,p.2) ∈ P ∧ (p.1,y i) ∈ P) ∧ p.1 ∈ Set.range x ∧ p.2 ∈ Set.range y) ∧
      c*n ≤ ((G.filter (fun l => J l p)).card : ℝ)) → (T.card : ℝ) ≤ c*n

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R2.H1 := by
  classical
  intro chart sparse k hk
  let t : ℝ := 1 / (k : ℝ)^2
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have tp : 0 < t := by dsimp [t]; positivity
  let c : ℝ := min (t/4) (t^3/8)
  have cp : 0 < c := lt_min (by positivity) (by positivity)
  have c1 : c ≤ t/4 := min_le_left _ _
  have c3 : c ≤ t^3/8 := min_le_right _ _
  obtain ⟨N,grid⟩ := sparse c cp
  obtain ⟨M,large⟩ := exists_nat_gt (8 / c)
  refine ⟨max N M,?_⟩
  intro n large_n W wn cap r F spec
  by_contra! fails
  have mn : (M : ℝ) ≤ n := by exact_mod_cast (le_max_right N M).trans large_n
  have cn : 8 < c*n := by
    have h := (div_lt_iff₀ cp).mp (large.trans_le mn)
    linarith
  have nn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have first := mul_le_mul_of_nonneg_right c1 nn
  have third := mul_le_mul_of_nonneg_right c3 nn
  have dense : t*(n:ℝ)^2 < F.card := by
    have failR : (n:ℝ)^2 < (k:ℝ)^2*F.card := by exact_mod_cast fails
    dsimp [t]
    have h := (div_lt_iff₀ (sq_pos_of_pos kp)).mpr (show (n:ℝ)^2 < (F.card:ℝ)*k^2 by nlinarith only [failR])
    simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using h
  obtain ⟨a,aw,b,bw,ne,U,us,usize,rich⟩ := RatioPencil101.common_centers W F
    (fun l p => p ∈ l) (fun p q => line[ℝ,p,q]) n t tp (by linarith) wn dense
    (fun l hl => OMA.R_Erdos101_erdos_101_R7.four_points (spec l hl).1)
    (fun l hl x y hx hy nxy => OMA.R_Erdos101_erdos_101_R7.line_through (spec l hl).1 hx hy nxy)
  let D := ⌊t*n⌋₊
  have upper : (D:ℝ) ≤ t*n := Nat.floor_le (by positivity)
  have lower : t*n < (D:ℝ)+1 := Nat.lt_floor_add_one _
  obtain ⟨P,G,T,pw,lost,ts,axes,graphs,shape,rows⟩ := chart
    (fun x => (x 3-x 2)*(x 1-x 0)=r*((x 3-x 0)*(x 1-x 2)))
    (fun y => Function.Injective y ∧ y 1-y 0=r*(y 1-y 2))
    (fun x a b c d _ => RatioPencil101.cross_ratio_map x r a b c d)
    (by
      intro x inj u a b c d det pole fin eq
      obtain ⟨s,other,hinj,tr⟩ := RatioPencil101.triple_at_named_pole x inj u r a b c d det pole fin eq
      refine ⟨s,?_,other,hinj,tr⟩
      intro i j eq
      apply hinj
      exact congrArg (fun k => (a*x k+b)/(c*x k+d)) eq) W U F a b D cap aw bw ne us spec (by
    intro p hp
    obtain ⟨aa,bb,deg⟩ := rich p hp
    exact ⟨aa,bb,by exact_mod_cast upper.trans deg⟩)
  have sparseT := grid n ((le_max_left N M).trans large_n) r P G T (pw.trans wn) ts axes graphs shape (by
    intro p hp
    obtain ⟨str,d⟩ := rows p hp
    refine ⟨str,?_⟩
    have leR : (D:ℝ) ≤ ((G.filter (fun l => p.2=l.1*p.1+l.2)).card:ℝ)+4 := by exact_mod_cast d
    linarith)
  have lostR : (U.card : ℝ) ≤ (T.card : ℝ)+4 := by exact_mod_cast lost
  linarith

end OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H1_R2
