import OMAStatements.S_mo_167994
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open scoped BigOperators RealInnerProductSpace

namespace OMA
namespace S_mo_167994

universe u v w

variable {G : Type u} [Group G]

private abbrev cayley (S : Finset G) := SimpleGraph.mulCayley (S : Set G)
private abbrev Aut (S : Finset G) := graphAutomorphisms (cayley S)

private abbrev act {S : Finset G} (a : Aut S) (x : G) : G := a.val x

@[simp] private theorem act_one {S : Finset G} (x : G) : act (1 : Aut S) x = x := rfl
@[simp] private theorem act_mul {S : Finset G} (a b : Aut S) (x : G) :
    act (a * b) x = act a (act b x) := rfl

private theorem act_adj {S : Finset G} (a : Aut S) (x y : G) :
    (cayley S).Adj (act a x) (act a y) ↔ (cayley S).Adj x y :=
  a.property x y

private theorem act_inv_act {S : Finset G} (a : Aut S) (x : G) :
    act a⁻¹ (act a x) = x := by rw [← act_mul, inv_mul_cancel, act_one]

private theorem act_act_inv {S : Finset G} (a : Aut S) (x : G) :
    act a (act a⁻¹ x) = x := by rw [← act_mul, mul_inv_cancel, act_one]

private def root (S : Finset G) : Subgroup (Aut S) where
  carrier := {a | act a 1 = 1}
  one_mem' := rfl
  mul_mem' := by
    intro a b ha hb
    change act a 1 = 1 at ha
    change act b 1 = 1 at hb
    change act (a * b) 1 = 1
    rw [act_mul, hb, ha]
  inv_mem' := by
    intro a ha
    change act a 1 = 1 at ha
    change act a⁻¹ 1 = 1
    exact ((congrArg (act a⁻¹) ha).symm.trans (act_inv_act a 1))

private abbrev eval {S : Finset G} (k : root S) (x : G) := act k.val x

@[simp] private theorem eval_root {S : Finset G} (k : root S) : eval k 1 = 1 := k.property
@[simp] private theorem eval_one {S : Finset G} (x : G) : eval (1 : root S) x = x := rfl
@[simp] private theorem eval_mul {S : Finset G} (k l : root S) (x : G) :
    eval (k * l) x = eval k (eval l x) := rfl

private def left (S : Finset G) : G →* Aut S where
  toFun g := ⟨Equiv.mulLeft g, fun _ _ => SimpleGraph.mulCayley_adj_mul_iff_right⟩
  map_one' := Subtype.ext (Equiv.ext fun x => one_mul x)
  map_mul' g h := Subtype.ext (Equiv.ext fun x => mul_assoc g h x)

@[simp] private theorem act_left {S : Finset G} (g x : G) :
    act (left S g) x = g * x := rfl

private theorem finite_neighbors (S : Finset G) (x : G) :
    (insert x ((cayley S).neighborSet x)).Finite := by
  classical
  refine Set.Finite.insert _ (((S.finite_toSet.image (fun s => x * s)).union
    (S.finite_toSet.image (fun s => x * s⁻¹))).subset ?_)
  intro y hy
  obtain ⟨_, s, hs, h | h⟩ := (SimpleGraph.mulCayley_adj' (S : Set G) x y).mp hy
  · exact Or.inl ⟨s, hs, h⟩
  · exact Or.inr ⟨s, hs, by change x * s⁻¹ = y; rw [h, mul_assoc, mul_inv_cancel, mul_one]⟩

private theorem orbit_finite {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    (x : G) : (Set.range fun k : root S => eval k x).Finite := by
  classical
  have hx : x ∈ Subgroup.closure (S : Set G) := hS.symm ▸ Subgroup.mem_top x
  induction hx using Subgroup.closure_induction_right with
  | one => simpa using (Set.finite_singleton (1 : G))
  | mul_right x hx y hy ih =>
    refine (ih.biUnion (fun z _ => finite_neighbors S z)).subset ?_
    rintro _ ⟨k, rfl⟩
    refine Set.mem_iUnion₂.mpr ⟨eval k x, ⟨k, rfl⟩, ?_⟩
    by_cases h : x = x * y
    · exact Or.inl (congrArg (eval k) h.symm)
    · exact Or.inr ((act_adj k.val _ _).mpr
        ((SimpleGraph.mulCayley_adj' _ _ _).mpr ⟨h, y, hy, Or.inl rfl⟩))
  | mul_inv_cancel x hx y hy ih =>
    refine (ih.biUnion (fun z _ => finite_neighbors S z)).subset ?_
    rintro _ ⟨k, rfl⟩
    refine Set.mem_iUnion₂.mpr ⟨eval k x, ⟨k, rfl⟩, ?_⟩
    by_cases h : x = x * y⁻¹
    · exact Or.inl (congrArg (eval k) h.symm)
    · exact Or.inr ((act_adj k.val _ _).mpr
        ((SimpleGraph.mulCayley_adj' _ _ _).mpr ⟨h, y, hy, Or.inr (by simp [mul_assoc])⟩))

private def Agree {S : Finset G} (s : Finset G) (k l : root S) : Prop :=
  ∀ x ∈ s, eval k x = eval l x

private def restrictionSetoid (S s : Finset G) : Setoid (root S) where
  r := Agree s
  iseqv := ⟨fun _ _ _ => rfl, fun h x hx => (h x hx).symm,
    fun h j x hx => (h x hx).trans (j x hx)⟩

private abbrev Restriction (S s : Finset G) := Quotient (restrictionSetoid S s)

private def restriction {S : Finset G} (s : Finset G) (k : root S) : Restriction S s :=
  Quotient.mk _ k

private theorem restriction_eq {S s : Finset G} {k l : root S} :
    restriction s k = restriction s l ↔ Agree s k l :=
  ⟨Quotient.exact, Quotient.sound (s := restrictionSetoid S s)⟩

private theorem restriction_surjective (S s : Finset G) :
    Function.Surjective (restriction (S := S) s) := Quotient.mk_surjective

private theorem restriction_finite {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) (s : Finset G) : Finite (Restriction S s) := by
  classical
  let O (x : s) := Set.range fun k : root S => eval k x.val
  letI (x : s) : Finite (O x) := (orbit_finite hS x.val).to_subtype
  let f : Restriction S s → ∀ x : s, O x := Quotient.lift
    (fun k x => ⟨eval k x.val, ⟨k, rfl⟩⟩)
    (fun _ _ h => funext fun x => Subtype.ext (h x.val x.property))
  exact Finite.of_injective f (by
    intro a b hab
    obtain ⟨k, rfl⟩ := restriction_surjective S s a
    obtain ⟨l, rfl⟩ := restriction_surjective S s b
    exact restriction_eq.mpr fun x hx =>
      congrArg Subtype.val (congrFun hab ⟨x, hx⟩))

private noncomputable def restrictionFintype {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) (s : Finset G) : Fintype (Restriction S s) :=
  @Fintype.ofFinite (Restriction S s) (restriction_finite hS s)

private def restrictTo {S s t : Finset G} (hst : s ⊆ t) :
    Restriction S t → Restriction S s :=
  Quotient.lift (restriction s) (fun _ _ h =>
    restriction_eq.mpr fun x hx => h x (hst hx))

private def postcompose {S : Finset G} (s : Finset G) (a : root S) :
    Restriction S s → Restriction S s :=
  Quotient.lift (fun k => restriction s (a * k)) (fun _ _ h =>
    restriction_eq.mpr fun x hx => congrArg (eval a) (h x hx))

private theorem postcompose_mul {S s : Finset G} (a b : root S) (z : Restriction S s) :
    postcompose s (a * b) z = postcompose s a (postcompose s b z) := by
  obtain ⟨k, rfl⟩ := restriction_surjective S s z
  change restriction s ((a * b) * k) = restriction s (a * (b * k))
  rw [mul_assoc]

private theorem postcompose_one {S s : Finset G} (z : Restriction S s) :
    postcompose s 1 z = z := by
  obtain ⟨k, rfl⟩ := restriction_surjective S s z
  change restriction s (1 * k) = restriction s k
  rw [one_mul]

private theorem restrict_postcompose {S s t : Finset G} (hst : s ⊆ t) (a : root S)
    (z : Restriction S t) :
    restrictTo hst (postcompose t a z) = postcompose s a (restrictTo hst z) := by
  obtain ⟨k, rfl⟩ := restriction_surjective S t z
  rfl

private noncomputable def restrictionFiberEquiv {S s t : Finset G} (hst : s ⊆ t) (x y : Restriction S s) :
    {z : Restriction S t // restrictTo hst z = x} ≃
    {z : Restriction S t // restrictTo hst z = y} := by
  let k := Quotient.out x
  let l := Quotient.out y
  have hk : restriction s k = x := Quotient.out_eq x
  have hl : restriction s l = y := Quotient.out_eq y
  rw [← hk, ← hl]
  let a := l * k⁻¹
  have ha : postcompose s a (restriction s k) = restriction s l := by
    change restriction s ((l * k⁻¹) * k) = restriction s l
    simp [mul_assoc]
  have hi : postcompose s a⁻¹ (restriction s l) = restriction s k := by
    rw [← ha, ← postcompose_mul, inv_mul_cancel, postcompose_one]
  exact
    { toFun := fun z => ⟨postcompose t a z.val, by
        rw [restrict_postcompose, z.property, ha]⟩
      invFun := fun z => ⟨postcompose t a⁻¹ z.val, by
        rw [restrict_postcompose, z.property, hi]⟩
      left_inv := fun z => Subtype.ext (by
        change postcompose t a⁻¹ (postcompose t a z.val) = z.val
        rw [← postcompose_mul, inv_mul_cancel, postcompose_one])
      right_inv := fun z => Subtype.ext (by
        change postcompose t a (postcompose t a⁻¹ z.val) = z.val
        rw [← postcompose_mul, mul_inv_cancel, postcompose_one]) }


private noncomputable def average {I : Type*} [Fintype I] (f : I → ℝ) : ℝ :=
  (∑ i, f i) / (Fintype.card I : ℝ)

private theorem average_equiv {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (f : J → ℝ) :
    average (fun i => f (e i)) = average f := by
  unfold average
  rw [Fintype.card_congr e, Fintype.sum_equiv e _ _ (fun _ => rfl)]

private theorem average_fibers {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] (r : I → J)
    (he : ∀ a b : J, Nonempty ({i // r i = a} ≃ {i // r i = b})) (f : J → ℝ) :
    average (fun i => f (r i)) = average f := by
  classical
  let n := Fintype.card {i // r i = Classical.arbitrary J}
  have hn (j : J) : Fintype.card {i // r i = j} = n :=
    Fintype.card_congr (he j (Classical.arbitrary J)).some
  let e := Equiv.sigmaFiberEquiv r
  have hcard : Fintype.card I = Fintype.card J * n := by
    rw [← Fintype.card_congr e, Fintype.card_sigma]
    simp [hn]
  have hnpos : (n : ℝ) ≠ 0 := by
    have := Fintype.card_pos (α := I)
    rw [hcard] at this
    exact_mod_cast (Nat.ne_zero_of_lt (Nat.pos_of_mul_pos_left this))
  rw [← average_equiv e, average, average, Fintype.sum_sigma]
  change (∑ j, ∑ b : {i // r i = j}, f (r b.val)) / _ = _
  have hsum : ∀ j : J, (∑ b : {i // r i = j}, f (r b.val)) = (n : ℝ) * f j := by
    intro j
    calc
      _ = ∑ _ : {i // r i = j}, f j :=
        Finset.sum_congr rfl fun b _ => congrArg f b.property
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, hn, nsmul_eq_mul]
  have hJ : (Fintype.card J : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card J ≠ 0)
  simp only [hsum, ← Finset.mul_sum, Fintype.card_congr e, hcard, Nat.cast_mul]
  field_simp [hJ, hnpos] <;> ring

private def Depends {S : Finset G} {E : Type*} (s : Finset G)
    (f : root S → E) : Prop :=
  ∀ k l, Agree s k l → f k = f l

private theorem depends_mono {S s t : Finset G} {E : Type*} {f : root S → E}
    (hst : s ⊆ t) (hf : Depends s f) : Depends t f :=
  fun k l h => hf k l fun x hx => h x (hst hx)

private def localSpace (S : Finset G) (E : Type*) [AddCommGroup E] [Module ℝ E] :
    Submodule ℝ (root S → E) where
  carrier := {f | ∃ s, Depends s f}
  zero_mem' := ⟨∅, fun _ _ _ => rfl⟩
  add_mem' := by
    classical
    rintro f g ⟨s, hs⟩ ⟨t, ht⟩
    exact ⟨s ∪ t, fun k l h =>
      congrArg₂ (· + ·) (depends_mono Finset.subset_union_left hs k l h)
        (depends_mono Finset.subset_union_right ht k l h)⟩
  smul_mem' := by
    rintro c f ⟨s, hs⟩
    exact ⟨s, fun k l h => congrArg (c • ·) (hs k l h)⟩

private abbrev Local (S : Finset G) (E : Type*) [AddCommGroup E] [Module ℝ E] :=
  ↥(localSpace S E)

private noncomputable def atRestriction {S s : Finset G} {E : Type*}
    (f : root S → E) (hf : Depends s f) : Restriction S s → E :=
  Quotient.lift f (fun _ _ h => hf _ _ h)

private noncomputable def avgOn {S s : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) (f : root S → ℝ) (hf : Depends s f) : ℝ :=
  letI := restrictionFintype hS s
  average (atRestriction f hf)

private theorem avgOn_mono {S s t : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) {f : root S → ℝ}
    (hst : s ⊆ t) (hf : Depends s f) :
    avgOn hS f (depends_mono hst hf) = avgOn hS f hf := by
  classical
  letI := restrictionFintype hS s
  letI := restrictionFintype hS t
  letI : Nonempty (Restriction S s) := ⟨restriction s 1⟩
  letI : Nonempty (Restriction S t) := ⟨restriction t 1⟩
  unfold avgOn
  convert average_fibers (restrictTo (S := S) hst)
    (fun a b => ⟨restrictionFiberEquiv hst a b⟩) (atRestriction f hf) using 1
  congr 1
  funext a
  obtain ⟨k, rfl⟩ := restriction_surjective S t a
  rfl

private noncomputable def mean {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) (f : Local S ℝ) : ℝ :=
  avgOn hS f.val (Classical.choose_spec f.property)

private theorem mean_eq {S s : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    (f : Local S ℝ) (hf : Depends s f.val) : mean hS f = avgOn hS f.val hf := by
  classical
  unfold mean
  rw [← avgOn_mono hS (t := s ∪ Classical.choose f.property) Finset.subset_union_right
    (Classical.choose_spec f.property)]
  exact avgOn_mono hS Finset.subset_union_left hf

private theorem mean_add {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    (f g : Local S ℝ) : mean hS (f + g) = mean hS f + mean hS g := by
  classical
  obtain ⟨s, hs⟩ := f.property
  obtain ⟨t, ht⟩ := g.property
  let b := s ∪ t
  have hfb := depends_mono (t := b) Finset.subset_union_left hs
  have hgb := depends_mono (t := b) Finset.subset_union_right ht
  have hab : Depends b (f + g).val :=
    fun k l h => congrArg₂ (· + ·) (hfb k l h) (hgb k l h)
  rw [mean_eq hS _ hab, mean_eq hS _ hfb, mean_eq hS _ hgb]
  unfold avgOn average
  have h (j : Restriction S b) : atRestriction (f + g).val hab j =
      atRestriction f.val hfb j + atRestriction g.val hgb j := by
    obtain ⟨k, rfl⟩ := restriction_surjective S b j
    rfl
  simp_rw [h, Finset.sum_add_distrib, add_div]

private theorem mean_smul {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    (c : ℝ) (f : Local S ℝ) : mean hS (c • f) = c * mean hS f := by
  obtain ⟨s, hs⟩ := f.property
  have hcs : Depends s (c • f).val := fun k l h => congrArg (c * ·) (hs k l h)
  rw [mean_eq hS _ hcs, mean_eq hS _ hs]
  unfold avgOn average
  have h (j : Restriction S s) : atRestriction (c • f).val hcs j =
      c * atRestriction f.val hs j := by
    obtain ⟨k, rfl⟩ := restriction_surjective S s j
    rfl
  simp_rw [h, ← Finset.mul_sum, mul_div_assoc]

private theorem mean_lower {S s : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) (f : Local S ℝ) (hf : Depends s f.val)
    {c : ℝ} (hc : ∀ k, c ≤ f.val k) : c ≤ mean hS f := by
  classical
  letI := restrictionFintype hS s
  letI : Nonempty (Restriction S s) := ⟨restriction s 1⟩
  rw [mean_eq hS _ hf]
  change c ≤ (∑ i, atRestriction f.val hf i) / (Fintype.card (Restriction S s) : ℝ)
  have hpos : 0 < (Fintype.card (Restriction S s) : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := Restriction S s))
  apply (le_div_iff₀ hpos).mpr
  calc
    c * (Fintype.card (Restriction S s) : ℝ) = ∑ _ : Restriction S s, c := by
      simp [nsmul_eq_mul, mul_comm]
    _ ≤ _ := ?_
  apply Finset.sum_le_sum
  intro j _
  obtain ⟨k, rfl⟩ := restriction_surjective S s j
  exact hc k

private theorem eval_le_card_mul_mean {S s : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) (f : Local S ℝ) (hf : Depends s f.val)
    (hn : ∀ k, 0 ≤ f.val k) (k : root S) :
    f.val k ≤ (Nat.card (Restriction S s) : ℝ) * mean hS f := by
  classical
  letI := restrictionFintype hS s
  letI : Nonempty (Restriction S s) := ⟨restriction s 1⟩
  have hc : (Fintype.card (Restriction S s) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Restriction S s) ≠ 0)
  rw [mean_eq hS _ hf, Nat.card_eq_fintype_card]
  change atRestriction f.val hf (restriction s k) ≤
    (Fintype.card (Restriction S s) : ℝ) *
      ((∑ i, atRestriction f.val hf i) / (Fintype.card (Restriction S s) : ℝ))
  rw [← mul_div_assoc, mul_comm (Fintype.card (Restriction S s) : ℝ)]; simp only [mul_div_cancel_right₀ _ hc]
  refine Finset.single_le_sum (fun j _ => ?_) (Finset.mem_univ (restriction s k))
  obtain ⟨l, rfl⟩ := restriction_surjective S s j
  exact hn l


private def coefficient {S : Finset G} (a : Aut S) (k : root S) : G :=
  eval k (act a 1)

private def twist {S : Finset G} (a : Aut S) (k : root S) : root S :=
  ⟨left S (coefficient a k)⁻¹ * (k.val * a), by
    change act (left S (coefficient a k)⁻¹ * (k.val * a)) 1 = 1
    simp only [act_mul, act_left, coefficient, inv_mul_cancel]⟩

@[simp] private theorem eval_twist {S : Finset G} (a : Aut S) (k : root S) (x : G) :
    eval (twist a k) x = (coefficient a k)⁻¹ * eval k (act a x) := rfl

@[simp] private theorem coefficient_one {S : Finset G} (k : root S) :
    coefficient 1 k = 1 := eval_root k

@[simp] private theorem twist_one {S : Finset G} (k : root S) : twist 1 k = k := by
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  intro x
  change eval (twist 1 k) x = eval k x
  simp only [eval_twist, coefficient_one, inv_one, act_one, one_mul]

private theorem coefficient_mul {S : Finset G} (a b : Aut S) (k : root S) :
    coefficient (a * b) k = coefficient a k * coefficient b (twist a k) := by
  simp [coefficient, mul_assoc]

private theorem twist_mul {S : Finset G} (a b : Aut S) (k : root S) :
    twist (a * b) k = twist b (twist a k) := by
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  intro x
  change eval (twist (a * b) k) x = eval (twist b (twist a k)) x
  simp only [eval_twist, coefficient_mul, mul_inv_rev, act_mul, mul_assoc]

private theorem twist_bijective {S : Finset G} (a : Aut S) :
    Function.Bijective (twist a) := by
  have hl : Function.LeftInverse (twist a⁻¹) (twist a) := fun k => by
    rw [← twist_mul, mul_inv_cancel, twist_one]
  have hr : Function.RightInverse (twist a⁻¹) (twist a) := fun k => by
    rw [← twist_mul, inv_mul_cancel, twist_one]
  exact ⟨hl.injective, hr.surjective⟩

private theorem agree_twist {S s : Finset G} [DecidableEq G]
    (a : Aut S) (h₁ : 1 ∈ s) (hi : act a⁻¹ 1 ∈ s) (k l : root S) :
    Agree s (twist a k) (twist a l) ↔ Agree (s.image (act a)) k l := by
  constructor
  · intro h
    have hc : coefficient a k = coefficient a l := by
      have e := h _ hi
      simpa only [eval_twist, act_act_inv, eval_root, mul_one, inv_inj] using e
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    simpa only [eval_twist, hc, mul_right_inj] using h z hz
  · intro h x hx
    have hc : coefficient a k = coefficient a l :=
      h _ (Finset.mem_image_of_mem _ h₁)
    rw [eval_twist, eval_twist, hc, h _ (Finset.mem_image_of_mem _ hx)]

private def restrictionTwist {S s : Finset G} [DecidableEq G]
    (a : Aut S) (h₁ : 1 ∈ s) (hi : act a⁻¹ 1 ∈ s) :
    Restriction S (s.image (act a)) → Restriction S s :=
  Quotient.lift (fun k => restriction s (twist a k))
    (fun k l h => restriction_eq.mpr ((agree_twist a h₁ hi k l).mpr h))

private theorem restrictionTwist_bijective {S s : Finset G} [DecidableEq G]
    (a : Aut S) (h₁ : 1 ∈ s) (hi : act a⁻¹ 1 ∈ s) :
    Function.Bijective (restrictionTwist a h₁ hi) := by
  constructor
  · intro x y e
    obtain ⟨k, rfl⟩ := restriction_surjective S _ x
    obtain ⟨l, rfl⟩ := restriction_surjective S _ y
    change restriction s (twist a k) = restriction s (twist a l) at e
    exact restriction_eq.mpr ((agree_twist a h₁ hi k l).mp (restriction_eq.mp e))
  · intro x
    obtain ⟨k, rfl⟩ := restriction_surjective S s x
    obtain ⟨l, rfl⟩ := (twist_bijective a).surjective k
    exact ⟨restriction _ l, rfl⟩

private theorem local_lift {S : Finset G} {E B : Type*} [AddCommGroup E] [Module ℝ E]
    (a : Aut S) (F : Local S E) (f : G → E → B) :
    ∃ t, Depends t (fun k => f (coefficient a k) (F.val (twist a k))) := by
  classical
  obtain ⟨s, hs⟩ := F.property
  let t := insert 1 (insert (act a⁻¹ 1) s)
  have h₁ : 1 ∈ t := by simp [t]
  have hi : act a⁻¹ 1 ∈ t := by simp [t]
  refine ⟨t.image (act a), fun k l h => congrArg₂ f ?_ ?_⟩
  · exact h _ (Finset.mem_image_of_mem _ h₁)
  · apply hs
    exact fun x hx => (agree_twist a h₁ hi k l).mpr h x (by simp [t, hx])

private theorem mean_twist {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    (a : Aut S) (f g : Local S ℝ) (he : ∀ k, g.val k = f.val (twist a k)) :
    mean hS g = mean hS f := by
  classical
  obtain ⟨s, hs⟩ := f.property
  let t := insert 1 (insert (act a⁻¹ 1) s)
  have h₁ : 1 ∈ t := by simp [t]
  have hi : act a⁻¹ 1 ∈ t := by simp [t]
  have hft : Depends t f.val := depends_mono (fun x hx => by simp [t, hx]) hs
  have hgt : Depends (t.image (act a)) g.val :=
    fun k l h => by rw [he, he, hft _ _ ((agree_twist a h₁ hi k l).mpr h)]
  rw [mean_eq hS _ hft, mean_eq hS _ hgt]
  letI := restrictionFintype hS t
  letI := restrictionFintype hS (t.image (act a))
  let e := Equiv.ofBijective _ (restrictionTwist_bijective a h₁ hi)
  change average (atRestriction g.val hgt) = average (atRestriction f.val hft)
  rw [← average_equiv e (atRestriction f.val hft)]
  congr 1
  funext x
  obtain ⟨k, rfl⟩ := restriction_surjective S (t.image (act a)) x
  exact he k

section Lift

variable {S : Finset G} {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem depends_inner {s t : Finset G} {F H : root S → E}
    (hs : Depends s F) (ht : Depends t H) [DecidableEq G] :
    Depends (s ∪ t) (fun k => ⟪F k, H k⟫) :=
  fun k l h => congrArg₂ (inner ℝ) (depends_mono Finset.subset_union_left hs k l h)
    (depends_mono Finset.subset_union_right ht k l h)

private def pointInner (F H : Local S E) : Local S ℝ :=
  ⟨fun k => ⟪F.val k, H.val k⟫, by
    classical
    obtain ⟨s, hs⟩ := F.property
    obtain ⟨t, ht⟩ := H.property
    exact ⟨s ∪ t, depends_inner hs ht⟩⟩

@[simp] private theorem pointInner_apply (F H : Local S E) (k : root S) :
    (pointInner F H).val k = ⟪F.val k, H.val k⟫ := rfl

private noncomputable def localCore (hS : Subgroup.closure (S : Set G) = ⊤) :
    InnerProductSpace.Core ℝ (Local S E) where
  inner F H := mean hS (pointInner F H)
  conj_inner_symm F H := by
    change mean hS (pointInner H F) = mean hS (pointInner F H)
    congr 1
    apply Subtype.ext
    funext k
    simp [real_inner_comm]
  re_inner_nonneg F := by
    obtain ⟨s, hs⟩ := (pointInner F F).property
    exact mean_lower hS _ hs (fun k => real_inner_self_nonneg)
  add_left F H J := by
    rw [← mean_add]
    congr 1
    apply Subtype.ext
    funext k
    change ⟪F.val k + H.val k, J.val k⟫ = ⟪F.val k, J.val k⟫ + ⟪H.val k, J.val k⟫
    exact inner_add_left ..
  smul_left F H c := by
    change mean hS (pointInner (c • F) H) = c * mean hS (pointInner F H)
    rw [← mean_smul]
    congr 1
    apply Subtype.ext
    funext k
    change ⟪c • F.val k, H.val k⟫ = c * ⟪F.val k, H.val k⟫
    exact real_inner_smul_left ..
  definite F h := by
    obtain ⟨s, hs⟩ := (pointInner F F).property
    apply Subtype.ext
    funext k
    have hle := eval_le_card_mul_mean hS _ hs (fun k => real_inner_self_nonneg) k
    change mean hS (pointInner F F) = 0 at h
    rw [h, mul_zero, pointInner_apply, real_inner_self_eq_norm_sq] at hle
    change F.val k = 0
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg (F.val k)]

variable [h : Fact (Subgroup.closure (S : Set G) = ⊤)]

noncomputable scoped instance : NormedAddCommGroup (Local S E) :=
  (localCore (E := E) h.out).toNormedAddCommGroup

noncomputable scoped instance : InnerProductSpace ℝ (Local S E) :=
  InnerProductSpace.ofCore (localCore (E := E) h.out).toCore

private theorem local_norm_sq (F : Local S E) :
    ‖F‖ ^ 2 = mean h.out (pointInner F F) :=
  (real_inner_self_eq_norm_sq F).symm

private def constant (p : E) : Local S E := ⟨fun _ => p, ∅, fun _ _ _ => rfl⟩

private theorem constant_norm (p : E) : ‖constant (S := S) p‖ = ‖p‖ := by
  classical
  have hs : Depends ∅ (pointInner (constant (S := S) p) (constant p)).val :=
    fun _ _ _ => rfl
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), local_norm_sq, mean_eq h.out _ hs]
  letI := restrictionFintype (S := S) h.out ∅
  letI : Nonempty (Restriction S ∅) := ⟨restriction ∅ 1⟩
  have hc : (Fintype.card (Restriction S ∅) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Restriction S ∅) ≠ 0)
  change (∑ i, atRestriction _ hs i) / (Fintype.card (Restriction S ∅) : ℝ) = _
  have hf (j : Restriction S ∅) : atRestriction _ hs j = ‖p‖ ^ 2 := by
    obtain ⟨k, rfl⟩ := restriction_surjective S ∅ j
    exact real_inner_self_eq_norm_sq p
  simp only [hf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp


variable (ρ : G →* (E ≃ᵃⁱ[ℝ] E))

private noncomputable def liftLinear (a : Aut S) : Local S E →ₗ[ℝ] Local S E where
  toFun F :=
    ⟨fun k => (ρ (coefficient a k)).linearIsometryEquiv (F.val (twist a k)),
      local_lift a F fun g p => (ρ g).linearIsometryEquiv p⟩
  map_add' F H := by
    apply Subtype.ext
    funext k
    exact map_add _ _ _
  map_smul' c F := by
    apply Subtype.ext
    funext k
    exact map_smul _ _ _

private noncomputable def liftAffine (a : Aut S) : Local S E →ᵃ[ℝ] Local S E where
  toFun F :=
    ⟨fun k => ρ (coefficient a k) (F.val (twist a k)), local_lift a F fun g p => ρ g p⟩
  linear := liftLinear ρ a
  map_vadd' p v := by
    apply Subtype.ext
    funext k
    exact AffineIsometryEquiv.map_vadd _ _ _

@[simp] private theorem liftAffine_apply (a : Aut S) (F : Local S E) (k : root S) :
    (liftAffine ρ a F).val k = ρ (coefficient a k) (F.val (twist a k)) := rfl

private theorem liftAffine_one (F : Local S E) : liftAffine ρ (1 : Aut S) F = F := by
  apply Subtype.ext
  funext k
  simp

private theorem liftAffine_mul (a b : Aut S) (F : Local S E) :
    liftAffine ρ (a * b) F = liftAffine ρ a (liftAffine ρ b F) := by
  apply Subtype.ext
  funext k
  simp only [liftAffine_apply, coefficient_mul, twist_mul, map_mul,
    AffineIsometryEquiv.coe_mul, Function.comp_apply]

private theorem liftAffine_bijective (a : Aut S) : Function.Bijective (liftAffine ρ a) := by
  have hl : Function.LeftInverse (liftAffine ρ a⁻¹) (liftAffine ρ a) := fun F => by
    rw [← liftAffine_mul, inv_mul_cancel, liftAffine_one]
  have hr : Function.RightInverse (liftAffine ρ a⁻¹) (liftAffine ρ a) := fun F => by
    rw [← liftAffine_mul, mul_inv_cancel, liftAffine_one]
  exact ⟨hl.injective, hr.surjective⟩

private theorem liftLinear_norm (a : Aut S) (F : Local S E) : ‖liftLinear ρ a F‖ = ‖F‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), local_norm_sq, local_norm_sq]
  apply mean_twist h.out a
  intro k
  simp only [pointInner_apply, real_inner_self_eq_norm_sq]
  change ‖(ρ (coefficient a k)).linearIsometryEquiv (F.val (twist a k))‖ ^ 2 =
    ‖F.val (twist a k)‖ ^ 2
  rw [LinearIsometryEquiv.norm_map]

private noncomputable def induced : Aut S →* (Local S E ≃ᵃⁱ[ℝ] Local S E) where
  toFun a := ⟨AffineEquiv.ofBijective (liftAffine_bijective ρ a), liftLinear_norm ρ a⟩
  map_one' := by
    apply AffineIsometryEquiv.ext
    intro F
    exact liftAffine_one ρ F
  map_mul' a b := by
    apply AffineIsometryEquiv.ext
    intro F
    exact liftAffine_mul ρ a b F

@[simp] private theorem induced_apply (a : Aut S) (F : Local S E) (k : root S) :
    ((induced ρ a) F).val k = ρ (coefficient a k) (F.val (twist a k)) := rfl

private noncomputable def orbit (p : E) (x : G) : Local S E :=
  induced ρ (left S x) (constant p)

@[simp] private theorem orbit_apply (p : E) (x : G) (k : root S) :
    (orbit (S := S) ρ p x).val k = ρ (eval k x) p := by
  simp [orbit, coefficient, constant]

private theorem orbit_root (p : E) : orbit (S := S) ρ p 1 = constant p := by
  apply Subtype.ext
  funext k
  simp [constant]

private theorem orbit_equivariant (p : E) (a : Aut S) (x : G) :
    orbit ρ p (act a x) = induced ρ a (orbit ρ p x) := by
  apply Subtype.ext
  funext k
  simp only [orbit_apply, induced_apply, eval_twist]
  change ρ (eval k (act a x)) p =
    ρ (coefficient a k) (ρ ((coefficient a k)⁻¹ * eval k (act a x)) p)
  symm
  calc
    _ = ρ (coefficient a k * ((coefficient a k)⁻¹ * eval k (act a x))) p := by simp
    _ = _ := by simp

private theorem dist_orbit_lower (p : E) (x : G) {L : ℝ}
    (hL : ∀ k : root S, L ≤ dist p (ρ (eval k x) p) ^ 2) :
    L ≤ dist (constant (S := S) p) (orbit ρ p x) ^ 2 := by
  rw [dist_eq_norm, local_norm_sq]
  obtain ⟨s, hs⟩ := (pointInner (constant p - orbit (S := S) ρ p x)
    (constant p - orbit (S := S) ρ p x)).property
  apply mean_lower h.out _ hs
  intro k
  rw [pointInner_apply, real_inner_self_eq_norm_sq]
  simpa only [dist_eq_norm, orbit_apply, constant, Submodule.coe_sub, Pi.sub_apply] using hL k

private theorem orbit_proper (p : E) (hp : ∀ R, {x : G | dist p (ρ x p) ≤ R}.Finite)
    (R : ℝ) : {x | dist (constant (S := S) p) (orbit ρ p x) ≤ R}.Finite := by
  classical
  refine ((hp (max R 0 + 1)).biUnion (fun x _ => orbit_finite h.out x)).subset ?_
  intro x hx
  change dist (constant (S := S) p) (orbit ρ p x) ≤ R at hx
  have hR : 0 ≤ R := dist_nonneg.trans hx
  have he : ∃ k : root S, dist p (ρ (eval k x) p) ≤ max R 0 + 1 := by
    by_contra! ha
    have hl : ∀ k : root S, (R + 1) ^ 2 ≤ dist p (ρ (eval k x) p) ^ 2 := by
      intro k
      have hk := ha k
      rw [max_eq_left hR] at hk
      nlinarith [sq_nonneg (dist p (ρ (eval k x) p) - (R + 1))]
    have hv := dist_orbit_lower ρ p x hl
    have hsq := (sq_le_sq₀ dist_nonneg hR).mpr hx
    nlinarith
  obtain ⟨k, hk⟩ := he
  exact Set.mem_iUnion₂.mpr ⟨eval k x, hk, k⁻¹, act_inv_act k.val x⟩


private theorem midpoint_sq (x y z : E) :
    dist (midpoint ℝ x y) z ^ 2 =
      (dist x z ^ 2 + dist y z ^ 2) / 2 - dist x y ^ 2 / 4 := by
  have ha : midpoint ℝ x y - z = (1 / 2 : ℝ) • ((x - z) + (y - z)) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    module
  have hb : (x - z) - (y - z) = x - y := by abel
  have he := parallelogram_law_with_norm ℝ (x - z) (y - z)
  rw [hb] at he
  simp only [dist_eq_norm, ha, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  nlinarith

private theorem approximately_fixed {Γ : Type*} [Group Γ]
    (σ : Γ →* (E ≃ᵃⁱ[ℝ] E)) (p : E) {C : ℝ}
    (hC : ∀ g, dist p (σ g p) ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : E, dist F p ≤ C + 1 ∧ ∀ g, dist F (σ g F) ≤ δ := by
  let r (F : E) := ⨆ g, dist F (σ g p) ^ 2
  have hC₀ : 0 ≤ C := dist_nonneg.trans (hC 1)
  have hb (F : E) : ∀ g, dist F (σ g p) ^ 2 ≤ (dist F p + C) ^ 2 := by
    intro g
    apply (sq_le_sq₀ dist_nonneg (add_nonneg dist_nonneg hC₀)).mpr
    exact (dist_triangle _ p _).trans (add_le_add_right (hC g) _)
  have hbdd (F : E) : BddAbove (Set.range fun g => dist F (σ g p) ^ 2) :=
    ⟨_, by rintro _ ⟨g, rfl⟩; exact hb F g⟩
  have hle (F : E) (g : Γ) : dist F (σ g p) ^ 2 ≤ r F := le_ciSup (hbdd F) g
  have hbase (F : E) : dist F p ^ 2 ≤ r F := by simpa using hle F 1
  have hbelow : BddBelow (Set.range r) := ⟨0, by
    rintro _ ⟨F, rfl⟩
    exact (sq_nonneg _).trans (hbase F)⟩
  let m := sInf (Set.range r)
  have hm (F : E) : m ≤ r F := csInf_le hbelow ⟨F, rfl⟩
  let ε := min 1 (δ ^ 2 / 8)
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  obtain ⟨_, ⟨F, rfl⟩, hF⟩ := exists_lt_of_csInf_lt
    (Set.range_nonempty r) (show m < m + ε by linarith)
  have hrp : r p ≤ C ^ 2 := by
    refine ciSup_le fun g => ?_
    exact (sq_le_sq₀ dist_nonneg hC₀).mpr (hC g)
  have hbound : dist F p ≤ C + 1 := by
    have hε₁ : ε ≤ 1 := min_le_left .. 
    have hs : dist F p ^ 2 ≤ (C + 1) ^ 2 := by
      have hfp := hbase F
      have hmp := hm p
      nlinarith
    exact (sq_le_sq₀ dist_nonneg (by positivity)).mp hs
  refine ⟨F, hbound, fun a => ?_⟩
  have hh (g : Γ) : dist (σ a F) (σ g p) ^ 2 ≤ r F := by
    have he : σ g p = σ a (σ (a⁻¹ * g) p) := by
      calc
        σ g p = σ (a * (a⁻¹ * g)) p := by simp
        _ = _ := by simp
    rw [he, AffineIsometryEquiv.dist_map]
    exact hle F _
  have hmid : r (midpoint ℝ F (σ a F)) ≤ r F - dist F (σ a F) ^ 2 / 4 := by
    refine ciSup_le fun g => ?_
    rw [midpoint_sq]
    linarith [hle F g, hh g]
  have hmin := hm (midpoint ℝ F (σ a F))
  have hε₂ : ε ≤ δ ^ 2 / 8 := min_le_right ..
  apply (sq_le_sq₀ dist_nonneg hδ.le).mp
  nlinarith

private theorem induced_root (k : root S) (F : Local S E) (l : root S) :
    ((induced ρ k.val) F).val l = F.val (l * k) := by
  have hc : coefficient k.val l = 1 := by simp [coefficient]
  have ht : twist k.val l = l * k := by
    apply Subtype.ext
    change left S (coefficient k.val l)⁻¹ * (l.val * k.val) = l.val * k.val
    simp [hc]
  simp [hc, ht]

private theorem induced_root_linear (k : root S) (F : Local S E) :
    induced ρ k.val F = liftLinear ρ k.val F := by
  apply Subtype.ext
  funext l
  rw [induced_apply]
  change ρ (coefficient k.val l) (F.val (twist k.val l)) =
    (ρ (coefficient k.val l)).linearIsometryEquiv (F.val (twist k.val l))
  have hc : coefficient k.val l = 1 := by simp [coefficient]
  rw [hc, map_one]
  rfl

private theorem shifts_finite (F : Local S E) :
    (Set.range fun k : root S => induced ρ k.val F).Finite := by
  obtain ⟨s, hs⟩ := F.property
  letI := restriction_finite h.out s
  let f : Restriction S s → Local S E := Quotient.lift
    (fun k => induced ρ k.val F) (fun k l he => by
      apply Subtype.ext
      funext j
      rw [induced_root, induced_root]
      exact hs _ _ (fun x hx => congrArg (eval j) (he x hx)))
  exact (Set.finite_range f).subset (by rintro _ ⟨k, rfl⟩; exact ⟨restriction s k, rfl⟩)

private theorem average_shifts (F : Local S E) {δ : ℝ} (hδ : 0 ≤ δ)
    (hF : ∀ a : Aut S, dist F (induced ρ a F) ≤ δ) :
    ∃ y : E, dist F (constant (S := S) y) ≤ δ := by
  classical
  let T := (shifts_finite ρ F).toFinset
  have hT (Y : Local S E) : Y ∈ T ↔ ∃ k : root S, induced ρ k.val F = Y :=
    Set.Finite.mem_toFinset _
  have hTpos : 0 < (T.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨F, (hT F).mpr ⟨1, by simp⟩⟩
  let c : ℝ := (T.card : ℝ)⁻¹
  let Y : Local S E := c • ∑ X ∈ T, X
  have hsum : Y - F = c • ∑ X ∈ T, (X - F) := by
    dsimp [Y]
    rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, inv_mul_cancel₀ hTpos.ne', one_smul]
  have hdist : dist F Y ≤ δ := by
    rw [dist_comm, dist_eq_norm, hsum, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hTpos.le)]
    calc
      c * ‖∑ X ∈ T, (X - F)‖ ≤ c * ∑ X ∈ T, ‖X - F‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hTpos.le)
      _ ≤ c * ∑ _ ∈ T, δ := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hTpos.le)
        apply Finset.sum_le_sum
        intro X hX
        obtain ⟨k, rfl⟩ := (hT X).mp hX
        rw [← dist_eq_norm, dist_comm]
        exact hF k.val
      _ = δ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        dsimp [c]
        rw [← mul_assoc, inv_mul_cancel₀ hTpos.ne', one_mul]
  have hfixed (k : root S) : induced ρ k.val Y = Y := by
    rw [induced_root_linear]
    dsimp [Y]
    rw [map_smul, map_sum]
    congr 1
    have hm (j : root S) (X : Local S E) (hx : X ∈ T) :
        induced ρ j.val X ∈ T := by
      obtain ⟨l, rfl⟩ := (hT X).mp hx
      exact (hT _).mpr ⟨j * l, by rw [Subgroup.coe_mul, map_mul]; rfl⟩
    let e := (induced ρ k.val).toEquiv
    have he (X : Local S E) : X ∈ T ↔ e X ∈ T := by
      refine ⟨hm k X, fun hx => ?_⟩
      have hi := hm k⁻¹ (e X) hx
      have hEq : induced ρ (k⁻¹ : root S).val (e X) = X := by
        change induced ρ (k.val)⁻¹ (induced ρ k.val X) = X
        rw [map_inv]
        exact (induced ρ k.val).symm_apply_apply X
      rwa [hEq] at hi
    exact Finset.sum_equiv e he (fun X _ => (induced_root_linear ρ k X).symm)
  let y := Y.val 1
  have hy : constant (S := S) y = Y := by
    apply Subtype.ext
    funext k
    have he := congrArg (fun F : Local S E => F.val 1) (hfixed k)
    change Y.val 1 = Y.val k
    simpa only [induced_root, one_mul] using he.symm
  exact ⟨y, hy ▸ hdist⟩

private theorem constant_dist (p q : E) :
    dist (constant (S := S) p) (constant q) = dist p q := by
  simp only [dist_eq_norm]
  have hq : constant (S := S) p - constant q = constant (p - q) := by
    apply Subtype.ext
    rfl
  rw [hq, constant_norm]

private theorem orbit_reflects_bounded (p : E) {C : ℝ}
    (hC : ∀ x, dist (constant (S := S) p) (orbit ρ p x) ≤ C) :
    ∃ D : ℝ, ∀ g, dist p (ρ g p) ≤ D := by
  classical
  have bound (a : Aut S) : dist (constant (S := S) p) (induced ρ a (constant p)) ≤ C := by
    rw [← orbit_root ρ p, ← orbit_equivariant, orbit_root]
    exact hC _
  refine ⟨2 * (C + 2) + 1, fun g => ?_⟩
  let n : ℝ := Nat.card (Restriction S ({g} : Finset G))
  let A := max 1 n
  have hA : 1 ≤ A := le_max_left ..
  have hn : n ≤ A := le_max_right ..
  have hn₀ : 0 ≤ n := Nat.cast_nonneg _
  let δ := (3 * A)⁻¹
  have hδ : 0 < δ := inv_pos.mpr (by positivity)
  have hδ₁ : δ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  obtain ⟨F, hFp, hF⟩ := approximately_fixed (induced ρ) (constant p) bound hδ
  obtain ⟨y, hy⟩ := average_shifts ρ F hδ.le hF
  have hpy : dist p y ≤ C + 2 := by
    rw [← constant_dist (S := S)]
    exact (dist_triangle _ F _).trans (by rw [dist_comm (constant p) F]; linarith)
  let a := left S g
  have hYa : dist (constant (S := S) y) (induced ρ a (constant y)) ≤ 3 * δ := by
    calc
      _ ≤ dist (constant (S := S) y) F +
          (dist F (induced ρ a F) + dist (induced ρ a F) (induced ρ a (constant y))) :=
        (dist_triangle _ F _).trans (add_le_add_right (dist_triangle _ (induced ρ a F) _) _)
      _ ≤ _ := by
        rw [AffineIsometryEquiv.dist_map, dist_comm (constant y) F]
        linarith [hF a]
  let U := constant (S := S) y - induced ρ a (constant y)
  have hU (k : root S) : U.val k = y - ρ (eval k g) y := by
    simp [U, a, constant, coefficient, Submodule.coe_sub, Pi.sub_apply]
  have hlocal : Depends ({g} : Finset G) (pointInner U U).val := by
    intro k l e
    have hg := e g (Finset.mem_singleton_self g)
    simp [hU, hg]
  have hterm := eval_le_card_mul_mean h.out (pointInner U U) hlocal
    (fun k => real_inner_self_nonneg) 1
  rw [pointInner_apply, real_inner_self_eq_norm_sq, hU, eval_one, ← local_norm_sq] at hterm
  have hsq : ‖U‖ ^ 2 ≤ (3 * δ) ^ 2 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
    simpa only [U, dist_eq_norm] using hYa
  have hnum : n * (3 * δ) ^ 2 ≤ 1 := by
    calc
      n * (3 * δ) ^ 2 ≤ A ^ 2 * (3 * δ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      _ = 1 := by
        dsimp only [δ]
        field_simp [(show A ≠ 0 by linarith)]
  have hygy : dist y (ρ g y) ≤ 1 := by
    apply (sq_le_sq₀ dist_nonneg (by norm_num)).mp
    exact (show dist y (ρ g y) ^ 2 ≤ n * ‖U‖ ^ 2 by simpa only [dist_eq_norm] using hterm).trans
      ((mul_le_mul_of_nonneg_left hsq hn₀).trans (by simpa using hnum))
  calc
    dist p (ρ g p) ≤ dist p y + (dist y (ρ g y) + dist (ρ g y) (ρ g p)) :=
      (dist_triangle _ y _).trans (add_le_add_right (dist_triangle _ (ρ g y) _) _)
    _ ≤ _ := by rw [AffineIsometryEquiv.dist_map, dist_comm y p]; linarith

end Lift
end S_mo_167994
end OMA

open OMA.S_mo_167994 in
open scoped OMA.S_mo_167994 in
theorem OMA.solution : type_of% @OMA.S_mo_167994.main := by
  intro G _ S hS
  letI : Fact (Subgroup.closure (S : Set G) = ⊤) := ⟨hS⟩
  constructor
  · constructor
    · intro ht E _ _ f hf
      obtain ⟨ρ, hρ⟩ := hf
      obtain ⟨C, hC⟩ := ht E (ρ.comp (left S)) (f 1)
      have hdist (x : G) : dist (f 1) (f x) ≤ C := by
        simpa only [MonoidHom.comp_apply, ← hρ, act_left, mul_one] using hC x
      exact ⟨2 * C, fun x y => (dist_triangle _ (f 1) _).trans (by
        rw [dist_comm (f x)]
        linarith [hdist x, hdist y])⟩
    · intro ht E _ _ ρ p
      obtain ⟨C, hC⟩ := ht (Local S E) (orbit ρ p) ⟨induced ρ, orbit_equivariant ρ p⟩
      exact orbit_reflects_bounded (S := S) ρ p fun x => orbit_root (S := S) ρ p ▸ hC 1 x
  · constructor
    · rintro ⟨E, _, _, ρ, p, hp⟩
      refine ⟨Local S E, inferInstance, inferInstance, orbit ρ p,
        ⟨induced ρ, orbit_equivariant ρ p⟩, fun x R => ?_⟩
      apply (orbit_proper (S := S) ρ p hp (dist (constant (S := S) p) (orbit (S := S) ρ p x) + R)).subset
      intro y hy
      exact (dist_triangle _ (orbit (S := S) ρ p x) _).trans (add_le_add_right hy _)
    · rintro ⟨E, _, _, f, ⟨ρ, hρ⟩, hf⟩
      refine ⟨E, inferInstance, inferInstance, ρ.comp (left S), f 1, fun R => ?_⟩
      convert hf 1 R using 1
      ext x
      simp only [Set.mem_ofPred_eq, MonoidHom.comp_apply, ← hρ, act_left, mul_one]

