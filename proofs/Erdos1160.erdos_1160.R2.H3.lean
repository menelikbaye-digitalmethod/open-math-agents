import OMAReductions.R_Erdos1160_erdos_1160_R2
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.SetLike.Fintype
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Rank
import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Sylow
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.GroupTheory.Solvable
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.End
import Mathlib.Data.Sym.Card
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.Index
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.Order.Atoms
import Mathlib.GroupTheory.Transfer
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.IntervalCases

-- Source module FrattiniGenerators
namespace Erdos1160Certificate.FrattiniGenerators

open Subgroup

variable {G : Type*} [Group G] [Finite G]

/-- Any tuple whose image generates the Frattini quotient generates the group itself. -/
theorem lift_generating_tuple {ι : Type*} (x : ι → G)
    (h : Subgroup.closure (Set.range (fun i => QuotientGroup.mk' (frattini G) (x i))) = ⊤) :
    Subgroup.closure (Set.range x) = ⊤ := by
  let q := QuotientGroup.mk' (frattini G)
  have hh : (Subgroup.closure (Set.range x)).map q = ⊤ := by
    rw [MonoidHom.map_closure, ← Set.range_comp]
    exact h
  apply frattini_nongenerating
  have he := congrArg (Subgroup.comap q) hh
  simpa [Subgroup.comap_map_eq, q] using he

private theorem conditions_at_maximal {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    (M : Subgroup G) (hm : IsCoatom M) :
    (∀ g : G, g^p ∈ M) ∧ (∀ x y : G, (x*y)/(y*x) ∈ M) := by
  let : Group.IsNilpotent G := hG.isNilpotent
  let : M.Normal := NormalizerCondition.normal_of_coatom M
    (Group.normalizerCondition_of_isNilpotent (G:=G)) hm
  let q := QuotientGroup.mk' M
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective M
  let : Nontrivial (G ⧸ M) := not_subsingleton_iff_nontrivial.mp
    (fun h => hm.1 (QuotientGroup.subgroup_eq_top_of_subsingleton M h))
  let : IsSimpleGroup (G ⧸ M) := {
    eq_bot_or_eq_top_of_normal := by
      intro S _
      have hle : M ≤ S.comap q := QuotientGroup.le_comap_mk' M S
      by_cases h : S.comap q = M
      · left
        apply Subgroup.comap_injective hq
        simpa only [MonoidHom.comap_bot, QuotientGroup.ker_mk', q] using h
      · right
        apply Subgroup.comap_injective hq
        simpa only [Subgroup.comap_top] using (hm.ne_iff_eq_top hle).mp h }
  have hP := hG.to_quotient M
  let : Group.IsNilpotent (G ⧸ M) := hP.isNilpotent
  have hp : (Nat.card (G ⧸ M)).Prime := IsSimpleGroup.prime_card
  obtain ⟨k,hk⟩ := hP.exists_card_dvd_pow
  have hcard : Nat.card (G ⧸ M) = p :=
    (Nat.prime_dvd_prime_iff_eq hp Fact.out).mp (hp.dvd_of_dvd_pow hk)
  constructor
  · intro g
    apply (QuotientGroup.eq_one_iff _).mp
    rw [QuotientGroup.mk_pow, ← hcard, pow_card_eq_one']
  · intro x y
    apply QuotientGroup.eq_iff_div_mem.mp
    simp only [QuotientGroup.mk_mul]
    exact IsMulCommutative.is_comm.comm _ _

theorem elementary_quotient {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) :
    (∀ x : G ⧸ frattini G, x^p = 1) ∧
      (∀ x y : G ⧸ frattini G, x*y = y*x) := by
  have contain (z : G) (h : ∀ M : Subgroup G, IsCoatom M → z ∈ M) : z ∈ frattini G := by
    simpa only [frattini, Order.radical, Subgroup.mem_iInf, Set.mem_ofPred_eq] using h
  constructor
  · intro x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
    rw [← QuotientGroup.mk_pow]
    apply (QuotientGroup.eq_one_iff _).mpr
    exact contain _ (fun M hm => (conditions_at_maximal hG M hm).1 g)
  · intro x y
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective y
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    apply QuotientGroup.eq_iff_div_mem.mpr
    exact contain _ (fun M hm => (conditions_at_maximal hG M hm).2 a b)

end Erdos1160Certificate.FrattiniGenerators

-- Source module FrattiniLinear
namespace Erdos1160Certificate.FrattiniLinear

/-- Over the prime residue ring every additive map is already linear. -/
def addAutEquivLinear (p : ℕ) (V : Type*) [AddCommGroup V] [Module (ZMod p) V] :
    (V ≃+ V) ≃ (V ≃ₗ[ZMod p] V) where
  toFun e := {e with map_smul' := ZMod.map_smul e}
  invFun e := e.toAddEquiv
  left_inv e := by ext x; rfl
  right_inv e := by ext x; rfl

private theorem vector_structure (p : ℕ) [Fact p.Prime] (V : Type*)
    [AddCommGroup V] [Finite V] [Module (ZMod p) V] :
    ∃ d : ℕ, Nonempty (V ≃+ (Fin d → ZMod p)) ∧ Nat.card V = p^d ∧
      Nat.card (V ≃+ V) = ∏ i : Fin d, (p^d-p^i.val) := by
  classical
  let d := Module.finrank (ZMod p) V
  let b := Module.finBasis (ZMod p) V
  let e := b.equivFun
  have cardV : Nat.card V = p^d := by
    rw [Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  have gl : (V ≃+ V) ≃ Matrix.GeneralLinearGroup (Fin d) (ZMod p) :=
    (addAutEquivLinear p V).trans <|
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod p) V).symm.toEquiv.trans
        (Matrix.GeneralLinearGroup.toLin' b).symm.toEquiv)
  refine ⟨d, ⟨e.toAddEquiv⟩, cardV, ?_⟩
  rw [Nat.card_congr gl]
  simpa only [ZMod.card] using Matrix.card_GL_field (𝔽:=ZMod p) d

/-- An elementary abelian group admits additive coordinates, and its full
automorphism count is the order of the general linear group. -/
theorem elementary_structure {p : ℕ} [Fact p.Prime] (Q : Type*) [Group Q] [Finite Q]
    (hpow : ∀ x : Q, x^p = 1) (hcomm : ∀ x y : Q, x*y = y*x) :
    ∃ d : ℕ, Nonempty (Q ≃* Multiplicative (Fin d → ZMod p)) ∧
      Nat.card Q = p^d ∧ Nat.card (MulAut Q) =
        ∏ i : Fin d, (p ^ d - p ^ i.val) := by
  let : CommGroup Q := { (inferInstance : Group Q) with mul_comm := hcomm }
  let : Module (ZMod p) (Additive Q) :=
    AddCommGroup.zmodModule (fun x => hpow x.toMul)
  obtain ⟨d, ⟨e⟩, hcard, haut⟩ := vector_structure p (Additive Q)
  refine ⟨d, ⟨(MulEquiv.toAdditiveLeft).symm e⟩, hcard, ?_⟩
  exact (Nat.card_congr (MulEquiv.toAdditive (G:=Q) (H:=Q))).trans haut

theorem frattini_structure {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) :
    ∃ d : ℕ, Nonempty ((G ⧸ frattini G) ≃* Multiplicative (Fin d → ZMod p)) ∧
      Nat.card (G ⧸ frattini G) = p^d ∧ Nat.card (MulAut (G ⧸ frattini G)) =
        ∏ i : Fin d, (p ^ d - p ^ i.val) := by
  obtain ⟨hp,hcomm⟩ := FrattiniGenerators.elementary_quotient hG
  exact elementary_structure (G ⧸ frattini G) hp hcomm

end Erdos1160Certificate.FrattiniLinear

-- Source module RankLift
namespace Erdos1160Certificate.RankLift

open Subgroup

variable {G : Type*} [Group G] [Finite G] (K : Subgroup G) [K.Normal]

/-- Generating modulo any subgroup contained in the Frattini subgroup suffices. -/
theorem closure_top_of_quotient {ι : Type*} (hK : K ≤ frattini G) (x : ι → G)
    (h : closure (Set.range fun i => QuotientGroup.mk' K (x i)) = ⊤) :
    closure (Set.range x) = ⊤ := by
  let q := QuotientGroup.mk' K
  have hmap : (closure (Set.range x)).map q = ⊤ := by
    rw [MonoidHom.map_closure, ← Set.range_comp]
    exact h
  have hsup := congrArg (Subgroup.comap q) hmap
  have hfull : closure (Set.range x) ⊔ K = ⊤ := by
    simpa [q, Subgroup.comap_map_eq] using hsup
  apply frattini_nongenerating
  exact top_unique (hfull ▸ sup_le_sup_left hK _)

/-- Starting with a specified free presentation of the quotient, choose
lifts of those same generators. The free map is onto G, and projecting it
recovers the original presentation map as a homomorphism. -/
theorem lift_free_surjection {d : ℕ} (hK : K ≤ frattini G)
    (f : FreeGroup (Fin d) →* G ⧸ K) (hf : Function.Surjective f) :
    ∃ x : Fin d → G, Function.Surjective (FreeGroup.lift x) ∧
      (QuotientGroup.mk' K).comp (FreeGroup.lift x) = f := by
  let q := QuotientGroup.mk' K
  choose x hx using fun i : Fin d => QuotientGroup.mk'_surjective K (f (FreeGroup.of i))
  have same : q.comp (FreeGroup.lift x) = f := by
    apply FreeGroup.ext_hom
    intro i
    simpa [q] using hx i
  refine ⟨x, ?_, same⟩
  apply FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr
  apply closure_top_of_quotient K hK
  have hgf : (fun i => q (x i)) = (fun i => f (FreeGroup.of i)) := funext hx
  change closure (Set.range (fun i => q (x i))) = ⊤
  rw [hgf, ←FreeGroup.range_lift_eq_closure]
  have he : FreeGroup.lift (fun i => f (FreeGroup.of i)) = f := by
    apply FreeGroup.ext_hom
    simp
  rw [he]
  exact MonoidHom.range_eq_top.mpr hf

/-- The same conclusion for a prescribed quotient model Q and epimorphism π. -/
theorem lift_free_surjection_of_epi {Q : Type*} [Group Q] {d : ℕ} (π : G →* Q)
    (hπ : Function.Surjective π) (hK : π.ker ≤ frattini G)
    (f : FreeGroup (Fin d) →* Q) (hf : Function.Surjective f) :
    ∃ x : Fin d → G, Function.Surjective (FreeGroup.lift x) ∧
      π.comp (FreeGroup.lift x) = f := by
  choose x hx using fun i : Fin d => hπ (f (FreeGroup.of i))
  have same : π.comp (FreeGroup.lift x) = f := by
    apply FreeGroup.ext_hom
    intro i
    simpa using hx i
  refine ⟨x, MonoidHom.range_eq_top.mp ?_, same⟩
  apply frattini_nongenerating
  have hfull : (FreeGroup.lift x).range.map π = ⊤ := by
    rw [MonoidHom.map_range, same]
    exact MonoidHom.range_eq_top.mpr hf
  have he := congrArg (Subgroup.comap π) hfull
  have hr : (FreeGroup.lift x).range ⊔ π.ker = ⊤ := by
    simpa only [Subgroup.comap_map_eq, Subgroup.comap_top] using he
  exact top_unique (hr ▸ sup_le_sup_left hK _)

theorem rank_quotient_eq (hK : K ≤ frattini G) : Group.rank (G ⧸ K) = Group.rank G := by
  classical
  let q := QuotientGroup.mk' K
  apply le_antisymm (Group.rank_le_of_surjective q (QuotientGroup.mk'_surjective K))
  obtain ⟨S,hs,hgen⟩ := Group.rank_spec (G ⧸ K)
  choose x hx using fun a : S => QuotientGroup.mk'_surjective K a.val
  have image : Set.range (fun a : S => q (x a)) = S := by
    have ee : (fun a : S => q (x a)) = (fun a : S => a.val) := funext hx
    rw [ee]
    exact Subtype.range_coe
  have htop := closure_top_of_quotient K hK x (image ▸ hgen)
  let T := Finset.univ.image x
  have ht : (T : Set G) = Set.range x := by simp [T]
  have hle := Group.rank_le (S:=T) (ht ▸ htop)
  exact hle.trans (by simpa [T,hs] using Finset.card_image_le (s:=(Finset.univ : Finset S)) (f:=x))

end Erdos1160Certificate.RankLift

-- Source module FrattiniRankInvariance
namespace Erdos1160Certificate.RankLift
open Subgroup
variable {G : Type*} [Group G] (K : Subgroup G) [K.Normal]

theorem frattini_comap_of_le (hK : K ≤ frattini G) :
    (frattini (G ⧸ K)).comap (QuotientGroup.mk' K) = frattini G := by
  let q := QuotientGroup.mk' K
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective K
  apply le_antisymm _ (frattini_le_comap_frattini_of_surjective hq)
  intro g hg
  simp only [frattini, Order.radical, Subgroup.mem_iInf, Set.mem_ofPred_eq]
  intro M hm
  have hker : q.ker ≤ M := by
    rw [show q.ker = K from QuotientGroup.ker_mk' K]
    exact hK.trans (frattini_le_coatom hm)
  have restore := Subgroup.comap_map_eq_self hker
  have coat : IsCoatom (M.map q) := by
    constructor
    · intro h
      have he := congrArg (Subgroup.comap q) h
      rw [restore,Subgroup.comap_top] at he
      exact hm.1 he
    · intro L hL
      have lt : M < L.comap q := by
        rwa [←restore, Subgroup.comap_lt_comap_of_surjective hq]
      apply Subgroup.comap_injective hq
      rw [Subgroup.comap_top]
      exact hm.2 _ lt
  have hmem : g ∈ (M.map q).comap q := frattini_le_coatom coat hg
  rwa [restore] at hmem

theorem frattini_map_of_le (hK : K ≤ frattini G) :
    (frattini G).map (QuotientGroup.mk' K) = frattini (G ⧸ K) := by
  nth_rewrite 1 [←frattini_comap_of_le K hK]
  exact Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective K) _

/-- Quotienting by a normal subgroup inside Φ leaves the Frattini quotient
unchanged as a group, thus also its dimension over the prime field. -/
noncomputable def frattini_quotient_congr (hK : K ≤ frattini G) :
    ((G ⧸ K) ⧸ frattini (G ⧸ K)) ≃* (G ⧸ frattini G) :=
  (QuotientGroup.quotientMulEquivOfEq (frattini_map_of_le K hK).symm).trans
    (QuotientGroup.quotientQuotientEquivQuotient K (frattini G) hK)

end Erdos1160Certificate.RankLift

-- Source module OfficialCountBridge
namespace Erdos1160Certificate.OfficialCount

open CategoryTheory

-- These three lemmas are from the merged reduction Erdos1160.erdos_1160.R2
-- by @wojcik-kacper and establish finiteness without any external assumptions.
lemma finiteGrp_iso_of_mulEquiv {G H : FiniteGrp.{0}} (e : G ≃* H) : Nonempty (G ≅ H) :=
  ⟨{ hom := FiniteGrp.ofHom e.toMonoidHom
     inv := FiniteGrp.ofHom e.symm.toMonoidHom
     hom_inv_id := by ext x; exact e.symm_apply_apply x
     inv_hom_id := by ext x; exact e.apply_symm_apply x }⟩

lemma mulEquiv_of_finiteGrp_iso {G H : FiniteGrp.{0}} (e : G ≅ H) : Nonempty (G ≃* H) :=
  ⟨{ toFun := e.hom.hom.hom
     invFun := e.inv.hom.hom
     left_inv := fun x => congrArg (fun f : G ⟶ G => f.hom.hom x) e.hom_inv_id
     right_inv := fun x => congrArg (fun f : H ⟶ H => f.hom.hom x) e.inv_hom_id
     map_mul' := e.hom.hom.hom.map_mul }⟩

lemma finite_groups_of_order (k : ℕ) :
    (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = k}).Finite := by
  classical
  let mkQ : (Fin k → Fin k → Fin k) → Set (Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})) :=
    fun m => if h : ∃ g : Group (Fin k), g.mul = m then
      {Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) (@FiniteGrp.of (Fin k) h.choose _)}
    else ∅
  have hfin : (⋃ m : Fin k → Fin k → Fin k, mkQ m).Finite :=
    Set.finite_iUnion fun m => by
      dsimp only [mkQ]
      split_ifs
      · exact Set.finite_singleton _
      · exact Set.finite_empty
  refine hfin.subset ?_
  rintro _ ⟨G, hG, rfl⟩
  have e : G ≃ Fin k := Finite.equivFinOfCardEq hG
  let gFin : Group (Fin k) := e.symm.group
  have hex : ∃ g : Group (Fin k), g.mul = gFin.mul := ⟨gFin, rfl⟩
  refine Set.mem_iUnion.mpr ⟨gFin.mul, ?_⟩
  dsimp only [mkQ]
  rw [dif_pos hex, Set.mem_singleton_iff]
  apply Quotient.sound
  have iso : G ≃* @FiniteGrp.of (Fin k) hex.choose _ :=
    { toEquiv := e
      map_mul' := fun x y => by
        change e (x * y) = hex.choose.mul (e x) (e y)
        rw [hex.choose_spec]
        change e (x * y) = e (e.symm (e x) * e.symm (e y))
        simp }
  exact finiteGrp_iso_of_mulEquiv iso

abbrev IsoClass := Quotient (isIsomorphicSetoid FiniteGrp.{0})

def classOf (G : FiniteGrp.{0}) : IsoClass := Quotient.mk _ G

def classesOfOrder (n : ℕ) : Set IsoClass := classOf '' {G | Nat.card G = n}

def familyClasses {ι : Type*} (F : ι → FiniteGrp.{0}) : Set IsoClass :=
  Set.range fun i => classOf (F i)

theorem family_count_le {ι : Type*} (F : ι → FiniteGrp.{0}) (n : ℕ)
    (hcard : ∀ i, Nat.card (F i) = n) :
    (familyClasses F).ncard ≤ (classesOfOrder n).ncard := by
  apply Set.ncard_le_ncard _ (finite_groups_of_order n)
  rintro _ ⟨i, rfl⟩
  exact ⟨F i, hcard i, rfl⟩

noncomputable def classEnumeration {ι : Type*} [Finite ι] (F : ι → FiniteGrp.{0}) :
    (familyClasses F) ≃ Fin (familyClasses F).ncard := by
  letI : Finite (familyClasses F) := Set.finite_range _
  exact Finite.equivFinOfCardEq rfl

noncomputable def label {ι : Type*} [Finite ι] (F : ι → FiniteGrp.{0}) (i : ι) :
    Fin (familyClasses F).ncard := classEnumeration F ⟨classOf (F i), i, rfl⟩

theorem label_eq_iff {ι : Type*} [Finite ι] (F : ι → FiniteGrp.{0}) (i j : ι) :
    label F i = label F j ↔ Nonempty (F i ≅ F j) := by
  constructor
  · intro h
    have hs := (classEnumeration F).injective h
    exact Quotient.exact (congrArg Subtype.val hs)
  · intro h
    apply (classEnumeration F).congr_arg
    apply Subtype.ext
    exact Quotient.sound h

noncomputable def representative {ι : Type*} [Finite ι] (F : ι → FiniteGrp.{0})
    (c : Fin (familyClasses F).ncard) : ι :=
  ((classEnumeration F).symm c).property.choose

@[simp] theorem label_representative {ι : Type*} [Finite ι] (F : ι → FiniteGrp.{0})
    (c : Fin (familyClasses F).ncard) : label F (representative F c) = c := by
  have h := ((classEnumeration F).symm c).property.choose_spec
  apply (classEnumeration F).symm.injective
  rw [label, Equiv.symm_apply_apply]
  apply Subtype.ext
  exact h

theorem representative_injective {ι : Type*} [Finite ι] (F : ι → FiniteGrp.{0}) :
    Function.Injective (representative F) :=
  Function.LeftInverse.injective (label_representative F)

noncomputable def toRepresentative {ι : Type*} [Finite ι] (F : ι → FiniteGrp.{0}) (i : ι) :
    F i ≃* F (representative F (label F i)) :=
  (mulEquiv_of_finiteGrp_iso ((label_eq_iff F _ _).1 (label_representative F _).symm).some).some

end Erdos1160Certificate.OfficialCount

-- Source module RankStrata
namespace Erdos1160Certificate.RankStrata
open Subgroup CategoryTheory

variable {G : Type*} [Group G] [Finite G] {p a d : ℕ} [hp : Fact p.Prime]

/-- The Frattini quotient rank is recorded by its cardinality over the prime field. -/
def InStratum (p d : ℕ) (G : Type*) [Group G] : Prop := Nat.card (G ⧸ frattini G) = p^d

theorem quotient_rank_le (hG : Nat.card G = p^a) (hQ : InStratum p d G) : d ≤ a := by
  have h := (frattini G).card_eq_card_quotient_mul_card_subgroup
  change Nat.card (G ⧸ frattini G) = p^d at hQ
  rw [hG,hQ] at h
  have le := Nat.le_mul_of_pos_right (p^d) (Nat.card_pos (α := frattini G))
  exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp (h ▸ le)

theorem pos_rank (hG : Nat.card G = p^a) (ha : 0<a) (hQ : InStratum p d G) : 0<d := by
  by_contra! hd
  have d0 : d=0 := by omega
  subst d
  have h1 : Nat.card (G ⧸ frattini G) = 1 := by simpa [InStratum] using hQ
  have hin : Subsingleton (G ⧸ frattini G) := (Nat.card_eq_one_iff_unique.mp h1).1
  have htop := QuotientGroup.subgroup_eq_top_of_subsingleton (frattini G) hin
  have htriv : (⊥ : Subgroup G) = ⊤ := frattini_nongenerating (by simpa using htop)
  have hcard := congrArg (fun H : Subgroup G => Nat.card H) htriv
  simp only [Subgroup.card_bot,Subgroup.card_top,hG] at hcard
  have hgt : 1 < p^a := one_lt_pow₀ hp.out.one_lt ha.ne'
  omega

theorem exists_stratum (hG : Nat.card G = p^a) (ha : 0<a) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ a ∧ InStratum p d G := by
  obtain ⟨d,_,hQ,_⟩ := FrattiniLinear.frattini_structure (IsPGroup.of_card hG)
  exact ⟨d,pos_rank hG ha hQ,quotient_rank_le hG hQ,hQ⟩

theorem full_rank_bot (hG : Nat.card G = p^a) (hQ : InStratum p a G) : frattini G = ⊥ := by
  have h := (frattini G).card_eq_card_quotient_mul_card_subgroup
  change Nat.card (G ⧸ frattini G) = p^a at hQ
  rw [hG,hQ] at h
  apply Subgroup.card_eq_one.mp
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.out.pos) (by simpa using h.symm)

theorem strict_rank_nontrivial (hG : Nat.card G = p^a) (hQ : InStratum p d G)
    (h : d<a) : frattini G ≠ ⊥ := by
  intro he
  have hprod := (frattini G).card_eq_card_quotient_mul_card_subgroup
  change Nat.card (G ⧸ frattini G) = p^d at hQ
  rw [hG,hQ,he,Subgroup.card_bot,mul_one] at hprod
  exact h.ne ((Nat.pow_right_inj hp.out.one_lt).1 hprod.symm)

theorem full_rank_model (hG : Nat.card G = p^a) (hQ : InStratum p a G) :
    Nonempty (G ≃* Multiplicative (Fin a → ZMod p)) := by
  obtain ⟨d,⟨e⟩,cq,_⟩ := FrattiniLinear.frattini_structure (IsPGroup.of_card hG)
  have da := (Nat.pow_right_inj hp.out.one_lt).1 (cq.symm.trans hQ)
  subst d
  have bot := full_rank_bot hG hQ
  exact ⟨((QuotientGroup.quotientMulEquivOfEq bot).trans (QuotientGroup.quotientBot)).symm.trans e⟩

theorem rank_one_cyclic (hQ : InStratum p 1 G) : IsCyclic G := by
  let q := QuotientGroup.mk' (frattini G)
  have hcard : Nat.card (G ⧸ frattini G) = p := by simpa [InStratum] using hQ
  let : IsCyclic (G ⧸ frattini G) := isCyclic_of_prime_card hcard
  obtain ⟨z,hz⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic (G ⧸ frattini G))
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (frattini G) z
  apply isCyclic_iff_exists_zpowers_eq_top.mpr
  refine ⟨x, frattini_nongenerating ?_⟩
  have hmap : (Subgroup.zpowers x).map q = ⊤ := (q.map_zpowers x).trans hz
  have he := congrArg (Subgroup.comap q) hmap
  simpa only [Subgroup.comap_map_eq,q,QuotientGroup.ker_mk',Subgroup.comap_top] using he

theorem quotient_in_stratum (K : Subgroup G) [K.Normal] (hK : K ≤ frattini G)
    (hr : InStratum p d G) : InStratum p d (G ⧸ K) :=
  (Nat.card_congr (RankLift.frattini_quotient_congr K hK).toEquiv).trans hr

end Erdos1160Certificate.RankStrata

-- Source module CubePowers
namespace Erdos1160Certificate.Cube

variable {G : Type*} [Group G]

/-- Reordering two elements whose commutator is central. -/
theorem move_pow (x y c : G) (h : y*x=c*(x*y)) (hc : c ∈ Subgroup.center G) (n : ℕ) :
    y^n*x = c^n*(x*y^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      y^(n+1)*x = y*(y^n*x) := by rw [pow_succ',mul_assoc]
      _ = y*(c^n*(x*y^n)) := by rw [ih]
      _ = c^n*((y*x)*y^n) := by
        rw [← mul_assoc y (c^n) _, Subgroup.mem_center_iff.mp ((Subgroup.center G).pow_mem hc n) y]
        simp only [mul_assoc]
      _ = c^(n+1)*(x*y^(n+1)) := by rw [h,pow_succ c,pow_succ' y]; simp only [mul_assoc]

theorem class_two_power (x y c : G) (h : y*x=c*(x*y)) (hc : c ∈ Subgroup.center G) (n : ℕ) :
    (x*y)^n = c^(n.choose 2) * (x^n*y^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have cen := Subgroup.mem_center_iff.mp ((Subgroup.center G).pow_mem hc n) (x^n)
    have calc1 : (x^n*y^n)*(x*y) = c^n * (x^(n+1)*y^(n+1)) := by
      calc
        _ = x^n*(y^n*x)*y := by simp only [mul_assoc]
        _ = x^n*(c^n*(x*y^n))*y := by rw [move_pow x y c h hc]
        _ = c^n*(x^(n+1)*y^(n+1)) := by rw [← mul_assoc (x^n) (c^n) _,cen]; simp only [pow_succ,mul_assoc]
    calc
      (x*y)^(n+1) = c^(n.choose 2) * ((x^n*y^n)*(x*y)) := by rw [pow_succ,ih,mul_assoc]
      _ = c^(n.choose 2 + n) * (x^(n+1)*y^(n+1)) := by rw [calc1,pow_add c (n.choose 2) n,mul_assoc]
      _ = _ := by rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm (n.choose 2) n]

theorem odd_dvd_choose_two {p : ℕ} (h : Odd p) : p ∣ p.choose 2 := by
  obtain ⟨k,rfl⟩ := h
  rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_div_assoc _ (dvd_mul_right _ _)]
  exact dvd_mul_right _ _

variable (K : Subgroup G) [K.Normal] {p : ℕ}

/-- If the quotient and its central kernel both have exponent p, and the
quotient is abelian, the p-th power is a homomorphism for odd p. -/
def powerMap (hp : Odd p) (central : K ≤ Subgroup.center G)
    (killed : ∀ c : K, c^p=1)
    (qpow : ∀ z : G ⧸ K, z^p=1) (comm : ∀ a b : G ⧸ K, a*b=b*a) : G →* K where
  toFun x := ⟨x^p, (QuotientGroup.eq_one_iff (N:=K) _).mp
    ((QuotientGroup.mk_pow K x p).trans (qpow (QuotientGroup.mk x)))⟩
  map_one' := Subtype.ext (one_pow _)
  map_mul' x y := by
    apply Subtype.ext
    let c := y*x*(x*y)⁻¹
    have ck : c ∈ K := by
      apply (QuotientGroup.eq_one_iff (N:=K) _).mp
      change (QuotientGroup.mk' K) (y*x*(x*y)⁻¹) = 1
      simp only [map_mul,map_inv,comm ((QuotientGroup.mk' K) y) ((QuotientGroup.mk' K) x), mul_inv_cancel]
    have cyc : c^p=1 := congrArg Subtype.val (killed ⟨c,ck⟩)
    have r : y*x = c*(x*y) := by simp [c,mul_assoc]
    have cpow := orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one cyc).trans (odd_dvd_choose_two hp))
    change (x*y)^p = x^p*y^p
    rw [class_two_power x y c r (central ck), cpow,one_mul]

end Erdos1160Certificate.Cube

-- Source module CubePair
namespace Erdos1160Certificate.Cube
open scoped commutatorElement
variable {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]

/-- The subgroup criterion for a generating pair. -/
def Generates (x y : G) : Prop := ∀ L : Subgroup G, x ∈ L → y ∈ L → L=⊤

theorem generates_swap {x y : G} (g : Generates x y) : Generates y x :=
  fun K hy hx => g K hx hy

/-- Shearing one generator by an arbitrary integer power of the other
preserves generation, without any normality assumption. -/
theorem generates_shear {x y : G} (g : Generates x y) (k : ℤ) :
    Generates x (x^k*y) := by
  intro L hx hy
  apply g L hx
  have h := L.mul_mem (L.inv_mem (L.zpow_mem hx k)) hy
  simpa using h

theorem pow_eq_on_prime_subgroup {K : Subgroup G} (ck : Nat.card K=p)
    {x y : G} (hx : x ∈ K) (hy : y ∈ K) (hn : x ≠ 1) :
    ∃ n : ℤ, x^n=y := by
  let a : K := ⟨x,hx⟩
  have ha : a ≠ 1 := fun e => hn (congrArg Subtype.val e)
  obtain ⟨n,h⟩ := Subgroup.mem_zpowers_iff.mp
    (mem_zpowers_of_prime_card (g':=(⟨y,hy⟩:K)) ck ha)
  exact ⟨n,congrArg Subtype.val h⟩

/-- If some generator has nonzero p-th power, one can shear the other
generator until its p-th power is trivial. -/
theorem normalized_powers (K : Subgroup G) [K.Normal] (ck : Nat.card K=p)
    (c : K ≤ Subgroup.center G) (odd : Odd p)
    (qpow : ∀ z : G ⧸ K, z^p=1) (comm : ∀ a b : G ⧸ K, a*b=b*a)
    (x y : G) (gen : Generates x y) :
    ∃ a b : G, Generates a b ∧ b^p=1 ∧ (x^p≠1 ∨ y^p≠1 → a^p≠1) := by
  let pw := powerMap K odd c (fun z => by rw [← ck]; exact pow_card_eq_one') qpow comm
  have shear (v w : G) (gv : Generates v w) (hv : v^p≠1) :
      ∃ u : G, Generates v u ∧ u^p=1 := by
    have hm1 : v^p ∈ K := (pw v).property
    have hm2 : (w^p)⁻¹ ∈ K := K.inv_mem (pw w).property
    obtain ⟨n, hn⟩ := pow_eq_on_prime_subgroup ck hm1 hm2 hv
    refine ⟨v^n*w, generates_shear gv n, ?_⟩
    have h := congrArg Subtype.val (pw.map_mul (v^n) w)
    rw [map_zpow] at h
    change (v^n*w)^p=(v^p)^n*w^p at h
    rw [h,hn,inv_mul_cancel]
  by_cases hx : x^p=1
  · by_cases hy : y^p=1
    · exact ⟨x,y,gen,hy,by simp [hx,hy]⟩
    · obtain ⟨b, hb, hk⟩ := shear y x (generates_swap gen) hy
      exact ⟨y,b,hb,hk,fun _ => hy⟩
  · obtain ⟨b,hb,hk⟩ := shear x y gen hx
    exact ⟨x,b,hb,hk,fun _ => hx⟩

theorem comm_zpow_right (a b : G) (h : ⁅a,b⁆ ∈ Subgroup.center G) (n : ℤ) :
    ⁅a,b^n⁆ = ⁅a,b⁆^n := by
  have hc : Commute ⁅a,b⁆ b := (Subgroup.mem_center_iff.mp h b).symm
  have hcon : MulAut.conj a b = ⁅a,b⁆ * b := by simp [MulAut.conj_apply,commutatorElement_def,mul_assoc]
  calc
    _ = MulAut.conj a (b^n) * (b^n)⁻¹ := rfl
    _ = (⁅a,b⁆^n*b^n)*(b^n)⁻¹ := by rw [map_zpow,hcon,hc.mul_zpow]
    _ = _ := by simp

theorem gen_zpow_second {a b : G} (gen : Generates a b) (hb : b^p=1) (n : ℤ)
    (hn : b^n ≠ 1) : Generates a (b^n) := by
  have bne : b≠1 := by intro e; simp [e] at hn
  have horder : orderOf b=p := ((Nat.dvd_prime (Fact.out : p.Prime)).mp
    (orderOf_dvd_of_pow_eq_one hb)).resolve_left (fun h => bne (orderOf_eq_one_iff.mp h))
  have card := (Nat.card_zpowers b).trans horder
  obtain ⟨k, hk⟩ := pow_eq_on_prime_subgroup card
    ((Subgroup.zpowers b).zpow_mem (Subgroup.mem_zpowers _) n) (Subgroup.mem_zpowers _) hn
  intro L ha hbn
  apply gen L ha
  exact hk ▸ L.zpow_mem hbn k

/-- The three possible nonzero defect patterns after changing a generating
pair and the generator of the central kernel. -/
theorem normal_forms (K : Subgroup G) [K.Normal] (ck : Nat.card K=p)
    (c : K ≤ Subgroup.center G) (odd : Odd p)
    (qp : ∀ z : G ⧸ K, z^p=1) (qc : ∀ a b : G ⧸ K, a*b=b*a)
    (x y : G) (gen : Generates x y)
    (nonzero : ∀ a b : G, Generates a b → a^p=1 → b^p=1 → ⁅a,b⁆ ≠ 1) :
    ∃ a b : G, Generates a b ∧ b^p=1 ∧
      ((a^p=1 ∧ ⁅a,b⁆≠1) ∨ (a^p≠1 ∧ (⁅a,b⁆=1 ∨ ⁅a,b⁆=a^p))) := by
  obtain ⟨a,b,g,hb,_⟩ := normalized_powers K ck c odd qp qc x y gen
  by_cases ha : a^p=1
  · exact ⟨a,b,g,hb,Or.inl ⟨ha,nonzero a b g ha hb⟩⟩
  by_cases hcomm : ⁅a,b⁆=1
  · exact ⟨a,b,g,hb,Or.inr ⟨ha,Or.inl hcomm⟩⟩
  have cmem : ⁅a,b⁆ ∈ K := by
    apply (QuotientGroup.eq_one_iff (N:=K) _).mp
    change QuotientGroup.mk' K ⁅a,b⁆ = 1
    rw [map_commutatorElement,commutatorElement_eq_one_iff_commute]
    exact qc _ _
  have ap : a^p ∈ K := (QuotientGroup.eq_one_iff (N:=K) _).mp
    ((QuotientGroup.mk_pow K a p).trans (qp _))
  obtain ⟨n, hn⟩ := pow_eq_on_prime_subgroup ck cmem ap hcomm
  have hc : ⁅a,b^n⁆=a^p := (comm_zpow_right a b (c cmem) n).trans hn
  have bne : b^n≠1 := by intro e; rw [e,commutatorElement_def] at hc; simp at hc; exact ha hc.symm
  refine ⟨a,b^n,gen_zpow_second g hb n bne,?_,Or.inr ⟨ha,Or.inr hc⟩⟩
  rw [← zpow_natCast, ← zpow_mul, mul_comm n, zpow_mul, zpow_natCast, hb, one_zpow]

end Erdos1160Certificate.Cube

-- Source module Presentations
namespace Erdos1160Certificate.Upper

def HasPresentation (G : Type) [Group G] (d R : ℕ) : Prop :=
  ∃ f : FreeGroup (Fin d) →* G, Function.Surjective f ∧
    ∃ rel : Fin R → FreeGroup (Fin d), Subgroup.normalClosure (Set.range rel)=f.ker

theorem presentation_equiv {G J : Type} [Group G] [Group J] {d R : ℕ}
    (e : G ≃* J) (h : HasPresentation G d R) : HasPresentation J d R := by
  obtain ⟨f,hf,rel,hrel⟩ := h
  refine ⟨e.toMonoidHom.comp f,e.surjective.comp hf,rel,?_⟩
  rw [hrel]
  ext x
  change f x=1 ↔ e (f x)=1
  simp

end Erdos1160Certificate.Upper

-- Source module CentralDefect
namespace Erdos1160Certificate.CentralDefect

/-- Two surjective evaluations of the same generators are isomorphic if their
central defects agree on normal generators of the common quotient relations. -/
theorem same_defects {F A B C : Type*} [Group F] [Group A] [Group B] [Group C]
    (f : F →* A) (g : F →* B) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (u : C →* A) (v : C →* B) (hu : Function.Injective u) (hv : Function.Injective v)
    (cu : ∀ c, u c ∈ Subgroup.center A) (cv : ∀ c, v c ∈ Subgroup.center B)
    (R : Set F) (ka : f.ker ≤ Subgroup.normalClosure R) (kb : g.ker ≤ Subgroup.normalClosure R)
    (agree : ∀ x ∈ R, ∃ c, u c=f x ∧ v c=g x) : Nonempty (A ≃* B) := by
  let diag := (u.prod v).range
  have center : diag ≤ Subgroup.center (A × B) := by
    rintro _ ⟨c,rfl⟩
    apply Subgroup.mem_center_iff.mpr
    intro ab
    exact Prod.ext (Subgroup.mem_center_iff.mp (cu c) ab.1)
      (Subgroup.mem_center_iff.mp (cv c) ab.2)
  let _ : diag.Normal := ⟨fun n hn x => by
    rw [Subgroup.mem_center_iff.mp (center hn) x, mul_assoc, mul_inv_cancel, mul_one]
    exact hn⟩
  have le : Subgroup.normalClosure R ≤ diag.comap (f.prod g) := by
    apply Subgroup.normalClosure_le_normal
    intro x hx
    obtain ⟨c,ha,hb⟩ := agree x hx
    exact ⟨c,Prod.ext ha hb⟩
  have eq : f.ker=g.ker := by
    apply le_antisymm
    · intro x hx
      obtain ⟨c,he⟩ := le (ka hx)
      have ha := congrArg Prod.fst he
      have hb := congrArg Prod.snd he
      change u c=f x at ha
      change v c=g x at hb
      have hone : c=1 := hu ((ha.trans hx).trans (map_one u).symm)
      simpa [hone] using hb.symm
    · intro x hx
      obtain ⟨c,he⟩ := le (kb hx)
      have ha := congrArg Prod.fst he
      have hb := congrArg Prod.snd he
      change u c=f x at ha
      change v c=g x at hb
      have hone : c=1 := hv ((hb.trans hx).trans (map_one v).symm)
      simpa [hone] using ha.symm
  exact ⟨(QuotientGroup.quotientKerEquivOfSurjective f hf).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq eq).trans (QuotientGroup.quotientKerEquivOfSurjective g hg))⟩

end Erdos1160Certificate.CentralDefect

-- Source module CentralDefectCount
namespace Erdos1160Certificate.CentralDefect
open OfficialCount

structure Realization (F C : Type) [Group F] [Group C] (R : Set F) where
  grp : FiniteGrp.{0}
  eval : F →* grp
  eval_surj : Function.Surjective eval
  incl : C →* grp
  incl_inj : Function.Injective incl
  central : ∀ c, incl c ∈ Subgroup.center grp
  ker_le : eval.ker ≤ Subgroup.normalClosure R
  defects : R → C
  defect_spec : ∀ w, incl (defects w) = eval w.val

/-- At most |C|^|R| unmarked group types occur in a fixed central
presentation family. This counts isomorphism classes, not chosen generators. -/
theorem central_subset_count (F C : Type) [Group F] [Group C] [Finite C]
    (R : Set F) [Finite R]
    (S : Set IsoClass) (hs : S ⊆ Set.range (fun X : Realization F C R => classOf X.grp)) :
    S.ncard ≤
      (Nat.card C)^(Nat.card R) := by
  classical
  by_cases h : Nonempty (Realization F C R)
  · let decode (v : R → C) := if hv : ∃ X : Realization F C R, X.defects=v then
        classOf hv.choose.grp else classOf h.some.grp
    have sub : Set.range (fun X : Realization F C R => classOf X.grp) ⊆
        decode '' Set.univ := by
      rintro _ ⟨A,rfl⟩
      have hv : ∃ X : Realization F C R, X.defects=A.defects := ⟨A,rfl⟩
      refine ⟨A.defects,Set.mem_univ _,?_⟩
      simp only [decode,dif_pos hv]
      apply Quotient.sound
      apply finiteGrp_iso_of_mulEquiv
      apply Classical.choice
      apply same_defects hv.choose.eval A.eval hv.choose.eval_surj A.eval_surj
        hv.choose.incl A.incl hv.choose.incl_inj A.incl_inj hv.choose.central A.central
        R hv.choose.ker_le A.ker_le
      intro w hw
      let s : R := ⟨w,hw⟩
      exact ⟨A.defects s, (congrArg hv.choose.incl (congrFun hv.choose_spec s).symm).trans (hv.choose.defect_spec s), A.defect_spec s⟩
    have hsize : (decode '' Set.univ).ncard ≤ (Set.univ : Set (R → C)).ncard := Set.ncard_image_le
    exact (Set.ncard_le_ncard (hs.trans sub) (Set.finite_univ.image _)).trans (by simpa only [Set.ncard_univ,Nat.card_fun] using hsize)
  · have hem : Set.range (fun X : Realization F C R => classOf X.grp) = ∅ := by
      ext x
      exact ⟨fun ⟨X,_⟩ => (h ⟨X⟩).elim,fun hx => hx.elim⟩
    rw [hem] at hs
    simp [Set.eq_empty_iff_forall_notMem.mpr (fun _ hx => hs hx)]

theorem central_count (F C : Type) [Group F] [Group C] [Finite C]
    (R : Set F) [Finite R] :
    (Set.range (fun X : Realization F C R => classOf X.grp)).ncard ≤
      (Nat.card C)^(Nat.card R) :=
  central_subset_count F C R _ (fun _ hx => hx)

end Erdos1160Certificate.CentralDefect

-- Source module CentralKernelStep
namespace Erdos1160Certificate.CentralKernel

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

/-- Every nontrivial normal subgroup of a finite p-group meets its center
nontrivially: use the conjugation action on the normal subgroup. -/
theorem inf_center_ne_bot (hG : IsPGroup p G) (M : Subgroup G) [M.Normal] (hm : M ≠ ⊥) :
    M ⊓ Subgroup.center G ≠ ⊥ := by
  have nt := M.nontrivial_iff_ne_bot.mpr hm
  obtain ⟨e, he, ce⟩ := (hG.to_subgroup M).nontrivial_iff_card.mp nt
  have hd : p ∣ Nat.card M := ce ▸ dvd_pow_self _ he.ne'
  let : MulAction G M := MulAction.compHom M (MulAut.conjNormal (H := M))
  have fix1 : (1 : M) ∈ MulAction.fixedPoints G M := by
    intro g
    change (MulAut.conjNormal g : MulAut M) 1 = 1
    exact map_one _
  obtain ⟨x,hx,hne⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point M hd fix1
  have cent : x.val ∈ Subgroup.center G := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    have eq := congrArg Subtype.val (hx g)
    change g*x.val*g⁻¹=x.val at eq
    calc g*x.val = g*x.val*g⁻¹*g := by simp
         _ = x.val*g := congrArg (· * g) eq
  have xm : x.val ∈ M ⊓ Subgroup.center G := ⟨x.property,cent⟩
  intro eq
  rw [eq] at xm
  exact hne (Subtype.ext (Subgroup.mem_bot.mp xm).symm)

/-- The prime-order kernel can be chosen inside any specified nontrivial
normal subgroup (in particular inside a nontrivial Frattini subgroup). -/
theorem inside_normal {a : ℕ} (hg : Nat.card G = p^(a+1))
    (M : Subgroup G) [M.Normal] (hm : M ≠ ⊥) :
    ∃ K : Subgroup G, ∃ _ : K.Normal, K ≤ M ∧ K ≤ Subgroup.center G ∧
      Nat.card K=p ∧ Nat.card (G ⧸ K)=p^a := by
  let W := M ⊓ Subgroup.center G
  have pg : IsPGroup p G := IsPGroup.of_card hg
  obtain ⟨v, hv, cv⟩ := (pg.to_subgroup W).nontrivial_iff_card.mp
    (W.nontrivial_iff_ne_bot.mpr (inf_center_ne_bot pg M hm))
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' (G:=W) p (cv ▸ dvd_pow_self _ hv.ne')
  let K := Subgroup.zpowers z.val
  have hW : K ≤ W := Subgroup.zpowers_le.mpr z.property
  have central : K ≤ Subgroup.center G := le_trans hW inf_le_right
  let kn : K.Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_center_iff.mp (central hn) g, mul_assoc, mul_inv_cancel, mul_one]
    exact hn⟩
  have ck : Nat.card K = p := (Nat.card_zpowers z.val).trans
    ((orderOf_injective W.subtype W.subtype_injective z).trans hz)
  refine ⟨K,kn, le_trans hW inf_le_left, central, ck, ?_⟩
  have eq := K.card_eq_card_quotient_mul_card_subgroup
  rw [ck, hg, pow_succ] at eq
  exact Nat.eq_of_mul_eq_mul_right (Fact.out : p.Prime).pos eq.symm

theorem prime_kernel {a : ℕ} (hg : Nat.card G = p^(a+1)) :
    ∃ K : Subgroup G, ∃ _ : K.Normal, K ≤ Subgroup.center G ∧ Nat.card K=p ∧
      Nat.card (G ⧸ K)=p^a := by
  have hnt : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [hg]; exact Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt)
  obtain ⟨K, kn, _, hc, ck, cq⟩ := inside_normal hg (⊤ : Subgroup G) top_ne_bot
  exact ⟨K, kn, hc, ck, cq⟩

omit [Finite G] in
/-- In a lift generated by the chosen generator lifts, some defining
relation of the quotient evaluates to a generator of the prime kernel.
F may in particular be the free group on the chosen generators. -/
theorem generating_defect {F : Type*} [Group F] (f : F →* G) (surj : Function.Surjective f)
    (K : Subgroup G) [K.Normal] (ck : Nat.card K = p) (relations : Set F)
    (presentation : Subgroup.normalClosure relations = ((QuotientGroup.mk' K).comp f).ker) :
    ∃ w ∈ relations, ∃ hw : f w ∈ K, Subgroup.zpowers (⟨f w, hw⟩ : K) = ⊤ := by
  have mem (w : F) (hw : w ∈ relations) : f w ∈ K := by
    have h := Subgroup.subset_normalClosure hw
    rw [presentation] at h
    exact (QuotientGroup.eq_one_iff (N:=K) (f w)).mp h
  have nonzero : ∃ w ∈ relations, f w ≠ 1 := by
    by_contra! every
    have le : Subgroup.normalClosure relations ≤ f.ker :=
      Subgroup.normalClosure_le_normal (fun w hw => every w hw)
    have bot : K = ⊥ := by
      apply (Subgroup.eq_bot_iff_forall K).mpr
      intro x hx
      obtain ⟨w,rfl⟩ := surj x
      apply le
      rw [presentation]
      exact (QuotientGroup.eq_one_iff (N:=K) (f w)).mpr hx
    have hp : p=1 := by simpa only [bot, Subgroup.card_bot] using ck.symm
    exact (Fact.out : p.Prime).ne_one hp
  obtain ⟨w, hw, hn⟩ := nonzero
  exact ⟨w, hw, mem w hw, zpowers_eq_top_of_prime_card ck (fun he => hn (congrArg Subtype.val he))⟩

end Erdos1160Certificate.CentralKernel

-- Source module CentralRelatorLift
namespace Erdos1160Certificate.CentralKernel
open scoped commutatorElement

variable {F G : Type*} [Group F] [Group G] {p : ℕ}

/-- If a central generator in the proposed presentation has the prescribed
prime order downstairs, it introduces no excess kernel. -/
theorem reduced_kernel (f : F →* G) (K : Subgroup G) [K.Normal]
    (old : Set F) (pres : Subgroup.normalClosure old = ((QuotientGroup.mk' K).comp f).ker)
    (N : Subgroup F) [N.Normal] (nf : N ≤ f.ker)
    (w : F) (ord : orderOf (f w) = p)
    (hc : QuotientGroup.mk' N w ∈ Subgroup.center (F ⧸ N))
    (hp : (QuotientGroup.mk' N w)^p = 1)
    (hr : ∀ v ∈ old, QuotientGroup.mk' N v ∈ Subgroup.zpowers (QuotientGroup.mk' N w)) :
    N = f.ker := by
  let q := QuotientGroup.mk' N
  let S := Subgroup.zpowers (q w)
  have central : S ≤ Subgroup.center _ := Subgroup.zpowers_le.mpr hc
  let sn : S.Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_center_iff.mp (central hn) g, mul_assoc, mul_inv_cancel, mul_one]
    exact hn⟩
  have old_le : Subgroup.normalClosure old ≤ S.comap q :=
    Subgroup.normalClosure_le_normal (fun x h => hr x h)
  apply le_antisymm nf
  intro x hx
  have hf : f x = 1 := hx
  have hol : x ∈ Subgroup.normalClosure old := by
    rw [pres]
    change QuotientGroup.mk (f x) = 1
    simp [hf]
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (old_le hol)
  let g := QuotientGroup.lift N f nf
  have defl (a : F) : g (q a) = f a := rfl
  have hd : (p : ℤ) ∣ i := by
    rw [← ord]
    apply orderOf_dvd_iff_zpow_eq_one.mpr
    simpa only [map_zpow, defl, hf] using congrArg g hi
  apply (QuotientGroup.eq_one_iff (N := N) x).mp
  change q x = 1
  rw [← hi]
  apply orderOf_dvd_iff_zpow_eq_one.mp
  exact (Int.natCast_dvd_natCast.mpr (orderOf_dvd_of_pow_eq_one hp)).trans hd

variable {d R : ℕ}

/-- Replace a list of R+1 relators by R adjusted relators, d centrality
relators and one order relator, without changing the generating alphabet. -/
def liftRelations (gen : Fin d → F) (rel : Fin (R+1) → F)
    (s : Fin (R+1)) (ex : Fin (R+1) → ℤ) (p : ℕ) :
    ((Fin R ⊕ Fin d) ⊕ Unit) → F
  | .inl (.inl j) => rel (s.succAbove j) / (rel s)^(ex (s.succAbove j))
  | .inl (.inr i) => ⁅rel s, gen i⁆
  | .inr _ => (rel s)^p

theorem lift_relations_present (f : F →* G) (K : Subgroup G) [K.Normal]
    (gen : Fin d → F) (hg : Subgroup.closure (Set.range gen) = ⊤)
    (rel : Fin (R+1) → F) (pres : Subgroup.normalClosure (Set.range rel) = ((QuotientGroup.mk' K).comp f).ker)
    (s : Fin (R+1)) (ex : Fin (R+1) → ℤ)
    (hc : f (rel s) ∈ Subgroup.center G) (ord : orderOf (f (rel s)) = p)
    (ev : ∀ i, f (rel i) = f (rel s)^(ex i)) :
    Subgroup.normalClosure (Set.range (liftRelations gen rel s ex p)) = f.ker := by
  let rr := liftRelations gen rel s ex p
  let N := Subgroup.normalClosure (Set.range rr)
  let q := QuotientGroup.mk' N
  have nf : N ≤ f.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨j,rfl⟩
    change f (rr j) = 1
    rcases j with (j | i) | u
    · change f (_/_) = 1
      rw [map_div, map_zpow, div_eq_one]; exact ev _
    · change f ⁅rel s,gen i⁆ = 1
      rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
      exact (Subgroup.mem_center_iff.mp hc (f (gen i))).symm
    · change f ((rel s)^p) = 1
      rw [map_pow, ← ord]; exact pow_orderOf_eq_one _
  have kills (i) : q (rr i) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_range_self i))
  have cent : q (rel s) ∈ Subgroup.center (F ⧸ N) := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective N y
    let C := Subgroup.centralizer ({q (rel s)} : Set (F ⧸ N))
    have hC : Subgroup.closure (Set.range gen) ≤ C.comap q := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨i, rfl⟩
      apply Subgroup.mem_centralizer_iff.mpr
      rintro _ (rfl : _ = _)
      have h := kills (.inl (.inr i))
      change q ⁅rel s, gen i⁆ = 1 at h
      rw [map_commutatorElement, commutatorElement_eq_one_iff_commute] at h
      exact h
    rw [hg] at hC
    exact (Subgroup.mem_centralizer_iff.mp (hC (Subgroup.mem_top a)) _ (Set.mem_singleton _)).symm
  apply reduced_kernel f K (Set.range rel) pres N nf (rel s) ord cent
  · simpa only [rr, liftRelations, map_pow] using kills (.inr ())
  · rintro _ ⟨i,rfl⟩
    by_cases h : i = s
    · subst i; exact Subgroup.mem_zpowers _
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq h
      have h := kills (.inl (.inl j))
      change q (rel _ / rel s ^ _) = 1 at h
      rw [map_div, map_zpow, div_eq_one] at h
      exact ⟨_, h.symm⟩

/-- A presentation of the quotient with R+1 relators on d generators
lifts to one with R+1+d relators on these same generators. All defect
exponents and the index of a nonzero defect are obtained internally. -/
theorem central_relator_count [Fact p.Prime] (f : F →* G) (surj : Function.Surjective f)
    (K : Subgroup G) [K.Normal] (central : K ≤ Subgroup.center G) (ck : Nat.card K = p)
    (gen : Fin d → F) (hg : Subgroup.closure (Set.range gen) = ⊤)
    (rel : Fin (R+1) → F)
    (pres : Subgroup.normalClosure (Set.range rel) = ((QuotientGroup.mk' K).comp f).ker) :
    ∃ newRel : Fin (R+1+d) → F, Subgroup.normalClosure (Set.range newRel) = f.ker := by
  classical
  obtain ⟨_, ⟨s,rfl⟩, hs, hz⟩ := generating_defect f surj K ck (Set.range rel) pres
  let z : K := ⟨f (rel s), hs⟩
  have ord : orderOf (f (rel s)) = p := calc
    _ = orderOf z := Subgroup.orderOf_coe z
    _ = Nat.card (Subgroup.zpowers z) := (Nat.card_zpowers z).symm
    _ = p := by rw [show Subgroup.zpowers z = ⊤ from hz, Subgroup.card_top, ck]
  have exp_exists (i : Fin (R+1)) : ∃ e : ℤ, f (rel i) = f (rel s)^e := by
    have rmem := Subgroup.subset_normalClosure (Set.mem_range_self (f:=rel) i)
    rw [pres] at rmem
    have mem : f (rel i) ∈ K := (QuotientGroup.eq_one_iff _).mp rmem
    have belong : (⟨f (rel i), mem⟩ : K) ∈ Subgroup.zpowers z := hz ▸ Subgroup.mem_top _
    obtain ⟨e,he⟩ := Subgroup.mem_zpowers_iff.mp belong
    exact ⟨e,(congrArg Subtype.val he).symm⟩
  choose ex hex using exp_exists
  let e : Fin (R+1+d) ≃ (Fin R ⊕ Fin d) ⊕ Unit := Fintype.equivOfCardEq (by simp; omega)
  refine ⟨liftRelations gen rel s ex p ∘ e, ?_⟩
  rw [Set.range_comp, e.range_eq_univ, Set.image_univ]
  exact lift_relations_present f K gen hg rel pres s ex (central hs) ord hex

end Erdos1160Certificate.CentralKernel

-- Source module PrimeFibers
namespace Erdos1160Certificate.Upper
open OfficialCount CentralDefect

/-- A fixed quotient type, with surjective maps allowing all identifications
of the quotient and the central prime kernel. -/
def centralFrattiniOver (Q : Type) [Group Q] (p : ℕ) : Set IsoClass :=
  classOf '' {X : FiniteGrp.{0} | ∃ π : X →* Q, Function.Surjective π ∧
    Nat.card π.ker=p ∧ π.ker ≤ Subgroup.center X ∧ π.ker ≤ frattini X}

theorem central_presented_fiber {Q : Type} [Group Q] {p d R : ℕ} (hp : p.Prime)
    (pres : HasPresentation Q d R) :
    (centralFrattiniOver Q p).ncard ≤ p^R := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨f,hf,rel,hrel⟩ := pres
  let C := Multiplicative (ZMod p)
  have hc : Nat.card C=p := by
    rw [Nat.card_eq_fintype_card]; exact (Fintype.card_multiplicative (ZMod p)).trans (ZMod.card _)
  let _ : Finite (Set.range rel) := (Set.finite_range rel).to_subtype
  have hsub : centralFrattiniOver Q p ⊆
      Set.range (fun A : Realization (FreeGroup (Fin d)) C (Set.range rel) => classOf A.grp) := by
    rintro _ ⟨X,⟨π,hπ,hpker,hcen,hfrat⟩,rfl⟩
    obtain ⟨x,hx,hcomm⟩ := RankLift.lift_free_surjection_of_epi π hπ hfrat f hf
    let F := FreeGroup.lift x
    let e : C ≃* π.ker := mulEquivOfPrimeCardEq hc hpker
    have hmem (w : Set.range rel) : F w.val ∈ π.ker := by
      change (π.comp F) w.val = 1
      rw [hcomm]
      change w.val ∈ f.ker
      rw [← hrel]
      exact Subgroup.subset_normalClosure w.property
    let A : Realization (FreeGroup (Fin d)) C (Set.range rel) :=
      { grp := X, eval := F, eval_surj := hx, incl := π.ker.subtype.comp e.toMonoidHom,
        incl_inj := Subtype.val_injective.comp e.injective,
        central := fun c => hcen (e c).property,
        ker_le := by
          rw [hrel,←hcomm]
          intro y hy
          change π (F y)=1
          rw [show F y=1 from hy,map_one]
        defects := fun w => e.symm ⟨_,hmem w⟩
        defect_spec := fun w => congrArg Subtype.val (e.apply_symm_apply ⟨_,hmem w⟩) }
    exact ⟨A,rfl⟩
  apply (central_subset_count (FreeGroup (Fin d)) C (Set.range rel) _ hsub).trans
  rw [hc]
  exact Nat.pow_le_pow_right hp.pos (by simpa using (Finite.card_range_le rel))

end Erdos1160Certificate.Upper

-- Source module CyclicCoordinates
namespace Erdos1160Certificate.CyclicCoordinates

variable {G : Type*} [Group G] {l : ℕ} [NeZero l]
variable (π : G →* Multiplicative (ZMod l)) (x : G)
variable (hx : π x = Multiplicative.ofAdd (1 : ZMod l))

omit [NeZero l] in
include hx in
theorem lift_power_image (i : ℕ) : π (x^i) = Multiplicative.ofAdd (i : ZMod l) := by
  rw [map_pow, hx, ← ofAdd_nsmul, nsmul_one]

def residue (g : G) : Fin l := ⟨(π g).toAdd.val, (π g).toAdd.val_lt⟩

include hx in
theorem image_residue (g : G) : π (x^(residue π g).val) = π g := by
  rw [lift_power_image π x hx]
  exact congrArg Multiplicative.ofAdd (ZMod.natCast_zmod_val (π g).toAdd)

include hx in
theorem residue_normal (h : π.ker) (i : Fin l) :
    residue π ((h : G) * x^i.val) = i := by
  apply Fin.ext
  change (π ((h : G) * x^i.val)).toAdd.val = i.val
  rw [map_mul, show π (h : G) = 1 from h.property, one_mul, lift_power_image π x hx]
  exact ZMod.val_natCast_of_lt i.isLt

def kernelPart (g : G) : π.ker :=
  ⟨g * (x^(residue π g).val)⁻¹, by
    change π (g * (x^(residue π g).val)⁻¹) = 1
    rw [map_mul, map_inv, image_residue π x hx, mul_inv_cancel]⟩

def coordinates : π.ker × Fin l ≃ G where
  toFun a := (a.1 : G) * x^a.2.val
  invFun g := (kernelPart π x hx g, residue π g)
  left_inv := by
    rintro ⟨h,i⟩
    apply Prod.ext
    · apply Subtype.ext
      change (h.val * x^i.val) * (x^(residue π (h.val * x^i.val)).val)⁻¹ = h.val
      rw [residue_normal π x hx]
      simp
    · exact residue_normal π x hx h i
  right_inv := by
    intro g
    change (g * (x^(residue π g).val)⁻¹) * x^(residue π g).val = g
    simp

@[simp] theorem coordinates_apply (h : π.ker) (i : Fin l) :
    coordinates π x hx (h,i) = (h : G) * x^i.val := rfl

/-- Surjectivity supplies the lifted generator required to construct the coordinates. -/
theorem exists_coordinates (hπ : Function.Surjective π) :
    ∃ x : G, ∃ e : π.ker × Fin l ≃ G, π x = Multiplicative.ofAdd (1 : ZMod l) ∧
        ∀ h i, e (h,i) = (h : G) * x^i.val := by
  obtain ⟨x,hx⟩ := hπ (Multiplicative.ofAdd 1)
  exact ⟨x, coordinates π x hx, hx, coordinates_apply π x hx⟩

end Erdos1160Certificate.CyclicCoordinates

-- Source module CyclicLift
namespace Erdos1160Certificate.CyclicLift

variable {H G : Type*} [Group H] [Group G]
variable (e : H →* G) (x : G) (act : H ≃* H)
variable (commute : ∀ h, x * e h = e (act h) * x)

include commute

theorem commute_pow (i : ℕ) (k : H) :
    x^i * e k = e (act^[i] k) * x^i := by
  induction i generalizing k with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, mul_assoc, commute, ← mul_assoc, ih, mul_assoc, Function.iterate_succ_apply]

/-- The carry when adding two quotient indices is determined by the power of the lift.
This formula needs neither a split extension nor commutativity of H. -/
theorem normal_product (l : ℕ) (z : H) (power : x^l = e z)
    (h k : H) (i j : ℕ) :
    (e h * x^i) * (e k * x^j) =
      e (h * act^[i] k * z^((i+j)/l)) * x^((i+j)%l) := by
  have carry : x^(i+j) = (e z)^((i+j)/l) * x^((i+j)%l) := by
    rw [← power, ← pow_mul, ←pow_add]
    exact congrArg (fun k : ℕ => x^k) (by simpa [Nat.add_comm] using (Nat.mod_add_div (i+j) l).symm : i+j=l*((i+j)/l)+(i+j)%l)
  calc
    _ = e h * (x^i * e k) * x^j := by simp only [mul_assoc]
    _ = e (h * act^[i] k) * x^(i+j) := by
      rw [commute_pow e x act commute, e.map_mul, pow_add]
      simp only [mul_assoc]
    _ = _ := by simp only [carry,e.map_mul,e.map_pow,mul_assoc]

/-- Once the coset normal forms are bijective, equal action and carry data
determine the group up to multiplicative equivalence. -/
def same_data_equiv {G' : Type*} [Group G'] {l : ℕ} (hl : 0<l)
    (z : H) (power : x^l=e z) (enc : H × Fin l ≃ G)
    (hen : ∀ h i, enc (h,i) = e h*x^i.val)
    (e' : H →* G') (y : G') (comm' : ∀ h, y*e' h=e' (act h)*y) (power' : y^l=e' z)
    (enc' : H × Fin l ≃ G') (hen' : ∀ h i, enc' (h,i) = e' h*y^i.val) : G ≃* G' where
  toEquiv := enc.symm.trans enc'
  map_mul' := by
    intro g₁ g₂
    obtain ⟨⟨h,i⟩,rfl⟩ := enc.surjective g₁
    obtain ⟨⟨k,j⟩,rfl⟩ := enc.surjective g₂
    let c := h * act^[i.val] k * z^((i.val+j.val)/l)
    let s : Fin l := ⟨(i.val+j.val)%l,Nat.mod_lt _ hl⟩
    have prod1 : enc (h,i)*enc (k,j)=enc (c,s) := by
      simpa only [hen,c,s] using normal_product e x act commute l z power h k i.val j.val
    have prod2 : enc' (h,i)*enc' (k,j)=enc' (c,s) := by
      simpa only [hen',c,s] using normal_product e' y act comm' l z power' h k i.val j.val
    change enc' (enc.symm (enc (h,i)*enc (k,j))) = enc' (enc.symm (enc (h,i))) * enc' (enc.symm (enc (k,j)))
    simpa only [prod1,Equiv.symm_apply_apply] using prod2.symm

end Erdos1160Certificate.CyclicLift

-- Source module LiftTwist
namespace Erdos1160Certificate.CyclicLift

variable {H G G' : Type*} [Group H] [Group G] [Group G']

/-- The fixed part of the center under a prescribed lift action. -/
def fixedCenter (act : H ≃* H) : Subgroup H where
  carrier := {c | c ∈ Subgroup.center H ∧ act c = c}
  one_mem' := ⟨(Subgroup.center H).one_mem, act.map_one⟩
  mul_mem' := fun ha hb => ⟨(Subgroup.center H).mul_mem ha.1 hb.1,
    by rw [act.map_mul, ha.2, hb.2]⟩
  inv_mem' := fun ha => ⟨(Subgroup.center H).inv_mem ha.1,
    by rw [act.map_inv, ha.2]⟩

/-- The power in the kernel is fixed by the lift action and induces its
iterated conjugation, independently of which ambient group realizes it. -/
theorem power_properties (e : H →* G) (inj : Function.Injective e)
    (x : G) (act : H ≃* H) (action : ∀ h, x * e h = e (act h) * x)
    (l : ℕ) (z : H) (power : x^l = e z) :
    act z = z ∧ ∀ h, z * h = act^[l] h * z := by
  constructor
  · apply inj
    apply mul_right_cancel (b := x)
    calc
      e (act z) * x = x * e z := (action z).symm
      _ = e z * x := by rw [← power]; exact (Commute.refl x).pow_right l
  · intro h
    apply inj
    simpa only [map_mul, ← power] using commute_pow e x act action l h

/-- Carry terms for the same action differ by a fixed central element, even
when measured in different extensions with a common identified kernel H. -/
theorem power_ratio_fixedCenter (e : H →* G) (ei : Function.Injective e)
    (e' : H →* G') (ei' : Function.Injective e')
    (x : G) (y : G') (act : H ≃* H)
    (ax : ∀ h, x * e h = e (act h) * x) (ay : ∀ h, y * e' h = e' (act h) * y)
    (l : ℕ) (z z' : H) (px : x^l = e z) (py : y^l = e' z') :
    z⁻¹ * z' ∈ fixedCenter act := by
  obtain ⟨hz, inner⟩ := power_properties e ei x act ax l z px
  obtain ⟨hz', inner'⟩ := power_properties e' ei' y act ay l z' py
  refine ⟨Subgroup.mem_center_iff.mpr ?_, by rw [map_mul, map_inv, hz, hz']⟩
  intro h
  have hmove : z * h * z⁻¹ = act^[l] h := by rw [inner]; simp
  calc
    h * (z⁻¹ * z') = z⁻¹ * (z * h * z⁻¹) * z' := by simp [mul_assoc]
    _ = z⁻¹ * (act^[l] h * z') := by rw [hmove, mul_assoc]
    _ = (z⁻¹ * z') * h := by rw [← inner']; simp only [mul_assoc]

/-- Twisting a lift by a fixed central kernel element preserves its action
and multiplies its carry by the l-th power of that element. -/
theorem twist_preserves_action_power (e : H →* G) (x : G) (act : H ≃* H)
    (ax : ∀ h, x * e h = e (act h) * x)
    (l : ℕ) (z : H) (px : x^l = e z) (c : H) (hc : c ∈ fixedCenter act) :
    (∀ h, (e c * x) * e h = e (act h) * (e c * x)) ∧
    (e c * x)^l = e (c^l * z) := by
  have central : ∀ h, h*c=c*h := Subgroup.mem_center_iff.mp hc.1
  have fixed : act c = c := hc.2
  have commute : Commute (e c) x := by
    change e c * x = x * e c
    simpa only [fixed] using (ax c).symm
  constructor
  · intro h
    calc
      (e c * x) * e h = e c * (e (act h) * x) := by rw [mul_assoc, ax]
      _ = e (c * act h) * x := by rw [map_mul, mul_assoc]
      _ = e (act h) * (e c * x) := by rw [← central, map_mul, mul_assoc]
  · rw [commute.mul_pow, px, map_mul, map_pow]

end Erdos1160Certificate.CyclicLift

-- Source module PowerChoices
namespace Erdos1160Certificate.Upper

/-- For a finite abelian group C, possible power corrections modulo pth powers
are bounded by the p-part of any nonzero multiple of |C|. -/
theorem power_classes_le {C : Type*} [CommGroup C] [Finite C]
    (p n : ℕ) (hp : p.Prime) (hn : n ≠ 0) (hCn : Nat.card C ∣ n) :
    Nat.card (C ⧸ (powMonoidHom (α := C) p).range) ≤ p^(n.factorization p) := by
  let N := (powMonoidHom (α := C) p).range
  have hall : IsPGroup p (C ⧸ N) := by
    apply isPGroup_iff_pow_pow_eq_one.mpr
    intro z
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective z
    refine ⟨1, ?_⟩
    rw [pow_one]
    change ((QuotientGroup.mk' N) x)^p = 1
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨x,rfl⟩
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,ha⟩ := hall.exists_card_eq
  have hd : p^a ∣ n := ha ▸ N.card_quotient_dvd_card.trans hCn
  change Nat.card (C ⧸ N) ≤ _
  rw [ha]
  exact Nat.pow_le_pow_right hp.pos ((hp.pow_dvd_iff_le_factorization hn).mp hd)

end Erdos1160Certificate.Upper

-- Source module CarryClassification
namespace Erdos1160Certificate.Upper
open CyclicLift CyclicCoordinates
variable {H : Type} [Group H] {l : ℕ} [NeZero l]

/-- A cyclic extension, with its kernel identified with H and its lift
normalized to act by the specified automorphism. -/
structure Marked (H : Type) [Group H] (l : ℕ) (α : H ≃* H) where
  grp : FiniteGrp.{0}
  proj : grp →* Multiplicative (ZMod l)
  ident : H ≃* proj.ker
  lift : grp
  generator : proj lift = Multiplicative.ofAdd 1
  action : ∀ h, lift * (ident h : grp) = (ident (α h) : grp) * lift
  carry : H
  power : lift^l = (ident carry : grp)

namespace Marked
variable {α : H ≃* H} (A B : Marked H l α)

def incl : H →* A.grp := A.proj.ker.subtype.comp A.ident.toMonoidHom

omit [NeZero l] in
theorem incl_injective : Function.Injective A.incl := Subtype.val_injective.comp A.ident.injective

def coords : H × Fin l ≃ A.grp :=
  (A.ident.toEquiv.prodCongr (Equiv.refl _)).trans (coordinates A.proj A.lift A.generator)

theorem coords_apply (h : H) (i : Fin l) : A.coords (h,i) = A.incl h * A.lift^i.val := rfl

def equivOfCarry (h : A.carry=B.carry) : A.grp ≃* B.grp :=
  same_data_equiv A.incl A.lift α A.action (NeZero.pos l) A.carry A.power A.coords A.coords_apply
    B.incl B.lift B.action (h.symm ▸ B.power) B.coords B.coords_apply

def twist (c : fixedCenter α) : Marked H l α where
  grp := A.grp
  proj := A.proj
  ident := A.ident
  lift := A.incl c * A.lift
  generator := by rw [map_mul]; change A.proj (A.ident c).val * _ = _; rw [(A.ident c).property,one_mul,A.generator]
  action := (twist_preserves_action_power A.incl A.lift α A.action l A.carry A.power c c.property).1
  carry := (c.val)^l * A.carry
  power := (twist_preserves_action_power A.incl A.lift α A.action l A.carry A.power c c.property).2

def ratio (R : Marked H l α) : fixedCenter α :=
  ⟨R.carry⁻¹*A.carry,power_ratio_fixedCenter R.incl R.incl_injective A.incl A.incl_injective
    R.lift A.lift α R.action A.action l R.carry A.carry R.power A.power⟩

instance fixedCenterComm (α : H ≃* H) : CommGroup (fixedCenter α) where
  __ := (inferInstance : Group (fixedCenter α))
  mul_comm x y := Subtype.ext (Subgroup.mem_center_iff.mp y.property.1 x.val)

abbrev CarryQuot (l : ℕ) (α : H ≃* H) := fixedCenter α ⧸ (powMonoidHom (α := fixedCenter α) l).range

def tag (R : Marked H l α) : CarryQuot l α := QuotientGroup.mk (A.ratio R)

theorem equiv_of_tag (R : Marked H l α) (h : A.tag R = B.tag R) : Nonempty (A.grp ≃* B.grp) := by
  have hmem : (A.ratio R)⁻¹ * (B.ratio R) ∈ (powMonoidHom (α := fixedCenter α) l).range :=
    by simpa only [div_eq_mul_inv,mul_comm] using QuotientGroup.eq_iff_div_mem.mp h.symm
  obtain ⟨c,hc⟩ := hmem
  have hv := congrArg Subtype.val hc
  change (c.val)^l = (R.carry⁻¹*A.carry)⁻¹*(R.carry⁻¹*B.carry) at hv
  have hz : (A.twist c).carry = B.carry := by
    change c.val^l * A.carry = _
    rw [(Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ c.property.1 l) A.carry).symm,hv]
    group
  exact ⟨(A.twist c).equivOfCarry B hz⟩

/-- Bound the number of actual isomorphism classes admitting the fixed
action, allowing the ambient groups and chosen lifts to vary. -/
theorem fixed_action_count [Finite H] (hp : l.Prime) :
    (Set.range (fun A : Marked H l α => OfficialCount.classOf A.grp)).ncard ≤
      l ^ (Nat.card H).factorization l := by
  classical
  by_cases ne : Nonempty (Marked H l α)
  · let R := ne.some
    let dec : CarryQuot l α → OfficialCount.IsoClass := fun t =>
      if hw : ∃ A : Marked H l α, A.tag R=t then OfficialCount.classOf hw.choose.grp
      else OfficialCount.classOf R.grp
    have sub : Set.range (fun A : Marked H l α => OfficialCount.classOf A.grp) ⊆
        dec '' Set.univ := by
      rintro _ ⟨A,rfl⟩
      refine ⟨A.tag R,Set.mem_univ _,?_⟩
      have h : ∃ T : Marked H l α, T.tag R=A.tag R := ⟨A,rfl⟩
      simp only [dec,dif_pos h]
      apply Quotient.sound
      exact OfficialCount.finiteGrp_iso_of_mulEquiv
        ((h.choose).equiv_of_tag A R h.choose_spec).some
    have hu : (dec '' Set.univ).ncard ≤ (Set.univ : Set (CarryQuot l α)).ncard :=
      Set.ncard_image_le
    have bound := power_classes_le (C:=fixedCenter α) l (Nat.card H) hp
      Nat.card_pos.ne' (fixedCenter α).card_subgroup_dvd_card
    exact (Set.ncard_le_ncard sub ((Set.finite_univ).image dec)).trans
      (hu.trans (by simpa only [Set.ncard_univ] using bound))
  · have emp : Set.range (fun A : Marked H l α => OfficialCount.classOf A.grp) = ∅ := by
      ext x
      exact ⟨fun ⟨A,_⟩ => (ne ⟨A⟩).elim,fun h => h.elim⟩
    simp [emp]

end Marked
end Erdos1160Certificate.Upper

-- Source module LiftAction
namespace Erdos1160Certificate.LiftAction

variable {G : Type*} [Group G]

def inner (K : Type*) [Group K] : Subgroup (MulAut K) := (MulAut.conj : K →* MulAut K).range

instance inner_normal (K : Type*) [Group K] : (inner K).Normal where
  conj_mem a ha b := by
    obtain ⟨k, rfl⟩ := ha
    refine ⟨b k, ?_⟩
    ext y
    change (b k) * y * (b k)⁻¹ = b (k * (b.symm y) * k⁻¹)
    simp

variable (H : Subgroup G) [H.Normal]

def action (x : G) : MulAut H := MulAut.conjNormal x

theorem commute (x : G) (h : H) : x * h.val = ((action H x h : H) : G) * x := by
  simp [action, MulAut.conjNormal_apply, mul_assoc]

theorem action_pow_inner (x : G) (l : ℕ) (hx : x^l ∈ H) :
    action H x ^ l = MulAut.conj (⟨x^l,hx⟩ : H) := by
  change MulAut.conjNormal x ^ l = _
  rw [← map_pow]
  exact MulAut.conjNormal_val (H := H) (h := ⟨x^l,hx⟩)

theorem lift_power_fixed (x : G) (l : ℕ) (hx : x^l ∈ H) :
    action H x (⟨x^l,hx⟩ : H) = ⟨x^l,hx⟩ := by
  apply Subtype.ext
  change x*x^l*x⁻¹=x^l
  rw [← pow_succ', pow_succ, mul_inv_cancel_right]

theorem mem_of_coset_pow (x : G) (l : ℕ) (hl : (x : G ⧸ H)^l=1) : x^l ∈ H :=
  (QuotientGroup.eq_one_iff _).mp ((QuotientGroup.mk_pow H x l).trans hl)

/-- The conjugation map restricted to the kernel factors through the quotient
after projecting to the outer automorphisms. -/
def outerAction : G ⧸ H →* (MulAut H ⧸ inner H) :=
  QuotientGroup.lift H ((QuotientGroup.mk' (inner H)).comp MulAut.conjNormal) (by
    intro x hx
    change ((action H x : MulAut H) : MulAut H ⧸ inner H) = 1
    apply (QuotientGroup.eq_one_iff _).mpr
    exact ⟨⟨x,hx⟩, MulAut.conjNormal_val.symm⟩)

@[simp] theorem outerAction_mk (x : G) :
    outerAction H (x : G ⧸ H) = (action H x : MulAut H ⧸ inner H) := rfl

theorem outer_order_dvd (x : G) (l : ℕ) (hl : (x : G ⧸ H)^l = 1) :
    orderOf ((action H x : MulAut H) : MulAut H ⧸ inner H) ∣ l := by
  apply orderOf_dvd_of_pow_eq_one
  rw [← outerAction_mk, ← map_pow, hl, map_one]

/-- Choosing an actual automorphism representative of the same outer action
can always be realized by changing the lift inside its original coset. -/
theorem adjust_lift (x : G) (alpha : MulAut H)
    (ho : (alpha : MulAut H ⧸ inner H) = (action H x : MulAut H ⧸ inner H)) :
    ∃ y : G, (y : G ⧸ H) = (x : G ⧸ H) ∧ action H y = alpha := by
  obtain ⟨h, hinner⟩ := (QuotientGroup.eq_iff_div_mem.mp ho : alpha / action H x ∈ inner H)
  refine ⟨(h:G)*x, ?_, ?_⟩
  · rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr h.property, one_mul]
  · change MulAut.conjNormal ((h:G)*x) = alpha
    rw [map_mul, MulAut.conjNormal_val, hinner]
    exact div_mul_cancel _ _

end Erdos1160Certificate.LiftAction

-- Source module MarkedNormalize
namespace Erdos1160Certificate.Upper.Marked
open Erdos1160Certificate.CyclicCoordinates
open Erdos1160Certificate.LiftAction

variable {H : Type} [Group H] {l : ℕ} [NeZero l] {α β : MulAut H}

/-- Change the kernel identification from h ↦ e(h) to h ↦ e(t⁻¹h).
The lift is unchanged and the marked action is conjugated by t. -/
def reidentify (A : Marked H l α) (t : MulAut H) : Marked H l (t * α * t⁻¹) where
  grp := A.grp
  proj := A.proj
  ident := t.symm.trans A.ident
  lift := A.lift
  generator := A.generator
  action h := by
    change A.lift * (A.ident (t.symm h) : A.grp) =
      (A.ident (t.symm (t (α (t.symm h)))) : A.grp) * A.lift
    simpa only [MulEquiv.symm_apply_apply] using A.action (t.symm h)
  carry := t A.carry
  power := by
    change A.lift^l = (A.ident (t.symm (t A.carry)) : A.grp)
    simpa only [MulEquiv.symm_apply_apply] using A.power

omit [NeZero l] in
theorem shifted_generator (A : Marked H l α) (h : H) :
    A.proj (A.incl h * A.lift) = Multiplicative.ofAdd 1 := by
  rw [map_mul]
  change A.proj (A.ident h).val * _ = _
  rw [(A.ident h).property, one_mul, A.generator]

def shiftedPower (A : Marked H l α) (h : H) : A.proj.ker :=
  ⟨(A.incl h * A.lift)^l, by
    change A.proj ((A.incl h * A.lift)^l) = 1
    rw [lift_power_image _ _ (shifted_generator A h)]
    simp⟩

/-- Left-translate the lift by an arbitrary kernel element; the projection
still gives the quotient generator, so its l-th power lies in the kernel. -/
def shift (A : Marked H l α) (h : H) : Marked H l (MulAut.conj h * α) where
  grp := A.grp
  proj := A.proj
  ident := A.ident
  lift := A.incl h * A.lift
  generator := shifted_generator A h
  action k := by
    change (A.incl h * A.lift) * A.incl k = A.incl (h * α k * h⁻¹) * (A.incl h * A.lift)
    have ha : A.lift * A.incl k = A.incl (α k) * A.lift := A.action k
    rw [mul_assoc, ha]
    simp [map_mul, mul_assoc]
  carry := A.ident.symm (shiftedPower A h)
  power := by
    rw [MulEquiv.apply_symm_apply]
    rfl

omit [NeZero l] in
/-- Conjugate quotient classes can be brought to the same action by first
changing the identification of H and then changing the lift. -/
theorem normalize_outer (A : Marked H l α)
    (hc : IsConj (α : MulAut H ⧸ inner H) (β : MulAut H ⧸ inner H)) :
    ∃ B : Marked H l β, B.grp = A.grp := by
  obtain ⟨u, hu⟩ := isConj_iff.mp hc
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective u
  let γ := t * α * t⁻¹
  have hγ : (γ : MulAut H ⧸ inner H) = β := by
    change QuotientGroup.mk (t*α*t⁻¹) = QuotientGroup.mk β
    simpa only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] using hu
  have eqin : β / γ ∈ inner H := QuotientGroup.eq_iff_div_mem.mp hγ.symm
  obtain ⟨h, eqh⟩ := eqin
  have eq : MulAut.conj h * γ = β := by rw [eqh, div_mul_cancel]
  subst β
  exact ⟨(A.reidentify t).shift h, rfl⟩

end Erdos1160Certificate.Upper.Marked

-- Source module MarkedFromQuotient
namespace Erdos1160Certificate.Upper

variable {H : Type} [Group H] {p : ℕ} [NeZero p] (G : FiniteGrp.{0})
    (π : G →* Multiplicative (ZMod p)) (ident : H ≃* π.ker)
    (x : G) (hx : π x = Multiplicative.ofAdd 1)

/-- Conjugation by the lift, expressed in the coordinates of the chosen kernel group. -/
def liftedAut : MulAut H := MulAut.congr ident.symm (LiftAction.action π.ker x)

omit [NeZero p] in
include hx in
theorem liftPowerInKernel : x ^ p ∈ π.ker := by
  change π (x ^ p) = 1
  rw [CyclicCoordinates.lift_power_image π x hx, ZMod.natCast_self]
  rfl

def markLift : Marked H p (liftedAut G π ident x) where
  grp := G
  proj := π
  ident := ident
  lift := x
  generator := hx
  action := by
    intro h
    have hc := LiftAction.commute π.ker x (ident h)
    simpa [liftedAut, MulAut.congr] using hc
  carry := ident.symm ⟨x^p, liftPowerInKernel G π x hx⟩
  power := by rw [MulEquiv.apply_symm_apply]

omit [NeZero p] in
include hx in
theorem lifted_outer_pow :
    ((liftedAut G π ident x : MulAut H) : MulAut H ⧸ LiftAction.inner H)^p = 1 := by
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  let z : π.ker := ⟨x^p,liftPowerInKernel G π x hx⟩
  refine ⟨ident.symm z, ?_⟩
  unfold liftedAut
  rw [← map_pow, LiftAction.action_pow_inner π.ker x p z.property]
  ext h
  simp [MulAut.congr, MulAut.conj_apply, z]

omit [NeZero p] in
include ident in
theorem exists_marked (surj : Function.Surjective π) :
    ∃ α : MulAut H, ∃ A : Marked H p α, A.grp = G ∧
      ((α : MulAut H ⧸ LiftAction.inner H)^p = 1) := by
  obtain ⟨y,hy⟩ := surj (Multiplicative.ofAdd 1)
  exact ⟨liftedAut G π ident y, markLift G π ident y hy, rfl,
    lifted_outer_pow G π ident y hy⟩

end Erdos1160Certificate.Upper

-- Source module OuterChoices
namespace Erdos1160Certificate.OuterChoices

open scoped Pointwise
open Subgroup

variable {K : Type*} [Group K] [Finite K] {p : ℕ} [Fact p.Prime]

/-- Every class of p-torsion elements meets a single, arbitrarily chosen Sylow subgroup. -/
theorem class_has_rep (P : Sylow p K) {x : K} (hx : x ^ p = 1) :
    ∃ y ∈ (P : Set K), ConjClasses.mk y = ConjClasses.mk x := by
  have hpc : IsPGroup p (zpowers x) := IsPGroup.of_card_dvd_pow (n:=1) (by
    simpa only [Nat.card_zpowers, pow_one] using orderOf_dvd_of_pow_eq_one hx)
  obtain ⟨Q,hQ⟩ := hpc.exists_le_sylow
  obtain ⟨a,ha⟩ := MulAction.exists_smul_eq K Q P
  refine ⟨MulAut.conj a x, ?_, ConjClasses.mk_eq_mk_iff_isConj.mpr ?_⟩
  · rw [← ha, Sylow.coe_smul]
    exact ⟨x,hQ (mem_zpowers x),rfl⟩
  · exact (isConj_iff.mpr ⟨a,rfl⟩).symm

/-- The number of types of outer actions of order dividing p is bounded
by the p-part of the group order. Here K may in particular be Out(H). -/
theorem class_count (K : Type*) [Group K] [Finite K] (p : ℕ) [Fact p.Prime] :
    (ConjClasses.mk '' {x : K | x^p=1}).ncard ≤ p^(Nat.card K).factorization p := by
  classical
  let P : Sylow p K := default
  have hsub : ConjClasses.mk '' {x : K | x ^ p = 1} ⊆ ConjClasses.mk '' (P : Set K) := by
    rintro c ⟨x,hx,rfl⟩
    exact class_has_rep P hx
  calc
    _ ≤ (ConjClasses.mk '' (P : Set K)).ncard :=
      Set.ncard_le_ncard hsub ((Set.toFinite (P : Set K)).image _)
    _ ≤ (P : Set K).ncard := Set.ncard_image_le
    _ = Nat.card P := Nat.card_coe_set_eq _ |>.symm
    _ = _ := P.card_eq_multiplicity

end Erdos1160Certificate.OuterChoices

-- Source module ExtensionUpper
namespace Erdos1160Certificate.Upper
open OfficialCount LiftAction

/-- Isomorphism classes of finite groups with the specified kernel type and cyclic quotient. -/
def extensionsOf (H : Type) [Group H] (p : ℕ) : Set IsoClass :=
  classOf '' { X : FiniteGrp.{0} | ∃ π : X →* Multiplicative (ZMod p),
    Function.Surjective π ∧ Nonempty (H ≃* π.ker) }

/-- A prime cyclic extension costs at most the p-part of Out(H) times
the p-part of H. The count is over actual FiniteGrp isomorphism classes. -/
theorem cyclic_extension_upper (H : Type) [Group H] [Finite H] (p : ℕ) (hp : p.Prime) :
    (extensionsOf H p).ncard ≤
      p ^ (Nat.card (MulAut H ⧸ inner H)).factorization p *
      p ^ (Nat.card H).factorization p := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let Out := MulAut H ⧸ inner H
  let S : Sylow p Out := default
  let rep (s : S) : MulAut H := (QuotientGroup.mk_surjective (s.val : Out)).choose
  have rep_spec (s : S) : (rep s : Out)=s.val := (QuotientGroup.mk_surjective (s.val : Out)).choose_spec
  let bucket (s : S) := Set.range (fun A : Marked H p (rep s) => classOf A.grp)
  have cover : extensionsOf H p ⊆ ⋃ s : S, bucket s := by
    rintro _ ⟨X,⟨π,hπ,⟨e⟩⟩,rfl⟩
    obtain ⟨α,A,hA,ha⟩ := exists_marked X π e hπ
    obtain ⟨y,hy,he⟩ := OuterChoices.class_has_rep S ha
    let s : S := ⟨y,hy⟩
    have hcon : IsConj (α : Out) ((rep s : MulAut H) : Out) := by
      rw [rep_spec]
      exact ConjClasses.mk_eq_mk_iff_isConj.mp he.symm
    obtain ⟨B,hB⟩ := A.normalize_outer hcon
    exact Set.mem_iUnion.mpr ⟨s,B,congrArg classOf (hB.trans hA)⟩
  have fin (s : S) : (bucket s).Finite := by
    apply (finite_groups_of_order (Nat.card H*p)).subset
    rintro _ ⟨A,rfl⟩
    refine ⟨A.grp,?_,rfl⟩
    simpa [Nat.card_prod] using (Nat.card_congr A.coords).symm
  let _ := Fintype.ofFinite S
  calc
    _ ≤ (⋃ s : S, bucket s).ncard := Set.ncard_le_ncard cover (Set.finite_iUnion fin)
    _ ≤ ∑ s : S, (bucket s).ncard := Set.ncard_iUnion_le_of_fintype bucket
    _ ≤ ∑ _s : S, p^(Nat.card H).factorization p :=
      Finset.sum_le_sum fun s _ => Marked.fixed_action_count (H:=H) (α:=rep s) hp
    _ = _ := by simp [← Nat.card_eq_fintype_card, S.card_eq_multiplicity, Out]

end Erdos1160Certificate.Upper

-- Source module SolvableRepresentatives
namespace Erdos1160Certificate.Upper
open OfficialCount

/-- The exact set counted on the left of the odd-order comparison. -/
def solvableClasses (h : ℕ) : Set IsoClass :=
  classOf '' {G : FiniteGrp.{0} | Nat.card G = h ∧ Group.IsSolvable G}

theorem finite_solvableClasses (h : ℕ) : (solvableClasses h).Finite := by
  apply (finite_groups_of_order h).subset
  rintro q ⟨G,⟨hc,_⟩,rfl⟩
  exact ⟨G,hc,rfl⟩

instance instFiniteSolvableClasses (h : ℕ) : Finite (solvableClasses h) :=
  (finite_solvableClasses h).to_subtype

/-- One actual finite group for each solvable isomorphism class of order h. -/
noncomputable def solvableRep {h : ℕ} (q : solvableClasses h) : FiniteGrp.{0} :=
  q.property.choose

theorem solvableRep_spec {h : ℕ} (q : solvableClasses h) :
    (Nat.card (solvableRep q) = h ∧ Group.IsSolvable (solvableRep q)) ∧
      classOf (solvableRep q) = q.val := q.property.choose_spec

theorem class_eq_iff {J L : FiniteGrp.{0}} :
    classOf J = classOf L ↔ Nonempty (J ≃* L) := by
  constructor
  · intro h
    obtain ⟨e⟩ := (Quotient.exact h : Nonempty (J ≅ L))
    exact mulEquiv_of_finiteGrp_iso e
  · rintro ⟨e⟩
    exact Quotient.sound (finiteGrp_iso_of_mulEquiv e)

theorem replace_kernel {P : Type} [Group P] (X J : FiniteGrp.{0}) (π : X →* P) :
    classOf J = classOf (FiniteGrp.of π.ker) ↔ Nonempty (J ≃* π.ker) :=
  class_eq_iff (J:=J) (L:=FiniteGrp.of π.ker)

theorem extensionsOf_congr {J L : FiniteGrp.{0}} (h : classOf J = classOf L) (p : ℕ) :
    extensionsOf J p = extensionsOf L p := by
  obtain ⟨e⟩ := class_eq_iff.mp h
  ext q
  constructor
  · rintro ⟨X, ⟨π, hp, ⟨g⟩⟩, rfl⟩
    exact ⟨X,⟨π,hp,⟨e.symm.trans g⟩⟩,rfl⟩
  · rintro ⟨X, ⟨π, hp, ⟨g⟩⟩, rfl⟩
    exact ⟨X,⟨π,hp,⟨e.trans g⟩⟩,rfl⟩

theorem kernel_card_mul {p : ℕ} (X : FiniteGrp.{0})
    (π : X →* Multiplicative (ZMod p)) (hsurj : Function.Surjective π) :
    Nat.card π.ker * p = Nat.card X := by
  have e : π.range ≃ Multiplicative (ZMod p) := Equiv.ofBijective (fun z => z.val)
    ⟨Subtype.val_injective, fun y => ⟨⟨y, hsurj y⟩, rfl⟩⟩
  have he : Nat.card π.range = p :=
    (Nat.card_congr e).trans (Nat.card_zmod p)
  simpa only [Subgroup.index_ker, he] using π.ker.card_mul_index

/-- Sends a group with a prime cyclic quotient to the correct finite union
bucket, without fixing an enumeration or presentation of the kernel. -/
theorem mem_extension_union {p h : ℕ} (X : FiniteGrp.{0})
    (π : X →* Multiplicative (ZMod p)) (hsurj : Function.Surjective π)
    (hcard : Nat.card π.ker = h) (hsol : Group.IsSolvable π.ker) :
    classOf X ∈ ⋃ q : solvableClasses h, extensionsOf (solvableRep q) p := by
  let Y := FiniteGrp.of π.ker
  let q : solvableClasses h := ⟨classOf Y, Y, ⟨hcard,hsol⟩, rfl⟩
  apply Set.mem_iUnion.mpr
  refine ⟨q, X, ⟨π, hsurj, ?_⟩, rfl⟩
  exact (replace_kernel X (solvableRep q) π).mp (solvableRep_spec q).2

end Erdos1160Certificate.Upper

-- Source module RankCountStep
namespace Erdos1160Certificate.Upper
open OfficialCount

def rankClasses (p a d : ℕ) : Set IsoClass :=
  classOf '' {G : FiniteGrp.{0} |
    Nat.card G=p^a ∧ Nat.card (G ⧸ frattini G)=p^d}

theorem rankClasses_finite (p a d : ℕ) : (rankClasses p a d).Finite := by
  apply (finite_groups_of_order (p^a)).subset
  rintro _ ⟨X,⟨hc,_⟩,rfl⟩
  exact ⟨X,hc,rfl⟩

noncomputable def rankRep {p a d : ℕ} (c : rankClasses p a d) : FiniteGrp.{0} :=
  c.property.choose

theorem rankRep_spec {p a d : ℕ} (c : rankClasses p a d) :
    (Nat.card (rankRep c)=p^a ∧ Nat.card (rankRep c ⧸ frattini (rankRep c))=p^d) ∧
      classOf (rankRep c)=c.val := c.property.choose_spec

theorem centralFrattiniOver_finite (Q : FiniteGrp.{0}) (p : ℕ) :
    (centralFrattiniOver Q p).Finite := by
  apply (finite_groups_of_order (Nat.card Q*p)).subset
  rintro _ ⟨X,⟨π,hπ,hk,_,_⟩,rfl⟩
  have eq := π.ker.card_eq_card_quotient_mul_card_subgroup
  have hq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hπ).toEquiv
  exact ⟨X, (show Nat.card X = Nat.card Q * p from by rw [eq,hq,hk]), rfl⟩

theorem nontrivial_frattini_of_rank_lt {p a d : ℕ} (hp : p.Prime) (hd : d < a)
    (X : FiniteGrp.{0}) (hc : Nat.card X = p^a) (hq : Nat.card (X ⧸ frattini X) = p^d) :
    frattini X ≠ ⊥ := by
  intro h
  have e := (QuotientGroup.quotientMulEquivOfEq h).trans (QuotientGroup.quotientBot (G:=X))
  have eq := Nat.card_congr e.toEquiv
  rw [hc,hq] at eq
  exact hd.ne (Nat.pow_right_injective hp.two_le eq)

theorem rank_classes_cover {p a d : ℕ} (hp : p.Prime) (hd : d < a+1) :
    rankClasses p (a+1) d ⊆
      ⋃ q : rankClasses p a d, centralFrattiniOver (rankRep q) p := by
  let _ : Fact p.Prime := ⟨hp⟩
  rintro _ ⟨X,⟨hX,hF⟩,rfl⟩
  have hn := nontrivial_frattini_of_rank_lt hp hd X hX hF
  obtain ⟨K,hkn,hKF,hKC,ck,cq⟩ := CentralKernel.inside_normal hX (frattini X) hn
  let _ : K.Normal := hkn
  let Y := FiniteGrp.of (X ⧸ K)
  have hy : Nat.card (Y ⧸ frattini Y) = p^d :=
    (Nat.card_congr (RankLift.frattini_quotient_congr K hKF).toEquiv).trans hF
  let q : rankClasses p a d := ⟨classOf Y,Y,⟨cq,hy⟩,rfl⟩
  obtain ⟨e⟩ := class_eq_iff.mp ((rankRep_spec q).2 : classOf (rankRep q)=classOf Y)
  let π : X →* rankRep q := e.symm.toMonoidHom.comp (QuotientGroup.mk' K)
  have hker : π.ker = K := by
    ext x
    change e.symm ((QuotientGroup.mk' K) x) = 1 ↔ _
    exact (map_eq_one_iff e.symm e.symm.injective).trans (QuotientGroup.eq_one_iff x)
  apply Set.mem_iUnion.mpr
  exact ⟨q,X,⟨π,e.symm.surjective.comp (QuotientGroup.mk'_surjective K),
    hker ▸ ck,hker ▸ hKC,hker ▸ hKF⟩,rfl⟩

theorem rank_count_step {p a d R : ℕ} (hp : p.Prime) (hd : d < a+1)
    (pres : ∀ G : FiniteGrp.{0}, Nat.card G = p^a →
      Nat.card (G ⧸ frattini G)=p^d → HasPresentation G d R) :
    (rankClasses p (a+1) d).ncard ≤ (rankClasses p a d).ncard * p^R := by
  classical
  let _ : Finite (rankClasses p a d) := (rankClasses_finite p a d).to_subtype
  let _ := Fintype.ofFinite (rankClasses p a d)
  let fibers (q : rankClasses p a d) := centralFrattiniOver (rankRep q) p
  calc
    _ ≤ (⋃ q, fibers q).ncard := Set.ncard_le_ncard (rank_classes_cover hp hd)
      (Set.finite_iUnion (fun q => centralFrattiniOver_finite (rankRep q) p))
    _ ≤ ∑ q, (fibers q).ncard := Set.ncard_iUnion_le_of_fintype _
    _ ≤ ∑ _ : rankClasses p a d, p^R := Finset.sum_le_sum fun q _ =>
      central_presented_fiber hp (pres (rankRep q) (rankRep_spec q).1.1 (rankRep_spec q).1.2)
    _ = _ := by simp [← Nat.card_eq_fintype_card]

end Erdos1160Certificate.Upper

-- Source module RankPartition
namespace Erdos1160Certificate.Upper
open OfficialCount RankStrata

theorem rank_one_count {p : ℕ} [Fact p.Prime] (a : ℕ) :
    (rankClasses p a 1).ncard ≤ 1 := by
  apply (Set.ncard_le_one (rankClasses_finite _ _ _)).2
  rintro _ ⟨G,⟨cg,rg⟩,rfl⟩ _ ⟨H,⟨ch,rh⟩,rfl⟩
  let : IsCyclic G := rank_one_cyclic rg
  let : IsCyclic H := rank_one_cyclic rh
  exact Quotient.sound (finiteGrp_iso_of_mulEquiv (mulEquivOfCyclicCardEq (cg.trans ch.symm)))

theorem rank_full_count {p : ℕ} [Fact p.Prime] (a : ℕ) :
    (rankClasses p a a).ncard ≤ 1 := by
  apply (Set.ncard_le_one (rankClasses_finite _ _ _)).2
  rintro _ ⟨G,⟨cg,rg⟩,rfl⟩ _ ⟨H,⟨ch,rh⟩,rfl⟩
  obtain ⟨e⟩ := full_rank_model (G:=G) cg rg
  obtain ⟨f⟩ := full_rank_model (G:=H) ch rh
  exact Quotient.sound (finiteGrp_iso_of_mulEquiv (e.trans f.symm))

theorem all_classes_le_rank_sum {p a : ℕ} [Fact p.Prime] (ha : 0<a) :
    (classesOfOrder (p^a)).ncard ≤ ∑ d ∈ Finset.Icc 1 a, (rankClasses p a d).ncard := by
  classical
  let D := Finset.Icc 1 a
  let F (d : D) := rankClasses p a d.val
  have hs : classesOfOrder (p^a) ⊆ ⋃ d, F d := by
    rintro _ ⟨G,cg,rfl⟩
    obtain ⟨d,h1,h2,hq⟩ := exists_stratum (G:=G) cg ha
    exact Set.mem_iUnion.mpr ⟨⟨d,Finset.mem_Icc.mpr ⟨h1,h2⟩⟩,G,⟨cg,hq⟩,rfl⟩
  calc
    _ ≤ (⋃ d, F d).ncard := Set.ncard_le_ncard hs (Set.finite_iUnion fun _ => rankClasses_finite _ _ _)
    _ ≤ ∑ d : D, (F d).ncard := Set.ncard_iUnion_le_of_fintype F
    _ = _ := Finset.sum_coe_sort D (fun d => (rankClasses p a d).ncard)

end Erdos1160Certificate.Upper

-- Source module FrattiniAutomorphisms
namespace Erdos1160Certificate.FrattiniAutomorphisms

variable {P Q : Type*} [Group P] [Group Q] {d : ℕ}

/-- The image of a generating tuple modulo the Frattini subgroup still
controls every choice of lifts. -/
theorem lifts_generate [Finite P] (π : P →* Q) (hk : π.ker ≤ frattini P)
    (b : Fin d → Q) (gb : Subgroup.closure (Set.range b) = ⊤)
    (x : Fin d → P) (hx : ∀ i, π (x i) = b i) :
    Subgroup.closure (Set.range x) = ⊤ := by
  let K := Subgroup.closure (Set.range x)
  have im : π '' Set.range x = Set.range b := by
    ext y
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩; exact ⟨i,(hx i).symm⟩
    · rintro ⟨i,rfl⟩; exact ⟨x i,⟨i,rfl⟩,hx i⟩
  have hmap : K.map π = ⊤ := by rw [← gb, ← im, ← MonoidHom.map_closure]
  have hker : K ⊔ π.ker = ⊤ := by rw [← Subgroup.comap_map_eq, hmap, Subgroup.comap_top]
  apply frattini_nongenerating
  exact top_unique (calc ⊤ = K ⊔ π.ker := hker.symm
                         _ ≤ K ⊔ frattini P := sup_le_sup_left hk K)

/-- Group of automorphisms acting trivially after projection. -/
def kernelAut (π : P →* Q) : Subgroup (MulAut P) where
  carrier := {a | ∀ x, π (a x) = π x}
  one_mem' _ := rfl
  mul_mem' ha hb x := (ha _).trans (hb x)
  inv_mem' {a} ha x := by simpa only [MulAut.inv_apply, MulEquiv.apply_symm_apply] using (ha (a.symm x)).symm

def Lifts (π : P →* Q) (b : Fin d → Q) := (i : Fin d) → {x : P // π x = b i}

instance (π : P →* Q) (b : Fin d → Q) : MulAction (kernelAut π) (Lifts π b) where
  smul a f i := ⟨a.val (f i).val, (a.property _).trans (f i).property⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem trivial_stabilizer [Finite P] (π : P →* Q) (hk : π.ker ≤ frattini P)
    (b : Fin d → Q) (gb : Subgroup.closure (Set.range b) = ⊤)
    (f : Lifts π b) : MulAction.stabilizer (kernelAut π) f = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro a ha
  have hfix := MulAction.mem_stabilizer_iff.mp ha
  let x : Fin d → P := fun i => (f i).val
  have heq : a.val.toMonoidHom = MonoidHom.id P := by
    apply MonoidHom.eq_of_eqOn_dense (lifts_generate π hk b gb x (fun i => (f i).property))
    rintro _ ⟨i,rfl⟩
    exact congrArg (fun g : Lifts π b => (g i).val) hfix
  apply Subtype.ext
  exact MulEquiv.ext fun z => DFunLike.congr_fun heq z

/-- A nonempty fiber is a translated copy of the kernel. -/
def fiberEquiv (π : P →* Q) (y : Q) (x : P) (h : π x = y) :
    {z : P // π z = y} ≃ π.ker where
  toFun z := ⟨z.val*x⁻¹, by change π (z.val*x⁻¹)=1; simp [z.property, h]⟩
  invFun k := ⟨k.val*x, by rw [map_mul, k.property, one_mul, h]⟩
  left_inv z := Subtype.ext (by simp)
  right_inv z := Subtype.ext (by simp)

theorem kernelAut_card_dvd [Finite P] (π : P →* Q) (surj : Function.Surjective π)
    (hk : π.ker ≤ frattini P)
    (b : Fin d → Q) (gb : Subgroup.closure (Set.range b) = ⊤) :
    Nat.card (kernelAut π) ∣ Nat.card π.ker ^ d := by
  classical
  have hfree := Nat.card_congr (MulAction.selfEquivOrbitsQuotientProd (trivial_stabilizer π hk b gb))
  have htotal : Nat.card (Lifts π b) = Nat.card π.ker ^ d := by
    unfold Lifts
    calc
      _ = Nat.card (Fin d → π.ker) := Nat.card_congr (Equiv.piCongrRight fun i =>
        fiberEquiv π (b i) (surj (b i)).choose (surj (b i)).choose_spec)
      _ = _ := by simp only [Nat.card_fun, Nat.card_fin]
  rw [htotal, Nat.card_prod] at hfree
  exact Dvd.intro_left _ hfree.symm

/-- Natural action on the characteristic quotient. -/
def onQuot (K : Subgroup P) [K.Characteristic] : MulAut P →* MulAut (P ⧸ K) where
  toFun a := QuotientGroup.congr K K a (Subgroup.characteristic_iff_map_eq.mp inferInstance a)
  map_one' := by
    ext x
    obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective x
    rfl
  map_mul' a b := by
    ext x
    obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective x
    rfl

theorem ker_onQuot (K : Subgroup P) [K.Characteristic] :
    (onQuot K).ker = kernelAut (QuotientGroup.mk' K) := by
  ext a
  constructor
  · intro ha x
    have he : onQuot K a = 1 := ha
    exact DFunLike.congr_fun he (QuotientGroup.mk x)
  · intro h
    change onQuot K a = 1
    ext x
    obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective x
    exact h u

/-- General Hall bound: the prime-to-kernel contribution can come only
from the quotient automorphisms. -/
theorem automorphism_card_dvd [Finite P] (K : Subgroup P) [K.Characteristic]
    (hk : K ≤ frattini P)
    (b : Fin d → P ⧸ K) (gb : Subgroup.closure (Set.range b) = ⊤) :
    Nat.card (MulAut P) ∣ (Nat.card K)^d * Nat.card (MulAut (P ⧸ K)) := by
  let θ := onQuot K
  have hker : Nat.card θ.ker ∣ (Nat.card K)^d := by
    change Nat.card (onQuot K).ker ∣ _
    rw [ker_onQuot]
    have h := kernelAut_card_dvd (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K)
      (by rwa [QuotientGroup.ker_mk']) b gb
    simpa only [QuotientGroup.ker_mk'] using h
  have hr := θ.range.card_subgroup_dvd_card
  have eq := θ.ker.card_mul_index
  rw [Subgroup.index_ker] at eq
  rw [← eq]
  exact Nat.mul_dvd_mul hker hr

end Erdos1160Certificate.FrattiniAutomorphisms

-- Source module GLValuation
namespace Erdos1160Certificate.Upper

open Finset

noncomputable def glOrder (q d : ℕ) := Nat.card (Matrix.GeneralLinearGroup (Fin d) (ZMod q))

theorem gl_order_product (q d : ℕ) [Fact q.Prime] :
    glOrder q d = ∏ i : Fin d, (q^d - q^i.val) := by
  simpa [glOrder, ZMod.card] using Matrix.card_GL_field (𝔽 := ZMod q) d

theorem gl_order_zero (q : ℕ) [Fact q.Prime] : glOrder q 0 = 1 := by
  simp [gl_order_product]

theorem gl_order_next (q d : ℕ) [Fact q.Prime] :
    glOrder q (d+1) = (q^(d+1)-1) * (glOrder q d * q^d) := by
  rw [gl_order_product, Fin.prod_univ_succ, gl_order_product]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ]
  congr 1
  simp_rw [pow_succ, ← Nat.sub_mul]
  simp [Finset.prod_mul_distrib]

theorem gl_valuation_next (q d p : ℕ) [hq : Fact q.Prime] :
    (glOrder q (d+1)).factorization p =
      (q^(d+1)-1).factorization p + (glOrder q d).factorization p + (q^d).factorization p := by
  have h1 : q^(d+1)-1 ≠ 0 := Nat.sub_ne_zero_of_lt (one_lt_pow₀ hq.out.one_lt (Nat.succ_ne_zero d))
  have h2 : glOrder q d ≠ 0 := by unfold glOrder; exact Nat.card_pos.ne'
  have h3 : q^d ≠ 0 := pow_ne_zero _ hq.out.ne_zero
  rw [gl_order_next, Nat.factorization_mul h1 (mul_ne_zero h2 h3), Nat.factorization_mul h2 h3]
  simp only [Finsupp.add_apply, Nat.add_assoc]

theorem gl_valuation_distinct (p q d : ℕ) [hq : Fact q.Prime] (hne : p ≠ q) :
    (glOrder q d).factorization p = ∑ i ∈ range d, (q^(i+1)-1).factorization p := by
  induction d with
  | zero => simp [gl_order_zero]
  | succ d ih =>
    rw [gl_valuation_next, Finset.sum_range_succ, ih, hq.out.factorization_pow]
    simp [hne.symm, Nat.add_comm]

theorem gl_valuation_same (q d : ℕ) [hq : Fact q.Prime] :
    (glOrder q d).factorization q = d*(d-1)/2 := by
  rw [← Finset.sum_range_id]
  induction d with
  | zero => simp [gl_order_zero]
  | succ d ih =>
    have hpow : q ∣ q^(d+1) := dvd_pow_self q (Nat.succ_ne_zero d)
    have hnot : ¬ q ∣ q^(d+1)-1 := by
      rw [Nat.dvd_sub_iff_right (Nat.one_le_pow _ _ hq.out.pos) hpow]
      exact hq.out.not_dvd_one
    rw [gl_valuation_next, Nat.factorization_eq_zero_of_not_dvd hnot,
      hq.out.factorization_pow, Finsupp.single_eq_same, zero_add, ih, Finset.sum_range_succ]

end Erdos1160Certificate.Upper

-- Source module AutValuation
namespace Erdos1160Certificate.Upper

/-- The order of this block upper triangular subgroup divides the order of the full matrix group.
The recurrence proof also works at dimension zero. -/
theorem gl_block_order_dvd (q : ℕ) [Fact q.Prime] {d a : ℕ} (hda : d ≤ a) :
    glOrder q d * q^(d*(a-d)) ∣ glOrder q a := by
  induction a, hda using Nat.le_induction with
  | base => simp
  | succ a hda ih =>
    have hadd : a+1-d = (a-d)+1 := by omega
    rw [hadd, Nat.mul_add, Nat.mul_one, pow_add, ← Nat.mul_assoc, gl_order_next]
    exact (Nat.mul_dvd_mul ih (Nat.pow_dvd_pow q hda)).trans (dvd_mul_left _ _)

theorem gl_order_dvd_of_le (q : ℕ) [Fact q.Prime] {d a : ℕ} (hda : d ≤ a) :
    glOrder q d ∣ glOrder q a :=
  (dvd_mul_right _ _).trans (gl_block_order_dvd q hda)

theorem gl_valuation_mono (q p : ℕ) [Fact q.Prime] :
    Monotone (fun d => (glOrder q d).factorization p) := by
  intro d a h
  exact (Nat.factorization_le_iff_dvd (show glOrder q d ≠ 0 from Nat.card_pos.ne')
    (show glOrder q a ≠ 0 from Nat.card_pos.ne')).2 (gl_order_dvd_of_le q h) p

/-- The generator-lift divisibility suffices to bound the entire automorphism order by divisibility,
including its defining-prime part, by GL in the full logarithmic order dimension. -/
theorem aut_dvd_gl_full (P : Type*) [Group P] (q : ℕ) [Fact q.Prime] {d a : ℕ}
    (hda : d ≤ a) (h : Nat.card (MulAut P) ∣ glOrder q d * q^(d*(a-d))) :
    Nat.card (MulAut P) ∣ glOrder q a := h.trans (gl_block_order_dvd q hda)

theorem aut_valuation_of_generator_lifts (P : Type*) [Group P] [Finite P]
    (q p : ℕ) [Fact q.Prime] {d a : ℕ} (hda : d ≤ a)
    (h : Nat.card (MulAut P) ∣ glOrder q d * q^(d*(a-d))) :
    (Nat.card (MulAut P)).factorization p ≤
      if p = q then a*(a-1)/2 else ∑ i ∈ Finset.range a, (q^(i+1)-1).factorization p := by
  have hle := (Nat.factorization_le_iff_dvd
    (show Nat.card (MulAut P) ≠ 0 from Nat.card_pos.ne')
    (show glOrder q a ≠ 0 from Nat.card_pos.ne')).2 (aut_dvd_gl_full P q hda h) p
  split_ifs with he
  · subst p
    rwa [gl_valuation_same] at hle
  · rwa [gl_valuation_distinct _ _ _ he] at hle

end Erdos1160Certificate.Upper

-- Source module PGroupAutomorphism
namespace Erdos1160Certificate.Upper

def coordinateUnit (p d : ℕ) (i : Fin d) : Multiplicative (Fin d → ZMod p) :=
  Multiplicative.ofAdd (Pi.single i 1)

theorem coordinateUnits_generate (p d : ℕ) [Fact p.Prime] :
    Subgroup.closure (Set.range (coordinateUnit p d)) = ⊤ := by
  classical
  apply top_unique
  intro x _
  have repr : x = ∏ i : Fin d, (coordinateUnit p d i)^(x.toAdd i).val := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_prod]
    funext j
    rw [Finset.sum_apply]
    simp only [toAdd_pow, Pi.smul_apply]
    rw [Finset.sum_eq_single j]
    · simp [coordinateUnit]
    · intro i _ h
      simp [coordinateUnit, Pi.single_eq_of_ne (Ne.symm h)]
    · simp
  rw [repr]
  apply Subgroup.prod_mem
  intro i _
  apply Subgroup.pow_mem
  apply Subgroup.subset_closure
  exact Set.mem_range_self i

theorem pgroup_aut_aux {p a d : ℕ} [Fact p.Prime] {P : Type*} [Group P] [Finite P]
    (hP : Nat.card P = p^a)
    (e : (P ⧸ frattini P) ≃* Multiplicative (Fin d → ZMod p))
    (cq : Nat.card (P ⧸ frattini P) = p^d)
    (au : Nat.card (MulAut (P ⧸ frattini P)) = ∏ i : Fin d, (p^d-p^i.val)) :
    Nat.card (MulAut P) ∣ glOrder p a := by
  have pg : IsPGroup p P := IsPGroup.of_card hP
  obtain ⟨c, hc⟩ := (pg.to_subgroup (frattini P)).exists_card_eq
  have size := (frattini P).card_eq_card_quotient_mul_card_subgroup
  rw [hP,cq,hc,← pow_add] at size
  have hd : a=d+c := Nat.pow_right_injective (Fact.out : p.Prime).two_le size
  let f := e.symm.toMonoidHom
  let b := f ∘ coordinateUnit p d
  have gen : Subgroup.closure (Set.range b) = ⊤ := by
    change Subgroup.closure (Set.range (f ∘ coordinateUnit p d)) = ⊤
    rw [Set.range_comp, ← MonoidHom.map_closure, coordinateUnits_generate, ← MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.mpr e.symm.surjective
  have hu := FrattiniAutomorphisms.automorphism_card_dvd (frattini P) le_rfl b gen
  rw [hc, au, ← gl_order_product, ← pow_mul, Nat.mul_comm c d, Nat.mul_comm] at hu
  apply aut_dvd_gl_full P p (d := d) (a := a) (by omega)
  simpa only [show a-d=c by omega] using hu

/-- The full automorphism group of a finite group of prime-power order
has order dividing that of the general linear group in the order exponent. -/
theorem pgroup_aut_card_dvd_gl {p a : ℕ} [Fact p.Prime] (P : Type*) [Group P] [Finite P]
    (hP : Nat.card P = p^a) : Nat.card (MulAut P) ∣ glOrder p a := by
  obtain ⟨d, ⟨e⟩, cq, au⟩ := FrattiniLinear.frattini_structure (IsPGroup.of_card hP)
  exact pgroup_aut_aux hP e cq au

theorem pgroup_aut_valuation_le {q a : ℕ} [Fact q.Prime] (P : Type*) [Group P] [Finite P]
    (hP : Nat.card P = q^a) (p : ℕ) :
    (Nat.card (MulAut P)).factorization p ≤
      if p = q then a*(a-1)/2 else ∑ i ∈ Finset.range a, (q^(i+1)-1).factorization p := by
  have h := (Nat.factorization_le_iff_dvd (show Nat.card (MulAut P) ≠ 0 from Nat.card_pos.ne')
    (show glOrder q a ≠ 0 from Nat.card_pos.ne')).2 (pgroup_aut_card_dvd_gl P hP) p
  split_ifs with hp
  · subst p
    rwa [gl_valuation_same] at h
  · rwa [gl_valuation_distinct _ _ _ hp] at h

end Erdos1160Certificate.Upper

-- Source module TriangularSlots
namespace Erdos1160Certificate

abbrev TriSlot (d : ℕ) := {p : Fin d × Fin d // p.1 ≤ p.2}

/-- Sorting unordered pairs counts each diagonal entry once. -/
theorem card_triSlot (d : ℕ) : Fintype.card (TriSlot d) = d*(d+1)/2 := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin d)), Sym2.card,
      Fintype.card_fin, Nat.choose_two_right]
  simp [Nat.mul_comm]

/-- Partition the triangular coefficients into basis slots and free slots. -/
noncomputable def triangularSlotEquiv (d r s : ℕ) (h : r+s=d*(d+1)/2) :
    (Fin r ⊕ Fin s) ≃ TriSlot d :=
  Fintype.equivOfCardEq (by simpa only [Fintype.card_sum, Fintype.card_fin, card_triSlot] using h)

end Erdos1160Certificate

-- Source module ElementaryPresentation
namespace Erdos1160Certificate.ElementaryPresentation

open scoped commutatorElement

abbrev Free (d : ℕ) := FreeGroup (Fin d)

def eval (p d : ℕ) : Free d →* Multiplicative (Fin d → ZMod p) :=
  FreeGroup.lift (Upper.coordinateUnit p d)

/-- Each diagonal slot contributes a p-th power; each strict upper slot
contributes a commutator. -/
def relation (p d : ℕ) (slot : TriSlot d) : Free d :=
  if slot.val.1 = slot.val.2 then (FreeGroup.of slot.val.1)^p
  else ⁅FreeGroup.of slot.val.1, FreeGroup.of slot.val.2⁆

abbrev relationsKernel (p d : ℕ) : Subgroup (Free d) :=
  Subgroup.normalClosure (Set.range (relation p d))

theorem eval_surjective (p d : ℕ) [Fact p.Prime] : Function.Surjective (eval p d) := by
  apply MonoidHom.range_eq_top.mp
  rw [eval, FreeGroup.range_lift_eq_closure, Upper.coordinateUnits_generate]

theorem killed (p d : ℕ) [Fact p.Prime] : relationsKernel p d ≤ (eval p d).ker := by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨⟨⟨i,j⟩, hij⟩,rfl⟩
  change eval p d (if i=j then _ else _) = 1
  split
  · rw [map_pow, eval, FreeGroup.lift_apply_of]
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow]
    change p • (Pi.single i 1 : Fin d → ZMod p) = 0
    funext t
    simp [Pi.smul_apply, nsmul_eq_mul]
  · rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
    exact Commute.all _ _

private def q (p d : ℕ) := QuotientGroup.mk' (relationsKernel p d)

private def g (p d : ℕ) (i : Fin d) := q p d (FreeGroup.of i)

private theorem qkill (p d : ℕ) (v : TriSlot d) : q p d (relation p d v) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_range_self _))

private theorem g_pow (p d : ℕ) (i : Fin d) : (g p d i)^p=1 := by
  simpa only [g, relation, if_true, map_pow] using qkill p d ⟨(i,i), le_rfl⟩

private theorem g_lt (p d : ℕ) {i j : Fin d} (h : i < j) : Commute (g p d i) (g p d j) := by
  have e := qkill p d ⟨(i,j),h.le⟩
  change q p d (if i=j then _ else _) = 1 at e
  rw [if_neg (ne_of_lt h), map_commutatorElement] at e
  exact commutatorElement_eq_one_iff_commute.mp e

private theorem q_comm (p d : ℕ) : ∀ x y : Free d ⧸ relationsKernel p d, x*y=y*x := by
  have gen : Subgroup.closure (Set.range (g p d)) = ⊤ := by
    change Subgroup.closure (Set.range (q p d ∘ FreeGroup.of)) = ⊤
    rw [Set.range_comp, ← MonoidHom.map_closure, FreeGroup.closure_range_of, ← MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _)
  have cm : IsMulCommutative (⊤ : Subgroup (Free d ⧸ relationsKernel p d)) := by
    rw [← gen]
    apply Subgroup.isMulCommutative_closure
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    rcases lt_trichotomy i j with h | h | h
    · exact g_lt p d h
    · rw [h]
    · exact (g_lt p d h).symm
  intro x y
  exact congrArg (fun a : (⊤ : Subgroup (Free d ⧸ relationsKernel p d)) => a.val)
    (cm.is_comm.comm ⟨x, trivial⟩ ⟨y,trivial⟩)

private theorem pow_mod {A : Type*} [Group A] (x : A) (p : ℕ) (hp : x^p = 1) (n : ℕ) :
    x^(n%p) = x^n := by
  calc
    x^(n%p) = x^(n%p) * (x^p)^(n/p) := by rw [hp,one_pow,mul_one]
    _ = x^n := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

theorem kernel (p d : ℕ) [Fact p.Prime] : relationsKernel p d = (eval p d).ker := by
  classical
  let Q := Free d ⧸ relationsKernel p d
  let : CommGroup Q := { (inferInstance : Group (Free d ⧸ relationsKernel p d)) with mul_comm := q_comm p d }
  let back : Multiplicative (Fin d → ZMod p) →* Q := {
    toFun := fun x => ∏ i, (g p d i) ^ (x.toAdd i).val
    map_one' := by simp
    map_mul' := by
      intro x y
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      change (g p d i)^((x.toAdd i + y.toAdd i).val) = _
      rw [ZMod.val_add, pow_mod _ p (g_pow p d i), pow_add] }
  have eq : back.comp (eval p d) = q p d := by
    apply MonoidHom.eq_of_eqOn_dense (FreeGroup.closure_range_of (Fin d))
    rintro _ ⟨i,rfl⟩
    simp only [MonoidHom.comp_apply, eval, FreeGroup.lift_apply_of]
    change (∏ j, (g p d j) ^ ((Pi.single i 1 : Fin d → ZMod p) j).val) = g p d i
    rw [Finset.prod_eq_single i]
    · simp [ZMod.val_one'' (Fact.out : p.Prime).ne_one]
    · intro j _ h
      simp [Pi.single_eq_of_ne h]
    · simp
  apply le_antisymm (killed p d)
  intro a ha
  apply (QuotientGroup.eq_one_iff (N:=relationsKernel p d) a).mp
  change q p d a = 1
  rw [← eq, MonoidHom.comp_apply, (show eval p d a = 1 from ha), map_one]

/-- A presentation on d generators with exactly d(d+1)/2 indexed relators. -/
theorem finite_relators (p d : ℕ) [Fact p.Prime] :
    ∃ rel : Fin (d*(d+1)/2) → Free d,
      Subgroup.normalClosure (Set.range rel) = (eval p d).ker := by
  classical
  let e : Fin (d*(d+1)/2) ≃ TriSlot d :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_triSlot])
  refine ⟨relation p d ∘ e, ?_⟩
  rw [Set.range_comp, e.range_eq_univ, Set.image_univ]
  exact kernel p d

end Erdos1160Certificate.ElementaryPresentation

-- Source module CubeClasses
namespace Erdos1160Certificate.Cube
open Upper OfficialCount
open scoped commutatorElement

abbrev E (p : ℕ) := Multiplicative (Fin 2 → ZMod p)

def pair {G : Type*} (a b : G) (i : Fin 2) := if i=0 then a else b

theorem lift_surj {G : Type*} [Group G] {a b : G} (hg : Generates a b) :
    Function.Surjective (FreeGroup.lift (pair a b)) := by
  apply MonoidHom.range_eq_top.mp
  apply hg
  · exact ⟨FreeGroup.of (0 : Fin 2),by simp [pair]⟩
  · exact ⟨FreeGroup.of (1 : Fin 2),by simp [pair]⟩

theorem standard_killed {Q : Type*} [Group Q] (p : ℕ)
    (e : ElementaryPresentation.Free 2 →* Q)
    (h0 : (e (FreeGroup.of 0))^p=1) (h1 : (e (FreeGroup.of 1))^p=1)
    (hc : Commute (e (FreeGroup.of 0)) (e (FreeGroup.of 1))) :
    ElementaryPresentation.relationsKernel p 2 ≤ e.ker := by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨⟨⟨i,j⟩,hij⟩,rfl⟩
  change e (if i=j then _ else _) = 1
  change i ≤ j at hij
  by_cases eq : i=j
  · subst j
    rw [if_pos rfl,map_pow]
    fin_cases i <;> assumption
  · rw [if_neg eq,map_commutatorElement,commutatorElement_eq_one_iff_commute]
    have hI : i=0 := by omega
    have hJ : j=1 := by omega
    simpa [hI,hJ] using hc

private theorem card_mod_standard (p : ℕ) [Fact p.Prime] :
    Nat.card (ElementaryPresentation.Free 2 ⧸ ElementaryPresentation.relationsKernel p 2)=p^2 := by
  rw [ElementaryPresentation.kernel]
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ (ElementaryPresentation.eval_surjective p 2)).toEquiv]
  change Nat.card (Fin 2 → ZMod p) = _
  simp

theorem not_all_zero {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (cg : Nat.card G=p^3) (a b : G) (hg : Generates a b)
    (ha : a^p=1) (hb : b^p=1) : ⁅a,b⁆≠1 := by
  intro hz
  let f := FreeGroup.lift (pair a b)
  have hs : Function.Surjective f := lift_surj hg
  have hle := standard_killed p f (by simpa [f,pair] using ha)
    (by simpa [f,pair] using hb) (by simpa [f,pair] using commutatorElement_eq_one_iff_commute.mp hz)
  let u := QuotientGroup.lift _ f hle
  have su : Function.Surjective u := fun x => by
    obtain ⟨w,hw⟩ := hs x
    exact ⟨QuotientGroup.mk w,hw⟩
  have hd := Subgroup.card_dvd_of_surjective u su
  rw [cg, card_mod_standard] at hd
  have bot := Nat.le_of_dvd (pow_pos (Fact.out : p.Prime).pos 2) hd
  exact (show ¬p^3 ≤ p^2 from fun h =>
    (by omega : ¬3≤2) ((Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp h)) bot

/-- Having p² elements forces the elementary quotient presentation to have
no extra relations whenever the two elements generate. -/
theorem pair_ker_le {G : Type*} [Group G] [Finite G] {K : Subgroup G} [K.Normal]
    {p : ℕ} [Fact p.Prime] (qp : ∀ z : G ⧸ K, z^p=1)
    (qc : ∀ x y : G ⧸ K, x*y=y*x) (qsize : Nat.card (G ⧸ K)=p^2)
    {a b : G} (hg : Generates a b) :
    (FreeGroup.lift (pair a b)).ker ≤ ElementaryPresentation.relationsKernel p 2 := by
  let f := FreeGroup.lift (pair a b)
  let q := QuotientGroup.mk' K
  let h := q.comp f
  have le := standard_killed p h (qp _) (qp _) (qc _ _)
  let N := ElementaryPresentation.relationsKernel p 2
  let u := QuotientGroup.lift N h le
  have hs : Function.Surjective h := (QuotientGroup.mk'_surjective _).comp (lift_surj hg)
  have su : Function.Surjective u := fun x => by
    obtain ⟨w,hw⟩ := hs x
    exact ⟨QuotientGroup.mk w,hw⟩
  have card : Nat.card (ElementaryPresentation.Free 2 ⧸ N)=Nat.card (G ⧸ K) :=
    (card_mod_standard p).trans qsize.symm
  let H := ElementaryPresentation.Free 2 ⧸ N
  have : Finite H := Nat.finite_of_card_ne_zero (card ▸ Nat.card_pos.ne')
  let _ := Fintype.ofFinite H
  let _ := Fintype.ofFinite (G ⧸ K)
  have inj := (Finite.injective_iff_surjective_of_equiv (f:=u) (Fintype.equivOfCardEq
    (by simpa only [← Nat.card_eq_fintype_card] using card))).mpr su
  intro w hw
  apply (QuotientGroup.eq_one_iff (N:=N) w).mp
  apply inj
  change h w=u 1
  rw [map_one]
  change q (f w)=1
  rw [show f w=1 from hw,map_one]

abbrev C (p : ℕ) := Multiplicative (ZMod p)

def cyclicIncl {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] (z : G) (hz : orderOf z=p) :
    C p →* G where
  toFun k := z^k.toAdd.val
  map_one' := by simp
  map_mul' a b := by
    change z^((a.toAdd+b.toAdd).val) = _
    have e (n : ℕ) : z^(n%p) = z^n := by rw [← hz,pow_mod_orderOf]
    rw [ZMod.val_add, e, pow_add]

theorem cyclicIncl_inj {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] (z : G) (hz : orderOf z=p) :
    Function.Injective (cyclicIncl z hz) := by
  intro a b h
  apply Multiplicative.toAdd.injective
  apply ZMod.val_injective p
  apply pow_injOn_Iio_orderOf (x:=z) _ _ h
  · change _ < orderOf z; rw [hz]; exact a.toAdd.val_lt
  · change _ < orderOf z; rw [hz]; exact b.toAdd.val_lt

structure NormalModel (p : ℕ) (tag : Fin 3) where
  grp : FiniteGrp.{0}
  x : grp
  y : grp
  z : grp
  gen : Generates x y
  ord : orderOf z=p
  cen : z ∈ Subgroup.center grp
  kl : (FreeGroup.lift (pair x y)).ker ≤ ElementaryPresentation.relationsKernel p 2
  fst : x^p = if tag=0 then 1 else z
  snd : y^p=1
  comm : ⁅x,y⁆ = if tag=1 then 1 else z

private def markBit (p : ℕ) (k : Fin 3) (i j : Fin 2) : C p :=
  if i=j then (if i=0 ∧ k≠0 then Multiplicative.ofAdd 1 else 1)
  else (if k=1 then 1 else Multiplicative.ofAdd 1)

theorem normal_evaluation {p : ℕ} [Fact p.Prime] {k : Fin 3}
    (A : NormalModel p k) (s : Erdos1160Certificate.TriSlot 2) :
    cyclicIncl A.z A.ord (markBit p k s.val.1 s.val.2) =
      FreeGroup.lift (pair A.x A.y) (ElementaryPresentation.relation p 2 s) := by
  obtain ⟨⟨i,j⟩,hij⟩ := s
  change i ≤ j at hij
  have key : (1 : ZMod p).val=1 := ZMod.val_one'' (Fact.out : p.Prime).ne_one
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all [markBit, ElementaryPresentation.relation, cyclicIncl, pair, A.fst, A.snd, A.comm] <;> exact False.elim ((by decide : ¬(1:Fin 2)≤0) hij)

theorem model_equiv {p : ℕ} [Fact p.Prime] {k : Fin 3} (A B : NormalModel p k) :
    Nonempty (A.grp ≃* B.grp) := by
  apply CentralDefect.same_defects _ _ (lift_surj A.gen) (lift_surj B.gen)
    (cyclicIncl _ A.ord) (cyclicIncl _ B.ord) (cyclicIncl_inj _ _) (cyclicIncl_inj _ _)
    (fun c => (Subgroup.center A.grp).pow_mem A.cen c.toAdd.val)
    (fun c => (Subgroup.center B.grp).pow_mem B.cen c.toAdd.val)
    (Set.range (ElementaryPresentation.relation p 2)) A.kl B.kl
  rintro _ ⟨s,rfl⟩
  exact ⟨_, normal_evaluation A s, normal_evaluation B s⟩

theorem model_exists (X : FiniteGrp.{0}) {p : ℕ} [Fact p.Prime] (odd : Odd p)
    (cg : Nat.card X=p^3) (dim2 : Nat.card (X ⧸ frattini X)=p^2) :
    ∃ k : Fin 3, ∃ A : NormalModel p k, A.grp=X := by
  classical
  let K := frattini X
  have decomp := K.card_eq_card_quotient_mul_card_subgroup
  have ck : Nat.card K=p := by
    apply Nat.mul_left_cancel (pow_pos (n:=2) (Fact.out : p.Prime).pos)
    rw [← dim2,← decomp,cg,pow_succ,dim2]
  have K_ne : K≠⊥ := by
    intro he
    have eq : p=1 := by simpa only [he, Subgroup.card_bot] using ck.symm
    exact (Fact.out : p.Prime).ne_one eq
  obtain ⟨S,_,sl,cs,ss,_⟩ := CentralKernel.inside_normal (a:=2) cg K K_ne
  have sk := Subgroup.eq_of_le_of_card_ge sl (ss ▸ ck.le)
  have cen : K ≤ Subgroup.center X := sk ▸ cs
  have pg : IsPGroup p X := IsPGroup.of_card cg
  obtain ⟨qp,qc⟩ := FrattiniGenerators.elementary_quotient pg
  obtain ⟨d,⟨e⟩,cd,_⟩ := FrattiniLinear.frattini_structure pg
  have eqd : d=2 := Nat.pow_right_injective (Fact.out : p.Prime).two_le (cd.symm.trans dim2)
  subst d
  let π := e.toMonoidHom.comp (QuotientGroup.mk' K)
  have kπ : π.ker=K := by
    ext x
    change e (QuotientGroup.mk x)=1 ↔ _
    exact (map_eq_one_iff e e.injective).trans (QuotientGroup.eq_one_iff x)
  obtain ⟨x,hx,_⟩ := RankLift.lift_free_surjection_of_epi π
    (e.surjective.comp (QuotientGroup.mk'_surjective K)) (kπ ▸ le_rfl)
    (ElementaryPresentation.eval p 2) (ElementaryPresentation.eval_surjective p 2)
  have gen : Generates (x 0) (x 1) := by
    intro L h0 h1
    have hg := MonoidHom.range_eq_top.mpr hx
    rw [FreeGroup.range_lift_eq_closure] at hg
    apply top_unique
    rw [←hg]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i <;> assumption
  obtain ⟨a,b,hg,hb,hform⟩ := normal_forms K ck cen odd qp qc (x 0) (x 1) gen (not_all_zero cg)
  have oa (z : X) (hz : z ∈ K) (nz : z≠1) : orderOf z=p := by
    have hd := orderOf_dvd_natCard (⟨z,hz⟩ : K)
    rw [← Subgroup.orderOf_coe (⟨z,hz⟩ : K),ck] at hd
    exact ((Nat.dvd_prime (Fact.out : p.Prime)).mp hd).resolve_left (fun h => nz (orderOf_eq_one_iff.mp h))
  have cm : ⁅a,b⁆ ∈ K := by
    apply (QuotientGroup.eq_one_iff (N:=K) _).mp
    change QuotientGroup.mk' K ⁅a,b⁆ = 1
    rw [map_commutatorElement,commutatorElement_eq_one_iff_commute]
    exact qc _ _
  have ap : a^p ∈ K := (QuotientGroup.eq_one_iff (N:=K) _).mp
    ((QuotientGroup.mk_pow K a p).trans (qp _))
  have kl := pair_ker_le qp qc dim2 hg
  rcases hform with ⟨ha,hn⟩ | ⟨hn, hc | hc⟩
  · exact ⟨0, ⟨X,a,b,⁅a,b⁆,hg,oa _ cm hn,cen cm,kl,by simpa using ha,hb,by simp⟩,rfl⟩
  · exact ⟨1, ⟨X,a,b,a^p,hg,oa _ ap hn,cen ap,kl,by simp,hb,by simpa using hc⟩,rfl⟩
  · exact ⟨2, ⟨X,a,b,a^p,hg,oa _ ap hn,cen ap,kl,by simp,hb,by simpa using hc⟩,rfl⟩

theorem cube_rank_two {p : ℕ} [Fact p.Prime] (odd : Odd p) :
    (rankClasses p 3 2).ncard ≤ 3 := by
  classical
  let decode (k : Fin 3) : IsoClass := if h : Nonempty (NormalModel p k) then classOf h.some.grp
    else classOf (FiniteGrp.of Unit)
  have inc : rankClasses p 3 2 ⊆ decode '' Set.univ := by
    rintro _ ⟨X,⟨cg,cd⟩,rfl⟩
    obtain ⟨k,A,rfl⟩ := model_exists X odd cg cd
    refine ⟨k,Set.mem_univ _,?_⟩
    let h : Nonempty (NormalModel p k) := ⟨A⟩
    simp only [decode,dif_pos h]
    exact Quotient.sound (finiteGrp_iso_of_mulEquiv (model_equiv h.some A).some)
  exact (Set.ncard_le_ncard inc (Set.finite_univ.image _)).trans
    ((Set.ncard_image_le (s:=Set.univ) (f:=decode)).trans (by simp))

/-- The two extremal ranks each contribute at most one class. -/
theorem odd_prime_cube_at_most_five {p : ℕ} [Fact p.Prime] (odd : Odd p) :
    (classesOfOrder (p^3)).ncard ≤ 5 := by
  have h := all_classes_le_rank_sum (p:=p) (a:=3) (by decide)
  have h1 := rank_one_count (p:=p) 3
  have h2 := cube_rank_two odd
  have h3 := rank_full_count (p:=p) 3
  rw [show Finset.Icc 1 3 = ({1,2,3} : Finset ℕ) by decide] at h
  simp at h
  omega

end Erdos1160Certificate.Cube

-- Source module RankedPresentations
namespace Erdos1160Certificate.Upper

theorem elementary_presentation (p d : ℕ) [Fact p.Prime] :
    HasPresentation (Multiplicative (Fin d → ZMod p)) d (d*(d+1)/2) :=
  ⟨ElementaryPresentation.eval p d,ElementaryPresentation.eval_surjective p d,
    ElementaryPresentation.finite_relators p d⟩

theorem lift_presentation {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (K : Subgroup G) [K.Normal] (hK : K ≤ frattini G) (central : K ≤ Subgroup.center G)
    (order : Nat.card K=p) {d R : ℕ} (positive : 0<R)
    (pres : HasPresentation (G ⧸ K) d R) : HasPresentation G d (R+d) := by
  obtain ⟨R,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  obtain ⟨f,hf,rel,hrel⟩ := pres
  obtain ⟨x,hx,hcomm⟩ := RankLift.lift_free_surjection_of_epi (QuotientGroup.mk' K)
    (QuotientGroup.mk'_surjective K) (by simpa using hK) f hf
  refine ⟨FreeGroup.lift x,hx,?_⟩
  apply CentralKernel.central_relator_count (FreeGroup.lift x) hx K central order
    FreeGroup.of (FreeGroup.closure_range_of (Fin d)) rel
  rw [hcomm]
  exact hrel

end Erdos1160Certificate.Upper

-- Source module CubePresentations
namespace Erdos1160Certificate.Cube
open Upper
open scoped commutatorElement

abbrev F2 := FreeGroup (Fin 2)
def cubeU : F2 := FreeGroup.of 0
def cubeV : F2 := FreeGroup.of 1
def cubeWord (p : ℕ) (k : Fin 3) : F2 :=
  if k=0 then ⁅cubeU,cubeV⁆ else cubeU^p

def cubeFour (p : ℕ) (k : Fin 3) : Fin 4 → F2 :=
  let w := cubeWord p k
  fun i => if k=0 then (if i=0 then cubeU^p else if i=1 then cubeV^p else if i=2 then ⁅w,cubeU⁆ else ⁅w,cubeV⁆)
  else (if i=0 then cubeV^p else if i=1 then ⁅cubeU,cubeV⁆ / (if k=1 then 1 else w) else if i=2 then ⁅w,cubeV⁆ else w^p)

private theorem central_of_two {D : Type*} [Group D] (q : F2 →* D) (hq : Function.Surjective q)
    (z : D) (hx : Commute z (q cubeU)) (hy : Commute z (q cubeV)) : z ∈ Subgroup.center D := by
  apply Subgroup.mem_center_iff.mpr
  intro g
  obtain ⟨a,rfl⟩ := hq g
  let C := Subgroup.centralizer ({z} : Set D)
  have hle : Subgroup.closure (Set.range (FreeGroup.of : Fin 2 → F2)) ≤ C.comap q := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨j,rfl⟩
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ (rfl : _ = _)
    fin_cases j
    · exact hx
    · exact hy
  rw [FreeGroup.closure_range_of] at hle
  exact (Subgroup.mem_centralizer_iff.mp (hle (Subgroup.mem_top a)) _ (Set.mem_singleton _)).symm

theorem four_exact {p : ℕ} [Fact p.Prime] {k : Fin 3} (A : NormalModel p k) :
    Subgroup.normalClosure (Set.range (cubeFour p k)) = (FreeGroup.lift (pair A.x A.y)).ker := by
  classical
  let f := FreeGroup.lift (pair A.x A.y)
  have hf := lift_surj A.gen
  have fu : f cubeU = A.x := by simp [cubeU,f,pair]
  have fv : f cubeV = A.y := by simp [cubeV,f,pair]
  let w := cubeWord p k
  have fw : f w=A.z := by
    dsimp only [w,cubeWord]
    split_ifs with h <;> simp [map_commutatorElement,fu,fv,A.comm,A.fst,h]
  let N := Subgroup.normalClosure (Set.range (cubeFour p k))
  let q := QuotientGroup.mk' N
  have nf : N ≤ f.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨j,rfl⟩
    change f (cubeFour p k j) = 1
    have zz : A.z^p=1 := by simpa only [A.ord] using pow_orderOf_eq_one A.z
    have hxu : Commute A.z A.x := (Subgroup.mem_center_iff.mp A.cen A.x).symm
    have hyv : Commute A.z A.y := (Subgroup.mem_center_iff.mp A.cen A.y).symm
    change f (cubeWord p k) = A.z at fw
    fin_cases j <;> by_cases h : k=0 <;> by_cases h1 : k=1 <;>
      simp_all [cubeFour, map_commutatorElement,A.fst,A.snd,A.comm,commutatorElement_eq_one_iff_commute]
  have kill (j) : q (cubeFour p k j)=1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_range_self _))
  have info : q w ∈ Subgroup.center (F2 ⧸ N) ∧ (q w)^p=1 ∧
      q (cubeU^p) ∈ Subgroup.zpowers (q w) ∧ q (cubeV^p) ∈ Subgroup.zpowers (q w) ∧
      q ⁅cubeU,cubeV⁆ ∈ Subgroup.zpowers (q w) := by
    by_cases h : k=0
    · have h0 := kill (0:Fin 4)
      have h1 := kill (1:Fin 4)
      have h2 := kill (2:Fin 4)
      have h3 := kill (3:Fin 4)
      simp only [cubeFour,if_pos h] at h0 h1 h2 h3
      change q (cubeU^p) = 1 at h0
      change q (cubeV^p) = 1 at h1
      change q ⁅w,cubeU⁆ = 1 at h2
      change q ⁅w,cubeV⁆ = 1 at h3
      rw [map_commutatorElement,commutatorElement_eq_one_iff_commute] at h2 h3
      have cent := central_of_two q (QuotientGroup.mk'_surjective _) _ h2 h3
      have eq : q w = ⁅q cubeU,q cubeV⁆ := by simp [w,cubeWord,h,map_commutatorElement]
      have zpow := comm_zpow_right (q cubeU) (q cubeV) (eq ▸ cent) (p:ℤ)
      simp only [zpow_natCast] at zpow
      rw [← map_pow,h1,← eq] at zpow
      have hp : (q w)^p=1 := by simpa [commutatorElement_def] using zpow.symm
      refine ⟨cent,hp,h0 ▸ (Subgroup.zpowers _).one_mem,h1 ▸ (Subgroup.zpowers _).one_mem,?_⟩
      rw [map_commutatorElement,←eq]; exact Subgroup.mem_zpowers _
    · have h0 := kill (0:Fin 4)
      have h1 := kill (1:Fin 4)
      have h2 := kill (2:Fin 4)
      have h3 := kill (3:Fin 4)
      simp only [cubeFour,if_neg h] at h0 h1 h2 h3
      change q (cubeV^p)=1 at h0
      change q (⁅cubeU,cubeV⁆ / (if k=1 then 1 else w))=1 at h1
      change q ⁅w,cubeV⁆=1 at h2
      change q (w^p)=1 at h3
      rw [map_commutatorElement,commutatorElement_eq_one_iff_commute] at h2
      have eq : w=cubeU^p := by simp [w,cubeWord,h]
      have hu : Commute (q w) (q cubeU) := by rw [eq,map_pow]; exact (Commute.refl _).pow_left _
      have cent := central_of_two q (QuotientGroup.mk'_surjective _) _ hu h2
      rw [map_pow] at h3
      refine ⟨cent,h3,eq ▸ Subgroup.mem_zpowers _,h0 ▸ (Subgroup.zpowers _).one_mem,?_⟩
      rw [map_div,div_eq_one] at h1
      rw [h1]
      split <;> simp [Subgroup.mem_zpowers]
  apply le_antisymm nf
  let S := Subgroup.zpowers (q w)
  have cen : S ≤ Subgroup.center _ := Subgroup.zpowers_le.mpr info.1
  let sn : S.Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_center_iff.mp (cen hn) g,mul_assoc,mul_inv_cancel,mul_one]; exact hn⟩
  have old : ElementaryPresentation.relationsKernel p 2 ≤ S.comap q := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨⟨⟨i,j⟩,hij⟩,rfl⟩
    change i≤j at hij
    change q (if i=j then _ else _) ∈ S
    fin_cases i <;> fin_cases j
    · exact info.2.2.1
    · exact info.2.2.2.2
    · exact False.elim ((by decide : ¬(1:Fin 2)≤0) hij)
    · exact info.2.2.2.1
  intro a ha
  obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp (old (A.kl ha))
  let g := QuotientGroup.lift N f nf
  have descend (x : F2) : g (q x)=f x := rfl
  have hdiv : (p:ℤ)∣j := by
    rw [← A.ord, ← fw]
    apply orderOf_dvd_iff_zpow_eq_one.mpr
    simpa only [map_zpow,descend,show f a=1 from ha] using congrArg g hj
  apply (QuotientGroup.eq_one_iff (N:=N) _).mp
  change q a = 1
  rw [← hj]
  exact orderOf_dvd_iff_zpow_eq_one.mp ((Int.natCast_dvd_natCast.mpr
    (orderOf_dvd_of_pow_eq_one info.2.1)).trans hdiv)

theorem four_presentation {p : ℕ} [Fact p.Prime] {k : Fin 3} (A : NormalModel p k) :
    HasPresentation A.grp 2 4 :=
  ⟨FreeGroup.lift (pair A.x A.y), lift_surj A.gen, cubeFour p k, four_exact A⟩

theorem rank_two_cube_presentation {p : ℕ} [Fact p.Prime] (odd : Odd p)
    (X : FiniteGrp.{0}) (cg : Nat.card X=p^3) (rq : Nat.card (X ⧸ frattini X)=p^2) :
    HasPresentation X 2 4 := by
  obtain ⟨k,A,rfl⟩ := model_exists X odd cg rq
  exact four_presentation A

theorem rank_two_fourth_count {p : ℕ} [Fact p.Prime] (odd : Odd p) :
    (rankClasses p 4 2).ncard ≤ 3*p^4 := by
  have h := rank_count_step (p:=p) (a:=3) (d:=2) (R:=4) Fact.out (by decide)
    (rank_two_cube_presentation odd)
  exact h.trans (Nat.mul_le_mul_right _ (cube_rank_two odd))

theorem rank_two_fourth_presentation {p : ℕ} [Fact p.Prime] (odd : Odd p)
    (X : FiniteGrp.{0}) (cg : Nat.card X=p^4) (rq : Nat.card (X ⧸ frattini X)=p^2) :
    HasPresentation X 2 6 := by
  have neq := nontrivial_frattini_of_rank_lt (Fact.out : p.Prime) (by decide : 2 < 4) X cg rq
  obtain ⟨K,kn,fr,cen,ck,cq⟩ := CentralKernel.inside_normal (a:=3) cg (frattini X) neq
  let _ : K.Normal := kn
  let Y := FiniteGrp.of (X ⧸ K)
  have rY : Nat.card (Y ⧸ frattini Y)=p^2 :=
    (Nat.card_congr (RankLift.frattini_quotient_congr K fr).toEquiv).trans rq
  exact lift_presentation K fr cen ck (by decide : 0 < 4) (rank_two_cube_presentation odd Y cq rY)

end Erdos1160Certificate.Cube

-- Source module Metacyclic27
namespace Erdos1160Certificate.Cube
open Upper
open scoped commutatorElement

/-- In a group on x,y imposing y³=1 and [x,y]=x³ already forces x⁹=1
and x³ central relative to both generators. -/
theorem metacyclic_relations {G : Type*} [Group G] (x y : G)
    (hy : y^3=1) (hcomm : ⁅x,y⁆=x^3) :
    (x^3)^3=1 ∧ Commute (x^3) y := by
  let f := MulAut.conj y
  have hxy : f x = x^(-2:ℤ) := by
    change y*x*y⁻¹ = _
    have h : x*(y*x*y⁻¹)⁻¹ = x^3 := by simpa [commutatorElement_def,mul_assoc] using hcomm
    have k := congrArg (fun t : G => t⁻¹*x) h
    simpa [mul_assoc] using (show _ from k) |>.trans (by group)
  have h3 : f (f (f x))=x := by
    change y*(y*(y*x*y⁻¹)*y⁻¹)*y⁻¹=x
    calc
      _ = y^3*x*(y^3)⁻¹ := by simp [pow_succ,mul_assoc]
      _ = x := by simp [hy]
  rw [hxy,map_zpow,hxy,map_zpow,map_zpow,hxy] at h3
  have h8 : x^(-8:ℤ)=x := by simpa only [←zpow_mul, show (-2:ℤ)*(-2)*(-2)=-8 by decide] using h3
  have nine : x^9=1 := calc
    _ = (x^(-8:ℤ))⁻¹*x := by group
    _ = 1 := by rw [h8,inv_mul_cancel]
  refine ⟨by simpa [←pow_mul] using nine,?_⟩
  have move : f (x^3) = x^3 := by
    rw [map_pow,hxy]
    calc
      _ = (x^9)⁻¹*x^3 := by group
      _ = _ := by rw [nine]; simp
  change x^3*y=y*x^3
  change y*x^3*y⁻¹=x^3 at move
  exact (mul_inv_eq_iff_eq_mul.mp move).symm

def twoMeta (i : Fin 2) : F2 :=
  if i=0 then cubeV^3 else ⁅cubeU,cubeV⁆ / cubeU^3

theorem tag_two_presentation (A : NormalModel 3 2) : HasPresentation A.grp 2 2 := by
  classical
  let f := FreeGroup.lift (pair A.x A.y)
  let N := Subgroup.normalClosure (Set.range twoMeta)
  let q := QuotientGroup.mk' N
  have kills (i : Fin 2) : q (twoMeta i)=1 := (QuotientGroup.eq_one_iff _).mpr
    (Subgroup.subset_normalClosure (Set.mem_range_self _))
  have v3 : (q cubeV)^3=1 := (map_pow q cubeV 3).symm.trans (kills 0)
  have h : ⁅q cubeU,q cubeV⁆ = (q cubeU)^3 := by
    have t := kills 1
    change q (⁅cubeU,cubeV⁆/cubeU^3)=1 at t
    simpa only [map_div,div_eq_one,map_commutatorElement,map_pow] using t
  obtain ⟨hp,hc⟩ := metacyclic_relations (q cubeU) (q cubeV) v3 h
  refine ⟨f,lift_surj A.gen,twoMeta,le_antisymm ?_ ?_⟩
  · apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    have fx : A.x^3=A.z := by simpa using A.fst
    have fxy : ⁅A.x,A.y⁆=A.z := by simpa using A.comm
    change f (twoMeta i)=1
    fin_cases i <;> simp [twoMeta,f,cubeU,cubeV,pair,map_commutatorElement,A.snd,fx,fxy]
  · rw [show f.ker=Subgroup.normalClosure (Set.range (cubeFour 3 2)) from (four_exact A).symm]
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    apply (QuotientGroup.eq_one_iff (N:=N) _).mp
    change q (cubeFour 3 2 i)=1
    fin_cases i <;> simp [cubeFour,cubeWord,map_pow,map_commutatorElement,v3,h,commutatorElement_eq_one_iff_commute,hc,hp]

end Erdos1160Certificate.Cube

-- Source module ProjectiveDefects
namespace Erdos1160Certificate.CentralDefect
open OfficialCount

variable {F : Type} [Group F] {p : ℕ} [Fact p.Prime]
abbrev Cyc (p : ℕ) := Multiplicative (ZMod p)

def scale (u : (ZMod p)ˣ) : Cyc p →* Cyc p where
  toFun x := Multiplicative.ofAdd (u.val * x.toAdd)
  map_one' := by change Multiplicative.ofAdd (_*0) = _; rw [mul_zero]; rfl
  map_mul' x y := by change Multiplicative.ofAdd (_*(x.toAdd+y.toAdd)) = _; rw [mul_add]; rfl

theorem scale_inj (u : (ZMod p)ˣ) : Function.Injective (scale u) := by
  intro x y h
  apply Multiplicative.toAdd.injective
  exact mul_left_cancel₀ u.ne_zero (congrArg Multiplicative.toAdd h)

variable (R : Set F)
def word (A : Realization F (Cyc p) R) : R → ZMod p := fun i => (A.defects i).toAdd

theorem proportional_iso (A B : Realization F (Cyc p) R)
    (u : (ZMod p)ˣ) (hu : u • word R B = word R A) : classOf A.grp = classOf B.grp := by
  apply Quotient.sound
  apply finiteGrp_iso_of_mulEquiv
  apply Classical.choice
  apply same_defects A.eval B.eval A.eval_surj B.eval_surj (A.incl.comp (scale u)) B.incl
    (A.incl_inj.comp (scale_inj u)) B.incl_inj (fun c => A.central _) B.central
    R A.ker_le B.ker_le
  intro w hw
  let i : R := ⟨w,hw⟩
  have he : scale u (B.defects i)=A.defects i := by
    apply Multiplicative.toAdd.injective
    exact congrFun hu i
  exact ⟨B.defects i,(congrArg A.incl he).trans (A.defect_spec i),B.defect_spec i⟩

theorem projective_count [Finite R] :
    (classOf '' (Realization.grp '' {A : Realization F (Cyc p) R | word R A ≠ 0})).ncard ≤
      (p^Nat.card R-1)/(p-1) := by
  classical
  let V := R → ZMod p
  let Space := Projectivization (ZMod p) V
  let realizes (A : Realization F (Cyc p) R) (t : Space) :=
    ∃ h : word R A ≠ 0, Projectivization.mk (ZMod p) (word R A) h=t
  let decode (t : Space) : IsoClass := if h : ∃ A, realizes A t then classOf h.choose.grp
    else classOf (FiniteGrp.of (Multiplicative (ZMod 1)))
  have sub : classOf '' (Realization.grp '' {A : Realization F (Cyc p) R | word R A ≠ 0}) ⊆
      decode '' Set.univ := by
    rintro _ ⟨_,⟨A,hA,rfl⟩,rfl⟩
    let t : Space := Projectivization.mk (ZMod p) _ hA
    have ht : ∃ X, realizes X t := ⟨A,hA,rfl⟩
    refine ⟨t,Set.mem_univ _,?_⟩
    rw [show decode t = classOf ht.choose.grp from dif_pos ht]
    obtain ⟨hne,heq⟩ := ht.choose_spec
    obtain ⟨u,hu⟩ := (Projectivization.mk_eq_mk_iff _ _ _ hne hA).mp heq
    exact proportional_iso R _ _ u hu
  have bound : (decode '' Set.univ).ncard ≤ (Set.univ : Set Space).ncard := Set.ncard_image_le
  apply (Set.ncard_le_ncard sub (Set.finite_univ.image decode)).trans
  apply bound.trans_eq
  rw [Set.ncard_univ, show Nat.card Space = _ from Projectivization.card'' (ZMod p) V]
  simp [V,Nat.card_fun,Nat.card_eq_fintype_card,ZMod.card]

end Erdos1160Certificate.CentralDefect

-- Source module ProjectiveFiber
namespace Erdos1160Certificate.Upper
open OfficialCount CentralDefect

theorem central_projective_fiber {Q : Type} [Group Q] {p d R : ℕ} (hp : p.Prime)
    (pres : HasPresentation Q d R) :
    (centralFrattiniOver Q p).ncard ≤ (p^R-1)/(p-1) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨f,hf,rel,hrel⟩ := pres
  let C := Multiplicative (ZMod p)
  have hc : Nat.card C=p := by
    rw [Nat.card_eq_fintype_card]; exact (Fintype.card_multiplicative (ZMod p)).trans (ZMod.card _)
  let _ : Finite (Set.range rel) := (Set.finite_range rel).to_subtype
  have hsub : centralFrattiniOver Q p ⊆
      classOf '' (Realization.grp '' {A : Realization (FreeGroup (Fin d)) C (Set.range rel) | word (Set.range rel) A ≠ 0}) := by
    rintro _ ⟨X,⟨π,hπ,hpker,hcen,hfrat⟩,rfl⟩
    obtain ⟨x,hx,hcomm⟩ := RankLift.lift_free_surjection_of_epi π hπ hfrat f hf
    let F := FreeGroup.lift x
    let e : C ≃* π.ker := mulEquivOfPrimeCardEq hc hpker
    have hmem (w : Set.range rel) : F w.val ∈ π.ker := by
      change (π.comp F) w.val = 1
      rw [hcomm]
      change w.val ∈ f.ker
      rw [← hrel]
      exact Subgroup.subset_normalClosure w.property
    let A : Realization (FreeGroup (Fin d)) C (Set.range rel) :=
      { grp := X, eval := F, eval_surj := hx, incl := π.ker.subtype.comp e.toMonoidHom,
        incl_inj := Subtype.val_injective.comp e.injective,
        central := fun c => hcen (e c).property,
        ker_le := by
          rw [hrel,←hcomm]
          intro y hy
          change π (F y)=1
          rw [show F y=1 from hy,map_one]
        defects := fun w => e.symm ⟨_,hmem w⟩
        defect_spec := fun w => congrArg Subtype.val (e.apply_symm_apply ⟨_,hmem w⟩) }
    have nonzero : word (Set.range rel) A ≠ 0 := by
      intro zero
      have kills : Subgroup.normalClosure (Set.range rel) ≤ F.ker := by
        apply Subgroup.normalClosure_le_normal
        intro w hw
        let z : Set.range rel := ⟨w,hw⟩
        have hz : A.defects z = 1 := Multiplicative.toAdd.injective (congrFun zero z)
        change A.eval w = 1
        rw [←A.defect_spec z,hz,map_one]
      have trivial : π.ker=⊥ := by
        apply (Subgroup.eq_bot_iff_forall π.ker).mpr
        intro g hg
        obtain ⟨w,rfl⟩ := hx g
        apply kills
        rw [hrel,←hcomm]
        exact hg
      exact hp.ne_one (by simpa only [trivial,Subgroup.card_bot] using hpker.symm)
    exact ⟨A.grp,⟨A,nonzero,rfl⟩,rfl⟩
  have finite : (Set.range (fun A : Realization (FreeGroup (Fin d)) C (Set.range rel) => classOf A.grp)).Finite := by
    -- Each defect vector fixes at most one unmarked class.
    classical
    let T := Realization (FreeGroup (Fin d)) C (Set.range rel)
    let dec (w : Set.range rel → C) : Option IsoClass :=
      if h : ∃ A : T, A.defects=w then some (classOf h.choose.grp) else none
    apply Set.Finite.of_injOn (f:=some) (t:=Set.range dec) _ _ (Set.finite_range dec)
    · rintro _ ⟨A,rfl⟩
      have ex : ∃ B : T, B.defects=A.defects := ⟨A,rfl⟩
      refine ⟨A.defects,?_⟩
      rw [show dec A.defects=some (classOf ex.choose.grp) from dif_pos ex]
      apply congrArg some
      apply proportional_iso _ _ _ 1
      rw [one_smul]
      funext w
      exact congrArg Multiplicative.toAdd (congrFun ex.choose_spec w).symm
    · exact fun _ _ _ _ h => Option.some.inj h
  have sf := finite.subset (show (classOf '' (Realization.grp '' {A : Realization (FreeGroup (Fin d)) C (Set.range rel) | word (Set.range rel) A ≠ 0})) ⊆ _ from by
    rintro _ ⟨_,⟨X,_,rfl⟩,rfl⟩
    exact ⟨X,rfl⟩)
  apply (Set.ncard_le_ncard hsub sf).trans
  apply (projective_count (p:=p) (Set.range rel)).trans
  apply Nat.div_le_div_right
  apply Nat.sub_le_sub_right
  exact Nat.pow_le_pow_right hp.pos (by simpa using (Finite.card_range_le rel))

end Erdos1160Certificate.Upper

-- Source module AbelianCubeTag
namespace Erdos1160Certificate.Cube
open Upper
open scoped commutatorElement

theorem abelian_three_presentation (A : NormalModel 3 1) : HasPresentation A.grp 2 3 := by
  let r : Fin 3 → F2 := ![cubeV^3, ⁅cubeU,cubeV⁆, (cubeU^3)^3]
  let N := Subgroup.normalClosure (Set.range r)
  let q := QuotientGroup.mk' N
  have kill (i) : q (r i) = 1 :=
    (QuotientGroup.eq_one_iff (N:=N) _).mpr (Subgroup.subset_normalClosure (Set.mem_range_self _))
  have hc : Commute (q cubeU) (q cubeV) := by
    have h := kill (1:Fin 3)
    change q ⁅cubeU,cubeV⁆=1 at h
    rw [map_commutatorElement,commutatorElement_eq_one_iff_commute] at h
    exact h
  have eq : N = Subgroup.normalClosure (Set.range (cubeFour 3 1)) := by
    apply le_antisymm
    · apply Subgroup.normalClosure_mono
      rintro _ ⟨i,rfl⟩
      fin_cases i
      · exact ⟨0,by simp [r,cubeFour]⟩
      · exact ⟨1,by simp [r,cubeFour]⟩
      · exact ⟨3,by simp [r,cubeFour,cubeWord]⟩
    · apply Subgroup.normalClosure_le_normal
      rintro _ ⟨i,rfl⟩
      apply (QuotientGroup.eq_one_iff _).mp
      change q (cubeFour 3 1 i) = 1
      fin_cases i
      · exact kill 0
      · simpa [r,cubeFour] using kill (1:Fin 3)
      · simpa [cubeFour,cubeWord, map_commutatorElement,commutatorElement_eq_one_iff_commute] using hc.pow_left 3
      · exact kill 2
  exact ⟨_,lift_surj A.gen,r,eq.trans (four_exact A)⟩

theorem abelian_tag_fiber (A : NormalModel 3 1) : (centralFrattiniOver A.grp 3).ncard ≤ 13 :=
  (central_projective_fiber (by decide) (abelian_three_presentation A)).trans_eq (by decide)

end Erdos1160Certificate.Cube

-- Source module RankArithmetic
namespace Erdos1160Certificate.Upper

open Finset

def rankStepExponent (d i : ℕ) := d*(d+1)/2 + d*(i-d)

def rankExponent (a d : ℕ) := a*d*(a-d)/2

theorem rankExponent_succ (a d : ℕ) (h : d ≤ a) :
    rankExponent (a+1) d = rankExponent a d + rankStepExponent d a := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h
  have heven := Nat.div_mul_cancel (Nat.two_dvd_mul_add_one d)
  have hs : d+b+1-d = b+1 := by omega
  unfold rankExponent rankStepExponent
  rw [hs, Nat.add_sub_cancel_left]
  have heq : (d+b+1)*d*(b+1) = (d+b)*d*b + (d*(d+1)/2+d*b)*2 := by
    nlinarith only [heven]
  rw [heq,Nat.add_mul_div_right _ _ Nat.zero_lt_two]

/-- Induction with a fixed generator rank d; the central lift estimate is only needed
for the finitely many orders strictly below the final exponent a. -/
theorem ranked_count_bound (p d a : ℕ) (C : ℕ → ℕ) (hd : d ≤ a) (base : C d ≤ 1)
    (step : ∀ i, d ≤ i → i < a → C (i+1) ≤ C i * p^(rankStepExponent d i)) :
    C a ≤ p^rankExponent a d := by
  induction a, hd using Nat.le_induction with
  | base => simpa [rankExponent] using base
  | succ a h ih =>
    have old := ih (fun i hi hia => step i hi (by omega))
    rw [rankExponent_succ a d h, pow_add]
    exact (step a h (by omega)).trans (Nat.mul_le_mul_right _ old)

/-- Combine the unique rank-one and full-rank extremes with the interior rank estimates
to recover the explicit fixed-rank bound of Erdős 1160. -/
theorem rank_sum_bound (p a : ℕ) (C : ℕ → ℕ) (ha : 2 ≤ a)
    (one : C 1 ≤ 1) (full : C a ≤ 1)
    (inside : ∀ d, 2 ≤ d → d < a → C d ≤ p^(rankExponent a d)) :
    ∑ d ∈ Icc 1 a, C d ≤ 2 + ∑ d ∈ Ico 2 a, p^(a*d*(a-d)/2) := by
  have hs : Icc 1 a = insert 1 (insert a (Ico 2 a)) := by ext x; simp; omega
  rw [hs, sum_insert (by simp; omega), sum_insert (by simp)]
  have hle : ∑ d ∈ Ico 2 a, C d ≤ ∑ d ∈ Ico 2 a, p^(a*d*(a-d)/2) :=
    sum_le_sum fun d hd => inside d (mem_Ico.mp hd).1 (mem_Ico.mp hd).2
  omega

end Erdos1160Certificate.Upper

-- Source module RankedInduction
namespace Erdos1160Certificate.Upper
open RankStrata

/-- A group of order p^a with Frattini quotient of dimension d has a
presentation on the same d generators through the full central tower. -/
theorem stratum_presentation (p d : ℕ) [Fact p.Prime] (hd : 0<d) (a : ℕ)
    (X : Type) [Group X] [Finite X] (hX : Nat.card X = p^a) (hr : InStratum p d X) :
    HasPresentation X d (rankStepExponent d a) := by
  induction a generalizing X with
  | zero =>
    have := quotient_rank_le hX hr
    omega
  | succ b ih =>
    have hle := quotient_rank_le hX hr
    by_cases eq : d=b+1
    · subst d
      obtain ⟨e⟩ := full_rank_model hX hr
      simpa [rankStepExponent] using presentation_equiv e.symm (elementary_presentation p (b+1))
    · have hdle : d ≤ b := by omega
      have hnb := strict_rank_nontrivial hX hr (by omega)
      obtain ⟨K,kn,hfr,hcen,hcard,hq⟩ := CentralKernel.inside_normal hX (frattini X) hnb
      let _ : K.Normal := kn
      have prev := ih (X ⧸ K) hq (quotient_in_stratum K hfr hr)
      have atLeast : 2 ≤ d*(d+1) := calc
        2 = 1*2 := rfl
        _ ≤ d*(d+1) := Nat.mul_le_mul hd (by omega)
      have pos : 0<rankStepExponent d b := by unfold rankStepExponent; omega
      have step := lift_presentation K hfr hcen hcard pos prev
      have ar : rankStepExponent d (b+1)=rankStepExponent d b+d := by
        unfold rankStepExponent
        rw [show b+1-d=(b-d)+1 by omega]
        simp only [Nat.mul_add,Nat.mul_one,Nat.add_assoc]
      exact ar.symm ▸ step

end Erdos1160Certificate.Upper

-- Source module ProjectiveRank
namespace Erdos1160Certificate.Upper
open OfficialCount

theorem projective_rank_step {p a d R : ℕ} (hp : p.Prime) (hd : d < a+1)
    (pres : ∀ G : FiniteGrp.{0}, Nat.card G = p^a →
      Nat.card (G ⧸ frattini G)=p^d → HasPresentation G d R) :
    (rankClasses p (a+1) d).ncard ≤ (rankClasses p a d).ncard * ((p^R-1)/(p-1)) := by
  classical
  let _ : Finite (rankClasses p a d) := (rankClasses_finite p a d).to_subtype
  let _ := Fintype.ofFinite (rankClasses p a d)
  let fibers (q : rankClasses p a d) := centralFrattiniOver (rankRep q) p
  calc
    _ ≤ (⋃ q, fibers q).ncard := Set.ncard_le_ncard (rank_classes_cover hp hd)
      (Set.finite_iUnion (fun q => centralFrattiniOver_finite (rankRep q) p))
    _ ≤ ∑ q, (fibers q).ncard := Set.ncard_iUnion_le_of_fintype _
    _ ≤ ∑ _ : rankClasses p a d, (p^R-1)/(p-1) := Finset.sum_le_sum fun q _ =>
      central_projective_fiber hp (pres (rankRep q) (rankRep_spec q).1.1 (rankRep_spec q).1.2)
    _ = _ := by simp [← Nat.card_eq_fintype_card]


theorem projective_rank_step_explicit {p a d : ℕ} [hp : Fact p.Prime] (hd : 0<d) (hda : d ≤ a) :
    (rankClasses p (a+1) d).ncard ≤ (rankClasses p a d).ncard *
      ((p^(rankStepExponent d a)-1)/(p-1)) :=
  projective_rank_step hp.out (by omega) (fun G cg rg => stratum_presentation p d hd a G cg rg)

theorem projective_rank_two_81 : (rankClasses 3 4 2).ncard ≤ 363 := by
  have s := projective_rank_step_explicit (p:=3) (a:=3) (d:=2) (by decide) (by decide)
  have c := Cube.cube_rank_two (p:=3) (by decide)
  norm_num [rankStepExponent] at s
  omega

end Erdos1160Certificate.Upper

-- Source module FirstCentralPowers
namespace Erdos1160Certificate.Cube
open Upper OfficialCount
open scoped commutatorElement
variable {G : Type*} [Group G] {p d : ℕ} [Fact p.Prime]

/-- With a central prime kernel and odd p, at most one generator in a
generating tuple needs a nonzero p-th power. -/
theorem normalize_tuple (K : Subgroup G) [K.Normal] (ck : Nat.card K=p)
    (c : K ≤ Subgroup.center G) (odd : Odd p)
    (qp : ∀ z : G ⧸ K, z^p=1) (qc : ∀ a b : G ⧸ K, a*b=b*a)
    (x : Fin (d+1) → G) (surj : Function.Surjective (FreeGroup.lift x)) :
    ∃ y : Fin (d+1) → G, Function.Surjective (FreeGroup.lift y) ∧ ∀ i, i≠0 → y i^p=1 := by
  classical
  by_cases hzero : ∀ i, (x i)^p=1
  · exact ⟨x,surj,fun i _ => hzero i⟩
  push Not at hzero
  obtain ⟨j,hj⟩ := hzero
  let t := Equiv.swap (0:Fin (d+1)) j
  let f := x ∘ t
  have nz : (f 0)^p ≠ 1 := by simpa [f,t] using hj
  have hg : Subgroup.closure (Set.range f)=⊤ := by
    rw [Set.range_comp, t.range_eq_univ, Set.image_univ, ← FreeGroup.range_lift_eq_closure]
    exact MonoidHom.range_eq_top.mpr surj
  let pw := powerMap K odd c (fun z => by rw [← ck]; exact pow_card_eq_one') qp qc
  have ex (i) : ∃ n : ℤ, ((f 0)^p)^n = ((f i)^p)⁻¹ :=
    pow_eq_on_prime_subgroup ck (pw (f 0)).property (K.inv_mem (pw (f i)).property) nz
  choose step hs using ex
  let y (i) := if i=(0:Fin (d+1)) then f 0 else (f 0)^(step i)*f i
  have bg : y 0=f 0 := by simp [y]
  refine ⟨y,?_,?_⟩
  · apply MonoidHom.range_eq_top.mp
    rw [FreeGroup.range_lift_eq_closure]
    let L := Subgroup.closure (Set.range y)
    have hm (i) : y i ∈ L := Subgroup.subset_closure (Set.mem_range_self _)
    have h0 : f 0 ∈ L := bg ▸ hm 0
    apply top_unique
    rw [← hg]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    change f i ∈ L
    by_cases h : i=0
    · simpa only [h] using h0
    · have hmem := L.mul_mem (L.inv_mem (L.zpow_mem h0 (step i))) (hm i)
      simpa only [y, if_neg h, inv_mul_cancel_left] using hmem
  · intro i h
    have ht := congrArg Subtype.val (pw.map_mul ((f 0)^(step i)) (f i))
    rw [map_zpow] at ht
    change ((f 0)^(step i)*f i)^p = ((f 0)^p)^(step i)*(f i)^p at ht
    simpa only [y,if_neg h,hs i,inv_mul_cancel] using ht

/-- Any surjective tuple of d generators in an elementary quotient of
order p^d has the same relation kernel as the standard coordinates. -/
theorem tuple_ker_le {p d : ℕ} [Fact p.Prime] [Finite G]
    {K : Subgroup G} [K.Normal] (qp : ∀ z : G ⧸ K, z^p=1)
    (qc : ∀ a b : G ⧸ K, a*b=b*a) (qsize : Nat.card (G ⧸ K)=p^d)
    (y : Fin d → G) (sy : Function.Surjective (FreeGroup.lift y)) :
    (FreeGroup.lift y).ker ≤ ElementaryPresentation.relationsKernel p d := by
  let f := FreeGroup.lift y
  let q := QuotientGroup.mk' K
  let h := q.comp f
  let N := ElementaryPresentation.relationsKernel p d
  have le : N ≤ h.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨⟨⟨i,j⟩,_⟩,rfl⟩
    change h (if i=j then _ else _) = 1
    split
    · rw [map_pow]; exact qp _
    · rw [map_commutatorElement,commutatorElement_eq_one_iff_commute]; exact qc _ _
  let u := QuotientGroup.lift N h le
  have ss := (QuotientGroup.mk'_surjective K).comp sy
  have su : Function.Surjective u := fun v => by
    obtain ⟨w,hw⟩ := ss v
    exact ⟨QuotientGroup.mk w,hw⟩
  have card : Nat.card (ElementaryPresentation.Free d ⧸ N)=Nat.card (G ⧸ K) := by
    rw [qsize,show N=(ElementaryPresentation.eval p d).ker from ElementaryPresentation.kernel p d,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ (ElementaryPresentation.eval_surjective p d)).toEquiv]
    change Nat.card (Fin d → ZMod p) = _
    simp
  have : Finite (ElementaryPresentation.Free d ⧸ N) := Nat.finite_of_card_ne_zero (card ▸ Nat.card_pos.ne')
  let _ := Fintype.ofFinite (ElementaryPresentation.Free d ⧸ N)
  let _ := Fintype.ofFinite (G ⧸ K)
  have inj := (Finite.injective_iff_surjective_of_equiv (f:=u) (Fintype.equivOfCardEq
    (by simpa only [← Nat.card_eq_fintype_card] using card))).mpr su
  intro w hw
  apply (QuotientGroup.eq_one_iff (N:=N) _).mp
  apply inj
  change h w=u 1
  rw [map_one]
  change q (f w)=1
  rw [show f w=1 from hw,map_one]

end Erdos1160Certificate.Cube

-- Source module FirstCentralCount
namespace Erdos1160Certificate.Cube
open Upper OfficialCount
open scoped commutatorElement

/-- Record just the strict upper-triangle entries, as a triangle one size smaller. -/
private def pack {d : ℕ} (i j : Fin (d+1)) (h : i<j) : TriSlot d :=
  ⟨(⟨i.val,by omega⟩,⟨j.val-1,by omega⟩),by change i.val≤j.val-1; omega⟩

private theorem cyclic_image {G : Type*} [Group G] [Finite G] (K : Subgroup G)
    {p : ℕ} [Fact p.Prime] (ck : Nat.card K=p) (z : G) (zm : z∈K)
    (oz : orderOf z=p) (x : G) (xm : x∈K) :
    ∃ a : C p, cyclicIncl z oz a=x := by
  classical
  let c (k : C p) : K := ⟨cyclicIncl z oz k,K.pow_mem zm _⟩
  have inj : Function.Injective c := fun a b e => cyclicIncl_inj z oz (congrArg Subtype.val e)
  have card : Nat.card (C p)=Nat.card K := by
    rw [ck]; change Nat.card (ZMod p)=p; exact Nat.card_zmod p
  let _ := Fintype.ofFinite K
  let e : C p ≃ K := Fintype.equivOfCardEq (by simpa only [←Nat.card_eq_fintype_card] using card)
  obtain ⟨a,ha⟩ := (Finite.injective_iff_surjective_of_equiv e).mp inj ⟨x,xm⟩
  exact ⟨a,congrArg Subtype.val ha⟩

structure Layer (p d : ℕ) [Fact p.Prime] (tag : Bool × (TriSlot d → C p)) where
  grp : FiniteGrp.{0}
  y : Fin (d+1) → grp
  z : grp
  ord : orderOf z=p
  cen : z∈Subgroup.center grp
  gen : Function.Surjective (FreeGroup.lift y)
  ker_le : (FreeGroup.lift y).ker ≤ ElementaryPresentation.relationsKernel p (d+1)
  powers : ∀ i, (y i)^p=if i=0 ∧ tag.1=true then z else 1
  comm : ∀ i j (h : i<j), cyclicIncl z ord (tag.2 (pack i j h))=⁅y i,y j⁆

private theorem layer_equiv {p d : ℕ} [Fact p.Prime] {tag : Bool × (TriSlot d → C p)}
    (A B : Layer p d tag) : Nonempty (A.grp ≃* B.grp) := by
  apply CentralDefect.same_defects _ _ A.gen B.gen
    (cyclicIncl _ A.ord) (cyclicIncl _ B.ord) (cyclicIncl_inj _ _) (cyclicIncl_inj _ _)
    (fun c => (Subgroup.center A.grp).pow_mem A.cen c.toAdd.val)
    (fun c => (Subgroup.center B.grp).pow_mem B.cen c.toAdd.val)
    (Set.range (ElementaryPresentation.relation p (d+1))) A.ker_le B.ker_le
  rintro _ ⟨⟨⟨i,j⟩,hij⟩,rfl⟩
  change i≤j at hij
  by_cases h : i=j
  · subst j
    by_cases ht : i=0 ∧ tag.1=true
    · refine ⟨Multiplicative.ofAdd 1,?_,?_⟩ <;>
        simp [ElementaryPresentation.relation,cyclicIncl, ZMod.val_one'' (Fact.out : p.Prime).ne_one,A.powers,B.powers,ht]
    · refine ⟨1,?_,?_⟩ <;> simp [ElementaryPresentation.relation,A.powers,B.powers,ht]
  · have lt : i<j := by omega
    exact ⟨tag.2 (pack i j lt),by simpa [ElementaryPresentation.relation,h,map_commutatorElement] using A.comm i j lt,
      by simpa [ElementaryPresentation.relation,h,map_commutatorElement] using B.comm i j lt⟩

theorem layer_exists {p d : ℕ} [Fact p.Prime] (odd : Odd p) (X : FiniteGrp.{0})
    (cx : Nat.card X=p^(d+2)) (rq : Nat.card (X ⧸ frattini X)=p^(d+1)) :
    ∃ tag, ∃ A : Layer p d tag, A.grp = X := by
  classical
  let K := frattini X
  have decomp := K.card_eq_card_quotient_mul_card_subgroup
  have ck : Nat.card K=p := by
    apply Nat.mul_left_cancel (pow_pos (n:=d+1) (Fact.out : p.Prime).pos)
    rw [← rq,← decomp,cx, pow_succ p (d+1),rq]
  have K_ne : K≠⊥ := by
    intro he
    exact (Fact.out : p.Prime).ne_one (by simpa only [he,Subgroup.card_bot] using ck.symm)
  obtain ⟨S,_,sl,cs,ss,_⟩ := CentralKernel.inside_normal (a:=d+1) cx K K_ne
  have sk := Subgroup.eq_of_le_of_card_ge sl (ss ▸ ck.le)
  have cen : K ≤ Subgroup.center X := sk ▸ cs
  have pg : IsPGroup p X := IsPGroup.of_card cx
  obtain ⟨qp,qc⟩ := FrattiniGenerators.elementary_quotient pg
  obtain ⟨r,⟨e⟩,cr,_⟩ := FrattiniLinear.frattini_structure pg
  have eqr : r=d+1 := Nat.pow_right_injective (Fact.out : p.Prime).two_le (cr.symm.trans rq)
  subst r
  let π := e.toMonoidHom.comp (QuotientGroup.mk' K)
  have kπ : π.ker=K := by
    ext x
    change e (QuotientGroup.mk x)=1 ↔ _
    exact (map_eq_one_iff e e.injective).trans (QuotientGroup.eq_one_iff x)
  obtain ⟨x,hx,_⟩ := RankLift.lift_free_surjection_of_epi π
    (e.surjective.comp (QuotientGroup.mk'_surjective K)) (kπ ▸ le_rfl)
    (ElementaryPresentation.eval p (d+1)) (ElementaryPresentation.eval_surjective p (d+1))
  obtain ⟨y,hy,hrest⟩ := normalize_tuple K ck cen odd qp qc x hx
  have ex : ∃ z : X, z∈K ∧ z≠1 ∧ ((y 0)^p=1 ∨ (y 0)^p=z) := by
    by_cases h : (y 0)^p=1
    · have := K.nontrivial_iff_ne_bot.mpr K_ne
      obtain ⟨z,hz⟩ := exists_ne (1:K)
      exact ⟨z.val,z.property,fun he => hz (Subtype.ext he),Or.inl h⟩
    · have hm := (QuotientGroup.eq_one_iff (N:=K) _).mp
        ((QuotientGroup.mk_pow K (y 0) p).trans (qp _))
      exact ⟨(y 0)^p,hm,h,Or.inr rfl⟩
  obtain ⟨z,zm,zn,hz⟩ := ex
  have order : orderOf z=p := by
    have hd := orderOf_dvd_natCard (⟨z,zm⟩ : K)
    rw [← Subgroup.orderOf_coe (⟨z,zm⟩ : K),ck] at hd
    exact ((Nat.dvd_prime (Fact.out : p.Prime)).mp hd).resolve_left (fun h => zn (orderOf_eq_one_iff.mp h))
  have comm_mem (i j : Fin (d+1)) : ⁅y i,y j⁆ ∈ K := by
    apply (QuotientGroup.eq_one_iff (N:=K) _).mp
    change QuotientGroup.mk' K ⁅y i,y j⁆=1
    rw [map_commutatorElement,commutatorElement_eq_one_iff_commute]
    exact qc _ _
  let c (t : TriSlot d) := (cyclic_image K ck z zm order _ (comm_mem t.val.1.castSucc t.val.2.succ)).choose
  let tag := (decide ((y 0)^p≠1),c)
  refine ⟨tag,⟨X,y,z,order,cen zm,hy,tuple_ker_le qp qc rq y hy,?_,?_⟩,rfl⟩
  · intro i
    by_cases hi : i=0
    · subst i; rcases hz with hz|hz <;> simp [tag,hz,zn]
    · simp [hi,hrest i hi]
  · intro i j h
    have lo : (pack i j h).val.1.castSucc = i := by apply Fin.ext; rfl
    have hi : (pack i j h).val.2.succ = j := by apply Fin.ext; change j.val-1+1=j.val; omega
    have eq := (cyclic_image K ck z zm order _ (comm_mem (pack i j h).val.1.castSucc (pack i j h).val.2.succ)).choose_spec
    exact eq.trans (by rw [lo,hi])

theorem first_central_count {p : ℕ} [Fact p.Prime] (odd : Odd p) (d : ℕ) :
    (rankClasses p (d+2) (d+1)).ncard ≤ 2*p^(d*(d+1)/2) := by
  classical
  let T := Bool × (TriSlot d → C p)
  let decode (t : T) : IsoClass := if h : Nonempty (Layer p d t) then classOf h.some.grp
    else classOf (FiniteGrp.of Unit)
  have inc : rankClasses p (d+2) (d+1) ⊆ decode '' Set.univ := by
    rintro _ ⟨X,⟨cx,rq⟩,rfl⟩
    obtain ⟨t,A,rfl⟩ := layer_exists odd X cx rq
    let h : Nonempty (Layer p d t) := ⟨A⟩
    refine ⟨t,Set.mem_univ _,?_⟩
    simp only [decode,dif_pos h]
    exact Quotient.sound (finiteGrp_iso_of_mulEquiv (layer_equiv h.some A).some)
  refine (Set.ncard_le_ncard inc (Set.finite_univ.image _)).trans
    ((Set.ncard_image_le (s:=Set.univ) (f:=decode)).trans ?_)
  change (Set.univ : Set (Bool × (TriSlot d → C p))).ncard ≤ _
  have hc : Nat.card (C p)=p := Nat.card_zmod p
  have hb : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
  have ht : Nat.card (TriSlot d) = d*(d+1)/2 := by rw [Nat.card_eq_fintype_card,card_triSlot]
  simp only [Set.ncard_univ, Nat.card_prod, Nat.card_fun, hc, hb, ht, le_refl]

end Erdos1160Certificate.Cube

-- Source module SquareRecovery
namespace Erdos1160Certificate.SquareRecovery

/-- Vectors over F₂, represented by their coordinate functions. -/
abbrev Vec (n : Nat) := Fin n → Bool

def plus {n : Nat} (x y : Vec n) : Vec n := fun t => x t ^^ y t

def basis {d : Nat} (i : Fin d) : Vec d := fun u => decide (u = i)

def xorSum {α : Type} (f : α → Bool) : List α → Bool
  | [] => false
  | a :: as => f a ^^ xorSum f as

private theorem shuffle (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem sum_plus {α : Type} (xs : List α) (f g : α → Bool) :
    xorSum (fun a => f a ^^ g a) xs = (xorSum f xs ^^ xorSum g xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa only [xorSum, ih] using (shuffle (f x) (g x) (xorSum f xs) (xorSum g xs))

private theorem sum_if_eq {α : Type} [DecidableEq α] (xs : List α)
    (x : α) (f : α → Bool) (h : xs.Nodup) :
    xorSum (fun u => if u = x then f u else false) xs =
      if x ∈ xs then f x else false := by
  induction xs with
  | nil => simp [xorSum]
  | cons a xs ih =>
    obtain ⟨ha, hs⟩ := List.nodup_cons.mp h
    by_cases he : a = x
    · subst a
      simp only [xorSum, ih hs, if_neg ha, Bool.xor_false, List.mem_cons, true_or, if_true]
    · simp only [xorSum, ih hs, if_neg he, Bool.false_xor, List.mem_cons, Ne.symm he, false_or]

def gate (b v : Bool) : Bool := if b then v else false

def pairing {d r : Nat} (c : Fin d → Fin d → Vec r) (x y : Vec d) : Vec r :=
  fun s => xorSum (fun i => gate (x i)
    (xorSum (fun j => gate (y j) (if i ≤ j then c i j s else false))
      (List.finRange d))) (List.finRange d)

theorem pairing_basis {d r : Nat} (c : Fin d → Fin d → Vec r) (i j : Fin d) :
    pairing c (basis i) (basis j) = (fun s => if i ≤ j then c i j s else false) := by
  funext s
  simp only [pairing, gate, basis, decide_eq_true_eq]
  rw [sum_if_eq _ _ _ (List.nodup_finRange _)]
  simp only [List.mem_finRange, if_true]
  rw [sum_if_eq _ _ _ (List.nodup_finRange _)]
  simp

private theorem gate_left (a b v : Bool) :
    gate (a ^^ b) v = (gate a v ^^ gate b v) := by
  cases a <;> cases b <;> cases v <;> decide

private theorem gate_right (a v w : Bool) :
    gate a (v ^^ w) = (gate a v ^^ gate a w) := by
  cases a <;> cases v <;> cases w <;> decide

theorem pairing_left {d r : Nat} (c : Fin d → Fin d → Vec r) (x y z : Vec d) :
    pairing c (plus x y) z = plus (pairing c x z) (pairing c y z) := by
  funext s
  simp only [pairing, plus, gate_left, sum_plus]

theorem pairing_right {d r : Nat} (c : Fin d → Fin d → Vec r) (x y z : Vec d) :
    pairing c x (plus y z) = plus (pairing c x y) (pairing c x z) := by
  funext s
  simp only [pairing, plus, gate_left, sum_plus, gate_right]

/-- The central coordinate of the square of any lift of x. -/
def squareMap {d r : Nat} (c : Fin d → Fin d → Vec r) (x : Vec d) : Vec r :=
  pairing c x x

def mul {d r : Nat} (c : Fin d → Fin d → Vec r)
    (g h : Vec d × Vec r) : Vec d × Vec r :=
  (plus g.1 h.1, plus (plus g.2 h.2) (pairing c g.1 h.1))

theorem lift_square {d r : Nat} (c : Fin d → Fin d → Vec r) (x : Vec d) (w : Vec r) :
    mul c (x,w) (x,w) = (fun _ => false, squareMap c x) := by
  apply Prod.ext
  · funext s; simp [mul, plus]
  · funext s; simp [mul, plus, squareMap]

theorem diagonal {d r : Nat} (c : Fin d → Fin d → Vec r) (i : Fin d) :
    squareMap c (basis i) = c i i := by
  funext s
  simp [squareMap, pairing_basis]

theorem offDiagonal {d r : Nat} (c : Fin d → Fin d → Vec r)
    (i j : Fin d) (h : i < j) :
    plus (plus (squareMap c (plus (basis i) (basis j))) (squareMap c (basis i)))
      (squareMap c (basis j)) = c i j := by
  funext s
  have hij : i ≤ j := Fin.le_of_lt h
  have hji : ¬j ≤ i := by omega
  simp only [squareMap, pairing_left, pairing_right, pairing_basis, plus,
    Fin.le_refl, hij, hji, if_true, if_false]
  cases c i i s <;> cases c i j s <;> cases c j j s <;> rfl

/-- Equality of square maps determines every used coefficient. -/
theorem coefficients_of_square {d r : Nat} {c c' : Fin d → Fin d → Vec r}
    (h : squareMap c = squareMap c') {i j : Fin d} (hij : i ≤ j) :
    c i j = c' i j := by
  by_cases he : i = j
  · subst j
    rw [← diagonal c i, ← diagonal c' i, h]
  · have lt : i < j := by omega
    rw [← offDiagonal c i j lt, ← offDiagonal c' i j lt, h]

end Erdos1160Certificate.SquareRecovery

-- Source module NormalizedOrbit
namespace Erdos1160Certificate.SquareRecovery

def zeroVec (r : Nat) : Vec r := fun _ => false

def Additive {r s : Nat} (B : Vec r → Vec s) : Prop :=
  ∀ x y, B (plus x y) = plus (B x) (B y)

theorem zero_of_additive {r s : Nat} {B : Vec r → Vec s} (h : Additive B) :
    B (zeroVec r) = zeroVec s := by
  have hx := h (zeroVec r) (zeroVec r)
  change B (zeroVec r) = _ at hx
  funext i
  simpa [plus, zeroVec] using congrFun hx i

/-- Keep the specified coordinates. -/
def mask {r : Nat} (xs : List (Fin r)) (x : Vec r) : Vec r :=
  fun i => if i ∈ xs then x i else false

theorem mask_cons {r : Nat} {xs : List (Fin r)} {i : Fin r}
    (h : i ∉ xs) (x : Vec r) : mask (i::xs) x =
      plus (if x i then basis i else zeroVec r) (mask xs x) := by
  funext j
  by_cases e : j = i
  · subst j
    cases hx : x i <;> simp [mask, plus, basis, zeroVec, hx, h]
  · cases x i <;> simp [mask, plus, basis, zeroVec, e]

theorem additive_eq_of_basis {r s : Nat} {B B' : Vec r → Vec s}
    (hb : Additive B) (hb' : Additive B')
    (h : ∀ i, B (basis i) = B' (basis i)) : B = B' := by
  have agree (xs : List (Fin r)) (hx : xs.Nodup) (x : Vec r) :
      B (mask xs x) = B' (mask xs x) := by
    induction xs with
    | nil =>
      change B (zeroVec r) = B' (zeroVec r)
      rw [zero_of_additive hb, zero_of_additive hb']
    | cons i xs ih =>
      obtain ⟨hi, ht⟩ := List.nodup_cons.mp hx
      rw [mask_cons hi, hb, hb', ih ht]
      cases x i <;> simp [h, zero_of_additive hb, zero_of_additive hb']
  funext x
  have hm : mask (List.finRange r) x = x := by
    funext i; simp [mask]
  simpa only [hm] using agree (List.finRange r) (List.nodup_finRange r) x

/-- Probe a square map on the diagonal, or polarize it off the diagonal. -/
def probe {d r : Nat} (q : Vec d → Vec r) (i j : Fin d) : Vec r :=
  if i = j then q (basis i)
  else plus (plus (q (plus (basis i) (basis j))) (q (basis i))) (q (basis j))

theorem probe_square {d r : Nat} (c : Fin d → Fin d → Vec r) {i j : Fin d} (h : i ≤ j) :
    probe (squareMap c) i j = c i j := by
  by_cases e : i = j
  · subst j; simpa [probe] using diagonal c i
  · simpa [probe, e] using offDiagonal c i j (by omega)

theorem probe_comp {d r s : Nat} (q : Vec d → Vec r) {B : Vec r → Vec s}
    (h : Additive B) (i j : Fin d) : probe (B ∘ q) i j = B (probe q i j) := by
  by_cases e : i = j
  · simp [probe, e]
  · simp only [probe, if_neg e, Function.comp_apply]
    rw [h, h]

/-- The chosen slots have the fixed, ordered standard-basis coefficients. -/
def Normalized {d r : Nat} (slot : Fin r → Fin d × Fin d)
    (c : Fin d → Fin d → Vec r) : Prop :=
  ∀ z, c (slot z).1 (slot z).2 = basis z

/-- Both maps go FROM their normalized square data TO the same representative.
The common quotient change A identifies the two transported square maps.
No invertibility assumption on A is needed for this uniqueness lemma. -/
theorem target_change_unique {d r e s : Nat}
    {slot : Fin r → Fin d × Fin d} (hs : ∀ z, (slot z).1 ≤ (slot z).2)
    {c c' : Fin d → Fin d → Vec r}
    (hc : Normalized slot c) (hc' : Normalized slot c')
    (A : Vec d → Vec e) (q : Vec e → Vec s) {B B' : Vec r → Vec s}
    (hb : Additive B) (hb' : Additive B')
    (h1 : ∀ x, B (squareMap c x) = q (A x))
    (h2 : ∀ x, B' (squareMap c' x) = q (A x)) : B = B' := by
  have heq : B ∘ squareMap c = B' ∘ squareMap c' :=
    funext fun x => (h1 x).trans (h2 x).symm
  apply additive_eq_of_basis hb hb'
  intro z
  have h := congrArg (fun u => probe u (slot z).1 (slot z).2) heq
  simpa only [probe_comp _ hb, probe_comp _ hb', probe_square _ (hs z), hc z, hc' z] using h

/-- Injectivity of either common target change yields equality of all entries
on and above the diagonal. Lower-triangle entries are unused by the form. -/
theorem normalized_coefficients_unique {d r e s : Nat}
    {slot : Fin r → Fin d × Fin d} (hs : ∀ z, (slot z).1 ≤ (slot z).2)
    {c c' : Fin d → Fin d → Vec r}
    (hc : Normalized slot c) (hc' : Normalized slot c')
    (A : Vec d → Vec e) (q : Vec e → Vec s) {B B' : Vec r → Vec s}
    (hb : Additive B) (hb' : Additive B')
    (h1 : ∀ x, B (squareMap c x) = q (A x))
    (h2 : ∀ x, B' (squareMap c' x) = q (A x))
    (inj : ∀ x y, B x = B y → x = y) (i j : Fin d) (hij : i ≤ j) :
    c i j = c' i j := by
  have eqB := target_change_unique hs hc hc' A q hb hb' h1 h2
  subst B'
  apply coefficients_of_square _ hij
  exact funext fun x => inj _ _ ((h1 x).trans (h2 x).symm)

end Erdos1160Certificate.SquareRecovery

-- Source module BinaryGroup
namespace Erdos1160

/-- A bilinear map between binary vector spaces in bit-vector coordinates. -/
structure BinaryForm (d r : Nat) where
  eval : BitVec d → BitVec d → BitVec r
  left_add : ∀ x y z, eval (x ^^^ y) z = eval x z ^^^ eval y z
  right_add : ∀ x y z, eval x (y ^^^ z) = eval x y ^^^ eval x z

namespace BinaryForm
variable {d r : Nat} (B : BinaryForm d r)
abbrev Carrier (d r : Nat) := BitVec d × BitVec r

@[simp] theorem left_zero (z : BitVec d) : B.eval (0#d) z = 0 := by
  simpa using B.left_add 0 0 z
@[simp] theorem right_zero (x : BitVec d) : B.eval x (0#d) = 0 := by
  simpa using B.right_add x 0 0

def mul (a b : Carrier d r) : Carrier d r :=
  (a.1 ^^^ b.1, (a.2 ^^^ b.2) ^^^ B.eval a.1 b.1)

def inv (a : Carrier d r) : Carrier d r := (a.1, a.2 ^^^ B.eval a.1 a.1)

theorem mul_assoc (a b c : Carrier d r) :
    B.mul (B.mul a b) c = B.mul a (B.mul b c) := by
  apply Prod.ext
  · exact BitVec.xor_assoc _ _ _
  · simp only [mul, B.left_add, B.right_add]
    ac_rfl

@[simp] theorem one_mul (a : Carrier d r) : B.mul (0,0) a = a := by
  simp [mul]
@[simp] theorem mul_one (a : Carrier d r) : B.mul a (0,0) = a := by
  simp [mul]
@[simp] theorem inv_mul (a : Carrier d r) : B.mul (B.inv a) a = (0,0) := by
  apply Prod.ext
  · exact BitVec.xor_self
  · change ((a.2 ^^^ B.eval a.1 a.1) ^^^ a.2) ^^^ B.eval a.1 a.1 = 0
    calc
      _ = (a.2 ^^^ a.2) ^^^ (B.eval a.1 a.1 ^^^ B.eval a.1 a.1) := by ac_rfl
      _ = 0 := by simp
@[simp] theorem mul_inv (a : Carrier d r) : B.mul a (B.inv a) = (0,0) := by
  simp [inv,mul,← BitVec.xor_assoc]
theorem square (a : Carrier d r) : B.mul a a = (0,B.eval a.1 a.1) := by
  simp [mul]
theorem central (w : BitVec r) (a : Carrier d r) :
    B.mul (0,w) a = B.mul a (0,w) := by simp [mul,BitVec.xor_comm]

/-- Closure of the identity under right multiplication by a square. -/
inductive SquareProduct : Carrier d r → Prop
  | one : SquareProduct (0,0)
  | step {x} (hx : SquareProduct x) (y : Carrier d r) :
      SquareProduct (B.mul x (B.mul y y))

theorem squareProduct_fst {x : Carrier d r} (hx : B.SquareProduct x) : x.1 = 0 := by
  induction hx with
  | one => rfl
  | step hx y ih => simp [mul,ih]

/-- Every multiplicative identity-preserving map transports products of squares. -/
theorem map_squareProduct {d' r' : Nat} (C : BinaryForm d' r')
    (f : Carrier d r → Carrier d' r') (hf1 : f (0,0) = (0,0))
    (hfm : ∀ a b, f (B.mul a b) = C.mul (f a) (f b))
    {x : Carrier d r} (hx : B.SquareProduct x) : C.SquareProduct (f x) := by
  induction hx with
  | one => rw [hf1]; exact .one
  | step hx y ih => rw [hfm,hfm]; exact .step ih (f y)

end BinaryForm
end Erdos1160

-- Source module BinaryIso
namespace Erdos1160.BinaryForm
variable {d r e s : Nat} {B : BinaryForm d r} {C : BinaryForm e s}

structure ProductMap (B : BinaryForm d r) (C : BinaryForm e s) where
  toFun : Carrier d r → Carrier e s
  one : toFun (0,0) = (0,0)
  mul : ∀ a b, toFun (B.mul a b) = C.mul (toFun a) (toFun b)

namespace ProductMap
variable (f : ProductMap B C)
def base (x : BitVec d) : BitVec e := (f.toFun (x,0)).1
def fiber (w : BitVec r) : BitVec s := (f.toFun (0,w)).2

theorem on_fiber (h : ∀ w, B.SquareProduct (0,w)) (w : BitVec r) :
    f.toFun (0,w) = (0,f.fiber w) := by
  apply Prod.ext
  · exact C.squareProduct_fst (B.map_squareProduct C f.toFun f.one f.mul (h w))
  · rfl

theorem first_coord (h : ∀ w, B.SquareProduct (0,w)) (x : BitVec d) (w : BitVec r) :
    (f.toFun (x,w)).1 = f.base x := by
  have split : B.mul (x,0) (0,w) = (x,w) := by simp [BinaryForm.mul]
  rw [← split,f.mul,f.on_fiber h]
  simp [BinaryForm.mul,base]

theorem base_add (h : ∀ w, B.SquareProduct (0,w)) (x y : BitVec d) :
    f.base (x ^^^ y) = f.base x ^^^ f.base y := by
  have eq := congrArg Prod.fst (f.mul (x,0) (y,0))
  simpa only [BinaryForm.mul, BitVec.zero_xor, f.first_coord h] using eq

theorem fiber_add (h : ∀ w, B.SquareProduct (0,w)) (u v : BitVec r) :
    f.fiber (u ^^^ v) = f.fiber u ^^^ f.fiber v := by
  have eq := congrArg Prod.snd (f.mul (0,u) (0,v))
  rw [f.on_fiber h u, f.on_fiber h v] at eq
  simpa [BinaryForm.mul,fiber] using eq

theorem square_relation (x : BitVec d) :
    f.fiber (B.eval x x) = C.eval (f.base x) (f.base x) := by
  have eq := congrArg Prod.snd (f.mul (x,0) (x,0))
  simpa only [B.square,C.square,base,fiber] using eq

theorem base_leftInverse (g : ProductMap C B)
    (hg : ∀ w, C.SquareProduct (0,w)) (hi : ∀ z, g.toFun (f.toFun z) = z)
    (x : BitVec d) : g.base (f.base x) = x := by
  have eq := congrArg Prod.fst (hi (x,0))
  exact (g.first_coord hg (f.toFun (x,0)).1 (f.toFun (x,0)).2).symm.trans eq

theorem fiber_leftInverse (g : ProductMap C B)
    (hb : ∀ w, B.SquareProduct (0,w)) (hi : ∀ z, g.toFun (f.toFun z) = z)
    (w : BitVec r) : g.fiber (f.fiber w) = w := by
  have eq := congrArg Prod.snd (hi (0,w))
  rw [f.on_fiber hb] at eq
  exact eq

end ProductMap
end Erdos1160.BinaryForm

-- Source module TriangularForm
namespace Erdos1160Certificate.TriangularForm

open Erdos1160 SquareRecovery

def unpack {n : Nat} (w : BitVec n) : Vec n := fun i => w.getLsbD i.val

def pack {n : Nat} (v : Vec n) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn v)).cast List.length_ofFn

@[simp] theorem unpack_pack {n : Nat} (v : Vec n) : unpack (pack v) = v := by
  funext i
  have hi : i.val < (List.ofFn v).length := by simp
  simp only [unpack, pack, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_ofFn]

@[simp] theorem pack_unpack {n : Nat} (w : BitVec n) : pack (unpack w) = w := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  exact congrFun (unpack_pack (unpack w)) ⟨i,hi⟩

@[simp] theorem unpack_xor {n : Nat} (x y : BitVec n) :
    unpack (x ^^^ y) = plus (unpack x) (unpack y) := by
  funext i; simp [unpack, plus]

@[simp] theorem pack_plus {n : Nat} (v w : Vec n) :
    pack (plus v w) = pack v ^^^ pack w := by
  rw [← pack_unpack (pack v ^^^ pack w)]
  simp only [unpack_xor, unpack_pack]

/-- The coefficient construction realizes the bilinear form used in the
twisted group product, with the triangular convention on i and j. -/
def form {d r : Nat} (c : Fin d → Fin d → Vec r) : BinaryForm d r where
  eval x y := pack (pairing c (unpack x) (unpack y))
  left_add x y z := by simp [pairing_left]
  right_add x y z := by simp [pairing_right]

theorem square_eval {d r : Nat} (c : Fin d → Fin d → Vec r) (x : Vec d) :
    (form c).eval (pack x) (pack x) = pack (squareMap c x) := by
  simp [form, squareMap]

theorem recover_coefficient {d r : Nat} {c c' : Fin d → Fin d → Vec r}
    (h : ∀ x : BitVec d, (form c).eval x x = (form c').eval x x)
    {i j : Fin d} (hij : i ≤ j) : c i j = c' i j := by
  apply coefficients_of_square _ hij
  funext x
  have e := congrArg unpack (h (pack x))
  simpa only [square_eval, unpack_pack] using e

theorem recover_from_group_squares {d r : Nat} {c c' : Fin d → Fin d → Vec r}
    (h : ∀ x : BitVec d,
      (form c).mul (x,0) (x,0) = (form c').mul (x,0) (x,0))
    {i j : Fin d} (hij : i ≤ j) : c i j = c' i j := by
  apply recover_coefficient _ hij
  intro x
  simpa only [BinaryForm.square] using congrArg Prod.snd (h x)

end Erdos1160Certificate.TriangularForm

-- Source module BasisTag
namespace Erdos1160Certificate.BasisTag

open SquareRecovery TriangularForm

private theorem posWidth {d e : Nat} (k : Fin (d*e)) : 0 < e := by
  cases e with
  | zero => simpa using k.isLt
  | succ n => omega

def row {d e : Nat} (k : Fin (d*e)) : Fin d :=
  ⟨k.val/e, (Nat.div_lt_iff_lt_mul (posWidth k)).mpr k.isLt⟩

def col {d e : Nat} (k : Fin (d*e)) : Fin e :=
  ⟨k.val%e, Nat.mod_lt _ (posWidth k)⟩

def cell {d e : Nat} (i : Fin d) (j : Fin e) : Fin (d*e) :=
  ⟨i.val*e + j.val, calc
    i.val*e + j.val < i.val*e + e := Nat.add_lt_add_left j.isLt _
    _ = (i.val+1)*e := (Nat.succ_mul _ _).symm
    _ ≤ d*e := Nat.mul_le_mul_right _ i.isLt⟩

@[simp] theorem row_cell {d e : Nat} (i : Fin d) (j : Fin e) :
    row (cell i j) = i := by
  apply Fin.ext
  change (i.val*e+j.val)/e = i.val
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.zero_lt_of_lt j.isLt), Nat.div_eq_of_lt j.isLt, Nat.add_zero]

@[simp] theorem col_cell {d e : Nat} (i : Fin d) (j : Fin e) :
    col (cell i j) = j := Fin.ext (Nat.mul_add_mod_of_lt j.isLt)

/-- One stored bit for each coordinate of each basis image. -/
def tag {d e : Nat} (f : Vec d → Vec e) : BitVec (d*e) :=
  pack (fun k => f (basis (row k)) (col k))

@[simp] theorem decode_cell {d e : Nat} (f : Vec d → Vec e) (i : Fin d) (j : Fin e) :
    unpack (tag f) (cell i j) = f (basis i) j := by
  simp [tag]

theorem basis_images_of_tag {d e : Nat} {f g : Vec d → Vec e}
    (h : tag f = tag g) (i : Fin d) : f (basis i) = g (basis i) := by
  funext j
  simpa only [decode_cell] using congrArg (fun w => unpack w (cell i j)) h

theorem additive_tag_injective {d e : Nat} {f g : Vec d → Vec e}
    (hf : Additive f) (hg : Additive g) (h : tag f = tag g) : f = g :=
  additive_eq_of_basis hf hg (basis_images_of_tag h)

/-- The bit-vector version consumes the quotient-change function directly. -/
def wordTag {d e : Nat} (f : BitVec d → BitVec e) : BitVec (d*e) :=
  tag (fun x => unpack (f (pack x)))

theorem word_basis_of_tag {d e : Nat} {f g : BitVec d → BitVec e}
    (h : wordTag f = wordTag g) (i : Fin d) :
    f (pack (basis i)) = g (pack (basis i)) := by
  have hi := basis_images_of_tag (f:=fun x => unpack (f (pack x)))
    (g:=fun x => unpack (g (pack x))) h i
  simpa only [pack_unpack] using congrArg pack hi

theorem word_tag_injective {d e : Nat} {f g : BitVec d → BitVec e}
    (hf : ∀ x y, f (x ^^^ y) = f x ^^^ f y)
    (hg : ∀ x y, g (x ^^^ y) = g x ^^^ g y) (h : wordTag f = wordTag g) : f = g := by
  have eq := additive_tag_injective
    (f:=fun x => unpack (f (pack x))) (g:=fun x => unpack (g (pack x)))
    (fun x y => by simp [hf]) (fun x y => by simp [hg]) h
  funext w
  have out := congrArg pack (congrFun eq (unpack w))
  simpa only [pack_unpack] using out

end Erdos1160Certificate.BasisTag

-- Source module SquareSubgroup
namespace Erdos1160.BinaryForm
variable {d r : Nat} (B : BinaryForm d r)

/-- The additive span of all values of the quadratic square map. -/
inductive SquareSpan : BitVec r → Prop
  | zero : SquareSpan 0
  | addValue {w} (hw : SquareSpan w) (x : BitVec d) :
      SquareSpan (w ^^^ B.eval x x)

theorem span_iff_product (w : BitVec r) : B.SquareSpan w ↔ B.SquareProduct (0,w) := by
  constructor
  · intro h
    induction h with
    | zero => exact .one
    | addValue hw x ih =>
      simpa [B.square,BinaryForm.mul] using SquareProduct.step ih (x,0)
  · intro h
    have gen : ∀ z, B.SquareProduct z → B.SquareSpan z.2 := by
      intro z hz
      induction hz with
      | one => exact .zero
      | step hx y ih =>
        rw [B.square]
        simpa [BinaryForm.mul] using SquareSpan.addValue ih y.1
    exact gen _ h

theorem span_add {x y} (hx : B.SquareSpan x) (hy : B.SquareSpan y) :
    B.SquareSpan (x ^^^ y) := by
  induction hy with
  | zero => simpa using hx
  | addValue h z ih => simpa only [BitVec.xor_assoc] using SquareSpan.addValue ih z

theorem span_value (x : BitVec d) : B.SquareSpan (B.eval x x) := by
  simpa using SquareSpan.addValue (B:=B) .zero x

theorem span_polarization (x y : BitVec d) :
    B.SquareSpan ((B.eval (x ^^^ y) (x ^^^ y) ^^^ B.eval x x) ^^^ B.eval y y) :=
  B.span_add (B.span_add (B.span_value _) (B.span_value _)) (B.span_value _)

theorem product_iff_zero_first (hspan : ∀ w, B.SquareSpan w) (z : Carrier d r) :
    B.SquareProduct z ↔ z.1=0 := by
  constructor
  · exact B.squareProduct_fst
  · obtain ⟨x,w⟩ := z
    intro h
    change x=0 at h
    subst x
    exact (B.span_iff_product w).mp (hspan w)

def prefixValue (w : BitVec r) : Nat → BitVec r
  | 0 => 0
  | k+1 => if w.getLsbD k then prefixValue w k ^^^ BitVec.twoPow r k else prefixValue w k

private theorem prefix_bit (w : BitVec r) (k j : Nat) (hk : k ≤ r) :
    (prefixValue w k).getLsbD j = (if j<k then w.getLsbD j else false) := by
  induction k with
  | zero => simp [prefixValue]
  | succ k ih =>
    have h := ih (by omega)
    have hkr : k<r := by omega
    by_cases eq : k=j
    · subst j
      have h0 : (prefixValue w k).getLsbD k = false := by simpa only [Nat.lt_irrefl, if_false] using h
      rw [prefixValue]
      cases hb : w.getLsbD k <;> simp only [Bool.false_eq_true, if_false, if_true,
        BitVec.getLsbD_xor, BitVec.getLsbD_twoPow, h0, hkr, decide_true, Bool.and_self,
        Bool.false_xor, Nat.lt_succ_self]
    · have hlt : (j<k+1) = (j<k) := propext (by omega)
      cases hb : w.getLsbD k <;> simp [prefixValue,h,hb,eq,hlt,BitVec.getLsbD_twoPow]

theorem span_all_of_basis (h : ∀ j : Fin r, B.SquareSpan (BitVec.twoPow r j.val))
    (w : BitVec r) : B.SquareSpan w := by
  have inside (k : Nat) (hk : k ≤ r) : B.SquareSpan (prefixValue w k) := by
    induction k with
    | zero => exact .zero
    | succ k ih =>
      simp only [prefixValue]
      split
      · exact B.span_add (ih (by omega)) (h ⟨k,by omega⟩)
      · exact ih (by omega)
  have he : prefixValue w r = w := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simpa [hj] using prefix_bit w r j (Nat.le_refl r)
  exact he ▸ inside r (Nat.le_refl r)

end Erdos1160.BinaryForm

-- Source module NormalizedSquares
namespace Erdos1160Certificate.TriangularForm
open Erdos1160 SquareRecovery

theorem pack_basis {r} (j : Fin r) : pack (basis j) = BitVec.twoPow r j.val := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have e := congrFun (unpack_pack (basis j)) ⟨i,hi⟩
  change (pack (basis j)).getLsbD i = decide ((⟨i,hi⟩ : Fin r) = j) at e
  rw [e,BitVec.getLsbD_twoPow]
  simp [j.isLt,Fin.ext_iff,eq_comm]

theorem coefficientInSpan {d r} (c : Fin d → Fin d → Vec r) (i j : Fin d)
    (h : i ≤ j) : (form c).SquareSpan (pack (c i j)) := by
  if eq : i=j then
    subst j
    rw [← diagonal c i,←square_eval]
    exact (form c).span_value _
  else
    have hlt : i<j := by omega
    rw [←offDiagonal c i j hlt,pack_plus,pack_plus,←square_eval,←square_eval,←square_eval,pack_plus]
    exact (form c).span_polarization _ _

theorem normalized_squares {d r} {c : Fin d → Fin d → Vec r}
    {slot : Fin r → Fin d × Fin d} (hs : ∀ z, (slot z).1 ≤ (slot z).2)
    (hc : Normalized slot c) (w : BitVec r) : (form c).SquareProduct (0,w) := by
  apply ((form c).span_iff_product w).mp
  apply (form c).span_all_of_basis
  intro j
  rw [←pack_basis, ← hc j]
  exact coefficientInSpan c _ _ (hs j)

end Erdos1160Certificate.TriangularForm

-- Source module GroupOrbit
namespace Erdos1160Certificate.TriangularForm
open Erdos1160 SquareRecovery
variable {d r e s : Nat}

def change {u v : Nat} (f : BitVec u → BitVec v) (x : Vec u) : Vec v :=
  unpack (f (pack x))

theorem change_additive {u v : Nat} (f : BitVec u → BitVec v)
    (h : ∀ x y, f (x ^^^ y) = f x ^^^ f y) : Additive (change f) := by
  intro x y
  simp [change, h]

/-- For two normalized group codes mapped isomorphically to one reference
group, giving the same base map on the d coordinate vectors is sufficient
to identify all used coefficients. -/
theorem coefficients_of_equal_base_tag {c c' : Fin d → Fin d → Vec r}
    {slot : Fin r → Fin d × Fin d} (hs : ∀ z, (slot z).1 ≤ (slot z).2)
    (hc : Normalized slot c) (hc' : Normalized slot c')
    {C : BinaryForm e s} (f : (form c).ProductMap C) (g : (form c').ProductMap C)
    (hf : ∀ x y, f.toFun x = f.toFun y → x = y)
    (tag : ∀ i, f.base (pack (basis i)) = g.base (pack (basis i)))
    (i j : Fin d) (hij : i ≤ j) : c i j = c' i j := by
  have hsc := normalized_squares hs hc
  have hsg := normalized_squares hs hc'
  have eqA : change f.base = change g.base := by
    apply additive_eq_of_basis (change_additive _ (f.base_add hsc)) (change_additive _ (g.base_add hsg))
    intro k
    exact congrArg unpack (tag k)
  let q := fun y : Vec e => unpack (C.eval (pack y) (pack y))
  have rel {c₁ : Fin d → Fin d → Vec r} (F : (form c₁).ProductMap C) (x : Vec d) :
      change F.fiber (squareMap c₁ x) = q (change F.base x) := by
    have h := congrArg unpack (F.square_relation (pack x))
    simpa only [square_eval,change,q,pack_unpack] using h
  apply normalized_coefficients_unique hs hc hc' (change f.base) q
      (change_additive _ (f.fiber_add hsc)) (change_additive _ (g.fiber_add hsg))
      (rel f) (fun x => eqA ▸ rel g x) _ i j hij
  intro x y h
  have he : f.fiber (pack x) = f.fiber (pack y) := by
    simpa [change] using congrArg pack h
  have hpair : f.toFun (0,pack x) = f.toFun (0,pack y) := by
    rw [f.on_fiber hsc, f.on_fiber hsc, he]
  have ht := congrArg (fun z : BinaryForm.Carrier d r => unpack z.2) (hf _ _ hpair)
  simpa using ht

end Erdos1160Certificate.TriangularForm

-- Source module CountingBridge
namespace BinaryCounting

/-- Coordinates of a binary r-by-(r+s) matrix with a fixed identity block.
The free columns are packed into the bit vector in column-major order. -/
def entry {r s : Nat} (w : BitVec (s*r)) (row : Fin r) :
    (Fin r ⊕ Fin s) → Bool
  | .inl i => decide (row = i)
  | .inr j => w.getLsbD (j.val*r + row.val)

theorem identity_block {r s : Nat} (w : BitVec (s*r)) (i j : Fin r) :
    entry w i (.inl j) = decide (i = j) := rfl

theorem recover_word {r s : Nat} {u v : BitVec (s*r)}
    (same : ∀ i j, entry u i j = entry v i j) : u = v := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro t ht
  have hr : 0 < r := by
    cases r with
    | zero => simp at ht
    | succ r => omega
  let i : Fin r := ⟨t % r, Nat.mod_lt _ hr⟩
  let j : Fin s := ⟨t / r, (Nat.div_lt_iff_lt_mul hr).mpr ht⟩
  have hid : j.val * r + i.val = t := by
    simpa [i, j, Nat.mul_comm, Nat.add_comm] using (Nat.mod_add_div t r)
  simpa [entry, hid] using same i (.inr j)

/-- A finite cover by classes with at most slots possible decodings per
class can contain at most classes*slots different codes. -/
theorem covering_count (codes classes slots : Nat) (decode : Nat → Nat → Nat)
    (cover : ∀ x < codes, ∃ i < classes, ∃ j < slots, decode i j = x) :
    codes ≤ classes*slots := by
  let occupants := fun i => (List.range slots).map (decode i)
  have hlen (xs : List Nat) : (xs.flatMap occupants).length = xs.length*slots := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp [List.flatMap_cons, occupants, ih, Nat.succ_mul, Nat.add_comm]
  have incl : List.range codes ⊆ (List.range classes).flatMap occupants := by
    intro x hx
    obtain ⟨i, hi, j, hj, rfl⟩ := cover x (List.mem_range.mp hx)
    exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
      List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩
  simpa [hlen] using (List.nodup_range.length_le_of_subset incl)

/-- If a normal form for a class and a d-by-d change of coordinates
reconstruct every normalized coefficient matrix, then the classes are
numerous enough to support all the free coefficients. -/
theorem normalized_code_orbit_bound (r s d classes : Nat)
    (restore : Nat → BitVec (d*d) → BitVec (s*r))
    (h : ∀ w : BitVec (s*r), ∃ c < classes, ∃ change : BitVec (d*d),
       ∀ i j, entry (restore c change) i j = entry w i j) :
    2^(s*r) ≤ classes*2^(d*d) := by
  apply covering_count _ _ _ (fun c n => (restore c (BitVec.ofNat (d*d) n)).toNat)
  intro x hx
  obtain ⟨c,hc,change,hchange⟩ := h (BitVec.ofNat (s*r) x)
  refine ⟨c, hc, change.toNat, change.isLt, ?_⟩
  simpa [Nat.mod_eq_of_lt hx] using congrArg BitVec.toNat (recover_word hchange)

theorem class_count_lower (r s d classes : Nat)
    (restore : Nat → BitVec (d*d) → BitVec (s*r))
    (h : ∀ w : BitVec (s*r), ∃ c < classes, ∃ change : BitVec (d*d),
       ∀ i j, entry (restore c change) i j = entry w i j) :
    2^(s*r - d*d) ≤ classes := by
  by_cases hdim : d*d ≤ s*r
  · apply (Nat.mul_le_mul_right_iff (Nat.two_pow_pos (d*d))).mp
    rw [← Nat.pow_add, Nat.sub_add_cancel hdim]
    exact normalized_code_orbit_bound r s d classes restore h
  · obtain ⟨c, hc, _⟩ := h 0
    rw [Nat.sub_eq_zero_of_le (by omega), Nat.pow_zero]
    omega

/-- Reconstruction need not be explicit. It suffices to assign each code a class and
a basis word such that two codes with both tags equal agree in every coefficient. -/
theorem class_count_of_unique_tag (r s d classes : Nat)
    (label : BitVec (s*r) → Fin classes)
    (tag : BitVec (s*r) → BitVec (d*d))
    (unique : ∀ u v, label u = label v → tag u = tag v →
      ∀ i j, entry u i j = entry v i j) :
    2^(s*r - d*d) ≤ classes := by
  classical
  let restore := fun (c : Nat) (a : BitVec (d*d)) =>
    if h : ∃ w, (label w).val=c ∧ tag w=a then Classical.choose h else 0
  apply class_count_lower r s d classes restore
  intro w
  refine ⟨(label w).val, (label w).isLt, tag w, ?_⟩
  have existsWord : ∃ x, (label x).val = (label w).val ∧ tag x = tag w := ⟨w, rfl, rfl⟩
  dsimp only [restore]
  rw [dif_pos existsWord]
  obtain ⟨hlabel, htag⟩ := Classical.choose_spec existsWord
  exact unique _ _ (Fin.ext hlabel) htag

end BinaryCounting

-- Source module BinaryMathlib
namespace Erdos1160.BinaryForm

/-- The group carrier remembers which binary form twists its multiplication. -/
def GroupCarrier {d r : Nat} (_ : BinaryForm d r) := Carrier d r

instance groupCarrierGroup {d r : Nat} (B : BinaryForm d r) : Group (GroupCarrier B) where
  mul := B.mul
  mul_assoc := B.mul_assoc
  one := (0, 0)
  one_mul := B.one_mul
  mul_one := B.mul_one
  inv := B.inv
  inv_mul_cancel := B.inv_mul

end Erdos1160.BinaryForm

-- Source module MulEquivBridge
namespace Erdos1160.BinaryForm

variable {d r e s : ℕ} {B : BinaryForm d r} {C : BinaryForm e s}

/-- The coordinate map obtained by forgetting the inverse of a group isomorphism. -/
def productMapOfMulEquiv (f : B.GroupCarrier ≃* C.GroupCarrier) : ProductMap B C where
  toFun := f
  one := f.map_one
  mul := f.map_mul

@[simp] theorem inverse_productMap_apply (f : B.GroupCarrier ≃* C.GroupCarrier)
    (x : Carrier d r) :
    (productMapOfMulEquiv f.symm).toFun ((productMapOfMulEquiv f).toFun x) = x :=
  f.symm_apply_apply x

@[simp] theorem productMap_inverse_apply (f : B.GroupCarrier ≃* C.GroupCarrier)
    (x : Carrier e s) :
    (productMapOfMulEquiv f).toFun ((productMapOfMulEquiv f.symm).toFun x) = x :=
  f.apply_symm_apply x

theorem equiv_base_leftInverse (f : B.GroupCarrier ≃* C.GroupCarrier)
    (hC : ∀ w, C.SquareProduct (0,w)) :
    Function.LeftInverse (productMapOfMulEquiv f.symm).base (productMapOfMulEquiv f).base :=
  (productMapOfMulEquiv f).base_leftInverse (productMapOfMulEquiv f.symm) hC
    (inverse_productMap_apply f)

theorem equiv_fiber_leftInverse (f : B.GroupCarrier ≃* C.GroupCarrier)
    (hB : ∀ w, B.SquareProduct (0,w)) :
    Function.LeftInverse (productMapOfMulEquiv f.symm).fiber (productMapOfMulEquiv f).fiber :=
  (productMapOfMulEquiv f).fiber_leftInverse (productMapOfMulEquiv f.symm) hB
    (inverse_productMap_apply f)

end Erdos1160.BinaryForm

-- Source module CodeFamily
namespace Erdos1160Certificate.CodeFamily
open Erdos1160 SquareRecovery TriangularForm

abbrev Positions (d : ℕ) := {u : Fin d × Fin d // u.1 ≤ u.2}
abbrev Layout (d r t : ℕ) := (Fin r ⊕ Fin t) ≃ Positions d

variable {d r t : ℕ} (layout : Layout d r t)

def coefficients (word : BitVec (t*r)) (i j : Fin d) : Vec r :=
  fun k => if h : i ≤ j then BinaryCounting.entry word k (layout.symm ⟨(i,j),h⟩) else false

theorem at_position (w : BitVec (t*r)) (col : Fin r ⊕ Fin t) (k : Fin r) :
    coefficients layout w (layout col).val.1 (layout col).val.2 k = BinaryCounting.entry w k col := by
  unfold coefficients
  rw [dif_pos (layout col).property]
  have h : (⟨((layout col).val.1,(layout col).val.2),(layout col).property⟩ : Positions d) =
      layout col := rfl
  simp only [h,Equiv.symm_apply_apply]

def slot (k : Fin r) := (layout (.inl k)).val

theorem normalized (w : BitVec (t*r)) : Normalized (slot layout) (coefficients layout w) := by
  intro z
  funext k
  exact at_position layout w (.inl z) k

theorem recover_entries {u v : BitVec (t*r)}
    (h : ∀ i j : Fin d, i≤j → coefficients layout u i j = coefficients layout v i j)
    (row : Fin r) (col : Fin r ⊕ Fin t) :
    BinaryCounting.entry u row col = BinaryCounting.entry v row col := by
  rw [← at_position layout u col row,← at_position layout v col row]
  exact congrFun (h _ _ (layout col).property) row

theorem words_of_equivalences {u v : BitVec (t*r)} {C : BinaryForm d r}
    (f : (form (coefficients layout u)).GroupCarrier ≃* C.GroupCarrier)
    (g : (form (coefficients layout v)).GroupCarrier ≃* C.GroupCarrier)
    (hbase : ∀ i, (BinaryForm.productMapOfMulEquiv f).base (pack (basis i)) =
                   (BinaryForm.productMapOfMulEquiv g).base (pack (basis i))) :
    u=v := by
  apply BinaryCounting.recover_word
  apply recover_entries layout
  exact coefficients_of_equal_base_tag (fun z => (layout (.inl z)).property)
    (normalized layout u) (normalized layout v)
    (BinaryForm.productMapOfMulEquiv f) (BinaryForm.productMapOfMulEquiv g) f.injective hbase

/-- Any cover of the normalized family by these isomorphism-class
representatives needs at least the stated number of representatives. -/
theorem representative_count (classes : ℕ) (rep : Fin classes → BinaryForm d r)
    (label : BitVec (t*r) → Fin classes)
    (iso : ∀ w, (form (coefficients layout w)).GroupCarrier ≃* (rep (label w)).GroupCarrier) :
    2^(t*r-d*d) ≤ classes := by
  let tag := fun w => BasisTag.wordTag (BinaryForm.productMapOfMulEquiv (iso w)).base
  apply BinaryCounting.class_count_of_unique_tag r t d classes label tag
  intro u v hl ht
  have compare {k l : Fin classes} (he : k=l)
      (f : (form (coefficients layout u)).GroupCarrier ≃* (rep k).GroupCarrier)
      (g : (form (coefficients layout v)).GroupCarrier ≃* (rep l).GroupCarrier)
      (eqtag : BasisTag.wordTag (BinaryForm.productMapOfMulEquiv f).base =
               BasisTag.wordTag (BinaryForm.productMapOfMulEquiv g).base) : u=v := by
    subst l
    exact words_of_equivalences layout f g (BasisTag.word_basis_of_tag eqtag)
  have hv := compare hl (iso u) (iso v) ht
  subst v
  intro _ _
  rfl

end Erdos1160Certificate.CodeFamily

-- Source module SquareMapLower
namespace Erdos1160Certificate
open Erdos1160 TriangularForm CodeFamily OfficialCount

private def bitsEquivFin (n : ℕ) : BitVec n ≃ Fin (2^n) where
  toFun := BitVec.toFin
  invFun := BitVec.ofFin
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private local instance bitsFinite (n : ℕ) : Finite (BitVec n) :=
  Finite.of_equiv (Fin (2^n)) (bitsEquivFin n).symm

private local instance groupFinite {d r : ℕ} (B : BinaryForm d r) :
    Finite B.GroupCarrier := by
  change Finite (BitVec d × BitVec r)
  infer_instance

private theorem groupCard {d r : ℕ} (B : BinaryForm d r) : Nat.card B.GroupCarrier = 2^(d+r) := by
  change Nat.card (BitVec d × BitVec r) = _
  rw [Nat.card_prod, Nat.card_congr (bitsEquivFin d), Nat.card_congr (bitsEquivFin r)]
  simp [Nat.pow_add]

/-- The right hand side is the explicit definition of the official finite-group count. -/
theorem normalized_square_lower (d r t : ℕ) (h : r+t=d*(d+1)/2) :
    2^(t*r-d*d) ≤ (classesOfOrder (2^(d+r))).ncard := by
  classical
  let layout := triangularSlotEquiv d r t h
  let family := fun w : BitVec (t*r) => form (coefficients layout w)
  let F := fun w : BitVec (t*r) => FiniteGrp.of (family w).GroupCarrier
  have orbitBound : 2^(t*r-d*d) ≤ (familyClasses F).ncard := by
    apply representative_count layout _ (fun j => family (representative F j)) (label F)
    intro w
    exact toRepresentative F w
  exact orbitBound.trans (family_count_le F _ (fun w => groupCard (family w)))

end Erdos1160Certificate

-- Source module SharpBinaryCoordinates
namespace Erdos1160Certificate.SharpBinary
open Erdos1160 SquareRecovery TriangularForm

abbrev F2 := ZMod 2
abbrev V (n : ℕ) := Fin n → F2

def toBool (x : F2) : Bool := decide (x=1)
def toF2 (b : Bool) : F2 := if b then 1 else 0

@[simp] lemma toBool_toF2 (b : Bool) : toBool (toF2 b) = b := by cases b <;> decide
@[simp] lemma toF2_toBool (x : F2) : toF2 (toBool x) = x := by
  have h : x = 0 ∨ x = 1 := by fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl
  rcases h with rfl|rfl <;> decide
@[simp] lemma toBool_add (x y : F2) : toBool (x+y) = (toBool x ^^ toBool y) := by
  fin_cases x <;> fin_cases y <;> decide

def vectorWord (n : ℕ) : V n ≃ BitVec n where
  toFun x := pack (fun i => toBool (x i))
  invFun w i := toF2 (unpack w i)
  left_inv x := by funext i; simp
  right_inv w := by simp

@[simp] theorem vectorWord_add {n : ℕ} (x y : V n) :
    vectorWord n (x+y) = vectorWord n x ^^^ vectorWord n y := by
  change pack (fun i => toBool (x i + y i)) = _
  rw [show (fun i => toBool (x i+y i)) = plus (fun i => toBool (x i)) (fun i => toBool (y i)) by
    funext i; exact toBool_add _ _, pack_plus]
  rfl

@[simp] theorem vectorWord_zero (n : ℕ) : vectorWord n 0 = 0 := by
  have h := vectorWord_add (0 : V n) 0
  simpa using h

@[simp] theorem vectorWord_symm_xor {n : ℕ} (x y : BitVec n) :
    (vectorWord n).symm (x ^^^ y) = (vectorWord n).symm x + (vectorWord n).symm y := by
  apply (vectorWord n).injective
  simp

noncomputable def wordAut {n : ℕ} (f : BitVec n → BitVec n) (hb : Function.Bijective f)
    (ha : ∀ x y, f (x ^^^ y) = f x ^^^ f y) : V n ≃+ V n where
  toEquiv := (vectorWord n).trans ((Equiv.ofBijective f hb).trans (vectorWord n).symm)
  map_add' x y := by
    change (vectorWord n).symm (f (vectorWord n (x+y))) =
      (vectorWord n).symm (f (vectorWord n x)) + (vectorWord n).symm (f (vectorWord n y))
    rw [vectorWord_add, ha,vectorWord_symm_xor]

theorem wordAut_recovers {n : ℕ} (f : BitVec n → BitVec n) (hb ha) (x : BitVec n) :
    vectorWord n (wordAut f hb ha ((vectorWord n).symm x)) = f x := by
  change vectorWord n ((vectorWord n).symm (f (vectorWord n ((vectorWord n).symm x)))) = _
  simp

theorem cardAddAut (n : ℕ) :
    Nat.card (V n ≃+ V n) = ∏ i : Fin n, (2^n - 2^i.val) := by
  let b := Pi.basisFun F2 (Fin n)
  let e : (V n ≃+ V n) ≃ Matrix.GeneralLinearGroup (Fin n) F2 :=
    (FrattiniLinear.addAutEquivLinear 2 (V n)).trans
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv F2 (V n)).symm.toEquiv.trans
        (Matrix.GeneralLinearGroup.toLin' b).symm.toEquiv)
  rw [Nat.card_congr e]
  simpa [F2,ZMod.card] using Matrix.card_GL_field (𝔽:=F2) n

end Erdos1160Certificate.SharpBinary

-- Source module SharpBinaryMatrices
namespace Erdos1160Certificate.SharpBinary
open Erdos1160 SquareRecovery TriangularForm

abbrev Good (d r : ℕ) := {A : Matrix (Fin r) (TriSlot d) F2 // LinearIndependent F2 A.row}

def coeff {d r : ℕ} (A : Good d r) (i j : Fin d) : Vec r :=
  fun k => if h : i≤j then toBool (A.val k ⟨(i,j),h⟩) else false

theorem columns_span {d r} (A : Good d r) :
    Submodule.span F2 (Set.range A.val.col) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [← Matrix.rank_eq_finrank_span_cols,A.property.rank_matrix]
  simp

theorem squares_full {d r} (A : Good d r) (w : BitVec r) :
    (form (coeff A)).SquareProduct (0,w) := by
  let B := form (coeff A)
  let W : Submodule F2 (V r) := {
    carrier := {x | B.SquareSpan (vectorWord r x)}
    zero_mem' := by simpa only [Set.mem_ofPred_eq, vectorWord_zero] using (BinaryForm.SquareSpan.zero (B:=B))
    add_mem' := fun hx hy => by simpa only [Set.mem_ofPred_eq, vectorWord_add] using B.span_add hx hy
    smul_mem' := by
      intro a x hx
      have ha : a=0 ∨ a=1 := by fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl
      rcases ha with rfl|rfl
      · simp only [zero_smul,Set.mem_ofPred_eq,vectorWord_zero]
        exact .zero
      · simpa only [one_smul] using hx }
  have incl : Submodule.span F2 (Set.range A.val.col) ≤ W := by
    apply Submodule.span_le.mpr
    rintro x ⟨⟨⟨i,j⟩,hij⟩,rfl⟩
    change B.SquareSpan (pack (fun k => toBool (A.val k ⟨(i,j),hij⟩)))
    have eq : coeff A i j = (fun k => toBool (A.val k ⟨(i,j),hij⟩)) := by
      funext k; simp only [coeff,dif_pos hij]
    rw [←eq]
    exact coefficientInSpan (coeff A) i j hij
  rw [columns_span] at incl
  have hit : (vectorWord r).symm w ∈ W := incl Submodule.mem_top
  change B.SquareSpan (vectorWord r ((vectorWord r).symm w)) at hit
  rw [Equiv.apply_symm_apply] at hit
  exact (B.span_iff_product w).mp hit

theorem good_card (d r : ℕ) (hr : r ≤ d*(d+1)/2) :
    Nat.card (Good d r) = ∏ i : Fin r, (2^(d*(d+1)/2) - 2^i.val) := by
  have rank : Module.finrank F2 (TriSlot d → F2) = d*(d+1)/2 := by
    rw [Module.finrank_fintype_fun_eq_card, card_triSlot]
  have h := card_linearIndependent (K:=F2) (V:=TriSlot d → F2) (k:=r) (rank ▸ hr)
  let e : Good d r ≃ {s : Fin r → (TriSlot d → F2) // LinearIndependent F2 s} := {
    toFun A := ⟨A.val.row,A.property⟩
    invFun s := ⟨Matrix.of s.val,s.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [Nat.card_congr e]
  simpa only [F2, ZMod.card, rank] using h

end Erdos1160Certificate.SharpBinary

-- Source module SharpSquareLower
namespace Erdos1160Certificate.SharpBinary
open Erdos1160 SquareRecovery TriangularForm OfficialCount

private def bitFin (n : ℕ) : BitVec n ≃ Fin (2^n) where
  toFun := BitVec.toFin
  invFun := BitVec.ofFin
  left_inv _ := rfl
  right_inv _ := rfl

private local instance wordFinite (n : ℕ) : Finite (BitVec n) := Finite.of_equiv _ (bitFin n).symm
private local instance grpFinite {d r} (B : BinaryForm d r) : Finite B.GroupCarrier := by
  change Finite (BitVec d × BitVec r)
  infer_instance

def family {d r} (A : Good d r) := FiniteGrp.of (form (coeff A)).GroupCarrier

theorem family_card {d r} (A : Good d r) : Nat.card (family A) = 2^(d+r) := by
  change Nat.card (BitVec d × BitVec r) = _
  rw [Nat.card_prod, Nat.card_congr (bitFin d), Nat.card_congr (bitFin r)]
  simp [Nat.pow_add]

noncomputable def baseChange {d r} {A C : Good d r} (e : family A ≃* family C) : V d ≃+ V d :=
  let f := BinaryForm.productMapOfMulEquiv (B:=form (coeff A)) (C:=form (coeff C)) e
  let inj := (BinaryForm.equiv_base_leftInverse e (squares_full C)).injective
  wordAut f.base ⟨inj, Finite.surjective_of_injective inj⟩ (f.base_add (squares_full A))

noncomputable def fiberChange {d r} {A C : Good d r} (e : family A ≃* family C) : V r ≃+ V r :=
  let f := BinaryForm.productMapOfMulEquiv (B:=form (coeff A)) (C:=form (coeff C)) e
  let inj := (BinaryForm.equiv_fiber_leftInverse e (squares_full A)).injective
  wordAut f.fiber ⟨inj, Finite.surjective_of_injective inj⟩ (f.fiber_add (squares_full A))

theorem equal_code {d r} {A B C : Good d r} (e : family A ≃* family C) (e' : family B ≃* family C)
    (hb : baseChange e = baseChange e') (hf : fiberChange e = fiberChange e') : A=B := by
  let f := BinaryForm.productMapOfMulEquiv (B:=form (coeff A)) (C:=form (coeff C)) e
  let g := BinaryForm.productMapOfMulEquiv (B:=form (coeff B)) (C:=form (coeff C)) e'
  have hab (x : BitVec d) : f.base x = g.base x := by
    have he := congrArg (fun (u : V d ≃+ V d) => vectorWord d (u ((vectorWord d).symm x))) hb
    change vectorWord d ((vectorWord d).symm (f.base (vectorWord d ((vectorWord d).symm x)))) =
      vectorWord d ((vectorWord d).symm (g.base (vectorWord d ((vectorWord d).symm x)))) at he
    simpa only [Equiv.apply_symm_apply] using he
  have haf (x : BitVec r) : f.fiber x = g.fiber x := by
    have he := congrArg (fun (u : V r ≃+ V r) => vectorWord r (u ((vectorWord r).symm x))) hf
    change vectorWord r ((vectorWord r).symm (f.fiber (vectorWord r ((vectorWord r).symm x)))) =
      vectorWord r ((vectorWord r).symm (g.fiber (vectorWord r ((vectorWord r).symm x)))) at he
    simpa only [Equiv.apply_symm_apply] using he
  have sq (x : BitVec d) : (form (coeff A)).eval x x = (form (coeff B)).eval x x := by
    apply (BinaryForm.equiv_fiber_leftInverse e' (squares_full B)).injective
    exact ((haf _).symm.trans (f.square_relation x)).trans
      ((congrArg (fun t => (form (coeff C)).eval t t) (hab x)).trans (g.square_relation x).symm)
  apply Subtype.ext
  ext k t
  obtain ⟨⟨i,j⟩,hij⟩ := t
  have eq := congrFun (recover_coefficient sq hij) k
  have h := congrArg toF2 eq
  simpa only [coeff, dif_pos hij, toF2_toBool] using h

/-- Sharp finite-orbit inequality: all surjective coefficient arrays are
counted, and only invertible basis changes at source and target are charged. -/
theorem sharp_orbit_bound (d r : ℕ) (hr : r ≤ d*(d+1)/2) :
    (∏ i : Fin r, (2^(d*(d+1)/2) - 2^i.val)) ≤
      (classesOfOrder (2^(d+r))).ncard *
      ((∏ i : Fin d, (2^d - 2^i.val)) * (∏ i : Fin r, (2^r - 2^i.val))) := by
  classical
  let F := family (d:=d) (r:=r)
  let C := (familyClasses F).ncard
  let rep := representative F
  let tag := fun A : Good d r =>
    (label F A,baseChange (toRepresentative F A),fiberChange (toRepresentative F A))
  have inj : Function.Injective tag := by
    intro A B eq
    have lab := congrArg Prod.fst eq
    have eqb := congrArg (fun x => x.2.1) eq
    have eqf := congrArg (fun x => x.2.2) eq
    have compare {k l : Fin C} (hl : k=l) (f : family A ≃* family (rep k)) (g : family B ≃* family (rep l))
        (h1 : baseChange f=baseChange g) (h2 : fiberChange f=fiberChange g) : A=B := by
      subst l
      exact equal_code f g h1 h2
    exact compare lab (toRepresentative F A) (toRepresentative F B) eqb eqf
  have h := Nat.card_le_card_of_injective tag inj
  rw [good_card d r hr, Nat.card_prod, Nat.card_prod, cardAddAut d, cardAddAut r, Nat.card_fin] at h
  exact h.trans (Nat.mul_le_mul_right _ (family_count_le F _ family_card))

end Erdos1160Certificate.SharpBinary

-- Source module SharpNumerals
namespace Erdos1160Certificate.SharpBinary
open OfficialCount

theorem lower128 : 315 ≤ (classesOfOrder 128).ncard := by
  have h := sharp_orbit_bound 4 3 (by decide)
  norm_num [Fin.prod_univ_succ] at h
  omega

theorem lower256 : 20940 ≤ (classesOfOrder 256).ncard := by
  have h := sharp_orbit_bound 5 3 (by decide)
  norm_num [Fin.prod_univ_succ] at h
  omega

theorem lower1024 : 47595212443 ≤ (classesOfOrder 1024).ncard := by
  have h := sharp_orbit_bound 6 4 (by decide)
  norm_num [Fin.prod_univ_succ] at h
  omega

end Erdos1160Certificate.SharpBinary

-- Source module Order729Projective
namespace Erdos1160Certificate.Upper
open OfficialCount

theorem rank_le_total (p a d : ℕ) :
    (rankClasses p a d).ncard ≤ (classesOfOrder (p^a)).ncard := by
  apply Set.ncard_le_ncard _ (finite_groups_of_order _)
  rintro _ ⟨G,⟨h,_⟩,rfl⟩
  exact ⟨G,h,rfl⟩

theorem order729_of_short_order81 (h81 : (classesOfOrder 81).ncard ≤ 15) :
    (classesOfOrder 729).ncard ≤ (classesOfOrder 1024).ncard := by
  let C a d := (rankClasses 3 a d).ncard
  have h (a d : ℕ) (hd : 0<d) (hda : d≤a) :
      C (a+1) d ≤ C a d * ((3^(rankStepExponent d a)-1)/(3-1)) :=
    projective_rank_step_explicit hd hda
  have c42 : C 4 2 ≤ 15 := (rank_le_total 3 4 2).trans h81
  have c43 : C 4 3 ≤ 15 := (rank_le_total 3 4 3).trans h81
  have c52 := h 4 2 (by decide) (by decide)
  have c62 := h 5 2 (by decide) (by decide)
  have c53 := h 4 3 (by decide) (by decide)
  have c63 := h 5 3 (by decide) (by decide)
  have c54 : C 5 4 ≤ 2*3^6 := Cube.first_central_count (p:=3) (by decide) 3
  have c64 := h 5 4 (by decide) (by decide)
  have c65 : C 6 5 ≤ 2*3^10 := Cube.first_central_count (p:=3) (by decide) 4
  have c61 : C 6 1 ≤ 1 := rank_one_count (p:=3) 6
  have c66 : C 6 6 ≤ 1 := rank_full_count (p:=3) 6
  have sum := all_classes_le_rank_sum (p:=3) (a:=6) (by decide)
  change _ ≤ ∑ d ∈ Finset.Icc 1 6, C 6 d at sum
  rw [show Finset.Icc 1 6 = ({1,2,3,4,5,6} : Finset ℕ) by decide] at sum
  simp at sum
  norm_num [rankStepExponent] at c52 c62 c53 c63 c54 c64 c65 sum
  have lo := SharpBinary.lower1024
  omega

end Erdos1160Certificate.Upper

-- Source module DisjointRanks
namespace Erdos1160Certificate.Upper
open OfficialCount

theorem frattini_index_congr {G H : Type} [Group G] [Group H] (e : G ≃* H) :
    Nat.card (G ⧸ frattini G) = Nat.card (H ⧸ frattini H) := by
  have he : (frattini G).map e.toMonoidHom = frattini H := by
    apply le_antisymm
    · exact Subgroup.map_le_iff_le_comap.mpr (frattini_le_comap_frattini_of_surjective e.surjective)
    · intro h hh
      exact ⟨e.symm h,frattini_le_comap_frattini_of_surjective (φ:=e.symm.toMonoidHom) e.symm.surjective hh,e.apply_symm_apply h⟩
  rw [← Subgroup.index_eq_card,← Subgroup.index_eq_card,← he]
  exact ((frattini G).index_map_equiv e).symm

theorem disjoint_ranks {p a d e : ℕ} (hp : p.Prime) (hne : d≠e) :
    Disjoint (rankClasses p a d) (rankClasses p a e) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨G,⟨_,hg⟩,rfl⟩ ⟨H,⟨_,hh⟩,eq⟩
  obtain ⟨iso⟩ := class_eq_iff.mp eq
  exact hne ((Nat.pow_right_inj hp.one_lt).mp (hg.symm.trans ((frattini_index_congr iso).symm.trans hh)))

theorem rank_sum_le_all {p a : ℕ} (hp : p.Prime) (D : Finset ℕ) :
    ∑ d ∈ D, (rankClasses p a d).ncard ≤ (classesOfOrder (p^a)).ncard := by
  classical
  let U (d : D) := rankClasses p a d.val
  have uni : (⋃ d : D, U d) ⊆ classesOfOrder (p^a) := by
    intro x hx
    obtain ⟨d,G,⟨hc,_⟩,rfl⟩ := Set.mem_iUnion.mp hx
    exact ⟨G,hc,rfl⟩
  have dis : ∀ i j : D, i≠j → Disjoint (U i) (U j) :=
    fun _ _ h => disjoint_ranks hp (fun hv => h (Subtype.ext hv))
  have he := Set.ncard_iUnion_of_finite (fun d : D => rankClasses_finite p a d.val) (fun _ _ h => dis _ _ h)
  rw [finsum_eq_sum_of_fintype] at he
  calc
    _ = ∑ d : D, (U d).ncard := (Finset.sum_coe_sort D _).symm
    _ = (⋃ d : D, U d).ncard := he.symm
    _ ≤ _ := Set.ncard_le_ncard uni (finite_groups_of_order _)

end Erdos1160Certificate.Upper

-- Source module Order243Projective
namespace Erdos1160Certificate.Upper
open OfficialCount

theorem order243_from_presentations (h81 : (classesOfOrder 81).ncard ≤ 15)
    (pres : ∀ G : FiniteGrp.{0}, Nat.card G=3^4 → Nat.card (G ⧸ frattini G)=3^3 →
      HasPresentation G 3 7) :
    (classesOfOrder 243).ncard ≤ (classesOfOrder 256).ncard := by
  let C a d := (rankClasses 3 a d).ncard
  have h : C 4 2 + C 4 3 ≤ 15 := by
    have h0 := (rank_sum_le_all (a:=4) (by decide : Nat.Prime 3) ({2,3} : Finset ℕ)).trans h81
    simpa [C] using h0
  have r2 : C 5 2 ≤ C 4 2 * ((3^6-1)/(3-1)) := projective_rank_step (by decide)
    (by decide) (Cube.rank_two_fourth_presentation (p:=3) (by decide))
  have r3 : C 5 3 ≤ C 4 3 * ((3^7-1)/(3-1)) := projective_rank_step (by decide) (by decide) pres
  have r4 : C 5 4 ≤ 2*3^6 := Cube.first_central_count (p:=3) (by decide) 3
  have r1 : C 5 1 ≤ 1 := rank_one_count (p:=3) 5
  have r5 : C 5 5 ≤ 1 := rank_full_count (p:=3) 5
  have sum := all_classes_le_rank_sum (p:=3) (a:=5) (by decide)
  change _ ≤ ∑ d ∈ Finset.Icc 1 5, C 5 d at sum
  rw [show Finset.Icc 1 5 = ({1,2,3,4,5} : Finset ℕ) by decide] at sum
  simp at sum
  norm_num at r2 r3 r4 sum
  have lo := SharpBinary.lower256
  omega

end Erdos1160Certificate.Upper

-- Source module TripleRelations
namespace Erdos1160Certificate.Cube
open Upper
open scoped commutatorElement

/-- Centrality at the first two generators forces centrality at the third
when each of its conjugation errors is a power of their commutator. -/
theorem third_commutes {Q : Type*} [Group Q] (a b c : Q) (u v : ℤ)
    (ha : Commute ⁅a,b⁆ a) (hb : Commute ⁅a,b⁆ b)
    (hac : ⁅a,c⁆ = ⁅a,b⁆^u) (hbc : ⁅b,c⁆=⁅a,b⁆^v) : Commute ⁅a,b⁆ c := by
  let w := ⁅a,b⁆
  have conja : MulAut.conj c a = (w^u)⁻¹*a := by
    rw [← show ⁅a,c⁆=w^u from hac]; simp [MulAut.conj_apply,commutatorElement_def,mul_assoc]
  have conjb : MulAut.conj c b = (w^v)⁻¹*b := by
    rw [← show ⁅b,c⁆=w^v from hbc]; simp [MulAut.conj_apply,commutatorElement_def,mul_assoc]
  let U := (w^u)⁻¹
  let V := (w^v)⁻¹
  have uv : Commute U V := (((Commute.refl w).zpow_left u).zpow_right v).inv_left.inv_right
  have ub : Commute U b := (hb.zpow_left u).inv_left
  have va : Commute V a := (ha.zpow_left v).inv_left
  have uw : Commute U w := ((Commute.refl w).zpow_left u).inv_left
  have vw : Commute V w := ((Commute.refl w).zpow_left v).inv_left
  have inner : ⁅a,V*b⁆=w := by
    rw [commutatorElement_mul_right_eq_mul_conj,commutatorElement_eq_one_iff_commute.mpr va.symm]
    simpa [w,mul_assoc] using vw.mul_inv_cancel
  have val : MulAut.conj c w=w := calc
    MulAut.conj c w = ⁅U*a,V*b⁆ := by dsimp only [w]; rw [map_commutatorElement,conja,conjb]
    _ = _ := by
      rw [commutatorElement_mul_left_eq_conj_mul,inner,commutatorElement_eq_one_iff_commute.mpr (uv.mul_right ub)]
      simp [uw.mul_inv_cancel]
  change w*c=c*w
  simpa only [MulAut.conj_apply,mul_assoc,inv_mul_cancel,mul_one] using (congrArg (· * c) val).symm

end Erdos1160Certificate.Cube

-- Source module SevenRelators
namespace Erdos1160Certificate.Cube
open Upper
open scoped commutatorElement

abbrev F3 := FreeGroup (Fin 3)
private abbrev A : F3 := FreeGroup.of 0
private abbrev B : F3 := FreeGroup.of 1
private abbrev Cc : F3 := FreeGroup.of 2
private abbrev W : F3 := ⁅A,B⁆

private def nonabelR (p : ℕ) (a b c u v : ℤ) (i : Fin 7) : F3 :=
  if i=0 then A^p/W^a else if i=1 then B^p/W^b else if i=2 then Cc^p/W^c
  else if i=3 then ⁅A,Cc⁆/W^u else if i=4 then ⁅B,Cc⁆/W^v
  else if i=5 then ⁅W,A⁆ else ⁅W,B⁆

private theorem central_three {D : Type*} [Group D] (q : F3 →* D) (hq : Function.Surjective q)
    (w : D) (ha : Commute w (q A)) (hb : Commute w (q B)) (hc : Commute w (q Cc)) :
    w ∈ Subgroup.center _ := by
  apply Subgroup.mem_center_iff.mpr
  intro g
  obtain ⟨z,rfl⟩ := hq g
  let T := Subgroup.centralizer ({w} : Set D)
  have le : Subgroup.closure (Set.range (FreeGroup.of : Fin 3 → F3)) ≤ T.comap q := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ (rfl : _ = _)
    fin_cases i <;> assumption
  rw [FreeGroup.closure_range_of] at le
  exact (Subgroup.mem_centralizer_iff.mp (le (Subgroup.mem_top z)) _ (Set.mem_singleton _)).symm

/-- Identifying a central cyclic kernel by its order. -/
private theorem only_kernel {D : Type} [Group D] {p : ℕ} (f : F3 →* D)
    (N : Subgroup F3) [N.Normal] (nf : N ≤ f.ker) (w : F3) (ord : orderOf (f w)=p)
    (hcz : QuotientGroup.mk' N w ∈ Subgroup.center _)
    (hp : (QuotientGroup.mk' N w)^p=1)
    (hf : f.ker ≤ ElementaryPresentation.relationsKernel p 3)
    (hold : ∀ t : TriSlot 3, QuotientGroup.mk' N (ElementaryPresentation.relation p 3 t)
      ∈ Subgroup.zpowers (QuotientGroup.mk' N w)) : N=f.ker := by
  let q := QuotientGroup.mk' N
  let S := Subgroup.zpowers (q w)
  have cen : S ≤ Subgroup.center _ := Subgroup.zpowers_le.mpr hcz
  let sn : S.Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_center_iff.mp (cen hn) g,mul_assoc,mul_inv_cancel,mul_one]; exact hn⟩
  have old : ElementaryPresentation.relationsKernel p 3 ≤ S.comap q :=
    Subgroup.normalClosure_le_normal (fun _ ⟨i,hi⟩ => hi ▸ hold i)
  apply le_antisymm nf
  intro x hx
  obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp (old (hf hx))
  let g:=QuotientGroup.lift N f nf
  have ev (z : F3) : g (q z)=f z := rfl
  have hd : (p:ℤ)∣j := by
    rw [← ord]; apply orderOf_dvd_iff_zpow_eq_one.mpr
    simpa only [map_zpow,ev,show f x=1 from hx] using congrArg g hj
  apply (QuotientGroup.eq_one_iff (N:=N) _).mp
  change q x=1
  rw [← hj]
  exact orderOf_dvd_iff_zpow_eq_one.mp ((Int.natCast_dvd_natCast.mpr
    (orderOf_dvd_of_pow_eq_one hp)).trans hd)

theorem nonabel_seven {D : Type} [Group D] {p : ℕ} (f : F3 →* D) (hs : Function.Surjective f)
    (hf : f.ker ≤ ElementaryPresentation.relationsKernel p 3)
    (ord : orderOf (f W)=p) (cen : f W∈Subgroup.center D)
    (a b c u v : ℤ) (ea : f (A^p)=f W^a) (eb : f (B^p)=f W^b) (ec : f (Cc^p)=f W^c)
    (eu : f ⁅A,Cc⁆=f W^u) (ev : f ⁅B,Cc⁆=f W^v) :
    HasPresentation D 3 7 := by
  let rr := nonabelR p a b c u v
  let N := Subgroup.normalClosure (Set.range rr)
  let q := QuotientGroup.mk' N
  have nf : N ≤ f.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    have ca := (Subgroup.mem_center_iff.mp cen (f A)).symm
    have cb := (Subgroup.mem_center_iff.mp cen (f B)).symm
    change f (rr i)=1
    simp only [W,map_pow,map_commutatorElement] at ea eb ec eu ev ca cb
    fin_cases i <;>
      simp [rr, nonabelR,map_div,map_zpow,div_eq_one,map_commutatorElement,
        commutatorElement_eq_one_iff_mul_comm] <;> first | exact ea | exact eb | exact ec | exact eu | exact ev | exact ca | exact cb
  have kill (i) : q (rr i)=1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_range_self _))
  have ka := kill (0:Fin 7)
  have kb := kill (1:Fin 7)
  have kc := kill (2:Fin 7)
  have ku := kill (3:Fin 7)
  have kv := kill (4:Fin 7)
  have h5 := kill (5:Fin 7)
  have h6 := kill (6:Fin 7)
  change q (A^p/W^a)=1 at ka
  change q (B^p/W^b)=1 at kb
  change q (Cc^p/W^c)=1 at kc
  change q (⁅A,Cc⁆/W^u)=1 at ku
  change q (⁅B,Cc⁆/W^v)=1 at kv
  change q ⁅W,A⁆=1 at h5
  change q ⁅W,B⁆=1 at h6
  simp only [map_div,div_eq_one,map_zpow] at ka kb kc ku kv
  simp only [map_commutatorElement,commutatorElement_eq_one_iff_commute] at h5 h6
  have qw : q W=⁅q A,q B⁆ := map_commutatorElement q _ _
  have cu := ku; have cv := kv
  rw [map_commutatorElement,qw] at cu cv
  have ct := third_commutes (q A) (q B) (q Cc) u v h5 h6 cu cv
  have cw : q W ∈ Subgroup.center _ := central_three q (QuotientGroup.mk'_surjective _) _
    (qw ▸ h5) (qw ▸ h6) (qw ▸ ct)
  have hp : (q W)^p=1 := by
    have hc := comm_zpow_right (q A) (q B) (qw ▸ cw) (p:ℤ)
    simp only [zpow_natCast] at hc
    rw [← map_pow,kb,← qw] at hc
    exact hc.symm.trans (commutatorElement_eq_one_iff_commute.mpr
      ((Subgroup.mem_center_iff.mp ((Subgroup.center _).zpow_mem cw b) (q A))))
  refine ⟨f,hs,rr,only_kernel f N nf W ord cw hp hf ?_⟩
  rintro ⟨⟨i,j⟩,h⟩
  change i≤j at h
  change q (if i=j then _ else _) ∈ _
  fin_cases i <;> fin_cases j
  · exact ⟨_,ka.symm⟩
  · exact Subgroup.mem_zpowers _
  · exact ⟨_,ku.symm⟩
  · exact False.elim ((by decide : ¬(1:Fin 3)≤0) h)
  · exact ⟨_,kb.symm⟩
  · exact ⟨_,kv.symm⟩
  · exact False.elim ((by decide : ¬(2:Fin 3)≤0) h)
  · exact False.elim ((by decide : ¬(2:Fin 3)≤1) h)
  · exact ⟨_,kc.symm⟩

/-- Reindex a generating triple so its first two generators have nonzero
commutator. The normalizations preserve the full group's generators. -/
theorem choose_noncomm_triple {G : Type} [Group G] (x : Fin 3 → G)
    (hx : Function.Surjective (FreeGroup.lift x)) (noncomm : ¬∀ a b : G, a*b=b*a) :
    ∃ y : Fin 3 → G, Function.Surjective (FreeGroup.lift y) ∧ ⁅y 0,y 1⁆≠1 := by
  classical
  have full : Subgroup.closure (Set.range x)=⊤ := by
    rw [← FreeGroup.range_lift_eq_closure]
    exact MonoidHom.range_eq_top.mpr hx
  have ex : ∃ i j, ⁅x i,x j⁆≠1 := by
    by_contra! h
    apply noncomm
    have cm : IsMulCommutative (⊤ : Subgroup G) := by
      rw [← full]
      apply Subgroup.isMulCommutative_closure
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
      exact commutatorElement_eq_one_iff_mul_comm.mp (h i j)
    intro a b
    exact congrArg (fun z : (⊤ : Subgroup G) => z.val) (cm.is_comm.comm ⟨a,trivial⟩ ⟨b,trivial⟩)
  obtain ⟨i,j,hn⟩ := ex
  have ne : i≠j := by intro e; subst j; exact hn (commutatorElement_eq_one_iff_commute.mpr (Commute.refl _))
  let t := Equiv.swap (0:Fin 3) i
  have h0 : t 0=i := Equiv.swap_apply_left _ _
  have hJ : t.symm j≠0 := by intro eq; apply ne; rw [←h0,←eq,t.apply_symm_apply]
  let s := (Equiv.swap 1 (t.symm j)).trans t
  have s0 : s 0=i := by
    change t ((Equiv.swap 1 (t.symm j)) 0)=i
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hJ),h0]
  have s1 : s 1=j := by change t ((Equiv.swap 1 (t.symm j)) 1)=j; rw [Equiv.swap_apply_left,t.apply_symm_apply]
  refine ⟨x ∘ s, ?_, ?_⟩
  · apply MonoidHom.range_eq_top.mp
    rw [FreeGroup.range_lift_eq_closure,Set.range_comp,s.range_eq_univ,Set.image_univ,full]
  · simpa only [Function.comp_apply, s0,s1] using hn

theorem noncomm_rank_three_seven {p : ℕ} [Fact p.Prime] (X : FiniteGrp.{0})
    (cx : Nat.card X=p^4) (rq : Nat.card (X ⧸ frattini X)=p^3)
    (noncomm : ¬∀ a b : X, a*b=b*a) : HasPresentation X 3 7 := by
  classical
  let K := frattini X
  have decomp := K.card_eq_card_quotient_mul_card_subgroup
  have ck : Nat.card K=p := by
    apply Nat.mul_left_cancel (pow_pos (n:=3) (Fact.out : p.Prime).pos)
    rw [← rq,← decomp,cx,pow_succ p 3,rq]
  have K_ne : K≠⊥ := by
    intro he
    exact (Fact.out : p.Prime).ne_one (by simpa only [he,Subgroup.card_bot] using ck.symm)
  obtain ⟨S,_,sl,cs,ss,_⟩ := CentralKernel.inside_normal (a:=3) cx K K_ne
  have sk := Subgroup.eq_of_le_of_card_ge sl (ss ▸ ck.le)
  have cen : K ≤ Subgroup.center X := sk ▸ cs
  have pg : IsPGroup p X := IsPGroup.of_card cx
  obtain ⟨qp,qc⟩ := FrattiniGenerators.elementary_quotient pg
  obtain ⟨r,⟨e⟩,cr,_⟩ := FrattiniLinear.frattini_structure pg
  have er : r=3 := Nat.pow_right_injective (Fact.out : p.Prime).two_le (cr.symm.trans rq)
  subst r
  let π := e.toMonoidHom.comp (QuotientGroup.mk' K)
  have kπ : π.ker=K := by
    ext x
    change e (QuotientGroup.mk x)=1 ↔ _
    exact (map_eq_one_iff e e.injective).trans (QuotientGroup.eq_one_iff x)
  obtain ⟨x,hx,_⟩ := RankLift.lift_free_surjection_of_epi π
    (e.surjective.comp (QuotientGroup.mk'_surjective K)) (kπ ▸ le_rfl)
    (ElementaryPresentation.eval p 3) (ElementaryPresentation.eval_surjective p 3)
  obtain ⟨y,hy,hn⟩ := choose_noncomm_triple x hx noncomm
  let f := FreeGroup.lift y
  have wp : f W=⁅y 0,y 1⁆ := by simp [W,A,B,f,map_commutatorElement]
  have cp (a b : F3) : f ⁅a,b⁆ ∈ K := by
    apply (QuotientGroup.eq_one_iff (N:=K) _).mp
    change QuotientGroup.mk' K (f ⁅a,b⁆) = 1
    rw [map_commutatorElement,map_commutatorElement,commutatorElement_eq_one_iff_commute]
    exact qc _ _
  have pw (a : F3) : f (a^p)∈K := by
    apply (QuotientGroup.eq_one_iff (N:=K) _).mp
    change QuotientGroup.mk' K (f (a^p)) = 1
    rw [map_pow,map_pow]
    exact qp _
  have nz : f W≠1 := wp ▸ hn
  have kw : f W∈K := cp _ _
  have order : orderOf (f W)=p := by
    have hd := orderOf_dvd_natCard (⟨f W,kw⟩ : K)
    rw [← Subgroup.orderOf_coe (⟨f W,kw⟩ : K),ck] at hd
    exact ((Nat.dvd_prime (Fact.out : p.Prime)).mp hd).resolve_left (fun h => nz (orderOf_eq_one_iff.mp h))
  obtain ⟨a,ha⟩ := pow_eq_on_prime_subgroup ck kw (pw A) nz
  obtain ⟨b,hb⟩ := pow_eq_on_prime_subgroup ck kw (pw B) nz
  obtain ⟨c,hc⟩ := pow_eq_on_prime_subgroup ck kw (pw Cc) nz
  obtain ⟨u,hu⟩ := pow_eq_on_prime_subgroup ck kw (cp A Cc) nz
  obtain ⟨v,hv⟩ := pow_eq_on_prime_subgroup ck kw (cp B Cc) nz
  exact nonabel_seven f hy (tuple_ker_le qp qc rq y hy) order (cen kw)
    a b c u v ha.symm hb.symm hc.symm hu.symm hv.symm

end Erdos1160Certificate.Cube

-- Source module CubeAbelianSeven
namespace Erdos1160Certificate.Cube
open Upper
open scoped commutatorElement
private abbrev a0 : F3 := FreeGroup.of 0
private abbrev a1 : F3 := FreeGroup.of 1
private abbrev a2 : F3 := FreeGroup.of 2
private def rel (p t : ℕ) (i : Fin 7) : F3 :=
  if i=0 then (a0^p)^t else if i=1 then a1^p else if i=2 then a2^p
  else if i=3 then ⁅a0,a1⁆ else if i=4 then ⁅a0,a2⁆ else if i=5 then ⁅a1,a2⁆ else 1

private theorem layer_present {p : ℕ} [Fact p.Prime] {tag} (A : Layer p 2 tag)
    (ab : ∀ x y : A.grp, x*y=y*x) : HasPresentation A.grp 3 7 := by
  classical
  let f := FreeGroup.lift A.y
  let w := a0^p
  let t := orderOf (f w)
  let rr := rel p t
  let N := Subgroup.normalClosure (Set.range rr)
  let q := QuotientGroup.mk' N
  have h1 : A.y 1 ^ p = 1 := by simpa using A.powers 1
  have h2 : A.y 2 ^ p = 1 := by simpa using A.powers 2
  have h0 : f ((a0^p)^t)=1 := (map_pow f w t).trans (pow_orderOf_eq_one _)
  have nf : N ≤ f.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    change f (rr i)=1
    fin_cases i <;> simp [rr,rel, f, h1,h2,ab,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm] <;> simpa [f] using h0
  have kill (i : Fin 7) : q (rr i)=1 := (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_range_self _))
  have q0 : (q w)^t=1 := (map_pow q w t).symm.trans (kill 0)
  have q1 : q (a1^p)=1 := kill 1
  have q2 : q (a2^p)=1 := kill 2
  have c01 : q ⁅a0,a1⁆=1 := kill 3
  have c02 : q ⁅a0,a2⁆=1 := kill 4
  have c12 : q ⁅a1,a2⁆=1 := kill 5
  have cent0 : q a0 ∈ Subgroup.center _ := by
    apply Subgroup.mem_center_iff.mpr
    intro z
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective N z
    let T := Subgroup.centralizer ({q a0} : Set (F3 ⧸ N))
    have inside : Subgroup.closure (Set.range (FreeGroup.of : Fin 3 → F3)) ≤ T.comap q := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨i,rfl⟩
      apply Subgroup.mem_centralizer_iff.mpr
      rintro _ (rfl : _ = _)
      rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm] at c01 c02
      fin_cases i <;> first | rfl | exact c01 | exact c02
    rw [FreeGroup.closure_range_of] at inside
    exact (Subgroup.mem_centralizer_iff.mp (inside (Subgroup.mem_top u)) _ (Set.mem_singleton _)).symm
  let S := Subgroup.zpowers (q w)
  have cw : q w ∈ Subgroup.center _ := (map_pow q a0 p).symm ▸ (Subgroup.center _).pow_mem cent0 p
  have cs := Subgroup.zpowers_le.mpr cw
  let _ : S.Normal := ⟨fun x hx g => by rw [Subgroup.mem_center_iff.mp (cs hx) g,mul_assoc,mul_inv_cancel,mul_one]; exact hx⟩
  have old : ElementaryPresentation.relationsKernel p 3 ≤ S.comap q := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨⟨⟨i,j⟩,h⟩,rfl⟩
    change i≤j at h
    change q (if i=j then _ else _) ∈ S
    fin_cases i <;> fin_cases j
    · exact Subgroup.mem_zpowers _
    · change q ⁅a0,a1⁆ ∈ S
      rw [c01]; exact S.one_mem
    · change q ⁅a0,a2⁆ ∈ S
      rw [c02]; exact S.one_mem
    · exact False.elim ((by decide : ¬(1:Fin 3)≤0) h)
    · change q (a1^p) ∈ S
      rw [q1]; exact S.one_mem
    · change q ⁅a1,a2⁆ ∈ S
      rw [c12]; exact S.one_mem
    · exact False.elim ((by decide : ¬(2:Fin 3)≤0) h)
    · exact False.elim ((by decide : ¬(2:Fin 3)≤1) h)
    · change q (a2^p) ∈ S
      rw [q2]; exact S.one_mem
  refine ⟨f,A.gen,rr,le_antisymm nf ?_⟩
  intro u hu
  obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp (old (A.ker_le hu))
  let descend := QuotientGroup.lift N f nf
  have ev (a : F3) : descend (q a)=f a := rfl
  have hd : (t:ℤ) ∣ i := by
    apply orderOf_dvd_iff_zpow_eq_one.mpr
    simpa only [map_zpow,ev,show f u=1 from hu] using congrArg descend hi
  apply (QuotientGroup.eq_one_iff (N:=N) _).mp
  change q u=1
  rw [←hi]
  exact orderOf_dvd_iff_zpow_eq_one.mp ((Int.natCast_dvd_natCast.mpr (orderOf_dvd_of_pow_eq_one q0)).trans hd)

theorem rank_three_seven {p : ℕ} [Fact p.Prime] (odd : Odd p) (X : FiniteGrp.{0})
    (cx : Nat.card X=p^4) (rq : Nat.card (X ⧸ frattini X)=p^3) : HasPresentation X 3 7 := by
  by_cases ab : ∀ x y : X, x*y=y*x
  · obtain ⟨tag,A,hX⟩ := layer_exists (d:=2) odd X cx rq
    subst X
    exact layer_present A ab
  · exact noncomm_rank_three_seven X cx rq ab

end Erdos1160Certificate.Cube

-- Source module RankTwo41
namespace Erdos1160Certificate.Upper
open OfficialCount Cube

theorem transferCentralSet {A B : FiniteGrp.{0}} (e : A ≃* B) (p : ℕ) :
    centralFrattiniOver A p ⊆ centralFrattiniOver B p := by
  rintro _ ⟨X,⟨π,sur,card,cen,fr⟩,rfl⟩
  let τ := e.toMonoidHom.comp π
  have ker : τ.ker = π.ker := by
    ext g
    change e (π g)=1 ↔ π g=1
    exact map_eq_one_iff e e.injective
  exact ⟨X,⟨τ,e.surjective.comp sur,ker ▸ card,ker ▸ cen,ker ▸ fr⟩,rfl⟩

abbrev CubicTagModels (k : Fin 3) := {A : NormalModel 3 k //
  Nat.card A.grp=27 ∧ Nat.card (A.grp ⧸ frattini A.grp)=9}

noncomputable def rank2Slice (k : Fin 3) : Set IsoClass := by
  classical
  exact if h : Nonempty (CubicTagModels k) then centralFrattiniOver h.some.val.grp 3 else ∅

theorem rank2Slice_mem {k : Fin 3} (A : CubicTagModels k) :
    centralFrattiniOver A.val.grp 3 ⊆ rank2Slice k := by
  classical
  have h : Nonempty (CubicTagModels k) := ⟨A⟩
  simp only [rank2Slice,dif_pos h]
  exact transferCentralSet (model_equiv A.val h.some.val).some 3

theorem rank_two_41_of_tag0
    (tag0 : ∀ A : NormalModel 3 0, Nat.card A.grp=27 →
      Nat.card (A.grp ⧸ frattini A.grp)=9 → (centralFrattiniOver A.grp 3).ncard ≤ 24) :
    (rankClasses 3 4 2).ncard ≤ 41 := by
  classical
  have cover : rankClasses 3 4 2 ⊆ ⋃ k : Fin 3, rank2Slice k := by
    intro x hx
    obtain ⟨q, hm⟩ := Set.mem_iUnion.mp (rank_classes_cover (p:=3) (a:=3) (d:=2) (by decide) (by decide) hx)
    have cs := (rankRep_spec q).1
    obtain ⟨k,A,hA⟩ := model_exists (rankRep q) (by decide : Odd 3) cs.1 cs.2
    refine Set.mem_iUnion.mpr ⟨k,?_⟩
    let cond (G : FiniteGrp.{0}) := Nat.card G=27 ∧ Nat.card (G ⧸ frattini G)=9
    have ca : cond A.grp := (congrArg cond hA).mpr cs
    apply rank2Slice_mem (A:=⟨A,ca⟩)
    exact (congrArg (fun X : FiniteGrp.{0} => x ∈ centralFrattiniOver X 3) hA).mpr hm
  have fin (k) : (rank2Slice k).Finite := by
    unfold rank2Slice; split <;> first | apply centralFrattiniOver_finite | exact Set.finite_empty
  let cap : Fin 3 → ℕ := ![24,13,4]
  have bounds (k : Fin 3) : (rank2Slice k).ncard ≤ cap k := by
    unfold rank2Slice
    split_ifs with h
    · fin_cases k
      · exact tag0 h.some.val h.some.property.1 h.some.property.2
      · exact abelian_tag_fiber h.some.val
      · exact (central_projective_fiber (p:=3) (by decide) (tag_two_presentation h.some.val)).trans_eq (by decide)
    · simp
  calc
    _ ≤ (⋃ k, rank2Slice k).ncard := Set.ncard_le_ncard cover (Set.finite_iUnion fin)
    _ ≤ ∑ k, (rank2Slice k).ncard := Set.ncard_iUnion_le_of_fintype _
    _ ≤ ∑ k, cap k := Finset.sum_le_sum (fun k _ => bounds k)
    _ = 41 := by decide

theorem order243_from_41_and_four
    (r42 : (rankClasses 3 4 2).ncard ≤ 41)
    (r43 : (rankClasses 3 4 3).ncard ≤ 4) :
    (classesOfOrder 243).ncard ≤ (classesOfOrder 256).ncard := by
  let C a d := (rankClasses 3 a d).ncard
  have r2 : C 5 2 ≤ C 4 2 * ((3^6-1)/(3-1)) := projective_rank_step (by decide)
    (by decide) (Cube.rank_two_fourth_presentation (p:=3) (by decide))
  have r3 : C 5 3 ≤ C 4 3 * ((3^7-1)/(3-1)) := projective_rank_step (by decide)
    (by decide) (Cube.rank_three_seven (p:=3) (by decide))
  have r4 : C 5 4 ≤ 2*3^6 := Cube.first_central_count (p:=3) (by decide) 3
  have r1 : C 5 1 ≤ 1 := rank_one_count (p:=3) 5
  have r5 : C 5 5 ≤ 1 := rank_full_count (p:=3) 5
  have sum := all_classes_le_rank_sum (p:=3) (a:=5) (by decide)
  change _ ≤ ∑ d ∈ Finset.Icc 1 5, C 5 d at sum
  rw [show Finset.Icc 1 5 = ({1,2,3,4,5} : Finset ℕ) by decide] at sum
  simp at sum
  norm_num at r2 r3 r4 sum
  change C 4 2 ≤ 41 at r42
  change C 4 3 ≤ 4 at r43
  have lo := SharpBinary.lower256
  omega

end Erdos1160Certificate.Upper

-- Source module SignedLayers
namespace Erdos1160Certificate.Cube.SignedLayers
open Upper OfficialCount
open scoped commutatorElement

def rev {G : Type*} [Group G] (s : Bool) (x : G) := if s then x⁻¹ else x

private theorem rev_comp {G : Type*} [Group G] (a b : Bool) (x : G) :
    rev a (rev b x) = rev (a ^^ b) x := by cases a <;> cases b <;> simp [rev]

theorem rev_comm {G : Type*} [Group G] (s t : Bool) (a b : G)
    (hc : ⁅a,b⁆ ∈ Subgroup.center G) :
    ⁅rev s a, rev t b⁆ = rev (s ^^ t) ⁅a,b⁆ := by
  have negR (u v : G) (h : ⁅u,v⁆ ∈ Subgroup.center G) : ⁅u,v⁻¹⁆ = ⁅u,v⁆⁻¹ := by
    simpa using comm_zpow_right u v h (-1)
  have negL : ⁅a⁻¹,b⁆ = ⁅a,b⁆⁻¹ := by
    have hba : ⁅b,a⁆ ∈ Subgroup.center G :=
      (commutatorElement_inv a b) ▸ (Subgroup.center G).inv_mem hc
    calc
      _ = ⁅b,a⁻¹⁆⁻¹ := (commutatorElement_inv b a⁻¹).symm
      _ = ⁅b,a⁆ := by rw [negR b a hba, inv_inv]
      _ = _ := (commutatorElement_inv a b).symm
  cases s <;> cases t
  · rfl
  · exact negR a b hc
  · exact negL
  · simpa [rev,negL] using negR a⁻¹ b (negL ▸ (Subgroup.center G).inv_mem hc)

def position (i j : Fin 3) (h : i<j) : TriSlot 2 :=
  ⟨(⟨i.val,by omega⟩,⟨j.val-1,by omega⟩),by change i.val≤j.val-1; omega⟩

def signTag (s : Fin 3 → Bool) (v : TriSlot 2 → C 3) (t : TriSlot 2) : C 3 :=
  rev (s 0 ^^ (s (t.val.1.castSucc) ^^ s (t.val.2.succ))) (v t)

theorem signed_layer {t : Bool × (TriSlot 2 → C 3)} (A : Layer 3 2 t)
    (cx : Nat.card A.grp=3^4) (rq : Nat.card (A.grp ⧸ frattini A.grp)=3^3)
    (s : Fin 3 → Bool) : ∃ B : Layer 3 2 (t.1, signTag s t.2), B.grp=A.grp := by
  let y (j : Fin 3) := rev (s j) (A.y j)
  let z := rev (s 0) A.z
  have ho : orderOf z=3 := by cases hz : s 0 <;> simp [z,rev,hz,A.ord]
  have cz : z ∈ Subgroup.center A.grp := by
    cases h : s 0
    · simpa [z,rev,h] using A.cen
    · simpa [z,rev,h] using (Subgroup.center A.grp).inv_mem A.cen
  have hgen : Function.Surjective (FreeGroup.lift y) := by
    apply FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr
    apply top_unique
    rw [← FreeGroup.lift_surjective_iff_closure_range_eq_top.mp A.gen]
    apply (Subgroup.closure_le _).mpr
    rintro g ⟨i,rfl⟩
    have h := Subgroup.subset_closure (Set.mem_range_self (f:=y) i)
    cases hsi : s i
    · simpa [y,rev,hsi] using h
    · simpa [y,rev,hsi] using h
  obtain ⟨qp,qc⟩ := FrattiniGenerators.elementary_quotient (IsPGroup.of_card (p:=3) cx)
  refine ⟨⟨A.grp, y, z, ho, cz, hgen,
    tuple_ker_le (K:=frattini A.grp) qp qc rq y hgen, ?_, ?_⟩,rfl⟩
  · intro i
    by_cases hi : i=0
    · subst i
      cases h : s 0 <;> cases ht : t.1 <;> simp [rev,y,z,h,ht,A.powers]
    · cases h : s i <;> simp [rev,y,z,h,hi,A.powers]
  · intro i j h
    let k := position i j h
    have he := A.comm i j h
    change cyclicIncl A.z A.ord (t.2 k) = ⁅A.y i,A.y j⁆ at he
    have hj : k.val.2.succ=j := by apply Fin.ext; change j.val-1+1=j.val; omega
    have hi : k.val.1.castSucc=i := rfl
    have cent : ⁅A.y i,A.y j⁆ ∈ Subgroup.center A.grp := by
      rw [← he]
      exact (Subgroup.center A.grp).pow_mem A.cen _
    change cyclicIncl z ho (signTag s t.2 k)=⁅y i,y j⁆
    rw [show ⁅y i,y j⁆ = rev (s i ^^ s j) ⁅A.y i,A.y j⁆ from rev_comm _ _ _ _ cent, ←he]
    simp only [signTag,hi,hj]
    have hz (u : C 3) : cyclicIncl z ho u = rev (s 0) (cyclicIncl A.z A.ord u) := by
      cases h : s 0 <;> simp [z,rev,h,cyclicIncl,inv_pow]
    rw [hz]
    cases h0 : s 0 <;> cases hs : s i ^^ s j <;> simp [rev]

end Erdos1160Certificate.Cube.SignedLayers

-- Source module HeisenbergSigned
namespace Erdos1160Certificate.Cube.HeisenbergSigned
open OfficialCount Upper SignedLayers Subgroup
open scoped commutatorElement

private abbrev W := cubeFour 3 0
private abbrev N := Subgroup.normalClosure (Set.range W)
private abbrev V := Fin 4 → C 3

private def sTag (s t : Bool) (v : V) : V := ![rev s (v 0),rev t (v 1),rev t (v 2),rev s (v 3)]
private def posPair (a b : C 3) : Bool :=
  if a.toAdd.val = 0 then decide (b.toAdd.val ≤ 1) else decide (a.toAdd.val=1)
private def stable (v : V) : Bool :=
  posPair (v 0) (v 3) && posPair (v 1) (v 2) && decide (v ≠ 1)
private abbrev T := {v : V // stable v = true}

private theorem count_tags : Fintype.card T=24 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem choose_signs : ∀ v : V, v≠1 → ∃ s t : Bool, stable (sTag s t v) = true := by decide +kernel

private structure Mark (v : V) where
  grp : FiniteGrp.{0}
  F : F2 →* grp
  onto : Function.Surjective F
  ker : F.ker ≤ N
  incl : C 3 →* grp
  inj : Function.Injective incl
  cent : ∀ c, incl c ∈ Subgroup.center grp
  defects : ∀ i, incl (v i) = F (W i)

private theorem same {v : V} (A B : Mark v) : Nonempty (A.grp ≃* B.grp) := by
  apply CentralDefect.same_defects _ _ A.onto B.onto A.incl B.incl A.inj B.inj A.cent B.cent
    (Set.range W) A.ker B.ker
  rintro _ ⟨i,rfl⟩
  exact ⟨v i,A.defects i,B.defects i⟩

private theorem map_rev {G H : Type*} [Group G] [Group H] (π : G →* H) (s : Bool) (x : G) :
    π (rev s x) = rev s (π x) := by cases s <;> simp [rev]

private theorem rev_pow {G : Type*} [Group G] (s : Bool) (x : G) (j : ℕ) :
    (rev s x)^j = rev s (x^j) := by cases s <;> simp [rev,inv_pow]

private theorem rev_gen {G : Type*} [Group G] {x y : G} (gen : Generates x y) (s t : Bool) :
    Generates (rev s x) (rev t y) := by
  intro L a b
  apply gen L
  · cases s <;> simpa [rev] using a
  · cases t <;> simpa [rev] using b

private theorem signed_model (A : NormalModel 3 0) (cg : Nat.card A.grp=27)
    (rq : Nat.card (A.grp ⧸ frattini A.grp)=9) (s t : Bool) :
    ∃ B : NormalModel 3 0, ∃ e : B.grp ≃* A.grp, e B.x = rev s A.x ∧ e B.y = rev t A.y := by
  have zc : ⁅A.x,A.y⁆ ∈ Subgroup.center A.grp := by simpa [A.comm] using A.cen
  have gen := rev_gen A.gen s t
  obtain ⟨qp,qc⟩ := FrattiniGenerators.elementary_quotient (IsPGroup.of_card (p:=3) (n:=3) cg)
  have kl := tuple_ker_le (K:=frattini A.grp) qp qc (show Nat.card (A.grp ⧸ frattini A.grp)=3^2 from rq)
    (pair (rev s A.x) (rev t A.y)) (lift_surj gen)
  refine ⟨⟨A.grp,rev s A.x,rev t A.y,rev (s ^^ t) A.z,gen,?_,?_,kl,?_,?_,?_⟩,
    MulEquiv.refl _,rfl,rfl⟩
  · cases e : s ^^ t <;> simp [rev,A.ord]
  · cases e : s ^^ t
    · exact A.cen
    · exact (Subgroup.center A.grp).inv_mem A.cen
  · cases s <;> simp [rev,A.fst,inv_pow]
  · cases t <;> simp [rev,A.snd,inv_pow]
  · rw [rev_comm s t A.x A.y zc, A.comm]; simp

private theorem comm_same_mod {G Q : Type*} [Group G] [Group Q] (π : G →* Q)
    (central : π.ker ≤ Subgroup.center G) {x y : G} (h : π x=π y) (z : G) :
    ⁅x,z⁆=⁅y,z⁆ := by
  have f : x/y ∈ π.ker := by change π (x/y)=1; simp [map_div,h]
  have comm (b : G) : Commute (x/y) b := (Subgroup.mem_center_iff.mp (central f) b).symm
  calc
    _ = ⁅(x/y)*y,z⁆ := by rw [div_mul_cancel]
    _ = _ := by rw [commutatorElement_mul_left_eq_conj_mul,(comm ⁅y,z⁆).eq, mul_inv_cancel_right,
      commutatorElement_eq_one_iff_commute.mpr (comm z),mul_one]


private def signals {G : Type*} [Group G] (x y : G) : Fin 4 → G :=
  ![x^3,y^3,⁅⁅x,y⁆,x⁆,⁅⁅x,y⁆,y⁆]

private theorem evalW {G : Type*} [Group G] (x y : G) (i : Fin 4) :
    FreeGroup.lift (pair x y) (W i) = signals x y i := by
  fin_cases i <;> simp [W,cubeFour,cubeWord,cubeU,cubeV,signals,pair,map_commutatorElement]

private theorem signed_defects {G Q : Type*} [Group G] [Group Q] (π : G →* Q)
    (inc : C 3 →* G) (v : V) (x y : G) (s t : Bool) (hc : π.ker ≤ Subgroup.center G)
    (hcQ : ⁅π x,π y⁆ ∈ Subgroup.center Q)
    (inclCent : ∀ z, inc z ∈ Subgroup.center G)
    (data : ∀ i, inc (v i)=signals x y i) :
    ∀ i, inc (sTag s t v i) = signals (rev s x) (rev t y) i := by
  have wc : π ⁅rev s x,rev t y⁆ = π (rev (s ^^ t) ⁅x,y⁆) := by
    simp only [map_commutatorElement,map_rev,rev_comm _ _ _ _ hcQ]
  have cx : ⁅⁅x,y⁆,x⁆ ∈ Subgroup.center G := by
    change signals x y 2 ∈ Subgroup.center G
    rw [←data]; exact inclCent _
  have cy : ⁅⁅x,y⁆,y⁆ ∈ Subgroup.center G := by
    change signals x y 3 ∈ Subgroup.center G
    rw [←data]; exact inclCent _
  have bits1 : ((s ^^ t) ^^ s) = t := by cases s <;> cases t <;> rfl
  have bits2 : ((s ^^ t) ^^ t) = s := by cases s <;> cases t <;> rfl
  intro i
  fin_cases i
  · exact (map_rev inc s (v 0)).trans ((congrArg (rev s) (data 0)).trans (rev_pow s x 3).symm)
  · exact (map_rev inc t (v 1)).trans ((congrArg (rev t) (data 1)).trans (rev_pow t y 3).symm)
  · change inc (rev t (v 2))=⁅⁅rev s x,rev t y⁆,rev s x⁆
    rw [comm_same_mod π hc wc,rev_comm _ _ _ _ cx,bits1,map_rev,data]
    rfl
  · change inc (rev s (v 3))=⁅⁅rev s x,rev t y⁆,rev t y⁆
    rw [comm_same_mod π hc wc,rev_comm _ _ _ _ cy,bits2,map_rev,data]
    rfl

private theorem normal_mark (A : NormalModel 3 0) (cg : Nat.card A.grp=27)
    (rq : Nat.card (A.grp ⧸ frattini A.grp)=9)
    (X : FiniteGrp.{0}) (π : X →* A.grp) (surj : Function.Surjective π)
    (ck : Nat.card π.ker=3) (center : π.ker ≤ Subgroup.center X) (fr : π.ker ≤ frattini X) :
    ∃ t : T, ∃ B : Mark t.val, B.grp=X := by
  let fQ := FreeGroup.lift (pair A.x A.y)
  obtain ⟨gen,onto,comp⟩ := RankLift.lift_free_surjection_of_epi π surj fr fQ (lift_surj A.gen)
  let x := gen 0
  let y := gen 1
  let F := FreeGroup.lift (pair x y)
  have eqPair : pair x y = gen := by funext i; fin_cases i <;> simp [pair,x,y]
  have hF : Function.Surjective F := by simpa only [F,eqPair] using onto
  have eqF : π.comp F = fQ := by simpa only [F,eqPair] using comp
  have px : π x = A.x := by
    simpa [F,fQ,pair,cubeU,cubeV] using DFunLike.congr_fun eqF cubeU
  have py : π y = A.y := by
    simpa [F,fQ,pair,cubeU,cubeV] using DFunLike.congr_fun eqF cubeV
  let e : C 3 ≃* π.ker := mulEquivOfPrimeCardEq (Nat.card_zmod 3) ck
  let inc := π.ker.subtype.comp e.toMonoidHom
  have mem (i) : F (W i) ∈ π.ker := by
    change (π.comp F) (W i)=1
    rw [eqF]
    change W i ∈ (FreeGroup.lift (pair A.x A.y)).ker
    rw [←four_exact A]
    exact Subgroup.subset_normalClosure (Set.mem_range_self (f:=W) _)
  let v : V := fun i => e.symm ⟨_,mem i⟩
  have data (i) : inc (v i)=signals x y i := by
    have h := congrArg Subtype.val (e.apply_symm_apply (⟨_,mem i⟩:π.ker))
    exact h.trans (evalW x y i)
  have nz : v ≠ 1 := by
    intro zero
    have kills : N ≤ F.ker := by
      apply Subgroup.normalClosure_le_normal
      rintro _ ⟨i,rfl⟩
      change F (W i) = 1
      have eq := congrArg inc (congrFun zero i)
      rw [data] at eq
      exact (evalW x y i).trans (eq.trans inc.map_one)
    have bot : π.ker=⊥ := by
      apply (Subgroup.eq_bot_iff_forall π.ker).mpr
      intro u hu
      obtain ⟨w,rfl⟩ := hF u
      apply kills
      rw [show N=fQ.ker from four_exact A,←eqF]
      exact hu
    rw [bot,Subgroup.card_bot] at ck
    omega
  obtain ⟨s,t,hst⟩ := choose_signs v nz
  obtain ⟨D,eD,hxD,hyD⟩ := signed_model A cg rq s t
  let F' := FreeGroup.lift (pair (rev s x) (rev t y))
  have gen' : Generates x y := by
    intro L hx hy
    apply top_unique
    rw [←FreeGroup.lift_surjective_iff_closure_range_eq_top.mp hF]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i <;> simp [pair,hx,hy]
  have onto' : Function.Surjective F' := lift_surj (rev_gen gen' s t)
  have hdmap : (eD.symm.toMonoidHom.comp π).comp F' = FreeGroup.lift (pair D.x D.y) := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i <;> simp [F',pair,map_rev,px,py,←hxD,←hyD]
  have cenQ : ⁅π x, π y⁆ ∈ Subgroup.center A.grp := by simpa [px,py,A.comm] using A.cen
  have transport := signed_defects π inc v x y s t center cenQ (fun k => center (e k).property) data
  refine ⟨⟨sTag s t v,hst⟩,⟨X,F',onto',?_,inc,Subtype.val_injective.comp e.injective,
    fun k => center (e k).property,fun i => (transport i).trans (evalW _ _ _).symm⟩,rfl⟩
  rw [show N = (FreeGroup.lift (pair D.x D.y)).ker from four_exact D,←hdmap]
  intro w hw
  change (eD.symm.toMonoidHom.comp π) (F' w)=1
  rw [show F' w = 1 from hw,map_one]

theorem tag_zero_fiber (A : NormalModel 3 0) (cg : Nat.card A.grp=27)
    (rq : Nat.card (A.grp ⧸ frattini A.grp)=9) :
    (centralFrattiniOver A.grp 3).ncard ≤ 24 := by
  classical
  let decode (t:T) : IsoClass := if h : Nonempty (Mark t.val) then classOf h.some.grp else classOf (FiniteGrp.of Unit)
  have cover : centralFrattiniOver A.grp 3 ⊆ Set.range decode := by
    rintro _ ⟨X,⟨π,hp,ck,cen,fr⟩,rfl⟩
    obtain ⟨t,B,rfl⟩ := normal_mark A cg rq X π hp ck cen fr
    let h : Nonempty (Mark t.val) := ⟨B⟩
    refine ⟨t,?_⟩
    simp only [decode,dif_pos h]
    exact Quotient.sound (finiteGrp_iso_of_mulEquiv (same h.some B).some)
  exact (Set.ncard_le_ncard cover (Set.finite_range _)).trans (by
    simpa only [Set.image_univ, Set.ncard_univ, Nat.card_eq_fintype_card, count_tags] using
      (Set.ncard_image_le (f:=decode) (s:=Set.univ)))

end Erdos1160Certificate.Cube.HeisenbergSigned

-- Source module RankTwo41Closed
namespace Erdos1160Certificate.Upper

theorem rank_two_41 : (rankClasses 3 4 2).ncard ≤ 41 :=
  rank_two_41_of_tag0 Cube.HeisenbergSigned.tag_zero_fiber

end Erdos1160Certificate.Upper

-- Source module SignedLayerCount
namespace Erdos1160Certificate.Cube.SignedLayers
open Upper OfficialCount
open scoped commutatorElement

def canonical (v : TriSlot 2 → Bool) := fun i => Multiplicative.ofAdd (if v i then 1 else 0 : ZMod 3)

set_option maxRecDepth 4096 in
private theorem sign_choices (v : TriSlot 2 → C 3) :
    ∃ s : Fin 3 → Bool, ∃ b : TriSlot 2 → Bool, signTag s v = canonical b := by
  have code (a b c : C 3) : ∃ x y z : Bool,
      (rev y a).toAdd.val ≤ 1 ∧ (rev z b).toAdd.val ≤ 1 ∧ (rev (x ^^ (y ^^ z)) c).toAdd.val ≤ 1 := by
    revert a b c
    decide +kernel
  let p01 : TriSlot 2 := ⟨(0,0),le_rfl⟩
  let p02 : TriSlot 2 := ⟨(0,1),by decide⟩
  let p12 : TriSlot 2 := ⟨(1,1),le_rfl⟩
  obtain ⟨x,y,z,ha,hb,hc⟩ := code (v p01) (v p02) (v p12)
  let s : Fin 3 → Bool := ![x,y,z]
  let b := fun t => decide ((signTag s v t).toAdd.val=1)
  refine ⟨s,b,?_⟩
  funext t
  have binary : (signTag s v t).toAdd.val ≤ 1 := by
    have ee : t = p01 ∨ t = p02 ∨ t = p12 := by revert t; decide +kernel
    rcases ee with e|e|e <;> subst t
    · simpa [signTag,s,p01,Bool.xor_assoc] using ha
    · simpa [signTag,s,p02,Bool.xor_assoc] using hb
    · simpa [signTag,s,p12] using hc
  apply Multiplicative.toAdd.injective
  apply ZMod.val_injective 3
  change (signTag s v t).toAdd.val = (if b t then 1 else 0 : ZMod 3).val
  by_cases h1 : (signTag s v t).toAdd.val=1
  · simp [b,h1,ZMod.val_one'' (by decide : 3 ≠ 1)]
  · have h0 : (signTag s v t).toAdd.val=0 := by omega
    simp [b,h0]

/-- This is the public interface of the layer reconstruction argument:
the two power normalizations and every strict commutator agree. -/
theorem same_layer {tag : Bool × (TriSlot 2 → C 3)}
    (A B : Layer 3 2 tag) : Nonempty (A.grp ≃* B.grp) := by
  apply CentralDefect.same_defects _ _ A.gen B.gen
    (cyclicIncl _ A.ord) (cyclicIncl _ B.ord) (cyclicIncl_inj _ _) (cyclicIncl_inj _ _)
    (fun c => (Subgroup.center A.grp).pow_mem A.cen c.toAdd.val)
    (fun c => (Subgroup.center B.grp).pow_mem B.cen c.toAdd.val)
    (Set.range (ElementaryPresentation.relation 3 3)) A.ker_le B.ker_le
  rintro _ ⟨⟨⟨i,j⟩,hij⟩,rfl⟩
  change i≤j at hij
  by_cases h : i=j
  · subst j
    by_cases ht : i=0 ∧ tag.1=true
    · refine ⟨Multiplicative.ofAdd 1,?_,?_⟩ <;>
        simp [ElementaryPresentation.relation,cyclicIncl, ZMod.val_one'' (by decide : 3≠1),A.powers,B.powers,ht]
    · refine ⟨1,?_,?_⟩ <;> simp [ElementaryPresentation.relation,A.powers,B.powers,ht]
  · have lt : i<j := by omega
    have aa := A.comm i j lt
    have bb := B.comm i j lt
    change cyclicIncl A.z A.ord (tag.2 (position i j lt)) = _ at aa
    change cyclicIncl B.z B.ord (tag.2 (position i j lt)) = _ at bb
    exact ⟨tag.2 (position i j lt),by simpa [ElementaryPresentation.relation,h,map_commutatorElement] using aa,
      by simpa [ElementaryPresentation.relation,h,map_commutatorElement] using bb⟩

theorem rank3_order81 : (rankClasses 3 4 3).ncard ≤ 16 := by
  classical
  let T := Bool × (TriSlot 2 → Bool)
  let tag (t : T) := (t.1, canonical t.2)
  let decode (t : T) : IsoClass := if h : Nonempty (Layer 3 2 (tag t)) then classOf h.some.grp
    else classOf (FiniteGrp.of Unit)
  have inc : rankClasses 3 4 3 ⊆ decode '' Set.univ := by
    rintro _ ⟨X,⟨cx,rq⟩,rfl⟩
    obtain ⟨t,A,rfl⟩ := layer_exists (p:=3) (d:=2) (by decide) X cx rq
    obtain ⟨s,b,hb⟩ := sign_choices t.2
    obtain ⟨B,hB⟩ := signed_layer A cx rq s
    have ex : ∃ D : Layer 3 2 (tag (t.1,b)), D.grp=A.grp := by
      change ∃ D : Layer 3 2 (t.1,canonical b), D.grp=A.grp
      rw [←hb]; exact ⟨B,hB⟩
    obtain ⟨D,hD⟩ := ex
    let h : Nonempty (Layer 3 2 (tag (t.1,b))) := ⟨D⟩
    refine ⟨(t.1,b),Set.mem_univ _,?_⟩
    simp only [decode,dif_pos h]
    rw [←hD]
    exact Quotient.sound (finiteGrp_iso_of_mulEquiv (same_layer h.some D).some)
  apply (Set.ncard_le_ncard inc (Set.finite_univ.image _)).trans
    ((Set.ncard_image_le (s:=Set.univ) (f:=decode)).trans ?_)
  simp [T, Nat.card_eq_fintype_card, card_triSlot]

end Erdos1160Certificate.Cube.SignedLayers

-- Source module LayerPatterns
namespace Erdos1160Certificate.Cube.SignedLayers
open OfficialCount Upper
def pattern (i : Fin 4) : Bool × (TriSlot 2 → C 3) :=
  (decide (i≠0), fun s =>
    if ((i=0 ∨ i=2) ∧ s.val.1=0 ∧ s.val.2=0) ∨
       (i=3 ∧ s.val.1=1 ∧ s.val.2=1) then Multiplicative.ofAdd (1:ZMod 3) else 1)

theorem four_tags (h : ∀ X : FiniteGrp.{0}, Nat.card X=3^4 →
    Nat.card (X ⧸ frattini X)=3^3 → ∃ i : Fin 4, ∃ A : Layer 3 2 (pattern i), A.grp=X) :
    (rankClasses 3 4 3).ncard ≤ 4 := by
  classical
  let T (i : Fin 4) := Layer 3 2 (pattern i)
  let decode (i : Fin 4) : IsoClass := if e : Nonempty (T i) then classOf e.some.grp else classOf (FiniteGrp.of Unit)
  have sub : rankClasses 3 4 3 ⊆ Set.range decode := by
    rintro _ ⟨X,⟨hc,hq⟩,rfl⟩
    obtain ⟨i,A,rfl⟩ := h X hc hq
    let e : Nonempty (T i) := ⟨A⟩
    refine ⟨i,?_⟩
    simp only [decode,dif_pos e]
    exact Quotient.sound (finiteGrp_iso_of_mulEquiv (same_layer e.some A).some)
  exact (Set.ncard_le_ncard sub (Set.finite_range _)).trans (by
    simpa only [Set.image_univ, Set.ncard_univ, Nat.card_fin] using
      (Set.ncard_image_le (f:=decode) (s:=Set.univ)))

end Erdos1160Certificate.Cube.SignedLayers

-- Source module LayerShears
namespace Erdos1160Certificate.Cube.SignedLayers
open Upper
open scoped commutatorElement

abbrev Tag := Bool × (TriSlot 2 → C 3)

def entry (v : TriSlot 2 → C 3) (i j : Fin 3) : C 3 :=
  if h : i < j then v (position i j h) else if h : j < i then (v (position j i h))⁻¹ else 1

theorem entry_spec {t : Tag} (A : Layer 3 2 t) (i j : Fin 3) :
    cyclicIncl A.z A.ord (entry t.2 i j) = ⁅A.y i,A.y j⁆ := by
  by_cases h : i < j
  · rw [entry,dif_pos h]; exact A.comm i j h
  · by_cases h' : j < i
    · simp only [entry,dif_neg h,dif_pos h',map_inv]
      rw [←commutatorElement_inv (g₁:=A.y j) (g₂:=A.y i)]
      exact congrArg Inv.inv (A.comm j i h')
    · have eq : i=j := by omega
      subst j
      simp [entry]

theorem comm_central {t : Tag} (A : Layer 3 2 t) (i j : Fin 3) :
    ⁅A.y i,A.y j⁆ ∈ Subgroup.center A.grp := by
  rw [←entry_spec A]
  exact (Subgroup.center A.grp).pow_mem A.cen _

/-- Right-multiply generator j by generator i. -/
def shearTag (i j : Fin 3) (v : TriSlot 2 → C 3) (s : TriSlot 2) : C 3 :=
  let a := s.val.1.castSucc
  let b := s.val.2.succ
  if a=j then v s * entry v i b else if b=j then v s * entry v a i else v s

theorem shear_layer {t : Tag} (A : Layer 3 2 t)
    (cx : Nat.card A.grp=3^4) (rq : Nat.card (A.grp ⧸ frattini A.grp)=3^3)
    (i j : Fin 3) (ne : i≠j) (enabled : i≠0 ∨ t.1=false) :
    ∃ B : Layer 3 2 (t.1, shearTag i j t.2), B.grp=A.grp := by
  let y (k : Fin 3) := if k=j then A.y j * A.y i else A.y k
  have unchanged : y i = A.y i := by simp [y,ne]
  have newj : y j = A.y j * A.y i := by simp [y]
  have gen : Function.Surjective (FreeGroup.lift y) := by
    apply FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr
    apply top_unique
    rw [← FreeGroup.lift_surjective_iff_closure_range_eq_top.mp A.gen]
    let L := Subgroup.closure (Set.range y)
    have mem (k) : y k ∈ L := Subgroup.subset_closure (Set.mem_range_self k)
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨k,rfl⟩
    change A.y k ∈ L
    by_cases h : k=j
    · subst k
      have hc := L.mul_mem (mem j) (L.inv_mem (mem i))
      rw [unchanged,newj] at hc
      simpa only [mul_inv_cancel_right] using hc
    · simpa only [y,if_neg h] using mem k
  obtain ⟨qp,qc⟩ := FrattiniGenerators.elementary_quotient (IsPGroup.of_card (p:=3) cx)
  refine ⟨⟨A.grp,y,A.z,A.ord,A.cen,gen,tuple_ker_le qp qc rq y gen,?_,?_⟩,rfl⟩
  · intro k
    by_cases h : k=j
    · subst k
      let w := ⁅A.y i,A.y j⁆
      have wc : w ∈ Subgroup.center A.grp := comm_central A i j
      have hmove : A.y i * A.y j = w*(A.y j*A.y i) := by simp [w,commutatorElement_def,mul_assoc]
      have w3 : w^3=1 := by
        have hz : A.z^3=1 := by simpa only [A.ord] using pow_orderOf_eq_one A.z
        have wv : w=A.z^(entry t.2 i j).toAdd.val := (entry_spec A i j).symm
        rw [wv,pow_right_comm,hz,one_pow]
      have hi : A.y i^3=1 := by
        rcases enabled with hi|ht
        · simp [A.powers,hi]
        · simp [A.powers,ht]
      rw [newj,class_two_power _ _ w hmove wc 3,show Nat.choose 3 2=3 by decide,w3,hi,one_mul,mul_one]
      exact A.powers j
    · simpa only [y,if_neg h] using A.powers k
  · intro a b h
    let pos := position a b h
    have lo : pos.val.1.castSucc=a := rfl
    have hi : pos.val.2.succ=b := by apply Fin.ext; change b.val-1+1=b.val; omega
    have eq0 : cyclicIncl A.z A.ord (t.2 pos)=⁅A.y a,A.y b⁆ := A.comm a b h
    change cyclicIncl _ _ (shearTag i j t.2 pos) = ⁅y a,y b⁆
    simp only [shearTag,lo,hi]
    by_cases ha : a=j
    · have hb : b≠j := by omega
      rw [if_pos ha,map_mul,eq0,entry_spec A]
      simp only [y,if_true,if_neg hb,ha]
      rw [commutatorElement_mul_left_eq_conj_mul, (show Commute (A.y j) ⁅A.y i,A.y b⁆ from Subgroup.mem_center_iff.mp (comm_central A i b) (A.y j)).mul_inv_cancel]
      exact Subgroup.mem_center_iff.mp (comm_central A i b) ⁅A.y j,A.y b⁆
    · rw [if_neg ha]
      by_cases hb : b=j
      · rw [if_pos hb,map_mul,eq0,entry_spec A]
        simp only [y,if_neg ha,if_true,hb]
        rw [commutatorElement_mul_right_eq_mul_conj]
        have ce : Commute (A.y j) ⁅A.y a,A.y i⁆ := Subgroup.mem_center_iff.mp (comm_central A a i) (A.y j)
        simp only [mul_assoc] at ⊢
        rw [←mul_assoc (A.y j), ce.mul_inv_cancel]
      · simpa only [if_neg hb,y,if_neg ha] using eq0

end Erdos1160Certificate.Cube.SignedLayers

-- Source module LayerPathPlan
namespace Erdos1160Certificate.Cube.SignedLayers

def plan (flag : Bool) (k : Fin 27) : List ℕ × Fin 4 :=
  let entries : List (List ℕ × Fin 4) := if flag then [
      ([], 1),
      ([], 2),
      ([6], 2),
      ([5, 3, 3], 2),
      ([3, 3], 2),
      ([3, 6], 2),
      ([5, 5, 3], 2),
      ([3], 2),
      ([5, 3], 2),
      ([], 3),
      ([4], 3),
      ([4, 4], 3),
      ([2, 2], 3),
      ([2, 2, 4], 3),
      ([3, 4, 4], 3),
      ([2], 3),
      ([2, 4], 3),
      ([2, 4, 4], 3),
      ([6], 3),
      ([4, 4, 6], 3),
      ([4, 6], 3),
      ([2, 6], 3),
      ([2, 4, 4, 6], 3),
      ([2, 4, 6], 3),
      ([6, 2], 3),
      ([5, 6, 2], 3),
      ([4, 6, 2], 3)] else [
      ([], 0),
      ([], 0),
      ([6], 0),
      ([5, 3, 3], 0),
      ([3, 3], 0),
      ([3, 6], 0),
      ([5, 5, 3], 0),
      ([3], 0),
      ([5, 3], 0),
      ([4, 4, 1], 0),
      ([1], 0),
      ([4, 1], 0),
      ([4, 3, 4, 1], 0),
      ([1, 3, 3], 0),
      ([3, 4, 1], 0),
      ([0, 5, 5, 3], 0),
      ([0, 3], 0),
      ([0, 5, 3], 0),
      ([4, 1, 1], 0),
      ([1, 1], 0),
      ([1, 6], 0),
      ([0, 5, 3, 3], 0),
      ([0, 3, 3], 0),
      ([0, 3, 6], 0),
      ([4, 0, 0, 3], 0),
      ([0, 0, 3], 0),
      ([1, 5, 3], 0)]
  entries[k.val]?.getD ([],0)

end Erdos1160Certificate.Cube.SignedLayers

-- Source module LayerPaths
namespace Erdos1160Certificate.Cube.SignedLayers

private def p0 : TriSlot 2 := ⟨(0,0),by decide⟩
private def p1 : TriSlot 2 := ⟨(0,1),by decide⟩
private def p2 : TriSlot 2 := ⟨(1,1),by decide⟩

def encode (v : TriSlot 2 → C 3) : Fin 27 :=
  ⟨(v p0).toAdd.val + 3*(v p1).toAdd.val + 9*(v p2).toAdd.val, by
    have := (v p0).toAdd.val_lt; have := (v p1).toAdd.val_lt; have := (v p2).toAdd.val_lt
    omega⟩

def unpack (k : Fin 27) (s : TriSlot 2) : C 3 := Multiplicative.ofAdd
  (if s.val.1=1 then ((k.val/9 : ℕ) : ZMod 3)
   else if s.val.2=1 then ((k.val/3 : ℕ) : ZMod 3)
   else (k.val : ZMod 3))

theorem unpack_encode (v : TriSlot 2 → C 3) : unpack (encode v) = v := by
  funext s
  have h0 := (v p0).toAdd.val_lt
  have h1 := (v p1).toAdd.val_lt
  have h2 := (v p2).toAdd.val_lt
  have cases : s=p0 ∨ s=p1 ∨ s=p2 := by
    obtain ⟨⟨a,b⟩,hab⟩ := s
    change a≤b at hab
    fin_cases a <;> fin_cases b <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact False.elim ((by decide : ¬(1:Fin 2)≤0) hab)
  apply Multiplicative.toAdd.injective
  apply ZMod.val_injective 3
  rcases cases with rfl|rfl|rfl
  · change ((↑((v p0).toAdd.val + 3*(v p1).toAdd.val + 9*(v p2).toAdd.val) : ZMod 3)).val=_
    rw [ZMod.val_natCast]; omega
  · change ((↑(((v p0).toAdd.val + 3*(v p1).toAdd.val + 9*(v p2).toAdd.val)/3) : ZMod 3)).val=_
    rw [ZMod.val_natCast]; omega
  · change ((↑(((v p0).toAdd.val + 3*(v p1).toAdd.val + 9*(v p2).toAdd.val)/9) : ZMod 3)).val=_
    rw [ZMod.val_natCast]; omega

def endpoints (m : ℕ) : Fin 3 × Fin 3 :=
  match m with
  | 0 => (0,1) | 1 => (0,2) | 2 => (1,0) | 3 => (1,2) | 4 => (2,0) | _ => (2,1)

def moved (m : ℕ) (t : Tag) : Tag :=
  if m=6 then (t.1, signTag (fun j => decide (j=1)) t.2) else
  let ij := endpoints m
  if ij.1≠ij.2 ∧ (ij.1≠0 ∨ t.1=false) then (t.1, shearTag ij.1 ij.2 t.2) else t

theorem move_layer {t : Tag} (A : Layer 3 2 t)
    (cx : Nat.card A.grp=3^4) (rq : Nat.card (A.grp ⧸ frattini A.grp)=3^3) (m : ℕ) :
    ∃ B : Layer 3 2 (moved m t), B.grp=A.grp := by
  let P (u : Tag) : Prop := ∃ B : Layer 3 2 u, B.grp=A.grp
  change P (moved m t)
  by_cases hs : m=6
  · have eq : moved m t = (t.1,signTag (fun j => decide (j=1)) t.2) := by simp [moved,hs]
    rw [eq]; exact signed_layer A cx rq _
  · by_cases h : (endpoints m).1≠(endpoints m).2 ∧ ((endpoints m).1≠0 ∨ t.1=false)
    · have eq : moved m t = (t.1,shearTag (endpoints m).1 (endpoints m).2 t.2) := by simp [moved,hs,h]
      rw [eq]; exact shear_layer A cx rq _ _ h.1 h.2
    · have eq : moved m t=t := by simp [moved,hs,h]
      rw [eq]; exact ⟨A,rfl⟩

def walk (t : Tag) : List ℕ → Tag
  | [] => t
  | m::ms => walk (moved m t) ms

theorem walk_layer {t : Tag} (A : Layer 3 2 t)
    (cx : Nat.card A.grp=3^4) (rq : Nat.card (A.grp ⧸ frattini A.grp)=3^3) (ms : List ℕ) :
    ∃ B : Layer 3 2 (walk t ms), B.grp=A.grp := by
  induction ms generalizing t with
  | nil => exact ⟨A,rfl⟩
  | cons m ms ih =>
    obtain ⟨B,hB⟩ := move_layer A cx rq m
    have cb : Nat.card B.grp=3^4 := hB ▸ cx
    have rb : Nat.card (B.grp ⧸ frattini B.grp)=3^3 := hB ▸ rq
    obtain ⟨Z,hZ⟩ := ih B cb rb
    exact ⟨Z,hZ.trans hB⟩

def tagIndex (t : Tag) : Bool × Fin 27 := (t.1,encode t.2)

theorem eq_of_index {u v : Tag} (h : tagIndex u=tagIndex v) : u=v := by
  apply Prod.ext
  · exact congrArg (fun a : Bool × Fin 27 => a.1) h
  have h2 := congrArg Prod.snd h
  change encode u.2 = encode v.2 at h2
  exact (unpack_encode u.2).symm.trans ((congrArg unpack h2).trans (unpack_encode v.2))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem check_paths : ∀ (s : Bool) (k : Fin 27), (s=true ∨ k≠0) →
    tagIndex (walk (s,unpack k) (plan s k).1) = tagIndex (pattern (plan s k).2) := by decide +kernel

theorem normalize_table {t : Tag} (nz : t.1=true ∨ encode t.2≠0)
    (A : Layer 3 2 t) (cx : Nat.card A.grp=3^4) (rq : Nat.card (A.grp ⧸ frattini A.grp)=3^3) :
    ∃ k : Fin 4, ∃ B : Layer 3 2 (pattern k), B.grp=A.grp := by
  have ht := eq_of_index (check_paths t.1 (encode t.2) nz)
  rw [unpack_encode] at ht
  have h' : walk t (plan t.1 (encode t.2)).1=pattern (plan t.1 (encode t.2)).2 := ht
  obtain ⟨B,hB⟩ := walk_layer A cx rq (plan t.1 (encode t.2)).1
  refine ⟨(plan t.1 (encode t.2)).2,?_⟩
  rw [← h']; exact ⟨B,hB⟩

end Erdos1160Certificate.Cube.SignedLayers

-- Source module LayerNonzero
namespace Erdos1160Certificate.Cube.SignedLayers
open Upper OfficialCount
open scoped commutatorElement

theorem nonzero_layer {t : Bool × (TriSlot 2 → C 3)} (A : Layer 3 2 t)
    (h : Nat.card A.grp=81) (hf : t.1=false) : t.2≠1 := by
  intro hz
  let f := FreeGroup.lift A.y
  let N := ElementaryPresentation.relationsKernel 3 3
  have kill : N ≤ f.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨⟨⟨i,j⟩,hij⟩,rfl⟩
    change f (if i=j then (FreeGroup.of i)^3 else ⁅FreeGroup.of i,FreeGroup.of j⁆)=1
    by_cases eq : i=j
    · simp [f,eq,A.powers,hf]
    · have lt : i<j := by change i≤j at hij; omega
      have c := A.comm i j lt
      rw [hz] at c
      simpa [f,eq,map_commutatorElement] using c.symm
  let g := QuotientGroup.lift N f kill
  have onto : Function.Surjective g := by
    intro x
    obtain ⟨v,hv⟩ := A.gen x
    exact ⟨QuotientGroup.mk v,hv⟩
  have hd := Subgroup.card_dvd_of_surjective g onto
  have he := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective
    (ElementaryPresentation.eval 3 3) (ElementaryPresentation.eval_surjective 3 3)).toEquiv
  change Nat.card A.grp ∣ Nat.card (ElementaryPresentation.Free 3 ⧸ N) at hd
  rw [h,show N=(ElementaryPresentation.eval 3 3).ker from ElementaryPresentation.kernel 3 3, he] at hd
  change 81 ∣ Nat.card (Fin 3 → ZMod 3) at hd
  rw [Nat.card_fun, Nat.card_fin,Nat.card_zmod] at hd
  norm_num at hd

end Erdos1160Certificate.Cube.SignedLayers

-- Source module FourLayers
namespace Erdos1160Certificate.Cube.SignedLayers
open Upper

theorem rank_three_at_most_four : (rankClasses 3 4 3).ncard ≤ 4 := by
  apply four_tags
  intro X cx rq
  obtain ⟨t,A,rfl⟩ := layer_exists (p:=3) (d:=2) (by decide) X cx rq
  apply normalize_table _ A cx rq
  cases hs : t.1 with
  | true => exact Or.inl rfl
  | false =>
    right; intro h
    have hz := unpack_encode t.2
    rw [h] at hz
    have h0 : unpack 0 = 1 := by
      funext x
      simp [unpack]
    exact nonzero_layer A cx hs (hz.symm.trans h0)

end Erdos1160Certificate.Cube.SignedLayers

-- Source module Order243Standalone
namespace Erdos1160Certificate.Upper
open OfficialCount

/-- Count the four non-extreme Frattini fibers needed at orders 81 and 243. -/
theorem standalone_243 : (classesOfOrder 243).ncard ≤ (classesOfOrder 256).ncard :=
  order243_from_41_and_four rank_two_41 Cube.SignedLayers.rank_three_at_most_four

end Erdos1160Certificate.Upper

-- Source module Order729SelfContained
namespace Erdos1160Certificate.Upper
open OfficialCount

theorem order729_comparison :
    (classesOfOrder 729).ncard ≤ (classesOfOrder 1024).ncard := by
  let C a d := (rankClasses 3 a d).ncard
  have step (a d : ℕ) (hd : 0<d) (hda : d≤a) :
      C (a+1) d ≤ C a d * ((3^(rankStepExponent d a)-1)/(3-1)) :=
    projective_rank_step_explicit hd hda
  have c32 : C 3 2 ≤ 3 := Cube.cube_rank_two (p:=3) (by decide)
  have c42 : C 4 2 ≤ C 3 2 * ((3^4-1)/(3-1)) :=
    projective_rank_step (by decide) (by decide) (Cube.rank_two_cube_presentation (by decide))
  have c43 : C 4 3 ≤ 16 := Cube.SignedLayers.rank3_order81
  have c52 : C 5 2 ≤ C 4 2 * ((3^6-1)/(3-1)) :=
    projective_rank_step (by decide) (by decide) (Cube.rank_two_fourth_presentation (by decide))
  have c62 := step 5 2 (by decide) (by decide)
  have c53 := step 4 3 (by decide) (by decide)
  have c63 := step 5 3 (by decide) (by decide)
  have c54 : C 5 4 ≤ 2*3^6 := Cube.first_central_count (p:=3) (by decide) 3
  have c64 := step 5 4 (by decide) (by decide)
  have c65 : C 6 5 ≤ 2*3^10 := Cube.first_central_count (p:=3) (by decide) 4
  have c61 : C 6 1 ≤ 1 := rank_one_count (p:=3) 6
  have c66 : C 6 6 ≤ 1 := rank_full_count (p:=3) 6
  have sum := all_classes_le_rank_sum (p:=3) (a:=6) (by decide)
  change _ ≤ ∑ d ∈ Finset.Icc 1 6, C 6 d at sum
  rw [show Finset.Icc 1 6 = ({1,2,3,4,5,6}:Finset ℕ) by decide] at sum
  simp at sum
  norm_num [rankStepExponent] at c42 c52 c62 c53 c63 c54 c64 c65 sum
  have lo := SharpBinary.lower1024
  omega

end Erdos1160Certificate.Upper

-- Source module FourthOrder
namespace Erdos1160Certificate.Cube
open Upper OfficialCount

/-- A uniform four-rank count for odd groups of order p^4. -/
theorem fourth_count {p : ℕ} [Fact p.Prime] (odd : Odd p) :
    (classesOfOrder (p^4)).ncard ≤ 2 + 3*p^4 + 2*p^3 := by
  have sum := all_classes_le_rank_sum (p:=p) (a:=4) (by decide)
  have r1 := rank_one_count (p:=p) 4
  have r2 := rank_two_fourth_count odd
  have r3 : (rankClasses p 4 3).ncard ≤ 2*p^3 := first_central_count odd 2
  have r4 := rank_full_count (p:=p) 4
  rw [show Finset.Icc 1 4 = ({1,2,3,4} : Finset ℕ) by decide] at sum
  simp at sum
  omega

theorem order81 : (classesOfOrder 81).ncard ≤ 299 :=
  fourth_count (p:=3) (by decide)

theorem order81_comparison : (classesOfOrder 81).ncard ≤ (classesOfOrder 128).ncard :=
  order81.trans ((by decide : 299 ≤ 315).trans SharpBinary.lower128)

end Erdos1160Certificate.Cube

-- Source module HallAt
namespace Erdos1160Certificate.Hall

def HallAt {G : Type*} [Group G] (p : ℕ) (K : Subgroup G) : Prop :=
    Nat.Coprime p (Nat.card K) ∧ ∃ e : ℕ, K.index = p^e

end Erdos1160Certificate.Hall

-- Source module SylowRestrictions
namespace Erdos1160Certificate.SylowRestrictions
open Erdos1160Certificate.LiftAction

variable {H I : Type*} [Group H]

/-- Automorphisms preserving each component of a tuple, with the indices fixed. -/
def tupleStabilizer (S : I → Subgroup H) : Subgroup (MulAut H) where
  carrier := {a | ∀ i x, a x ∈ S i ↔ x ∈ S i}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' {a b} ha hb i x := (ha i (b x)).trans (hb i x)
  inv_mem' {a} ha i x := by simpa only [MulAut.inv_apply, MulEquiv.apply_symm_apply] using (ha i (a.symm x)).symm

def restriction (S : I → Subgroup H) (a : tupleStabilizer S) (i : I) : MulAut (S i) where
  toFun x := ⟨a.val x, (a.property i x).mpr x.property⟩
  invFun x := ⟨a.val.symm x, (a.property i _).mp (by simp)⟩
  left_inv x := Subtype.ext (a.val.symm_apply_apply x)
  right_inv x := Subtype.ext (a.val.apply_symm_apply x)
  map_mul' x y := Subtype.ext (a.val.map_mul x y)

/-- Restrict each automorphism to the chosen tuple of subgroups. -/
def restrictionHom (S : I → Subgroup H) : tupleStabilizer S →* ((i : I) → MulAut (S i)) where
  toFun := restriction S
  map_one' := by funext i; ext x; rfl
  map_mul' a b := by funext i; ext x; rfl

theorem restriction_injective (S : I → Subgroup H)
    (gen : Subgroup.closure (⋃ i, (S i : Set H)) = ⊤) :
    Function.Injective (restrictionHom S) := by
  intro a b h
  apply Subtype.ext
  apply MulEquiv.ext
  intro x
  have hem : a.val.toMonoidHom = b.val.toMonoidHom := by
    apply MonoidHom.eq_of_eqOn_dense gen
    intro y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
    exact congrArg (fun f : (j : I) → MulAut (S j) => ((f i ⟨y,hi⟩ : S i) : H)) h
  exact DFunLike.congr_fun hem x

def outerProjection (S : I → Subgroup H) : tupleStabilizer S →* (MulAut H ⧸ inner H) :=
  (QuotientGroup.mk' (inner H)).comp (tupleStabilizer S).subtype

/-- The Hall basis hypothesis is stated as simultaneous inner conjugacy
of all component images. -/
def InnerTransitive (S : I → Subgroup H) : Prop :=
  ∀ a : MulAut H, ∃ h : H, ∀ i, (S i).map a.toMonoidHom = (S i).map (MulAut.conj h).toMonoidHom

theorem projection_surjective (S : I → Subgroup H) (hall : InnerTransitive S) :
    Function.Surjective (outerProjection S) := by
  intro x
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨h, hh⟩ := hall a
  let b := (MulAut.conj h)⁻¹ * a
  have hb : b ∈ tupleStabilizer S := by
    intro i y
    have heq : a y ∈ (S i).map a.toMonoidHom ↔ a y ∈ (S i).map (MulAut.conj h).toMonoidHom :=
      Iff.of_eq (congrArg (fun T : Subgroup H => a y ∈ T) (hh i))
    simpa only [b, MulAut.mul_apply, MulAut.inv_apply, Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply] using heq.symm
  refine ⟨⟨b,hb⟩,?_⟩
  change QuotientGroup.mk ((MulAut.conj h)⁻¹*a) = QuotientGroup.mk a
  have h1 : (QuotientGroup.mk (MulAut.conj h) : MulAut H ⧸ inner H) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨h,rfl⟩
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, h1, inv_one, one_mul]

/-- All outer automorphisms have tuple-preserving representatives. Lagrange
on the restriction map and on the quotient yields divisibility of orders. -/
theorem outer_card_dvd [Fintype I] (S : I → Subgroup H)
    (gen : Subgroup.closure (⋃ i, (S i : Set H)) = ⊤) (hall : InnerTransitive S) :
    Nat.card (MulAut H ⧸ inner H) ∣ ∏ i : I, Nat.card (MulAut (S i)) := by
  have h1 := Subgroup.card_dvd_of_surjective (outerProjection S) (projection_surjective S hall)
  have h2 := Subgroup.card_dvd_of_injective (restrictionHom S) (restriction_injective S gen)
  simpa only [Nat.card_pi] using h1.trans h2

/-- Representatives of the full Sylow orders generate a finite group; this
step does not require compatibility between the representatives. -/
theorem generating_of_primeParts [Finite H] (S : I → Subgroup H)
    (full : ∀ p : ℕ, p.Prime → p ∣ Nat.card H →
      ∃ i, p^(Nat.card H).factorization p ∣ Nat.card (S i)) :
    Subgroup.closure (⋃ i, (S i : Set H)) = ⊤ := by
  let K := Subgroup.closure (⋃ i, (S i : Set H))
  apply K.card_eq_iff_eq_top.mp
  apply Nat.dvd_antisymm K.card_subgroup_dvd_card
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hd
  by_cases hk : k = 0
  · simp [hk]
  obtain ⟨i, hi⟩ := full p hp ((dvd_pow_self p hk).trans hd)
  have incl : S i ≤ K := fun x hx => Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨i,hx⟩)
  exact (Nat.pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hd)).trans
    (hi.trans (Subgroup.card_dvd_of_le incl))

/-- The remaining Hall-system input for the actual Sylow tuple is
simultaneous inner conjugacy of its automorphism images. -/
theorem sylow_outer_card_dvd [Finite H]
    (S : (i : (Nat.card H).primeFactors) → Sylow i.val H)
    (hall : InnerTransitive (fun i => (S i).toSubgroup)) :
    Nat.card (MulAut H ⧸ inner H) ∣ ∏ i, Nat.card (MulAut ((S i).toSubgroup)) := by
  apply outer_card_dvd _ _ hall
  apply generating_of_primeParts
  intro p hp hd
  let i : (Nat.card H).primeFactors := ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hd, Nat.card_pos.ne'⟩⟩
  have : Fact i.val.Prime := ⟨hp⟩
  exact ⟨i, (S i).card_eq_multiplicity ▸ dvd_rfl⟩

end Erdos1160Certificate.SylowRestrictions

-- Source module HallCRT
namespace Erdos1160Certificate.SylowRestrictions

variable {G I : Type*} [Group G] [Finite G] [Fintype I]

/-- Pairwise coprime indices multiply even for nonnormal subgroups. -/
theorem coprime_index_intersection (K : I → Subgroup G)
    (hc : Pairwise fun i j => (K i).index.Coprime (K j).index) :
    (⨅ i, K i).index = ∏ i, (K i).index := by
  classical
  apply le_antisymm (Subgroup.index_iInf_le K)
  apply Nat.le_of_dvd (show 0 < (⨅ i, K i).index from Nat.card_pos)
  rw [← Finset.lcm_eq_prod (s := Finset.univ) (f := fun i => (K i).index)
    (fun i _ j _ hij => hc hij)]
  exact Finset.lcm_dvd fun i _ => Subgroup.index_dvd_of_le (iInf_le K i)

/-- Every tuple of left cosets has a shared representative, without normality. -/
theorem simultaneous_coset_representative (K : I → Subgroup G)
    (hc : Pairwise fun i j => (K i).index.Coprime (K j).index) (s : I → G) :
    ∃ g : G, ∀ i, (s i)⁻¹ * g ∈ K i := by
  classical
  let E := Subgroup.quotientiInfEmbedding K
  have heq : Nat.card (G ⧸ ⨅ i, K i) = Nat.card ((i : I) → G ⧸ K i) := by
    rw [Nat.card_pi]; exact coprime_index_intersection K hc
  have h := (Nat.bijective_iff_injective_and_card E).2 ⟨E.injective, heq⟩
  obtain ⟨z,hz⟩ := h.surjective (fun i => (QuotientGroup.mk (s i) : G ⧸ K i))
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective z
  refine ⟨g, fun i => QuotientGroup.eq.mp ?_⟩
  exact (congrFun hz i).symm

theorem inner_of_coprime_indices (K : I → Subgroup G)
    (hc : Pairwise fun i j => (K i).index.Coprime (K j).index)
    (individual : ∀ a : MulAut G, ∀ i, ∃ g : G,
      (K i).map a.toMonoidHom = (K i).map (MulAut.conj g).toMonoidHom) :
    InnerTransitive K := by
  intro a
  choose s hs using individual a
  obtain ⟨g,hg⟩ := simultaneous_coset_representative K hc s
  refine ⟨g,fun i => ?_⟩
  rw [hs i]
  let u := (s i)⁻¹ * g
  have hfix := Subgroup.mem_normalizer_iff_map_conj_eq.mp
    (Subgroup.le_normalizer (hg i))
  have hg' : s i*u=g := by simp [u]
  have hcomp : (MulAut.conj (s i * u)).toMonoidHom =
      (MulAut.conj (s i)).toMonoidHom.comp (MulAut.conj u).toMonoidHom := by
    ext y; simp [MulAut.conj_apply, mul_assoc]
  rw [← hg', hcomp, ← Subgroup.map_map, show (K i).map (MulAut.conj u).toMonoidHom = _ from hfix]


/-- Intersect all complements other than the one labelled by the desired prime. -/
def rest (K : I → Subgroup G) (i : I) : Subgroup G := ⨅ j : {j : I // j ≠ i}, K j.val

theorem rest_card (K : I → Subgroup G)
    (hc : Pairwise fun i j => (K i).index.Coprime (K j).index)
    (full : Nat.card G = ∏ i, (K i).index) (i : I) :
    Nat.card (rest K i) = (K i).index := by
  classical
  have h := (rest K i).card_mul_index
  have hrest : (rest K i).index = ∏ j ∈ Finset.univ.erase i, (K j).index := by
    change (⨅ j : {j : I // j ≠ i}, K j.val).index = _
    rw [coprime_index_intersection (fun j : {j : I // j ≠ i} => K j.val)
      (fun j k hjk => hc (Subtype.coe_ne_coe.mpr hjk))]
    exact (Finset.prod_subtype (Finset.univ.erase i) (fun j => by simp) (fun j => (K j).index)).symm
  have hprod : (K i).index * (rest K i).index = Nat.card G := by
    rw [hrest, full]
    exact Finset.mul_prod_erase Finset.univ (fun j => (K j).index) (Finset.mem_univ i)
  exact Nat.eq_of_mul_eq_mul_right (show 0 < (rest K i).index from Nat.card_pos) (h.trans hprod.symm)

omit [Finite G] [Fintype I] in
theorem inner_rest (K : I → Subgroup G) (hK : InnerTransitive K) : InnerTransitive (rest K) := by
  intro a
  obtain ⟨g,hg⟩ := hK a
  refine ⟨g,fun i => ?_⟩
  ext x
  simp only [rest,Subgroup.mem_map_equiv,Subgroup.mem_iInf]
  apply forall_congr'
  intro j
  have h := SetLike.ext_iff.mp (hg j.val) x
  simpa only [Subgroup.mem_map_equiv] using h

/-- Ordinary per-prime Hall complement existence/conjugacy suffices to produce a single
simultaneously inner-transitive family of full-order Sylow components. -/
theorem sylows_from_individual_complements (K : (Nat.card G).primeFactors → Subgroup G)
    (hi : ∀ i, (K i).index = i.val ^ (Nat.card G).factorization i.val)
    (individual : ∀ a : MulAut G, ∀ i, ∃ g : G,
      (K i).map a.toMonoidHom = (K i).map (MulAut.conj g).toMonoidHom) :
    ∃ S : (i : (Nat.card G).primeFactors) → Sylow i.val G,
      InnerTransitive (fun i => (S i).toSubgroup) := by
  classical
  have hc : Pairwise fun i j => (K i).index.Coprime (K j).index := by
    intro i j h
    rw [hi i,hi j]
    exact Nat.pairwise_coprime_pow_primeFactors_factorization (n := Nat.card G) h
  have full : Nat.card G = ∏ i, (K i).index := by
    simp only [hi]
    exact Nat.prod_primeFactors_coe_pow_factorization Nat.card_pos.ne'
  let S (i : (Nat.card G).primeFactors) : Sylow i.val G :=
    let : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
    Sylow.ofCard (rest K i) ((rest_card K hc full i).trans (hi i))
  exact ⟨S,inner_rest K (inner_of_coprime_indices K hc individual)⟩

end Erdos1160Certificate.SylowRestrictions

-- Source module SylowPair
namespace Erdos1160Certificate.SylowRestrictions
open Subgroup

variable {H : Type*} [Group H] [Finite H] {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

def pairTuple (P : Sylow p H) (Q : Sylow q H) : Bool → Subgroup H
  | false => P
  | true => Q

/-- Independent conjugators for two complementary Sylows can be chosen equal. -/
theorem pair_inner (P : Sylow p H) (Q : Sylow q H)
    (hcomp : IsComplement' (P : Subgroup H) (Q : Subgroup H)) :
    InnerTransitive (pairTuple P Q) := by
  intro a
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq H P (P.mapSurjective (f:=a.toMonoidHom) a.surjective)
  obtain ⟨h,hh⟩ := MulAction.exists_smul_eq H Q (Q.mapSurjective (f:=a.toMonoidHom) a.surjective)
  obtain ⟨⟨u,v⟩, huv⟩ := hcomp.2 (g⁻¹*h)
  change (u:H)*(v:H)=g⁻¹*h at huv
  have equ : g*(u:H) = h*((v:H)⁻¹) := by
    calc
      _ = g*((u:H)*(v:H))*(v:H)⁻¹ := by group
      _ = _ := by rw [huv]; group
  refine ⟨g*(u:H),?_⟩
  intro i
  cases i with
  | false =>
    have hu : (u:H) • P = P := Sylow.smul_eq_iff_mem_normalizer.mpr (Subgroup.le_normalizer u.property)
    have he : (g*(u:H)) • P = P.mapSurjective (f:=a.toMonoidHom) a.surjective := by rw [mul_smul,hu,hg]
    exact congrArg Sylow.toSubgroup he.symm
  | true =>
    have hv : ((v:H)⁻¹) • Q = Q := Sylow.smul_eq_iff_mem_normalizer.mpr
      (Subgroup.le_normalizer (Q.inv_mem v.property))
    have he : (g*(u:H)) • Q = Q.mapSurjective (f:=a.toMonoidHom) a.surjective := by rw [equ,mul_smul,hv,hh]
    exact congrArg Sylow.toSubgroup he.symm

omit [Finite H] [Fact p.Prime] [Fact q.Prime] in
theorem pair_generates (P : Sylow p H) (Q : Sylow q H)
    (hcomp : IsComplement' (P : Subgroup H) (Q : Subgroup H)) :
    closure (⋃ i, (pairTuple P Q i : Set H)) = ⊤ := by
  apply eq_top_iff.mpr
  intro g _
  obtain ⟨⟨u,v⟩,rfl⟩ := hcomp.2 g
  exact mul_mem (subset_closure (Set.mem_iUnion.mpr ⟨false,u.property⟩))
    (subset_closure (Set.mem_iUnion.mpr ⟨true,v.property⟩))

theorem pair_outer_dvd (P : Sylow p H) (Q : Sylow q H)
    (hc : Nat.card P * Nat.card Q = Nat.card H) (hcop : Nat.Coprime (Nat.card P) (Nat.card Q)) :
    Nat.card (MulAut H ⧸ LiftAction.inner H) ∣ Nat.card (MulAut P) * Nat.card (MulAut Q) := by
  have comp := isComplement'_of_coprime hc hcop
  have h := outer_card_dvd (pairTuple P Q) (pair_generates P Q comp) (pair_inner P Q comp)
  rw [Fintype.prod_bool] at h
  rw [mul_comm]
  exact h

end Erdos1160Certificate.SylowRestrictions

-- Source module OuterArithmetic
namespace Erdos1160Certificate.Upper
open SylowRestrictions

def localVal (p q e : ℕ) := if p=q then e*(e-1)/2 else
    ∑ i ∈ Finset.range e, (q^(i+1)-1).factorization p

theorem gl_localVal (p q e : ℕ) [Fact q.Prime] :
    (glOrder q e).factorization p = localVal p q e := by
  by_cases he : p=q
  · subst p
    simpa [localVal] using gl_valuation_same q e
  · simpa [localVal,he] using gl_valuation_distinct p q e he

theorem valuation_of_gl_product {k : ℕ} (hk : k ≠ 0) {I : Type*} [Fintype I]
    (prime dim : I → ℕ) (hp : ∀ i, (prime i).Prime)
    (hd : k ∣ ∏ i, glOrder (prime i) (dim i)) (s : ℕ) :
    k.factorization s ≤ ∑ i, localVal s (prime i) (dim i) := by
  have hn (i : I) : glOrder (prime i) (dim i) ≠ 0 := by
    let _ : Fact (prime i).Prime := ⟨hp i⟩
    exact Nat.card_pos.ne'
  have h := (Nat.factorization_le_iff_dvd hk (Finset.prod_ne_zero_iff.mpr (fun i _ => hn i))).mpr hd s
  rw [Nat.factorization_prod_apply (fun i _ => hn i)] at h
  apply h.trans_eq
  apply Finset.sum_congr rfl
  intro i _
  let _ : Fact (prime i).Prime := ⟨hp i⟩
  exact gl_localVal s (prime i) (dim i)

end Erdos1160Certificate.Upper

-- Source module PairOrders
namespace Erdos1160Certificate.Upper
open SylowRestrictions

theorem two_prime_multiplicities {n p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (h : n=p^a*q^b) :
    n.factorization p=a ∧ n.factorization q=b := by
  subst n
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)]
  simp [hp.factorization_pow, hq.factorization_pow, hne, Ne.symm hne]

theorem two_prime_outer_aut_dvd (H : Type*) [Group H] [Finite H] {p q : ℕ}
    [hp : Fact p.Prime] [hq : Fact q.Prime] (hne : p≠q) (a b : ℕ)
    (card : Nat.card H=p^a*q^b) (P : Sylow p H) (Q : Sylow q H) :
    Nat.card (MulAut H ⧸ LiftAction.inner H) ∣ Nat.card (MulAut P)*Nat.card (MulAut Q) := by
  have hval := two_prime_multiplicities hp.out hq.out hne card
  have hcP : Nat.card P=p^a := P.card_eq_multiplicity.trans (congrArg _ hval.1)
  have hcQ : Nat.card Q=q^b := Q.card_eq_multiplicity.trans (congrArg _ hval.2)
  apply pair_outer_dvd P Q
  · rw [hcP,hcQ,card]
  · rw [hcP,hcQ]
    exact ((Nat.coprime_primes hp.out hq.out).mpr hne).pow_left _ |>.pow_right _

end Erdos1160Certificate.Upper

-- Source module OuterGL
namespace Erdos1160Certificate.Upper
open SylowRestrictions Hall

variable (H : Type*) [Group H] [Finite H]

theorem outer_bound_of_tuple (S : (i : (Nat.card H).primeFactors) → Sylow i.val H)
    (h : InnerTransitive (fun i => (S i).toSubgroup)) (p : ℕ) :
    (Nat.card (MulAut H ⧸ LiftAction.inner H)).factorization p ≤
      ∑ i : (Nat.card H).primeFactors, localVal p i.val ((Nat.card H).factorization i.val) := by
  apply valuation_of_gl_product Nat.card_pos.ne' _ _ (fun i => Nat.prime_of_mem_primeFactors i.property)
  apply (sylow_outer_card_dvd S h).trans
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  let _ : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
  exact pgroup_aut_card_dvd_gl (S i) (S i).card_eq_multiplicity

/-- The complete numerical bound in the two-prime case; no Hall tuple
hypothesis appears in this theorem. -/
theorem two_prime_outer_valuation {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hne : p≠q) (a b : ℕ) (card : Nat.card H=p^a*q^b) (s : ℕ) :
    (Nat.card (MulAut H ⧸ LiftAction.inner H)).factorization s ≤ localVal s p a + localVal s q b := by
  let P : Sylow p H := default
  let Q : Sylow q H := default
  have hv := two_prime_multiplicities hp.out hq.out hne card
  have hp' := pgroup_aut_card_dvd_gl P (P.card_eq_multiplicity.trans (congrArg _ hv.1))
  have hq' := pgroup_aut_card_dvd_gl Q (Q.card_eq_multiplicity.trans (congrArg _ hv.2))
  have h := (two_prime_outer_aut_dvd H hne a b card P Q).trans (Nat.mul_dvd_mul hp' hq')
  have hpz : glOrder p a ≠ 0 := Nat.card_pos.ne'
  have hqz : glOrder q b ≠ 0 := Nat.card_pos.ne'
  have hle := (Nat.factorization_le_iff_dvd Nat.card_pos.ne' (mul_ne_zero hpz hqz)).2 h s
  simpa only [Nat.factorization_mul hpz hqz, Finsupp.add_apply, gl_localVal] using hle

end Erdos1160Certificate.Upper

-- Source module HallTransport
namespace Erdos1160Certificate.Hall

variable {G G' : Type*} [Group G] [Group G'] {p : ℕ}

theorem hall_map_surj {S : Subgroup G} (hp : p.Prime) (hS : HallAt p S)
    (f : G →* G') (hf : Function.Surjective f) : HallAt p (S.map f) := by
  refine ⟨hS.1.coprime_dvd_right (S.card_map_dvd f),?_⟩
  obtain ⟨e,he⟩ := hS.2
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hp).mp (he ▸ S.index_map_dvd hf)
  exact ⟨k,hk⟩

theorem conj_map_commute (f : G →* G') (S : Subgroup G) (g : G) :
    (S.map (MulAut.conj g).toMonoidHom).map f =
      (S.map f).map (MulAut.conj (f g)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp [MulAut.conj_apply]

theorem conj_map_comp (S : Subgroup G) (x y : G) :
    (S.map (MulAut.conj x).toMonoidHom).map (MulAut.conj y).toMonoidHom =
      S.map (MulAut.conj (y*x)).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  ext z
  simp [MulAut.conj_apply,mul_assoc]

end Erdos1160Certificate.Hall

-- Source module HallInductionBlock
namespace Erdos1160Certificate.HallInduction

/-- Take the last nontrivial member of the derived series. -/
theorem abelian_normal (G : Type*) [Group G] [Nontrivial G] [Group.IsSolvable G] :
    ∃ A : Subgroup G, A.Normal ∧ A ≠ ⊥ ∧ IsMulCommutative A := by
  classical
  have h : ∃ n : ℕ, derivedSeries G n = ⊥ := Group.IsSolvable.solvable
  have h0 : Nat.find h ≠ 0 := by
    intro he
    have eq := Nat.find_spec h
    rw [he,derivedSeries_zero] at eq
    exact top_ne_bot eq
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
  refine ⟨derivedSeries G k, derivedSeries_normal G k, Nat.find_min h (by omega), ?_⟩
  apply Subgroup.commutator_self_eq_bot_iff.mp
  have eq := Nat.find_spec h
  rwa [hk, derivedSeries_succ] at eq

variable {G : Type*} [Group G]

/-- In an abelian normal subgroup, the elements killed by p form a
subgroup that is itself normal in the entire ambient group. -/
def abelianTorsion (p : ℕ) (A : Subgroup G) [IsMulCommutative A] : Subgroup G where
  carrier := {x | x ∈ A ∧ x^p=1}
  one_mem' := ⟨A.one_mem, one_pow _⟩
  mul_mem' {x y} hx hy := by
    have hxy : Commute x y := congrArg Subtype.val
      (IsMulCommutative.is_comm.comm (⟨x,hx.1⟩ : A) (⟨y,hy.1⟩ : A))
    exact ⟨A.mul_mem hx.1 hy.1, by rw [hxy.mul_pow, hx.2, hy.2, one_mul]⟩
  inv_mem' hx := ⟨A.inv_mem hx.1, by rw [inv_pow, hx.2, inv_one]⟩

instance (p : ℕ) (A : Subgroup G) [IsMulCommutative A] [an : A.Normal] :
    (abelianTorsion p A).Normal where
  conj_mem x hx g := by
    refine ⟨an.conj_mem x hx.1 g, ?_⟩
    change (MulAut.conj g x)^p = 1
    rw [← map_pow, hx.2, map_one]

theorem torsion_comm (p : ℕ) (A : Subgroup G) [IsMulCommutative A] :
    IsMulCommutative (abelianTorsion p A) := by
  constructor
  constructor
  intro x y
  apply Subtype.ext
  exact congrArg (fun z : A => z.val)
    (IsMulCommutative.is_comm.comm (⟨x.val,x.property.1⟩ : A) (⟨y.val,y.property.1⟩ : A))

/-- A nontrivial finite solvable group has a nontrivial abelian normal
subgroup which is either a p-group of exponent dividing p or has order
coprime to p. -/
theorem normal_block (G : Type*) [Group G] [Finite G] [Nontrivial G] [Group.IsSolvable G]
    (p : ℕ) [Fact p.Prime] :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ IsMulCommutative N ∧
      ((IsPGroup p N ∧ ∀ x : N, x^p=1) ∨ p.Coprime (Nat.card N)) := by
  classical
  obtain ⟨A, hAn, hA, hAc⟩ := abelian_normal G
  let : A.Normal := hAn
  let : IsMulCommutative A := hAc
  by_cases hd : p ∣ Nat.card A
  · let N := abelianTorsion p A
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G:=A) p hd
    have xp : x.val ^ p = 1 := by
      simpa only [Subgroup.coe_pow, Subgroup.coe_one, hx] using
        congrArg Subtype.val (pow_orderOf_eq_one x)
    have xm : x.val ∈ N := ⟨x.property, xp⟩
    have hN : N ≠ ⊥ := by
      intro eq
      rw [eq] at xm
      have h1 : x = 1 := Subtype.ext (Subgroup.mem_bot.mp xm)
      rw [h1, orderOf_one] at hx
      exact (Fact.out : p.Prime).ne_one hx.symm
    have killed : ∀ z : N, z^p = 1 := fun z => Subtype.ext z.property.2
    have pg : IsPGroup p N := fun z => ⟨1, by simpa only [pow_one] using killed z⟩
    exact ⟨N, inferInstanceAs (abelianTorsion p A).Normal, hN, torsion_comm p A,
      Or.inl ⟨pg,killed⟩⟩
  · exact ⟨A,hAn,hA,hAc, Or.inr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hd)⟩

end Erdos1160Certificate.HallInduction

-- Source module AbelianHallComplements
namespace Erdos1160Certificate.Hall
open Subgroup MulAction MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal] [IsMulCommutative N]

def complementPoint (K : Subgroup G) (h : IsComplement' N K) : N.QuotientDiff :=
  Quotient.mk'' (⟨K,h.symm⟩ : N.LeftTransversal)

theorem complement_stabilizes (K : Subgroup G) (h : IsComplement' N K) :
    K ≤ stabilizer G (complementPoint N K h) := by
  intro x hx
  change Quotient.mk'' (op x⁻¹ • (⟨K,h.symm⟩ : N.LeftTransversal)) =
    Quotient.mk'' (⟨K,h.symm⟩ : N.LeftTransversal)
  apply congrArg Quotient.mk''
  apply Subtype.ext
  change op x⁻¹ • (K : Set G) = K
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact K.mul_mem hz (K.inv_mem hx)
  · intro hy
    exact ⟨y*x,K.mul_mem hy hx,by change (y*x)*x⁻¹=y; group⟩

theorem complement_stabilizer (K : Subgroup G) (h : IsComplement' N K)
    (cop : Nat.Coprime (Nat.card N) N.index) :
    K = stabilizer G (complementPoint N K h) := by
  apply Subgroup.eq_of_le_of_card_ge (complement_stabilizes N K h)
  have hs := Subgroup.isComplement'_stabilizer_of_coprime (α:=complementPoint N K h) cop
  rw [← hs.symm.index_eq_card, ← h.symm.index_eq_card]

/-- Conjugacy of any two complements of a finite normal abelian Hall subgroup.
The conjugator is an element of that Hall subgroup. -/
theorem complement_conjugate (K L : Subgroup G) (hK : IsComplement' N K)
    (hL : IsComplement' N L) (cop : Nat.Coprime (Nat.card N) N.index) :
    ∃ n : N, K.map (MulAut.conj (n:G)).toMonoidHom = L := by
  obtain ⟨n,hn⟩ := Subgroup.exists_smul_eq cop (complementPoint N K hK) (complementPoint N L hL)
  refine ⟨n,?_⟩
  have he := stabilizer_smul_eq_stabilizer_map_conj (n:G) (complementPoint N K hK)
  change (n:G) • complementPoint N K hK = complementPoint N L hL at hn
  rw [hn, ← complement_stabilizer N K hK cop, ← complement_stabilizer N L hL cop] at he
  exact he.symm

end Erdos1160Certificate.Hall

-- Source module HallPBlockLift
namespace Erdos1160Certificate.Hall

open Subgroup

variable {G : Type*} [Group G] [Finite G] {p : ℕ}
variable (N : Subgroup G) [N.Normal]

omit [Finite G] in
/-- The kernel in the preimage of B has index equal to the order of B. -/
theorem restricted_kernel_index (B : Subgroup (G ⧸ N)) :
    (N.subgroupOf (B.comap (QuotientGroup.mk' N))).index = Nat.card B := by
  let q := QuotientGroup.mk' N
  change N.relIndex (B.comap q) = _
  have h := Subgroup.relIndex_ker (B.comap q) q
  simpa only [q,QuotientGroup.ker_mk',Subgroup.map_comap_eq_self_of_surjective
    (QuotientGroup.mk'_surjective N)] using h

omit [Finite G] in
/-- A subgroup of order coprime to the kernel maps injectively. -/
theorem coprime_quotient_map_card (K : Subgroup G) (hcop : (Nat.card N).Coprime (Nat.card K)) :
    Nat.card (K.map (QuotientGroup.mk' N)) = Nat.card K := by
  let q := QuotientGroup.mk' N
  apply Eq.symm
  apply Nat.card_congr (Equiv.ofBijective (q.subgroupMap K) ⟨?_,q.subgroupMap_surjective K⟩)
  apply (q.subgroupMap K).ker_eq_bot_iff.mp
  rw [Subgroup.ker_subgroupMap, QuotientGroup.ker_mk', Subgroup.subgroupOf_eq_bot]
  exact Subgroup.disjoint_of_coprime_natCard hcop

theorem p_kernel_exists {t : ℕ} (hN : Nat.card N = p^t)
    (B : Subgroup (G ⧸ N)) (hB : HallAt p B) :
    ∃ K : Subgroup G, HallAt p K ∧ K.map (QuotientGroup.mk' N) = B := by
  classical
  let q := QuotientGroup.mk' N
  let A := B.comap q
  let J := N.subgroupOf A
  have hNA : N ≤ A := QuotientGroup.le_comap_mk' N B
  have hcJ : Nat.card J = p^t := (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNA).toEquiv).trans hN
  have hiJ : J.index = Nat.card B := restricted_kernel_index N B
  have hcop : (Nat.card J).Coprime J.index := by rw [hcJ,hiJ]; exact hB.1.pow_left t
  obtain ⟨U,hU⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  let K := U.map A.subtype
  have hKA : K ≤ A := by rintro y ⟨u,_,rfl⟩; exact u.property
  have hkB : Nat.card K = Nat.card B :=
    (Subgroup.card_subtype A U).trans (hU.symm.index_eq_card.symm.trans hiJ)
  have hKp : p.Coprime (Nat.card K) := hkB ▸ hB.1
  refine ⟨K,⟨hKp,?_⟩,?_⟩
  · obtain ⟨e,he⟩ := hB.2
    refine ⟨t+e,?_⟩
    have hr : K.relIndex A = U.index := by
      change ((U.map A.subtype).comap A.subtype).index = U.index
      rw [Subgroup.comap_map_eq_self_of_injective A.subtype_injective]
    rw [← Subgroup.relIndex_mul_index hKA, hr, hU.index_eq_card, hcJ,
      show A.index = B.index from B.index_comap_of_surjective (QuotientGroup.mk'_surjective N),
      he,pow_add]
  · apply Subgroup.eq_of_le_of_card_ge (Subgroup.map_le_iff_le_comap.mpr hKA)
    rw [coprime_quotient_map_card N K (hN ▸ hKp.pow_left t),hkB]


/-- With common quotient image, two Hall p-complements complement the same
normal abelian subgroup of the preimage; the conjugator lifts to G. -/
theorem p_kernel_conjugate [IsMulCommutative N] {t : ℕ} (hN : Nat.card N = p^t)
    (K L : Subgroup G) (hK : HallAt p K) (hL : HallAt p L)
    (heq : K.map (QuotientGroup.mk' N) = L.map (QuotientGroup.mk' N)) :
    ∃ g : G, K.map (MulAut.conj g).toMonoidHom = L := by
  let q := QuotientGroup.mk' N
  let B := K.map q
  let A := B.comap q
  let J := N.subgroupOf A
  have hNA : N ≤ A := QuotientGroup.le_comap_mk' N B
  have hcJ : Nat.card J = p^t := (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNA).toEquiv).trans hN
  have hiJ : J.index = Nat.card B := restricted_kernel_index N B
  have hKB : Nat.card B = Nat.card K :=
    coprime_quotient_map_card N K (hN ▸ hK.1.pow_left t)
  have hcop : (Nat.card J).Coprime J.index := by rw [hcJ,hiJ,hKB]; exact hK.1.pow_left t
  have inside (U : Subgroup G) (hu : U.map q = B) : U ≤ A :=
    Subgroup.map_le_iff_le_comap.mp hu.le
  have hinsideK := inside K rfl
  have hinsideL := inside L heq.symm
  have isCompl (U : Subgroup G) (hu : U.map q = B) (h : HallAt p U) :
      IsComplement' J (U.subgroupOf A) := by
    have hcardU : Nat.card (U.subgroupOf A) = J.index := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inside U hu)).toEquiv,hiJ,← hu]
      exact (coprime_quotient_map_card N U (hN ▸ h.1.pow_left t)).symm
    apply Subgroup.isComplement'_of_coprime
    · rw [hcardU, J.card_mul_index]
    · rwa [hcardU]
  obtain ⟨y,hy⟩ := complement_conjugate J (K.subgroupOf A) (L.subgroupOf A)
    (isCompl K rfl hK) (isCompl L heq.symm hL) hcop
  refine ⟨A.subtype y.val,?_⟩
  have hm := congrArg (fun R : Subgroup A => R.map A.subtype) hy
  change ((K.subgroupOf A).map (MulAut.conj y.val).toMonoidHom).map A.subtype =
    (L.subgroupOf A).map A.subtype at hm
  simpa only [conj_map_commute,Subgroup.map_subgroupOf_eq_of_le hinsideK,
    Subgroup.map_subgroupOf_eq_of_le hinsideL] using hm

end Erdos1160Certificate.Hall

-- Source module HallCoprimeLift
namespace Erdos1160Certificate.Hall
open Subgroup

variable {G : Type*} [Group G] [Finite G] {p : ℕ} (N : Subgroup G) [N.Normal]

omit [Finite G] in
private theorem card_rel {A B : Subgroup G} (h : A ≤ B) :
    Nat.card A * A.relIndex B = Nat.card B := by
  simpa only [Subgroup.relIndex_bot_left] using
    Subgroup.relIndex_mul_relIndex (⊥ : Subgroup G) A B bot_le h

theorem kernel_le_hall (hN : p.Coprime (Nat.card N)) {H : Subgroup G} (hH : HallAt p H) :
    N ≤ H := by
  obtain ⟨_,e,he⟩ := hH
  let S := H ⊔ N
  have d₁ : H.relIndex S ∣ p^e := he ▸ Subgroup.relIndex_dvd_index_of_le (H:=H) (K:=S) le_sup_left
  have d₂ : H.relIndex S ∣ Nat.card N := by
    have ha := card_rel (A:=H) (B:=S) le_sup_left
    have hb := card_rel (A:=N) (B:=S) le_sup_right
    change Nat.card N * N.relIndex (H ⊔ N) = Nat.card S at hb
    rw [Subgroup.relIndex_sup_right] at hb
    obtain ⟨u,hu⟩ := N.relIndex_dvd_card H
    have hn : N.relIndex H ≠ 0 := by
      intro h; rw [h, Nat.zero_mul] at hu
      exact Nat.card_pos.ne' hu
    refine ⟨u, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn)
    calc
      N.relIndex H * Nat.card N = Nat.card S := (Nat.mul_comm ..).trans hb
      _ = Nat.card H * H.relIndex S := ha.symm
      _ = N.relIndex H * (H.relIndex S * u) := by rw [hu]; ac_rfl
  have one := Nat.eq_one_of_dvd_coprimes (hN.pow_left e) d₁ d₂
  exact le_sup_right.trans (Subgroup.relIndex_eq_one.mp one)

theorem hall_map (hN : p.Coprime (Nat.card N)) {H : Subgroup G} (hH : HallAt p H) :
    HallAt p (H.map (QuotientGroup.mk' N)) := by
  refine ⟨hH.1.coprime_dvd_right (H.card_map_dvd _), ?_⟩
  obtain ⟨e,he⟩ := hH.2
  refine ⟨e, ?_⟩
  rw [Subgroup.index_map_eq _ (QuotientGroup.mk'_surjective N), he]
  simpa using kernel_le_hall N hN hH

omit [Finite G] in
theorem hall_comap (hN : p.Coprime (Nat.card N)) {L : Subgroup (G ⧸ N)}
    (hL : HallAt p L) : HallAt p (L.comap (QuotientGroup.mk' N)) := by
  let q := QuotientGroup.mk' N
  let K := L.comap q
  have hle : N ≤ K := QuotientGroup.le_comap_mk' N L
  have count := card_rel hle
  have hi : N.relIndex K = Nat.card L := by
    have h := Subgroup.relIndex_ker (K:=K) q
    simpa only [q, QuotientGroup.ker_mk', K,
      Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N)] using h
  rw [hi] at count
  refine ⟨?_, ?_⟩
  · change p.Coprime (Nat.card K)
    rw [← count]
    exact hN.mul_right hL.1
  · obtain ⟨e,he⟩ := hL.2
    refine ⟨e,?_⟩
    rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective N),he]

theorem lift_hall_conjugacy (hN : p.Coprime (Nat.card N)) {K L : Subgroup G}
    (hK : HallAt p K) (hL : HallAt p L)
    (hc : ∃ a : G ⧸ N, (K.map (QuotientGroup.mk' N)).map (MulAut.conj a).toMonoidHom =
      L.map (QuotientGroup.mk' N)) :
    ∃ g : G, K.map (MulAut.conj g).toMonoidHom = L := by
  obtain ⟨a,ha⟩ := hc
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N a
  let q := QuotientGroup.mk' N
  let c := (MulAut.conj g).toMonoidHom
  have hcomp : q.comp c = (MulAut.conj (q g)).toMonoidHom.comp q := by
    ext x; simp [q,c,MulAut.conj_apply]
  have hNK : N ≤ K.map c := by
    have h := Subgroup.map_mono (f:=c) (kernel_le_hall N hN hK)
    have hnorm : N.map c = N := Subgroup.Normal.map_conj_eq _ _
    exact hnorm ▸ h
  refine ⟨g, ?_⟩
  change K.map c = L
  apply Subgroup.map_injective_of_ker_le q
  · rw [show q.ker=N from QuotientGroup.ker_mk' N]; exact hNK
  · rw [show q.ker=N from QuotientGroup.ker_mk' N]; exact kernel_le_hall N hN hL
  rw [Subgroup.map_map, hcomp, ←Subgroup.map_map]
  exact ha

end Erdos1160Certificate.Hall

-- Source module HallSynthesis
namespace Erdos1160Certificate.Hall

variable {G : Type*} [Group G]

def HallConclusion (G : Type*) [Group G] (p : ℕ) : Prop :=
  ∃ K : Subgroup G, HallAt p K ∧ ∀ L : Subgroup G, HallAt p L →
    ∃ g : G, K.map (MulAut.conj g).toMonoidHom = L

theorem hall_step [Finite G] {p : ℕ} [hp : Fact p.Prime]
    (N : Subgroup G) [N.Normal] [IsMulCommutative N]
    (typ : IsPGroup p N ∨ p.Coprime (Nat.card N))
    (ih : HallConclusion (G ⧸ N) p) : HallConclusion G p := by
  let q := QuotientGroup.mk' N
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective N
  obtain ⟨B,hB,hcon⟩ := ih
  rcases typ with hpN | hcN
  · obtain ⟨t,ht⟩ := hpN.exists_card_eq
    obtain ⟨K,hK,hKB⟩ := p_kernel_exists N ht B hB
    refine ⟨K,hK,?_⟩
    intro L hL
    obtain ⟨a,ha⟩ := hcon (L.map q) (hall_map_surj hp.out hL q hq)
    obtain ⟨g,rfl⟩ := hq a
    let S := K.map (MulAut.conj g).toMonoidHom
    have hS : HallAt p S := hall_map_surj hp.out hK _ (MulAut.conj g).surjective
    have eq : S.map q = L.map q := by
      change (K.map (MulAut.conj g).toMonoidHom).map q = L.map q
      rw [conj_map_commute,hKB]; exact ha
    obtain ⟨z,hz⟩ := p_kernel_conjugate N ht S L hS hL eq
    exact ⟨z*g,(conj_map_comp K g z).symm.trans hz⟩
  · let K := B.comap q
    have hK : HallAt p K := hall_comap N hcN hB
    refine ⟨K,hK,?_⟩
    intro L hL
    apply lift_hall_conjugacy N hcN hK hL
    change ∃ a, ((B.comap q).map q).map (MulAut.conj a).toMonoidHom = _
    rw [Subgroup.map_comap_eq_self_of_surjective hq]
    exact hcon (L.map q) (hall_map_surj hp.out hL q hq)

theorem hall_existence_conjugacy (G : Type u) [Group G] [Finite G]
    [Group.IsSolvable G] (p : ℕ) [Fact p.Prime] : HallConclusion G p := by
  classical
  suffices h : ∀ n, ∀ (X : Type u) [Group X] [Finite X] [Group.IsSolvable X],
      Nat.card X = n → HallConclusion X p from h _ G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X _ _ _ hc
    cases subsingleton_or_nontrivial X with
    | inl hs =>
      let _ : Subsingleton X := hs
      refine ⟨⊤,⟨by simp,0,by simp⟩,?_⟩
      intro L _
      exact ⟨1,Subsingleton.elim _ _⟩
    | inr ht =>
      let _ : Nontrivial X := ht
      obtain ⟨N,hN,hnb,hab,hcases⟩ := HallInduction.normal_block X p
      let _ : N.Normal := hN
      let _ : IsMulCommutative N := hab
      have smaller : Nat.card (X ⧸ N)<n := by
        rw [←hc,Subgroup.card_eq_card_quotient_mul_card_subgroup N]
        exact lt_mul_of_one_lt_right Nat.card_pos (N.one_lt_card_iff_ne_bot.mpr hnb)
      exact hall_step N (hcases.imp_left And.left) (ih _ smaller _ rfl)

end Erdos1160Certificate.Hall

-- Source module OuterAll
namespace Erdos1160Certificate.Upper
open Hall SylowRestrictions

theorem hall_exact_index {H : Type*} [Group H] [Finite H] {p : ℕ}
    (hp : p.Prime) (K : Subgroup H) (hK : HallAt p K) :
    K.index = p^(Nat.card H).factorization p := by
  obtain ⟨hc,e,he⟩ := hK
  have hn : ¬p ∣ Nat.card K := hp.coprime_iff_not_dvd.mp hc
  have v : (Nat.card H).factorization p=e := by
    rw [←K.card_mul_index, he, Nat.factorization_mul Nat.card_pos.ne' (pow_ne_zero _ hp.ne_zero),
        Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hn, Nat.factorization_pow_self hp, zero_add]
  rw [v,he]

theorem outer_valuation (H : Type*) [Group H] [Finite H] [Group.IsSolvable H] (p : ℕ) :
    (Nat.card (MulAut H ⧸ LiftAction.inner H)).factorization p ≤
      ∑ i : (Nat.card H).primeFactors, localVal p i.val ((Nat.card H).factorization i.val) := by
  classical
  have hall (i : (Nat.card H).primeFactors) : HallConclusion H i.val := by
    let _ : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
    exact hall_existence_conjugacy H i.val
  let K := fun i => (hall i).choose
  have hK i : HallAt i.val (K i) := (hall i).choose_spec.1
  obtain ⟨S,hS⟩ := sylows_from_individual_complements K
    (fun i => hall_exact_index (Nat.prime_of_mem_primeFactors i.property) _ (hK i))
    (by
      intro a i
      have ha := hall_map_surj (Nat.prime_of_mem_primeFactors i.property) (hK i)
        a.toMonoidHom a.surjective
      obtain ⟨g,hg⟩ := (hall i).choose_spec.2 _ ha
      exact ⟨g,hg.symm⟩)
  exact outer_bound_of_tuple H S hS p

end Erdos1160Certificate.Upper

-- Source module ExtensionSum
namespace Erdos1160Certificate.Upper
open OfficialCount

theorem extensions_finite (H : Type) [Group H] [Finite H] (p : ℕ) [NeZero p] :
    (extensionsOf H p).Finite := by
  apply (finite_groups_of_order (Nat.card H*p)).subset
  rintro _ ⟨X,⟨π,hπ,⟨e⟩⟩,rfl⟩
  obtain ⟨α,A,rfl,_⟩ := exists_marked X π e hπ
  exact ⟨A.grp,(by simpa [Nat.card_prod] using (Nat.card_congr A.coords).symm),rfl⟩

/-- Sum over the eligible kernel types without assuming disjointness of the
resulting extension families. -/
theorem cover_by_kernels {ι : Type*} [Fintype ι] (family : ι → FiniteGrp.{0})
    (p : ℕ) (hp : p.Prime) (S : Set IsoClass)
    (hcover : S ⊆ ⋃ i, extensionsOf (family i) p) :
    S.ncard ≤ ∑ i, p^((Nat.card (MulAut (family i) ⧸ LiftAction.inner (family i))).factorization p) *
      p^((Nat.card (family i)).factorization p) := by
  classical
  let _ : NeZero p := ⟨hp.ne_zero⟩
  exact (Set.ncard_le_ncard hcover (Set.finite_iUnion (fun i => extensions_finite (family i) p))).trans
    ((Set.ncard_iUnion_le_of_fintype _).trans (Finset.sum_le_sum (fun i _ => cyclic_extension_upper (family i) p hp)))

end Erdos1160Certificate.Upper

-- Source module SolvableRecurrence
namespace Erdos1160Certificate.Upper
open OfficialCount

/-- One step of the recurrence, prior to substituting an estimate on outer
automorphisms. Kernel isomorphism types are counted only once per prime. -/
theorem recurrence_from_cover (n : ℕ) (cost : ℕ → ℕ)
    (cover : solvableClasses n ⊆ ⋃ (p : n.primeFactors), ⋃ j : solvableClasses (n/p.val),
      extensionsOf (solvableRep j) p.val)
    (bound : ∀ p : n.primeFactors, ∀ j : solvableClasses (n/p.val),
      p.val^((Nat.card (MulAut (solvableRep j) ⧸ LiftAction.inner (solvableRep j))).factorization p.val) *
      p.val^((Nat.card (solvableRep j)).factorization p.val) ≤ cost p.val) :
    (solvableClasses n).ncard ≤
      ∑ p : n.primeFactors, (solvableClasses (n/p.val)).ncard * cost p.val := by
  classical
  let slice (p : n.primeFactors) :=
    ⋃ j : solvableClasses (n/p.val), extensionsOf (solvableRep j) p.val
  have finiteSlice (p : n.primeFactors) : (slice p).Finite := by
    let _ : NeZero p.val := ⟨(Nat.prime_of_mem_primeFactors p.property).ne_zero⟩
    exact Set.finite_iUnion fun j => extensions_finite (solvableRep j) p.val
  have sliceBound (p : n.primeFactors) :
      (slice p).ncard ≤ (solvableClasses (n/p.val)).ncard * cost p.val := by
    let _ := Fintype.ofFinite (solvableClasses (n/p.val))
    have h := cover_by_kernels (fun j : solvableClasses (n/p.val) => solvableRep j) p.val
        (Nat.prime_of_mem_primeFactors p.property) (slice p) (fun _ h => h)
    apply h.trans
    calc
      _ ≤ ∑ _j : solvableClasses (n/p.val), cost p.val := Finset.sum_le_sum fun j _ => bound p j
      _ = _ := by simp [←Nat.card_eq_fintype_card]
  exact (Set.ncard_le_ncard cover (Set.finite_iUnion finiteSlice)).trans
    ((Set.ncard_iUnion_le_of_fintype slice).trans (Finset.sum_le_sum fun p _ => sliceBound p))

end Erdos1160Certificate.Upper

-- Source module SolvablePrimeQuotient
namespace Erdos1160Certificate.Upper

/-- A maximal proper subgroup of a finite abelian group has prime cyclic quotient. -/
theorem abelian_prime_quotient (A : Type*) [CommGroup A] [Finite A] [Nontrivial A] :
    ∃ p : ℕ, p.Prime ∧ ∃ π : A →* Multiplicative (ZMod p), Function.Surjective π := by
  classical
  obtain ⟨N,hN,_⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup A)).resolve_left bot_ne_top
  let q := QuotientGroup.mk' N
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective N
  let : Nontrivial (A ⧸ N) :=
    not_subsingleton_iff_nontrivial.mp fun h => hN.1 (QuotientGroup.subgroup_eq_top_of_subsingleton N h)
  let : IsSimpleGroup (A ⧸ N) := {
    eq_bot_or_eq_top_of_normal := by
      intro S _
      have hle : N ≤ S.comap q := QuotientGroup.le_comap_mk' N S
      by_cases h : S.comap q = N
      · left
        apply Subgroup.comap_injective hq
        simpa only [MonoidHom.comap_bot, QuotientGroup.ker_mk', q] using h
      · right
        apply Subgroup.comap_injective hq
        simpa only [Subgroup.comap_top] using (hN.ne_iff_eq_top hle).mp h }
  let p := Nat.card (A ⧸ N)
  have hp : p.Prime := IsSimpleGroup.prime_card
  let e := (zmodCyclicMulEquiv (G := A ⧸ N) inferInstance).symm
  exact ⟨p, hp, e.toMonoidHom.comp q, e.surjective.comp hq⟩

/-- A nontrivial finite solvable group admits a cyclic quotient of prime order dividing its order. -/
theorem solvable_prime_quotient (G : Type*) [Group G] [Finite G] [Nontrivial G]
    [Group.IsSolvable G] :
    ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card G ∧
      ∃ π : G →* Multiplicative (ZMod p), Function.Surjective π := by
  classical
  let ab : G →* Abelianization G := Abelianization.of
  have hab : Function.Surjective ab := QuotientGroup.mk'_surjective (commutator G)
  let : Finite (Abelianization G) := Finite.of_surjective ab hab
  let : Nontrivial (Abelianization G) :=
    not_subsingleton_iff_nontrivial.mp fun h =>
      (Group.IsSolvable.commutator_lt_top_of_nontrivial G).ne
        (QuotientGroup.subgroup_eq_top_of_subsingleton (commutator G) h)
  obtain ⟨p,hp,ψ,hψ⟩ := abelian_prime_quotient (Abelianization G)
  let π := ψ.comp ab
  have hπ : Function.Surjective π := hψ.comp hab
  have hd := Subgroup.card_dvd_of_surjective π hπ
  let : NeZero p := ⟨hp.ne_zero⟩
  change Nat.card (ZMod p) ∣ Nat.card G at hd
  rw [Nat.card_eq_fintype_card, ZMod.card] at hd
  exact ⟨p,hp,hd,π,hπ⟩

end Erdos1160Certificate.Upper

-- Source module PrimeStep
namespace Erdos1160Certificate.Upper
open OfficialCount

theorem all_prime_kernels_cover (n : ℕ) (hn : 1<n) :
    solvableClasses n ⊆ ⋃ (p : n.primeFactors), ⋃ j : solvableClasses (n/p.val),
      extensionsOf (solvableRep j) p.val := by
  rintro _ ⟨X,⟨hX,hsol⟩,rfl⟩
  let _ : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (hX.symm ▸ hn)
  let _ : Group.IsSolvable X := hsol
  obtain ⟨p,hp,hdiv,π,hπ⟩ := solvable_prime_quotient X
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hX ▸ hdiv,by omega⟩
  apply Set.mem_iUnion.mpr
  refine ⟨⟨p,hmem⟩,?_⟩
  apply mem_extension_union X π hπ _ inferInstance
  have he : Nat.card π.ker*p = n := (kernel_card_mul X π hπ).trans hX
  change Nat.card π.ker = n / p
  rw [←he,Nat.mul_div_cancel _ hp.pos]

theorem prime_step (n : ℕ) (hn : 1<n) (cost : ℕ → ℕ)
    (bound : ∀ p : n.primeFactors, ∀ j : solvableClasses (n/p.val),
      p.val^((Nat.card (MulAut (solvableRep j) ⧸ LiftAction.inner (solvableRep j))).factorization p.val) *
      p.val^((Nat.card (solvableRep j)).factorization p.val) ≤ cost p.val) :
    (solvableClasses n).ncard ≤
      ∑ p : n.primeFactors, (solvableClasses (n/p.val)).ncard * cost p.val :=
  recurrence_from_cover n cost (all_prime_kernels_cover n hn) bound

end Erdos1160Certificate.Upper

-- Source module NumericalStep
namespace Erdos1160Certificate.Upper

def liftExponent (h p : ℕ) : ℕ :=
  (∑ q : h.primeFactors, localVal p q.val (h.factorization q.val)) + h.factorization p

theorem numerical_step (n : ℕ) (hn : 1<n) :
    (solvableClasses n).ncard ≤ ∑ p : n.primeFactors,
      (solvableClasses (n/p.val)).ncard * p.val^(liftExponent (n/p.val) p.val) := by
  apply prime_step n hn (fun p => p^(liftExponent (n/p) p))
  intro p j
  let h := n/p.val
  let H := solvableRep j
  have hcard : Nat.card H = h := (solvableRep_spec j).1.1
  let _ : Group.IsSolvable H := (solvableRep_spec j).1.2
  have estimate := outer_valuation H p.val
  rw [←pow_add]
  apply Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors p.property).pos
  change _ ≤ liftExponent h p.val
  rw [←hcard]
  exact Nat.add_le_add_right estimate _

end Erdos1160Certificate.Upper

-- Source module LeastPrimeStep
namespace Erdos1160Certificate.Upper
open OfficialCount

theorem least_prime_quotient (X : FiniteGrp.{0}) (p : ℕ) (hp : p.Prime)
    (hm : (Nat.card X).minFac=p) (hv : (Nat.card X).factorization p=1) :
    ∃ π : X →* Multiplicative (ZMod p), Function.Surjective π := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let P : Sylow p X := default
  have hc : Nat.card P=p := by rw [P.card_eq_multiplicity,hv,pow_one]
  have cyc := isCyclic_of_prime_card hc
  have nor := cyc.normalizer_le_centralizer hm
  let T := MonoidHom.transferSylow P nor
  have onto : Function.Surjective T := by
    have hh : Function.Bijective (T.domRestrict (P : Subgroup X)) :=
      (MonoidHom.transferSylow_domRestrict_eq_pow P nor).symm ▸ (P.2.powEquiv' P.not_dvd_index).bijective
    intro y
    obtain ⟨x,hx⟩ := hh.surjective y
    exact ⟨x.val,hx⟩
  have hc' : Nat.card (Multiplicative (ZMod p))=p := by
    rw [Nat.card_eq_fintype_card,Fintype.card_multiplicative,ZMod.card]
  let e : P ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq hc hc'
  exact ⟨e.toMonoidHom.comp T,e.surjective.comp onto⟩

/-- If the least prime occurs once, Burnside transfer forces its branch
alone to cover all groups in the solvable recurrence. -/
theorem forced_least_step (n p : ℕ) (hp : p.Prime)
    (hm : n.minFac=p) (hv : n.factorization p=1) :
    (solvableClasses n).ncard ≤ (solvableClasses (n/p)).ncard * p^(liftExponent (n/p) p) := by
  classical
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ := Fintype.ofFinite (solvableClasses (n/p))
  have cover : solvableClasses n ⊆ ⋃ j : solvableClasses (n/p), extensionsOf (solvableRep j) p := by
    rintro _ ⟨X,⟨hX,hs⟩,rfl⟩
    let _ : Group.IsSolvable X := hs
    obtain ⟨π,hπ⟩ := least_prime_quotient X p hp (hX.symm ▸ hm) (hX.symm ▸ hv)
    apply mem_extension_union X π hπ _ inferInstance
    have he := (kernel_card_mul X π hπ).trans hX
    rw [←he,Nat.mul_div_cancel _ hp.pos]
  apply (cover_by_kernels (fun j : solvableClasses (n/p) => solvableRep j) p hp _ cover).trans
  calc
    _ ≤ ∑ _j : solvableClasses (n/p), p^(liftExponent (n/p) p) := by
      apply Finset.sum_le_sum
      intro j _
      let H := solvableRep j
      have hc : Nat.card H=n/p := (solvableRep_spec j).1.1
      let _ : Group.IsSolvable H := (solvableRep_spec j).1.2
      rw [←pow_add]
      apply Nat.pow_le_pow_right hp.pos
      have hs : (Nat.card (MulAut H ⧸ LiftAction.inner H)).factorization p +
          (Nat.card H).factorization p ≤ liftExponent (Nat.card H) p :=
        Nat.add_le_add_right (outer_valuation H p) _
      exact hs.trans_eq (congrArg (fun k => liftExponent k p) hc)
    _ = _ := by simp [← Nat.card_eq_fintype_card]

end Erdos1160Certificate.Upper

-- Source module FactorOrderings
namespace Erdos1160Certificate.Upper

/-- Number of ordered strings with exactly the prime multiplicities of n. -/
def factorOrderings (n : ℕ) : ℕ := Nat.multinomial n.primeFactors n.factorization

private theorem weighted_predecessor (s : Finset ℕ) (p : ℕ) (hp : p ∈ s)
    (f g : ℕ → ℕ) (hpv : f p = g p + 1)
    (heq : ∀ q ∈ s.erase p, f q = g q) :
    (∑ q ∈ s, f q) * Nat.multinomial s g = f p * Nat.multinomial s f := by
  let e := s.erase p
  let t := ∑ q ∈ e, g q
  let k := g p
  let M := Nat.multinomial e g
  have hs : insert p e = s := Finset.insert_erase hp
  have hep : p ∉ e := Finset.notMem_erase p s
  have hf : (∑ q ∈ e, f q) = t := Finset.sum_congr rfl heq
  have hm : Nat.multinomial e f = M := Nat.multinomial_congr heq
  have fg : (∑ q ∈ s, f q) = k+t+1 := by
    rw [←hs, Finset.sum_insert hep, hpv, hf]
    dsimp only [k]
    omega
  have pred : Nat.multinomial s g = (k+t).choose k * M := by
    rw [←hs,Nat.multinomial_insert hep]
  have curr : Nat.multinomial s f = (k+t+1).choose (k+1) * M := by
    rw [←hs,Nat.multinomial_insert hep,hpv,hf,hm]
    dsimp only [k]
    rw [show g p+1+t = g p+t+1 by omega]
  rw [fg,pred,curr,hpv]
  dsimp only [k]
  rw [←Nat.mul_assoc, Nat.add_one_mul_choose_eq]
  ac_rfl

theorem weighted_factorOrderings_pred {n p : ℕ} (hp : p ∈ n.primeFactors) :
    (∑ q ∈ n.primeFactors, n.factorization q) * factorOrderings (n/p) =
      n.factorization p * factorOrderings n := by
  obtain ⟨hprime,hdiv,hn⟩ := Nat.mem_primeFactors.mp hp
  have first : 0 < n / p := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdiv) hprime.pos
  have hs : (n/p).factorization.support ⊆ n.primeFactors :=
    Nat.primeFactors_mono (Nat.div_dvd_of_dvd hdiv) hn
  have hd : n.factorization = (n/p).factorization + Finsupp.single p 1 := by
    calc
      n.factorization = ((n/p)*p).factorization := by rw [Nat.div_mul_cancel hdiv]
      _ = _ := by rw [Nat.factorization_mul first.ne' hprime.ne_zero,hprime.factorization]
  change _ * (n/p).factorization.multinomial = _
  rw [Finsupp.multinomial_eq_of_support_subset hs]
  apply weighted_predecessor _ _ hp
  · simp [hd]
  · intro q hq
    have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
    simp [hd, hqp]

theorem sum_factorOrderings_pred {n : ℕ} (hn : 1 < n) :
    (∑ p ∈ n.primeFactors, factorOrderings (n / p)) = factorOrderings n := by
  let s := ∑ p ∈ n.primeFactors, n.factorization p
  obtain ⟨p,hp⟩ := Nat.nonempty_primeFactors.mpr hn
  have hpos : 0 < s := by
    have h1 : p ∈ n.factorization.support := hp
    have h2 := Finsupp.mem_support_iff.mp h1
    exact lt_of_lt_of_le (Nat.pos_of_ne_zero h2) (Finset.single_le_sum (fun q _ => Nat.zero_le (n.factorization q)) hp)
  apply Nat.eq_of_mul_eq_mul_left hpos
  rw [Finset.mul_sum]
  calc
    _ = ∑ p ∈ n.primeFactors, n.factorization p * factorOrderings n :=
      Finset.sum_congr rfl fun p hp => weighted_factorOrderings_pred hp
    _ = _ := (Finset.sum_mul ..).symm

end Erdos1160Certificate.Upper

-- Source module SolvableUnit
namespace Erdos1160Certificate.Upper
open OfficialCount

theorem solvable_one_le : (solvableClasses 1).ncard ≤ 1 := by
  classical
  let T := FiniteGrp.of (Multiplicative (ZMod 1))
  let _ : Subsingleton T := (inferInstance : Subsingleton (Multiplicative (ZMod 1)))
  have cover : solvableClasses 1 ⊆ {classOf T} := by
    rintro _ ⟨X,⟨hc,_⟩,rfl⟩
    have _ : Subsingleton X := Finite.card_le_one_iff_subsingleton.mp hc.le
    let e : X ≃* T :=
      { toFun := fun _ => 1
        invFun := fun _ => 1
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => Subsingleton.elim _ _
        map_mul' := fun _ _ => (one_mul _).symm }
    exact class_eq_iff.mpr ⟨e⟩
  simpa using Set.ncard_le_ncard cover (Set.finite_singleton _)

end Erdos1160Certificate.Upper

-- Source module IterateUpper
namespace Erdos1160Certificate.Upper

/-- Separate the number of prime orderings from the weight of their extensions. -/
theorem iterate_upper (W : ℕ → ℕ) (hw : 1 ≤ W 1)
    (hstep : ∀ n p : ℕ, p ∈ n.primeFactors →
      W (n/p) * p^(liftExponent (n/p) p) ≤ W n)
    (n : ℕ) (hn : 0<n) : (solvableClasses n).ncard ≤ factorOrderings n * W n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases eq : n=1
    · subst n
      simpa [factorOrderings,Nat.multinomial] using solvable_one_le.trans hw
    · have h1 : 1<n := by omega
      apply (numerical_step n h1).trans
      calc
        _ ≤ ∑ p : n.primeFactors, factorOrderings (n/p.val)*W n := by
          apply Finset.sum_le_sum
          intro p _
          have hdiv := Nat.dvd_of_mem_primeFactors p.property
          have hp := Nat.prime_of_mem_primeFactors p.property
          have hsmall := Nat.div_lt_self hn hp.one_lt
          have hpos := Nat.div_pos (Nat.le_of_dvd hn hdiv) hp.pos
          exact (Nat.mul_le_mul_right _ (ih _ hsmall hpos)).trans
            (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (hstep _ _ p.property))
        _ = factorOrderings n * W n := by
          rw [←Finset.sum_mul]
          congr 1
          calc
            _ = ∑ p ∈ n.primeFactors, factorOrderings (n/p) := Finset.sum_coe_sort n.primeFactors (fun p => factorOrderings (n/p))
            _ = _ := sum_factorOrderings_pred h1

end Erdos1160Certificate.Upper

-- Source module FactorWeights
namespace Erdos1160Certificate.Upper

open Finset

def cubicMass (a : ℕ) := (a^3-a)/6

def crossMass (n p q : ℕ) := ∑ i ∈ range (n.factorization q), (q^(i+1)-1).factorization p

def crossTotal (n q : ℕ) := ∑ t ∈ n.primeFactors.erase q, crossMass n q t

def primeWeight (n q : ℕ) := cubicMass (n.factorization q) + n.factorization q * crossTotal n q

def factorWeights (n : ℕ) := ∏ q ∈ n.primeFactors, q^(primeWeight n q)

theorem cubic_step (a : ℕ) : cubicMass a + a*(a-1)/2 + a ≤ cubicMass (a+1) := by
  have hpoly : (a+1)^3-(a+1) = (a^3-a) + 3*(a*(a-1)) + 6*a := by
    cases a with
    | zero => decide
    | succ k =>
      have h1 : k+1 ≤ (k+1)^3 := by nlinarith only [Nat.zero_le (k^2), Nat.zero_le (k^3)]
      have h2 : k+1+1 ≤ (k+1+1)^3 := by nlinarith only [Nat.zero_le (k^2), Nat.zero_le (k^3)]
      have h3 := Nat.sub_add_cancel h1
      have h4 := Nat.sub_add_cancel h2
      simp only [Nat.add_sub_cancel]
      nlinarith only [h3,h4]
  unfold cubicMass
  apply (Nat.le_div_iff_mul_le (by decide : 0<6)).2
  rw [hpoly]
  have h1 := Nat.div_mul_le_self (a^3-a) 6
  have h2 := Nat.div_mul_le_self (a*(a-1)) 2
  omega

theorem cubic_mono : Monotone cubicMass :=
  monotone_nat_of_le_succ fun n => by have := cubic_step n; omega

theorem cross_mono {h n : ℕ} (hd : h ∣ n) (hn : n ≠ 0) (hh : h ≠ 0) (p q : ℕ) :
    crossMass h p q ≤ crossMass n p q := by
  apply sum_le_sum_of_subset (range_mono ?_)
  exact (Nat.factorization_le_iff_dvd hh hn).2 hd q

theorem crossTotal_mono {h n : ℕ} (hd : h ∣ n) (hn : n ≠ 0) (hh : h ≠ 0) (p : ℕ) :
    crossTotal h p ≤ crossTotal n p :=
  (sum_le_sum fun q _ => cross_mono hd hn hh p q).trans
    (sum_le_sum_of_subset (erase_subset_erase p (Nat.primeFactors_mono hd hn)))

theorem primeWeight_mono {h n : ℕ} (hd : h ∣ n) (hn : n ≠ 0) (hh : h ≠ 0) (p : ℕ) :
    primeWeight h p ≤ primeWeight n p :=
  let le := (Nat.factorization_le_iff_dvd hh hn).2 hd p
  Nat.add_le_add (cubic_mono le) (Nat.mul_le_mul le (crossTotal_mono hd hn hh p))

theorem liftExponent_le (h p : ℕ) :
    liftExponent h p ≤ crossTotal h p +
      h.factorization p * (h.factorization p - 1) / 2 + h.factorization p := by
  unfold liftExponent crossTotal
  rw [sum_coe_sort h.primeFactors (fun q => localVal p q (h.factorization q))]
  apply Nat.add_le_add_right
  by_cases hp : p ∈ h.primeFactors
  · rw [← sum_erase_add _ _ hp, localVal, if_pos rfl]
    apply Nat.add_le_add_right
    apply sum_le_sum
    intro q hq
    simp [localVal,crossMass,(ne_of_mem_erase hq).symm]
  · rw [Finset.erase_eq_of_notMem hp]
    apply Nat.le_trans _ (Nat.le_add_right _ _)
    apply sum_le_sum
    intro q hq
    have hn : p ≠ q := fun h => hp (h ▸ hq)
    simp [localVal,crossMass,hn]

theorem weight_gain (h p : ℕ) (hh : h ≠ 0) (hp : p.Prime) :
    primeWeight h p + liftExponent h p ≤ primeWeight (h*p) p := by
  have hgrow : (h*p).factorization p = h.factorization p + 1 := by
    simp [Nat.factorization_mul hh hp.ne_zero, hp.factorization_self]
  have hcross := crossTotal_mono (dvd_mul_right h p) (mul_ne_zero hh hp.ne_zero) hh p
  have hc := cubic_step (h.factorization p)
  have he := liftExponent_le h p
  unfold primeWeight
  rw [hgrow,Nat.add_mul,Nat.one_mul]
  have hmul := Nat.mul_le_mul_left (h.factorization p) hcross
  omega

theorem factorWeights_mul_prime (h p : ℕ) (hh : h ≠ 0) (hp : p.Prime) :
    factorWeights h * p^(liftExponent h p) ≤ factorWeights (h*p) := by
  let T := (h*p).primeFactors
  have hn := mul_ne_zero hh hp.ne_zero
  have hsub : h.primeFactors ⊆ T := Nat.primeFactors_mono (dvd_mul_right h p) hn
  have hpT : p ∈ T := Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_left _ _, hn⟩
  have hex : factorWeights h = ∏ q ∈ T, q^(primeWeight h q) := by
    apply Finset.prod_subset hsub
    intro q hq hx
    have prime := Nat.prime_of_mem_primeFactors hq
    have hzero : h.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd
      (fun H => hx (Nat.mem_primeFactors.mpr ⟨prime,H,hh⟩))
    simp [primeWeight,cubicMass,hzero]
  rw [hex, ← Finset.prod_erase_mul T _ hpT, Nat.mul_assoc, ← pow_add]
  change _ ≤ ∏ q ∈ T, q^(primeWeight (h*p) q)
  rw [← Finset.prod_erase_mul T (fun q => q^(primeWeight (h*p) q)) hpT]
  apply Nat.mul_le_mul
  · apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro q hq
    exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).pos
      (primeWeight_mono (dvd_mul_right h p) hn hh q)
  · exact Nat.pow_le_pow_right hp.pos (weight_gain h p hh hp)

theorem factorWeights_div_step {n p : ℕ} (hn : n ≠ 0) (hp : p ∈ n.primeFactors) :
    factorWeights (n/p) * p^(liftExponent (n/p) p) ≤ factorWeights n := by
  have hm := Nat.mem_primeFactors.mp hp
  simpa only [Nat.div_mul_cancel hm.2.1] using factorWeights_mul_prime (n/p) p
    ((Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hm.2.1) hm.1.pos).ne') hm.1

end Erdos1160Certificate.Upper

-- Source module SolvableProductBound
namespace Erdos1160Certificate.Upper

/-- The general upper bound appearing in the first hypothesis of the
reduction, before its catalogue and central-quotient refinements. -/
theorem explicit_product_bound (n : ℕ) (hn : n≠0) :
    (solvableClasses n).ncard ≤ factorOrderings n * factorWeights n := by
  apply iterate_upper factorWeights _ _ n (Nat.pos_of_ne_zero hn)
  · simp [factorWeights]
  · intro k p hp
    exact factorWeights_div_step (Nat.mem_primeFactors.mp hp).2.2 hp

end Erdos1160Certificate.Upper

-- Source module RankCountIterate
namespace Erdos1160Certificate.Upper
open OfficialCount

theorem rank_classes_bound {p d a : ℕ} [hp : Fact p.Prime] (hd : 0 < d) (ha : d ≤ a) :
    (rankClasses p a d).ncard ≤ p ^ rankExponent a d := by
  apply ranked_count_bound p d a (fun i => (rankClasses p i d).ncard) ha (rank_full_count d)
  intro i hdi _
  apply rank_count_step hp.out (by omega)
  intro G cg rg
  exact stratum_presentation p d hd i G cg rg

/-- The finite-group class count, without solvability restriction, at order
p^a, bounded by summing the central-extension estimates across Frattini ranks. -/
theorem fixed_rank_prime_power_upper {p a : ℕ} [Fact p.Prime] (ha : 2 ≤ a) :
    (classesOfOrder (p^a)).ncard ≤
      2 + ∑ d ∈ Finset.Ico 2 a, p^(a*d*(a-d)/2) := by
  apply (all_classes_le_rank_sum (p:=p) (a:=a) (by omega)).trans
  apply rank_sum_bound p a (fun d => (rankClasses p a d).ncard) ha
    (rank_one_count a) (rank_full_count a)
  intro d hd hda
  exact rank_classes_bound (by omega) hda.le

end Erdos1160Certificate.Upper

-- Source module SmallCatalogue
namespace Erdos1160Certificate.Upper
open OfficialCount

def smallCatalogue : Prop :=
  ∀ n m : ℕ, 4 ≤ m → m ≤ 10 → Odd n → ¬ n.Prime →
    2^(m-1)<n → n<2^m →
      (solvableClasses n).ncard ≤ ([2,5,4,15,67,16,504] : List ℕ)[m-4]?.getD 0

theorem solvable_le_all (n : ℕ) : (solvableClasses n).ncard ≤ (classesOfOrder n).ncard := by
  apply Set.ncard_le_ncard _ (finite_groups_of_order n)
  rintro _ ⟨G, ⟨h,_⟩, rfl⟩
  exact ⟨G,h,rfl⟩

/-- On powers of 3 the verified presentation estimate applies to the same
solvable isomorphism-class set as the general formula. -/
theorem prime_three_two_bounds (a : ℕ) (ha : 2≤a) :
    (solvableClasses (3^a)).ncard ≤ min (factorOrderings (3^a)*factorWeights (3^a))
        (2+∑ d ∈ Finset.Ico 2 a, 3^(a*d*(a-d)/2)) := by
  exact le_min (explicit_product_bound _ (by positivity))
    ((solvable_le_all _).trans
      (fixed_rank_prime_power_upper (p:=3) ha))

end Erdos1160Certificate.Upper

-- Source module SmallOrderBounds
namespace Erdos1160Certificate.Upper

open OfficialCount

/-- All prime-square orders have at most the cyclic and elementary-abelian classes. -/
theorem square_order_two (p : ℕ) [Fact p.Prime] : (solvableClasses (p^2)).ncard ≤ 2 := by
  apply (solvable_le_all _).trans
  simpa using fixed_rank_prime_power_upper (p:=p) (a:=2) (by decide)

set_option maxRecDepth 8192 in
theorem order_fifteen : (solvableClasses 15).ncard ≤ 2 :=
  (explicit_product_bound 15 (by decide)).trans (by decide +kernel)

theorem small_order_four (n : ℕ) (hodd : Odd n) (hnp : ¬ n.Prime)
    (hlo : 2^(4-1) < n) (hhi : n < 2^4) : (solvableClasses n).ncard ≤ 2 := by
  have h11 : n ≠ 11 := fun e => hnp (e ▸ (by decide : Nat.Prime 11))
  have h13 : n ≠ 13 := fun e => hnp (e ▸ (by decide : Nat.Prime 13))
  obtain ⟨t,ht⟩ := hodd
  have hn : n=9 ∨ n=15 := by norm_num at hlo hhi; omega
  rcases hn with rfl|rfl
  · exact square_order_two 3
  · exact order_fifteen

end Erdos1160Certificate.Upper


namespace Erdos1160Certificate.Upper

def smallCatalogBound (m : ℕ) : ℕ :=
  ([2,5,4,15,67,16,504] : List ℕ)[m-4]?.getD 0

def residualOrders : ℕ → List ℕ
  | 5 => [21,27]
  | 6 => [39,45,55,57,63]
  | 7 => [75,81,105,111,117,125]
  | 8 => [135,147,171,189,225,243]
  | 9 => [273,275,279,285,297,315,327,333,343,351,357,363,375,381,385,387,399,405,429,441,459,465,483,489,495,505,507]
  | 10 => [513,525,567,605,625,657,675,729,735,819,825,837,855,875,891,945,975,981,999]
  | _ => []

def checkedSmallBound (n : ℕ) : ℕ :=
  if n.sqrt.Prime ∧ n=n.sqrt^2 then 2 else factorOrderings n * factorWeights n

theorem checkedSmallBound_spec (n : ℕ) (hn : n≠0) :
    (solvableClasses n).ncard ≤ checkedSmallBound n := by
  unfold checkedSmallBound
  split_ifs with h
  · let : Fact n.sqrt.Prime := ⟨h.1⟩
    exact h.2 ▸ square_order_two n.sqrt
  · exact explicit_product_bound n hn

def smallTest (m t : ℕ) : Bool :=
  let n := 2^(m-1)+2*t+1
  decide (n.Prime ∨ n ∈ residualOrders m ∨ checkedSmallBound n ≤ smallCatalogBound m)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem smallTests : ∀ m ∈ ([4,5,6,7,8,9,10] : List ℕ),
    (List.range (2^(m-2))).all (smallTest m) = true := by
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem catalog_outside_residual {n m : ℕ} (hm : 4≤ m) (hm' : m≤10)
    (hodd : Odd n) (hnp : ¬ n.Prime) (hlo : 2^(m-1)<n) (hhi : n<2^m)
    (hrest : n ∉ residualOrders m) : (solvableClasses n).ncard ≤ smallCatalogBound m := by
  obtain ⟨s,hs⟩ := hodd
  let t := (n-2^(m-1))/2
  have ht : t < 2^(m-2) ∧ 2^(m-1)+2*t+1 = n := by
    dsimp only [t]
    interval_cases m <;> norm_num at hlo hhi ⊢ <;> omega
  have hmem : m ∈ ([4,5,6,7,8,9,10] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have test := List.all_eq_true.mp (smallTests m hmem) t (List.mem_range.mpr ht.1)
  simp only [smallTest, ht.2, decide_eq_true_eq] at test
  exact (checkedSmallBound_spec n (by omega)).trans ((test.resolve_left hnp).resolve_left hrest)

end Erdos1160Certificate.Upper

-- Source module SemiprimeActions
namespace Erdos1160Certificate.Semiprime
open CategoryTheory OfficialCount
open scoped SemidirectProduct

abbrev Cp (p : ℕ) := Multiplicative (ZMod p)

theorem card_cp (p : ℕ) [NeZero p] : Nat.card (Cp p) = p := by
  change Nat.card (ZMod p) = p; simp

theorem cyclicAut (q : ℕ) [hq : Fact q.Prime] : IsCyclic (MulAut (Cp q)) := by
  let : IsCyclic (Cp q) := isCyclic_of_prime_card (card_cp q)
  have eq := card_cp q
  have hcyc : IsCyclic (ZMod (Nat.card (Cp q)))ˣ := by rw [eq]; infer_instance
  exact isCyclic_of_injective (IsCyclic.mulAutMulEquiv (Cp q)).toMonoidHom
    (IsCyclic.mulAutMulEquiv (Cp q)).injective

theorem injective_of_ne_one {A B : Type*} [Group A] [Group B]
    (hA : (Nat.card A).Prime) (f : A →* B) (hf : f ≠ 1) : Function.Injective f := by
  let : Fact (Nat.card A).Prime := ⟨hA⟩
  apply f.ker_eq_bot_iff.mp
  exact (f.ker.eq_bot_or_eq_top_of_prime_card).resolve_right fun h =>
    hf (MonoidHom.ker_eq_top_iff.mp h)

/-- All faithful actions have the same range: at most p elements of a cyclic group
are killed by p, and an injective action from C_p contributes exactly p. -/
theorem range_powers {A B : Type*} [Group A] [Group B] [Finite A] [Finite B] [IsCyclic B]
    {p : ℕ} (hA : Nat.card A = p) (hp : 0<p) (f : A →* B) (hi : Function.Injective f) :
    (f.range : Set B) = {b | b^p=1} := by
  classical
  let _ := Fintype.ofFinite B
  have hc : (f.range : Set B).ncard = p := by
    rw [← Nat.card_coe_set_eq]
    exact (Nat.card_congr (MonoidHom.ofInjective hi).toEquiv).symm.trans hA
  apply Set.eq_of_subset_of_ncard_le _ _ (Set.toFinite _)
  · rintro _ ⟨x,rfl⟩
    change (f x)^p=1
    rw [← map_pow, ← hA, pow_card_eq_one', map_one]
  · rw [hc, Set.ncard_eq_toFinset_card']
    simpa using IsCyclic.card_pow_eq_one_le (α:=B) hp

theorem two_action_types {p q : ℕ} [hp : Fact p.Prime] [Fact q.Prime]
    (f g : Cp p →* MulAut (Cp q)) (same : f=1 ↔ g=1) :
    Nonempty (SemidirectProduct (Cp q) (Cp p) f ≃* SemidirectProduct (Cp q) (Cp p) g) := by
  classical
  by_cases hf : f=1
  · obtain rfl := hf
    obtain rfl := same.mp rfl
    exact ⟨MulEquiv.refl _⟩
  let : IsCyclic (MulAut (Cp q)) := cyclicAut q
  have c := card_cp p
  have prime : (Nat.card (Cp p)).Prime := by rw [c]; exact hp.out
  have fi := injective_of_ne_one prime f hf
  have gi := injective_of_ne_one prime g (fun h => hf (same.mpr h))
  have hr : f.range = g.range := SetLike.coe_injective <|
    (range_powers c hp.out.pos f fi).trans (range_powers c hp.out.pos g gi).symm
  let e : Cp p ≃* Cp p := (MonoidHom.ofInjective fi).trans
    ((MulEquiv.subgroupCongr hr).trans (MonoidHom.ofInjective gi).symm)
  refine ⟨SemidirectProduct.congr (MulEquiv.refl _) e ?_⟩
  intro v
  have hh : g (e v) = f v := by
    change g ((MonoidHom.ofInjective gi).symm _) = _
    rw [MonoidHom.apply_ofInjective_symm]
    rfl
  rw [hh]
  rfl

end Erdos1160Certificate.Semiprime

-- Source module SemiprimeClasses
namespace Erdos1160Certificate.Semiprime
open OfficialCount Subgroup

theorem semiprime_model {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (hlt : p<q)
    (G : FiniteGrp.{0}) (hc : Nat.card G=p*q) :
    ∃ φ : Cp p →* MulAut (Cp q), Nonempty (G ≃* SemidirectProduct (Cp q) (Cp p) φ) := by
  classical
  let P : Sylow p G := default
  let Q : Sylow q G := default
  have cp : Nat.card P = p := by
    rw [P.card_eq_multiplicity,hc,Nat.factorization_mul hp.out.ne_zero hq.out.ne_zero]
    simp [hp.out.factorization,hq.out.factorization,hlt.ne.symm]
  have cq : Nat.card Q = q := by
    rw [Q.card_eq_multiplicity,hc,Nat.factorization_mul hp.out.ne_zero hq.out.ne_zero]
    simp [hp.out.factorization,hq.out.factorization,hlt.ne]
  have iq : Q.index=p := by
    have he := Q.toSubgroup.card_mul_index
    change Nat.card Q * Q.index = _ at he
    rw [cq,hc,Nat.mul_comm p q] at he
    exact Nat.eq_of_mul_eq_mul_left hq.out.pos he
  have c1 : Nat.card (Sylow q G)=1 := by
    have hv := Q.card_dvd_index
    rw [iq] at hv
    rcases (Nat.dvd_prime hp.out).mp hv with h|h
    · exact h
    · have he := card_sylow_modEq_one q G
      rw [h] at he
      have neq := he.eq_of_lt_of_lt hlt hq.out.one_lt
      exact False.elim (hp.out.ne_one neq)
  let : Subsingleton (Sylow q G) := (Nat.card_eq_one_iff_unique.mp c1).1
  let : Q.toSubgroup.Normal := Q.normal_of_subsingleton
  have comp : IsComplement' Q.toSubgroup P.toSubgroup := by
    apply isComplement'_of_coprime
    · rw [cq,cp,hc,Nat.mul_comm]
    · rw [cq,cp]
      exact (Nat.coprime_primes hq.out hp.out).2 hlt.ne.symm
  let en := mulEquivOfPrimeCardEq cq (card_cp q)
  let ep := mulEquivOfPrimeCardEq cp (card_cp p)
  let e := SemidirectProduct.mulEquivSubgroup comp
  exact ⟨_,⟨e.symm.trans (SemidirectProduct.congr' en ep)⟩⟩

instance semidirectFinite {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (φ : Cp p →* MulAut (Cp q)) : Finite (SemidirectProduct (Cp q) (Cp p) φ) :=
  Finite.of_equiv (Cp q × Cp p) SemidirectProduct.equivProd.symm

def actionClass {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (φ : Cp p →* MulAut (Cp q)) : IsoClass :=
  classOf (FiniteGrp.of (SemidirectProduct (Cp q) (Cp p) φ))

theorem actionClass_eq {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {f g : Cp p →* MulAut (Cp q)}
    (he : f=1 ↔ g=1) : actionClass f = actionClass g := by
  obtain ⟨e⟩ := two_action_types f g he
  exact Quotient.sound (finiteGrp_iso_of_mulEquiv (G:=FiniteGrp.of (SemidirectProduct (Cp q) (Cp p) f))
    (H:=FiniteGrp.of (SemidirectProduct (Cp q) (Cp p) g)) e)

theorem semiprime_count {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hlt : p<q) :
    (classesOfOrder (p*q)).ncard ≤ 2 := by
  classical
  let split := actionClass (1 : Cp p →* MulAut (Cp q))
  by_cases ha : ∃ f : Cp p →* MulAut (Cp q), f ≠ 1
  · obtain ⟨f,hf⟩ := ha
    have incl : classesOfOrder (p*q) ⊆ {split,actionClass f} := by
      rintro _ ⟨G,hc,rfl⟩
      obtain ⟨g,⟨e⟩⟩ := semiprime_model hlt G hc
      have hclass : classOf G = actionClass g := Quotient.sound
        (finiteGrp_iso_of_mulEquiv (G:=G) (H:=FiniteGrp.of (SemidirectProduct (Cp q) (Cp p) g)) e)
      rw [hclass]
      by_cases hg : g=1
      · subst g; exact Set.mem_insert _ _
      · apply Set.mem_insert_of_mem
        exact Set.mem_singleton_iff.mpr (actionClass_eq (by simp [hf,hg]))
    exact (Set.ncard_le_ncard incl (Set.toFinite _)).trans (by
      by_cases h : split=actionClass f
      · simp [h]
      · exact (Set.ncard_pair h).le)
  · have incl : classesOfOrder (p*q) ⊆ {split} := by
      rintro _ ⟨G,hc,rfl⟩
      obtain ⟨g,⟨e⟩⟩ := semiprime_model hlt G hc
      obtain rfl : g = 1 := Classical.byContradiction fun hn => ha ⟨g,hn⟩
      exact Set.mem_singleton_iff.mpr (Quotient.sound (finiteGrp_iso_of_mulEquiv (G:=G)
        (H:=FiniteGrp.of (SemidirectProduct (Cp q) (Cp p) 1)) e))
    have he := Set.ncard_le_ncard incl (Set.finite_singleton _)
    simpa using he.trans (by simp : ({split} : Set IsoClass).ncard ≤ 2)

end Erdos1160Certificate.Semiprime

-- Source module CatalogueTransfer
namespace Erdos1160Certificate.Upper

def improvedBase (n : ℕ) :=
  if n/n.minFac > n.minFac ∧ (n/n.minFac).Prime then min (checkedSmallBound n) 2
  else checkedSmallBound n

theorem improvedBase_spec {n : ℕ} (hn : 0<n) : (solvableClasses n).ncard ≤ improvedBase n := by
  unfold improvedBase
  split
  · rename_i h
    apply le_min (checkedSmallBound_spec n hn.ne')
    have h1 : n≠1 := by intro e; subst n; simp at h
    let _ : Fact n.minFac.Prime := ⟨Nat.minFac_prime h1⟩
    let _ : Fact (n/n.minFac).Prime := ⟨h.2⟩
    have hc := Semiprime.semiprime_count h.1
    rw [Nat.mul_div_cancel' (Nat.minFac_dvd n)] at hc
    exact (solvable_le_all n).trans hc
  · exact checkedSmallBound_spec n hn.ne'

def transferBound : ℕ → ℕ → ℕ
  | 0,n => improvedBase n
  | k+1,n =>
    if n≤1 then improvedBase n else
    let p := n.minFac
    let term := fun q => transferBound k (n/q) * q^(liftExponent (n/q) q)
    min (improvedBase n) (if n.factorization p=1 then term p else ∑ q ∈ n.primeFactors, term q)

theorem transferBound_spec (k n : ℕ) (hn : 0<n) :
    (solvableClasses n).ncard ≤ transferBound k n := by
  induction k generalizing n with
  | zero => exact improvedBase_spec hn
  | succ k ih =>
    unfold transferBound
    split
    · exact improvedBase_spec hn
    rename_i h
    apply le_min (improvedBase_spec hn)
    have h1 : 1<n := by omega
    have hp := Nat.minFac_prime (by omega : n≠1)
    dsimp only
    split
    · rename_i hv
      exact (forced_least_step n n.minFac hp rfl hv).trans
        (Nat.mul_le_mul_right _ (ih _ (Nat.div_pos (Nat.minFac_le hn) hp.pos)))
    · apply (numerical_step n h1).trans
      rw [←Finset.sum_coe_sort n.primeFactors (fun q => transferBound k (n/q)*q^(liftExponent (n/q) q))]
      apply Finset.sum_le_sum
      intro p _
      exact Nat.mul_le_mul_right _ (ih _ (Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors p.property)) (Nat.prime_of_mem_primeFactors p.property).pos))

def transferResidual (m : ℕ) := (residualOrders m).filter fun n => decide (smallCatalogBound m < transferBound 4 n)

theorem catalogue_outside_transfer {n m : ℕ} (hm : 4≤ m) (ht : m≤10)
    (ho : Odd n) (hn : ¬n.Prime) (lo : 2^(m-1)<n) (hi : n<2^m)
    (h : n ∉ transferResidual m) : (solvableClasses n).ncard ≤ smallCatalogBound m := by
  by_cases old : n ∈ residualOrders m
  · simp only [transferResidual,List.mem_filter,old,true_and,decide_eq_true_eq,not_lt] at h
    exact (transferBound_spec 4 n (Nat.zero_lt_of_lt lo)).trans h
  · exact catalog_outside_residual hm ht ho hn lo hi old

end Erdos1160Certificate.Upper

-- Source module TransferCertificate
namespace Erdos1160Certificate.Upper

def remainingOrders : ℕ → List ℕ
  | 5 => [27]
  | 6 => [45,63]
  | 7 => [81,117,125]
  | 8 => [135,189,225,243]
  | 9 => [275,279,297,315,333,343,351,375,387,399,405,441,459,495,507]
  | 10 => [513,567,625,675,729,837,875,891,945,999]
  | _ => []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem transferResidual_eq {m : ℕ} (hm : 4≤ m) (ht : m≤10) :
    transferResidual m = remainingOrders m := by
  interval_cases m <;> decide +kernel

theorem small_catalogue_of_remaining
    (check : ∀ m n, n ∈ remainingOrders m → (solvableClasses n).ncard ≤ smallCatalogBound m)
    {n m : ℕ} (hm : 4≤ m) (ht : m≤10) (ho : Odd n) (hn : ¬n.Prime)
    (lo : 2^(m-1)<n) (hi : n<2^m) : (solvableClasses n).ncard ≤ smallCatalogBound m := by
  by_cases h : n ∈ remainingOrders m
  · exact check m n h
  · apply catalogue_outside_transfer hm ht ho hn lo hi
    rwa [transferResidual_eq hm ht]
end Erdos1160Certificate.Upper

-- Source module LinearLower
namespace Erdos1160Certificate.LinearLower

open OfficialCount CategoryTheory

abbrev Model (m : ℕ) (i : Fin m) :=
  Multiplicative (ZMod (2 ^ (i.val + 1)) × (Fin (m - (i.val + 1)) → ZMod 2))

def family (m : ℕ) (i : Fin m) : FiniteGrp.{0} := FiniteGrp.of (Model m i)

theorem model_order (m : ℕ) (i : Fin m) : Nat.card (family m i) = 2 ^ m := by
  change Nat.card (Model m i) = _
  rw [Nat.card_eq_fintype_card]
  unfold Model
  rw [Fintype.card_multiplicative]
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, ZMod.card, ← pow_add]
  congr 1
  omega

/-- Exponents killing all elements are exactly the multiples of the cyclic factor's order. -/
theorem annihilates_iff (m : ℕ) (i : Fin m) (t : ℕ) :
    (∀ x : Model m i, x ^ t = 1) ↔ 2 ^ (i.val + 1) ∣ t := by
  constructor
  · intro h
    let x : Model m i := Multiplicative.ofAdd (1,0)
    have hx := congrArg (fun z : Model m i => z.toAdd.1) (h x)
    change t • (1 : ZMod (2 ^ (i.val+1))) = 0 at hx
    apply (ZMod.natCast_eq_zero_iff _ _).1
    simpa only [nsmul_eq_mul, mul_one] using hx
  · intro ht x
    have hc := (ZMod.natCast_eq_zero_iff _ _).2 ht
    have ht2 : 2 ∣ t := dvd_trans (by rw [pow_succ]; exact dvd_mul_left _ _) ht
    have h2 := (ZMod.natCast_eq_zero_iff _ _).2 ht2
    apply Multiplicative.toAdd.injective
    change t • x.toAdd = 0
    apply Prod.ext
    · change t • x.toAdd.1 = 0
      rw [nsmul_eq_mul, hc, zero_mul]
    · funext j
      change t • x.toAdd.2 j = 0
      rw [nsmul_eq_mul, h2, zero_mul]

theorem exponents_dvd {m : ℕ} {i j : Fin m} (e : family m i ≃* family m j) :
    2^(j.val+1) ∣ 2^(i.val+1) := by
  apply (annihilates_iff m j _).1
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  have hx := (annihilates_iff m i _).2 (dvd_refl (2^(i.val+1))) x
  exact (map_pow e x _).symm.trans ((congrArg e hx).trans (map_one e))

theorem family_label_injective (m : ℕ) : Function.Injective (label (family m)) := by
  intro i j hij
  obtain ⟨e⟩ := (label_eq_iff _ _ _).1 hij
  obtain ⟨f⟩ := mulEquiv_of_finiteGrp_iso e
  have hpow := Nat.dvd_antisymm (exponents_dvd f.symm) (exponents_dvd f)
  exact Fin.ext (by have := (Nat.pow_right_inj (by decide : 1<2)).1 hpow; omega)

theorem linear_lower (m : ℕ) : m ≤ (classesOfOrder (2^m)).ncard := by
  have h := Fintype.card_le_of_injective _ (family_label_injective m)
  simp only [Fintype.card_fin] at h
  exact h.trans (family_count_le (family m) _ (model_order m))

end Erdos1160Certificate.LinearLower

-- Source module SquareMax
namespace Erdos1160Certificate

open OfficialCount

/-- The range includes invalid square-space ranks. For those the truncated
exponent is zero, and the zero-center construction supplies one group. -/
theorem square_sup_lower (m : ℕ) :
    2 ^ ((Finset.range (m + 1)).sup fun d =>
      let r := m - d
      r * (d * (d + 1) / 2 - r) - d ^ 2) ≤
      (classesOfOrder (2^m)).ncard := by
  let f := fun d : ℕ => (m-d) * (d*(d+1)/2-(m-d)) - d^2
  change 2 ^ (Finset.range (m+1)).sup f ≤ _
  obtain ⟨d, hd, heq⟩ := Finset.exists_mem_eq_sup (Finset.range (m+1))
    ⟨0, Finset.mem_range.mpr (by omega)⟩ f
  rw [heq]
  have hdm : d ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  let r := m-d
  let D := d*(d+1)/2
  change 2^(r*(D-r)-d^2) ≤ _
  by_cases hr : r ≤ D
  · have a := normalized_square_lower d r (D-r) (by change r+(D-r)=D; omega)
    have hdr : d + r = m := by dsimp [r]; omega
    simpa only [hdr, Nat.mul_comm (D-r) r, Nat.pow_two] using a
  · have hzero : D-r=0 := Nat.sub_eq_zero_of_le (by omega)
    simpa only [hzero, Nat.mul_zero, Nat.zero_sub, Nat.pow_zero] using
      (show 1 ≤ (classesOfOrder (2^m)).ncard from by
        simpa using normalized_square_lower m 0 (m*(m+1)/2) (by simp))

/-- Combines the range supremum with any independent rank-based group count
in exactly the form specified by the reduction's H2. -/
theorem square_max_lower (m : ℕ) (hrank : m ≤ (classesOfOrder (2^m)).ncard) :
    (let exponent := (Finset.range (m + 1)).sup fun d =>
      let r := m - d
      r * (d * (d + 1) / 2 - r) - d ^ 2
     max m (2 ^ exponent)) ≤ (classesOfOrder (2^m)).ncard :=
  max_le hrank (square_sup_lower m)

end Erdos1160Certificate

-- Source module CompleteLower
namespace Erdos1160Certificate

/-- The submitted lower-bound hypothesis expanded at the definition of
Erdos1160.g, which counts isomorphism classes in Mathlib's FiniteGrp. -/
theorem complete_lower :
    let lower := fun (m : ℕ) =>
      let exponent := (Finset.range (m+1)).sup fun d =>
        let r := m-d
        r*(d*(d+1)/2-r)-d^2
      max m (2^exponent)
    ∀ m : ℕ, 4 ≤ m → lower m ≤
      (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G = 2^m}).ncard := by
  dsimp only
  intro m _
  exact square_max_lower m (LinearLower.linear_lower m)

end Erdos1160Certificate

-- Source module DirectSmall
namespace Erdos1160Certificate.Upper
open OfficialCount

def binaryLower (m : ℕ) :=
  let exponent := (Finset.range (m+1)).sup fun d =>
    let r := m-d
    r*(d*(d+1)/2-r)-d^2
  max m (2^exponent)

def directRemaining (m : ℕ) :=
  (remainingOrders m).filter fun n => decide (binaryLower m < transferBound 4 n)

theorem small_direct_except {n m : ℕ} (hm : 4≤ m) (ht : m≤10)
    (ho : Odd n) (hn : ¬n.Prime) (lo : 2^(m-1)<n) (hi : n<2^m)
    (h : n ∉ directRemaining m) :
    (solvableClasses n).ncard ≤ (classesOfOrder (2^m)).ncard := by
  apply le_trans _ (complete_lower m hm)
  change _ ≤ binaryLower m
  by_cases old : n ∈ remainingOrders m
  · simp only [directRemaining,List.mem_filter,old,true_and,decide_eq_true_eq,not_lt] at h
    exact (transferBound_spec 4 n (Nat.zero_lt_of_lt lo)).trans h
  · have r : n ∉ transferResidual m := by rwa [transferResidual_eq hm ht]
    exact (catalogue_outside_transfer hm ht ho hn lo hi r).trans
      (by interval_cases m <;> decide +kernel : smallCatalogBound m ≤ binaryLower m)

end Erdos1160Certificate.Upper

-- Source module OrderNineActions
namespace Erdos1160Certificate.Semiprime
open OfficialCount

/-- All actions on the 7-kernel can be compared by their additive mod-six encoding. -/
noncomputable def autSevenEquiv : MulAut (Cp 7) ≃* Cp 6 := by
  let : Fact (7:ℕ).Prime := ⟨by decide⟩
  have hc : Nat.card (MulAut (Cp 7)) = 6 := by
    let : IsCyclic (Cp 7) := isCyclic_of_prime_card (card_cp 7)
    rw [IsCyclic.card_mulAut,card_cp]; decide
  let : IsCyclic (MulAut (Cp 7)) := cyclicAut 7
  let : IsCyclic (Cp 6) := inferInstanceAs (IsCyclic (Multiplicative (ZMod 6)))
  exact mulEquivOfCyclicCardEq (hc.trans (card_cp 6).symm)

def col (a : ZMod 6) (x : ZMod 9) := (x.val:ZMod 6)*a

theorem cyclic_eval (f : Cp 9 →* Cp 6) (x : ZMod 9) :
    (f (Multiplicative.ofAdd x)).toAdd = col (f (Multiplicative.ofAdd 1)).toAdd x := by
  have eq : (Multiplicative.ofAdd (1 : ZMod 9))^x.val = Multiplicative.ofAdd x := by
    rw [←ofAdd_nsmul,nsmul_one,ZMod.natCast_zmod_val]
  rw [←eq, map_pow, toAdd_pow, nsmul_eq_mul]; rfl

abbrev V := ZMod 3 × ZMod 3
abbrev Plane := Multiplicative V

def uvec : Plane := Multiplicative.ofAdd (1,0)
def vvec : Plane := Multiplicative.ofAdd (0,1)

def row (a b : ZMod 6) (v : V) :=
  (v.1.val : ZMod 6)*a+(v.2.val:ZMod 6)*b

theorem plane_eval (f : Plane →* Cp 6) (u : V) :
    (f (Multiplicative.ofAdd u)).toAdd = row (f uvec).toAdd (f vvec).toAdd u := by
  have eq : uvec^u.1.val*vvec^u.2.val = Multiplicative.ofAdd u := by
    apply Multiplicative.toAdd.injective
    simp [uvec,vvec,toAdd_pow,nsmul_eq_mul]
  rw [←eq,map_mul,map_pow,map_pow,toAdd_mul,toAdd_pow,toAdd_pow,nsmul_eq_mul,nsmul_eq_mul]
  rfl

def linearPair (u v : V) (x : V) : V :=
  (x.1*u.1+x.2*v.1,x.1*u.2+x.2*v.2)

def linearMap (u v : V) : Plane →* Plane where
  toFun x := Multiplicative.ofAdd (linearPair u v x.toAdd)
  map_one' := by apply Multiplicative.toAdd.injective; ext <;> simp [linearPair]
  map_mul' x y := by apply Multiplicative.toAdd.injective; ext <;> simp [linearPair,add_mul]; all_goals ring

def allowed (a : ZMod 6) := 3*a=0
instance (a : ZMod 6) : Decidable (allowed a) := inferInstanceAs (Decidable (3*a=0))

theorem plane_sig_allowed (f : Plane →* Cp 6) (z : Plane) : allowed (f z).toAdd := by
  have hz : z^3=1 := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow]
    apply Prod.ext <;> change 3 • (_ : ZMod 3) = 0 <;> rw [nsmul_eq_mul] <;> rw [ZMod.natCast_self,zero_mul]
  have h := congrArg Multiplicative.toAdd ((map_pow f z 3).symm.trans ((congrArg f hz).trans (map_one f)))
  simpa [allowed,toAdd_pow,nsmul_eq_mul] using h

theorem cyclic_allowed (f : Cp 9 →* Cp 6) : allowed (f (Multiplicative.ofAdd 1)).toAdd := by
  let z := f (Multiplicative.ofAdd (1:ZMod 9))
  have hz : z^9=1 := by
    rw [show z=f (Multiplicative.ofAdd (1:ZMod 9)) from rfl, ← map_pow, ←ofAdd_nsmul,nsmul_one]
    rw [ZMod.natCast_self]
    exact map_one f
  have h : (9:ZMod 6)*z.toAdd=0 := by
    have hh : 9 • z.toAdd = 0 := congrArg Multiplicative.toAdd hz
    simpa only [nsmul_eq_mul,Nat.cast_ofNat] using hh
  change 3*z.toAdd=0
  have eq : (9:ZMod 6)=3 := by decide
  rwa [eq] at h


set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem compare_plane_signatures :
    ∀ a b c d : ZMod 6, allowed a → allowed b → allowed c → allowed d →
    (a=0 ∧ b=0 ↔ c=0 ∧ d=0) → ∃ u v : V,
      (∀ x y : V, linearPair u v x = linearPair u v y → x=y) ∧
      (∀ x : V, row a b x = row c d (linearPair u v x)) := by
  decide +kernel

def scaleNine (t : ZMod 9) : Cp 9 →* Cp 9 where
  toFun x := Multiplicative.ofAdd (t*x.toAdd)
  map_one' := by apply Multiplicative.toAdd.injective; simp
  map_mul' x y := by apply Multiplicative.toAdd.injective; simp [mul_add]

theorem compare_cyclic_signatures : ∀ a b : ZMod 6, allowed a → allowed b →
    (a=0 ↔ b=0) → ∃ t : ZMod 9,
      (∀ x y : ZMod 9, t*x=t*y → x=y) ∧ ∀ x : ZMod 9, col a x = col b (t*x) := by
  decide +kernel

noncomputable def sig {D : Type} [Group D] (f : D →* MulAut (Cp 7)) : D →* Cp 6 :=
  autSevenEquiv.toMonoidHom.comp f

theorem plane_sig_zero (f : Plane →* MulAut (Cp 7)) :
    ((sig f uvec).toAdd=0 ∧ (sig f vvec).toAdd=0) ↔ f=1 := by
  constructor
  · rintro ⟨h1,h2⟩
    apply MonoidHom.ext; intro x
    apply autSevenEquiv.injective
    change sig f x = _
    apply Multiplicative.toAdd.injective
    simpa [row,h1,h2] using plane_eval (sig f) x.toAdd
  · rintro rfl; simp [sig]

theorem cyclic_sig_zero (f : Cp 9 →* MulAut (Cp 7)) :
    (sig f (Multiplicative.ofAdd 1)).toAdd=0 ↔ f=1 := by
  constructor
  · intro h1
    apply MonoidHom.ext; intro x
    apply autSevenEquiv.injective
    change sig f x = _
    apply Multiplicative.toAdd.injective
    simpa [col,h1] using cyclic_eval (sig f) x.toAdd
  · rintro rfl; simp [sig]

theorem compare_plane (f g : Plane →* MulAut (Cp 7)) (same : f=1 ↔ g=1) :
    Nonempty (SemidirectProduct (Cp 7) Plane f ≃* SemidirectProduct (Cp 7) Plane g) := by
  obtain ⟨u,v,inj,changeSig⟩ := compare_plane_signatures _ _ _ _
    (plane_sig_allowed (sig f) _) (plane_sig_allowed (sig f) _)
    (plane_sig_allowed (sig g) _) (plane_sig_allowed (sig g) _)
    ((plane_sig_zero f).trans (same.trans (plane_sig_zero g).symm))
  let h := linearMap u v
  have hi : Function.Injective h := fun _ _ he => inj _ _ (congrArg Multiplicative.toAdd he)
  let e := MulEquiv.ofBijective h (Finite.injective_iff_bijective.mp hi)
  refine ⟨SemidirectProduct.congr (MulEquiv.refl _) e ?_⟩
  intro x
  have he : f x = g (e x) := by
    apply autSevenEquiv.injective
    apply Multiplicative.toAdd.injective
    exact (plane_eval (sig f) x.toAdd).trans ((changeSig x.toAdd).trans
      (plane_eval (sig g) (linearPair u v x.toAdd)).symm)
  rw [he]; rfl

theorem compare_cyclic (f g : Cp 9 →* MulAut (Cp 7)) (same : f=1 ↔ g=1) :
    Nonempty (SemidirectProduct (Cp 7) (Cp 9) f ≃* SemidirectProduct (Cp 7) (Cp 9) g) := by
  obtain ⟨t,inj,changeSig⟩ := compare_cyclic_signatures _ _
    (cyclic_allowed (sig f)) (cyclic_allowed (sig g))
    ((cyclic_sig_zero f).trans (same.trans (cyclic_sig_zero g).symm))
  let h := scaleNine t
  have hi : Function.Injective h := fun _ _ he => inj _ _ (congrArg Multiplicative.toAdd he)
  let e := MulEquiv.ofBijective h (Finite.injective_iff_bijective.mp hi)
  refine ⟨SemidirectProduct.congr (MulEquiv.refl _) e ?_⟩
  intro x
  have he : f x = g (e x) := by
    apply autSevenEquiv.injective
    apply Multiplicative.toAdd.injective
    exact (cyclic_eval (sig f) x.toAdd).trans ((changeSig x.toAdd).trans
      (cyclic_eval (sig g) (t*x.toAdd)).symm)
  rw [he]; rfl

end Erdos1160Certificate.Semiprime

-- Source module Order63
namespace Erdos1160Certificate.Semiprime
open OfficialCount RankStrata Subgroup

def planeEquiv : Multiplicative (Fin 2 → ZMod 3) ≃* Plane where
  toEquiv := finTwoArrowEquiv (ZMod 3)
  map_mul' _ _ := rfl

theorem order_nine_model (P : Type*) [Group P] [Finite P] (hc : Nat.card P=9) :
    Nonempty (P ≃* Cp 9) ∨ Nonempty (P ≃* Plane) := by
  let : Fact (3 : ℕ).Prime := ⟨by decide⟩
  have hc' : Nat.card P=3^2 := hc
  obtain ⟨d, hd,hd',hQ⟩ := exists_stratum hc' (by decide : 0<2)
  rcases (by omega : d=1 ∨ d=2) with rfl|rfl
  · let : IsCyclic P := rank_one_cyclic hQ
    left
    exact ⟨mulEquivOfCyclicCardEq (hc.trans (card_cp 9).symm)⟩
  · right
    obtain ⟨e⟩ := full_rank_model hc' hQ
    exact ⟨e.trans planeEquiv⟩

theorem order63_model (G : FiniteGrp.{0}) (hc : Nat.card G=63) :
    (∃ f : Cp 9 →* MulAut (Cp 7), Nonempty (G ≃* SemidirectProduct (Cp 7) (Cp 9) f)) ∨
    (∃ g : Plane →* MulAut (Cp 7), Nonempty (G ≃* SemidirectProduct (Cp 7) Plane g)) := by
  classical
  let : Fact (7:ℕ).Prime := ⟨by decide⟩
  let : Fact (3:ℕ).Prime := ⟨by decide⟩
  let P : Sylow 3 G := default
  let Q : Sylow 7 G := default
  have cp : Nat.card P = 9 := by rw [P.card_eq_multiplicity,hc]; decide +kernel
  have cq : Nat.card Q = 7 := by rw [Q.card_eq_multiplicity,hc]; decide +kernel
  have iq : Q.index = 9 := by
    have h := Q.toSubgroup.card_mul_index
    change Nat.card Q * Q.index = Nat.card G at h
    rw [cq,hc] at h; omega
  have c1 : Nat.card (Sylow 7 G) = 1 := by
    have hv := Q.card_dvd_index
    rw [iq] at hv
    have hm := card_sylow_modEq_one 7 G
    change Nat.card (Sylow 7 G) % 7 = 1 % 7 at hm
    have hle := Nat.le_of_dvd (by decide : 0<9) hv
    have check : ∀ k : Fin 10, k.val ∣ 9 → k.val % 7 = 1%7 → k.val=1 := by decide +kernel
    exact check ⟨Nat.card (Sylow 7 G),Nat.lt_succ_of_le hle⟩ hv hm
  let : Subsingleton (Sylow 7 G) := (Nat.card_eq_one_iff_unique.mp c1).1
  let : Q.toSubgroup.Normal := Q.normal_of_subsingleton
  have comp : IsComplement' Q.toSubgroup P.toSubgroup := by
    apply isComplement'_of_coprime
    · rw [cq,cp,hc]
    · rw [cq,cp]; decide
  let en := mulEquivOfPrimeCardEq cq (card_cp 7)
  let e := SemidirectProduct.mulEquivSubgroup comp
  rcases order_nine_model P cp with hp' | hp'
  · obtain ⟨ep⟩ := hp'
    exact Or.inl ⟨_,⟨e.symm.trans (SemidirectProduct.congr' en ep)⟩⟩
  · obtain ⟨ep⟩ := hp'
    exact Or.inr ⟨_,⟨e.symm.trans (SemidirectProduct.congr' en ep)⟩⟩

instance sd7finite {D : Type} [Group D] [Finite D] (φ : D →* MulAut (Cp 7)) :
    Finite (SemidirectProduct (Cp 7) D φ) :=
  Finite.of_equiv (Cp 7 × D) SemidirectProduct.equivProd.symm

def actionSet (D : Type) [Group D] [Finite D] : Set IsoClass :=
  Set.range fun φ : D →* MulAut (Cp 7) => classOf (FiniteGrp.of (SemidirectProduct (Cp 7) D φ))

theorem actionSet_bound (D : Type) [Group D] [Finite D]
    (compare : ∀ f g : D →* MulAut (Cp 7), (f=1 ↔ g=1) →
      Nonempty (SemidirectProduct (Cp 7) D f ≃* SemidirectProduct (Cp 7) D g)) :
    (actionSet D).ncard ≤ 2 := by
  classical
  let cls (φ : D →* MulAut (Cp 7)) := classOf (FiniteGrp.of (SemidirectProduct (Cp 7) D φ))
  have eqv (f g : D →* MulAut (Cp 7)) (same : f=1 ↔ g=1) : cls f=cls g := by
    obtain ⟨e⟩ := compare f g same
    exact Quotient.sound (finiteGrp_iso_of_mulEquiv
      (G:=FiniteGrp.of (SemidirectProduct (Cp 7) D f))
      (H:=FiniteGrp.of (SemidirectProduct (Cp 7) D g)) e)
  by_cases h : ∃ g : D →* MulAut (Cp 7), g≠1
  · obtain ⟨g,hg⟩ := h
    have hsub : actionSet D ⊆ {cls 1,cls g} := by
      rintro _ ⟨f,rfl⟩
      by_cases hf : f=1
      · subst f; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr (eqv f g (by simp [hg,hf])))
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by
      by_cases he : cls 1=cls g
      · simp [he]
      · exact (Set.ncard_pair he).le)
  · have hsub : actionSet D ⊆ {cls 1} := by
      rintro _ ⟨f,rfl⟩
      have hf : f=1 := Classical.byContradiction fun h' => h ⟨_,h'⟩
      subst f; rfl
    exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)

theorem all_order_63 : (classesOfOrder 63).ncard ≤ 4 := by
  classical
  have sub : classesOfOrder 63 ⊆ actionSet (Cp 9) ∪ actionSet Plane := by
    rintro _ ⟨G,hc,rfl⟩
    rcases order63_model G hc with ⟨f,⟨e⟩⟩ | ⟨g,⟨e⟩⟩
    · exact Or.inl ⟨f,Quotient.sound (finiteGrp_iso_of_mulEquiv (G:=FiniteGrp.of
        (SemidirectProduct (Cp 7) (Cp 9) f)) (H:=G) e.symm)⟩
    · exact Or.inr ⟨g,Quotient.sound (finiteGrp_iso_of_mulEquiv (G:=FiniteGrp.of
        (SemidirectProduct (Cp 7) Plane g)) (H:=G) e.symm)⟩
  have hfin (D : Type) [Group D] [Finite D] : (actionSet D).Finite := by
    let : Finite (D →* MulAut (Cp 7)) := Finite.of_injective (fun f : D →* MulAut (Cp 7) => (f : D → MulAut (Cp 7))) DFunLike.coe_injective
    exact Set.finite_range _
  exact (Set.ncard_le_ncard sub ((hfin _).union (hfin _))).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add (actionSet_bound _ compare_cyclic)
      (actionSet_bound _ compare_plane)))

end Erdos1160Certificate.Semiprime

-- Source module DirectCube
namespace Erdos1160Certificate.Upper
open OfficialCount

theorem cube_order_bound (p : ℕ) [Fact p.Prime] (odd : Odd p) :
   (solvableClasses (p^3)).ncard ≤ 5 :=
  (solvable_le_all _).trans (Cube.odd_prime_cube_at_most_five odd)

def directList : ℕ → List ℕ
 | 5 => [27] | 6 => [63] | 7 => [81,125] | 8 => [243] | 10 => [729] | _ => []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem direct_remaining_eq (m : ℕ) (hm : 4≤ m) (ht : m≤10) :
    directRemaining m = directList m := by
  interval_cases m <;> decide +kernel

theorem direct_except_three {m n : ℕ} (hm : 4≤ m) (ht : m≤10)
    (ho : Odd n) (hn : ¬n.Prime) (lo : 2^(m-1)<n) (hi : n<2^m)
    (h : n ∉ ([81,243,729] : List ℕ)) :
    (solvableClasses n).ncard ≤ (classesOfOrder (2^m)).ncard := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  by_cases hr : n ∈ directRemaining m
  · rw [direct_remaining_eq m hm ht] at hr
    have h5 : (solvableClasses 125).ncard ≤ 5 := cube_order_bound 5 (by decide)
    have h3 : (solvableClasses 27).ncard ≤ 5 := cube_order_bound 3 (by decide)
    have hl : m ≤ (classesOfOrder (2^m)).ncard := LinearLower.linear_lower m
    have h63 := (solvable_le_all 63).trans Semiprime.all_order_63
    interval_cases m <;> simp_all [directList] <;> omega
  · exact small_direct_except hm ht ho hn lo hi hr

end Erdos1160Certificate.Upper

-- Source module CompactSmallInterval
namespace Erdos1160Certificate.Upper
open OfficialCount

/-- Every eligible order for m from 4 through 10 satisfies the original
solvable-class comparison. This compares counts directly; it does not assert
the exact catalogue maxima used in the separate reduction. -/
theorem complete_small_direct {n m : ℕ} (hm : 4≤ m) (ht : m≤10) (ho : Odd n)
    (hn : ¬n.Prime) (lo : 2^(m-1)<n) (hi : n<2^m) :
    (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n ∧ Group.IsSolvable G}).ncard ≤
    (classesOfOrder (2^m)).ncard := by
  by_cases h : n ∈ ([81,243,729] : List ℕ)
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · have hc := (solvable_le_all 81).trans Cube.order81_comparison
      change (solvableClasses 81).ncard ≤ _
      interval_cases m <;> norm_num at * <;> omega
    · have hc := (solvable_le_all 243).trans standalone_243
      change (solvableClasses 243).ncard ≤ _
      interval_cases m <;> norm_num at * <;> omega
    · have hc := (solvable_le_all 729).trans order729_comparison
      change (solvableClasses 729).ncard ≤ _
      interval_cases m <;> norm_num at * <;> omega
  · exact direct_except_three hm ht ho hn lo hi h

end Erdos1160Certificate.Upper

-- Source module FiniteWindowOnly
namespace Erdos1160Certificate.Upper

def productTest (m i : ℕ) : Bool :=
  let n := 2^(m-1)+2*i+1
  decide (n=3^(n.factorization 3) ∨ factorOrderings n * factorWeights n ≤ binaryLower m)

theorem window_of_check {m : ℕ} (hm : 2≤ m)
    (hcheck : (List.range (2^(m-2))).all (productTest m)=true)
    (n : ℕ) (ho : Odd n) (lo : 2^(m-1)<n) (hi : n<2^m) (hm4 : 4≤ m)
    (hnp : n ≠ 3^(n.factorization 3)) : (solvableClasses n).ncard ≤
      (OfficialCount.classesOfOrder (2^m)).ncard := by
  let B : ℕ := 2^(m-2)
  have h1 : 2^(m-1)=2*B := by change _=2*2^(m-2); rw [←pow_succ']; congr 1; omega
  have h2 : 2^m=4*B := by
    change _=4*2^(m-2)
    rw [show (4:ℕ)=2^2 by decide,←pow_add]; congr 1; omega
  obtain ⟨s,hs⟩ := ho
  let i := s-B
  have hv : i<B ∧ 2^(m-1)+2*i+1 = n := by dsimp only [i]; omega
  have h := List.all_eq_true.mp hcheck i (List.mem_range.mpr hv.1)
  simp only [productTest,hv.2,decide_eq_true_eq] at h
  exact ((explicit_product_bound n (Nat.zero_lt_of_lt lo).ne').trans (h.resolve_left hnp)).trans (complete_lower m hm4)


end Erdos1160Certificate.Upper

-- Source module FastFactorWindow
namespace Erdos1160Certificate.Upper.FastFactor
open Finset

/-- Trial factoring proposes a prime list. Its certificate is checked independently. -/
def trial : ℕ → ℕ → ℕ → List ℕ
  | 0, n, _ => [n]
  | fuel+1, n, d =>
    if n=1 then [] else if n<d*d then [n] else if n%d=0 then
      d :: trial fuel (n/d) d
    else trial fuel n (d+1)

def primeTest (p : ℕ) : Bool :=
  if p ≤ 256 then decide p.Prime else decide (p ≤ 65536 ∧ p.gcd (Nat.factorial 256) = 1)

theorem primeTest_sound {p : ℕ} (h : primeTest p = true) : p.Prime := by
  unfold primeTest at h
  split_ifs at h with hs
  · exact of_decide_eq_true h
  · obtain ⟨hb,hg⟩ := of_decide_eq_true h
    by_contra hn
    have sq := Nat.minFac_sq_le_self (by omega : 0<p) hn
    have cm : p.Coprime (Nat.factorial 256) := hg
    have gt := (Nat.coprime_factorial_iff (by omega : p≠1)).mp cm
    nlinarith only [sq,hb,show 257≤p.minFac by omega]

def valid (L : List ℕ) (n : ℕ) := L.prod == n && L.all primeTest

theorem factors_sound {L : List ℕ} {n : ℕ} (h : valid L n = true) :
    L.Perm n.primeFactorsList := by
  rw [valid,Bool.and_eq_true,beq_iff_eq] at h
  exact Nat.primeFactorsList_unique h.1 (fun p hp => primeTest_sound (List.all_eq_true.mp h.2 p hp))

/-- Valuations only need a short structural recursion since all tested prime powers are small. -/
def val : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k+1, p, n => if n%p=0 then val k p (n/p)+1 else 0

theorem val_eq (k : ℕ) {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (hb : n<p^(k+1)) :
    val k p n = n.factorization p := by
  induction k generalizing n with
  | zero =>
    simp only [val]
    symm
    exact Nat.factorization_eq_zero_of_not_dvd fun hd =>
      (Nat.lt_of_lt_of_le (by simpa using hb : n<p) (Nat.le_of_dvd hn.bot_lt hd)).false
  | succ k ih =>
    simp only [val]
    split_ifs with h
    · have hd := Nat.dvd_of_mod_eq_zero h
      have hpos := Nat.div_pos (Nat.le_of_dvd hn.bot_lt hd) hp.pos
      have hbound : n/p<p^(k+1) := by
        rw [Nat.div_lt_iff_lt_mul hp.pos]
        simpa only [pow_succ p (k+1)] using hb
      rw [ih hpos.ne' hbound]
      have f := congrArg (fun m : ℕ => m.factorization p) (Nat.div_mul_cancel hd)
      simpa only [Nat.factorization_mul hpos.ne' hp.ne_zero, Finsupp.add_apply, hp.factorization_self] using f
    · exact (Nat.factorization_eq_zero_of_not_dvd (fun hd => h (Nat.mod_eq_zero_of_dvd hd))).symm

def cross (L : List ℕ) (p q : ℕ) := ∑ i ∈ range (L.count q), val 16 p (q^(i+1)-1)

def fastProduct (L : List ℕ) :=
  let S := L.toFinset
  Nat.multinomial S L.count * ∏ p ∈ S, p^(cubicMass (L.count p) +
    L.count p * ∑ q ∈ S.erase p, cross L p q)

theorem fastProduct_eq {L : List ℕ} {n : ℕ} (hc : valid L n = true) (hn : n≠0) (limit : n≤65536) :
    fastProduct L = factorOrderings n * factorWeights n := by
  have perm := factors_sound hc
  have counts (p : ℕ) : L.count p = n.factorization p := (perm.count_eq p).trans Nat.primeFactorsList_count_eq
  have S : L.toFinset = n.primeFactors := by ext p; simpa only [Nat.primeFactors,List.mem_toFinset] using perm.mem_iff
  have crossEq (p : ℕ) (hp : p∈n.primeFactors) (q : ℕ) (hq : q∈n.primeFactors) :
      cross L p q = crossMass n p q := by
    unfold cross crossMass
    rw [counts]
    apply sum_congr rfl
    intro i hi
    have qp := Nat.prime_of_mem_primeFactors hq
    have pp := Nat.prime_of_mem_primeFactors hp
    have hle : q^(i+1) ≤ n := (Nat.pow_le_pow_right qp.pos (mem_range.mp hi)).trans
      (Nat.le_of_dvd hn.bot_lt (Nat.ordProj_dvd n q))
    have hne := Nat.sub_ne_zero_of_lt (one_lt_pow₀ qp.one_lt (Nat.succ_ne_zero i))
    apply val_eq 16 pp hne
    have hpow : (2:ℕ)^17 ≤ p^17 := Nat.pow_le_pow_left pp.two_le _
    change q^(i+1)-1 < p^17
    exact lt_of_le_of_lt (Nat.sub_le _ _) (hle.trans_lt (limit.trans_lt (lt_of_lt_of_le (by decide : 65536 < 2^17) hpow)))
  unfold fastProduct factorOrderings factorWeights
  rw [S]
  dsimp only
  congr 1
  · exact Nat.multinomial_congr (fun p _ => counts p)
  · apply prod_congr rfl
    intro p hp
    simp only [counts,primeWeight,crossTotal]
    congr 3
    apply sum_congr rfl
    intro q hq
    exact crossEq p hp q (mem_of_mem_erase hq)

def fastTest (bound n : ℕ) :=
  let L := trial 280 n 2
  valid L n && decide (n=3^(L.count 3) ∨ fastProduct L ≤ bound)

theorem fastTest_spec {bound n : ℕ} (hn : n≠0) (limit : n≤65536)
    (h : fastTest bound n = true) :
    n=3^(n.factorization 3) ∨ factorOrderings n * factorWeights n ≤ bound := by
  let L := trial 280 n 2
  change (valid L n && decide (n = 3^(L.count 3) ∨ fastProduct L ≤ bound)) = true at h
  rw [Bool.and_eq_true,decide_eq_true_eq] at h
  rw [fastProduct_eq h.1 hn limit, (factors_sound h.1).count_eq 3,
    Nat.primeFactorsList_count_eq] at h
  exact h.2


/-- Executable window cost with a verified fallback. Only the fast branch is needed
by the dyadic certificates; the fallback keeps the pointwise equation unconditional. -/
def fastUpper (n : ℕ) : ℕ :=
  let L := trial 280 n 2
  if n≠0 ∧ n≤65536 ∧ valid L n=true then fastProduct L else factorOrderings n * factorWeights n

theorem fastUpper_eq (n : ℕ) : fastUpper n = factorOrderings n * factorWeights n := by
  unfold fastUpper
  dsimp only
  split_ifs with h
  · exact fastProduct_eq h.2.2 h.1 h.2.1
  · rfl

theorem fastThreeVal (n : ℕ) (hn : n≠0) (h : n≤65536) : val 16 3 n = n.factorization 3 :=
  val_eq 16 (by decide) hn (h.trans_lt (by decide))

end Erdos1160Certificate.Upper.FastFactor

-- Source module LargeRange
namespace Erdos1160Certificate

/-- Scaled integer comparison between the solvable-group upper exponent and the
square-map lower exponent, with no truncated subtraction in the inequality. -/
def LargeComparison (m d r : Nat) : Prop :=
  d + r = m ∧ r ≤ d * (d + 1) / 2 ∧
  10^10 * m^3 + (6 * 158496^2) * (2*m + d^2 + r^2) ≤
    (6 * 158496^2) * r * (d * (d+1) / 2)

instance (m d r : Nat) : Decidable (LargeComparison m d r) := by
  unfold LargeComparison
  infer_instance

private def checkOffset (i : Nat) : Bool :=
  let m := 62 + i
  let d := 2*m/3
  decide (LargeComparison m d (m-d))

set_option maxRecDepth 8192 in
private theorem checkAll : (List.range 238).all checkOffset = true := by
  decide +kernel

theorem largeRange (m : Nat) (hm : 62 ≤ m) (ht : m < 300) :
    ∃ d r : Nat, LargeComparison m d r := by
  have hi : m - 62 ∈ List.range 238 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp checkAll (m-62) hi
  unfold checkOffset at h
  simp only [show 62 + (m-62) = m by omega] at h
  exact ⟨_, _, of_decide_eq_true h⟩

end Erdos1160Certificate

namespace Erdos1160Certificate

/-- This exact power inequality gives the rational lower estimate on log₂ 3
used in the large-range comparison after taking logarithms. -/
theorem logThreeInput : 2^158496 < (3 : Nat)^100000 := by
  decide +kernel

/-- Turn the subtraction-free check into a natural exponent usable as the
exponent of a lower bound for the number of groups. -/
theorem exponentBudget (m : Nat) (hm : 62 ≤ m) (ht : m < 300) :
    ∃ d r : Nat, d+r=m ∧ r≤d*(d+1)/2 ∧
      10^10*m^3+(6*158496^2)*(2*m) ≤
      (6*158496^2)*(r*(d*(d+1)/2)-(d^2+r^2)) := by
  obtain ⟨d,r,heq,hD,h⟩ := largeRange m hm ht
  refine ⟨d,r,heq,hD,?_⟩
  rw [Nat.mul_assoc (6*158496^2) r] at h
  generalize d^2 = D2 at *
  generalize r^2 = R2 at *
  generalize r*(d*(d+1)/2) = T at *
  omega

end Erdos1160Certificate

-- Source module LargeAssembly
namespace Erdos1160Certificate.Upper
open OfficialCount

def squareExponent (m : ℕ) : ℕ :=
  (Finset.range (m+1)).sup fun d => (m-d)*(d*(d+1)/2-(m-d))-d^2

def budgetScale : ℕ := 6*158496^2

def scaledBudget (m : ℕ) := 10^10*m^3 + budgetScale*(2*m)

noncomputable def realBudget (m : ℕ) : ℝ := (m:ℝ)^3/(6*((158496:ℝ)/100000)^2) + 2*m

theorem scaledBudget_le (m : ℕ) (hm : 62≤ m) (ht : m<300) :
    scaledBudget m ≤ budgetScale*squareExponent m := by
  obtain ⟨d,r,hdr,_,hb⟩ := exponentBudget m hm ht
  have hd : d ∈ Finset.range (m+1) := Finset.mem_range.mpr (by omega)
  have hr : m-d=r := by omega
  have he := Finset.le_sup (f := fun k : ℕ => (m-k)*(k*(k+1)/2-(m-k))-k^2) hd
  change (m-d)*(d*(d+1)/2-(m-d))-d^2 ≤ squareExponent m at he
  rw [hr,Nat.mul_sub,Nat.sub_sub,← sq,Nat.add_comm (r^2) (d^2)] at he
  exact hb.trans (Nat.mul_le_mul_left _ he)

theorem large_from_nat {m x : ℕ} (hm : 62≤ m) (ht : m<300)
    (h : x^budgetScale ≤ 2^scaledBudget m) : x ≤ (classesOfOrder (2^m)).ncard := by
  apply le_trans _ (square_sup_lower m)
  apply (Nat.pow_le_pow_iff_left (by decide : budgetScale≠0)).mp
  change _ ≤ (2^(squareExponent m))^budgetScale
  rw [← pow_mul,Nat.mul_comm (squareExponent m)]
  exact h.trans (Nat.pow_le_pow_right (by decide) (scaledBudget_le m hm ht))

theorem realBudget_le (m : ℕ) (hm : 62≤ m) (ht : m<300) :
    realBudget m ≤ (squareExponent m : ℝ) := by
  have hb := scaledBudget_le m hm ht
  dsimp only [scaledBudget,budgetScale] at hb
  have hh : (10:ℝ)^10 * (m:ℝ)^3 + (6*158496^2)*(2*(m:ℝ)) ≤
      (6*158496^2)*(squareExponent m : ℝ) := by exact_mod_cast hb
  unfold realBudget
  norm_num at hh ⊢
  linarith

theorem lower_logb_three : (158496:ℝ)/100000 ≤ Real.logb 2 3 := by
  have h : (2:ℝ)^158496 < (3:ℝ)^100000 := by exact_mod_cast logThreeInput
  have hl := Real.logb_lt_logb (b:=2) (by norm_num) (pow_pos (by norm_num) _) h
  rw [Real.logb_pow,Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hl
  norm_num at hl
  linarith only [hl]

theorem logbBudget_le_real (m : ℕ) :
    (m:ℝ)^3/(6*(Real.logb 2 3)^2) + 2*m ≤ realBudget m := by
  unfold realBudget
  apply add_le_add_left
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  gcongr
  exact lower_logb_three

theorem large_from_real {m x : ℕ} (hm : 62≤ m) (ht : m<300)
    (h : (x:ℝ) ≤ (2:ℝ)^realBudget m) : x ≤ (classesOfOrder (2^m)).ncard := by
  have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (realBudget_le m hm ht)
  rw [Real.rpow_natCast] at h2
  have : x ≤ 2^squareExponent m := by exact_mod_cast h.trans h2
  exact this.trans (square_sup_lower m)

theorem large_from_logb {m x : ℕ} (hm : 62≤ m) (ht : m<300)
    (h : Real.logb 2 x ≤ (m:ℝ)^3/(6*(Real.logb 2 3)^2) + 2*m) :
    x ≤ (classesOfOrder (2^m)).ncard := by
  by_cases hx : x=0
  · simp [hx]
  have xp : (0:ℝ)<x := by exact_mod_cast Nat.pos_of_ne_zero hx
  exact large_from_real hm ht ((Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) xp).mp
    (h.trans (logbBudget_le_real m)))

theorem large_solvable_from_logb {n m : ℕ} (hn : n≠0) (hm : 62≤ m) (ht : m<300)
    (h : Real.logb 2 (factorOrderings n * factorWeights n : ℕ) ≤
      (m:ℝ)^3/(6*(Real.logb 2 3)^2) + 2*m) :
    (solvableClasses n).ncard ≤ (classesOfOrder (2^m)).ncard :=
  (explicit_product_bound n hn).trans (large_from_logb hm ht h)

end Erdos1160Certificate.Upper

-- Source module OrderingBudget
namespace Erdos1160Certificate.Upper

theorem divisor_square_charge {n p : ℕ} (hp : 2≤p) (hd : p∣n) :
    (n/p)^2 ≤ n^2/(p-1)-n^2/p := by
  obtain ⟨t,rfl⟩ := hd
  have pos : 0<p := by omega
  have sq : (p*t)^2/p = p*t^2 := by
    rw [mul_pow, pow_two p, Nat.mul_assoc, Nat.mul_div_cancel_left _ pos]
  rw [Nat.mul_div_cancel_left _ pos,sq]
  suffices ht : t^2+p*t^2 ≤ (p*t)^2/(p-1) by omega
  apply (Nat.le_div_iff_mul_le (by omega : 0<p-1)).mpr
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  simp only [Nat.add_one_sub_one]
  nlinarith only [Nat.zero_le (t^2)]

theorem telescoping_charge (c k : ℕ) :
    ∑ p ∈ Finset.Ico 2 (k+2), (c/(p-1)-c/p) = c - c/(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k+1+2=(k+2)+1 by omega, Finset.sum_Ico_succ_top (by omega : 2≤k+2), ih]

    rw [show k+2-1=k+1 by omega]
    change c-c/(k+1)+(c/(k+1)-c/(k+2))=c-c/(k+2)
    have h1 := Nat.div_le_self c (k+1)
    have h2 : c/(k+2) ≤ c/(k+1) := Nat.div_le_div_left (by omega) (by omega)
    omega

theorem factorOrderings_le_square (n : ℕ) (hn : 0<n) : factorOrderings n ≤ n^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n=1
    · subst n; simp [factorOrderings,Nat.multinomial]
    have h1 : 1<n := by omega
    rw [← sum_factorOrderings_pred h1]
    calc
      _ ≤ ∑ p ∈ n.primeFactors, (n^2/(p-1)-n^2/p) := by
        apply Finset.sum_le_sum
        intro p h
        obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
        exact (ih _ (Nat.div_lt_self hn hp.one_lt) (Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos)).trans
          (divisor_square_charge hp.two_le hd)
      _ ≤ ∑ p ∈ Finset.Ico 2 (n+2), (n^2/(p-1)-n^2/p) := by
        apply Finset.sum_le_sum_of_subset
        intro p h
        obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
        exact Finset.mem_Ico.mpr ⟨hp.two_le,by have := Nat.le_of_dvd hn hd; omega⟩
      _ ≤ n^2 := by rw [telescoping_charge]; exact Nat.sub_le _ _

end Erdos1160Certificate.Upper

-- Source module CubicEnvelope
namespace Erdos1160Certificate.Envelope

def cross {ι : Type*} [LinearOrder ι] (s : Finset ι) (x : ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, if i < j then x i * x j else 0

theorem square_decomp {ι : Type*} [LinearOrder ι] (s : Finset ι) (x : ι → ℝ) :
    (∑ i ∈ s, x i)^2 = (∑ i ∈ s, (x i)^2) + 2 * cross s x := by
  classical
  have sym :
      (∑ i ∈ s, ∑ j ∈ s, if j < i then x j * x i else 0) = cross s x := Finset.sum_comm
  have term (i j : ι) : x i*x j =
      (if i=j then x i^2 else 0)+(if i < j then x i*x j else 0)+(if j < i then x j*x i else 0) := by
    rcases lt_trichotomy i j with h|h|h
    · simp [h,h.ne,h.not_gt]
    · simp [h,pow_two]
    · simp [h,h.ne',h.not_gt,mul_comm]
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, x i*x j := by rw [pow_two,Finset.sum_mul_sum]
    _ = ∑ i ∈ s, ∑ j ∈ s, ((if i=j then x i^2 else 0)+(if i < j then x i*x j else 0)+(if j < i then x j*x i else 0)) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => term i j
    _ = _ := by
      simp only [Finset.sum_add_distrib,sym]
      have diag : (∑ i ∈ s, ∑ j ∈ s, if i=j then x i^2 else 0) = ∑ i ∈ s, x i^2 := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [hi]
      rw [diag]
      unfold cross
      ring

theorem cross_nonneg {ι : Type*} [LinearOrder ι] (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i∈s, 0 ≤ x i) : 0 ≤ cross s x := by
  apply Finset.sum_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro j hj
  split <;> first | exact mul_nonneg (hx i hi) (hx j hj) | exact le_rfl

/-- This choice of coefficient admits a simple rational lower bound:
log₂(3) ≤ 8/5 since 3^5 ≤ 2^8. -/
noncomputable def cubicConstant : ℝ := 1/(6*(Real.logb 2 3)^2)

theorem constant_lower : (1/16 : ℝ) ≤ cubicConstant := by
  have lpos : 0 < Real.logb 2 3 := Real.logb_pos (by norm_num) (by norm_num)
  have h := Real.logb_le_logb_of_le (b:=2) (by norm_num) (x:=(3:ℝ)^5) (by norm_num)
    (y:=(2:ℝ)^8) (by norm_num)
  rw [Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one (by norm_num)] at h
  norm_num at h
  unfold cubicConstant
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith [sq_nonneg ((8:ℝ)/5 - Real.logb 2 3),
    mul_nonneg (show 0≤(8:ℝ)/5 - Real.logb 2 3 by linarith) (show 0≤(8:ℝ)/5 + Real.logb 2 3 by linarith)]

/-- The algebraic form allows any coefficient C and any uniform pair
cost B satisfying B ≤ 2CX. -/
theorem absorb_cross {ι : Type*} [LinearOrder ι] (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i∈s, 0 ≤ x i) (C B : ℝ) (hc : 0 ≤ C)
    (hb : B ≤ 2*C*∑ i ∈ s, x i) :
    C*(∑ i ∈ s, (x i)^3) + B*cross s x ≤ C*(∑ i ∈ s, x i)^3 := by
  let X := ∑ i∈s, x i
  have hsum : ∑ i∈s, (x i)^3 ≤ X*∑ i∈s, (x i)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hle : x i ≤ X := Finset.single_le_sum hx hi
    calc
      _ = x i * (x i)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have hcross := mul_le_mul_of_nonneg_right hb (cross_nonneg s x hx)
  have hdiag := mul_le_mul_of_nonneg_left hsum hc
  have hd : X^2 = (∑ i∈s,(x i)^2) + 2*cross s x := square_decomp s x
  change C*_ + B*_ ≤ C*X^3
  change B*cross s x ≤ 2*C*X*cross s x at hcross
  calc
    _ ≤ C*(X*∑ i∈s,(x i)^2) + 2*C*X*cross s x := add_le_add hdiag hcross
    _ = C*X*((∑ i∈s,(x i)^2)+2*cross s x) := by ring
    _ = C*X^3 := by rw [←hd]; ring

theorem solvable_cubic_envelope {ι : Type*} [LinearOrder ι] (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i∈s, 0 ≤ x i) (hX : 12 ≤ ∑ i∈s, x i) :
    cubicConstant*(∑ i∈s, (x i)^3) + (3/2:ℝ)*cross s x ≤ cubicConstant*(∑ i∈s, x i)^3 := by
  have hC := constant_lower
  apply absorb_cross s x hx _ _ (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr hC) (show 0≤∑ i∈s,x i by linarith)]

end Erdos1160Certificate.Envelope

-- Source module LargeProduct
namespace Erdos1160Certificate.Upper
open Envelope

theorem log_order_cost {n : ℕ} (hn : 0<n) :
    Real.logb 2 (factorOrderings n) ≤ 2*Real.logb 2 n := by
  have hm : 0 < factorOrderings n := Nat.multinomial_pos _ _
  have h := Real.logb_le_logb_of_le (b:=2) (by norm_num)
    (show (0:ℝ)<factorOrderings n by exact_mod_cast hm)
    (show (factorOrderings n:ℝ) ≤ (n:ℝ)^2 by exact_mod_cast factorOrderings_le_square n hn)
  simpa [Real.logb_pow] using h

theorem weights_pos (n : ℕ) : 0<factorWeights n := by
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

theorem dyadic_log_bounds {n m : ℕ} (hm : 13 ≤ m) (lo : 2^(m-1)<n) (hi : n<2^m) :
    12 ≤ Real.logb 2 n ∧ Real.logb 2 n ≤ m := by
  have hN : (0:ℝ)<n := by exact_mod_cast Nat.zero_lt_of_lt lo
  have h12 : (2:ℝ)^12 ≤ n := by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 12≤ m-1)).trans lo.le
  have lo' := Real.logb_le_logb_of_le (b:=2) (by norm_num) (by positivity : 0<(2:ℝ)^12) h12
  have hi' := Real.logb_le_logb_of_le (b:=2) (by norm_num) hN (show (n:ℝ)≤(2:ℝ)^m by exact_mod_cast hi.le)
  simpa only [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one,Nat.cast_ofNat] using And.intro lo' hi'

theorem from_weight_envelope {n m : ℕ} (hm : 62≤ m) (ht : m<300) (lo : 2^(m-1)<n) (hi : n<2^m)
    (b : Real.logb 2 (factorWeights n) ≤ cubicConstant*(Real.logb 2 n)^3) :
    (solvableClasses n).ncard ≤ (OfficialCount.classesOfOrder (2^m)).ncard := by
  have hn := Nat.zero_lt_of_lt lo
  obtain ⟨hl,hm'⟩ := dyadic_log_bounds (by omega) lo hi
  apply large_solvable_from_logb hn.ne' hm ht
  rw [Nat.cast_mul,Real.logb_mul (by exact_mod_cast (Nat.multinomial_pos _ _).ne' : (factorOrderings n:ℝ)≠0)
    (by exact_mod_cast (weights_pos n).ne')]
  have hc : 0≤cubicConstant := le_trans (by norm_num) constant_lower
  have hp : (Real.logb 2 n)^3 ≤ (m:ℝ)^3 := by gcongr
  have hh := mul_le_mul_of_nonneg_left hp hc
  have he : cubicConstant*(m:ℝ)^3 = (m:ℝ)^3/(6*(Real.logb 2 3)^2) := by
    simp [cubicConstant,div_eq_mul_inv,mul_comm]
  rw [←he]
  linarith [log_order_cost hn]

end Erdos1160Certificate.Upper

-- Source module PurePowerMiddle
namespace Erdos1160Certificate.Upper
open OfficialCount Finset

def middleSquareExp (m : ℕ) := (range (m+1)).sup fun d =>
  (m-d)*(d*(d+1)/2-(m-d))-d^2

def roundedRank (m a d : ℕ) := (m*(d*(a-d))+1)/2

def roundedFixedBound (m a : ℕ) := 2 + ∑ d ∈ Ico 2 a, 2^roundedRank m a d

theorem rounded_rank_le {p a m : ℕ} (ha : 0<a) (hi : p^a ≤ 2^m) (d : ℕ) :
    p^(a*d*(a-d)/2) ≤ 2^roundedRank m a d := by
  let t := d*(a-d)
  let l := a*t/2
  let u := (m*t+1)/2
  have h1 : l*2 ≤ a*t := Nat.div_mul_le_self _ _
  have h2 : m*t ≤ u*2 := by dsimp only [u]; omega
  have h3 := Nat.mul_le_mul_left m h1
  have h4 := Nat.mul_le_mul_left a h2
  have hmul : m*l ≤ u*a := by nlinarith only [h3,h4]
  change p^(a*d*(a-d)/2) ≤ 2^u
  rw [Nat.mul_assoc a d]
  apply (Nat.pow_le_pow_iff_left ha.ne').mp
  change (p^l)^a ≤ (2^u)^a
  calc
    _ = (p^a)^l := by rw [←pow_mul, ←pow_mul, Nat.mul_comm]
    _ ≤ (2^m)^l := Nat.pow_le_pow_left hi _
    _ ≤ (2^u)^a := by rw [←pow_mul,←pow_mul]; exact Nat.pow_le_pow_right (by decide) hmul

theorem rounded_count {p a m : ℕ} [Fact p.Prime] (ha : 2≤a) (hi : p^a<2^m) :
    (classesOfOrder (p^a)).ncard ≤ roundedFixedBound m a :=
  (fixed_rank_prime_power_upper ha).trans (Nat.add_le_add_left
    (sum_le_sum fun d _ => rounded_rank_le (by omega) hi.le d) _)

def roughExceptions : List (ℕ × ℕ) := [(11,6),(12,7),(13,8),(16,10)]

def middleCheck (m a : ℕ) : Bool := decide
  (2^m ≤ 3^a ∨ (m,a)∈roughExceptions ∨ roundedFixedBound m a ≤ 2^(middleSquareExp m))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
theorem validated_pairs :
    (List.range 51).all (fun i => (List.range (11+i+1)).all (middleCheck (11+i))) = true := by
  decide +kernel

theorem ordinary_middle_power {m p a : ℕ} [hp : Fact p.Prime] (hm : 11≤ m) (ht : m≤61)
    (hp3 : 3≤p) (ha : 2≤a) (hi : p^a<2^m) (ex : (m,a)∉roughExceptions) :
    (classesOfOrder (p^a)).ncard ≤ (classesOfOrder (2^m)).ncard := by
  have ha' : a< m := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    ((Nat.pow_le_pow_left (by omega : 2≤p) a).trans_lt hi)
  have check := List.all_eq_true.mp validated_pairs (m-11) (List.mem_range.mpr (by omega))
  rw [show 11+(m-11)=m by omega] at check
  have ca := List.all_eq_true.mp check a (List.mem_range.mpr (by omega))
  simp only [middleCheck,decide_eq_true_eq] at ca
  have hpow : 3^a<2^m := (Nat.pow_le_pow_left hp3 a).trans_lt hi
  exact (rounded_count ha hi).trans
    (((ca.resolve_left hpow.not_ge).resolve_left ex).trans (square_sup_lower m))

end Erdos1160Certificate.Upper

-- Source module ExceptionalPure
namespace Erdos1160Certificate.Upper
open OfficialCount Finset

def projCap (p a d : ℕ) :=
  (2*p^((d-1)*d/2)) * ∏ i ∈ Ico (d+1) a, ((p^rankStepExponent d i-1)/(p-1))

theorem proj_rank_cap {p a d : ℕ} [Fact p.Prime] (hodd : Odd p) (hd : 0<d) (ha : d+1≤a) :
    (rankClasses p a d).ncard ≤ projCap p a d := by
  induction a, ha using Nat.le_induction with
  | base =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    simpa [projCap] using Cube.first_central_count hodd k
  | succ a hda ih =>
    have h := projective_rank_step_explicit (p:=p) hd (by omega : d≤a)
    apply h.trans
    unfold projCap at *
    rw [Finset.prod_Ico_succ_top hda, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ ih

def totalProjectiveCap (p a : ℕ) := 2+∑ d∈Ico 2 a, projCap p a d

theorem proj_total_cap {p a : ℕ} [Fact p.Prime] (hodd : Odd p) (ha : 2≤a) :
    (classesOfOrder (p^a)).ncard ≤ totalProjectiveCap p a := by
  apply (all_classes_le_rank_sum (p:=p) (a:=a) (by omega)).trans
  have hs : Icc 1 a = insert 1 (insert a (Ico 2 a)) := by ext x; simp; omega
  rw [hs, sum_insert (by simp; omega), sum_insert (by simp)]
  have hle : ∑ d ∈ Ico 2 a, (rankClasses p a d).ncard ≤ ∑ d ∈ Ico 2 a, projCap p a d :=
    sum_le_sum fun d hd => proj_rank_cap hodd (by have := (mem_Ico.mp hd).1; omega)
      (by have := (mem_Ico.mp hd).2; omega)
  have h1 := rank_one_count (p:=p) a
  have h2 := rank_full_count (p:=p) a
  unfold totalProjectiveCap
  omega

theorem cap_le_sharp {p a d r : ℕ} [Fact p.Prime] (hodd : Odd p) (ha : 2≤a) (hr : r≤d*(d+1)/2)
    (h : totalProjectiveCap p a * ((∏ i : Fin d, (2^d-2^i.val)) * (∏ i : Fin r, (2^r-2^i.val))) ≤
       (∏ i : Fin r, (2^(d*(d+1)/2)-2^i.val)))
    (pos : 0 < ((∏ i : Fin d, (2^d-2^i.val)) * (∏ i : Fin r, (2^r-2^i.val)))) :
    (classesOfOrder (p^a)).ncard ≤ (classesOfOrder (2^(d+r))).ncard := by
  have he := h.trans (SharpBinary.sharp_orbit_bound d r hr)
  exact (proj_total_cap hodd ha).trans (Nat.le_of_mul_le_mul_right he pos)

theorem force_three {p m a : ℕ} (h3 : 3≤p) (hi : p^a < 2^m) (hc : 2^m ≤ 4^a) : p=3 := by
  by_contra h
  have h4 : 4≤p := by omega
  exact hc.not_gt ((Nat.pow_le_pow_left h4 a).trans_lt hi)

theorem pure_power_middle {m p a : ℕ} [Fact p.Prime] (hm : 11≤ m) (ht : m≤61) (hp3 : 3≤p)
    (ha : 2≤a) (lo : 2^(m-1)<p^a) (hi : p^a<2^m) :
    (classesOfOrder (p^a)).ncard ≤ (classesOfOrder (2^m)).ncard := by
  by_cases hx : (m,a) ∈ roughExceptions
  · simp only [roughExceptions,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hx
    rcases hx with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals
      have he := force_three hp3 hi (by decide)
      subst p
    · norm_num at lo
    · exact cap_le_sharp (d:=7) (r:=5) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    · exact cap_le_sharp (d:=8) (r:=5) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    · exact cap_le_sharp (d:=10) (r:=6) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact ordinary_middle_power hm ht hp3 ha hi hx

end Erdos1160Certificate.Upper

namespace Erdos1160Certificate.Upper
open OfficialCount

theorem singleton_prime_middle {m n : ℕ} (hm : 11≤ m) (ht : m≤61) (ho : Odd n) (hnp : ¬ n.Prime)
    (lo : 2^(m-1)<n) (hi : n<2^m) (hc : n.primeFactors.card=1) :
    (solvableClasses n).ncard ≤ (classesOfOrder (2^m)).ncard := by
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hc
  have hmemp : p∈n.primeFactors := hp ▸ Finset.mem_singleton_self p
  have pp := Nat.prime_of_mem_primeFactors hmemp
  have hN : n≠0 := (Nat.zero_lt_of_lt lo).ne'
  have hpow : n=p^(n.factorization p) := by
    have H := Nat.prod_primeFactors_pow_factorization hN
    simpa only [hp,Finset.prod_singleton] using H
  have hval : 2≤n.factorization p := by
    have hv := pp.factorization_pos_of_dvd hN (Nat.mem_primeFactors.mp hmemp).2.1
    by_contra! hh
    have one : n.factorization p=1 := by omega
    rw [one,pow_one] at hpow
    exact hnp (hpow ▸ pp)
  have p3 : 3≤p := by
    have hp2 := pp.two_le
    have neq : p≠2 := by rintro rfl; exact ho.not_two_dvd_nat ((Nat.mem_primeFactors.mp hmemp).2.1)
    omega
  let : Fact p.Prime := ⟨pp⟩
  have hall := pure_power_middle hm ht p3 hval (hpow ▸ lo) (hpow ▸ hi)
  apply le_trans (b := (classesOfOrder n).ncard)
  · apply Set.ncard_le_ncard _ (finite_groups_of_order n)
    rintro _ ⟨G,⟨card,_⟩,rfl⟩
    exact ⟨G,card,rfl⟩
  · simpa only [←hpow] using hall

end Erdos1160Certificate.Upper

-- Source module CrossMassLTE
namespace Erdos1160Certificate.Upper
open Finset

private theorem cross_dvd_iff {p q : ℕ} [NeZero p] (hq : 0<q) (hc : q.Coprime p) (j : ℕ) :
    p ∣ q^j-1 ↔ orderOf (ZMod.unitOfCoprime q hc) ∣ j := by
  rw [orderOf_dvd_iff_pow_eq_one, Units.ext_iff, Units.val_pow_eq_pow_val,
    ZMod.coe_unitOfCoprime, Units.val_one]
  rw [←ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow j q hq),
    Nat.cast_pow,Nat.cast_one,sub_eq_zero]

/-- The cross-prime valuation in the GL order admits an exact formula at
multiples of the multiplicative order; LTE supplies the factorial correction. -/
theorem cross_sum_formula {p q : ℕ} (hp : p.Prime) (hodd : Odd p) (hq : 1<q)
    (hc : q.Coprime p) (a : ℕ) :
    let f := orderOf (ZMod.unitOfCoprime q hc)
    (∑ j ∈ range a, (q^(j+1)-1).factorization p) =
      (a/f) * (q^f-1).factorization p + (a/f).factorial.factorization p := by
  let _ : Fact p.Prime := ⟨hp⟩
  let f := orderOf (ZMod.unitOfCoprime q hc)
  have hf : 0<f := orderOf_pos _
  have hq0 : 0<q := by omega
  have ht (j) : p ∣ q^j-1 ↔ f ∣ j := cross_dvd_iff hq0 hc j
  have hbase := (ht f).mpr (dvd_refl f)
  have hx : ¬p∣q^f := fun hd => (hp.coprime_iff_not_dvd.mp hc.symm) (hp.dvd_of_dvd_pow hd)
  change _ = (a/f) * (q^f-1).factorization p + (a/f).factorial.factorization p
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ,ih]
    by_cases hdiv : f ∣ a+1
    · let t := (a+1)/f
      have he : f*t = a+1 := Nat.mul_div_cancel' hdiv
      have tn : t≠0 := fun e => by simp [e] at he
      have factor : (q^(a+1)-1).factorization p = (q^f-1).factorization p + t.factorization p := by
        have lte := padicValNat.pow_sub_pow (x:=q^f) (y:=1) hodd
          (Nat.one_lt_pow hf.ne' hq) hbase hx tn
        simpa only [← pow_mul, he, one_pow, ← Nat.factorization_def _ hp] using lte
      have succdiv : t = a/f+1 := Nat.succ_div_of_dvd hdiv
      change _ = t * (q^f-1).factorization p + t.factorial.factorization p
      rw [factor,succdiv, Nat.factorial_succ, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _),
        Finsupp.add_apply,Nat.add_mul,one_mul]
      omega
    · have zero := Nat.factorization_eq_zero_of_not_dvd ((ht _).not.mpr hdiv)
      rw [zero,Nat.add_zero,Nat.succ_div_of_not_dvd hdiv]

theorem cross_pow_bound {p q : ℕ} (hp : p.Prime) (hodd : Odd p) (hq : 1<q)
    (hc : q.Coprime p) (a : ℕ) :
    p^(∑ j ∈ range a, (q^(j+1)-1).factorization p) ≤ q^a * p^(a/(p-1)) := by
  rw [cross_sum_formula hp hodd hq hc a]
  let f := orderOf (ZMod.unitOfCoprime q hc)
  have fp : 0<f := by
    let _ : NeZero p := ⟨hp.ne_zero⟩
    exact orderOf_pos _
  change p^((a/f)*(q^f-1).factorization p + (a/f).factorial.factorization p) ≤ _
  rw [pow_add, Nat.mul_comm (a/f), pow_mul]
  apply Nat.mul_le_mul
  · have qbig := Nat.one_lt_pow fp.ne' hq
    have bound : p^(q^f-1).factorization p ≤ q^f :=
      (Nat.ordProj_le p (by omega : q^f-1 ≠ 0)).trans (Nat.sub_le _ _)
    refine (Nat.pow_le_pow_left bound _).trans ?_
    rw [←pow_mul]
    apply Nat.pow_le_pow_right (by omega)
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self a f
  · exact Nat.pow_le_pow_right hp.pos ((Nat.factorization_factorial_le_div_pred hp _).trans
        (Nat.div_le_div_right (Nat.div_le_self a f)))

theorem crossMass_pow_le (n p q : ℕ) (hp : p.Prime) (hodd : Odd p)
    (hq : q.Prime) (hne : p≠q) :
    p^(crossMass n p q) ≤ q^(n.factorization q) * p^(n.factorization q / (p-1)) :=
  cross_pow_bound hp hodd hq.one_lt ((Nat.coprime_primes hq hp).mpr hne.symm) _

end Erdos1160Certificate.Upper

-- Source module CrossPairLog
namespace Erdos1160Certificate.Upper

theorem cross_log_directed (n p q k : ℕ) (hp : p.Prime) (hp3 : 3≤p)
    (hq : q.Prime) (hne : p≠q) (hk : k ≤ p-1) :
    (k:ℝ) * (Real.logb 2 p * crossMass n p q) ≤
      (n.factorization q : ℝ) * ((k : ℝ)*Real.logb 2 q + Real.logb 2 p) := by
  let a := n.factorization q
  have hx := crossMass_pow_le n p q hp (hp.odd_iff.mpr hp3) hq hne
  have hn : (p:ℝ)^(crossMass n p q) ≤ (q:ℝ)^a * (p:ℝ)^(a/(p-1)) := by exact_mod_cast hx
  have pp : (0:ℝ)<p := by exact_mod_cast hp.pos
  have qq : (0:ℝ)<q := by exact_mod_cast hq.pos
  have logp : 0 ≤ Real.logb 2 p := (Real.logb_pos (by norm_num) (by exact_mod_cast hp.one_lt)).le
  have hr := Real.logb_le_logb_of_le (b:=2) (by norm_num) (by positivity) hn
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow, Real.logb_pow] at hr
  have divBound : k * (a / (p-1)) ≤ a :=
    (Nat.mul_le_mul_right (a/(p-1)) hk).trans ((Nat.mul_comm _ _) ▸ Nat.div_mul_le_self a (p-1))
  have dR : (k:ℝ) * ((a/(p-1) : ℕ):ℝ) ≤ (a:ℝ) := by exact_mod_cast divBound
  change _ ≤ (a:ℝ) * _
  have h₁ := mul_le_mul_of_nonneg_left hr (show (0:ℝ) ≤ k by positivity)
  have h₂ := mul_le_mul_of_nonneg_right dR logp
  linarith only [h₁,h₂]

theorem cross_pair_log_bound (n p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp3 : 3≤p) (hpq : p<q) :
    Real.logb 2 p * (n.factorization p : ℝ) * crossMass n p q +
      Real.logb 2 q * (n.factorization q : ℝ) * crossMass n q p ≤
    (3/2 : ℝ) * ((n.factorization p:ℝ) * Real.logb 2 p) *
      ((n.factorization q:ℝ) * Real.logb 2 q) := by
  have hq3 : 3≤q := by omega
  have oddq := hq.odd_iff.mpr hq3
  obtain ⟨u,hu⟩ := oddq
  have hq5 : 5≤q := by omega
  have pR : (3:ℝ)≤p := by exact_mod_cast hp3
  have qR : (5:ℝ)≤q := by exact_mod_cast hq5
  have lp : (3:ℝ)/2 ≤ Real.logb 2 p := by
    have h : (2:ℝ)^3 ≤ (p:ℝ)^2 := by nlinarith
    have hh := Real.logb_le_logb_of_le (b:=2) (by norm_num) (by norm_num) h
    simp only [Real.logb_pow] at hh
    norm_num [Real.logb_self_eq_one] at hh
    linarith
  have lq : (9:ℝ)/4 ≤ Real.logb 2 q := by
    have h : (2:ℝ)^9 ≤ (q:ℝ)^4 :=
      (by norm_num : (2:ℝ)^9 ≤ (5:ℝ)^4).trans (pow_le_pow_left₀ (by norm_num) qR _)
    have hh := Real.logb_le_logb_of_le (b:=2) (by norm_num) (by norm_num) h
    simp only [Real.logb_pow] at hh
    norm_num [Real.logb_self_eq_one] at hh
    linarith
  let a := (n.factorization p : ℝ)
  let b := (n.factorization q : ℝ)
  let P := Real.logb 2 p
  let Q := Real.logb 2 q
  have ha : 0≤a := by dsimp [a]; positivity
  have hb : 0≤b := by dsimp [b]; positivity
  have h₁ := mul_le_mul_of_nonneg_left
    (cross_log_directed n p q 2 hp hp3 hq hpq.ne (by omega)) ha
  have h₂ := mul_le_mul_of_nonneg_left
    (cross_log_directed n q p 4 hq hq3 hp hpq.ne' (by omega)) hb
  have Ppos : 0 ≤ P := by dsimp [P]; linarith only [lp]
  have Qpos : 0 ≤ Q := by dsimp [Q]; linarith only [lq]
  have coeff : 5*Q/4 + 3*P/2 ≤ 3/2*P*Q := by
    change 3/2 ≤ P at lp
    change 9/4 ≤ Q at lq
    nlinarith only [mul_nonneg (sub_nonneg.mpr lp) Qpos, mul_nonneg Ppos (sub_nonneg.mpr lq)]
  have h₃ := mul_le_mul_of_nonneg_left coeff (mul_nonneg ha hb)
  change P*a*_ + Q*b*_ ≤ 3/2*(a*P)*(b*Q)
  change a * ((2:ℝ) * (P*_)) ≤ a * (b*(2*Q+P)) at h₁
  change b * ((4:ℝ) * (Q*_)) ≤ b * (a*(4*P+Q)) at h₂
  linarith only [h₁, h₂, h₃]

end Erdos1160Certificate.Upper

-- Source module PrimeMassLogs
namespace Erdos1160Certificate.Envelope
open Upper

theorem cubicMass_six_le (a : ℕ) : cubicMass a * 6 ≤ a^3 :=
  (Nat.div_mul_le_self _ 6).trans (Nat.sub_le _ _)

theorem same_prime_mass {p : ℕ} (hp : 3 ≤ p) (a : ℕ) :
    (cubicMass a : ℝ) * Real.logb 2 p ≤ cubicConstant * ((a:ℝ)*Real.logb 2 p)^3 := by
  have tpos : (0:ℝ) < Real.logb 2 3 := Real.logb_pos (by norm_num) (by norm_num)
  have lge : Real.logb 2 3 ≤ Real.logb 2 (p:ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hp)
  have lp : 0 ≤ Real.logb 2 (p:ℝ) := le_trans tpos.le lge
  have coef : (1/6:ℝ) ≤ cubicConstant * (Real.logb 2 (p:ℝ))^2 := by
    unfold cubicConstant
    rw [div_mul_eq_mul_div,one_mul]
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr lge) (add_nonneg lp tpos.le)]
  have mass : (cubicMass a : ℝ)*6 ≤ (a:ℝ)^3 := by exact_mod_cast cubicMass_six_le a
  have m := mul_le_mul_of_nonneg_right mass lp
  have b := mul_le_mul_of_nonneg_right coef (show 0 ≤ (a:ℝ)^3 * Real.logb 2 (p:ℝ) by positivity)
  nlinarith only [m,b]

theorem sum_prime_mass_eq_log (n : ℕ) :
    (∑ p ∈ n.primeFactors, (n.factorization p:ℝ) * Real.logb 2 p) = Real.logb 2 n := by
  unfold Real.logb
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization, Finset.sum_div]
  simp only [mul_div_assoc]

end Erdos1160Certificate.Envelope

-- Source module LogWeightDecomposition
namespace Erdos1160Certificate.Upper
open Finset

noncomputable def primeMass (n p : ℕ) : ℝ := (n.factorization p : ℝ) * Real.logb 2 p

noncomputable def diagonalCost (n p : ℕ) : ℝ :=
  (cubicMass (n.factorization p) : ℝ) * Real.logb 2 p

noncomputable def directedCost (n p q : ℕ) : ℝ :=
  primeMass n p * (crossMass n p q : ℝ)

theorem sum_erase_pairCosts {ι : Type*} [LinearOrder ι] (s : Finset ι) (f : ι → ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s.erase i, f i j) =
    ∑ i ∈ s, ∑ j ∈ s, if i < j then f i j + f j i else 0 := by
  have row (i : ι) (hi : i ∈ s) :
      (∑ j ∈ s.erase i, f i j) = ∑ j ∈ s, ((if i < j then f i j else 0) +
        (if j < i then f i j else 0)) := by
    rw [← sum_erase_add s _ hi, if_neg (lt_irrefl i),add_zero,add_zero]
    apply sum_congr rfl
    intro j hj
    rcases lt_or_gt_of_ne (ne_of_mem_erase hj) with lt|gt
    · simp [lt, lt.not_gt]
    · simp [gt, gt.not_gt]
  have swap : (∑ i ∈ s, ∑ j ∈ s, if j < i then f i j else 0) =
      ∑ i ∈ s, ∑ j ∈ s, if i < j then f j i else 0 := sum_comm
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, ((if i < j then f i j else 0) + (if j < i then f i j else 0)) :=
      sum_congr rfl row
    _ = (∑ i ∈ s, ∑ j ∈ s, if i < j then f i j else 0) +
        (∑ i ∈ s, ∑ j ∈ s, if j < i then f i j else 0) := by simp only [sum_add_distrib]
    _ = _ := by
      rw [swap, ← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      split <;> simp_all

theorem single_logWeight (n p : ℕ) :
    ((primeWeight n p : ℕ) : ℝ) * Real.logb 2 p =
      diagonalCost n p + ∑ q ∈ n.primeFactors.erase p, directedCost n p q := by
  simp only [primeWeight, crossTotal, Nat.cast_add, Nat.cast_mul, Nat.cast_sum,
    diagonalCost, directedCost, primeMass, add_mul]
  rw [← Finset.mul_sum]
  ring

theorem logWeight_decomposition (n : ℕ) :
    Real.logb 2 (factorWeights n : ℝ) =
      (∑ p ∈ n.primeFactors, diagonalCost n p) +
      ∑ p ∈ n.primeFactors, ∑ q ∈ n.primeFactors,
        if p < q then directedCost n p q + directedCost n q p else 0 := by
  unfold factorWeights
  push_cast
  rw [Real.logb_prod]
  · simp_rw [Real.logb_pow, single_logWeight]
    rw [sum_add_distrib,sum_erase_pairCosts]
  · intro p hp
    exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)

end Erdos1160Certificate.Upper

-- Source module AllLargeOrders
namespace Erdos1160Certificate.Upper
open Envelope Finset

theorem odd_weight_bound (n : ℕ) (ho : Odd n) (hlo : 12 ≤ Real.logb 2 n) :
    Real.logb 2 (factorWeights n) ≤ cubicConstant * (Real.logb 2 n)^3 := by
  let s := n.primeFactors
  let x := primeMass n
  have ge3 (p : ℕ) (h : p ∈ s) : 3≤p := by
    have hpr := Nat.prime_of_mem_primeFactors h
    have hdvd := Nat.dvd_of_mem_primeFactors h
    have h2 := hpr.two_le
    obtain ⟨k,hk⟩ := ho
    by_contra! neg
    have e : p=2 := by omega
    subst p
    omega
  have hx (p : ℕ) (h : p∈s) : 0 ≤ x p := by
    dsimp [x,primeMass]
    apply mul_nonneg (by positivity)
    exact Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1≤p by have := ge3 p h; omega))
  have sumx : ∑ i∈s,x i = Real.logb 2 n := sum_prime_mass_eq_log n
  have di : ∑ i∈s,diagonalCost n i ≤ cubicConstant*(∑ i∈s,(x i)^3) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi => same_prime_mass (ge3 i hi) _)
  have pa : (∑ i∈s,∑ j∈s,if i<j then directedCost n i j+directedCost n j i else 0) ≤
      (3/2:ℝ)*cross s x := by
    unfold cross
    simp only [mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    by_cases hij : i<j
    · simp only [if_pos hij]
      simpa only [directedCost,x,primeMass,mul_left_comm,mul_comm,mul_assoc] using
        cross_pair_log_bound n i j (Nat.prime_of_mem_primeFactors hi) (Nat.prime_of_mem_primeFactors hj) (ge3 i hi) hij
    · simp [hij]
  rw [logWeight_decomposition]
  exact (add_le_add di pa).trans (sumx ▸ solvable_cubic_envelope s x hx (sumx ▸ hlo))

theorem complete_large_interval {n m : ℕ} (hm : 62≤ m) (ht : m<300) (ho : Odd n)
    (lo : 2^(m-1)<n) (hi : n<2^m) :
    (solvableClasses n).ncard ≤ (OfficialCount.classesOfOrder (2^m)).ncard :=
  from_weight_envelope hm ht lo hi (odd_weight_bound n ho (dyadic_log_bounds (by omega) lo hi).1)

end Erdos1160Certificate.Upper

-- Source module MixedPairCosts
namespace Erdos1160Certificate.Upper

private theorem pair_from_bounds (n p q k l : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp3 : 3≤p) (hpq : p<q) (hk : k≤p-1) (hl : l≤q-1)
    (a b c : ℝ) (hc : a+b≤c) (hc1 : 1+1/(l:ℝ) ≤ a*Real.logb 2 p)
    (hc2 : 1+1/(k:ℝ) ≤ b*Real.logb 2 q) (hkpos : 0<k) (hlpos : 0<l) :
    directedCost n p q + directedCost n q p ≤ c*primeMass n p*primeMass n q := by
  let u := (n.factorization p : ℝ)
  let v := (n.factorization q : ℝ)
  let P := Real.logb 2 p
  let Q := Real.logb 2 q
  have un : 0 ≤ u := by dsimp [u]; positivity
  have vn : 0 ≤ v := by dsimp [v]; positivity
  have pn : 0 ≤ P := (Real.logb_pos (by norm_num) (by exact_mod_cast hp.one_lt)).le
  have qn : 0 ≤ Q := (Real.logb_pos (by norm_num) (by exact_mod_cast hq.one_lt)).le
  have h₁ := cross_log_directed n p q k hp hp3 hq hpq.ne hk
  have h₂ := cross_log_directed n q p l hq (by omega) hp hpq.ne' hl
  change k*(P*(crossMass n p q : ℝ)) ≤ v*(k*Q+P) at h₁
  change l*(Q*(crossMass n q p : ℝ)) ≤ u*(l*P+Q) at h₂
  have left : P*(crossMass n p q : ℝ) ≤ v*(Q+P/k) := by
    apply (le_of_mul_le_mul_left _ (by exact_mod_cast hkpos : (0:ℝ)<k))
    calc
      _ ≤ v*(k*Q+P) := h₁
      _ = _ := by field_simp
  have right : Q*(crossMass n q p : ℝ) ≤ u*(P+Q/l) := by
    apply (le_of_mul_le_mul_left _ (by exact_mod_cast hlpos : (0:ℝ)<l))
    calc
      _ ≤ u*(l*P+Q) := h₂
      _ = _ := by field_simp
  have co1 := mul_le_mul_of_nonneg_right hc1 qn
  have co2 := mul_le_mul_of_nonneg_right hc2 pn
  change (1+_)*Q ≤ a*P*Q at co1
  change (1+_)*P ≤ b*Q*P at co2
  have h123 : Q+P/k + (P+Q/l) ≤ c*P*Q := by
    have h3 := mul_le_mul_of_nonneg_right hc (mul_nonneg pn qn)
    simp only [div_eq_mul_inv] at co1 co2 ⊢
    linarith only [co1,co2,h3]
  change (u*P)*_+(v*Q)*_ ≤ c*(u*P)*(v*Q)
  linarith only [mul_le_mul_of_nonneg_left left un, mul_le_mul_of_nonneg_left right vn,
    mul_le_mul_of_nonneg_left h123 (mul_nonneg un vn)]

private theorem log_lower (n k j : ℕ) (h : 2^k ≤ n^j) :
    (k:ℝ) ≤ (j:ℝ)*Real.logb 2 n := by
  have hh := Real.logb_le_logb_of_le (b:=2) (by norm_num) (by positivity : 0<(2:ℝ)^k)
    (show (2:ℝ)^k ≤ (n:ℝ)^j by exact_mod_cast h)
  simpa only [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2), mul_one] using hh

theorem mixed_three_pair (n q : ℕ) (hq : q.Prime) (h5 : 5≤q) :
    directedCost n 3 q + directedCost n q 3 ≤ (36/25:ℝ)*primeMass n 3*primeMass n q := by
  have h3 := log_lower 3 19 12 (by decide)
  have hq' := log_lower q 37 16 ((by decide : 2^37 ≤ 5^16).trans (Nat.pow_le_pow_left h5 _))
  apply pair_from_bounds n 3 q 2 4 (by decide) hq (by decide) (by omega) (by decide)
      (by omega) (15/19) (24/37) _ (by norm_num) _ _ (by decide) (by decide)
  · norm_num at h3 ⊢; linarith
  · norm_num at hq' ⊢; linarith

theorem mixed_tail_pair (n p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h5 : 5≤p) (hlt : p<q) :
    directedCost n p q + directedCost n q p ≤ primeMass n p*primeMass n q := by
  have h7 : 7≤q := by
    have hodd := hq.odd_iff.mpr (by omega)
    obtain ⟨t,ht⟩ := hodd; omega
  have hp' := log_lower p 9 4 ((by decide : 2^9 ≤ 5^4).trans (Nat.pow_le_pow_left h5 _))
  have hq' := log_lower q 8 3 ((by decide : 2^8 ≤ 7^3).trans (Nat.pow_le_pow_left h7 _))
  rw [← one_mul (primeMass n p)]
  apply pair_from_bounds n p q 4 6 hp hq (by omega) hlt (by omega) (by omega)
    (14/27) (15/32) _ (by norm_num) _ _ (by decide) (by decide)
  · norm_num at hp' ⊢; linarith
  · norm_num at hq' ⊢; linarith

theorem three_seven_pair (n q : ℕ) (hq : q.Prime) (h7 : 7≤q) :
    directedCost n 3 q + directedCost n q 3 ≤ (13/10:ℝ)*primeMass n 3*primeMass n q := by
  have h3 := log_lower 3 19 12 (by decide)
  have hq' := log_lower q 14 5 ((by decide : 2^14 ≤ 7^5).trans (Nat.pow_le_pow_left h7 _))
  apply pair_from_bounds n 3 q 2 6 (by decide) hq (by decide) (by omega) (by decide)
      (by omega) (14/19) (15/28) _ (by norm_num) _ _ (by decide) (by decide)
  · norm_num at h3 ⊢; linarith
  · norm_num at hq' ⊢; linarith

theorem seven_tail_pair (n p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h7 : 7≤p) (hlt : p<q) :
    directedCost n p q + directedCost n q p ≤ (3/4:ℝ)*primeMass n p*primeMass n q := by
  have h11 : 11≤q := by
    by_contra! neg
    have hq8 : q=8 ∨ q=9 ∨ q=10 := by omega
    rcases hq8 with rfl|rfl|rfl <;> exact (by decide : ¬Nat.Prime _) hq
  have hp' := log_lower p 14 5 ((by decide : 2^14 ≤ 7^5).trans (Nat.pow_le_pow_left h7 _))
  have hq' := log_lower q 24 7 ((by decide : 2^24 ≤ 11^7).trans (Nat.pow_le_pow_left h11 _))
  apply pair_from_bounds n p q 6 10 hp hq (by omega) hlt (by omega) (by omega)
    (11/28) (49/144) _ (by norm_num) _ _ (by decide) (by decide)
  · norm_num at hp' ⊢; linarith
  · norm_num at hq' ⊢; linarith

end Erdos1160Certificate.Upper

-- Source module MixedProfiles
namespace Erdos1160Certificate.MixedProfiles

def exponent (m : ℕ) : ℕ :=
  let d := 2*m/3
  let r := m-d
  r*(d*(d+1)/2) - (d^2+r^2)

/-- Integer upper numerator, on substituting L3 in [19/12,8/5],
L5≥37/16 and t=12m−19a. The denominator is 443556000. -/
def numerator (m a : ℕ) : ℕ :=
  let t := 12*m-19*a
  443556000*(2*m) + 118281600*(a^3-a) + 8000*t^3 + 1540125*t^2 + 85162752*a*t

def tested (m a : ℕ) : Bool := decide (76*a+111 ≤ 48*m → numerator m a ≤ 443556000*exponent m)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem all_profiles : (List.range 38).all (fun k =>
    let m := 24+k
    (List.range (m+1)).all (tested m)) = true := by decide +kernel

theorem profile_pass {m a : ℕ} (lo : 24≤ m) (hi : m≤61) (cap : 76*a+111≤48*m) :
    numerator m a ≤ 443556000*exponent m := by
  have h := List.all_eq_true.mp all_profiles (m-24) (List.mem_range.mpr (by omega))
  simp only [show 24+(m-24)=m by omega] at h
  have z := List.all_eq_true.mp h a (List.mem_range.mpr (by omega))
  exact (of_decide_eq_true z) cap

theorem l3lo : (19:ℝ)/12 ≤ Real.logb 2 3 := by
  have h := Real.logb_le_logb_of_le (b:=2) (by norm_num) (x:=(2:ℝ)^19) (by norm_num)
    (y:=(3:ℝ)^12) (by norm_num)
  rw [Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one (by norm_num)] at h
  norm_num at h
  linarith

theorem l3hi : Real.logb 2 3 ≤ (8:ℝ)/5 := by
  have h := Real.logb_le_logb_of_le (b:=2) (by norm_num) (x:=(3:ℝ)^5) (by norm_num)
    (y:=(2:ℝ)^8) (by norm_num)
  rw [Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one (by norm_num)] at h
  norm_num at h
  linarith

theorem l5lo : (37:ℝ)/16 ≤ Real.logb 2 5 := by
  have h := Real.logb_le_logb_of_le (b:=2) (by norm_num) (x:=(2:ℝ)^37) (by norm_num)
    (y:=(5:ℝ)^16) (by norm_num)
  rw [Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one (by norm_num)] at h
  norm_num at h
  linarith

/-- The analytic profile supplied by the 3-adic and 3-free parts. -/
noncomputable def estimate (m a : ℕ) : ℝ :=
  let x := (a:ℝ)*Real.logb 2 3
  let y := (m:ℝ)-x
  2*m + ((a:ℝ)^3-a)*Real.logb 2 3/6 + y^3/(6*(Real.logb 2 5)^2) +
    y^2/2 + (36/25)*x*y

theorem estimate_le_numerator {m a : ℕ} (hy : (a:ℝ)*Real.logb 2 3≤ m) :
    estimate m a ≤ (numerator m a : ℝ)/443556000 := by
  let x := (a:ℝ)*Real.logb 2 3
  let y := (m:ℝ)-x
  let t := 12*m-19*a
  have hxL := mul_le_mul_of_nonneg_left l3lo (Nat.cast_nonneg (α:=ℝ) a)
  have hxH := mul_le_mul_of_nonneg_left l3hi (Nat.cast_nonneg (α:=ℝ) a)
  have lx : 0≤x := by dsimp [x]; have := l3lo; positivity
  have ly : 0≤y := sub_nonneg.mpr hy
  have hsub : 19*a ≤ 12*m := by
    have hh : (19:ℝ)*a ≤ 12*m := by linarith
    exact_mod_cast hh
  have ht : (t:ℝ) = 12*m-19*a := by dsimp [t]; rw [Nat.cast_sub hsub]; push_cast; rfl
  have yt : y ≤ (t:ℝ)/12 := by dsimp [y,x]; rw [ht]; linarith
  have aa : a≤a^3 := by
    cases a with
    | zero => decide
    | succ a => nlinarith [Nat.zero_le (a^2),Nat.zero_le (a^3)]
  have am : 0≤(a:ℝ)^3-a := by exact sub_nonneg.mpr (by exact_mod_cast aa)
  have c1 := mul_le_mul_of_nonneg_left l3hi am
  have c2 : y^3 / (6*(Real.logb 2 5)^2) ≤ ((t:ℝ)/12)^3 / (6*((37:ℝ)/16)^2) := by
    apply div_le_div₀ (by positivity) (by gcongr) (by norm_num)
    gcongr
    exact l5lo
  have c3 : y^2 ≤ ((t:ℝ)/12)^2 := by gcongr
  have c4 : x*y ≤ ((a:ℝ)*(8/5))*((t:ℝ)/12) :=
    mul_le_mul hxH yt ly (by positivity)
  have num : (numerator m a : ℝ) = 443556000*(2*m) + 118281600*((a:ℝ)^3-a) +
      8000*(t:ℝ)^3 + 1540125*(t:ℝ)^2 + 85162752*a*t := by
    dsimp only [numerator,t]; push_cast [Nat.cast_sub aa]; ring
  rw [num]
  change 2*m + ((a:ℝ)^3-a)*Real.logb 2 3/6 + y^3/(6*(Real.logb 2 5)^2) +
    y^2/2 + (36/25)*x*y ≤ _
  ring_nf at c1 c2 c3 c4 ⊢
  linarith only [c1,c2,c3,c4]

theorem estimate_within_budget {m a : ℕ} (lo : 24≤ m) (hi : m≤61)
    (cap : 76*a+111≤48*m) (hy : (a:ℝ)*Real.logb 2 3≤ m) :
    estimate m a ≤ (exponent m : ℝ) := by
  apply (estimate_le_numerator hy).trans
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<443556000)).mpr
  have h := profile_pass lo hi cap
  rw [mul_comm] at h
  exact_mod_cast h

/-- An odd order with a nontrivial 3-free part has at least five in that
part; no assumption that 3 actually divides the order is needed. -/
theorem mixed_cofactor {n : ℕ} (pos : 0<n) (odd : Odd n)
    (mix : n ≠ 3^(n.factorization 3)) : 3^(n.factorization 3)*5 ≤ n := by
  let a := n.factorization 3
  let t := n/3^a
  have e : 3^a*t=n := Nat.mul_div_cancel' (Nat.ordProj_dvd n 3)
  have ot : Odd t := odd.of_dvd_nat (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 3))
  have n1 : t≠1 := fun h => mix (by simpa only [h,mul_one] using e.symm)
  have n3 : t≠3 := by
    intro h
    have dv : 3^(a+1) ∣ n := by rw [← e,h,pow_succ]
    have impossible := (Nat.prime_three.pow_dvd_iff_le_factorization pos.ne').mp dv
    change a+1≤a at impossible
    omega
  have h5 : 5≤t := by obtain ⟨k,hk⟩ := ot; omega
  exact (Nat.mul_le_mul_left (3^a) h5).trans_eq e

theorem cap_from_order {m a : ℕ} {n : ℕ} (hm : n≤2^m) (hc : 3^a*5≤n) :
    76*a+111≤48*m ∧ (a:ℝ)*Real.logb 2 3≤ m := by
  have hn : (3:ℝ)^a*5 ≤ (2:ℝ)^m := by exact_mod_cast hc.trans hm
  have hs := Real.logb_le_logb_of_le (b:=2) (by norm_num) (by positivity) hn
  rw [Real.logb_mul (by positivity) (by norm_num),Real.logb_pow,Real.logb_pow,
      Real.logb_self_eq_one (by norm_num),mul_one] at hs
  have hh := mul_le_mul_of_nonneg_left l3lo (Nat.cast_nonneg (α:=ℝ) a)
  have five := l5lo
  constructor
  · have h : 76*(a:ℝ)+111≤48*m := by linarith
    exact_mod_cast h
  · linarith

theorem estimate_for_order {n m : ℕ} (hm : n≤2^m) (pos : 0<n) (odd : Odd n)
    (mix : n ≠ 3^(n.factorization 3)) (lo : 24≤ m) (hi : m≤61) :
    estimate m (n.factorization 3) ≤ (exponent m : ℝ) := by
  obtain ⟨cap,hy⟩ := cap_from_order hm (mixed_cofactor pos odd mix)
  exact estimate_within_budget lo hi cap hy

/-- Can also apply at smaller exponents when the single profile checks. -/
theorem estimate_for_tested_order {n m : ℕ} (hm : n≤2^m) (pos : 0<n) (odd : Odd n)
    (mix : n ≠ 3^(n.factorization 3)) (pass : tested m (n.factorization 3) = true) :
    estimate m (n.factorization 3) ≤ (exponent m : ℝ) := by
  obtain ⟨cap,hy⟩ := cap_from_order hm (mixed_cofactor pos odd mix)
  apply (estimate_le_numerator hy).trans
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<443556000)).mpr
  have h := (of_decide_eq_true pass) cap
  rw [mul_comm] at h
  exact_mod_cast h

end Erdos1160Certificate.MixedProfiles

-- Source module MixedWeightEnvelope
namespace Erdos1160Certificate.Upper
open Finset Envelope
noncomputable def tailConstant : ℝ := 1/(6*(Real.logb 2 5)^2)

private theorem diag_tail_le (n p : ℕ) (h5 : 5≤p) :
    diagonalCost n p ≤ tailConstant*(primeMass n p)^3 := by
  let a := n.factorization p
  have tpos : 0 < Real.logb 2 5 := Real.logb_pos (by norm_num) (by norm_num)
  have lge : Real.logb 2 5 ≤ Real.logb 2 (p:ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast h5)
  have lp := tpos.le.trans lge
  have coef : (1/6:ℝ) ≤ tailConstant * (Real.logb 2 (p:ℝ))^2 := by
    unfold tailConstant
    rw [div_mul_eq_mul_div,one_mul]
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr lge) (add_nonneg lp tpos.le)]
  have mass : (cubicMass a : ℝ)*6 ≤ (a:ℝ)^3 := by exact_mod_cast cubicMass_six_le a
  have m := mul_le_mul_of_nonneg_right mass lp
  have b := mul_le_mul_of_nonneg_right coef (show 0 ≤ (a:ℝ)^3 * Real.logb 2 (p:ℝ) by positivity)
  change (cubicMass a:ℝ)*_ ≤ tailConstant*((a:ℝ)*_)^3
  nlinarith only [m,b]

theorem diag_three_le (n : ℕ) :
    diagonalCost n 3 ≤ (((n.factorization 3:ℝ)^3 - n.factorization 3)*Real.logb 2 3)/6 := by
  let a := n.factorization 3
  have h : cubicMass a * 6 ≤ a^3-a := Nat.div_mul_le_self _ _
  have hc : a ≤ a^3 := by
    cases a with
    | zero => simp
    | succ b => simp; nlinarith only [Nat.zero_le b, Nat.zero_le (b^2)]
  have cast := (show (cubicMass a:ℝ)*6 ≤ ((a^3-a:ℕ):ℝ) by exact_mod_cast h)
  rw [Nat.cast_sub hc, Nat.cast_pow] at cast
  have hr := cast
  have cost := mul_le_mul_of_nonneg_right hr (Real.logb_nonneg (by norm_num : (1:ℝ)<2) (by norm_num : (1:ℝ)≤3))
  change (cubicMass a:ℝ)*Real.logb 2 3 ≤ ((a:ℝ)^3-a)*_/6
  linarith only [cost]

private noncomputable def pairs (s : Finset ℕ) (F : ℕ → ℕ → ℝ) :=
  ∑ i ∈ s, ∑ j ∈ s, if i<j then F i j else 0

private theorem pairs_insert_three (s : Finset ℕ) (F : ℕ → ℕ → ℝ)
    (h : ∀ p∈s, 3 < p) :
    pairs (insert 3 s) F = (∑ j ∈ s, F 3 j) + pairs s F := by
  have hn : 3 ∉ s := fun e => (h _ e).false
  unfold pairs
  rw [sum_insert hn, sum_insert hn, if_neg (lt_irrefl _),zero_add]
  congr 1
  · exact sum_congr rfl (fun i hi => if_pos (h _ hi))
  · apply sum_congr rfl
    intro i hi
    rw [sum_insert hn, if_neg (h _ hi).not_gt, zero_add]

theorem mixed_weight_bound (n : ℕ) (ho : Odd n) :
    let s := n.primeFactors.erase 3
    let x := primeMass n 3
    let y := ∑ i ∈ s,primeMass n i
    Real.logb 2 (factorWeights n) ≤ diagonalCost n 3 + tailConstant*y^3 +
      y^2/2+(36/25)*x*y := by
  let s := n.primeFactors.erase 3
  let x := primeMass n
  let y := ∑ i ∈ s,x i
  let F := fun i j => directedCost n i j + directedCost n j i
  have h5 (i) (hi : i ∈ s) : 5 ≤ i := by
    obtain ⟨ne,mem⟩ := mem_erase.mp hi
    have hp := Nat.prime_of_mem_primeFactors mem
    have hd := Nat.dvd_of_mem_primeFactors mem
    have h2 := hp.two_le
    obtain ⟨t,ht⟩ := ho
    by_contra! lt
    have he : i=2 ∨ i=4 := by omega
    rcases he with rfl|rfl <;> omega
  have xpos (i : ℕ) (hi : 1 ≤ i) : 0 ≤ x i := mul_nonneg (by positivity) <|
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hi)
  have hx (i) (hi : i∈s) := xpos i (by have :=h5 i hi; omega)
  have hy : 0≤y := sum_nonneg hx
  have x3 := xpos 3 (by decide)
  have eq : Real.logb 2 (factorWeights n) = diagonalCost n 3 +
      (∑ i ∈ s, diagonalCost n i) + (∑ i ∈ s, F 3 i) + pairs s F := by
    rw [logWeight_decomposition]
    change (∑ i ∈ n.primeFactors, diagonalCost n i) + pairs n.primeFactors F = _
    by_cases h : 3∈n.primeFactors
    · have H : n.primeFactors = insert 3 s := (insert_erase h).symm
      rw [H, sum_insert (notMem_erase _ _), pairs_insert_three s F (fun i hi => by have :=h5 i hi; omega)]
      ring
    · have H : s=n.primeFactors := erase_eq_of_notMem h
      have a0 : n.factorization 3=0 := Finsupp.notMem_support_iff.mp h
      simp [H,F,diagonalCost,cubicMass,directedCost,primeMass,crossMass,a0]
  have hconst : 0 ≤ tailConstant := by unfold tailConstant; positivity
  have dia : (∑ i ∈ s, diagonalCost n i) ≤ tailConstant * y^3 := by
    have each (i) (hi : i ∈ s) : (x i)^3 ≤ x i * y^2 := by
      have hiy : x i ≤ y := single_le_sum hx hi
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hx i hi) hiy 2) (hx i hi)
    calc
      _ ≤ ∑ i∈s, tailConstant * (x i * y^2) := sum_le_sum fun i hi =>
        (diag_tail_le n i (h5 i hi)).trans (mul_le_mul_of_nonneg_left (each i hi) hconst)
      _ = _ := by rw [←mul_sum,←sum_mul]; dsimp [y]; ring
  have mid : (∑ i∈s, F 3 i) ≤ (36/25)*x 3*y := by
    rw [show (36/25)*x 3*y = (36/25*x 3)*(∑ i∈s,x i) by rfl, mul_sum]
    apply sum_le_sum
    intro i hi
    exact mixed_three_pair n i (Nat.prime_of_mem_primeFactors (mem_erase.mp hi).2) (h5 i hi)
  have tail : pairs s F ≤ y^2/2 := by
    have bound : pairs s F ≤ cross s x := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      split_ifs with hij
      · exact mixed_tail_pair n i j (Nat.prime_of_mem_primeFactors (mem_erase.mp hi).2)
          (Nat.prime_of_mem_primeFactors (mem_erase.mp hj).2) (h5 i hi) hij
      · rfl
    have he := square_decomp s x
    have pos := sum_nonneg (s:=s) (fun i _ => sq_nonneg (x i))
    change y^2 = _ at he
    linarith only [bound,he,pos]
  change Real.logb 2 (factorWeights n) ≤ diagonalCost n 3 + tailConstant*y^3+y^2/2+36/25*x 3*y
  linarith only [eq,dia,mid,tail]

theorem mixed_raw_bound (n : ℕ) (ho : Odd n) :
    let s := n.primeFactors.erase 3
    let x := primeMass n 3
    let y := ∑ i ∈ s,primeMass n i
    Real.logb 2 (factorWeights n) ≤ diagonalCost n 3 + (tailConstant*(∑ i ∈ s, (primeMass n i)^3) + cross s (primeMass n)) + (36/25)*x*y := by
  let s := n.primeFactors.erase 3
  let x := primeMass n
  let y := ∑ i ∈ s,x i
  let F := fun i j => directedCost n i j + directedCost n j i
  have h5 (i) (hi : i ∈ s) : 5 ≤ i := by
    obtain ⟨ne,mem⟩ := mem_erase.mp hi
    have hp := Nat.prime_of_mem_primeFactors mem
    have hd := Nat.dvd_of_mem_primeFactors mem
    have h2 := hp.two_le
    obtain ⟨t,ht⟩ := ho
    by_contra! lt
    have he : i=2 ∨ i=4 := by omega
    rcases he with rfl|rfl <;> omega
  have xpos (i : ℕ) (hi : 1 ≤ i) : 0 ≤ x i := mul_nonneg (by positivity) <|
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hi)
  have hx (i) (hi : i∈s) := xpos i (by have :=h5 i hi; omega)
  have hy : 0≤y := sum_nonneg hx
  have x3 := xpos 3 (by decide)
  have eq : Real.logb 2 (factorWeights n) = diagonalCost n 3 +
      (∑ i ∈ s, diagonalCost n i) + (∑ i ∈ s, F 3 i) + pairs s F := by
    rw [logWeight_decomposition]
    change (∑ i ∈ n.primeFactors, diagonalCost n i) + pairs n.primeFactors F = _
    by_cases h : 3∈n.primeFactors
    · have H : n.primeFactors = insert 3 s := (insert_erase h).symm
      rw [H, sum_insert (notMem_erase _ _), pairs_insert_three s F (fun i hi => by have :=h5 i hi; omega)]
      ring
    · have H : s=n.primeFactors := erase_eq_of_notMem h
      have a0 : n.factorization 3=0 := Finsupp.notMem_support_iff.mp h
      simp [H,F,diagonalCost,cubicMass,directedCost,primeMass,crossMass,a0]
  have dia : (∑ i ∈ s, diagonalCost n i) ≤ tailConstant * ∑ i ∈ s, (x i)^3 := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => diag_tail_le n i (h5 i hi)
  have mid : (∑ i∈s, F 3 i) ≤ (36/25)*x 3*y := by
    rw [show (36/25)*x 3*y = (36/25*x 3)*(∑ i∈s,x i) by rfl, mul_sum]
    apply sum_le_sum
    intro i hi
    exact mixed_three_pair n i (Nat.prime_of_mem_primeFactors (mem_erase.mp hi).2) (h5 i hi)
  have tail : pairs s F ≤ cross s x := by
    apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro j hj
    split_ifs with hij
    · exact mixed_tail_pair n i j (Nat.prime_of_mem_primeFactors (mem_erase.mp hi).2)
        (Nat.prime_of_mem_primeFactors (mem_erase.mp hj).2) (h5 i hi) hij
    · rfl
  change Real.logb 2 (factorWeights n) ≤ diagonalCost n 3 +
    (tailConstant*(∑ i∈s,(x i)^3) + cross s x) + (36/25)*x 3*y
  linarith only [eq,dia,tail,mid]

theorem mixed_log_estimate {n m : ℕ} (ho : Odd n) (hn : 0<n) (hhi : n≤2^m) :
    Real.logb 2 (factorOrderings n * factorWeights n : ℕ) ≤
      MixedProfiles.estimate m (n.factorization 3) := by
  let s := n.primeFactors.erase 3
  let x := primeMass n 3
  let y := ∑ i ∈ s, primeMass n i
  let Y := (m:ℝ)-x
  have splitMass : x+y=Real.logb 2 n := by
    rw [←sum_prime_mass_eq_log n]
    change primeMass n 3 + ∑ i∈s, primeMass n i = ∑ i∈n.primeFactors,primeMass n i
    by_cases h3 : 3∈n.primeFactors
    · exact Finset.add_sum_erase _ _ h3
    · have az : n.factorization 3=0 := Finsupp.notMem_support_iff.mp h3
      simp [primeMass,s, erase_eq_of_notMem h3,az]
  have logBound := Real.logb_le_logb_of_le (b:=2) (by norm_num) (by exact_mod_cast hn : (0:ℝ)<n)
    (by exact_mod_cast hhi : (n:ℝ)≤(2:ℝ)^m)
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at logBound
  have y0 : 0≤y := by
    apply sum_nonneg
    intro i hi
    have h1 : 1 ≤ i := (Nat.prime_of_mem_primeFactors (mem_erase.mp hi).2).one_lt.le
    exact mul_nonneg (by positivity) (Real.logb_nonneg (by norm_num) (by exact_mod_cast h1))
  have x0 : 0≤x := mul_nonneg (by positivity)
    (Real.logb_nonneg (by norm_num) (by norm_num : (1:ℝ)≤3))
  have hY : y≤Y := by dsimp [Y]; linarith only [splitMass,logBound]
  have hc : 0≤tailConstant := by unfold tailConstant; positivity
  have cub := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ y0 hY 3) hc
  have sqt := pow_le_pow_left₀ y0 hY 2
  have mix := mul_le_mul_of_nonneg_left hY (mul_nonneg (by norm_num : (0:ℝ)≤36/25) x0)
  have wh := mixed_weight_bound n ho
  change _ ≤ diagonalCost n 3 + tailConstant*y^3+y^2/2+36/25*x*y at wh
  have diag := diag_three_le n
  have ord := log_order_cost hn
  rw [Nat.cast_mul, Real.logb_mul (by exact_mod_cast (Nat.multinomial_pos _ _).ne' : (factorOrderings n:ℝ)≠0)
    (by exact_mod_cast (weights_pos n).ne')]
  change _ ≤ 2*(m:ℝ)+(((n.factorization 3:ℝ)^3-n.factorization 3)*Real.logb 2 3)/6+
    Y^3/(6*(Real.logb 2 5)^2)+Y^2/2+36/25*x*Y
  have convertC : tailConstant*Y^3 = Y^3/(6*(Real.logb 2 5)^2) := by
    unfold tailConstant; ring
  linarith only [wh,diag,ord,logBound,cub,sqt,mix,convertC]

end Erdos1160Certificate.Upper

-- Source module MiddleAssembly
namespace Erdos1160Certificate.Upper
open OfficialCount

theorem profile_exponent_le (m : ℕ) : MixedProfiles.exponent m ≤ squareExponent m := by
  let d := 2*m/3
  let r := m-d
  have hd : d ∈ Finset.range (m+1) := Finset.mem_range.mpr (by dsimp [d]; omega)
  have h := Finset.le_sup (f:=fun k => (m-k)*(k*(k+1)/2-(m-k))-k^2) hd
  change r*(d*(d+1)/2) - (d^2+r^2) ≤ _
  have eq : r*(d*(d+1)/2-r)-d^2 = r*(d*(d+1)/2) - (d^2+r^2) := by
    rw [Nat.mul_sub,Nat.sub_sub, Nat.pow_two r,Nat.add_comm (r*r) (d^2)]
  exact eq ▸ h

theorem envelope_to_classes {m n : ℕ} (hn : 0<n)
    (hl : Real.logb 2 (factorOrderings n * factorWeights n : ℕ) ≤ MixedProfiles.exponent m) :
    (solvableClasses n).ncard ≤ (classesOfOrder (2^m)).ncard := by
  let x := factorOrderings n * factorWeights n
  have hx : 0<x := Nat.mul_pos (Nat.multinomial_pos _ _) (weights_pos n)
  have hreal : Real.logb 2 (x:ℝ) ≤ Real.logb 2 ((2:ℝ)^(squareExponent m)) := by
    rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one]
    exact hl.trans (by exact_mod_cast profile_exponent_le m)
  have hle := (Real.logb_le_logb (by norm_num : (1:ℝ)<2) (by exact_mod_cast hx) (by positivity)).mp hreal
  exact (explicit_product_bound n hn.ne').trans ((show x ≤ 2^(squareExponent m) by exact_mod_cast hle).trans (square_sup_lower m))

theorem mixed_test_to_classes {n m : ℕ} (hn : 0<n) (ho : Odd n) (hi : n≤2^m)
    (hMix : n≠3^(n.factorization 3)) (test : MixedProfiles.tested m (n.factorization 3) = true) :
    (solvableClasses n).ncard ≤ (classesOfOrder (2^m)).ncard :=
  envelope_to_classes hn ((mixed_log_estimate ho hn hi).trans (MixedProfiles.estimate_for_tested_order hi hn ho hMix test))

theorem middle_from_24 {m n : ℕ} (hm : 24≤ m) (ht : m≤61) (ho : Odd n) (hnp : ¬ n.Prime)
    (lo : 2^(m-1)<n) (hi : n<2^m) :
    (solvableClasses n).ncard ≤ (classesOfOrder (2^m)).ncard := by
  have hn := Nat.zero_lt_of_lt lo
  by_cases e : n=3^(n.factorization 3)
  · let a := n.factorization 3
    have ha : 2≤a := by
      by_contra! he
      have he' : a=0 ∨ a=1 := by omega
      obtain he'|he' := he' <;> change n=3^a at e <;> rw [he'] at e <;> norm_num at e
      · have : 0<2^(m-1) := pow_pos (by decide) _
        omega
      · exact hnp (e ▸ (by decide : Nat.Prime 3))
    have he := pure_power_middle (p:=3) (a:=a) (by omega : 11≤ m) ht (by decide) ha
      (show 2^(m-1)<3^a from e ▸ lo) (show 3^a<2^m from e ▸ hi)
    exact (solvable_le_all n).trans ((congrArg (fun t => (classesOfOrder t).ncard) e).le.trans he)
  · exact envelope_to_classes hn ((mixed_log_estimate ho hn hi.le).trans (MixedProfiles.estimate_for_order hi.le hn ho e hm ht))

end Erdos1160Certificate.Upper

-- Source module WindowBlock
namespace Erdos1160Certificate.Upper

def blockTest (m bound block : ℕ) : Bool :=
  (List.range 128).all fun j => FastFactor.fastTest bound (2^(m-1)+2*(128*block+j)+1)

theorem checked_blocks {m B : ℕ} (hm : 11≤ m) (ht : m≤16) (hB : B≤binaryLower m)
    (pass : ∀ block < 2^(m-9), blockTest m B block=true) {n : ℕ}
    (ho : Odd n) (hnp : ¬n.Prime) (lo : 2^(m-1)<n) (hi : n<2^m) :
    (solvableClasses n).ncard ≤ (OfficialCount.classesOfOrder (2^m)).ncard := by
  by_cases pure : n=3^(n.factorization 3)
  · let a := n.factorization 3
    have ha : 2≤a := by
      by_contra! neg
      have h : a=0 ∨ a=1 := by omega
      change n=3^a at pure
      obtain h|h := h <;> rw [h] at pure <;> norm_num at pure
      · have : 0<2^(m-1) := pow_pos (by decide) _
        omega
      · exact hnp (pure ▸ (by decide : Nat.Prime 3))
    have he := pure_power_middle (p:=3) (a:=a) hm (by omega : m≤61) (by decide) ha
      (show 2^(m-1)<3^a from pure ▸ lo) (show 3^a<2^m from pure ▸ hi)
    exact (solvable_le_all n).trans ((congrArg (fun t => (OfficialCount.classesOfOrder t).ncard) pure).le.trans he)
  · let A := 2^(m-2)
    have h1 : 2^(m-1)=2*A := by change _=2*2^(m-2); rw [←pow_succ']; congr 1; omega
    have h2 : 2^m=4*A := by change _=4*2^(m-2); rw [show (4:ℕ)=2^2 by decide,←pow_add]; congr 1; omega
    obtain ⟨s,hs⟩ := ho
    let i := s-A
    have hv : i<A ∧ 2^(m-1)+2*i+1 = n := by dsimp only [i]; omega
    have hb : i/128 < 2^(m-9) := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0<128)).mpr
      convert hv.1 using 1
      symm; change 2^(m-2)=2^(m-9)*128
      rw [show (128:ℕ)=2^7 by decide,←pow_add]
      congr 1; omega
    have h0 := List.all_eq_true.mp (pass _ hb) (i%128) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    have he : 128*(i/128)+i%128=i := by omega
    change FastFactor.fastTest B (2^(m-1)+2*(128*(i/128)+i%128)+1)=true at h0
    rw [he,hv.2] at h0
    have hn := Nat.zero_lt_of_lt lo
    have lim : n≤65536 := hi.le.trans (Nat.pow_le_pow_right (by decide : 0<2) ht)
    exact ((explicit_product_bound n hn.ne').trans (((FastFactor.fastTest_spec hn.ne' lim h0).resolve_left pure).trans hB)).trans (complete_lower m (by omega))

end Erdos1160Certificate.Upper

-- Source module MiddleWindow11
namespace Erdos1160Certificate.Upper
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b11_0 : blockTest 11 140737488355328 0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b11_1 : blockTest 11 140737488355328 1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b11_2 : blockTest 11 140737488355328 2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b11_3 : blockTest 11 140737488355328 3 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
theorem completeWindow11 (n : ℕ) (ho : Odd n) (hnp : ¬n.Prime) (lo : 2^(11-1)<n) (hi : n<2^11) :
    (solvableClasses n).ncard ≤ (OfficialCount.classesOfOrder (2^11)).ncard := by
  apply checked_blocks (B:=140737488355328) (by decide) (by decide) (by decide +kernel) _ ho hnp lo hi
  intro b hb
  change b < 4 at hb
  interval_cases b
  · exact b11_0
  · exact b11_1
  · exact b11_2
  · exact b11_3
end Erdos1160Certificate.Upper

-- Source module MiddleWindow12
namespace Erdos1160Certificate.Upper
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b12_0 : blockTest 12 73786976294838206464 0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b12_1 : blockTest 12 73786976294838206464 1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b12_2 : blockTest 12 73786976294838206464 2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b12_3 : blockTest 12 73786976294838206464 3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b12_4 : blockTest 12 73786976294838206464 4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b12_5 : blockTest 12 73786976294838206464 5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b12_6 : blockTest 12 73786976294838206464 6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b12_7 : blockTest 12 73786976294838206464 7 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
theorem completeWindow12 (n : ℕ) (ho : Odd n) (hnp : ¬n.Prime) (lo : 2^(12-1)<n) (hi : n<2^12) :
    (solvableClasses n).ncard ≤ (OfficialCount.classesOfOrder (2^12)).ncard := by
  apply checked_blocks (B:=73786976294838206464) (by decide) (by decide) (by decide +kernel) _ ho hnp lo hi
  intro b hb
  change b < 8 at hb
  interval_cases b
  · exact b12_0
  · exact b12_1
  · exact b12_2
  · exact b12_3
  · exact b12_4
  · exact b12_5
  · exact b12_6
  · exact b12_7
end Erdos1160Certificate.Upper

-- Source module MiddleWindow13
namespace Erdos1160Certificate.Upper
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b13_0 : blockTest 13 2475880078570760549798248448 0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b13_1 : blockTest 13 2475880078570760549798248448 1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b13_2 : blockTest 13 2475880078570760549798248448 2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b13_3 : blockTest 13 2475880078570760549798248448 3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b13_4 : blockTest 13 2475880078570760549798248448 4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b13_5 : blockTest 13 2475880078570760549798248448 5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b13_6 : blockTest 13 2475880078570760549798248448 6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b13_7 : blockTest 13 2475880078570760549798248448 7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b13_8 : blockTest 13 2475880078570760549798248448 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b13_9 : blockTest 13 2475880078570760549798248448 9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b13_10 : blockTest 13 2475880078570760549798248448 10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b13_11 : blockTest 13 2475880078570760549798248448 11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b13_12 : blockTest 13 2475880078570760549798248448 12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b13_13 : blockTest 13 2475880078570760549798248448 13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b13_14 : blockTest 13 2475880078570760549798248448 14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b13_15 : blockTest 13 2475880078570760549798248448 15 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
theorem completeWindow13 (n : ℕ) (ho : Odd n) (hnp : ¬n.Prime) (lo : 2^(13-1)<n) (hi : n<2^13) :
    (solvableClasses n).ncard ≤ (OfficialCount.classesOfOrder (2^13)).ncard := by
  apply checked_blocks (B:=2475880078570760549798248448) (by decide) (by decide) (by decide +kernel) _ ho hnp lo hi
  intro b hb
  change b < 16 at hb
  interval_cases b
  · exact b13_0
  · exact b13_1
  · exact b13_2
  · exact b13_3
  · exact b13_4
  · exact b13_5
  · exact b13_6
  · exact b13_7
  · exact b13_8
  · exact b13_9
  · exact b13_10
  · exact b13_11
  · exact b13_12
  · exact b13_13
  · exact b13_14
  · exact b13_15
end Erdos1160Certificate.Upper

-- Source module MiddleWindow14
namespace Erdos1160Certificate.Upper
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b14_0 : blockTest 14 664613997892457936451903530140172288 0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b14_1 : blockTest 14 664613997892457936451903530140172288 1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b14_2 : blockTest 14 664613997892457936451903530140172288 2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b14_3 : blockTest 14 664613997892457936451903530140172288 3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b14_4 : blockTest 14 664613997892457936451903530140172288 4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b14_5 : blockTest 14 664613997892457936451903530140172288 5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b14_6 : blockTest 14 664613997892457936451903530140172288 6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b14_7 : blockTest 14 664613997892457936451903530140172288 7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b14_8 : blockTest 14 664613997892457936451903530140172288 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b14_9 : blockTest 14 664613997892457936451903530140172288 9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b14_10 : blockTest 14 664613997892457936451903530140172288 10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b14_11 : blockTest 14 664613997892457936451903530140172288 11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b14_12 : blockTest 14 664613997892457936451903530140172288 12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b14_13 : blockTest 14 664613997892457936451903530140172288 13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b14_14 : blockTest 14 664613997892457936451903530140172288 14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b14_15 : blockTest 14 664613997892457936451903530140172288 15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b14_16 : blockTest 14 664613997892457936451903530140172288 16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b14_17 : blockTest 14 664613997892457936451903530140172288 17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b14_18 : blockTest 14 664613997892457936451903530140172288 18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b14_19 : blockTest 14 664613997892457936451903530140172288 19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b14_20 : blockTest 14 664613997892457936451903530140172288 20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b14_21 : blockTest 14 664613997892457936451903530140172288 21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b14_22 : blockTest 14 664613997892457936451903530140172288 22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b14_23 : blockTest 14 664613997892457936451903530140172288 23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b14_24 : blockTest 14 664613997892457936451903530140172288 24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b14_25 : blockTest 14 664613997892457936451903530140172288 25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b14_26 : blockTest 14 664613997892457936451903530140172288 26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b14_27 : blockTest 14 664613997892457936451903530140172288 27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b14_28 : blockTest 14 664613997892457936451903530140172288 28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b14_29 : blockTest 14 664613997892457936451903530140172288 29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b14_30 : blockTest 14 664613997892457936451903530140172288 30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem b14_31 : blockTest 14 664613997892457936451903530140172288 31 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
theorem completeWindow14 (n : ℕ) (ho : Odd n) (hnp : ¬n.Prime) (lo : 2^(14-1)<n) (hi : n<2^14) :
    (solvableClasses n).ncard ≤ (OfficialCount.classesOfOrder (2^14)).ncard := by
  apply checked_blocks (B:=664613997892457936451903530140172288) (by decide) (by decide) (by decide +kernel) _ ho hnp lo hi
  intro b hb
  change b < 32 at hb
  interval_cases b
  · exact b14_0
  · exact b14_1
  · exact b14_2
  · exact b14_3
  · exact b14_4
  · exact b14_5
  · exact b14_6
  · exact b14_7
  · exact b14_8
  · exact b14_9
  · exact b14_10
  · exact b14_11
  · exact b14_12
  · exact b14_13
  · exact b14_14
  · exact b14_15
  · exact b14_16
  · exact b14_17
  · exact b14_18
  · exact b14_19
  · exact b14_20
  · exact b14_21
  · exact b14_22
  · exact b14_23
  · exact b14_24
  · exact b14_25
  · exact b14_26
  · exact b14_27
  · exact b14_28
  · exact b14_29
  · exact b14_30
  · exact b14_31
end Erdos1160Certificate.Upper

-- Source module MixedMaxProfiles
namespace Erdos1160Certificate.Envelope

/-- The positive cubic and cross estimates cannot both be extremal.
This retains the stronger of the two possible endpoint budgets. -/
theorem tail_max {ι : Type*} [LinearOrder ι] (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i∈s, 0≤x i) (C : ℝ) (hc : 0≤C) :
    C*(∑ i∈s,(x i)^3) + cross s x ≤
      max (C*(∑ i∈s,x i)^3) ((∑ i∈s,x i)^2/2) := by
  let Y := ∑ i∈s, x i
  by_cases h : 1 ≤ 2*C*Y
  · exact le_trans (by simpa only [one_mul] using absorb_cross s x hx C 1 hc h) (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  have hsum : ∑ i∈s, (x i)^3 ≤ Y*∑ i∈s, (x i)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hle : x i ≤ Y := Finset.single_le_sum hx hi
    calc
      _ = x i * (x i)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have a := mul_le_mul_of_nonneg_left hsum hc
  have sq : 0 ≤ ∑ i∈s,(x i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have b := mul_le_mul_of_nonneg_right (show C*Y≤1/2 by linarith) sq
  have dec : Y^2 = (∑ i∈s,(x i)^2)+2*cross s x := square_decomp s x
  change _ ≤ Y^2/2
  nlinarith only [a,b,dec]

end Erdos1160Certificate.Envelope

namespace Erdos1160Certificate.MixedMaxProfiles

noncomputable def estimate (m a : ℕ) : ℝ :=
  let x := (a:ℝ)*Real.logb 2 3
  let y := (m:ℝ)-x
  2*m + ((a:ℝ)^3-a)*Real.logb 2 3/6 +
    max (y^3/(6*(Real.logb 2 5)^2)) (y^2/2) + (36/25)*x*y

def numerator (m a : ℕ) : ℕ :=
  let t := 12*m-19*a
  443556000*(2*m) + 118281600*(a^3-a) + max (8000*t^3) (1540125*t^2) + 85162752*a*t

def tested (m a : ℕ) : Bool :=
  decide (76*a+111 ≤ 48*m → numerator m a ≤ 443556000*MixedProfiles.exponent m)

def remaining : ℕ → List ℕ
  | 11 => [0,1,2,3,4,5]
  | 12 | 13 => [0,1,2,3,4,5,6]
  | 14 => [0,1,2,3,4,5,6,7]
  | 15 => [1,2,3,4,5,6,7,8]
  | 16 => [6,7,8]
  | 17 => [8,9]
  | 18 => [9]
  | 19 => [10]
  | 20 | 21 => [11]
  | 22 => [12]
  | 23 => [13]
  | _ => []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked : (List.range 51).all (fun k => let m := 11+k
    (List.range (m+1)).all fun a => decide (a∈remaining m ∨ tested m a = true)) = true := by
  decide +kernel

theorem estimate_le_numerator {m a : ℕ} (hy : (a:ℝ)*Real.logb 2 3≤ m) :
    estimate m a ≤ (numerator m a : ℝ)/443556000 := by
  let x := (a:ℝ)*Real.logb 2 3
  let y := (m:ℝ)-x
  let t := 12*m-19*a
  have hxL := mul_le_mul_of_nonneg_left MixedProfiles.l3lo (Nat.cast_nonneg (α:=ℝ) a)
  have hxH := mul_le_mul_of_nonneg_left MixedProfiles.l3hi (Nat.cast_nonneg (α:=ℝ) a)
  have ly : 0≤y := sub_nonneg.mpr hy
  have hsub : 19*a ≤ 12*m := by
    have hh : (19:ℝ)*a ≤ 12*m := by linarith
    exact_mod_cast hh
  have ht : (t:ℝ) = 12*m-19*a := by dsimp [t]; rw [Nat.cast_sub hsub]; push_cast; rfl
  have yt : y ≤ (t:ℝ)/12 := by dsimp [y,x]; rw [ht]; linarith
  have aa : a≤a^3 := by
    cases a with
    | zero => decide
    | succ a => nlinarith [Nat.zero_le (a^2),Nat.zero_le (a^3)]
  have am : 0≤(a:ℝ)^3-a := by exact sub_nonneg.mpr (by exact_mod_cast aa)
  have c1 := mul_le_mul_of_nonneg_left MixedProfiles.l3hi am
  have c2 : y^3 / (6*(Real.logb 2 5)^2) ≤ ((t:ℝ)/12)^3 / (6*((37:ℝ)/16)^2) := by
    apply div_le_div₀ (by positivity) (by gcongr) (by norm_num)
    gcongr
    exact MixedProfiles.l5lo
  have c3 : y^2 ≤ ((t:ℝ)/12)^2 := by gcongr
  have c4 : x*y ≤ ((a:ℝ)*(8/5))*((t:ℝ)/12) := mul_le_mul hxH yt ly (by positivity)
  let M := max (8000*t^3) (1540125*t^2)
  have hm2 : (8000:ℝ)*(t:ℝ)^3≤M := by exact_mod_cast (le_max_left (8000*t^3) (1540125*t^2))
  have hm3 : (1540125:ℝ)*(t:ℝ)^2≤M := by exact_mod_cast (le_max_right (8000*t^3) (1540125*t^2))
  have ub : max (y^3/(6*(Real.logb 2 5)^2)) (y^2/2) ≤ (M:ℝ)/443556000 := by
    apply max_le
    · ring_nf at c2 hm2 ⊢; linarith only [hm2,c2]
    · ring_nf at c3 hm3 ⊢; linarith only [hm3,c3]
  have num : (numerator m a : ℝ) = 443556000*(2*m) + 118281600*((a:ℝ)^3-a) +
      M + 85162752*a*t := by
    dsimp only [numerator,M,t]; push_cast [Nat.cast_sub aa]; ring
  rw [num]
  change 2*m + ((a:ℝ)^3-a)*Real.logb 2 3/6 + max (y^3/(6*(Real.logb 2 5)^2)) (y^2/2) + (36/25)*x*y ≤ _
  ring_nf at c1 c4 ub ⊢
  linarith only [c1,c4,ub]

theorem outside_residual {n m : ℕ} (lo : 11≤ m) (hi : m≤61)
    (hm : n≤2^m) (pos : 0<n) (odd : Odd n) (mix : n≠3^(n.factorization 3))
    (out : n.factorization 3 ∉ remaining m) :
    estimate m (n.factorization 3) ≤ (MixedProfiles.exponent m : ℝ) := by
  obtain ⟨cap,hy⟩ := MixedProfiles.cap_from_order hm (MixedProfiles.mixed_cofactor pos odd mix)
  have h := List.all_eq_true.mp checked (m-11) (List.mem_range.mpr (by omega))
  simp only [show 11+(m-11)=m by omega] at h
  have b := List.all_eq_true.mp h (n.factorization 3) (List.mem_range.mpr (by omega))
  have pass := ((of_decide_eq_true b).resolve_left out)
  apply (estimate_le_numerator hy).trans
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<443556000)).mpr
  have hU := (of_decide_eq_true pass) cap
  rw [mul_comm] at hU
  exact_mod_cast hU

end Erdos1160Certificate.MixedMaxProfiles

-- Source module MixedMaxProduct
namespace Erdos1160Certificate.Upper
open Finset Envelope
theorem mixed_log_max_estimate {n m : ℕ} (ho : Odd n) (hn : 0<n) (hhi : n≤2^m) :
    Real.logb 2 (factorOrderings n * factorWeights n : ℕ) ≤
      MixedMaxProfiles.estimate m (n.factorization 3) := by
  let s := n.primeFactors.erase 3
  let x := primeMass n 3
  let y := ∑ i ∈ s, primeMass n i
  let Y := (m:ℝ)-x
  have splitMass : x+y=Real.logb 2 n := by
    rw [←sum_prime_mass_eq_log n]
    change primeMass n 3 + ∑ i∈s, primeMass n i = ∑ i∈n.primeFactors,primeMass n i
    by_cases h3 : 3∈n.primeFactors
    · exact Finset.add_sum_erase _ _ h3
    · have az : n.factorization 3=0 := Finsupp.notMem_support_iff.mp h3
      simp [primeMass,s, erase_eq_of_notMem h3,az]
  have logBound := Real.logb_le_logb_of_le (b:=2) (by norm_num) (by exact_mod_cast hn : (0:ℝ)<n)
    (by exact_mod_cast hhi : (n:ℝ)≤(2:ℝ)^m)
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at logBound
  have y0 : 0≤y := by
    apply sum_nonneg
    intro i hi
    have h1 : 1 ≤ i := (Nat.prime_of_mem_primeFactors (mem_erase.mp hi).2).one_lt.le
    exact mul_nonneg (by positivity) (Real.logb_nonneg (by norm_num) (by exact_mod_cast h1))
  have x0 : 0≤x := mul_nonneg (by positivity)
    (Real.logb_nonneg (by norm_num) (by norm_num : (1:ℝ)≤3))
  have hY : y≤Y := by dsimp [Y]; linarith only [splitMass,logBound]
  have hc : 0≤tailConstant := by unfold tailConstant; positivity
  have cub := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ y0 hY 3) hc
  have sqt := pow_le_pow_left₀ y0 hY 2
  have mix := mul_le_mul_of_nonneg_left hY (mul_nonneg (by norm_num : (0:ℝ)≤36/25) x0)
  have hx (i : ℕ) (hi : i∈s) : 0≤primeMass n i := by
    have h1 : 1 ≤ i := (Nat.prime_of_mem_primeFactors (mem_erase.mp hi).2).one_lt.le
    exact mul_nonneg (by positivity) (Real.logb_nonneg (by norm_num) (by exact_mod_cast h1))
  have t := Envelope.tail_max s (primeMass n) hx tailConstant hc
  change _ ≤ max (tailConstant*y^3) (y^2/2) at t
  have wh := mixed_raw_bound n ho
  change _ ≤ diagonalCost n 3 + _ + 36/25*x*y at wh
  have wh' := wh.trans (add_le_add_left (add_le_add_right t (diagonalCost n 3)) _)
  have mmax := max_le_max cub (div_le_div_of_nonneg_right sqt (by norm_num : (0:ℝ)≤2))
  have diag := diag_three_le n
  have ord := log_order_cost hn
  rw [Nat.cast_mul, Real.logb_mul (by exact_mod_cast (Nat.multinomial_pos _ _).ne' : (factorOrderings n:ℝ)≠0)
    (by exact_mod_cast (weights_pos n).ne')]
  change _ ≤ 2*(m:ℝ)+(((n.factorization 3:ℝ)^3-n.factorization 3)*Real.logb 2 3)/6+
    max (Y^3/(6*(Real.logb 2 5)^2)) (Y^2/2)+36/25*x*Y
  have convertC : tailConstant*Y^3 = Y^3/(6*(Real.logb 2 5)^2) := by
    unfold tailConstant; ring
  rw [convertC] at mmax
  linarith only [wh',diag,ord,logBound,mix,mmax]


end Erdos1160Certificate.Upper

-- Source module Window15And16
namespace Erdos1160Certificate.Upper
open OfficialCount

def scan15 (j : ℕ) := FastFactor.fastTest (binaryLower 15) (3*(5463+2*j))
def scan16 (j : ℕ) := FastFactor.fastTest (binaryLower 16) (729*(45+2*j))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem checked15 : (List.range 2730).all scan15 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
theorem checked16 : (List.range 23).all scan16 = true := by decide +kernel

theorem checked15_cost {n : ℕ} (ho : Odd n) (lo : 16384<n) (hi : n<32768)
    (h3 : 3∣n) (hmix : n≠3^n.factorization 3) :
    factorOrderings n * factorWeights n ≤ binaryLower 15 := by
  let t := n/3
  have he : 3*t=n := Nat.mul_div_cancel' h3
  have ht : Odd t := ho.of_dvd_nat (Nat.div_dvd_of_dvd h3)
  obtain ⟨s,hs⟩ := ht
  let j := s-2731
  have hidx : j<2730 ∧ 3*(5463+2*j) = n := by dsimp [j]; omega
  have ok := List.all_eq_true.mp checked15 j (List.mem_range.mpr hidx.1)
  simp only [scan15,hidx.2] at ok
  exact (FastFactor.fastTest_spec (by omega) (by omega) ok).resolve_left hmix

theorem checked16_cost {n : ℕ} (ho : Odd n) (lo : 32768<n) (hi : n<65536)
    (h3 : 729∣n) (hmix : n≠3^n.factorization 3) :
    factorOrderings n * factorWeights n ≤ binaryLower 16 := by
  let t := n/729
  have he : 729*t=n := Nat.mul_div_cancel' h3
  have ht : Odd t := ho.of_dvd_nat (Nat.div_dvd_of_dvd h3)
  obtain ⟨s,hs⟩ := ht
  let j := s-22
  have hidx : j<23 ∧ 729*(45+2*j) = n := by dsimp [j]; omega
  have ok := List.all_eq_true.mp checked16 j (List.mem_range.mpr hidx.1)
  simp only [scan16,hidx.2] at ok
  exact (FastFactor.fastTest_spec (by omega) (by omega) ok).resolve_left hmix

theorem window15_16 {m n : ℕ} (hm : 15≤ m) (ht : m≤16) (ho : Odd n) (hnp : ¬ n.Prime)
    (lo : 2^(m-1)<n) (hi : n<2^m) :
    (solvableClasses n).ncard ≤ (classesOfOrder (2^m)).ncard := by
  have hn := Nat.zero_lt_of_lt lo
  by_cases e : n=3^(n.factorization 3)
  · let a := n.factorization 3
    have ha : 2≤a := by
      by_contra! hh
      have he : a=0 ∨ a=1 := by omega
      obtain he|he := he <;> change n=3^a at e <;> rw [he] at e <;> norm_num at e
      · have := pow_pos (by decide : 0<2) (m-1); omega
      · exact hnp (e ▸ (by decide : Nat.Prime 3))
    have hb := pure_power_middle (p:=3) (a:=a) (by omega : 11≤ m) (by omega : m≤61)
      (by decide) ha (show 2^(m-1)<3^a from e ▸ lo) (show 3^a<2^m from e ▸ hi)
    exact (solvable_le_all _).trans ((congrArg (fun k => (classesOfOrder k).ncard) e).le.trans hb)
  by_cases hurt : n.factorization 3 ∈ MixedMaxProfiles.remaining m
  · apply (explicit_product_bound n hn.ne').trans
    apply le_trans (b := binaryLower m) _ (complete_lower m (by omega))
    have cases : m=15 ∨ m=16 := by omega
    rcases cases with rfl|rfl
    · have low : 1≤n.factorization 3 := by simp [MixedMaxProfiles.remaining] at hurt; omega
      have div := (Nat.prime_three.pow_dvd_iff_le_factorization hn.ne').mpr low
      exact checked15_cost ho lo hi (by simpa using div) e
    · have low : 6≤n.factorization 3 := by simp [MixedMaxProfiles.remaining] at hurt; omega
      have div := (Nat.prime_three.pow_dvd_iff_le_factorization hn.ne').mpr low
      exact checked16_cost ho lo hi div e
  · exact envelope_to_classes hn ((mixed_log_max_estimate ho hn hi.le).trans
      (MixedMaxProfiles.outside_residual (by omega) (by omega) hi.le hn ho e hurt))

end Erdos1160Certificate.Upper

-- Source module MixedHighResidual
namespace Erdos1160Certificate.MixedMaxProfiles

open Upper OfficialCount

private def lastCases : List (ℕ × ℕ) :=
  [(17,8),(17,9),(18,9),(19,10),(20,11),(21,11),(22,12),(23,13)]

private theorem case_mem {m a : ℕ} (lo : 17≤ m) (hi : m≤23) (h : a∈remaining m) :
    (m,a)∈lastCases := by
  interval_cases m <;> simp_all [remaining,lastCases]

private def productTest (m a t : ℕ) : Bool :=
  let n := 3^a*t
  decide (Odd t → ¬3∣t → 5≤t → 2^(m-1)<n → n<2^m →
    factorOrderings n * factorWeights n ≤ 2^MixedProfiles.exponent m)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem productTable :
    lastCases.all (fun c => decide (2^c.1≤3^c.2*20) &&
      (List.range 20).all (productTest c.1 c.2)) = true := by
  decide +kernel

/-- All mixed profiles not settled by the maximum-envelope test at
17..23 have 3-free cofactor at most 19. -/
theorem high_product {n m : ℕ} (lo : 17≤ m) (hi : m≤23)
    (lower : 2^(m-1)<n) (upper : n<2^m) (pos : 0<n) (odd : Odd n)
    (mix : n≠3^(n.factorization 3)) (unresolved : n.factorization 3 ∈ remaining m) :
    factorOrderings n * factorWeights n ≤ 2^MixedProfiles.exponent m := by
  let a := n.factorization 3
  let t := n/3^a
  have eq : 3^a*t=n := Nat.mul_div_cancel' (Nat.ordProj_dvd n 3)
  have case := case_mem lo hi unresolved
  have info := List.all_eq_true.mp productTable (m,a) case
  simp only [Bool.and_eq_true] at info
  obtain ⟨cap,tab⟩ := info
  have lim : 2^m≤3^a*20 := of_decide_eq_true cap
  have small : t<20 := Nat.lt_of_mul_lt_mul_left
    (show 3^a*t<3^a*20 from eq.trans_lt (upper.trans_le lim))
  have test := of_decide_eq_true (List.all_eq_true.mp tab t (List.mem_range.mpr small))
  have hOdd : Odd t := odd.of_dvd_nat (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 3))
  have cop : ¬3∣t := by
    intro h
    obtain ⟨u,hu⟩ := h
    have d : 3^(a+1)∣n := ⟨u,by rw [←eq,hu,pow_succ,Nat.mul_assoc]⟩
    have abs := (Nat.prime_three.pow_dvd_iff_le_factorization pos.ne').mp d
    change a+1≤a at abs
    omega
  have five : 5 ≤ t := Nat.le_of_mul_le_mul_left
    ((MixedProfiles.mixed_cofactor pos odd mix).trans_eq eq.symm) (by positivity)
  exact eq ▸ test hOdd cop five (lower.trans_eq eq.symm) (eq.trans_lt upper)

end Erdos1160Certificate.MixedMaxProfiles

-- Source module AllMiddleFrom17
namespace Erdos1160Certificate.Upper
open OfficialCount

theorem middle_from_17 {m n : ℕ} (hm : 17≤ m) (ht : m≤61) (ho : Odd n) (hnp : ¬ n.Prime)
    (lo : 2^(m-1)<n) (hi : n<2^m) :
    (solvableClasses n).ncard ≤ (classesOfOrder (2^m)).ncard := by
  by_cases hm' : 24≤ m
  · exact middle_from_24 hm' ht ho hnp lo hi
  have hn := Nat.zero_lt_of_lt lo
  by_cases e : n=3^(n.factorization 3)
  · let a := n.factorization 3
    have ha : 2≤a := by
      by_contra! he
      have he' : a=0 ∨ a=1 := by omega
      obtain he'|he' := he' <;> change n=3^a at e <;> rw [he'] at e <;> norm_num at e
      · have : 0<2^(m-1) := pow_pos (by decide) _
        omega
      · exact hnp (e ▸ (by decide : Nat.Prime 3))
    have he := pure_power_middle (p:=3) (a:=a) (by omega : 11≤ m) ht (by decide) ha
      (show 2^(m-1)<3^a from e ▸ lo) (show 3^a<2^m from e ▸ hi)
    exact (solvable_le_all n).trans ((congrArg (fun t => (classesOfOrder t).ncard) e).le.trans he)
  by_cases left : n.factorization 3∈MixedMaxProfiles.remaining m
  · have bound := MixedMaxProfiles.high_product hm (by omega) lo hi hn ho e left
    apply (explicit_product_bound _ hn.ne').trans (bound.trans ?_)
    exact (Nat.pow_le_pow_right (by decide : 0<2) (profile_exponent_le m)).trans (square_sup_lower m)
  · exact envelope_to_classes hn ((mixed_log_max_estimate ho hn hi.le).trans
      (MixedMaxProfiles.outside_residual (by omega) ht hi.le hn ho e left))

end Erdos1160Certificate.Upper

-- Source module SubmitFull
namespace Erdos1160Certificate.Upper
open OfficialCount

/-- Full finite odd-order solvable step, with Erdos1160.g expanded at its
official definition on the right. -/
theorem finite_odd_solvable_orders :
    ∀ n m : ℕ, 4 ≤ m → m < 300 → Odd n → ¬ n.Prime →
      2^(m-1) < n → n < 2^m →
      (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G=n ∧ Group.IsSolvable G}).ncard ≤
      (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G=2^m}).ncard := by
  intro n m hm ht ho hnp lo hi
  change (solvableClasses n).ncard ≤ (classesOfOrder (2^m)).ncard
  by_cases large : 62≤ m
  · exact complete_large_interval large ht ho lo hi
  by_cases middle : 17≤ m
  · exact middle_from_17 middle (by omega) ho hnp lo hi
  by_cases upperMiddle : 15≤ m
  · exact window15_16 upperMiddle (by omega) ho hnp lo hi
  by_cases small : m≤10
  · exact complete_small_direct hm small ho hnp lo hi
  have cases' : m=11 ∨ m=12 ∨ m=13 ∨ m=14 := by omega
  rcases cases' with rfl|rfl|rfl|rfl
  · exact completeWindow11 n ho hnp lo hi
  · exact completeWindow12 n ho hnp lo hi
  · exact completeWindow13 n ho hnp lo hi
  · exact completeWindow14 n ho hnp lo hi

end Erdos1160Certificate.Upper

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_R2.H3 :=
  Erdos1160Certificate.Upper.finite_odd_solvable_orders
