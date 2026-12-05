import OMAStatements.S_mo_97728
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.SetTheory.Cardinal.Free
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# Central invariance without amenability

Starting from the free group on two generators, we embed each countable stage
in a permutation group where disjoint commuting copies of every finite tuple
can be conjugated onto the diagonal copy on any nonempty finite union of
blocks. The limit therefore realizes combinatorial lines as two-sided
translates. Hales–Jewett produces a monochromatic translate of every finite
tuple. Taking the ultralimit of the finite membership requirements gives
one mean satisfying central invariance for every bounded function. The
embedded free group supplies a uniform obstruction to the Følner condition.
-/

section

namespace CentralRamsey

structure Stage where
  Carrier : Type
  group : Group Carrier
  countable : Countable Carrier

instance (H : Stage) : Group H.Carrier := H.group
instance (H : Stage) : Countable H.Carrier := H.countable

/-- Every combinatorial line on a finite list of old group elements becomes one two-sided translate. -/
def Lifts (H K : Stage) (ι : H.Carrier →* K.Carrier) : Prop :=
  ∀ (n : ℕ) (a : Fin n → H.Carrier) (m : ℕ),
    ∃ P : (Fin m → Fin n) → K.Carrier,
      ∀ line : Combinatorics.Line (Fin n) (Fin m),
        ∃ x y : K.Carrier, ∀ i, P (line i) = x * ι (a i) * y

end CentralRamsey

end

section

namespace CentralRamsey

noncomputable section

variable (H : ℕ → Stage) (e : ∀ i : ℕ, (H i).Carrier →* (H (i + 1)).Carrier)

/-- The structure homomorphism is the composite of the consecutive inclusions. -/
private def chainHom (i j : ℕ) (h : i ≤ j) : (H i).Carrier →* (H j).Carrier where
  toFun := Nat.leRecOn (C := fun k => (H k).Carrier) h (fun {k} => e k)
  map_one' := by
    induction j, h using Nat.le_induction with
    | base => exact Nat.leRecOn_self _
    | succ j hj ih => rw [Nat.leRecOn_succ hj, ih, map_one]
  map_mul' x y := by
    induction j, h using Nat.le_induction with
    | base => simp only [Nat.leRecOn_self]
    | succ j hj ih => simp only [Nat.leRecOn_succ hj, ih, map_mul]

private instance : DirectedSystem (fun i => (H i).Carrier) (fun i j h => chainHom H e i j h) := by
  constructor
  · intro i x
    exact Nat.leRecOn_self (C := fun k => (H k).Carrier) (next := fun {k} => e k) x
  · intro k j i hij hjk x
    exact (Nat.leRecOn_trans (C := fun k => (H k).Carrier) (next := fun {k} => e k) hij hjk x).symm

private theorem chainHom_injective (inj : ∀ n, Function.Injective (e n)) (i j : ℕ) (h : i ≤ j) :
    Function.Injective (chainHom H e i j h) := by
  intro x y he
  change Nat.leRecOn (C := fun k => (H k).Carrier) h (fun {k} => e k) x =
    Nat.leRecOn h (fun {k} => e k) y at he
  induction j, h using Nat.le_induction with
  | base => simpa only [Nat.leRecOn_self] using he
  | succ j hj ih =>
    simp only [Nat.leRecOn_succ hj] at he
    exact ih (inj j he)

private abbrev LimitGroup := DirectLimit (fun i => (H i).Carrier) (chainHom H e)

private def toLimit (n : ℕ) : (H n).Carrier →* LimitGroup H e where
  toFun x := ⟦⟨n, x⟩⟧
  map_one' := (DirectLimit.one_def n).symm
  map_mul' x y := (DirectLimit.mul_def (G := fun k => (H k).Carrier) (f := chainHom H e) n x y).symm

private theorem toLimit_injective (inj : ∀ n, Function.Injective (e n)) (i : ℕ) :
    Function.Injective (toLimit H e i) := by
  change Function.Injective (fun x => (⟦⟨i, x⟩⟧ : LimitGroup H e))
  exact DirectLimit.mk_injective (chainHom H e) (chainHom_injective H e inj) i

private theorem successor_agrees (n : ℕ) (x : (H n).Carrier) :
    toLimit H e (n+1) (e n x) = toLimit H e n x := by
  have ht : chainHom H e n (n+1) (Nat.le_succ _) x = e n x :=
    Nat.leRecOn_succ' (C := fun k => (H k).Carrier) (next := fun {k} => e k) x
  rw [← ht]
  exact DirectLimit.mk_apply (F := fun k => (H k).Carrier) (f := chainHom H e) _ _ x _

/-- Every finite family in the limit has representatives in a common stage. -/
private theorem tuple_stage (n : ℕ) (a : Fin n → LimitGroup H e) :
    ∃ k, ∃ b : Fin n → (H k).Carrier, ∀ i, toLimit H e k (b i) = a i := by
  classical
  choose j v hv using fun i => DirectLimit.exists_eq_mk (chainHom H e) (a i)
  let k := Finset.univ.sup j
  have hj (i : Fin n) : j i ≤ k := Finset.le_sup (f := j) (Finset.mem_univ i)
  refine ⟨k, fun i => chainHom H e (j i) k (hj i) (v i), ?_⟩
  intro i
  exact (DirectLimit.mk_apply (F := fun k => (H k).Carrier) (f := chainHom H e) (j i) k (v i) (hj i)).trans (hv i).symm

private theorem chain_limit (inj : ∀ n, Function.Injective (e n))
    (line : ∀ n, Lifts (H n) (H (n+1)) (e n)) :
    ∃ (G : Stage) (ι : (H 0).Carrier →* G.Carrier),
      Function.Injective ι ∧ Lifts G G (MonoidHom.id G.Carrier) := by
  let G : Stage := ⟨LimitGroup H e, inferInstance, inferInstance⟩
  refine ⟨G, toLimit H e 0, toLimit_injective H e inj 0, ?_⟩
  intro n a m
  obtain ⟨k, b, hb⟩ := tuple_stage H e n a
  obtain ⟨P, hP⟩ := line k n b m
  refine ⟨fun w => toLimit H e (k+1) (P w), ?_⟩
  intro l
  obtain ⟨x, y, hxy⟩ := hP l
  refine ⟨toLimit H e (k+1) x, toLimit H e (k+1) y, ?_⟩
  intro i
  change toLimit H e (k+1) (P (l i)) = _ * a i * _
  rw [hxy, map_mul, map_mul, successor_agrees, hb]

/-- Iterating countable one-stage enlargements gives a countable group containing the seed
in which every finite tuple enjoys the line property. -/
theorem exists_lifting_group (seed : Stage)
    (ext : ∀ H : Stage, ∃ (K : Stage) (ι : H.Carrier →* K.Carrier),
      Function.Injective ι ∧ Lifts H K ι) :
    ∃ (G : Stage) (ι : seed.Carrier →* G.Carrier),
      Function.Injective ι ∧ Lifts G G (MonoidHom.id G.Carrier) := by
  classical
  choose next emb hinj hline using ext
  let H : ℕ → Stage := Nat.rec seed (fun _ K => next K)
  exact chain_limit H (fun i => emb (H i)) (fun i => hinj (H i)) (fun i => hline (H i))

end
end CentralRamsey

end

section

namespace CentralRamsey

/-- Each combinatorial line maps to a common left and right translate of the alphabet. -/
def Copies (G : Type) [Group G] : Prop :=
  ∀ (n : ℕ) (a : Fin n → G) (m : ℕ), ∃ P : (Fin m → Fin n) → G,
    ∀ line : Combinatorics.Line (Fin n) (Fin m), ∃ x y : G,
      ∀ i, P (line i) = x * a i * y

private theorem exists_mono_line_fin (n r : ℕ) :
    ∃ m, ∀ c : (Fin m → Fin n) → Fin r,
      ∃ l : Combinatorics.Line (Fin n) (Fin m), l.IsMono c := by
  classical
  obtain ⟨ι, _, hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin n) (Fin r)
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun c => ?_⟩
  obtain ⟨l, color, hc⟩ := hι (fun w => c (w ∘ e.symm))
  refine ⟨⟨l.idxFun ∘ e.symm, ?_⟩, color, hc⟩
  obtain ⟨j, hj⟩ := l.proper
  exact ⟨e j, by simpa using hj⟩

/-- A finite coloring admits a two-sided translate on which the finite set and identity agree. -/
theorem mono_sandwich {G : Type} [Group G] (hG : Copies G) (S : Finset G)
    (r : ℕ) (c : G → Fin r) :
    ∃ x y : G, ∀ g ∈ S, c (x * g * y) = c (x * 1 * y) := by
  classical
  let T : Finset G := insert 1 S
  let e := Fintype.equivFin ↥T
  let a : Fin (Fintype.card ↥T) → G := fun j => e.symm j
  obtain ⟨m, hm⟩ := exists_mono_line_fin (Fintype.card ↥T) r
  obtain ⟨P, hP⟩ := hG _ a m
  obtain ⟨l, color, hl⟩ := hm (fun w => c (P w))
  obtain ⟨x, y, hxy⟩ := hP l
  have hcolor (g : G) (hg : g ∈ T) : c (x * g * y) = color := by
    have hi := hl (e ⟨g, hg⟩)
    change c (P (l (e ⟨g, hg⟩))) = color at hi
    simpa [hxy, a] using hi
  exact ⟨x, y, fun g hg => (hcolor g (Finset.mem_insert_of_mem hg)).trans
    (hcolor 1 (Finset.mem_insert_self 1 S)).symm⟩

end CentralRamsey

end

section

namespace CentralRamsey

open OMA.S_mo_97728 Filter Set
open scoped Topology

private theorem mean_of_ultrafilter {A : Type} (u : Ultrafilter A) :
    IsMean (fun h => limUnder (u : Filter A) h) := by
  have hlim (f : A → ℝ) (hf : Bdd f) :
      Tendsto f (u : Filter A) (𝓝 (limUnder (u : Filter A) f)) := by
    obtain ⟨C, hC⟩ := hf
    have hI : Set.Icc (-C) C ∈ u.map f := by
      change ∀ᶠ a in (u : Filter A), f a ∈ Set.Icc (-C) C
      apply Filter.Eventually.of_forall
      exact fun a => abs_le.mp (hC a)
    obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hI
    exact tendsto_nhds_limUnder ⟨x, hx⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f g hf hg
    exact ((hlim f hf).add (hlim g hg)).limUnder_eq
  · intro c f hf
    exact ((hlim f hf).const_mul c).limUnder_eq
  · intro f hf hpos
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds (hlim f hf) hpos
  · exact tendsto_const_nhds.limUnder_eq

/-- A single ultrafilter mean works simultaneously for all sandwich translates and functions. -/
theorem universal_mean_of_sandwich {G : Type} [Group G]
    (hG : ∀ (S : Finset G) (r : ℕ) (c : G → Fin r),
      ∃ x y : G, ∀ g ∈ S, c (x * g * y) = c (x * 1 * y)) :
    ∃ μ : (G × G → ℝ) → ℝ, IsMean μ ∧
      ∀ (f : G → ℝ) (g : G), μ (fun p => f (p.1 * g * p.2)) =
        μ (fun p => f (p.1 * p.2)) := by
  classical
  let I := Finset G × Finset (Set G)
  have hex (i : I) : ∃ w : G × G, ∀ g ∈ i.1, ∀ B ∈ i.2,
      w.1 * g * w.2 ∈ B ↔ w.1 * w.2 ∈ B := by
    let color (z : G) (B : ↥i.2) : Bool := decide (z ∈ B.val)
    let e := Fintype.equivFin (↥i.2 → Bool)
    obtain ⟨x, y, hxy⟩ := hG i.1 _ (fun z => e (color z))
    refine ⟨(x, y), fun g hg B hB => ?_⟩
    have hv := congrFun (e.injective (hxy g hg)) ⟨B, hB⟩
    simpa [color] using hv
  choose w hw using hex
  let v := Ultrafilter.of (atTop : Filter I)
  let u := v.map w
  refine ⟨fun h => limUnder (u : Filter (G × G)) h, mean_of_ultrafilter u, ?_⟩
  intro f g
  let t : G × G → G := fun p => p.1 * g * p.2
  let t₀ : G × G → G := fun p => p.1 * p.2
  have hmap : Filter.map t (u : Filter (G × G)) = Filter.map t₀ (u : Filter (G × G)) := by
    ext B
    change (∀ᶠ i in (v : Filter I), t (w i) ∈ B) ↔
      (∀ᶠ i in (v : Filter I), t₀ (w i) ∈ B)
    apply eventually_congr
    apply (Ultrafilter.of_le (atTop : Filter I))
    filter_upwards [eventually_ge_atTop (({g}, {B}) : I)] with i hi
    exact hw i g (hi.1 (Finset.mem_singleton_self _)) B (hi.2 (Finset.mem_singleton_self _))
  have heq := congrArg (Filter.map f) hmap
  simpa only [Filter.limUnder, Filter.map_map, Function.comp_def, t, t₀] using
    congrArg (fun l : Filter ℝ => lim l) heq

end CentralRamsey

end

section

namespace CentralRamsey

private def other (w : FreeGroup Bool) : Bool :=
  match w.toWord with
  | [] => false
  | (a, _) :: _ => !a

private def letter (p : Bool × Bool) : FreeGroup Bool := FreeGroup.mk [p]

private theorem prepend (w : FreeGroup Bool) (b : Bool) :
    (letter (other w, b) * w).toWord = (other w, b) :: w.toWord := by
  rw [FreeGroup.toWord_mul, letter, FreeGroup.toWord_mk, FreeGroup.reduce_singleton]
  simp only [List.singleton_append, FreeGroup.reduce.cons, FreeGroup.reduce_toWord]
  cases h : w.toWord with
  | nil => rfl
  | cons p l =>
    rcases p with ⟨a, c⟩
    cases a <;> simp [other, h]

/-- Equivariant free coordinates obtained by choosing one point in each right coset. -/
private theorem free_coordinates {G : Type} [Group G] (f : FreeGroup Bool →* G)
    (hf : Function.Injective f) :
    ∃ u : G → FreeGroup Bool, ∀ g x, u (f g * x) = g * u x := by
  classical
  let q : G → Quotient (QuotientGroup.rightRel f.range) := Quotient.mk _
  have hmem (x : G) : x * (q x).out⁻¹ ∈ f.range :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact (Quotient.out_eq (q x)))
  let u (x : G) : FreeGroup Bool := (hmem x).choose
  have hu (x : G) : f (u x) = x * (q x).out⁻¹ := (hmem x).choose_spec
  have hq (g : FreeGroup Bool) (x : G) : q (f g * x) = q x := by
    symm
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    simp [mul_assoc]
  refine ⟨u, fun g x => hf ?_⟩
  rw [hu, hq, map_mul, hu, mul_assoc]

/-- Four free translations cannot have arbitrarily small boundary on one finite set.
The proof works simultaneously in all right cosets of the embedded free group. -/
theorem not_folner_of_free {G : Type} [Group G] (f : FreeGroup Bool →* G)
    (hf : Function.Injective f) : ¬ OMA.S_mo_97728.Folner G := by
  classical
  obtain ⟨u, hu⟩ := free_coordinates f hf
  let color (x : G) (b : Bool) := (other (u x), b)
  let shift (p : Bool × Bool) := f (letter p)
  let e (z : Bool × G) := shift (color z.2 z.1) * z.2
  have he (b : Bool) (x : G) : (u (e (b,x))).toWord = color x b :: (u x).toWord :=
    (congrArg FreeGroup.toWord (hu (letter (color x b)) x)).trans (prepend _ _)
  have hinj : Function.Injective e := by
    rintro ⟨a,x⟩ ⟨b,y⟩ h
    have hh := congrArg (fun t => (u t).toWord) h
    change (u (e (a,x))).toWord = (u (e (b,y))).toWord at hh
    rw [he, he, List.cons.injEq] at hh
    have hcol := hh.1
    have hab : a = b := congrArg Prod.snd hcol
    change shift (color x a) * x = shift (color y b) * y at h
    rw [hcol] at h
    exact Prod.ext hab (mul_left_cancel h)
  intro hFol
  obtain ⟨F, _hF, hbound⟩ := hFol (Finset.univ.image shift) (1/4) (by norm_num)
  let extra (p : Bool × Bool) := F.image (fun x => shift p * x) \ F
  let all := F ∪ Finset.univ.biUnion extra
  have hb (p : Bool × Bool) : ((extra p).card : ℝ) < (1/4:ℝ) * F.card := by
    have hp := hbound (shift p) (Finset.mem_image_of_mem _ (Finset.mem_univ p))
    simpa only [extra, ← Set.ncard_coe_finset, Finset.coe_sdiff, Finset.coe_image] using hp
  have lower : 2 * F.card ≤ all.card := by
    have hmaps : Set.MapsTo e (((Finset.univ : Finset Bool) ×ˢ F : Finset (Bool × G)) : Set _) all := by
      rintro ⟨b,x⟩ hx
      have hxF := (Finset.mem_product.mp hx).2
      by_cases h : e (b,x) ∈ F
      · exact Finset.mem_union_left _ h
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨color x b, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨?_, h⟩⟩)
        exact Finset.mem_image_of_mem _ hxF
    simpa only [Finset.card_product, Finset.card_univ, Fintype.card_bool] using
      Finset.card_le_card_of_injOn e hmaps hinj.injOn
  have upper : all.card ≤ F.card + ∑ p, (extra p).card :=
    (Finset.card_union_le ..).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
  have hsum : (∑ p, ((extra p).card : ℝ)) < ∑ _p : Bool × Bool, (1/4:ℝ) * F.card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun p _ => hb p)
  have hn : (2:ℝ) * F.card ≤ F.card + ∑ p, ((extra p).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast lower.trans upper
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
    nsmul_eq_mul] at hsum
  norm_num at hsum
  linarith

end CentralRamsey

end

section

namespace CentralRamsey

/-- Iterating the finite extension property gives the counterexample starting from the two
free generators. The same normalized positive functional witnesses central invariance for
every bounded function on the resulting group. -/
theorem neg_of_extensions
    (hext : ∀ H : Stage, ∃ (K : Stage) (ι : H.Carrier →* K.Carrier),
      Function.Injective ι ∧ Lifts H K ι) : ¬ (type_of% @OMA.S_mo_97728.main) := by
  let seed : Stage := ⟨FreeGroup Bool, inferInstance, inferInstance⟩
  obtain ⟨G, e, he, hG⟩ := exists_lifting_group seed hext
  have hcopies : Copies G.Carrier := hG
  obtain ⟨μ, hμ, hinv⟩ := universal_mean_of_sandwich (mono_sandwich hcopies)
  intro hall
  apply not_folner_of_free (G := G.Carrier) (f := e) he
  apply hall G.Carrier
  exact fun f _ => ⟨μ, hμ, hinv f⟩

end CentralRamsey

end

section

namespace CentralRamsey.Amplification
open Equiv

abbrev Index := ℕ × ℕ
abbrev Ambient (G : Type) := Equiv.Perm (Index × G)

variable {G : Type} [Group G]

/-- Left translation varying with the block index. -/
private def act (f : Index → G) : Ambient G where
  toFun z := (z.1, f z.1 * z.2)
  invFun z := (z.1, (f z.1)⁻¹ * z.2)
  left_inv := by rintro ⟨u,g⟩; simp
  right_inv := by rintro ⟨u,g⟩; simp

private def base (G : Type) [Group G] : G →* Ambient G where
  toFun g := act fun u => if u.1 = 0 then g else 1
  map_one' := by
    apply Equiv.ext
    rintro ⟨u,h⟩
    change (u,(if u.1 = 0 then (1 : G) else 1) * h) = (u,h)
    simp
  map_mul' g h := by
    apply Equiv.ext
    rintro ⟨u,k⟩
    by_cases hu : u.1 = 0 <;> simp [act, Equiv.Perm.mul_apply, hu, mul_assoc]

private theorem base_injective : Function.Injective (base G) := by
  intro g h he
  have h' := congrArg (fun e : Ambient G => (e ((0,0),1)).2) he
  simpa [base, act] using h'

private def blockVal {m : ℕ} (word : Fin m → G) (u : Index) : G :=
  if h : u.1 < m then word ⟨u.1,h⟩ else 1

private def letters {m : ℕ} (word : Fin m → G) : Ambient G := act (blockVal word)

/-- Coordinate permutations leave group labels intact. -/
private def move (e : Equiv.Perm Index) : Ambient G :=
  e.prodCongr (Equiv.refl G)

private lemma conj_base {s : Finset ℕ} (e : Equiv.Perm Index)
    (he : ∀ u : Index, (e u).1 ∈ s ↔ u.1 = 0) (a g : G) (u : Index) :
    (move e * base G a * (move e)⁻¹ : Ambient G) (u,g) =
      (u, (if u.1 ∈ s then a else 1) * g) := by
  have hu : (e.symm u).1 = 0 ↔ u.1 ∈ s := by simpa using (he (e.symm u)).symm
  change (e (e.symm u), (if (e.symm u).1 = 0 then a else 1) * g) = _
  simp [hu]

/-- The wildcard blocks of a combinatorial line. -/
private def wilds {n m : ℕ} (l : Combinatorics.Line (Fin n) (Fin m)) : Finset ℕ :=
  (Finset.range m).filter fun k => if h : k < m then l.idxFun ⟨k,h⟩ = none else False

private theorem wilds_nonempty {n m : ℕ} (l : Combinatorics.Line (Fin n) (Fin m)) :
    (wilds l).Nonempty := by
  obtain ⟨j,hj⟩ := l.proper
  exact ⟨j.val, by simp [wilds, j.isLt, hj]⟩

private def fixedLetters {n m : ℕ} (a : Fin n → G) (l : Combinatorics.Line (Fin n) (Fin m)) :
    Fin m → G := fun j => (l.idxFun j).elim 1 a

private theorem letter_eq {n m : ℕ} (a : Fin n → G) (l : Combinatorics.Line (Fin n) (Fin m))
    (e : Equiv.Perm Index) (he : ∀ u : Index, (e u).1 ∈ wilds l ↔ u.1 = 0) (i : Fin n) :
    letters (fun j => a (l i j)) =
      letters (fixedLetters a l) * move e * base G (a i) * (move e)⁻¹ := by
  rw [mul_assoc (letters _) (move e) _, mul_assoc (letters _) _ _]
  apply Equiv.ext
  rintro ⟨u,g⟩
  rw [Equiv.Perm.mul_apply, conj_base e he]
  change (u, blockVal (fun j => a (l i j)) u * g) =
    (u, blockVal (fixedLetters a l) u * ((if u.1 ∈ wilds l then a i else 1) * g))
  by_cases h : u.1 < m
  · cases hl : l.idxFun ⟨u.1,h⟩ <;>
      simp [blockVal, h, Combinatorics.Line.coe_apply, fixedLetters, wilds, hl]
  · simp [blockVal, wilds, h]

/-- Only countably many reindexings and finite words are needed in the ambient permutation group. -/
private abbrev Generators (G : Type) := G ⊕ ((Σ m : ℕ, Fin m → G) ⊕ Finset ℕ)

private def generator (σ : Finset ℕ → Equiv.Perm Index) : Generators G → Ambient G
  | .inl g => base G g
  | .inr (.inl ⟨_,w⟩) => letters w
  | .inr (.inr s) => move (σ s)

private def generated (G : Type) [Group G] (σ : Finset ℕ → Equiv.Perm Index) :
    Subgroup (Ambient G) := (FreeGroup.lift (generator σ : Generators G → Ambient G)).range

private theorem generator_mem (σ : Finset ℕ → Equiv.Perm Index) (k : Generators G) :
    generator σ k ∈ generated G σ :=
  ⟨FreeGroup.of k, FreeGroup.lift_apply_of⟩

private def inside (σ : Finset ℕ → Equiv.Perm Index) (k : Generators G) : generated G σ :=
  ⟨generator σ k, generator_mem σ k⟩

private def embedding (σ : Finset ℕ → Equiv.Perm Index) : G →* generated G σ :=
  (base G).codRestrict _ (fun g => generator_mem σ (.inl g))

private theorem generated_countable [Countable G] (σ : Finset ℕ → Equiv.Perm Index) :
    Countable (generated G σ) := by
  let f := FreeGroup.lift (generator σ : Generators G → Ambient G)
  let f' : FreeGroup (Generators G) → generated G σ := fun w => ⟨f w, ⟨w,rfl⟩⟩
  apply Function.Surjective.countable (f := f')
  rintro ⟨y,w,hw⟩
  exact ⟨w, Subtype.ext hw⟩

theorem extension_from_shuffles (H : Stage) (σ : Finset ℕ → Equiv.Perm Index)
    (hσ : ∀ s : Finset ℕ, s.Nonempty → ∀ u : Index, (σ s u).1 ∈ s ↔ u.1 = 0) :
    ∃ (K : Stage) (ι : H.Carrier →* K.Carrier), Function.Injective ι ∧ Lifts H K ι := by
  let K : Stage := ⟨generated H.Carrier σ, inferInstance, generated_countable σ⟩
  refine ⟨K, embedding σ, ?_, ?_⟩
  · intro g h he
    exact base_injective (congrArg Subtype.val he)
  · intro n a m
    refine ⟨fun w => inside σ (.inr (.inl ⟨m, fun j => a (w j)⟩)), ?_⟩
    intro l
    let h := inside (G := H.Carrier) σ (.inr (.inr (wilds l)))
    refine ⟨inside σ (.inr (.inl ⟨m, fixedLetters a l⟩)) * h, h⁻¹, ?_⟩
    intro i
    exact Subtype.ext (letter_eq a l (σ (wilds l)) (hσ _ (wilds_nonempty l)) i)

end CentralRamsey.Amplification

end

section

namespace CentralRamsey

private theorem infiniteRows {p : ℕ → Prop} {a : ℕ} (ha : p a) :
    Infinite {u : ℕ × ℕ // p u.1} :=
  Infinite.of_injective (fun n : ℕ => (⟨(a, n), ha⟩ : {u : ℕ × ℕ // p u.1}))
    (fun _ _ h => congrArg (fun u : {u : ℕ × ℕ // p u.1} => u.val.2) h)

/-- Relabel the pairs so the zeroth row maps onto exactly the selected rows. -/
theorem indexShuffle (s : Finset ℕ) (hs : s.Nonempty) :
    ∃ e : Equiv.Perm (ℕ × ℕ), ∀ u, (e u).1 ∈ s ↔ u.1 = 0 := by
  classical
  obtain ⟨a, ha⟩ := hs
  obtain ⟨b, hb⟩ := s.exists_notMem
  let P := fun u : ℕ × ℕ => u.1 = 0
  let Q := fun u : ℕ × ℕ => u.1 ∈ s
  let _ : Infinite (Subtype P) := infiniteRows (p := (· = 0)) (a := 0) rfl
  let _ : Infinite (Subtype Q) := infiniteRows ha
  let _ : Infinite {u // ¬P u} := infiniteRows (p := (· ≠ 0)) (a := 1) Nat.one_ne_zero
  let _ : Infinite {u // ¬Q u} := infiniteRows (p := (· ∉ s)) hb
  let f : Subtype P ≃ Subtype Q := Classical.choice inferInstance
  let g : {u // ¬P u} ≃ {u // ¬Q u} := Classical.choice inferInstance
  let e := (Equiv.sumCompl P).symm.trans ((Equiv.sumCongr f g).trans (Equiv.sumCompl Q))
  refine ⟨e, fun u => ?_⟩
  change Q ((Equiv.sumCompl Q) ((Equiv.sumCongr f g) ((Equiv.sumCompl P).symm u))) ↔ P u
  by_cases hu : P u
  · rw [Equiv.sumCompl_symm_apply_of_pos hu, iff_true_intro hu, iff_true]
    exact (f ⟨u, hu⟩).property
  · rw [Equiv.sumCompl_symm_apply_of_neg hu, iff_false_intro hu, iff_false]
    exact (g ⟨u, hu⟩).property

end CentralRamsey

end

section

namespace CentralRamsey

/-- Every countable group embeds in one realizing all finite combinatorial lines
as two-sided translates of their alphabets. -/
theorem exists_extension (H : Stage) : ∃ (K : Stage) (ι : H.Carrier →* K.Carrier),
    Function.Injective ι ∧ Lifts H K ι := by
  classical
  let σ (s : Finset ℕ) : Equiv.Perm (ℕ × ℕ) :=
    if hs : s.Nonempty then (indexShuffle s hs).choose else 1
  apply Amplification.extension_from_shuffles H σ
  intro s hs
  simpa only [σ, dif_pos hs] using (indexShuffle s hs).choose_spec

end CentralRamsey

end

section

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_97728.main) :=
  CentralRamsey.neg_of_extensions CentralRamsey.exists_extension

end
